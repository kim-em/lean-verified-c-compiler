/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Lower

/-!
# The code the lowering emits, as relations

`Lower.correct` relates each step of the lowered code to steps of the C
semantics, so it needs to know what code each construct lowers to.
`LowR X e n code r n'` says: lowering the expression `e` as a value
(`rvalue X e`) from fresh temporary `n` emits `code` and returns `r`,
with `n'` the next fresh temporary; `LowL` is the same for designators
(`lvalue`), `LowArgs` for argument lists. The constructors follow
`rvalueNode` and `lvalueNode` case by case; `CodeInv.lean` proves that
every successful lowering is described by them (`rvalue_inv`,
`lvalue_inv`, `list_inv`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

abbrev St := Lc.Stmt

/-- `condOf`: the integer a scalar branches on. -/
inductive CondR : AExpr → Nat → List St → ((w : Bits) × (s : Bool) × Expr (.int w s)) → Nat → Prop
  | int {w s e n} : CondR ⟨.int w s, e⟩ n [] ⟨w, s, e⟩ n
  | ptr {p n} : CondR ⟨.ptr, p⟩ n [.instr (.ptrTruth ⟨n⟩ p)] ⟨.b32, true, .temp ⟨n⟩⟩ (n + 1)

/-- `truthInto x v`. -/
inductive TruthR (x : Temp .cint) : AExpr → St → Prop
  | int {w s e} : TruthR x ⟨.int w s, e⟩ (.instr (.set x (.cmp .ne e (constOf w s 0))))
  | ptr {p} : TruthR x ⟨.ptr, p⟩ (.instr (.ptrTruth x p))

/-- `arithExpr op a b`. -/
inductive ArithR (op : ArithOp) : AExpr → AExpr → AExpr → Prop
  | shift {w s e w' s' e' sh} : shiftOf op = some sh →
      ArithR op ⟨.int w s, e⟩ ⟨.int w' s', e'⟩ ⟨.int w s, .shift sh e e'⟩
  | bin {w s e e' o} : shiftOf op = none → binOf op = some o →
      ArithR op ⟨.int w s, e⟩ ⟨.int w s, e'⟩ ⟨.int w s, .bin o e e'⟩

/-- `checkKind k t` succeeds. -/
inductive KindR : ArithKind → Sty → Prop
  | signed {w} : KindR (.signed w.n) (.int w true)
  | unsigned {w} : KindR (.unsigned w.n) (.int w false)

/-- `ptrAddFresh p k scale sub`. -/
inductive PtrAddR (p : Expr .ptr) (scale : Nat) : AExpr → Bool → Nat → List St → Expr .ptr → Nat → Prop
  | add {w s ek n} : PtrAddR p scale ⟨.int w s, ek⟩ false n
      [.instr (.set (⟨n⟩ : Temp .offset) (.conv ek)), .instr (.ptrAdd ⟨n + 1⟩ p (.temp ⟨n⟩) scale none)]
      (.temp ⟨n + 1⟩) (n + 2)
  | sub {w s ek n} : PtrAddR p scale ⟨.int w s, ek⟩ true n
      [.instr (.set (⟨n⟩ : Temp .offset) (.conv ek)), .instr (.set (⟨n + 1⟩ : Temp .offset) (.un .neg (.temp ⟨n⟩))),
        .instr (.ptrAdd ⟨n + 2⟩ p (.temp ⟨n + 1⟩) scale none)]
      (.temp ⟨n + 2⟩) (n + 3)

/-- `offsetAddr base off`. -/
inductive OffR (base : Expr .ptr) : Nat → Nat → List St → Expr .ptr → Nat → Prop
  | zero {n} : OffR base 0 n [] base n
  | pos {off n} : off ≠ 0 → OffR base off n [.instr (.ptrAdd ⟨n⟩ base (constOf .b64 true off) 1 none)] (.temp ⟨n⟩) (n + 1)

/-- The function a callee designates by name, as `rvalueNode` lowers it
to a direct call. -/
def directOf : Ast.Expr → Option String
  | .mk (.conv .functionDecay (.mk (.var (.global f)) _ _ _) _ _) _ _ _ => some f
  | _ => none

mutual
/-- `rvalue X e`, from fresh temporary `n`: emits `code`, returns `r`,
next fresh temporary `n'`. -/
inductive LowR (X : ECtx) : Ast.Expr → Nat → List St → Option AExpr → Nat → Prop
  | intConst {v ty c l w s n} : styOf? X.T ty.ty = some (.int w s) →
      LowR X (.mk (.intConst v) ty c l) n [] (some ⟨.int w s, constOf w s v⟩) n
  | sizeofType {t v ty c l w s n} : styOf? X.T ty.ty = some (.int w s) →
      LowR X (.mk (.sizeofType t v) ty c l) n [] (some ⟨.int w s, constOf w s v⟩) n
  | alignofType {t v ty c l w s n} : styOf? X.T ty.ty = some (.int w s) →
      LowR X (.mk (.alignofType t v) ty c l) n [] (some ⟨.int w s, constOf w s v⟩) n
  | load {e ty c l n code a n₁ t al cf fe} : LowL X e n code a n₁ → styOf? X.T ty.ty = some t →
      C.alignOf X.T e.ty.ty = some al →
      LowR X (.mk (.conv .lvalue e cf fe) ty c l) n (code ++ [.instr (.load (⟨n₁⟩ : Temp t) a al)])
        (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | arrayDecay {e ty c l n code a n₁ cf fe} : LowL X e n code a n₁ →
      LowR X (.mk (.conv .arrayDecay e cf fe) ty c l) n code (some ⟨.ptr, a⟩) n₁
  | funDecay {e ty c l n code a n₁ cf fe} : LowL X e n code a n₁ →
      LowR X (.mk (.conv .functionDecay e cf fe) ty c l) n code (some ⟨.ptr, a⟩) n₁
  | toVoid {e ty c l n code r n₁ cf fe} : LowR X e n code r n₁ → LowR X (.mk (.conv .toVoid e cf fe) ty c l) n code none n₁
  | nullPtr {e ty c l n code r n₁ cf fe} : LowR X e n code r n₁ → (∀ p, r ≠ some ⟨.ptr, p⟩) →
      LowR X (.mk (.conv .nullToPointer e cf fe) ty c l) n code (some ⟨.ptr, .null⟩) n₁
  /-- A null pointer constant of pointer type is kept (`C.Conv.nullPtr`). -/
  | nullKeep {e ty c l n code p n₁ cf fe} : LowR X e n code (some ⟨.ptr, p⟩) n₁ →
      LowR X (.mk (.conv .nullToPointer e cf fe) ty c l) n code (some ⟨.ptr, p⟩) n₁
  | ptrPtr {e ty c l n code p n₁ cf fe} : LowR X e n code (some ⟨.ptr, p⟩) n₁ →
      LowR X (.mk (.conv .pointerToPointer e cf fe) ty c l) n code (some ⟨.ptr, p⟩) n₁
  | ptrToInt {e ty c l n code p n₁ w s cf fe} : LowR X e n code (some ⟨.ptr, p⟩) n₁ → styOf? X.T ty.ty = some (.int w s) →
      LowR X (.mk (.conv .pointerToInt e cf fe) ty c l) n (code ++ [.instr (.ptrToInt (⟨n₁⟩ : Temp (.int w s)) p)])
        (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | intToPtr {e ty c l n code w s v n₁ cf fe} : LowR X e n code (some ⟨.int w s, v⟩) n₁ →
      LowR X (.mk (.conv .intToPointer e cf fe) ty c l) n (code ++ [.instr (.intToPtr ⟨n₁⟩ v)])
        (some ⟨.ptr, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- An integer conversion (promotions, usual arithmetic conversions,
  default argument promotions, assignment conversions, casts). -/
  | convInt {k e ty c l n code w s v n₁ w' s' cf fe} :
      (k = .intPromotion ∨ k = .usualArith ∨ k = .defaultArgPromotion ∨ k = .assign ∨ k = .cast) →
      LowR X e n code (some ⟨.int w s, v⟩) n₁ → styOf? X.T ty.ty = some (.int w' s') →
      LowR X (.mk (.conv k e cf fe) ty c l) n (code ++ [.instr (.set (⟨n₁⟩ : Temp (.int w' s')) (.conv v))])
        (some ⟨.int w' s', .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- The same kinds between pointer types: no code. -/
  | convPtr {k e ty c l n code p n₁ cf fe} :
      (k = .intPromotion ∨ k = .usualArith ∨ k = .defaultArgPromotion ∨ k = .assign ∨ k = .cast) →
      LowR X e n code (some ⟨.ptr, p⟩) n₁ → styOf? X.T ty.ty = some .ptr →
      LowR X (.mk (.conv k e cf fe) ty c l) n code (some ⟨.ptr, p⟩) n₁
  | unary {op k e ty c l n code w s v n₁} : LowR X e n code (some ⟨.int w s, v⟩) n₁ → KindR k (.int w s) →
      LowR X (.mk (.unary op k e) ty c l) n
        (code ++ [.instr (.set (⟨n₁⟩ : Temp (.int w s)) (.un (match op with | .neg => .neg | .bitNot => .not) v))])
        (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- A byte swap or bit count: one `set` of its tree (`BitOps.bitExpr?`). -/
  | builtin {b e ty c l n code w s v n₁ r nm fe} : LowR X e n code (some ⟨.int w s, v⟩) n₁ →
      BitOps.bitExpr? b v = some r →
      LowR X (.mk (.builtin b ⟨[e]⟩ nm fe) ty c l) n (code ++ [.instr (.set (⟨n₁⟩ : Temp r.1) r.2)])
        (some ⟨r.1, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- `__builtin_unreachable()`: no code (C has no rule for it). -/
  | unreachable {ty c l n nm fe} : LowR X (.mk (.builtin .unreachable ⟨[]⟩ nm fe) ty c l) n [] none n
  /-- `__builtin_trap()`: the code `trap` (`C.Step.trap`), and no value. -/
  | trap {ty c l n nm fe} : LowR X (.mk (.builtin .trap ⟨[]⟩ nm fe) ty c l) n [.trap] none n
  /-- `__builtin_add_overflow(a, b, p)`, `sub`: the operands, then the
  `set`s of the two-word arithmetic and the store (`Overflow.code`); the
  `_Bool` result is in the last temporary. -/
  | overflow {o a b p ty c l n ca wa sa ea wb sb eb ep n₁ k pq wk sk al es nm fe} :
      C.ovfTarget [a, b, p] = some (k, pq) →
      LowArgs X [a, b, p] n ca [⟨.int wa sa, ea⟩, ⟨.int wb sb, eb⟩, ⟨.ptr, ep⟩] n₁ →
      styOf? X.T pq.ty = some (.int wk sk) → C.alignOf X.T pq.ty = some al →
      Overflow.sets o ea eb wk sk n₁ = some es →
      LowR X (.mk (.builtin (.overflow o) ⟨[a, b, p]⟩ nm fe) ty c l) n (ca ++ Overflow.code n₁ es wk sk (Overflow.rkOff o) ep al)
        (some ⟨.int .b8 false, .temp ⟨n₁ + es.length - 1⟩⟩) (n₁ + es.length)
  /-- The size of `__builtin_memcpy` (`Slice.memcpyLen?`), taken from the
  literal: no code, and the constant as a `size_t`. -/
  | memcpyLen {e n v} : Frontend.Slice.memcpyLen? e = some v →
      LowR X e n [] (some ⟨.int .b64 false, constOf .b64 false v⟩) n
  /-- `__builtin_memcpy(d, s, n)`: the pointers, then the `copy` of the
  constant size; the value is `d`. -/
  | memcpy {d s k ty c l n ca pd ps v n₁ nm fe} : Frontend.Slice.memcpyLen? k = some v →
      LowArgs X [d, s, k] n ca [⟨.ptr, pd⟩, ⟨.ptr, ps⟩, ⟨.int .b64 false, constOf .b64 false v⟩] n₁ →
      LowR X (.mk (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty c l) n (ca ++ [.instr (.copy pd ps (BitVec.ofInt 64 v).toNat)])
        (some ⟨.ptr, pd⟩) n₁
  | logNot {e ty c l n code v n₁ cc cv n₂} : LowR X e n code (some v) n₁ → CondR v n₁ cc cv n₂ →
      LowR X (.mk (.logNot e) ty c l) n (code ++ cc ++ [.instr (.set (⟨n₂⟩ : Temp .cint) (.lnot cv.2.2))])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  /-- A conversion to `_Bool`: as `!`, on the truth value (`condOf`),
  `(v != 0)` converted to the lowered `_Bool`. -/
  | toBool {e ty c l n code v n₁ cc cv n₂ cf fe} : LowR X e n code (some v) n₁ → CondR v n₁ cc cv n₂ →
      LowR X (.mk (.conv .toBool e cf fe) ty c l) n
        (code ++ cc ++ [.instr (.set (⟨n₂⟩ : Temp (.int .b8 false)) (.conv (.cmp .ne cv.2.2 (constOf _ _ 0))))])
        (some ⟨.int .b8 false, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | arith {op k a b ty c l n ca va n₁ cb vb n₂ r fe} : LowR X a n ca (some va) n₁ → LowR X b n₁ cb (some vb) n₂ →
      KindR k va.1 → ArithR op va vb r →
      LowR X (.mk (.arith op k a b fe) ty c l) n (ca ++ cb ++ [.instr (.set (⟨n₂⟩ : Temp r.1) r.2)])
        (some ⟨r.1, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | cmpPtr {op a b ty c l n ca pa n₁ cb pb n₂ fe} : LowR X a n ca (some ⟨.ptr, pa⟩) n₁ →
      LowR X b n₁ cb (some ⟨.ptr, pb⟩) n₂ →
      LowR X (.mk (.cmp op .pointer a b fe) ty c l) n (ca ++ cb ++ [.instr (.ptrCmp ⟨n₂⟩ (cmpOf op) pa pb)])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | cmpInt {op k a b ty c l n ca w s ea n₁ cb eb n₂ fe} : k ≠ .pointer →
      LowR X a n ca (some ⟨.int w s, ea⟩) n₁ → LowR X b n₁ cb (some ⟨.int w s, eb⟩) n₂ →
      LowR X (.mk (.cmp op k a b fe) ty c l) n
        (ca ++ cb ++ [.instr (.set (⟨n₂⟩ : Temp .cint) (.cmp (cmpOf op) ea eb))]) (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | ptrAdd {p i sz sub ty c l n cp vp n₁ ci vi n₂ cx x n₃} : LowR X p n cp (some ⟨.ptr, vp⟩) n₁ →
      LowR X i n₁ ci (some vi) n₂ → PtrAddR vp sz vi sub n₂ cx x n₃ →
      LowR X (.mk (.ptrAdd p i sz sub) ty c l) n (cp ++ ci ++ cx) (some ⟨.ptr, x⟩) n₃
  | ptrDiff {a b sz ty c l n ca pa n₁ cb pb n₂} : LowR X a n ca (some ⟨.ptr, pa⟩) n₁ →
      LowR X b n₁ cb (some ⟨.ptr, pb⟩) n₂ → styOf? X.T ty.ty = some .offset →
      LowR X (.mk (.ptrDiff a b sz) ty c l) n (ca ++ cb ++ [.instr (.ptrDiff ⟨n₂⟩ pa pb sz)])
        (some ⟨.offset, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | logAnd {a b ty c l n ca va n₁ cc cv n₂ cb vb n₃ sb} : LowR X a n ca (some va) n₁ → CondR va n₁ cc cv n₂ →
      LowR X b (n₂ + 1) cb (some vb) n₃ → TruthR ⟨n₂⟩ vb sb →
      LowR X (.mk (.logAnd a b) ty c l) n
        (ca ++ cc ++ [.ite cv.2.2 (seqList (cb ++ [sb])) (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 0)))])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃
  | logOr {a b ty c l n ca va n₁ cc cv n₂ cb vb n₃ sb} : LowR X a n ca (some va) n₁ → CondR va n₁ cc cv n₂ →
      LowR X b (n₂ + 1) cb (some vb) n₃ → TruthR ⟨n₂⟩ vb sb →
      LowR X (.mk (.logOr a b) ty c l) n
        (ca ++ cc ++ [.ite cv.2.2 (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 1))) (seqList (cb ++ [sb]))])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃
  | condVoid {cnd a b ty c l n cc vc n₁ ct cv n₂ ca ra n₃ cb rb n₄} : ty.ty = .void →
      LowR X cnd n cc (some vc) n₁ → CondR vc n₁ ct cv n₂ → LowR X a n₂ ca ra n₃ → LowR X b n₃ cb rb n₄ →
      LowR X (.mk (.cond cnd a b) ty c l) n (cc ++ ct ++ [.ite cv.2.2 (seqList ca) (seqList cb)]) none n₄
  | condVal {cnd a b ty c l n cc vc n₁ ct cv n₂ t ca ea n₃ cb eb n₄} : ty.ty ≠ .void →
      LowR X cnd n cc (some vc) n₁ → CondR vc n₁ ct cv n₂ → styOf? X.T ty.ty = some t →
      LowR X a (n₂ + 1) ca (some ⟨t, ea⟩) n₃ → LowR X b n₃ cb (some ⟨t, eb⟩) n₄ →
      LowR X (.mk (.cond cnd a b) ty c l) n
        (cc ++ ct ++ [.ite cv.2.2 (seqList (ca ++ [.instr (.set (⟨n₂⟩ : Temp t) ea)]))
          (seqList (cb ++ [.instr (.set (⟨n₂⟩ : Temp t) eb)]))])
        (some ⟨t, .temp ⟨n₂⟩⟩) n₄
  | comma {a b ty c l n ca ra n₁ cb rb n₂} : LowR X a n ca ra n₁ → LowR X b n₁ cb rb n₂ →
      LowR X (.mk (.comma a b) ty c l) n (ca ++ cb) rb n₂
  | addrOf {e ty c l n code a n₁} : LowL X e n code a n₁ →
      LowR X (.mk (.addrOf e) ty c l) n code (some ⟨.ptr, a⟩) n₁
  | assign {lv rv ty c l n cl a n₁ t cr v n₂ al} : LowL X lv n cl a n₁ → styOf? X.T lv.ty.ty = some t →
      LowR X rv n₁ cr (some ⟨t, v⟩) n₂ → C.alignOf X.T lv.ty.ty = some al →
      LowR X (.mk (.assign lv rv) ty c l) n (cl ++ cr ++ [.instr (.store a v al)]) (some ⟨t, v⟩) n₂
  | compound {op k lv rv ct tc fc ty c l n cl a n₁ cr vr n₂ wl sl wc sc al er fe} :
      LowL X lv n cl a n₁ → LowR X rv n₁ cr (some vr) n₂ → styOf? X.T lv.ty.ty = some (.int wl sl) →
      styOf? X.T ct.ty = some (.int wc sc) → C.alignOf X.T lv.ty.ty = some al → KindR k (.int wc sc) →
      ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩ →
      LowR X (.mk (.compoundAssign op k lv rv ct tc fc fe) ty c l) n
        (cl ++ cr ++ [.instr (.load (⟨n₂⟩ : Temp (.int wl sl)) a al),
          .instr (.set (⟨n₂ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂⟩ : Temp (.int wl sl))))),
          .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) er),
          .instr (.set (⟨n₂ + 3⟩ : Temp (.int wl sl)) (.conv (.temp (⟨n₂ + 2⟩ : Temp (.int wc sc))))),
          .instr (.store a (.temp (⟨n₂ + 3⟩ : Temp (.int wl sl))) al)])
        (some ⟨.int wl sl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4)
  | ptrCompound {lv i sz sub ty c l n cl a n₁ ci vi n₂ al cx x n₃} :
      LowL X lv n cl a n₁ → LowR X i n₁ ci (some vi) n₂ → C.alignOf X.T lv.ty.ty = some al →
      PtrAddR (.temp ⟨n₂⟩) sz vi sub (n₂ + 1) cx x n₃ →
      LowR X (.mk (.ptrCompoundAssign lv i sz sub) ty c l) n
        (cl ++ ci ++ [.instr (.load (⟨n₂⟩ : Temp .ptr) a al)] ++ cx ++ [.instr (.store a x al)])
        (some ⟨.ptr, x⟩) n₃
  | incDec {pre inc lv k ct ty c l n cl a n₁ wl sl wc sc al fe} :
      LowL X lv n cl a n₁ → styOf? X.T lv.ty.ty = some (.int wl sl) → styOf? X.T ct.ty = some (.int wc sc) →
      C.alignOf X.T lv.ty.ty = some al → KindR k (.int wc sc) →
      LowR X (.mk (.incDec pre inc lv k ct fe) ty c l) n
        (cl ++ [.instr (.load (⟨n₁⟩ : Temp (.int wl sl)) a al),
          .instr (.set (⟨n₁ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₁⟩ : Temp (.int wl sl))))),
          .instr (.set (⟨n₁ + 2⟩ : Temp (.int wc sc))
            (.bin (if inc then .add else .sub) (.temp ⟨n₁ + 1⟩) (constOf wc sc 1))),
          .instr (.set (⟨n₁ + 3⟩ : Temp (.int wl sl)) (.conv (.temp (⟨n₁ + 2⟩ : Temp (.int wc sc))))),
          .instr (.store a (.temp (⟨n₁ + 3⟩ : Temp (.int wl sl))) al)])
        (some (if pre then ⟨.int wl sl, .temp ⟨n₁ + 3⟩⟩ else ⟨.int wl sl, .temp ⟨n₁⟩⟩)) (n₁ + 4)
  | ptrIncDec {pre inc lv sz ty c l n cl a n₁ al} :
      LowL X lv n cl a n₁ → C.alignOf X.T lv.ty.ty = some al →
      LowR X (.mk (.ptrIncDec pre inc lv sz) ty c l) n
        (cl ++ [.instr (.load (⟨n₁⟩ : Temp .ptr) a al),
          .instr (.ptrAdd ⟨n₁ + 1⟩ (.temp ⟨n₁⟩) (constOf .b64 true (if inc then 1 else -1)) sz none),
          .instr (.store a (.temp (⟨n₁ + 1⟩ : Temp .ptr)) al)])
        (some ⟨.ptr, .temp (if pre then ⟨n₁ + 1⟩ else ⟨n₁⟩)⟩) (n₁ + 2)
  /-- A call of a function with no result. -/
  | callVoid {fn args fty ty c l n cc callee n₁ ca vs n₂ sig} :
      CalleeR X fn n cc callee n₁ → LowArgs X args.toList n₁ ca vs n₂ → sigOf? X.T fty = some sig →
      sig.ret = none →
      LowR X (.mk (.call fn args fty) ty c l) n (cc ++ ca ++ [.instr (.call none callee sig vs)]) none n₂
  /-- A call of a function with a result of type `t`. -/
  | callVal {fn args fty ty c l n cc callee n₁ ca vs n₂ sig t} :
      CalleeR X fn n cc callee n₁ → LowArgs X args.toList n₁ ca vs n₂ → sigOf? X.T fty = some sig →
      sig.ret = some t →
      LowR X (.mk (.call fn args fty) ty c l) n
        (cc ++ ca ++ [.instr (.call (some ⟨t, ⟨n₂⟩⟩) callee sig vs)]) (some ⟨t, .temp ⟨n₂⟩⟩) (n₂ + 1)

/-- The callee of a call: a named function directly, any other function
pointer indirectly. -/
inductive CalleeR (X : ECtx) : Ast.Expr → Nat → List St → Callee → Nat → Prop
  | direct {fn f n ln} : directOf fn = some f → C.declLinkage X.P f = some ln →
      CalleeR X fn n [] (.direct (refOf f ln)) n
  | indirect {fn n code p n₁} : directOf fn = none → LowR X fn n code (some ⟨.ptr, p⟩) n₁ →
      CalleeR X fn n code (.indirect p) n₁

/-- `lvalue X e`. -/
inductive LowL (X : ECtx) : Ast.Expr → Nat → List St → Expr .ptr → Nat → Prop
  | local {x ty c l n s} : X.slotOf x = some s → LowL X (.mk (.var (.local x)) ty c l) n [] (.slot s) n
  | global {g ty c l n ln} : C.declLinkage X.P g = some ln →
      LowL X (.mk (.var (.global g)) ty c l) n [] (.sym (refOf g ln)) n
  | deref {e ty c l n code p n₁ sb} : LowR X e n code (some ⟨.ptr, p⟩) n₁ →
      LowL X (.mk (.deref e sb) ty c l) n code p n₁
  /-- A member: its object's address, then `ptrAdd` by the member's
  offset in the unit's composite table (`Red.member`). -/
  | member {e c i ty cat l n code p n₁ mb} : LowL X e n code p n₁ →
      C.memberOf X.P.composites c i = some mb →
      LowL X (.mk (.member e c i) ty cat l) n
        (code ++ [.instr (.ptrAdd ⟨n₁⟩ p (constOf .b64 true mb.offset) 1 (memberWhole X.P.composites c))])
        (.temp ⟨n₁⟩) (n₁ + 1)

/-- `rvalueList X es`. -/
inductive LowArgs (X : ECtx) : List Ast.Expr → Nat → List St → List AExpr → Nat → Prop
  | nil {n} : LowArgs X [] n [] [] n
  | cons {e es n c v n₁ cs vs n₂} : LowR X e n c (some v) n₁ → LowArgs X es n₁ cs vs n₂ →
      LowArgs X (e :: es) n (c ++ cs) (v :: vs) n₂
end

end VerifiedCC.Proof.Lower
