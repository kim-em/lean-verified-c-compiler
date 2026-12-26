/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Lower

/-!
# The code the lowering emits, as relations

`Lower.correct` relates each step of the lowered code to steps of the C
semantics, so it needs to know what code each construct lowers to.
`LowRAt X fl e n code r n'` says that `code`, a result `r` and a next
fresh temporary `n'` are a way of lowering the expression `e` as a value
from fresh temporary `n` at flag `fl`. The direction proved is from the
lowering to the relation: every successful run of `rvalue X e fl` is
described by some witness (`rvalue_inv`). A witness need not be what a
standalone `rvalue` run emits: `memcpyLen` describes a
`__builtin_memcpy` size such as `(unsigned long)16` as a constant with no
code, as the builtin's lowering does, though `rvalue` on its own emits a
conversion `set` for that cast; `LowLAt` is the same for designators
(`lvalue`), `LowArgsAt` for argument lists. The flag `fl` is the
lowering's `floats`: the constructors of the floats slice's nodes are at
`true` only, so a case analysis of `LowR := LowRAt false` (the lowering
`lower` runs) has none of them. The constructors follow
`rvalueNode` and `lvalueNode` case by case; `CodeInv.lean` proves that
every successful lowering is described by them (`rvalue_inv`,
`lvalue_inv`, `list_inv`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

abbrev St := Lc.Stmt

/-- `condOf`: the integer a scalar branches on; with `floats`, also a
floating value, through `ftruth` (no code). -/
inductive CondRAt : Bool → AExpr → Nat → List St → ((w : Bits) × (s : Bool) × Expr (.int w s)) → Nat → Prop
  | int {fl w s e n} : CondRAt fl ⟨.int w s, e⟩ n [] ⟨w, s, e⟩ n
  | ptr {fl p n} : CondRAt fl ⟨.ptr, p⟩ n [.instr (.ptrTruth ⟨n⟩ p)] ⟨.b32, true, .temp ⟨n⟩⟩ (n + 1)
  | flt {f x n} : CondRAt true ⟨.flt f, x⟩ n [] ⟨.b32, true, .ftruth x⟩ n

/-- `condOf` without `floats`. -/
abbrev CondR := CondRAt false

/-- `truthInto x v`; with `floats`, also of a floating value. -/
inductive TruthRAt (x : Temp .cint) : Bool → AExpr → St → Prop
  | int {fl w s e} : TruthRAt x fl ⟨.int w s, e⟩ (.instr (.set x (.cmp .ne e (constOf w s 0))))
  | ptr {fl p} : TruthRAt x fl ⟨.ptr, p⟩ (.instr (.ptrTruth x p))
  | flt {f e} : TruthRAt x true ⟨.flt f, e⟩ (.instr (.set x (.ftruth e)))

/-- `truthInto x v` without `floats`. -/
abbrev TruthR (x : Temp .cint) := TruthRAt x false

/-- `fltConvFresh t v` from fresh temporary `n`: its one instruction, an
integer to a floating type (`itof`), a floating value to an integer type
(`ftoi`), or between floating formats (`fconv`); the result is
`⟨t, .temp ⟨n⟩⟩`, the next fresh temporary `n + 1`. -/
inductive FltConvR : AExpr → Sty → Nat → St → Prop
  | itof {w s x f n} : FltConvR ⟨.int w s, x⟩ (.flt f) n (.instr (.set (⟨n⟩ : Temp (.flt f)) (.itof x)))
  | ftoi {f x w s n} : FltConvR ⟨.flt f, x⟩ (.int w s) n (.instr (.set (⟨n⟩ : Temp (.int w s)) (.ftoi x)))
  | fconv {f x f' n} : FltConvR ⟨.flt f, x⟩ (.flt f') n (.instr (.fconv (⟨n⟩ : Temp (.flt f')) x))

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
  | .mk (.conv .functionDecay (.mk (.var (.global f)) _ _ _) _ _ _) _ _ _ => some f
  | _ => none

/-- A call through a pointer to a function (fn-ptr F3a) is through a
prototyped type, or (fn-ptr F3e) through one without a prototype that
`Slice.unprotoIndirectOk` takes (`Slice.unprotoCallOk` of a callee that
is not a named function). -/
theorem unprotoCallOk_indirect {fs fn fty args} (h : Frontend.Slice.unprotoCallOk fs fn fty args = true)
    (hd : directOf fn = none) :
    fty.prototyped = true ∨ Frontend.Slice.unprotoIndirectOk fty args = true := by
  unfold Frontend.Slice.unprotoCallOk at h
  split at h
  · simp [directOf] at hd
  · simpa using h

/-- A structure the lowering of an assignment copies (`rvalueNode`): one
the slice assigns (`Slice.copyOk`), of size `sz`. -/
def AggCopy (X : ECtx) (k sz : Nat) : Prop :=
  Frontend.Slice.copyOk X.P.composites X.P.enums k = true ∧ C.objSize X.T X.P.composites X.P.enums (.composite k) = some sz

mutual
/-- `rvalue X e`, from fresh temporary `n`: emits `code`, returns `r`,
next fresh temporary `n'`. -/
inductive LowRAt (X : ECtx) : Bool → Ast.Expr → Nat → List St → Option AExpr → Nat → Prop
  | intConst {fl v ty c l w s n} : styOf? X.P.enums X.T ty.ty fl = some (.int w s) →
      LowRAt X fl (.mk (.intConst v) ty c l) n [] (some ⟨.int w s, constOf w s v⟩) n
  | sizeofType {fl t v e ty c l w s n} : styOf? X.P.enums X.T ty.ty fl = some (.int w s) →
      LowRAt X fl (.mk (.sizeofType t v e) ty c l) n [] (some ⟨.int w s, constOf w s v⟩) n
  | alignofType {fl t v e ty c l w s n} : styOf? X.P.enums X.T ty.ty fl = some (.int w s) →
      LowRAt X fl (.mk (.alignofType t v e) ty c l) n [] (some ⟨.int w s, constOf w s v⟩) n
  | load {fl e ty c l n code a n₁ t al cf fe rp} : LowLAt X fl e n code a n₁ → styOf? X.P.enums X.T ty.ty fl = some t →
      C.alignOf X.T X.P.enums e.ty.ty = some al → e.ty.quals.volatile = false →
      (convKind X e cf = .entry → ∃ s, a = .slot s) →
      LowRAt X fl (.mk (.conv .lvalue e cf fe rp) ty c l) n (code ++ [.instr (.load (⟨n₁⟩ : Temp t) a al (convKind X e cf))])
        (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | arrayDecay {fl e ty c l n code a n₁ cf fe rp} : LowLAt X fl e n code a n₁ →
      LowRAt X fl (.mk (.conv .arrayDecay e cf fe rp) ty c l) n code (some ⟨.ptr, a⟩) n₁
  | funDecay {fl e ty c l n code a n₁ cf fe rp} : LowLAt X fl e n code a n₁ →
      LowRAt X fl (.mk (.conv .functionDecay e cf fe rp) ty c l) n code (some ⟨.ptr, a⟩) n₁
  | toVoid {fl e ty c l n code r n₁ cf fe rp} : LowRAt X fl e n code r n₁ → LowRAt X fl (.mk (.conv .toVoid e cf fe rp) ty c l) n code none n₁
  | nullPtr {fl e ty c l n code r n₁ cf fe rp} : LowRAt X fl e n code r n₁ → (∀ p, r ≠ some ⟨.ptr, p⟩) →
      LowRAt X fl (.mk (.conv .nullToPointer e cf fe rp) ty c l) n code (some ⟨.ptr, .null⟩) n₁
  /-- A null pointer constant of pointer type is kept (`C.Conv.nullPtr`). -/
  | nullKeep {fl e ty c l n code p n₁ cf fe rp} : LowRAt X fl e n code (some ⟨.ptr, p⟩) n₁ →
      LowRAt X fl (.mk (.conv .nullToPointer e cf fe rp) ty c l) n code (some ⟨.ptr, p⟩) n₁
  | ptrPtr {fl e ty c l n code p n₁ cf fe rp} : LowRAt X fl e n code (some ⟨.ptr, p⟩) n₁ →
      LowRAt X fl (.mk (.conv .pointerToPointer e cf fe rp) ty c l) n code (some ⟨.ptr, p⟩) n₁
  | ptrToInt {fl e ty c l n code p n₁ w s cf fe rp} : LowRAt X fl e n code (some ⟨.ptr, p⟩) n₁ → styOf? X.P.enums X.T ty.ty fl = some (.int w s) →
      LowRAt X fl (.mk (.conv .pointerToInt e cf fe rp) ty c l) n (code ++ [.instr (.ptrToInt (⟨n₁⟩ : Temp (.int w s)) p)])
        (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | intToPtr {fl e ty c l n code w s v n₁ cf fe rp} : LowRAt X fl e n code (some ⟨.int w s, v⟩) n₁ →
      LowRAt X fl (.mk (.conv .intToPointer e cf fe rp) ty c l) n (code ++ [.instr (.intToPtr ⟨n₁⟩ v)])
        (some ⟨.ptr, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- An integer conversion (promotions, usual arithmetic conversions,
  default argument promotions, assignment conversions, casts). -/
  | convInt {fl k e ty c l n code w s v n₁ w' s' cf fe rp} :
      (k = .intPromotion ∨ k = .usualArith ∨ k = .defaultArgPromotion ∨ k = .assign ∨ k = .cast) →
      LowRAt X fl e n code (some ⟨.int w s, v⟩) n₁ → styOf? X.P.enums X.T ty.ty fl = some (.int w' s') →
      LowRAt X fl (.mk (.conv k e cf fe rp) ty c l) n (code ++ [.instr (.set (⟨n₁⟩ : Temp (.int w' s')) (.conv v))])
        (some ⟨.int w' s', .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- The same kinds between pointer types: no code. -/
  | convPtr {fl k e ty c l n code p n₁ cf fe rp} :
      (k = .intPromotion ∨ k = .usualArith ∨ k = .defaultArgPromotion ∨ k = .assign ∨ k = .cast) →
      LowRAt X fl e n code (some ⟨.ptr, p⟩) n₁ → styOf? X.P.enums X.T ty.ty fl = some .ptr →
      LowRAt X fl (.mk (.conv k e cf fe rp) ty c l) n code (some ⟨.ptr, p⟩) n₁
  | unary {fl op k e ty c l n code w s v n₁} : LowRAt X fl e n code (some ⟨.int w s, v⟩) n₁ → KindR k (.int w s) →
      LowRAt X fl (.mk (.unary op k e) ty c l) n
        (code ++ [.instr (.set (⟨n₁⟩ : Temp (.int w s)) (.un (match op with | .neg => .neg | .bitNot => .not) v))])
        (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- A byte swap or bit count: one `set` of its tree (`BitOps.bitExpr?`). -/
  | builtin {fl b e ty c l n code w s v n₁ r nm fe} : LowRAt X fl e n code (some ⟨.int w s, v⟩) n₁ →
      BitOps.bitExpr? b v = some r →
      LowRAt X fl (.mk (.builtin b ⟨[e]⟩ nm fe) ty c l) n (code ++ [.instr (.set (⟨n₁⟩ : Temp r.1) r.2)])
        (some ⟨r.1, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- `__builtin_va_start(ap, ..)` (`Red.vaStart`): the pointer, then the
  `vaStart` through it; no value. -/
  | vaStart {fl e ty c l n code p n₁ nm fe} : LowRAt X fl e n code (some ⟨.ptr, p⟩) n₁ →
      LowRAt X fl (.mk (.builtin .vaStart ⟨[e]⟩ nm fe) ty c l) n (code ++ [.instr (.vaStart p)]) none n₁
  /-- `__builtin_va_end(ap)` (`Red.vaEnd`): the pointer, then the `vaEnd`
  through it; no value. -/
  | vaEnd {fl e ty c l n code p n₁ nm fe} : LowRAt X fl e n code (some ⟨.ptr, p⟩) n₁ →
      LowRAt X fl (.mk (.builtin .vaEnd ⟨[e]⟩ nm fe) ty c l) n (code ++ [.instr (.vaEnd p)]) none n₁
  /-- `__builtin_va_copy(dest, src)` (`Red.vaCopy`): the two pointers, then
  the `vaCopy` through them; no value. -/
  | vaCopy {fl d s ty c l n ca pd ps n₁ nm fe} :
      LowArgsAt X fl [d, s] n ca [⟨.ptr, pd⟩, ⟨.ptr, ps⟩] n₁ →
      LowRAt X fl (.mk (.builtin .vaCopy ⟨[d, s]⟩ nm fe) ty c l) n (ca ++ [.instr (.vaCopy pd ps)]) none n₁
  /-- `va_arg(ap, T)` (`Red.vaArgReg`, `vaArgOvf`, `vaArgSse`,
  `vaArgSseOvf`): the pointer, then the `vaArg` through it at `T`'s IR
  type, for a `T` of one eightbyte (`vaArgTyOk`). -/
  | vaArg {fl e ty c l n code p n₁ t} : styOf? X.P.enums X.T ty.ty fl = some t → vaArgTyOk (C.vaTy X.P.enums ty.ty) = true →
      LowRAt X fl e n code (some ⟨.ptr, p⟩) n₁ →
      LowRAt X fl (.mk (.vaArg e) ty c l) n (code ++ [.instr (.vaArg (⟨n₁⟩ : Temp t) p (isFnPtr ty.ty))])
        (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- `__builtin_unreachable()`: no code (C has no rule for it). -/
  | unreachable {fl ty c l n nm fe} : LowRAt X fl (.mk (.builtin .unreachable ⟨[]⟩ nm fe) ty c l) n [] none n
  /-- `__builtin_trap()`: the code `trap` (`C.Step.trap`), and no value. -/
  | trap {fl ty c l n nm fe} : LowRAt X fl (.mk (.builtin .trap ⟨[]⟩ nm fe) ty c l) n [.trap] none n
  /-- `__builtin_add_overflow(a, b, p)`, `sub`: the operands, then the
  `set`s of the two-word arithmetic and the store (`Overflow.code`); the
  `_Bool` result is in the last temporary. -/
  | overflow {fl o a b p ty c l n ca wa sa ea wb sb eb ep n₁ k pq wk sk al es nm fe} :
      C.ovfTarget [a, b, p] = some (k, pq) →
      LowArgsAt X fl [a, b, p] n ca [⟨.int wa sa, ea⟩, ⟨.int wb sb, eb⟩, ⟨.ptr, ep⟩] n₁ →
      styOf? X.P.enums X.T pq.ty fl = some (.int wk sk) → C.alignOf X.T X.P.enums pq.ty = some al →
      Overflow.sets o ea eb wk sk n₁ = some es →
      LowRAt X fl (.mk (.builtin (.overflow o) ⟨[a, b, p]⟩ nm fe) ty c l) n (ca ++ Overflow.code n₁ es wk sk (Overflow.rkOff o) ep al)
        (some ⟨.int .b8 false, .temp ⟨n₁ + es.length - 1⟩⟩) (n₁ + es.length)
  /-- The size of `__builtin_memcpy` (`Slice.memcpyLen?`), taken from the
  literal: no code, and the constant as a `size_t`. -/
  | memcpyLen {fl e n v} : Frontend.Slice.memcpyLen? X.P.enums e = some v →
      LowRAt X fl e n [] (some ⟨.int .b64 false, constOf .b64 false v⟩) n
  /-- `__builtin_memcpy(d, s, n)`: the pointers, then the `copy` of the
  constant size; the value is `d`. -/
  | memcpy {fl d s k ty c l n ca pd ps v n₁ nm fe} : Frontend.Slice.memcpyLen? X.P.enums k = some v →
      LowArgsAt X fl [d, s, k] n ca [⟨.ptr, pd⟩, ⟨.ptr, ps⟩, ⟨.int .b64 false, constOf .b64 false v⟩] n₁ →
      LowRAt X fl (.mk (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty c l) n (ca ++ [.instr (.copy pd ps (BitVec.ofInt 64 v).toNat [])])
        (some ⟨.ptr, pd⟩) n₁
  | logNot {fl e ty c l n code v n₁ cc cv n₂} : LowRAt X fl e n code (some v) n₁ → CondRAt fl v n₁ cc cv n₂ →
      LowRAt X fl (.mk (.logNot e) ty c l) n (code ++ cc ++ [.instr (.set (⟨n₂⟩ : Temp .cint) (.lnot cv.2.2))])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  /-- A conversion to `_Bool`: as `!`, on the truth value (`condOf`),
  `(v != 0)` converted to the lowered `_Bool`. -/
  | toBool {fl e ty c l n code v n₁ cc cv n₂ cf fe rp} : LowRAt X fl e n code (some v) n₁ → CondRAt fl v n₁ cc cv n₂ →
      LowRAt X fl (.mk (.conv .toBool e cf fe rp) ty c l) n
        (code ++ cc ++ [.instr (.set (⟨n₂⟩ : Temp (.int .b8 false)) (.conv (.cmp .ne cv.2.2 (constOf _ _ 0))))])
        (some ⟨.int .b8 false, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | arith {fl op k a b ty c l n ca va n₁ cb vb n₂ r fe} : LowRAt X fl a n ca (some va) n₁ → LowRAt X fl b n₁ cb (some vb) n₂ →
      KindR k va.1 → ArithR op va vb r →
      LowRAt X fl (.mk (.arith op k a b fe) ty c l) n (ca ++ cb ++ [.instr (.set (⟨n₂⟩ : Temp r.1) r.2)])
        (some ⟨r.1, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | cmpPtr {fl op a b ty c l n ca pa n₁ cb pb n₂ fe} : LowRAt X fl a n ca (some ⟨.ptr, pa⟩) n₁ →
      LowRAt X fl b n₁ cb (some ⟨.ptr, pb⟩) n₂ →
      LowRAt X fl (.mk (.cmp op .pointer a b fe) ty c l) n (ca ++ cb ++ [.instr (.ptrCmp ⟨n₂⟩ (cmpOf op) pa pb)])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | cmpInt {fl op k a b ty c l n ca w s ea n₁ cb eb n₂ fe} : k ≠ .pointer →
      LowRAt X fl a n ca (some ⟨.int w s, ea⟩) n₁ → LowRAt X fl b n₁ cb (some ⟨.int w s, eb⟩) n₂ →
      LowRAt X fl (.mk (.cmp op k a b fe) ty c l) n
        (ca ++ cb ++ [.instr (.set (⟨n₂⟩ : Temp .cint) (.cmp (cmpOf op) ea eb))]) (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | ptrAdd {fl p i sz sub ty c l n cp vp n₁ ci vi n₂ cx x n₃} : LowRAt X fl p n cp (some ⟨.ptr, vp⟩) n₁ →
      LowRAt X fl i n₁ ci (some vi) n₂ → PtrAddR vp sz vi sub n₂ cx x n₃ →
      LowRAt X fl (.mk (.ptrAdd p i sz sub) ty c l) n (cp ++ ci ++ cx) (some ⟨.ptr, x⟩) n₃
  | ptrDiff {fl a b sz ty c l n ca pa n₁ cb pb n₂} : LowRAt X fl a n ca (some ⟨.ptr, pa⟩) n₁ →
      LowRAt X fl b n₁ cb (some ⟨.ptr, pb⟩) n₂ → styOf? X.P.enums X.T ty.ty fl = some .offset →
      LowRAt X fl (.mk (.ptrDiff a b sz) ty c l) n (ca ++ cb ++ [.instr (.ptrDiff ⟨n₂⟩ pa pb sz)])
        (some ⟨.offset, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | logAnd {fl a b ty c l n ca va n₁ cc cv n₂ cb vb n₃ sb} : LowRAt X fl a n ca (some va) n₁ → CondRAt fl va n₁ cc cv n₂ →
      LowRAt X fl b (n₂ + 1) cb (some vb) n₃ → TruthRAt ⟨n₂⟩ fl vb sb →
      LowRAt X fl (.mk (.logAnd a b) ty c l) n
        (ca ++ cc ++ [.ite cv.2.2 (seqList (cb ++ [sb])) (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 0)))])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃
  | logOr {fl a b ty c l n ca va n₁ cc cv n₂ cb vb n₃ sb} : LowRAt X fl a n ca (some va) n₁ → CondRAt fl va n₁ cc cv n₂ →
      LowRAt X fl b (n₂ + 1) cb (some vb) n₃ → TruthRAt ⟨n₂⟩ fl vb sb →
      LowRAt X fl (.mk (.logOr a b) ty c l) n
        (ca ++ cc ++ [.ite cv.2.2 (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 1))) (seqList (cb ++ [sb]))])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃
  | condVoid {fl cnd a b ty c l n cc vc n₁ ct cv n₂ ca ra n₃ cb rb n₄} : ty.ty = .void →
      LowRAt X fl cnd n cc (some vc) n₁ → CondRAt fl vc n₁ ct cv n₂ → LowRAt X fl a n₂ ca ra n₃ → LowRAt X fl b n₃ cb rb n₄ →
      LowRAt X fl (.mk (.cond cnd a b) ty c l) n (cc ++ ct ++ [.ite cv.2.2 (seqList ca) (seqList cb)]) none n₄
  | condVal {fl cnd a b ty c l n cc vc n₁ ct cv n₂ t ca ea n₃ cb eb n₄} : ty.ty ≠ .void →
      LowRAt X fl cnd n cc (some vc) n₁ → CondRAt fl vc n₁ ct cv n₂ → styOf? X.P.enums X.T ty.ty fl = some t →
      LowRAt X fl a (n₂ + 1) ca (some ⟨t, ea⟩) n₃ → LowRAt X fl b n₃ cb (some ⟨t, eb⟩) n₄ →
      LowRAt X fl (.mk (.cond cnd a b) ty c l) n
        (cc ++ ct ++ [.ite cv.2.2 (seqList (ca ++ [.instr (.set (⟨n₂⟩ : Temp t) ea)]))
          (seqList (cb ++ [.instr (.set (⟨n₂⟩ : Temp t) eb)]))])
        (some ⟨t, .temp ⟨n₂⟩⟩) n₄
  | comma {fl a b ty c l n ca ra n₁ cb rb n₂} : LowRAt X fl a n ca ra n₁ → LowRAt X fl b n₁ cb rb n₂ →
      LowRAt X fl (.mk (.comma a b) ty c l) n (ca ++ cb) rb n₂
  | addrOf {fl e ty c l n code a n₁} : LowLAt X fl e n code a n₁ →
      LowRAt X fl (.mk (.addrOf e) ty c l) n code (some ⟨.ptr, a⟩) n₁
  | assign {fl lv rv ty c l n cl a n₁ t cr v n₂ al} : LowLAt X fl lv n cl a n₁ → styOf? X.P.enums X.T lv.ty.ty fl = some t →
      LowRAt X fl rv n₁ cr (some ⟨t, v⟩) n₂ → C.alignOf X.T X.P.enums lv.ty.ty = some al → lv.ty.quals.volatile = false →
      LowRAt X fl (.mk (.assign lv rv) ty c l) n (cl ++ cr ++ [.instr (.store a v al)]) (some ⟨t, v⟩) n₂
  /-- A structure assignment `lv = e` (`e` under its lvalue conversion,
  `Red.loadAgg`, then `Red.assignAgg`): the two addresses, then the `copy`
  of the structure's size. No result: `Typed` admits it only where its
  value is discarded. -/
  | assignAgg {fl lv rv e cf fe rp rty c' l' ty c l n cl a n₁ ce b n₂ k sz} : rv = .mk (.conv .lvalue e cf fe rp) rty c' l' →
      lv.ty.ty = .composite k → LowLAt X fl lv n cl a n₁ → LowLAt X fl e n₁ ce b n₂ →
      AggCopy X k sz →
      LowRAt X fl (.mk (.assign lv rv) ty c l) n (cl ++ ce ++ [.instr (.copy a b sz (Compile.aggPad X.T X.P.composites X.P.enums k sz))]) none n₂
  | compound {fl op k lv rv ct tc fc ty c l n cl a n₁ cr vr n₂ wl sl wc sc al er fe} :
      LowLAt X fl lv n cl a n₁ → LowRAt X fl rv n₁ cr (some vr) n₂ → styOf? X.P.enums X.T lv.ty.ty fl = some (.int wl sl) →
      styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) → C.alignOf X.T X.P.enums lv.ty.ty = some al → KindR k (.int wc sc) →
      ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩ →
      LowRAt X fl (.mk (.compoundAssign op k lv rv ct tc fc fe) ty c l) n
        (cl ++ cr ++ [.instr (.load (⟨n₂⟩ : Temp (.int wl sl)) a al (readKind X.T X.P.enums lv.ty)),
          .instr (.set (⟨n₂ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂⟩ : Temp (.int wl sl))))),
          .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) er),
          .instr (.set (⟨n₂ + 3⟩ : Temp (.int wl sl)) (.conv (.temp (⟨n₂ + 2⟩ : Temp (.int wc sc))))),
          .instr (.store a (.temp (⟨n₂ + 3⟩ : Temp (.int wl sl))) al)])
        (some ⟨.int wl sl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4)
  | ptrCompound {fl lv i sz sub ty c l n cl a n₁ ci vi n₂ al cx x n₃} :
      LowLAt X fl lv n cl a n₁ → LowRAt X fl i n₁ ci (some vi) n₂ → C.alignOf X.T X.P.enums lv.ty.ty = some al →
      PtrAddR (.temp ⟨n₂⟩) sz vi sub (n₂ + 1) cx x n₃ →
      LowRAt X fl (.mk (.ptrCompoundAssign lv i sz sub) ty c l) n
        (cl ++ ci ++ [.instr (.load (⟨n₂⟩ : Temp .ptr) a al .char)] ++ cx ++ [.instr (.store a x al)])
        (some ⟨.ptr, x⟩) n₃
  | incDec {fl pre inc lv k ct ty c l n cl a n₁ wl sl wc sc al fe} :
      LowLAt X fl lv n cl a n₁ → styOf? X.P.enums X.T lv.ty.ty fl = some (.int wl sl) → styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) →
      C.alignOf X.T X.P.enums lv.ty.ty = some al → KindR k (.int wc sc) →
      LowRAt X fl (.mk (.incDec pre inc lv k ct fe) ty c l) n
        (cl ++ [.instr (.load (⟨n₁⟩ : Temp (.int wl sl)) a al (readKind X.T X.P.enums lv.ty)),
          .instr (.set (⟨n₁ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₁⟩ : Temp (.int wl sl))))),
          .instr (.set (⟨n₁ + 2⟩ : Temp (.int wc sc))
            (.bin (if inc then .add else .sub) (.temp ⟨n₁ + 1⟩) (constOf wc sc 1))),
          .instr (.set (⟨n₁ + 3⟩ : Temp (.int wl sl)) (.conv (.temp (⟨n₁ + 2⟩ : Temp (.int wc sc))))),
          .instr (.store a (.temp (⟨n₁ + 3⟩ : Temp (.int wl sl))) al)])
        (some (if pre then ⟨.int wl sl, .temp ⟨n₁ + 3⟩⟩ else ⟨.int wl sl, .temp ⟨n₁⟩⟩)) (n₁ + 4)
  | ptrIncDec {fl pre inc lv sz ty c l n cl a n₁ al} :
      LowLAt X fl lv n cl a n₁ → C.alignOf X.T X.P.enums lv.ty.ty = some al →
      LowRAt X fl (.mk (.ptrIncDec pre inc lv sz) ty c l) n
        (cl ++ [.instr (.load (⟨n₁⟩ : Temp .ptr) a al .char),
          .instr (.ptrAdd ⟨n₁ + 1⟩ (.temp ⟨n₁⟩) (constOf .b64 true (if inc then 1 else -1)) sz none),
          .instr (.store a (.temp (⟨n₁ + 1⟩ : Temp .ptr)) al)])
        (some ⟨.ptr, .temp (if pre then ⟨n₁ + 1⟩ else ⟨n₁⟩)⟩) (n₁ + 2)
  -- Milestone 9 (docs/design/VLA.md section 4.1, PR 2a): the variably
  -- modified nodes. `Typed` admits them only with its `vla` flag, so the
  -- proofs at `vla := false` dismiss them (`VlaTyped.lean`).
  /-- `sizeof` of a variable length array type (`Red.vlaSizeof`): its
  canonical size's lowering. -/
  | vlaSizeof {fl t sz ty c l n code r n₁} : LowRAt X fl sz n code r n₁ →
      LowRAt X fl (.mk (.vlaSizeof t sz) ty c l) n code r n₁
  /-- A type name's bound (`Red.vlaBoundL`, `Red.vlaBoundR`): the bound,
  the `init` of its hidden `size_t` object (`boundInit`), then `rest`. -/
  | vlaBoundExpr {fl x sz rest ty c l n cs w s e n₁ sl al cr r n₂} :
      LowRAt X fl sz n cs (some ⟨.int w s, e⟩) n₁ → X.slotOf x = some sl →
      C.alignOf X.T X.P.enums (.int X.T.sizeT) = some al → LowRAt X fl rest n₁ cr r n₂ →
      LowRAt X fl (.mk (.vlaBoundExpr x sz rest) ty c l) n
        (cs ++ [.instr (.init (.slot sl) (.conv e : Expr .size) al)] ++ cr) r n₂
  /-- Pointer plus or minus an integer on a pointer to a variable length
  array (`Red.vmPtrAdd`): the operands, the element size
  (`Red.vmStride`), then `ptrAddDyn`. -/
  | vmPtrAdd {fl p i sz sub ty c l n cp vp n₁ ci w s ei n₂ cs es n₃} :
      LowRAt X fl p n cp (some ⟨.ptr, vp⟩) n₁ → LowRAt X fl i n₁ ci (some ⟨.int w s, ei⟩) n₂ →
      LowRAt X fl sz n₂ cs (some ⟨.size, es⟩) n₃ →
      LowRAt X fl (.mk (.vmPtrAdd p i sz sub) ty c l) n
        (cp ++ ci ++ cs ++ [.instr (.ptrAddDyn ⟨n₃⟩ vp ei sub es)]) (some ⟨.ptr, .temp ⟨n₃⟩⟩) (n₃ + 1)
  /-- A difference of pointers to a variable length array
  (`Red.vmPtrDiff`): the operands, the element size, then `ptrDiffDyn`. -/
  | vmPtrDiff {fl a b sz ty c l n ca pa n₁ cb pb n₂ cs es n₃} : LowRAt X fl a n ca (some ⟨.ptr, pa⟩) n₁ →
      LowRAt X fl b n₁ cb (some ⟨.ptr, pb⟩) n₂ → LowRAt X fl sz n₂ cs (some ⟨.size, es⟩) n₃ →
      styOf? X.P.enums X.T ty.ty fl = some .offset →
      LowRAt X fl (.mk (.vmPtrDiff a b sz) ty c l) n (ca ++ cb ++ cs ++ [.instr (.ptrDiffDyn ⟨n₃⟩ pa pb es)])
        (some ⟨.offset, .temp ⟨n₃⟩⟩) (n₃ + 1)
  /-- `+=` or `-=` on a pointer to a variable length array
  (`Red.vmPtrCompound`): the designator, the index, the element size
  (`Red.vmCompoundStride`), then the read, `ptrAddDyn` and the write. -/
  | vmPtrCompound {fl lv i sz sub ty c l n cl a n₁ ci w s ei n₂ cs es n₃ al} : lv.ty.quals.volatile = false →
      LowLAt X fl lv n cl a n₁ → LowRAt X fl i n₁ ci (some ⟨.int w s, ei⟩) n₂ →
      LowRAt X fl sz n₂ cs (some ⟨.size, es⟩) n₃ → C.alignOf X.T X.P.enums lv.ty.ty = some al →
      LowRAt X fl (.mk (.vmPtrCompoundAssign lv i sz sub) ty c l) n
        (cl ++ ci ++ cs ++ [.instr (.load (⟨n₃⟩ : Temp .ptr) a al .char),
          .instr (.ptrAddDyn ⟨n₃ + 1⟩ (.temp ⟨n₃⟩) ei sub es),
          .instr (.store a (.temp (⟨n₃ + 1⟩ : Temp .ptr)) al)])
        (some ⟨.ptr, .temp ⟨n₃ + 1⟩⟩) (n₃ + 2)
  /-- `++` or `--` on a pointer to a variable length array
  (`Red.vmPtrIncDec`): the designator, the element size
  (`Red.vmIncDecStride`), then the read, `ptrAddDyn` by one and the
  write. -/
  | vmPtrIncDec {fl pre inc lv sz ty c l n cl a n₁ cs es n₂ al} : lv.ty.quals.volatile = false →
      LowLAt X fl lv n cl a n₁ → LowRAt X fl sz n₁ cs (some ⟨.size, es⟩) n₂ →
      C.alignOf X.T X.P.enums lv.ty.ty = some al →
      LowRAt X fl (.mk (.vmPtrIncDec pre inc lv sz) ty c l) n
        (cl ++ cs ++ [.instr (.load (⟨n₂⟩ : Temp .ptr) a al .char),
          .instr (.ptrAddDyn ⟨n₂ + 1⟩ (.temp ⟨n₂⟩) (constOf .b32 true 1) (!inc) es),
          .instr (.store a (.temp (⟨n₂ + 1⟩ : Temp .ptr)) al)])
        (some ⟨.ptr, .temp (if pre then ⟨n₂ + 1⟩ else ⟨n₂⟩)⟩) (n₂ + 2)
  -- Volatile part (c), c-2a-iii: the accesses through a volatile lvalue
  -- (`Lower.ldInstr`, `Lower.stInstr`): as `load`, `assign`, `compound`,
  -- `ptrCompound`, `incDec` and `ptrIncDec`, with `vload` and `vstore`,
  -- of the types `Lower.volOk` admits.
  /-- A read through a volatile lvalue (`C.VolStep.load`). -/
  | vload {fl e ty c l n code a n₁ t al cf fe rp} : LowLAt X fl e n code a n₁ → styOf? X.P.enums X.T ty.ty fl = some t →
      C.alignOf X.T X.P.enums e.ty.ty = some al → e.ty.quals.volatile = true → volOk t (readKind X.T X.P.enums e.ty) = true →
      LowRAt X fl (.mk (.conv .lvalue e cf fe rp) ty c l) n (code ++ [.instr (.vload (⟨n₁⟩ : Temp t) a al (readKind X.T X.P.enums e.ty))])
        (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- A simple assignment to a volatile lvalue (`C.VolStep.store`). -/
  | vassign {fl lv rv ty c l n cl a n₁ t cr v n₂ al} : LowLAt X fl lv n cl a n₁ → styOf? X.P.enums X.T lv.ty.ty fl = some t →
      LowRAt X fl rv n₁ cr (some ⟨t, v⟩) n₂ → C.alignOf X.T X.P.enums lv.ty.ty = some al → lv.ty.quals.volatile = true →
      volOk t (readKind X.T X.P.enums lv.ty) = true →
      LowRAt X fl (.mk (.assign lv rv) ty c l) n (cl ++ cr ++ [.instr (.vstore a v al)]) (some ⟨t, v⟩) n₂
  /-- A compound assignment to a volatile integer lvalue (`C.VolRMW.compound`):
  the right operand, then the read, the computation and the write. -/
  | vcompound {fl op k lv rv ct tc fc ty c l n cl a n₁ cr vr n₂ wl sl wc sc al er fe} :
      LowLAt X fl lv n cl a n₁ → LowRAt X fl rv n₁ cr (some vr) n₂ → styOf? X.P.enums X.T lv.ty.ty fl = some (.int wl sl) →
      styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) → C.alignOf X.T X.P.enums lv.ty.ty = some al → KindR k (.int wc sc) →
      ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩ → lv.ty.quals.volatile = true →
      LowRAt X fl (.mk (.compoundAssign op k lv rv ct tc fc fe) ty c l) n
        (cl ++ cr ++ [.instr (.vload (⟨n₂⟩ : Temp (.int wl sl)) a al (readKind X.T X.P.enums lv.ty)),
          .instr (.set (⟨n₂ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂⟩ : Temp (.int wl sl))))),
          .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) er),
          .instr (.set (⟨n₂ + 3⟩ : Temp (.int wl sl)) (.conv (.temp (⟨n₂ + 2⟩ : Temp (.int wc sc))))),
          .instr (.vstore a (.temp (⟨n₂ + 3⟩ : Temp (.int wl sl))) al)])
        (some ⟨.int wl sl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4)
  /-- A compound assignment to a volatile pointer lvalue (`C.VolRMW.ptrCompound`). -/
  | vptrCompound {fl lv i sz sub ty c l n cl a n₁ ci vi n₂ al cx x n₃} :
      LowLAt X fl lv n cl a n₁ → LowRAt X fl i n₁ ci (some vi) n₂ → C.alignOf X.T X.P.enums lv.ty.ty = some al →
      PtrAddR (.temp ⟨n₂⟩) sz vi sub (n₂ + 1) cx x n₃ → lv.ty.quals.volatile = true →
      volOk .ptr (readKind X.T X.P.enums lv.ty) = true →
      LowRAt X fl (.mk (.ptrCompoundAssign lv i sz sub) ty c l) n
        (cl ++ ci ++ [.instr (.vload (⟨n₂⟩ : Temp .ptr) a al .char)] ++ cx ++ [.instr (.vstore a x al)])
        (some ⟨.ptr, x⟩) n₃
  /-- `++`/`--` of a volatile integer lvalue (`C.VolRMW.incDec`). -/
  | vincDec {fl pre inc lv k ct ty c l n cl a n₁ wl sl wc sc al fe} :
      LowLAt X fl lv n cl a n₁ → styOf? X.P.enums X.T lv.ty.ty fl = some (.int wl sl) → styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) →
      C.alignOf X.T X.P.enums lv.ty.ty = some al → KindR k (.int wc sc) → lv.ty.quals.volatile = true →
      LowRAt X fl (.mk (.incDec pre inc lv k ct fe) ty c l) n
        (cl ++ [.instr (.vload (⟨n₁⟩ : Temp (.int wl sl)) a al (readKind X.T X.P.enums lv.ty)),
          .instr (.set (⟨n₁ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₁⟩ : Temp (.int wl sl))))),
          .instr (.set (⟨n₁ + 2⟩ : Temp (.int wc sc))
            (.bin (if inc then .add else .sub) (.temp ⟨n₁ + 1⟩) (constOf wc sc 1))),
          .instr (.set (⟨n₁ + 3⟩ : Temp (.int wl sl)) (.conv (.temp (⟨n₁ + 2⟩ : Temp (.int wc sc))))),
          .instr (.vstore a (.temp (⟨n₁ + 3⟩ : Temp (.int wl sl))) al)])
        (some (if pre then ⟨.int wl sl, .temp ⟨n₁ + 3⟩⟩ else ⟨.int wl sl, .temp ⟨n₁⟩⟩)) (n₁ + 4)
  /-- `++`/`--` of a volatile pointer lvalue (`C.VolRMW.ptrIncDec`). -/
  | vptrIncDec {fl pre inc lv sz ty c l n cl a n₁ al} :
      LowLAt X fl lv n cl a n₁ → C.alignOf X.T X.P.enums lv.ty.ty = some al → lv.ty.quals.volatile = true →
      volOk .ptr (readKind X.T X.P.enums lv.ty) = true →
      LowRAt X fl (.mk (.ptrIncDec pre inc lv sz) ty c l) n
        (cl ++ [.instr (.vload (⟨n₁⟩ : Temp .ptr) a al .char),
          .instr (.ptrAdd ⟨n₁ + 1⟩ (.temp ⟨n₁⟩) (constOf .b64 true (if inc then 1 else -1)) sz none),
          .instr (.vstore a (.temp (⟨n₁ + 1⟩ : Temp .ptr)) al)])
        (some ⟨.ptr, .temp (if pre then ⟨n₁ + 1⟩ else ⟨n₁⟩)⟩) (n₁ + 2)
  -- Milestone 9 (docs/design/ATOMICS.md, PR A5-1): the value forms of
  -- the atomic operations on a scalar object (`Lower.atomAcc`).
  /-- An atomic load (`C.AtomicStep.load`). -/
  | aload {fl obj o ty c l n code a n₁ t al lk} : LowLAt X fl obj n code a n₁ →
      atomAcc X.T X.P.enums obj.ty fl = some (t, al, lk) → o.isLoadOrder = true →
      LowRAt X fl (.mk (.atomicLoad obj o false) ty c l) n (code ++ [.instr (.aload (⟨n₁⟩ : Temp t) a al o lk)])
        (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- An atomic store (`C.AtomicStep.store`); the value is the stored one
  for an assignment (`storeRes`). -/
  | astore {fl obj val o ty c l n cl a n₁ t al lk cr v n₂} : LowLAt X fl obj n cl a n₁ →
      atomAcc X.T X.P.enums obj.ty fl = some (t, al, lk) → o.isStoreOrder = true →
      LowRAt X fl val n₁ cr (some ⟨t, v⟩) n₂ →
      LowRAt X fl (.mk (.atomicStore obj val o false) ty c l) n (cl ++ cr ++ [.instr (.astore a v al o)])
        (storeRes ty ⟨t, v⟩) n₂
  /-- An atomic exchange (`C.AtomicStep.exchange`): `armw xchg`. -/
  | axchg {fl obj val o ty c l n cl a n₁ t al lk cr v n₂} : LowLAt X fl obj n cl a n₁ →
      atomAcc X.T X.P.enums obj.ty fl = some (t, al, lk) → LowRAt X fl val n₁ cr (some ⟨t, v⟩) n₂ →
      LowRAt X fl (.mk (.atomicExchange obj val o false) ty c l) n
        (cl ++ cr ++ [.instr (.armw .xchg (⟨n₂⟩ : Temp t) a v al o lk)]) (some ⟨t, .temp ⟨n₂⟩⟩) (n₂ + 1)
  /-- A fetch-then-operate read-modify-write (`C.AtomicStep.rmw`, the old
  value its result): the operand converted to the object's type, `armw`. -/
  | armwOld {fl op k ct tc fc obj val o ty c l n cl a n₁ cr wv sv ev n₂ w s al lk rop wc sc} :
      atomAcc X.T X.P.enums obj.ty fl = some (.int w s, al, lk) → armwOf op = some rop →
      styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) → isBoolQ (QualType.mk obj.ty.ty.nonAtomic {} none) = false →
      w.n ≤ wc.n → KindR k (.int wc sc) →
      LowLAt X fl obj n cl a n₁ → LowRAt X fl val n₁ cr (some ⟨.int wv sv, ev⟩) n₂ →
      LowRAt X fl (.mk (.atomicRMW (.arith op k ct tc fc false) obj val true o) ty c l) n
        (cl ++ cr ++ [.instr (.set (⟨n₂⟩ : Temp (.int w s)) (.conv ev)),
          .instr (.armw rop (⟨n₂ + 1⟩ : Temp (.int w s)) a (.temp ⟨n₂⟩) al o lk)])
        (some ⟨.int w s, .temp ⟨n₂ + 1⟩⟩) (n₂ + 2)
  /-- An operate-then-fetch read-modify-write (compound assignment,
  `__atomic_add_fetch`; `C.AtomicStep.rmw`, the new value its result): as
  `armwOld`, then the new value computed from the old as C computes it
  (`compound`'s conversion, operation and conversion back). -/
  | armwNew {fl op k ct tc fc obj val o ty c l n cl a n₁ cr wv sv ev n₂ w s al lk rop wc sc er} :
      atomAcc X.T X.P.enums obj.ty fl = some (.int w s, al, lk) → armwOf op = some rop →
      styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) → isBoolQ (QualType.mk obj.ty.ty.nonAtomic {} none) = false →
      w.n ≤ wc.n → KindR k (.int wc sc) →
      LowLAt X fl obj n cl a n₁ → LowRAt X fl val n₁ cr (some ⟨.int wv sv, ev⟩) n₂ →
      ArithR op ⟨.int wc sc, .temp ⟨n₂ + 2⟩⟩ ⟨.int wv sv, ev⟩ ⟨.int wc sc, er⟩ →
      LowRAt X fl (.mk (.atomicRMW (.arith op k ct tc fc false) obj val false o) ty c l) n
        (cl ++ cr ++ [.instr (.set (⟨n₂⟩ : Temp (.int w s)) (.conv ev)),
          .instr (.armw rop (⟨n₂ + 1⟩ : Temp (.int w s)) a (.temp ⟨n₂⟩) al o lk),
          .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂ + 1⟩ : Temp (.int w s))))),
          .instr (.set (⟨n₂ + 3⟩ : Temp (.int wc sc)) er),
          .instr (.set (⟨n₂ + 4⟩ : Temp (.int w s)) (.conv (.temp (⟨n₂ + 3⟩ : Temp (.int wc sc)))))])
        (some ⟨.int w s, .temp ⟨n₂ + 4⟩⟩) (n₂ + 5)
  /-- `atomic_thread_fence` (`C.AtomicStep.fence`). -/
  | afence {fl o ty c l n} : LowRAt X fl (.mk (.atomicFence o) ty c l) n [.instr (.afence o)] none n
  /-- `atomic_signal_fence` (`C.AtomicStep.signalFence`): `asfence`, which
  selection drops. -/
  | asfence {fl o ty c l n} : LowRAt X fl (.mk (.atomicSignalFence o) ty c l) n [.instr (.asfence o)] none n
  -- docs/design/BITFIELDS.md, BF-4a: the bit-field accesses, through
  -- the structure's address (`Lower.bfAcc`).
  /-- The lvalue conversion of a bit-field (`C.Red.bfLoad`): `bfload`. -/
  | bfload {fl x c' i bty c₀ l₀ cf fe rp ty c l n code a n₁ bf sz w s} : LowLAt X fl x n code a n₁ →
      bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bf, sz, w, s) →
      LowRAt X fl (.mk (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty c l) n
        (code ++ [.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) a bf sz)]) (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- A store to a bit-field (`C.Red.bfAssign`, `bfAssignIndet`): `bfstore`,
  then the value read back (`Lower.bfStoreI`). -/
  | bfassign {fl x c' i bty c₀ l₀ rv ty c l n cl a n₁ cr n₂ bf sz w s} {v : IR.Expr (.int w s)} : LowLAt X fl x n cl a n₁ →
      bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bf, sz, w, s) →
      LowRAt X fl rv n₁ cr (some ⟨.int w s, v⟩) n₂ →
      LowRAt X fl (.mk (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty c l) n
        (cl ++ cr ++ [.instr (.bfstore a v bf sz false), .instr (.bfload (⟨n₂⟩ : Temp (.int w s)) a bf sz)])
        (some ⟨.int w s, .temp ⟨n₂⟩⟩) (n₂ + 1)
  /-- A compound assignment to a bit-field (`C.Red.bfCompound`), in an
  integer computation type: as `compound`, with `bfload` and `bfstore`,
  then the value read back. -/
  | bfcompound {fl op k x c' i bty c₀ l₀ rv ct tc fc fe ty c l n cl a n₁ cr vr n₂ bf sz w s wc sc er} :
      LowLAt X fl x n cl a n₁ →
      bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bf, sz, w, s) →
      LowRAt X fl rv n₁ cr (some vr) n₂ → styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) → KindR k (.int wc sc) →
      ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩ →
      LowRAt X fl (.mk (.compoundAssign op k (.mk (.bitField x c' i) bty c₀ l₀) rv ct tc fc fe) ty c l) n
        (cl ++ cr ++ [.instr (.bfload (⟨n₂⟩ : Temp (.int w s)) a bf sz),
          .instr (.set (⟨n₂ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂⟩ : Temp (.int w s))))),
          .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) er),
          .instr (.set (⟨n₂ + 3⟩ : Temp (.int w s)) (.conv (.temp (⟨n₂ + 2⟩ : Temp (.int wc sc))))),
          .instr (.bfstore a (.temp (⟨n₂ + 3⟩ : Temp (.int w s))) bf sz false),
          .instr (.bfload (⟨n₂ + 4⟩ : Temp (.int w s)) a bf sz)])
        (some ⟨.int w s, .temp ⟨n₂ + 4⟩⟩) (n₂ + 5)
  /-- `++`/`--` of a bit-field (`C.Red.bfIncDec`): as `incDec`, with
  `bfload` and `bfstore`; a prefix operator's value read back. -/
  | bfincDec {fl pre inc x c' i bty c₀ l₀ k ct fe ty c l n cl a n₁ bf sz w s wc sc} :
      LowLAt X fl x n cl a n₁ →
      bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bf, sz, w, s) →
      styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) → KindR k (.int wc sc) →
      LowRAt X fl (.mk (.incDec pre inc (.mk (.bitField x c' i) bty c₀ l₀) k ct fe) ty c l) n
        (cl ++ [.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) a bf sz),
          .instr (.set (⟨n₁ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₁⟩ : Temp (.int w s))))),
          .instr (.set (⟨n₁ + 2⟩ : Temp (.int wc sc))
            (.bin (if inc then .add else .sub) (.temp ⟨n₁ + 1⟩) (constOf wc sc 1))),
          .instr (.set (⟨n₁ + 3⟩ : Temp (.int w s)) (.conv (.temp (⟨n₁ + 2⟩ : Temp (.int wc sc))))),
          .instr (.bfstore a (.temp (⟨n₁ + 3⟩ : Temp (.int w s))) bf sz false),
          .instr (.bfload (⟨n₁ + 4⟩ : Temp (.int w s)) a bf sz)])
        (some (if pre then ⟨.int w s, .temp ⟨n₁ + 4⟩⟩ else ⟨.int w s, .temp ⟨n₁⟩⟩)) (n₁ + 5)
  -- The floats slice (`floats`; docs/design/FLOATS.md, *Status (floats
  -- PR 3b-1)*).
  /-- A `float` constant: its bit pattern (`Red.floatConst`). -/
  | fconst32 {b ty c l n} : styOf? X.P.enums X.T ty.ty true = some (.flt .f32) →
      LowRAt X true (.mk (.floatConst (.binary32 b)) ty c l) n [] (some ⟨.flt .f32, .fconst (f := .f32) b⟩) n
  /-- A `double` constant. -/
  | fconst64 {b ty c l n} : styOf? X.P.enums X.T ty.ty true = some (.flt .f64) →
      LowRAt X true (.mk (.floatConst (.binary64 b)) ty c l) n [] (some ⟨.flt .f64, .fconst (f := .f64) b⟩) n
  /-- A conversion involving a floating type, of the integer conversions'
  kinds (`fltConvFresh`; never to `_Bool`, which is `toBool`). -/
  | fltConv {k e ty c l n code v n₁ t st cf fe rp} :
      (k = .intPromotion ∨ k = .usualArith ∨ k = .defaultArgPromotion ∨ k = .assign ∨ k = .cast) →
      LowRAt X true e n code (some v) n₁ → styOf? X.P.enums X.T ty.ty true = some t → ty.ty ≠ .int .bool →
      FltConvR v t n₁ st →
      LowRAt X true (.mk (.conv k e cf fe rp) ty c l) n (code ++ [st]) (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- `-x` of a floating value (`Red.fneg`). -/
  | fneg {k e ty c l n code f x n₁} : LowRAt X true e n code (some ⟨.flt f, x⟩) n₁ → C.arithFltOf X.T k = some f →
      LowRAt X true (.mk (.unary .neg k e) ty c l) n
        (code ++ [.instr (.set (⟨n₁⟩ : Temp (.flt f)) (.fneg x))]) (some ⟨.flt f, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- `+ - * /` of floating values (`Red.farith`): the instruction `farith`. -/
  | farith {op k a b ty c l n ca f ea n₁ cb eb n₂ o fe} : LowRAt X true a n ca (some ⟨.flt f, ea⟩) n₁ →
      LowRAt X true b n₁ cb (some ⟨.flt f, eb⟩) n₂ → C.arithFltOf X.T k = some f → fbinOf op = some o →
      LowRAt X true (.mk (.arith op k a b fe) ty c l) n (ca ++ cb ++ [.instr (.farith ⟨n₂⟩ o ea eb)])
        (some ⟨.flt f, .temp ⟨n₂⟩⟩) (n₂ + 1)
  /-- A floating comparison (`Red.cmpFlt`). -/
  | fcmp {op k a b ty c l n ca f ea n₁ cb eb n₂ fe} : k ≠ .pointer →
      LowRAt X true a n ca (some ⟨.flt f, ea⟩) n₁ → LowRAt X true b n₁ cb (some ⟨.flt f, eb⟩) n₂ →
      C.cmpFltOf X.T k = some f →
      LowRAt X true (.mk (.cmp op k a b fe) ty c l) n
        (ca ++ cb ++ [.instr (.set (⟨n₂⟩ : Temp .cint) (.fcmp (cmpOf op) ea eb))]) (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  /-- Compound assignment computed in a floating type (`Red.fcompound`):
  the load, its conversion to the computation type, `farith`, the
  conversion back (never to `_Bool`), the store. -/
  | fcompound {op k lv rv ct tc fc ty c l n cl a n₁ cr f er n₂ tl al o y z fe} :
      LowLAt X true lv n cl a n₁ → LowRAt X true rv n₁ cr (some ⟨.flt f, er⟩) n₂ →
      styOf? X.P.enums X.T lv.ty.ty true = some tl → styOf? X.P.enums X.T ct.ty true = some (.flt f) → lv.ty.ty ≠ .int .bool →
      C.alignOf X.T X.P.enums lv.ty.ty = some al → C.arithFltOf X.T k = some f → fbinOf op = some o →
      FltConvR ⟨tl, .temp ⟨n₂⟩⟩ (.flt f) (n₂ + 1) y → FltConvR ⟨.flt f, .temp ⟨n₂ + 2⟩⟩ tl (n₂ + 3) z →
      LowRAt X true (.mk (.compoundAssign op k lv rv ct tc fc fe) ty c l) n
        (cl ++ cr ++ [.instr (.load (⟨n₂⟩ : Temp tl) a al (readKind X.T X.P.enums lv.ty)), y,
          .instr (.farith ⟨n₂ + 2⟩ o (.temp (⟨n₂ + 1⟩ : Temp (.flt f))) er), z,
          .instr (.store a (.temp (⟨n₂ + 3⟩ : Temp tl)) al)])
        (some ⟨tl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4)
  /-- `++`/`--` of a floating object (`Red.fincDec`): `x ± 1.0` in its
  format, stored; the value is the new or the old one. -/
  | fincDec {pre inc lv k ct ty c l n cl a n₁ f al fe} :
      LowLAt X true lv n cl a n₁ → styOf? X.P.enums X.T lv.ty.ty true = some (.flt f) →
      styOf? X.P.enums X.T ct.ty true = some (.flt f) → C.alignOf X.T X.P.enums lv.ty.ty = some al → C.arithFltOf X.T k = some f →
      LowRAt X true (.mk (.incDec pre inc lv k ct fe) ty c l) n
        (cl ++ [.instr (.load (⟨n₁⟩ : Temp (.flt f)) a al (readKind X.T X.P.enums lv.ty)),
          .instr (.farith ⟨n₁ + 1⟩ (if inc then .add else .sub) (.temp ⟨n₁⟩) (fltOneE f)),
          .instr (.store a (.temp (⟨n₁ + 1⟩ : Temp (.flt f))) al)])
        (some (if pre then ⟨.flt f, .temp ⟨n₁ + 1⟩⟩ else ⟨.flt f, .temp ⟨n₁⟩⟩)) (n₁ + 2)
  /-- A call of a function with no result. -/
  | callVoid {fl fn args fty gen ty c l n cc callee n₁ ca vs n₂ sig} :
      CalleeRAt X fl fn n cc callee n₁ → LowArgsAt X fl args.toList n₁ ca vs n₂ → sigOf? X.P.enums X.T (Frontend.Slice.callType fty args) fl = some sig →
      sig.ret = none →
      LowRAt X fl (.mk (.call fn args fty gen) ty c l) n (cc ++ ca ++ [.instr (.call none callee { sig with vaTys := vaTysOf fty args, va := vaCallOf fty } vs)]) none n₂
  /-- A call of a function with a result of type `t`. -/
  | callVal {fl fn args fty gen ty c l n cc callee n₁ ca vs n₂ sig t} :
      CalleeRAt X fl fn n cc callee n₁ → LowArgsAt X fl args.toList n₁ ca vs n₂ → sigOf? X.P.enums X.T (Frontend.Slice.callType fty args) fl = some sig →
      sig.ret = some t →
      LowRAt X fl (.mk (.call fn args fty gen) ty c l) n
        (cc ++ ca ++ [.instr (.call (some ⟨t, ⟨n₂⟩⟩) callee { sig with vaTys := vaTysOf fty args, va := vaCallOf fty } vs)]) (some ⟨t, .temp ⟨n₂⟩⟩) (n₂ + 1)

/-- The callee of a call: a named function directly, any other function
pointer indirectly. -/
inductive CalleeRAt (X : ECtx) : Bool → Ast.Expr → Nat → List St → Callee → Nat → Prop
  | direct {fl fn f n ln} : directOf fn = some f → X.P.linkage f = some ln →
      CalleeRAt X fl fn n [] (.direct (refOf f ln)) n
  | indirect {fl fn n code p n₁} : directOf fn = none → LowRAt X fl fn n code (some ⟨.ptr, p⟩) n₁ →
      CalleeRAt X fl fn n code (.indirect p) n₁

/-- `lvalue X e`. -/
inductive LowLAt (X : ECtx) : Bool → Ast.Expr → Nat → List St → Expr .ptr → Nat → Prop
  | local {fl x ty c l n s} : X.slotOf x = some s → LowLAt X fl (.mk (.var (.local x)) ty c l) n [] (.slot s) n
  | global {fl g ty c l n ln} : X.P.linkage g = some ln →
      LowLAt X fl (.mk (.var (.global g)) ty c l) n [] (.sym (refOf g ln)) n
  /-- A string literal of the unit: its read-only global (`Red.stringLit`,
  `Lower.strGlobal`). -/
  | str {fl s ty c l n} : (X.P.linkage s).isNone = true → X.P.strings.any (·.symbol == s) = true →
      LowLAt X fl (.mk (.stringLit s) ty c l) n [] (.sym ⟨s, true⟩) n
  | deref {fl e ty c l n code p n₁ sb} : LowRAt X fl e n code (some ⟨.ptr, p⟩) n₁ →
      LowLAt X fl (.mk (.deref e sb) ty c l) n code p n₁
  /-- A member: its object's address, then `ptrAdd` by the member's
  offset in the unit's composite table (`Red.member`). -/
  | member {fl e c i ty cat l n code p n₁ mb} : LowLAt X fl e n code p n₁ →
      C.memberOf X.P.composites c i = some mb →
      LowLAt X fl (.mk (.member e c i) ty cat l) n
        (code ++ [.instr (.ptrAdd ⟨n₁⟩ p (constOf .b64 true mb.offset) 1 (memberWhole X.P.composites c))])
        (.temp ⟨n₁⟩) (n₁ + 1)

/-- `rvalueList X es`. -/
inductive LowArgsAt (X : ECtx) : Bool → List Ast.Expr → Nat → List St → List AExpr → Nat → Prop
  | nil {fl n} : LowArgsAt X fl [] n [] [] n
  | cons {fl e es n c v n₁ cs vs n₂} : LowRAt X fl e n c (some v) n₁ → LowArgsAt X fl es n₁ cs vs n₂ →
      LowArgsAt X fl (e :: es) n (c ++ cs) (v :: vs) n₂
end

/-- What a call's callee lowers to, of its source expression `fn`: for a
named function, the direct callee of its reference (`CalleeRAt.direct`).
It holds of the call node whatever its operand has become, so the
simulation of a call can tell which function a direct call names. -/
def CalleeOf (X : ECtx) (fn : Ast.Expr) (c : Callee) : Prop :=
  ∀ f, directOf fn = some f → ∃ ln, X.P.linkage f = some ln ∧ c = .direct (refOf f ln)

theorem calleeOf_of {X : ECtx} {fl : Bool} {fn : Ast.Expr} {n : Nat} {code : List St} {c : Callee} {n' : Nat}
    (h : CalleeRAt X fl fn n code c n') : CalleeOf X fn c := by
  cases h with
  | direct hd hl => intro f hf; rw [hd] at hf; cases hf; exact ⟨_, hl, rfl⟩
  | indirect hd _ => intro f hf; rw [hd] at hf; cases hf


/-- `rvalue X e` without `floats`. -/
abbrev LowR (X : ECtx) := LowRAt X false
/-- `lvalue X e` without `floats`. -/
abbrev LowL (X : ECtx) := LowLAt X false
/-- The callee of a call, without `floats`. -/
abbrev CalleeR (X : ECtx) := CalleeRAt X false
/-- `rvalueList X es` without `floats`. -/
abbrev LowArgs (X : ECtx) := LowArgsAt X false

end VerifiedCC.Proof.Lower
