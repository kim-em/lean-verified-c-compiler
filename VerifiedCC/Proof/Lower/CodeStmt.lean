/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CodeInv

/-!
# The code the lowering of statements produces, as relations

`LowS X st n st' n'` says: lowering the statement `st` (`stmt X st`)
from fresh temporary `n` returns the `Lc` statement `st'`, with `n'` the
next fresh temporary; `LowSL` is the same for statement lists, `LowI`
for one initialisation step of an automatic object, `ZeroL` for its zero
loop. The constructors follow `stmt`, `initStep` and `zeroLoop` case
by case; `stmt_inv` proves that every successful lowering is described
by them, from the inversion of expressions (`CodeInv.lean`).

Each relation is indexed by the flag `fl` of the lowering (`stmt X st
fl`, with the floats slice at `true`): `LowSAt fl` and the others, with
the expressions' relations (`LowRAt`, `CondRAt`) and the scalar types
(`styOf? … fl`) at the same flag; the names without `At` are the
`false` instances. `stmt_inv` holds at either flag.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-- `zeroLoop base es k`, from fresh temporary `n`: one store of a zero
for one element; otherwise the counter `n` set to 0, then the loop of
`zeroBody` with the address temporary `n + 1`. -/
inductive ZeroL (base : Expr .ptr) (es : Nat) : Nat → Nat → List St → Nat → Prop
  | one {n w} : bitsOf (8 * es) = some w → ZeroL base es 1 n [.instr (.init base (constOf w false 0) 1)] n
  | mk {k n w} : bitsOf (8 * es) = some w → k ≠ 1 →
      ZeroL base es k n [.instr (.set ⟨n⟩ (constOf .b64 true 0)), .loop (zeroBody base es k w ⟨n⟩ ⟨n + 1⟩)] (n + 2)

/-- The number and size of the scalars a zero initialisation of a
subobject of type `q` stores. -/
inductive ZeroSize (T : Target) (cs : Array Composite) (es : Array EnumInfo) (q : QualType) : Nat → Nat → Prop
  | arr {e k w} : q.ty = .array e (.fixed k) → C.scalarSize T es e.ty = some w → ZeroSize T cs es q k w
  | one {w} : (∀ e k, q.ty ≠ .array e (.fixed k)) → C.scalarSize T es q.ty = some w → ZeroSize T cs es q 1 w
  /-- A structure or union, or an array of them: byte by byte. -/
  | bytes {sz} : C.objSize T cs es q.ty = some sz → ZeroSize T cs es q sz 1

theorem zeroShape_spec {T : Target} {cs : Array Composite} {es : Array EnumInfo} {q : QualType} {k w : Nat}
    (h : zeroShape T cs es q = some (k, w)) : ZeroSize T cs es q k w := by
  unfold zeroShape at h
  simp only at h
  split at h
  · rename_i n es' hel
    split at h
    · cases h
      split at hel
      · rename_i et qs a n' heq
        obtain ⟨_, hs, he⟩ := Option.map_eq_some_iff.1 hel
        cases he; exact .arr (e := ⟨et, qs, a⟩) heq hs
      · rename_i t hne
        obtain ⟨_, hs, he⟩ := Option.map_eq_some_iff.1 hel
        cases he
        exact .one (fun e k' he' => by obtain ⟨et, qs, a⟩ := e; exact hne et qs a k' he') hs
    · obtain ⟨sz, hs, he⟩ := Option.map_eq_some_iff.1 h
      cases he; exact .bytes hs
  · obtain ⟨sz, hs, he⟩ := Option.map_eq_some_iff.1 h
    cases he; exact .bytes hs

/-- `strStores s off bs`, from fresh temporary `n`: for each piece
(`pieceLen`) its address, then the store of its bytes. -/
inductive StrSt (s : SlotId) : Nat → List (BitVec 8) → Nat → List St → Nat → Prop
  | nil {off n} : StrSt s off [] n [] n
  | cons {off bs n w co a n₁ cs n₂} : bs ≠ [] → bitsOf (8 * pieceLen bs.length) = some w →
      OffR (.slot s) off n co a n₁ →
      StrSt s (off + pieceLen bs.length) (bs.drop (pieceLen bs.length)) n₁ cs n₂ →
      StrSt s off bs n
        (co ++ [.instr (.init a (constOf w false (C.natOfBytes (bs.take (pieceLen bs.length)) : Nat)) 1)] ++ cs) n₂

/-- The zero fill of a string step whose array of `N` elements of `w`
bytes has `count` units copied: none if `N ≤ count` (for a typed
string step, `count = N`, when they fill it); otherwise the
address of the rest, at `o`, and its zeroing (`ZeroL`: one store for
one element, a loop for more). -/
inductive StrFill (s : SlotId) (o w count N : Nat) : Nat → List St → Nat → Prop
  | none {n} : ¬ count < N → StrFill s o w count N n [] n
  | some {n co base n₁ cs n₂} : count < N → OffR (.slot s) o n co base n₁ → ZeroL base w (N - count) n₁ cs n₂ →
      StrFill s o w count N n (co ++ cs) n₂

/-- `initStep X s ty i`. -/
inductive LowIAt (fl : Bool) (X : SCtx) (s : SlotId) (ty : QualType) : InitStep → Nat → St → Nat → Prop
  | store {path e n off sty t al code v n₁ co addr n₂} : C.subobject X.E.T X.E.P.composites X.E.P.enums ty path.toList = some (off, sty) →
      styOf? X.E.P.enums X.E.T sty.ty.nonAtomic fl = some t → C.alignOf X.E.T X.E.P.enums sty.ty = some al →
      LowRAt X.E fl e n code (some ⟨t, v⟩) n₁ → OffR (.slot s) off n₁ co addr n₂ →
      (sty.quals.volatile = true → volOk t (readKind X.E.T X.E.P.enums sty) = true) →
      (sty.ty.isAtomic && (sty.quals.volatile || C.volAbove X.E.P.composites ty path.toList)) = false →
      LowIAt fl X s ty (.store path e) n (seqList (code ++ co ++ [.instr (initInstr addr v al sty.quals.volatile)])) n₂
  | zero {path n off sty k es co base n₁ cs n₂} : C.subobject X.E.T X.E.P.composites X.E.P.enums ty path.toList = some (off, sty) →
      ZeroSize X.E.T X.E.P.composites X.E.P.enums sty k es → OffR (.slot s) off n co base n₁ → ZeroL base es k n₁ cs n₂ →
      LowIAt fl X s ty (.zero path) n (seqList (co ++ cs)) n₂
  | string {path units count n off sty k N cs n₁ cf n₂} :
      C.subobject X.E.T X.E.P.composites X.E.P.enums ty path.toList = some (off, sty) → strArr? sty.ty = some (k, N) →
      StrSt s off (strData (C.unitSize X.E.T k) units count) n cs n₁ →
      StrFill s (off + count * C.unitSize X.E.T k) (C.unitSize X.E.T k) count N n₁ cf n₂ →
      LowIAt fl X s ty (.string path units count) n (seqList (cs ++ cf)) n₂

/-- `LowIAt` without the floats slice. -/
abbrev LowI := LowIAt false

/-- A run of zero initialisations (`groupCons`): `zs`, of subobjects of an object
of type `ty`, which follow one another from offset `off`, of `K` elements
of `es` bytes in all. -/
inductive ZRun (X : SCtx) (ty : QualType) : Nat → Nat → List InitStep → Nat → Prop
  | nil {off es} : ZRun X ty off es [] 0
  | cons {off es path sty k zs K} : C.subobject X.E.T X.E.P.composites X.E.P.enums ty path.toList = some (off, sty) →
      ZeroSize X.E.T X.E.P.composites X.E.P.enums sty k es → ZRun X ty (off + k * es) es zs K →
      ZRun X ty off es (.zero path :: zs) (k + K)

/-- A list of initialisation steps: one at a time (`initStep`), or a run
of zero initialisations of adjacent subobjects as one loop (`initGroups`),
never the whole object's (a nonempty path). -/
inductive LowIsAt (fl : Bool) (X : SCtx) (s : SlotId) (ty : QualType) : List InitStep → Nat → List St → Nat → Prop
  | nil {n} : LowIsAt fl X s ty [] n [] n
  | cons {i is n st n₁ sts n₂} : LowIAt fl X s ty i n st n₁ → LowIsAt fl X s ty is n₁ sts n₂ →
      LowIsAt fl X s ty (i :: is) n (st :: sts) n₂
  | zrun {path zs is off sty k es K n co base n₁ cs n₂ sts n₃} : path.isEmpty = false →
      C.subobject X.E.T X.E.P.composites X.E.P.enums ty path.toList = some (off, sty) →
      ZeroSize X.E.T X.E.P.composites X.E.P.enums sty k es → ZRun X ty (off + k * es) es zs K →
      OffR (.slot s) off n co base n₁ → ZeroL base es (k + K) n₁ cs n₂ → LowIsAt fl X s ty is n₂ sts n₃ →
      LowIsAt fl X s ty (.zero path :: (zs ++ is)) n (seqList (co ++ cs) :: sts) n₃

/-- `LowIsAt` without the floats slice. -/
abbrev LowIs := LowIsAt false

/-- The subobject types the match of an initialiser's value asks for
(`StartAt.init`, `FullRAt.init`): a guard common to both flags `vol`,
wider than `Typed.initStep` at `vol := false` (which asks `slice?`);
`initStore_init` gives it from the flag's typing. It admits the slice's
scalar types with `volatile` admitted (`sliceV?`, of which `slice?` is a
part), and with the floats slice also `float` and `double` with the
qualifiers `flt?` admits. The lowering itself
(`LowIAt.store`) has no such guard; its store is `initInstr` at the
subobject's volatility (a `vstore` into a volatile one), and a raw
volatile initialisation can meet both this guard and `LowIAt.store`
with a `vstore`. The simulation (`done_init`) cases on the subobject's
volatility. Under its invariants, a successful `init` is matched by
`C.Step.initV`, and a successful `vstore` by `C.Step.initVol`
(`initVol_step`): the `vstore` asks writable bytes (`Mem.Store`), which
an automatic object the invariant admits has (`InvAt.initWritable`). A
failed one, or a value with no event value, is matched by C's undefined
initialisation (`initUB`, `initVolUB`). -/
def initTy (es : Array EnumInfo) : Bool → QualType → Bool
  | false, q => (VerifiedCC.Frontend.Slice.QualType.sliceV? es q).isSome
  | true, q => (VerifiedCC.Frontend.Slice.QualType.sliceV? es q).isSome || (VerifiedCC.Frontend.Slice.QualType.flt? q).isSome

/-- `condStmt X c`: the condition's code and the integer it branches on. -/
inductive CondSAt (fl : Bool) (X : SCtx) : Ast.Expr → Nat → St → ((w : Bits) × (s : Bool) × Expr (.int w s)) → Nat → Prop
  | mk {c n code v n₁ cc cv n₂} : LowRAt X.E fl c n code (some v) n₁ → CondRAt fl v n₁ cc cv n₂ →
      CondSAt fl X c n (seqList (code ++ cc)) cv n₂

/-- `CondSAt` without the floats slice. -/
abbrev CondS := CondSAt false

/-- `switchVal X e`: the controlling expression's code and its integer
value. -/
inductive SwVAt (fl : Bool) (X : SCtx) : Ast.Expr → Nat → St → ((w : Bits) × (s : Bool) × Expr (.int w s)) → Nat → Prop
  | mk {e n code w sg x n₁} : LowRAt X.E fl e n code (some ⟨.int w sg, x⟩) n₁ → SwVAt fl X e n (seqList code) ⟨w, sg, x⟩ n₁

/-- `SwVAt` without the floats slice. -/
abbrev SwV := SwVAt false

/-- `loopTest X c`. -/
inductive TestSAt (fl : Bool) (X : SCtx) : Ast.Expr → Nat → St → Nat → Prop
  | mk {c n sc cv n₁} : CondSAt fl X c n sc cv n₁ → TestSAt fl X c n (.seq sc (.ite cv.2.2 .skip (.exit 0))) n₁

/-- `TestSAt` without the floats slice. -/
abbrev TestS := TestSAt false

/-- `memCall X fn args fty`: the callee and the arguments, all of no
effect, then the `callMem`, whose result temporary is `n₂`. -/
inductive MemCallAt (X : ECtx) (fl : Bool) : Ast.Expr → Array Ast.Expr → FunType → Nat → List St → Temp .ptr → Nat → Prop
  | mk {fn args fty n cc callee n₁ ca vs n₂ sig sz al} : (∀ x ∈ args.toList, noEffect x = true) → noEffect fn = true →
      CalleeRAt X fl fn n cc callee n₁ → LowArgsAt X fl args.toList n₁ ca vs n₂ → vaCallOf fty = false →
      sigOf? X.P.enums X.T (memCallType (Frontend.Slice.callType fty args)) fl = some sig →
      C.objSize X.T X.P.composites X.P.enums fty.ret.ty = some sz →
      C.objAlign X.T X.P.composites X.P.enums fty.ret.ty = some al → (∃ f, directOf fn = some f) →
      MemCallAt X fl fn args fty n (cc ++ ca ++ [.callMem ⟨n₂⟩ callee sig sz al vs]) ⟨n₂⟩ (n₂ + 1)

mutual
/-- `stmt X st`, from fresh temporary `n`. -/
inductive LowSAt (fl : Bool) : SCtx → Ast.Stmt → Nat → St → Nat → Prop
  | expr {X e n code r n₁} : memStmt? X.E e = none → LowRAt X.E fl e n code r n₁ → LowSAt fl X (.expr e) n (seqList code) n₁
  /-- `f(args);` with a result returned in memory (`memStmt`; Quake Q5
  PR C2-low): the call, then `endFull`. -/
  | callMem {X e fn args fty n code p n₁} : memStmt? X.E e = some (.call fn args fty) →
      MemCallAt X.E fl fn args fty n code p n₁ → LowSAt fl X (.expr e) n (seqList (code ++ [.endFull])) n₁
  /-- `x = f(args);` with a result returned in memory (`memStmt`): the
  destination's address, the call, the `copy` from its result object,
  then `endFull`. -/
  | assignMem {X e lv k fn args fty n cl a n₁ code p n₂ sz} : memStmt? X.E e = some (.assign lv k fn args fty) →
      lv.ty.quals.volatile = false → noEffect lv = true → AggCopy X.E k sz → LowLAt X.E fl lv n cl a n₁ →
      MemCallAt X.E fl fn args fty n₁ code p n₂ →
      LowSAt fl X (.expr e) n
        (seqList (cl ++ code ++ [.instr (.copy a (.temp p) sz (aggPad X.E.T X.E.P.composites X.E.P.enums k sz)), .endFull])) n₂
  /-- A statement expression at statement position
  (`Frontend.Stmt.voidStmtExpr?`): its statements, in sequence. -/
  | stmtExpr {X e body n sts n₁} : Frontend.Stmt.voidStmtExpr? (.expr e) = some body →
      Frontend.seStmtsOk body = true →
      LowSLAt fl X body.toList n sts n₁ → LowSAt fl X (.expr e) n (seqList sts) n₁
  | init {X x steps n s lv sts n₁} : X.E.slotOf x = some s → X.vars.find? (·.name == x) = some lv →
      LowIsAt fl X s lv.type (C.initPre lv.type steps) n sts n₁ → LowSAt fl X (.init x steps) n (seqList sts) n₁
  | block {X xs body n ss sts n₁} : xs.toList.map X.E.slotOf = ss.map some →
      LowSLAt fl X body.toList n sts n₁ → LowSAt fl X (.block xs body) n (.scope ss (seqList sts)) n₁
  | ite {X c t e n sc cv n₁ st n₂ se n₃} : CondSAt fl X c n sc cv n₁ → LowSAt fl X t n₁ st n₂ →
      LowSAt fl X e n₂ se n₃ → LowSAt fl X (.ite c t e) n (.seq sc (.ite cv.2.2 st se)) n₃
  | while {X c body n test n₁ b n₂} : TestSAt fl X c n test n₁ → LowSAt fl X.loopBody body n₁ b n₂ →
      LowSAt fl X (.while c body) n (.loop (.seq test (.block b))) n₂
  | doWhile {X body c n b n₁ test n₂} : LowSAt fl X.loopBody body n b n₁ → TestSAt fl X c n₁ test n₂ →
      LowSAt fl X (.doWhile body c) n (.loop (.seq (.block b) test)) n₂
  | forTest {X c step body n test n₁ b n₂ st n₃ fi} : TestSAt fl X c n test n₁ → LowSAt fl X.loopBody body n₁ b n₂ →
      LowStepAt fl X step n₂ st n₃ → LowSAt fl X (.for (some c) step body fi) n (.loop (.seq test (.seq (.block b) st))) n₃
  | forNone {X step body n b n₂ st n₃ fi} : LowSAt fl X.loopBody body n b n₂ →
      LowStepAt fl X step n₂ st n₃ → LowSAt fl X (.for none step body fi) n (.loop (.seq .skip (.seq (.block b) st))) n₃
  | brk {X k n} : X.brk = some k → LowSAt fl X .break n (.exit k) n
  | cont {X k n} : X.cont = some k → LowSAt fl X .continue n (.exit k) n
  | retSome {X e n code r n₁} : (∀ k, e.ty.ty ≠ .composite k) → LowRAt X.E fl e n code r n₁ →
      LowSAt fl X (.ret (some e)) n (.seq (seqList code) (.ret r)) n₁
  /-- `return x;`, `x` an automatic object's name, of a structure
  (`Lower.retMem`; the enclosing lowering, `Lower.funcMem`, gives the
  memory-result context and sets `resTemp`): the address of `x`, then the copy into the result object and
  the return of the object's address (`Lower.resTemp`), which exposes the
  stored fragments only at a return to the environment
  (`Cfg.RetExpose`). -/
  | retMem {X v xt xc xl fc fe rp ty c l k n code a n₁ m} : ty.ty = .composite k →
      xt.quals.volatile = false → C.objSize X.E.T X.E.P.composites X.E.P.enums ty.ty = some m →
      LowLAt X.E fl (.mk (.var (.local v)) xt xc xl) n code a n₁ →
      LowSAt fl X (.ret (some (.mk (.conv .lvalue (.mk (.var (.local v)) xt xc xl) fc fe rp) ty c l))) n
        (.seq (seqList code) (.seq (.instr (.copy (.temp resTemp) a m (aggPad X.E.T X.E.P.composites X.E.P.enums k m)))
          (.ret (some ⟨.ptr, .temp resTemp⟩)))) n₁
  | retNone {X n} : LowSAt fl X (.ret none) n (.ret none) n
  | null {X n} : LowSAt fl X .null n .skip n
  | switch {X e body n sc v n₁ b n₂} : SwVAt fl X e n sc v n₁ → LowSAt fl X.switchBody body n₁ b n₂ →
      LowSAt fl X (.switch e body) n (.seq sc (.switch v.2.2 b)) n₂
  /-- A `case` label, at any label number: the numbers matter only to
  `Lc.Ok` (`Lower.stmt_succ`), not to the simulation. -/
  | case {X lo hi t n b n₁ l} : LowSAt fl X t n b n₁ → LowSAt fl X (.case lo hi t) n (.case l lo hi b) n₁
  | dflt {X t n b n₁ l} : LowSAt fl X t n b n₁ → LowSAt fl X (.default t) n (.dflt l b) n₁
  /-- A label, at its number among the function's labels (`SCtx.lab`). -/
  | label {X lb t n b n₁ l} : X.lab lb = some l → LowSAt fl X t n b n₁ → LowSAt fl X (.label lb t) n (.label l b) n₁
  /-- A `goto` to the label's number, with any path: the path matters only
  to `Lc.Ok` (`gotosOk`) and to linearisation, not to `Lc`'s jump, which
  finds its target by `seek`. -/
  | goto {X lb n l path} : X.lab lb = some l → LowSAt fl X (.goto lb) n (.goto l path) n
  /-- Milestone 9 (docs/design/VLA.md section 4.1, PR 2a): a declarator's
  bound (`C.Step.vlaBoundV`): the bound, then the `init` of its hidden
  `size_t` object (`Lower.boundInit`). -/
  | vlaBound {X x sz n cs w s e n₁ sl al} : LowRAt X.E fl sz n cs (some ⟨.int w s, e⟩) n₁ →
      X.E.slotOf x = some sl → C.alignOf X.E.T X.E.P.enums (.int X.E.T.sizeT) = some al →
      LowSAt fl X (.vlaBound x sz) n (seqList (cs ++ [.instr (.init (.slot sl) (.conv e : Expr .size) al)])) n₁
  /-- A variably modified declaration that allocates nothing
  (`C.Step.vmDeclS`, `C.Step.vmStaticS`). -/
  | vmDecl {X x n} : LowSAt fl X (.vmDecl x) n .skip n
  | vmStatic {X g t n} : LowSAt fl X (.vmStatic g t) n .skip n

/-- The step of a `for`. -/
inductive LowStepAt (fl : Bool) : SCtx → Option Ast.Expr → Nat → St → Nat → Prop
  | some {X e n code r n₁} : LowRAt X.E fl e n code r n₁ → LowStepAt fl X (some e) n (seqList code) n₁
  | none {X n} : LowStepAt fl X none n .skip n

/-- `stmtList X ss`. -/
inductive LowSLAt (fl : Bool) : SCtx → List Ast.Stmt → Nat → List St → Nat → Prop
  | nil {X n} : LowSLAt fl X [] n [] n
  | cons {X s ss n st n₁ sts n₂} : LowSAt fl X s n st n₁ → LowSLAt fl X ss n₁ sts n₂ → LowSLAt fl X (s :: ss) n (st :: sts) n₂
end

/-- `LowSAt` without the floats slice. -/
abbrev LowS := LowSAt false
/-- `LowStepAt` without the floats slice. -/
abbrev LowStep := LowStepAt false
/-- `LowSLAt` without the floats slice. -/
abbrev LowSL := LowSLAt false
/-- The recursor of `LowS`, `LowStep` and `LowSL`. -/
abbrev LowS.rec := @LowSAt.rec false
abbrev LowS.null := @LowSAt.null false
abbrev LowS.goto := @LowSAt.goto false
abbrev LowSL.nil := @LowSLAt.nil false

/-! ### Inverting the runs -/

/-- Three-place pointwise relation of two lists through a threaded
counter. -/
inductive Pw₃ {α β : Type} (P : α → Nat → β → Nat → Prop) : List α → Nat → List β → Nat → Prop
  | nil {n} : Pw₃ P [] n [] n
  | cons {a as n b n₁ bs n₂} : P a n b n₁ → Pw₃ P as n₁ bs n₂ → Pw₃ P (a :: as) n (b :: bs) n₂

variable {α β : Type} {fl : Bool}

theorem run_mapM {f : α → LM β} {P : α → Nat → β → Nat → Prop}
    (hf : ∀ a s b s', (f a).run s = .ok (b, s') → P a s.next b s'.next ∧ s'.out = s.out) :
    ∀ {l : List α} {s r s'}, (l.mapM f).run s = .ok (r, s') →
      Pw₃ P l s.next r s'.next ∧ s'.out = s.out
  | [], s, r, s', h => by
    rw [List.mapM_nil] at h; obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨.nil, rfl⟩
  | a :: l, s, r, s', h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, s₁, h₁, k₁⟩ := run_bind h
    obtain ⟨bs, s₂, h₂, k₂⟩ := run_bind k₁
    obtain ⟨rfl, rfl⟩ := run_pure k₂
    obtain ⟨p₁, o₁⟩ := hf _ _ _ _ h₁
    obtain ⟨p₂, o₂⟩ := run_mapM hf h₂
    exact ⟨.cons p₁ p₂, o₂.trans o₁⟩

/-- The expression of a `MemStmt.call`: a call returned in memory. -/
theorem memStmt?_call {X : ECtx} {e fn args fty} (h : memStmt? X e = some (.call fn args fty)) :
    ∃ gen ty c l, e = .mk (.call fn args fty gen) ty c l ∧ C.retInMem X.T X.P.composites X.P.enums fty.ret.ty = true := by
  unfold memStmt? at h
  split at h
  · split at h
    · rename_i hr; cases h; exact ⟨_, _, _, _, rfl, hr⟩
    · cases h
  · split at h
    · split at h <;> cases h
    · cases h
  · cases h

theorem memStmt?_assign {X : ECtx} {e lv k fn args fty} (h : memStmt? X e = some (.assign lv k fn args fty)) :
    lv.ty.ty = .composite k := by
  unfold memStmt? at h
  split at h
  · split at h <;> cases h
  · split at h
    · rename_i k' hk'; split at h
      · cases h; exact hk'
      · cases h
    · cases h
  · cases h

/-- The expression of a `MemStmt.assign`: a structure assignment from a
call returned in memory. -/
theorem memStmt?_assignE {X : ECtx} {e lv k fn args fty} (h : memStmt? X e = some (.assign lv k fn args fty)) :
    ∃ gen rty rc rl ty c l, e = .mk (.assign lv (.mk (.call fn args fty gen) rty rc rl)) ty c l ∧
      C.retInMem X.T X.P.composites X.P.enums fty.ret.ty = true := by
  unfold memStmt? at h
  split at h
  · split at h <;> cases h
  · split at h
    · split at h
      · rename_i hr; cases h; exact ⟨_, _, _, _, _, _, _, rfl, hr⟩
      · cases h
    · cases h
  · cases h

theorem run_need {b : Bool} {msg s u s'} (h : (need b msg).run s = .ok (u, s')) : b = true ∧ s' = s := by
  unfold need at h
  split at h
  · exact ⟨by assumption, (run_pure h).2⟩
  · exact (run_fail h).elim

theorem run_memCall {X : ECtx} {fn args fty s p s'} (h : (memCall X fn args fty fl).run s = .ok (p, s')) :
    ∃ code, Em s s' code ∧ MemCallAt X fl fn args fty s.next code p s'.next := by
  unfold memCall at h
  obtain ⟨u, sA, hA, kA⟩ := run_bind h
  obtain ⟨hne, rfl⟩ := run_need hA
  obtain ⟨u, s₀, h₀, k₀⟩ := run_bind kA
  obtain ⟨hnf, rfl⟩ := run_need h₀
  obtain ⟨cal, s₁, h₁, k₁⟩ := run_bind k₀
  have hcal : (∃ cc, Em s₀ s₁ cc ∧ CalleeRAt X fl fn s₀.next cc cal s₁.next) ∧ ∃ f, directOf fn = some f := by
    unfold calleeOf at h₁
    split at h₁
    · obtain ⟨rf, s₂, h₂, k₂⟩ := run_bind h₁
      obtain ⟨ln, hln, rfl, e₂⟩ := run_symRef h₂
      obtain ⟨rfl, e₃⟩ := run_pure k₂
      exact ⟨⟨[], Em.refl (by rw [e₃, e₂]), by rw [e₃, e₂]; exact .direct rfl hln⟩, _, rfl⟩
    · exact (run_fail h₁).elim
  obtain ⟨⟨cc, hemc, hlc⟩, hdir⟩ := hcal
  obtain ⟨vs, s₂, h₂, k₂⟩ := run_bind k₁
  rw [rvalueArgs_eq] at h₂
  obtain ⟨ca, hema, hla⟩ := args_inv args _ _ _ h₂
  obtain ⟨u, s₃, h₃, k₃⟩ := run_bind k₂
  obtain ⟨hva, rfl⟩ := run_need h₃
  obtain ⟨sig, s₄, h₄, k₄⟩ := run_bind k₃
  obtain ⟨hsig, rfl⟩ := run_sigOf h₄
  split at k₄
  · rename_i sz hsz
    split at k₄
    · rename_i al hal
      obtain ⟨x, s₅, h₅, k₅⟩ := run_bind k₄
      obtain ⟨rfl, hn₅, ho₅⟩ := run_fresh h₅
      obtain ⟨u, s₆, h₆, k₆⟩ := run_bind k₅
      obtain ⟨hn₆, ho₆⟩ := run_emit h₆
      obtain ⟨rfl, rfl⟩ := run_pure k₆
      refine ⟨_, (hemc.trans hema).trans (Em.push (by rw [ho₆, ho₅])), ?_⟩
      rw [hn₆, hn₅]
      exact .mk (fun x hx => List.all_eq_true.1 hne x hx) (by simpa using hnf) hlc hla (by simpa using hva) hsig hsz hal hdir
    · exact (run_fail k₄).elim
  · exact (run_fail k₄).elim

theorem run_stepStmt {X : SCtx} {e s st s'} (h : (stepStmt X e fl).run s = .ok (st, s')) :
    ∃ code r, LowRAt X.E fl e s.next code r s'.next ∧ st = seqList code ∧ s'.out = s.out := by
  unfold stepStmt at h
  obtain ⟨⟨st₁, r⟩, s₁, h₁, k₁⟩ := run_bind h
  obtain ⟨s₂, h₂, rfl, hn, ho⟩ := run_sub h₁
  obtain ⟨rfl, rfl⟩ := run_pure k₁
  obtain ⟨code, hem, hl⟩ := rvalue_inv _ _ _ _ h₂
  exact ⟨code, r, by rw [hn]; exact hl, by rw [em_nil hem], ho⟩

theorem run_exprStmt {X : SCtx} {e s st s'} (h : (exprStmt X e fl).run s = .ok (st, s')) :
    LowSAt fl X (.expr e) s.next st s'.next ∧ s'.out = s.out := by
  unfold exprStmt at h
  split at h
  · rename_i ms hms
    obtain ⟨⟨st₁, r⟩, s₁, h₁, k₁⟩ := run_bind h
    obtain ⟨s₂, h₂, rfl, hn, ho⟩ := run_sub h₁
    obtain ⟨rfl, rfl⟩ := run_pure k₁
    refine ⟨?_, ho⟩
    rw [hn]
    cases ms with
    | call fn args fty =>
      simp only [memStmt] at h₂
      obtain ⟨p, s₃, h₃, k₃⟩ := run_bind h₂
      obtain ⟨code, hem, hl⟩ := run_memCall h₃
      obtain ⟨hn₄, ho₄⟩ := run_emit k₃
      rw [em_nil (hem.trans (Em.push ho₄)), hn₄]
      exact .callMem hms hl
    | assign lv k fn args fty =>
      simp only [memStmt] at h₂
      obtain ⟨u, s₃, h₃, k₃⟩ := run_bind h₂
      obtain ⟨hvol, rfl⟩ := run_need h₃
      obtain ⟨u, s₄, h₄, k₄⟩ := run_bind k₃
      obtain ⟨hne, rfl⟩ := run_need h₄
      obtain ⟨u, s₅, h₅, k₅⟩ := run_bind k₄
      obtain ⟨hok, rfl⟩ := run_need h₅
      split at k₅
      · rename_i sz hsz
        obtain ⟨cl, a, s₆, heml, hll, k₆⟩ := bindL (lvalue_inv lv) k₅
        obtain ⟨p, s₇, h₇, k₇⟩ := run_bind k₆
        obtain ⟨code, hem, hl⟩ := run_memCall h₇
        obtain ⟨u, s₈, h₈, k₈⟩ := run_bind k₇
        obtain ⟨hn₈, ho₈⟩ := run_emitI h₈
        obtain ⟨hn₉, ho₉⟩ := run_emit k₈
        have hk : lv.ty.ty = .composite k := memStmt?_assign hms
        rw [em_nil (((heml.trans hem).trans (Em.push ho₈)).trans (Em.push ho₉)), hn₉, hn₈]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [← List.append_assoc]
        exact .assignMem hms (by simpa using hvol) hne ⟨hok, hk ▸ hsz⟩ hll hl
      · exact (run_fail k₅).elim
  · rename_i hms
    obtain ⟨⟨st₁, r⟩, s₁, h₁, k₁⟩ := run_bind h
    obtain ⟨s₂, h₂, rfl, hn, ho⟩ := run_sub h₁
    obtain ⟨rfl, rfl⟩ := run_pure k₁
    obtain ⟨code, hem, hl⟩ := rvalue_inv _ _ _ _ h₂
    exact ⟨by rw [em_nil hem, hn]; exact .expr hms hl, ho⟩

theorem run_condStmt {X : SCtx} {c s sc cv s'} (h : (condStmt X c fl).run s = .ok ((sc, cv), s')) :
    CondSAt fl X c s.next sc cv s'.next ∧ s'.out = s.out := by
  unfold condStmt at h
  obtain ⟨s₁, h₁, rfl, hn, ho⟩ := run_sub h
  obtain ⟨code, v, s₂, hem, hl, k₂⟩ := bindRV (rvalue_inv _) h₁
  obtain ⟨cc, hemc, hc⟩ := run_condOf k₂
  refine ⟨?_, ho⟩
  rw [em_nil (hem.trans hemc), hn]; exact .mk hl hc

theorem run_loopTest {X : SCtx} {c s st s'} (h : (loopTest X c fl).run s = .ok (st, s')) :
    TestSAt fl X c s.next st s'.next ∧ s'.out = s.out := by
  unfold loopTest at h
  obtain ⟨⟨sc, ⟨w, sg, ec⟩⟩, s₁, h₁, k₁⟩ := run_bind h
  obtain ⟨hc, ho⟩ := run_condStmt h₁
  obtain ⟨rfl, rfl⟩ := run_pure k₁
  exact ⟨.mk hc, ho⟩

theorem run_offsetAddr {base : Expr .ptr} {off s a s'} (h : (offsetAddr base off).run s = .ok (a, s')) :
    ∃ code, Em s s' code ∧ OffR base off s.next code a s'.next := by
  unfold offsetAddr at h
  split at h
  · rename_i h0; subst h0; obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨[], Em.refl rfl, .zero⟩
  · rename_i h0
    obtain ⟨x, s₁, h₁, k₁⟩ := run_bind h
    obtain ⟨rfl, hn₁, ho₁⟩ := run_fresh h₁
    obtain ⟨u, s₂, h₂, k₂⟩ := run_bind k₁
    obtain ⟨hn₂, ho₂⟩ := run_emitI h₂
    obtain ⟨rfl, rfl⟩ := run_pure k₂
    refine ⟨_, Em.push (by rw [ho₂, ho₁]), ?_⟩
    rw [hn₂, hn₁]; exact .pos h0

theorem run_zeroLoop {base : Expr .ptr} {es k : Nat} {s u s'} (h : (zeroLoop base es k).run s = .ok (u, s')) :
    ∃ code, Em s s' code ∧ ZeroL base es k s.next code s'.next := by
  unfold zeroLoop at h
  split at h
  case h_2 => exact (run_fail h).elim
  rename_i w hw
  split at h
  · rename_i hk
    subst hk
    obtain ⟨hn, ho⟩ := run_emitI h
    exact ⟨_, Em.push (by rw [ho]), by rw [hn]; exact .one hw⟩
  rename_i hk
  obtain ⟨i, s₂, h₂, k₂⟩ := run_bind h
  obtain ⟨rfl, hn₂, ho₂⟩ := run_fresh h₂
  obtain ⟨p, s₃, h₃, k₃⟩ := run_bind k₂
  obtain ⟨rfl, hn₃, ho₃⟩ := run_fresh h₃
  obtain ⟨u', s₄, h₄, k₄⟩ := run_bind k₃
  obtain ⟨hn₄, ho₄⟩ := run_emitI h₄
  obtain ⟨hn₅, ho₅⟩ := run_emit k₄
  refine ⟨_, (Em.push (by rw [ho₄, ho₃, ho₂])).trans (Em.push ho₅), ?_⟩
  rw [hn₅, hn₄, hn₃, hn₂]
  exact .mk hw hk

theorem run_strStores_le {sl : SlotId} : ∀ (N : Nat) {off : Nat} {bs : List (BitVec 8)} {s u s'}, bs.length ≤ N →
    (strStores sl off bs).run s = .ok (u, s') → ∃ code, Em s s' code ∧ StrSt sl off bs s.next code s'.next := by
  intro N
  induction N with
  | zero =>
    intro off bs s u s' hl h
    have hb : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hb; rw [strStores] at h; obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨[], Em.refl rfl, .nil⟩
  | succ N ih =>
    intro off bs s u s' hl h
    rw [strStores] at h
    split at h
    · rename_i hb; subst hb; obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨[], Em.refl rfl, .nil⟩
    rename_i hb
    dsimp only at h
    rw [pieceLen_take] at h
    split at h
    case h_2 => exact (run_fail h).elim
    rename_i w hw
    obtain ⟨a, s₁, h₁, k₁⟩ := run_bind h
    obtain ⟨co, hemo, hoff⟩ := run_offsetAddr h₁
    obtain ⟨u', s₂, h₂, k₂⟩ := run_bind k₁
    obtain ⟨hn₂, ho₂⟩ := run_emitI h₂
    have hlt : (bs.drop (pieceLen bs.length)).length ≤ N := by
      have := pieceLen_pos bs.length
      have : bs.length ≠ 0 := by simpa using hb
      simp only [List.length_drop]; omega
    obtain ⟨cs, hemc, hst⟩ := ih hlt k₂
    refine ⟨_, (hemo.trans (Em.push ho₂)).trans hemc, ?_⟩
    rw [hn₂] at hst
    exact .cons hb hw hoff hst

theorem run_strStores {sl : SlotId} {off : Nat} {bs : List (BitVec 8)} {s u s'}
    (h : (strStores sl off bs).run s = .ok (u, s')) : ∃ code, Em s s' code ∧ StrSt sl off bs s.next code s'.next :=
  run_strStores_le _ (Nat.le_refl _) h

theorem run_initStep {X : SCtx} {sl ty i s st s'} (h : (initStep X sl ty i fl).run s = .ok (st, s')) :
    LowIAt fl X sl ty i s.next st s'.next ∧ s'.out = s.out := by
  cases i with
  | string path units count =>
    rw [initStep] at h
    split at h
    case h_2 => exact (run_fail h).elim
    rename_i off sty hsub
    split at h
    case h_2 => exact (run_fail h).elim
    rename_i k N hk
    obtain ⟨⟨st₁, u⟩, s₃, h₃, k₃⟩ := run_bind h
    obtain ⟨s₄, h₄, rfl, hn₃, ho₃⟩ := run_sub h₃
    obtain ⟨rfl, rfl⟩ := run_pure k₃
    obtain ⟨u₁, s₅, h₅, k₅⟩ := run_bind h₄
    obtain ⟨cs, hemc, hst⟩ := run_strStores h₅
    refine ⟨?_, ho₃⟩
    split at k₅
    · rename_i hlt
      obtain ⟨base, s₆, h₆, k₆⟩ := run_bind k₅
      obtain ⟨co, hemo, hoff⟩ := run_offsetAddr h₆
      obtain ⟨cz, hemz, hzr⟩ := run_zeroLoop k₆
      rw [em_nil (hemc.trans (hemo.trans hemz)), hn₃]
      exact .string hsub hk hst (.some hlt hoff hzr)
    · rename_i hlt
      obtain ⟨rfl, rfl⟩ := run_pure k₅
      rw [em_nil (hemc.trans (Em.refl rfl)), hn₃]
      exact .string hsub hk hst (.none hlt)
  | store path e =>
    rw [initStep] at h
    split at h
    case h_2 => exact (run_fail h).elim
    · rename_i hsub
      split at h
      · exact (run_fail h).elim
      rename_i hva
      obtain ⟨t, s₁, h₁, k₁⟩ := run_bind h
      obtain ⟨ht, rfl⟩ := run_styOf h₁
      obtain ⟨al, s₂, h₂, k₂⟩ := run_bind k₁
      obtain ⟨hal, rfl⟩ := run_alignOfQ h₂
      obtain ⟨⟨st₁, u⟩, s₃, h₃, k₃⟩ := run_bind k₂
      obtain ⟨s₄, h₄, rfl, hn₃, ho₃⟩ := run_sub h₃
      obtain ⟨rfl, rfl⟩ := run_pure k₃
      obtain ⟨code, v, s₅, hem, hl, k₅⟩ := bindRV (rvalue_inv _) h₄
      obtain ⟨v', s₆, h₆, k₆⟩ := run_bind k₅
      obtain ⟨hv, rfl⟩ := run_asTy h₆
      subst hv
      obtain ⟨a, s₇, h₇, k₇⟩ := run_bind k₆
      obtain ⟨co, hemo, hoff⟩ := run_offsetAddr h₇
      obtain ⟨hn₈, ho₈, hvk⟩ := run_initI k₇
      refine ⟨?_, ho₃⟩
      rw [em_nil ((hem.trans hemo).trans (Em.push ho₈)), hn₃, hn₈]
      exact .store hsub ht hal hl hoff hvk (by simpa using hva)
  | zero path =>
    rw [initStep] at h
    split at h
    case h_2 => exact (run_fail h).elim
    · rename_i hsub
      split at h
      case h_2 => exact (run_fail h).elim
      rename_i k es hzs
      have hz := zeroShape_spec hzs
      obtain ⟨⟨st₁, u⟩, s₃, h₃, k₃⟩ := run_bind h
      obtain ⟨s₄, h₄, rfl, hn₃, ho₃⟩ := run_sub h₃
      obtain ⟨rfl, rfl⟩ := run_pure k₃
      obtain ⟨base, s₅, h₅, k₅⟩ := run_bind h₄
      obtain ⟨co, hemo, hoff⟩ := run_offsetAddr h₅
      obtain ⟨cs, hemc, hzr⟩ := run_zeroLoop k₅
      refine ⟨?_, ho₃⟩
      rw [em_nil (hemo.trans hemc), hn₃]
      exact .zero hsub hz hoff hzr

/-- `initGroups`: the groups of a list of steps. -/
inductive GroupsR (X : SCtx) (ty : QualType) : List InitGroup → List InitStep → Prop
  | nil : GroupsR X ty [] []
  | one {i gs l} : GroupsR X ty gs l → GroupsR X ty (.one i :: gs) (i :: l)
  | run {path sty off k es zs K gs l} : path.isEmpty = false →
      C.subobject X.E.T X.E.P.composites X.E.P.enums ty path.toList = some (off, sty) →
      ZeroSize X.E.T X.E.P.composites X.E.P.enums sty k es → ZRun X ty (off + k * es) es zs K → GroupsR X ty gs l →
      GroupsR X ty (.run off es (k + K) :: gs) (.zero path :: (zs ++ l))

theorem zeroAt_spec {X : SCtx} {ty : QualType} {i : InitStep} {off k es}
    (h : zeroAt X.E.T X.E.P.composites X.E.P.enums ty i = some (off, k, es)) :
    ∃ path sty, i = .zero path ∧ path.isEmpty = false ∧
      C.subobject X.E.T X.E.P.composites X.E.P.enums ty path.toList = some (off, sty) ∧
      ZeroSize X.E.T X.E.P.composites X.E.P.enums sty k es := by
  cases i with
  | store _ _ => simp [zeroAt] at h
  | string _ _ _ => simp [zeroAt] at h
  | zero path =>
    simp only [zeroAt] at h
    by_cases hne : path.isEmpty = true
    · simp [hne] at h
    · rw [if_neg hne] at h
      cases hsub : C.subobject X.E.T X.E.P.composites X.E.P.enums ty path.toList with
      | none => rw [hsub] at h; cases h
      | some p =>
        obtain ⟨o, sty⟩ := p
        rw [hsub] at h
        simp only at h
        cases hzs : zeroShape X.E.T X.E.P.composites X.E.P.enums sty with
        | none => rw [hzs] at h; cases h
        | some q =>
          rw [hzs] at h
          cases h
          exact ⟨path, sty, rfl, by simpa using hne, hsub, zeroShape_spec hzs⟩

theorem groupCons_spec {X : SCtx} {ty : QualType} (i : InitStep) {gs l} (h : GroupsR X ty gs l) :
    GroupsR X ty (groupCons X.E.T X.E.P.composites X.E.P.enums ty i gs) (i :: l) := by
  unfold groupCons
  split
  · rename_i off k es off' es' K gs' hz
    split
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨path, sty, rfl, hne, hsub, hzs⟩ := zeroAt_spec hz
      cases h with
      | run hne' hsub' hzs' hzr' hg =>
        have := GroupsR.run hne hsub hzs (.cons hsub' hzs' hzr') hg
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
    · exact .one h
  · rename_i off k es j gs' hz
    split
    · rename_i off' k' es' hj
      split
      · rename_i hc
        obtain ⟨rfl, rfl⟩ := hc
        obtain ⟨path, sty, rfl, hne, hsub, hzs⟩ := zeroAt_spec hz
        obtain ⟨path', sty', rfl, -, hsub', hzs'⟩ := zeroAt_spec hj
        cases h with
        | one hg =>
          have := GroupsR.run (zs := [.zero path']) (K := k' + 0) hne hsub hzs (.cons hsub' hzs' .nil) hg
          simpa using this
      · exact .one h
    · exact .one h
  · exact .one h

theorem initGroups_spec {X : SCtx} {ty : QualType} :
    ∀ l : List InitStep, GroupsR X ty (initGroups X.E.T X.E.P.composites X.E.P.enums ty l) l
  | [] => .nil
  | i :: rest => groupCons_spec i (initGroups_spec rest)

/-- `initGroup X s ty g`. -/
inductive LowGAt (fl : Bool) (X : SCtx) (s : SlotId) (ty : QualType) : InitGroup → Nat → St → Nat → Prop
  | one {i n st n'} : LowIAt fl X s ty i n st n' → LowGAt fl X s ty (.one i) n st n'
  | run {off es k n co base n₁ cs n₂} : OffR (.slot s) off n co base n₁ → ZeroL base es k n₁ cs n₂ →
      LowGAt fl X s ty (.run off es k) n (seqList (co ++ cs)) n₂

/-- `LowGAt` without the floats slice. -/
abbrev LowG := LowGAt false

theorem run_initGroup {X : SCtx} {sl ty g s st s'} (h : (initGroup X sl ty g fl).run s = .ok (st, s')) :
    LowGAt fl X sl ty g s.next st s'.next ∧ s'.out = s.out := by
  cases g with
  | one i =>
    obtain ⟨hI, ho⟩ := run_initStep (by simpa [initGroup] using h)
    exact ⟨.one hI, ho⟩
  | run off es k =>
    rw [initGroup] at h
    obtain ⟨⟨st₁, u⟩, s₃, h₃, k₃⟩ := run_bind h
    obtain ⟨s₄, h₄, rfl, hn₃, ho₃⟩ := run_sub h₃
    obtain ⟨rfl, rfl⟩ := run_pure k₃
    obtain ⟨base, s₅, h₅, k₅⟩ := run_bind h₄
    obtain ⟨co, hemo, hoff⟩ := run_offsetAddr h₅
    obtain ⟨cs, hemc, hzr⟩ := run_zeroLoop k₅
    refine ⟨?_, ho₃⟩
    rw [em_nil (hemo.trans hemc), hn₃]
    exact .run hoff hzr

theorem lowIs_of_groups {X : SCtx} {sl ty} :
    ∀ {gs l}, GroupsR X ty gs l → ∀ {n sts n'}, Pw₃ (LowGAt fl X sl ty) gs n sts n' → LowIsAt fl X sl ty l n sts n'
  | _, _, .nil, _, _, _, .nil => .nil
  | _, _, .one hg, _, _, _, .cons (.one hI) hs => .cons hI (lowIs_of_groups hg hs)
  | _, _, .run hne hsub hzs hzr hg, _, _, _, .cons (.run ho hz) hs => .zrun hne hsub hzs hzr ho hz (lowIs_of_groups hg hs)

/-! ### Statements -/

/-- The context without its first label number, which the relational
lowering does not track (`LowS.case`). -/
def _root_.VerifiedCC.Compile.Lower.SCtx.noLb (X : SCtx) : SCtx := { X with lb := 0 }

theorem CondSAt.noLb {X : SCtx} {c n sc cv n'} : CondSAt fl X c n sc cv n' → CondSAt fl X.noLb c n sc cv n'
  | .mk h₁ h₂ => .mk h₁ h₂

theorem TestSAt.noLb {X : SCtx} {c n t n'} : TestSAt fl X c n t n' → TestSAt fl X.noLb c n t n'
  | .mk h => .mk h.noLb

theorem SwVAt.noLb {X : SCtx} {e n sc v n'} : SwVAt fl X e n sc v n' → SwVAt fl X.noLb e n sc v n'
  | .mk h => .mk h

theorem LowStepAt.noLb {X : SCtx} {e n st n'} : LowStepAt fl X e n st n' → LowStepAt fl X.noLb e n st n'
  | .some h => .some h
  | .none => .none

theorem LowIAt.noLb {X : SCtx} {sl ty i n st n'} : LowIAt fl X sl ty i n st n' → LowIAt fl X.noLb sl ty i n st n'
  | .store h₁ h₂ h₃ h₄ h₅ h₆ h₇ => .store h₁ h₂ h₃ h₄ h₅ h₆ h₇
  | .zero h₁ h₂ h₃ h₄ => .zero h₁ h₂ h₃ h₄
  | .string h₁ h₂ h₃ h₄ => .string h₁ h₂ h₃ h₄

theorem ZRun.noLb {X : SCtx} {ty} : ∀ {off es zs K}, ZRun X ty off es zs K → ZRun X.noLb ty off es zs K
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons h₁ h₂ hs => .cons h₁ h₂ hs.noLb

theorem LowIsAt.noLb {X : SCtx} {sl ty} : ∀ {is n sts n'}, LowIsAt fl X sl ty is n sts n' → LowIsAt fl X.noLb sl ty is n sts n'
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons h hs => .cons h.noLb hs.noLb
  | _, _, _, _, .zrun h₁ h₂ h₃ h₄ h₅ h₆ hs => .zrun h₁ h₂ h₃ h₄.noLb h₅ h₆ hs.noLb

/-- The inversion property of a statement. -/
def SInvAt (fl : Bool) (X : SCtx) (st : Ast.Stmt) : Prop :=
  ∀ s st' s', (stmt X st fl).run s = .ok (st', s') → LowSAt fl X.noLb st s.next st' s'.next ∧ s'.out = s.out

/-- `SInvAt` without the floats slice. -/
abbrev SInv := SInvAt false

/-- The inversion property of a statement list. -/
def SLInvAt (fl : Bool) (X : SCtx) (ss : List Ast.Stmt) : Prop :=
  ∀ s sts s', (stmtList X ss fl).run s = .ok (sts, s') → LowSLAt fl X.noLb ss s.next sts s'.next ∧ s'.out = s.out

/-- `SLInvAt` without the floats slice. -/
abbrev SLInv := SLInvAt false

theorem lowIs_of_pw {X : SCtx} {sl ty} :
    ∀ {is n sts n'}, Pw₃ (LowIAt fl X sl ty) is n sts n' → LowIsAt fl X sl ty is n sts n'
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons h hs => .cons h (lowIs_of_pw hs)

theorem slots_of_pw {X : SCtx} :
    ∀ {xs n ss n'}, Pw₃ (fun x n s n' => X.E.slotOf x = some s ∧ n' = n) xs n ss n' →
      xs.map X.E.slotOf = ss.map some ∧ n' = n
  | _, _, _, _, .nil => ⟨rfl, rfl⟩
  | _, _, _, _, .cons ⟨h, e⟩ hs => by
    obtain ⟨h', e'⟩ := slots_of_pw hs
    exact ⟨by simp [h, h'], e'.trans e⟩

theorem sinv_fail {X : SCtx} {st : Ast.Stmt}
    (h : ∀ s, ∀ p : St × LState, (stmt X st fl).run s = .ok p → False) : SInvAt fl X st :=
  fun s _ _ h' => (h s _ h').elim

theorem sinv_expr {X : SCtx} {e}
    (ih : ∀ body, Frontend.Stmt.voidStmtExpr? (.expr e) = some body → SLInvAt fl X body.toList) :
    SInvAt fl X (.expr e) := by
  intro s st s' h
  rw [stmt] at h
  split at h
  · rename_i body hv
    split at h
    · rename_i hok
      obtain ⟨es⟩ := body
      rw [stmts] at h
      obtain ⟨sts, s₁, h₁, k₁⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure k₁
      obtain ⟨hl, ho⟩ := ih _ hv _ _ _ h₁
      exact ⟨.stmtExpr hv hok hl, ho⟩
    · exact (run_fail h).elim
  · exact run_exprStmt h

theorem sinv_init {X : SCtx} {x steps} : SInvAt fl X (.init x steps) := by
  intro s st s' h
  rw [stmt] at h
  split at h
  case h_2 => exact (run_fail h).elim
  rename_i sl hsl
  split at h
  case h_2 => exact (run_fail h).elim
  rename_i lv hlv
  obtain ⟨pre, s₁, h₁, k₁⟩ := run_bind h
  obtain ⟨ss, s₂, h₂, k₂⟩ := run_bind k₁
  obtain ⟨rfl, rfl⟩ := run_pure k₂
  obtain ⟨hp, ho₂⟩ := run_mapM (P := LowGAt fl X sl lv.type) (fun _ _ _ _ h => run_initGroup h) h₂
  have hl := lowIs_of_groups (initGroups_spec steps.toList) hp
  unfold initPreL at h₁
  split at h₁
  · rename_i hco
    obtain ⟨st, s₃, h₃, k₃⟩ := run_bind h₁
    obtain ⟨rfl, rfl⟩ := run_pure k₃
    obtain ⟨hI, ho₃⟩ := run_initStep (fl := fl) (X := X) (sl := sl) (ty := lv.type) (i := .zero #[]) (by rw [initStep]; rw [initStep] at h₃; exact h₃)
    refine ⟨.init hsl hlv (LowIsAt.noLb ?_), ho₂.trans ho₃⟩
    simp only [C.initPre, hco, ite_true, List.cons_append, List.nil_append]
    exact .cons hI hl
  · rename_i hco
    obtain ⟨rfl, rfl⟩ := run_pure h₁
    refine ⟨.init hsl hlv (LowIsAt.noLb ?_), ho₂⟩
    simpa [C.initPre, hco] using hl

theorem sinv_block {X : SCtx} {xs body} (ih : SLInvAt fl X body.toList) : SInvAt fl X (.block xs body) := by
  intro s st s' h
  rw [stmt] at h
  obtain ⟨ss, s₁, h₁, k₁⟩ := run_bind h
  obtain ⟨hp, ho₁⟩ := run_mapM (P := fun x n s n' => X.E.slotOf x = some s ∧ n' = n) (fun x s b s' h => by
    split at h
    · obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨⟨by assumption, rfl⟩, rfl⟩
    · exact (run_fail h).elim) h₁
  obtain ⟨hm, hn₁⟩ := slots_of_pw hp
  obtain ⟨b, s₂, h₂, k₂⟩ := run_bind k₁
  obtain ⟨rfl, rfl⟩ := run_pure k₂
  obtain ⟨es⟩ := body
  rw [stmts] at h₂
  obtain ⟨sts, s₃, h₃, k₃⟩ := run_bind h₂
  obtain ⟨rfl, rfl⟩ := run_pure k₃
  obtain ⟨hl, ho₃⟩ := ih _ _ _ h₃
  refine ⟨.block hm (by rw [← hn₁]; exact hl), ho₃.trans ho₁⟩

theorem sinv_ite {X : SCtx} {c t e} (iht : SInvAt fl X t) (ihe : SInvAt fl (X.shift (nlabels t)) e) : SInvAt fl X (.ite c t e) := by
  intro s st s' h
  rw [stmt] at h
  obtain ⟨⟨sc, ⟨w, sg, ec⟩⟩, s₁, h₁, k₁⟩ := run_bind h
  obtain ⟨hc, ho₁⟩ := run_condStmt h₁
  obtain ⟨st₁, s₂, h₂, k₂⟩ := run_bind k₁
  obtain ⟨hl₁, ho₂⟩ := iht _ _ _ h₂
  obtain ⟨st₂, s₃, h₃, k₃⟩ := run_bind k₂
  obtain ⟨hl₂, ho₃⟩ := ihe _ _ _ h₃
  obtain ⟨rfl, rfl⟩ := run_pure k₃
  exact ⟨.ite hc.noLb hl₁ hl₂, ho₃.trans (ho₂.trans ho₁)⟩

theorem sinv_while {X : SCtx} {c body} (ih : SInvAt fl X.loopBody body) : SInvAt fl X (.while c body) := by
  intro s st s' h
  rw [stmt] at h
  obtain ⟨test, s₁, h₁, k₁⟩ := run_bind h
  obtain ⟨ht, ho₁⟩ := run_loopTest h₁
  obtain ⟨b, s₂, h₂, k₂⟩ := run_bind k₁
  obtain ⟨hl, ho₂⟩ := ih _ _ _ h₂
  obtain ⟨rfl, rfl⟩ := run_pure k₂
  exact ⟨.while ht.noLb hl, ho₂.trans ho₁⟩

theorem sinv_doWhile {X : SCtx} {c body} (ih : SInvAt fl X.loopBody body) : SInvAt fl X (.doWhile body c) := by
  intro s st s' h
  rw [stmt] at h
  obtain ⟨b, s₁, h₁, k₁⟩ := run_bind h
  obtain ⟨hl, ho₁⟩ := ih _ _ _ h₁
  obtain ⟨test, s₂, h₂, k₂⟩ := run_bind k₁
  obtain ⟨ht, ho₂⟩ := run_loopTest h₂
  obtain ⟨rfl, rfl⟩ := run_pure k₂
  exact ⟨.doWhile hl ht.noLb, ho₂.trans ho₁⟩

theorem sinv_for {fi : ForInit} {X : SCtx} {c step body} (ih : SInvAt fl X.loopBody body) : SInvAt fl X (.for c step body fi) := by
  intro s st s' h
  cases c with
  | none =>
    cases step with
    | none =>
      rw [stmt] at h
      obtain ⟨test, s₁, h₁, k₁⟩ := run_bind h
      obtain ⟨b, s₂, h₂, k₂⟩ := run_bind k₁
      obtain ⟨hl, ho₂⟩ := ih _ _ _ h₂
      obtain ⟨st₃, s₃, h₃, k₃⟩ := run_bind k₂
      obtain ⟨rfl, rfl⟩ := run_pure k₃
      have hst : LowStepAt fl X none s₂.next st₃ s'.next ∧ s'.out = s₂.out := by
        (obtain ⟨rfl, rfl⟩ := run_pure h₃; exact ⟨.none, rfl⟩)
      obtain ⟨hst, ho₃⟩ := hst
      (obtain ⟨rfl, rfl⟩ := run_pure h₁; exact ⟨.forNone hl hst.noLb, ho₃.trans ho₂⟩)
    | some e =>
      rw [stmt] at h
      obtain ⟨test, s₁, h₁, k₁⟩ := run_bind h
      obtain ⟨b, s₂, h₂, k₂⟩ := run_bind k₁
      obtain ⟨hl, ho₂⟩ := ih _ _ _ h₂
      obtain ⟨st₃, s₃, h₃, k₃⟩ := run_bind k₂
      obtain ⟨rfl, rfl⟩ := run_pure k₃
      have hst : LowStepAt fl X (some e) s₂.next st₃ s'.next ∧ s'.out = s₂.out := by
        (obtain ⟨code, r, hl', rfl, ho⟩ := run_stepStmt h₃; exact ⟨.some hl', ho⟩)
      obtain ⟨hst, ho₃⟩ := hst
      (obtain ⟨rfl, rfl⟩ := run_pure h₁; exact ⟨.forNone hl hst.noLb, ho₃.trans ho₂⟩)
  | some c =>
    cases step with
    | none =>
      rw [stmt] at h
      obtain ⟨test, s₁, h₁, k₁⟩ := run_bind h
      obtain ⟨b, s₂, h₂, k₂⟩ := run_bind k₁
      obtain ⟨hl, ho₂⟩ := ih _ _ _ h₂
      obtain ⟨st₃, s₃, h₃, k₃⟩ := run_bind k₂
      obtain ⟨rfl, rfl⟩ := run_pure k₃
      have hst : LowStepAt fl X none s₂.next st₃ s'.next ∧ s'.out = s₂.out := by
        (obtain ⟨rfl, rfl⟩ := run_pure h₃; exact ⟨.none, rfl⟩)
      obtain ⟨hst, ho₃⟩ := hst
      (obtain ⟨ht, ho₁⟩ := run_loopTest h₁; exact ⟨.forTest ht.noLb hl hst.noLb, ho₃.trans (ho₂.trans ho₁)⟩)
    | some e =>
      rw [stmt] at h
      obtain ⟨test, s₁, h₁, k₁⟩ := run_bind h
      obtain ⟨b, s₂, h₂, k₂⟩ := run_bind k₁
      obtain ⟨hl, ho₂⟩ := ih _ _ _ h₂
      obtain ⟨st₃, s₃, h₃, k₃⟩ := run_bind k₂
      obtain ⟨rfl, rfl⟩ := run_pure k₃
      have hst : LowStepAt fl X (some e) s₂.next st₃ s'.next ∧ s'.out = s₂.out := by
        (obtain ⟨code, r, hl', rfl, ho⟩ := run_stepStmt h₃; exact ⟨.some hl', ho⟩)
      obtain ⟨hst, ho₃⟩ := hst
      (obtain ⟨ht, ho₁⟩ := run_loopTest h₁; exact ⟨.forTest ht.noLb hl hst.noLb, ho₃.trans (ho₂.trans ho₁)⟩)

theorem run_switchVal {X : SCtx} {e s sc v s'} (h : (switchVal X e fl).run s = .ok ((sc, v), s')) :
    SwVAt fl X e s.next sc v s'.next ∧ s'.out = s.out := by
  unfold switchVal at h
  obtain ⟨s₁, h₁, rfl, hn, ho⟩ := run_sub h
  obtain ⟨code, ⟨t, x⟩, s₂, hem, hl, k₂⟩ := bindRV (rvalue_inv _) h₁
  cases t with
  | ptr => exact (run_fail k₂).elim
  | flt _ => exact (run_fail k₂).elim
  | int w sg =>
    obtain ⟨rfl, rfl⟩ := run_pure k₂
    refine ⟨?_, ho⟩
    rw [em_nil hem, hn]; exact .mk hl

theorem sinv_switch {X : SCtx} {e body} (ih : SInvAt fl X.switchBody body) : SInvAt fl X (.switch e body) := by
  intro s st s' h
  rw [stmt] at h
  obtain ⟨⟨sc, ⟨w, sg, ev⟩⟩, s₁, h₁, k₁⟩ := run_bind h
  obtain ⟨hv, ho₁⟩ := run_switchVal h₁
  obtain ⟨b, s₂, h₂, k₂⟩ := run_bind k₁
  obtain ⟨hl, ho₂⟩ := ih _ _ _ h₂
  obtain ⟨rfl, rfl⟩ := run_pure k₂
  exact ⟨.switch hv.noLb hl, ho₂.trans ho₁⟩

theorem sinv_case {X : SCtx} {lo hi t} (ih : SInvAt fl (X.shift 1) t) : SInvAt fl X (.case lo hi t) := by
  intro s st s' h
  rw [stmt] at h
  obtain ⟨b, s₁, h₁, k₁⟩ := run_bind h
  obtain ⟨hl, ho₁⟩ := ih _ _ _ h₁
  obtain ⟨rfl, rfl⟩ := run_pure k₁
  exact ⟨.case hl, ho₁⟩

theorem sinv_default {X : SCtx} {t} (ih : SInvAt fl (X.shift 1) t) : SInvAt fl X (.default t) := by
  intro s st s' h
  rw [stmt] at h
  obtain ⟨b, s₁, h₁, k₁⟩ := run_bind h
  obtain ⟨hl, ho₁⟩ := ih _ _ _ h₁
  obtain ⟨rfl, rfl⟩ := run_pure k₁
  exact ⟨.dflt hl, ho₁⟩

theorem sinv_label {X : SCtx} {lb t} (ih : SInvAt fl (X.shift 1) t) : SInvAt fl X (.label lb t) := by
  intro s st s' h
  rw [stmt] at h
  split at h
  case isFalse => exact (run_fail h).elim
  case isTrue hl₀ =>
    obtain ⟨b, s₁, h₁, k₁⟩ := run_bind h
    obtain ⟨hl, ho₁⟩ := ih _ _ _ h₁
    obtain ⟨rfl, rfl⟩ := run_pure k₁
    exact ⟨.label hl₀ hl, ho₁⟩

theorem sinv_goto {X : SCtx} {lb} : SInvAt fl X (.goto lb) := by
  intro s st s' h
  rw [stmt] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨.goto (by assumption), rfl⟩
  · exact (run_fail h).elim

theorem sinv_break {X : SCtx} : SInvAt fl X .break := by
  intro s st s' h
  rw [stmt] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨.brk (by assumption), rfl⟩
  · exact (run_fail h).elim

theorem sinv_continue {X : SCtx} : SInvAt fl X .continue := by
  intro s st s' h
  rw [stmt] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨.cont (by assumption), rfl⟩
  · exact (run_fail h).elim

theorem sinv_retSome {X : SCtx} {e} : SInvAt fl X (.ret (some e)) := by
  intro s st s' h
  rw [stmt] at h
  split at h
  · rename_i k hk
    unfold retMem at h
    split at h
    · rename_i x fc fe rp ty c l
      split at h
      · exact (run_fail h).elim
      · rename_i hv
        split at h
        · rename_i m hm
          obtain ⟨⟨st₁, r⟩, s₁, h₁, k₁⟩ := run_bind h
          obtain ⟨s₂, h₂, rfl, hn, ho⟩ := run_sub h₁
          obtain ⟨rfl, rfl⟩ := run_pure k₁
          obtain ⟨code, hem, hl⟩ := lvalue_inv _ _ _ _ h₂
          refine ⟨?_, ho⟩
          rw [em_nil hem, hn]
          exact .retMem hk (by simpa [Ast.Expr.ty] using hv) hm hl
        · exact (run_fail h).elim
    · exact (run_fail h).elim
  · rename_i hk
    obtain ⟨⟨st₁, r⟩, s₁, h₁, k₁⟩ := run_bind h
    obtain ⟨s₂, h₂, rfl, hn, ho⟩ := run_sub h₁
    obtain ⟨rfl, rfl⟩ := run_pure k₁
    obtain ⟨code, hem, hl⟩ := rvalue_inv _ _ _ _ h₂
    refine ⟨?_, ho⟩
    rw [em_nil hem, hn]; exact .retSome (fun k h => hk k h) hl

theorem sinv_retNone {X : SCtx} : SInvAt fl X (.ret none) := by
  intro s st s' h
  rw [stmt] at h
  obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨.retNone, rfl⟩

theorem sinv_null {X : SCtx} : SInvAt fl X .null := by
  intro s st s' h
  rw [stmt] at h
  obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨.null, rfl⟩

theorem sinv_vlaBound {X : SCtx} {x sz} : SInvAt fl X (.vlaBound x sz) := by
  intro s st s' h
  rw [stmt] at h
  obtain ⟨⟨st₁, u⟩, s₁, h₁, k₁⟩ := run_bind h
  obtain ⟨s₂, h₂, rfl, hn, ho⟩ := run_sub h₁
  obtain ⟨rfl, rfl⟩ := run_pure k₁
  obtain ⟨cs, v, s₃, hem, hl, k₃⟩ := bindRV (rvalue_inv sz) h₂
  obtain ⟨a, s₄, h₄, k₄⟩ := run_bind k₃
  obtain ⟨rfl, rfl⟩ := run_asInt h₄
  obtain ⟨sl, al, hsl, hal, hn₅, ho₅⟩ := run_boundInit k₄
  refine ⟨?_, ho⟩
  rw [em_nil (hem.trans (Em.push ho₅)), hn, hn₅]
  exact .vlaBound hl hsl hal

theorem sinv_vmDecl {X : SCtx} {x} : SInvAt fl X (.vmDecl x) := by
  intro s st s' h
  rw [stmt] at h
  obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨.vmDecl, rfl⟩

theorem sinv_vmStatic {X : SCtx} {g t} : SInvAt fl X (.vmStatic g t) := by
  intro s st s' h
  rw [stmt] at h
  obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨.vmStatic, rfl⟩

mutual
/-- **Statements**: every successful lowering of a statement is
described by `LowS`, and leaves the emitted code unchanged. -/
theorem stmt_inv : ∀ (X : SCtx) (st : Ast.Stmt), SInvAt fl X st
  | X, .expr e => sinv_expr fun body h => stmtList_inv X body.toList
  | _, .init _ _ => sinv_init
  | X, .block _ body => sinv_block (stmtList_inv X body.toList)
  | X, .ite _ t e => sinv_ite (stmt_inv X t) (stmt_inv (X.shift (nlabels t)) e)
  | X, .while _ body => sinv_while (stmt_inv X.loopBody body)
  | X, .doWhile body _ => sinv_doWhile (stmt_inv X.loopBody body)
  | X, .for _ _ body _ => sinv_for (stmt_inv X.loopBody body)
  | _, .break => sinv_break
  | _, .continue => sinv_continue
  | _, .ret (some _) => sinv_retSome
  | _, .ret none => sinv_retNone
  | _, .null => sinv_null
  | X, .switch _ body => sinv_switch (stmt_inv X.switchBody body)
  | X, .case _ _ t => sinv_case (stmt_inv (X.shift 1) t)
  | X, .default t => sinv_default (stmt_inv (X.shift 1) t)
  | X, .label _ t => sinv_label (stmt_inv (X.shift 1) t)
  | _, .goto _ => sinv_goto
  | _, .computedGoto _ => sinv_fail fun _ _ h => by rw [stmt] at h; exact run_fail h
  | _, .vlaBound .. => sinv_vlaBound
  | _, .vlaAlloc .. => sinv_fail fun _ _ h => by rw [stmt] at h; exact run_fail h
  | _, .vlaFree .. => sinv_fail fun _ _ h => by rw [stmt] at h; exact run_fail h
  | _, .vlaExit .. => sinv_fail fun _ _ h => by rw [stmt] at h; exact run_fail h
  | _, .vmDecl .. => sinv_vmDecl
  | _, .vmStatic .. => sinv_vmStatic
  | _, .asm .. => sinv_fail fun _ _ h => by rw [stmt] at h; exact run_fail h
  | _, .pragma .. => sinv_fail fun _ _ h => by rw [stmt] at h; exact run_fail h
  termination_by _ st => sizeOf st
  decreasing_by all_goals first | exact Frontend.Stmt.voidStmtExpr?_sizeOf_toList h | decreasing_tactic |
    (simp only [Stmt.block.sizeOf_spec, Frontend.array_sizeOf_eq]; omega)

theorem stmtList_inv : ∀ (X : SCtx) (ss : List Ast.Stmt), SLInvAt fl X ss
  | _, [] => fun s sts s' h => by
    rw [stmtList] at h; obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨.nil, rfl⟩
  | X, st :: ss => fun s sts s' h => by
    rw [stmtList] at h
    obtain ⟨st₁, s₁, h₁, k₁⟩ := run_bind h
    obtain ⟨hl, ho₁⟩ := stmt_inv X st _ _ _ h₁
    obtain ⟨sts₁, s₂, h₂, k₂⟩ := run_bind k₁
    obtain ⟨hls, ho₂⟩ := stmtList_inv (X.shift (nlabels st)) ss _ _ _ h₂
    obtain ⟨rfl, rfl⟩ := run_pure k₂
    exact ⟨.cons hl hls, ho₂.trans ho₁⟩
  termination_by _ ss => sizeOf ss
end

end VerifiedCC.Proof.Lower
