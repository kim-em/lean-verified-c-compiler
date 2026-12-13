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
for one initialisation step of an automatic object, `ZeroR` for its zero
stores. The constructors follow `stmt`, `initStep` and `zeroStores` case
by case; `stmt_inv` proves that every successful lowering is described
by them, from the inversion of expressions (`CodeInv.lean`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-- `zeroStores base es off k`: `k` zero stores of `es` bytes from
offset `off`. -/
inductive ZeroR (base : Expr .ptr) (es : Nat) : Nat → Nat → Nat → List St → Nat → Prop
  | nil {off n} : ZeroR base es off 0 n [] n
  | cons {off k n w co a n₁ cs n₂} : bitsOf (8 * es) = some w → OffR base off n co a n₁ →
      ZeroR base es (off + es) k n₁ cs n₂ →
      ZeroR base es off (k + 1) n (co ++ [.instr (.store a (constOf w false 0) 1)] ++ cs) n₂

/-- The number and size of the scalars a zero initialisation of a
subobject of type `q` stores. -/
inductive ZeroSize (T : Target) (q : QualType) : Nat → Nat → Prop
  | arr {e k es} : q.ty = .array e (.fixed k) → C.scalarSize T e.ty = some es → ZeroSize T q k es
  | one {es} : (∀ e k, q.ty ≠ .array e (.fixed k)) → C.scalarSize T q.ty = some es → ZeroSize T q 1 es

/-- `initStep X s ty i`. -/
inductive LowI (X : SCtx) (s : SlotId) (ty : QualType) : InitStep → Nat → St → Nat → Prop
  | store {path e n off sty t al code v n₁ co addr n₂} : C.subobject X.E.T ty path.toList = some (off, sty) →
      styOf? X.E.T sty.ty = some t → C.alignOf X.E.T sty.ty = some al →
      LowR X.E e n code (some ⟨t, v⟩) n₁ → OffR (.slot s) off n₁ co addr n₂ →
      LowI X s ty (.store path e) n (seqList (code ++ co ++ [.instr (.store addr v al)])) n₂
  | zero {path n off sty k es co base n₁ cs n₂} : C.subobject X.E.T ty path.toList = some (off, sty) →
      ZeroSize X.E.T sty k es → OffR (.slot s) off n co base n₁ → ZeroR base es 0 k n₁ cs n₂ →
      LowI X s ty (.zero path) n (seqList (co ++ cs)) n₂

/-- A list of initialisation steps. -/
inductive LowIs (X : SCtx) (s : SlotId) (ty : QualType) : List InitStep → Nat → List St → Nat → Prop
  | nil {n} : LowIs X s ty [] n [] n
  | cons {i is n st n₁ sts n₂} : LowI X s ty i n st n₁ → LowIs X s ty is n₁ sts n₂ →
      LowIs X s ty (i :: is) n (st :: sts) n₂

/-- `condStmt X c`: the condition's code and the integer it branches on. -/
inductive CondS (X : SCtx) : Ast.Expr → Nat → St → ((w : Bits) × (s : Bool) × Expr (.int w s)) → Nat → Prop
  | mk {c n code v n₁ cc cv n₂} : LowR X.E c n code (some v) n₁ → CondR v n₁ cc cv n₂ →
      CondS X c n (seqList (code ++ cc)) cv n₂

/-- `loopTest X c`. -/
inductive TestS (X : SCtx) : Ast.Expr → Nat → St → Nat → Prop
  | mk {c n sc cv n₁} : CondS X c n sc cv n₁ → TestS X c n (.seq sc (.ite cv.2.2 .skip (.exit 0))) n₁

mutual
/-- `stmt X st`, from fresh temporary `n`. -/
inductive LowS : SCtx → Ast.Stmt → Nat → St → Nat → Prop
  | expr {X e n code r n₁} : LowR X.E e n code r n₁ → LowS X (.expr e) n (seqList code) n₁
  | init {X x steps n s lv sts n₁} : X.E.slotOf x = some s → X.vars.find? (·.name == x) = some lv →
      LowIs X s lv.type steps.toList n sts n₁ → LowS X (.init x steps) n (seqList sts) n₁
  | block {X xs body n ss sts n₁} : xs.toList.map X.E.slotOf = ss.map some →
      LowSL X body.toList n sts n₁ → LowS X (.block xs body) n (.scope ss (seqList sts)) n₁
  | ite {X c t e n sc cv n₁ st n₂ se n₃} : CondS X c n sc cv n₁ → LowS X t n₁ st n₂ → LowS X e n₂ se n₃ →
      LowS X (.ite c t e) n (.seq sc (.ite cv.2.2 st se)) n₃
  | while {X c body n test n₁ b n₂} : TestS X c n test n₁ → LowS X.loopBody body n₁ b n₂ →
      LowS X (.while c body) n (.loop (.seq test (.block b))) n₂
  | doWhile {X body c n b n₁ test n₂} : LowS X.loopBody body n b n₁ → TestS X c n₁ test n₂ →
      LowS X (.doWhile body c) n (.loop (.seq (.block b) test)) n₂
  | forTest {X c step body n test n₁ b n₂ st n₃} : TestS X c n test n₁ → LowS X.loopBody body n₁ b n₂ →
      LowStep X step n₂ st n₃ → LowS X (.for (some c) step body) n (.loop (.seq test (.seq (.block b) st))) n₃
  | forNone {X step body n b n₂ st n₃} : LowS X.loopBody body n b n₂ →
      LowStep X step n₂ st n₃ → LowS X (.for none step body) n (.loop (.seq .skip (.seq (.block b) st))) n₃
  | brk {X k n} : X.brk = some k → LowS X .break n (.exit k) n
  | cont {X k n} : X.cont = some k → LowS X .continue n (.exit k) n
  | retSome {X e n code r n₁} : LowR X.E e n code r n₁ → LowS X (.ret (some e)) n (.seq (seqList code) (.ret r)) n₁
  | retNone {X n} : LowS X (.ret none) n (.ret none) n
  | null {X n} : LowS X .null n .skip n

/-- The step of a `for`. -/
inductive LowStep : SCtx → Option Ast.Expr → Nat → St → Nat → Prop
  | some {X e n code r n₁} : LowR X.E e n code r n₁ → LowStep X (some e) n (seqList code) n₁
  | none {X n} : LowStep X none n .skip n

/-- `stmtList X ss`. -/
inductive LowSL : SCtx → List Ast.Stmt → Nat → List St → Nat → Prop
  | nil {X n} : LowSL X [] n [] n
  | cons {X s ss n st n₁ sts n₂} : LowS X s n st n₁ → LowSL X ss n₁ sts n₂ → LowSL X (s :: ss) n (st :: sts) n₂
end

/-! ### Inverting the runs -/

/-- Three-place pointwise relation of two lists through a threaded
counter. -/
inductive Pw₃ {α β : Type} (P : α → Nat → β → Nat → Prop) : List α → Nat → List β → Nat → Prop
  | nil {n} : Pw₃ P [] n [] n
  | cons {a as n b n₁ bs n₂} : P a n b n₁ → Pw₃ P as n₁ bs n₂ → Pw₃ P (a :: as) n (b :: bs) n₂

variable {α β : Type}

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

theorem run_exprStmt {X : SCtx} {e s st s'} (h : (exprStmt X e).run s = .ok (st, s')) :
    ∃ code r, LowR X.E e s.next code r s'.next ∧ st = seqList code ∧ s'.out = s.out := by
  unfold exprStmt at h
  obtain ⟨⟨st₁, r⟩, s₁, h₁, k₁⟩ := run_bind h
  obtain ⟨s₂, h₂, rfl, hn, ho⟩ := run_sub h₁
  obtain ⟨rfl, rfl⟩ := run_pure k₁
  obtain ⟨code, hem, hl⟩ := rvalue_inv _ _ _ _ h₂
  exact ⟨code, r, by rw [hn]; exact hl, by rw [em_nil hem], ho⟩

theorem run_condStmt {X : SCtx} {c s sc cv s'} (h : (condStmt X c).run s = .ok ((sc, cv), s')) :
    CondS X c s.next sc cv s'.next ∧ s'.out = s.out := by
  unfold condStmt at h
  obtain ⟨s₁, h₁, rfl, hn, ho⟩ := run_sub h
  obtain ⟨code, v, s₂, hem, hl, k₂⟩ := bindRV (rvalue_inv _) h₁
  obtain ⟨cc, hemc, hc⟩ := run_condOf k₂
  refine ⟨?_, ho⟩
  rw [em_nil (hem.trans hemc), hn]; exact .mk hl hc

theorem run_loopTest {X : SCtx} {c s st s'} (h : (loopTest X c).run s = .ok (st, s')) :
    TestS X c s.next st s'.next ∧ s'.out = s.out := by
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

theorem run_zeroStores {base : Expr .ptr} {es : Nat} :
    ∀ {k off s l s'}, (zeroStores base es off k).run s = .ok (l, s') →
      l = [] ∧ ∃ code, Em s s' code ∧ ZeroR base es off k s.next code s'.next
  | 0, off, s, l, s', h => by
    rw [zeroStores] at h; obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨rfl, [], Em.refl rfl, .nil⟩
  | k + 1, off, s, l, s', h => by
    rw [zeroStores] at h
    split at h
    case h_2 => exact (run_fail_bind h).elim
    rename_i w hw
    obtain ⟨w', s₁, h₁, k₁⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h₁
    obtain ⟨a, s₂, h₂, k₂⟩ := run_bind k₁
    obtain ⟨co, hemo, ho⟩ := run_offsetAddr h₂
    obtain ⟨u, s₃, h₃, k₃⟩ := run_bind k₂
    obtain ⟨hn₃, ho₃⟩ := run_emitI h₃
    obtain ⟨rfl, cs, hemc, hz⟩ := run_zeroStores k₃
    refine ⟨rfl, _, (hemo.trans (Em.push ho₃)).trans hemc, ?_⟩
    rw [hn₃] at hz; exact .cons hw ho hz

theorem run_initStep {X : SCtx} {sl ty i s st s'} (h : (initStep X sl ty i).run s = .ok (st, s')) :
    LowI X sl ty i s.next st s'.next ∧ s'.out = s.out := by
  cases i with
  | string _ _ _ => rw [initStep] at h; exact (run_fail h).elim
  | store path e =>
    rw [initStep] at h
    split at h
    case h_2 => exact (run_fail h).elim
    · rename_i hsub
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
      obtain ⟨hn₈, ho₈⟩ := run_emitI k₇
      refine ⟨?_, ho₃⟩
      rw [em_nil ((hem.trans hemo).trans (Em.push ho₈)), hn₃, hn₈]
      exact .store hsub ht hal hl hoff
  | zero path =>
    rw [initStep] at h
    split at h
    case h_2 => exact (run_fail h).elim
    · rename_i hsub
      split at h
      · rename_i et q a k heq
        split at h
        case h_2 => exact (run_fail_bind h).elim
        rename_i es hes
        obtain ⟨x, s₁, h₁, k₁⟩ := run_bind h
        obtain ⟨rfl, rfl⟩ := run_pure h₁
        have hz : ZeroSize X.E.T _ k es := .arr (e := ⟨et, q, a⟩) heq hes
        obtain ⟨⟨st₁, u⟩, s₃, h₃, k₃⟩ := run_bind k₁
        obtain ⟨s₄, h₄, rfl, hn₃, ho₃⟩ := run_sub h₃
        obtain ⟨rfl, rfl⟩ := run_pure k₃
        obtain ⟨base, s₅, h₅, k₅⟩ := run_bind h₄
        obtain ⟨co, hemo, hoff⟩ := run_offsetAddr h₅
        obtain ⟨stores, s₆, h₆, k₆⟩ := run_bind k₅
        obtain ⟨rfl, cs, hemc, hzr⟩ := run_zeroStores h₆
        rw [List.forM_eq_forM, List.forM_nil] at k₆
        obtain ⟨-, rfl⟩ := run_pure k₆
        refine ⟨?_, ho₃⟩
        rw [em_nil (hemo.trans hemc), hn₃]
        exact .zero hsub hz hoff hzr
      · rename_i t hne
        split at h
        case h_2 => exact (run_fail_bind h).elim
        rename_i es hes
        obtain ⟨x, s₁, h₁, k₁⟩ := run_bind h
        obtain ⟨rfl, rfl⟩ := run_pure h₁
        have hz : ZeroSize X.E.T _ 1 es := .one (fun e k' he' => by
          obtain ⟨et, q, a⟩ := e
          exact hne et q a k' he') hes
        obtain ⟨⟨st₁, u⟩, s₃, h₃, k₃⟩ := run_bind k₁
        obtain ⟨s₄, h₄, rfl, hn₃, ho₃⟩ := run_sub h₃
        obtain ⟨rfl, rfl⟩ := run_pure k₃
        obtain ⟨base, s₅, h₅, k₅⟩ := run_bind h₄
        obtain ⟨co, hemo, hoff⟩ := run_offsetAddr h₅
        obtain ⟨stores, s₆, h₆, k₆⟩ := run_bind k₅
        obtain ⟨rfl, cs, hemc, hzr⟩ := run_zeroStores h₆
        rw [List.forM_eq_forM, List.forM_nil] at k₆
        obtain ⟨-, rfl⟩ := run_pure k₆
        refine ⟨?_, ho₃⟩
        rw [em_nil (hemo.trans hemc), hn₃]
        exact .zero hsub hz hoff hzr

/-! ### Statements -/

/-- The inversion property of a statement. -/
def SInv (X : SCtx) (st : Ast.Stmt) : Prop :=
  ∀ s st' s', (stmt X st).run s = .ok (st', s') → LowS X st s.next st' s'.next ∧ s'.out = s.out

/-- The inversion property of a statement list. -/
def SLInv (X : SCtx) (ss : List Ast.Stmt) : Prop :=
  ∀ s sts s', (stmtList X ss).run s = .ok (sts, s') → LowSL X ss s.next sts s'.next ∧ s'.out = s.out

theorem lowIs_of_pw {X : SCtx} {sl ty} :
    ∀ {is n sts n'}, Pw₃ (LowI X sl ty) is n sts n' → LowIs X sl ty is n sts n'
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
    (h : ∀ s, ∀ p : St × LState, (stmt X st).run s = .ok p → False) : SInv X st :=
  fun s _ _ h' => (h s _ h').elim

theorem sinv_expr {X : SCtx} {e} : SInv X (.expr e) := by
  intro s st s' h
  rw [stmt] at h
  obtain ⟨code, r, hl, rfl, ho⟩ := run_exprStmt h
  exact ⟨.expr hl, ho⟩

theorem sinv_init {X : SCtx} {x steps} : SInv X (.init x steps) := by
  intro s st s' h
  rw [stmt] at h
  split at h
  case h_2 => exact (run_fail h).elim
  rename_i sl hsl
  split at h
  case h_2 => exact (run_fail h).elim
  rename_i lv hlv
  obtain ⟨sts, s₁, h₁, k₁⟩ := run_bind h
  obtain ⟨hp, ho⟩ := run_mapM (P := LowI X sl lv.type) (fun _ _ _ _ h => run_initStep h) h₁
  obtain ⟨rfl, rfl⟩ := run_pure k₁
  exact ⟨.init hsl hlv (lowIs_of_pw hp), ho⟩

theorem sinv_block {X : SCtx} {xs body} (ih : SLInv X body.toList) : SInv X (.block xs body) := by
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

theorem sinv_ite {X : SCtx} {c t e} (iht : SInv X t) (ihe : SInv X e) : SInv X (.ite c t e) := by
  intro s st s' h
  rw [stmt] at h
  obtain ⟨⟨sc, ⟨w, sg, ec⟩⟩, s₁, h₁, k₁⟩ := run_bind h
  obtain ⟨hc, ho₁⟩ := run_condStmt h₁
  obtain ⟨st₁, s₂, h₂, k₂⟩ := run_bind k₁
  obtain ⟨hl₁, ho₂⟩ := iht _ _ _ h₂
  obtain ⟨st₂, s₃, h₃, k₃⟩ := run_bind k₂
  obtain ⟨hl₂, ho₃⟩ := ihe _ _ _ h₃
  obtain ⟨rfl, rfl⟩ := run_pure k₃
  exact ⟨.ite hc hl₁ hl₂, ho₃.trans (ho₂.trans ho₁)⟩

theorem sinv_while {X : SCtx} {c body} (ih : SInv X.loopBody body) : SInv X (.while c body) := by
  intro s st s' h
  rw [stmt] at h
  obtain ⟨test, s₁, h₁, k₁⟩ := run_bind h
  obtain ⟨ht, ho₁⟩ := run_loopTest h₁
  obtain ⟨b, s₂, h₂, k₂⟩ := run_bind k₁
  obtain ⟨hl, ho₂⟩ := ih _ _ _ h₂
  obtain ⟨rfl, rfl⟩ := run_pure k₂
  exact ⟨.while ht hl, ho₂.trans ho₁⟩

theorem sinv_doWhile {X : SCtx} {c body} (ih : SInv X.loopBody body) : SInv X (.doWhile body c) := by
  intro s st s' h
  rw [stmt] at h
  obtain ⟨b, s₁, h₁, k₁⟩ := run_bind h
  obtain ⟨hl, ho₁⟩ := ih _ _ _ h₁
  obtain ⟨test, s₂, h₂, k₂⟩ := run_bind k₁
  obtain ⟨ht, ho₂⟩ := run_loopTest h₂
  obtain ⟨rfl, rfl⟩ := run_pure k₂
  exact ⟨.doWhile hl ht, ho₂.trans ho₁⟩

theorem sinv_for {X : SCtx} {c step body} (ih : SInv X.loopBody body) : SInv X (.for c step body) := by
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
      have hst : LowStep X none s₂.next st₃ s'.next ∧ s'.out = s₂.out := by
        (obtain ⟨rfl, rfl⟩ := run_pure h₃; exact ⟨.none, rfl⟩)
      obtain ⟨hst, ho₃⟩ := hst
      (obtain ⟨rfl, rfl⟩ := run_pure h₁; exact ⟨.forNone hl hst, ho₃.trans ho₂⟩)
    | some e =>
      rw [stmt] at h
      obtain ⟨test, s₁, h₁, k₁⟩ := run_bind h
      obtain ⟨b, s₂, h₂, k₂⟩ := run_bind k₁
      obtain ⟨hl, ho₂⟩ := ih _ _ _ h₂
      obtain ⟨st₃, s₃, h₃, k₃⟩ := run_bind k₂
      obtain ⟨rfl, rfl⟩ := run_pure k₃
      have hst : LowStep X (some e) s₂.next st₃ s'.next ∧ s'.out = s₂.out := by
        (obtain ⟨code, r, hl', rfl, ho⟩ := run_exprStmt h₃; exact ⟨.some hl', ho⟩)
      obtain ⟨hst, ho₃⟩ := hst
      (obtain ⟨rfl, rfl⟩ := run_pure h₁; exact ⟨.forNone hl hst, ho₃.trans ho₂⟩)
  | some c =>
    cases step with
    | none =>
      rw [stmt] at h
      obtain ⟨test, s₁, h₁, k₁⟩ := run_bind h
      obtain ⟨b, s₂, h₂, k₂⟩ := run_bind k₁
      obtain ⟨hl, ho₂⟩ := ih _ _ _ h₂
      obtain ⟨st₃, s₃, h₃, k₃⟩ := run_bind k₂
      obtain ⟨rfl, rfl⟩ := run_pure k₃
      have hst : LowStep X none s₂.next st₃ s'.next ∧ s'.out = s₂.out := by
        (obtain ⟨rfl, rfl⟩ := run_pure h₃; exact ⟨.none, rfl⟩)
      obtain ⟨hst, ho₃⟩ := hst
      (obtain ⟨ht, ho₁⟩ := run_loopTest h₁; exact ⟨.forTest ht hl hst, ho₃.trans (ho₂.trans ho₁)⟩)
    | some e =>
      rw [stmt] at h
      obtain ⟨test, s₁, h₁, k₁⟩ := run_bind h
      obtain ⟨b, s₂, h₂, k₂⟩ := run_bind k₁
      obtain ⟨hl, ho₂⟩ := ih _ _ _ h₂
      obtain ⟨st₃, s₃, h₃, k₃⟩ := run_bind k₂
      obtain ⟨rfl, rfl⟩ := run_pure k₃
      have hst : LowStep X (some e) s₂.next st₃ s'.next ∧ s'.out = s₂.out := by
        (obtain ⟨code, r, hl', rfl, ho⟩ := run_exprStmt h₃; exact ⟨.some hl', ho⟩)
      obtain ⟨hst, ho₃⟩ := hst
      (obtain ⟨ht, ho₁⟩ := run_loopTest h₁; exact ⟨.forTest ht hl hst, ho₃.trans (ho₂.trans ho₁)⟩)

theorem sinv_break {X : SCtx} : SInv X .break := by
  intro s st s' h
  rw [stmt] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨.brk (by assumption), rfl⟩
  · exact (run_fail h).elim

theorem sinv_continue {X : SCtx} : SInv X .continue := by
  intro s st s' h
  rw [stmt] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨.cont (by assumption), rfl⟩
  · exact (run_fail h).elim

theorem sinv_retSome {X : SCtx} {e} : SInv X (.ret (some e)) := by
  intro s st s' h
  rw [stmt] at h
  obtain ⟨⟨st₁, r⟩, s₁, h₁, k₁⟩ := run_bind h
  obtain ⟨s₂, h₂, rfl, hn, ho⟩ := run_sub h₁
  obtain ⟨rfl, rfl⟩ := run_pure k₁
  obtain ⟨code, hem, hl⟩ := rvalue_inv _ _ _ _ h₂
  refine ⟨?_, ho⟩
  rw [em_nil hem, hn]; exact .retSome hl

theorem sinv_retNone {X : SCtx} : SInv X (.ret none) := by
  intro s st s' h
  rw [stmt] at h
  obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨.retNone, rfl⟩

theorem sinv_null {X : SCtx} : SInv X .null := by
  intro s st s' h
  rw [stmt] at h
  obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨.null, rfl⟩

mutual
/-- **Statements**: every successful lowering of a statement is
described by `LowS`, and leaves the emitted code unchanged. -/
theorem stmt_inv : ∀ (X : SCtx) (st : Ast.Stmt), SInv X st
  | _, .expr _ => sinv_expr
  | _, .init _ _ => sinv_init
  | X, .block _ body => sinv_block (stmtList_inv X body.toList)
  | X, .ite _ t e => sinv_ite (stmt_inv X t) (stmt_inv X e)
  | X, .while _ body => sinv_while (stmt_inv X.loopBody body)
  | X, .doWhile body _ => sinv_doWhile (stmt_inv X.loopBody body)
  | X, .for _ _ body => sinv_for (stmt_inv X.loopBody body)
  | _, .break => sinv_break
  | _, .continue => sinv_continue
  | _, .ret (some _) => sinv_retSome
  | _, .ret none => sinv_retNone
  | _, .null => sinv_null
  | _, .switch _ _ => sinv_fail (fun _ _ h => by rw [stmt] at h; exact run_fail h)
  | _, .case _ _ _ => sinv_fail (fun _ _ h => by rw [stmt] at h; exact run_fail h)
  | _, .default _ => sinv_fail (fun _ _ h => by rw [stmt] at h; exact run_fail h)
  | _, .label _ _ => sinv_fail (fun _ _ h => by rw [stmt] at h; exact run_fail h)
  | _, .goto _ => sinv_fail (fun _ _ h => by rw [stmt] at h; exact run_fail h)

theorem stmtList_inv : ∀ (X : SCtx) (ss : List Ast.Stmt), SLInv X ss
  | _, [] => fun s sts s' h => by
    rw [stmtList] at h; obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨.nil, rfl⟩
  | X, st :: ss => fun s sts s' h => by
    rw [stmtList] at h
    obtain ⟨st₁, s₁, h₁, k₁⟩ := run_bind h
    obtain ⟨hl, ho₁⟩ := stmt_inv X st _ _ _ h₁
    obtain ⟨sts₁, s₂, h₂, k₂⟩ := run_bind k₁
    obtain ⟨hls, ho₂⟩ := stmtList_inv X ss _ _ _ h₂
    obtain ⟨rfl, rfl⟩ := run_pure k₂
    exact ⟨.cons hl hls, ho₂.trans ho₁⟩
end

end VerifiedCC.Proof.Lower
