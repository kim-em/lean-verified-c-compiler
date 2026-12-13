/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Pipeline
import VerifiedCC.Proof.Lower.SliceFacts

/-!
# The checks after linearisation pass on a lowered unit

`lin_checks_of_lower`: the linearisation of a lowered unit passes the
pipeline's checks after linearisation (`Compile.checkLinearised`): lane
D's `ShapeExtra` and the bridge's `progExtra`. This is
`Main.total_of_passes`'s premise `lin_checks`.

The proof has three layers, each reusable for other facts about the code
the passes produce:

* **`Lc` statements** (`Lc.Stmt.Every PI PC PR s`): every instruction of
  `s` satisfies `PI`, every condition of an `ite` `PC`, every returned
  value `PR`. `Every.of_check`: an `Lc.Ok` function's body has calls
  agreeing with their signatures and returns of its result type.
* **Linearisation** (`Linearise.every_blocks`): if a function body is
  `Every PI PC PR` (and `PR none`), every block of its linearisation is
  `BlockEvery PI PC PR`: no block parameters, every `op` instruction
  `PI`, every branch condition `PC` with argument-free edges, every jump
  argument-free, every return `PR`.
* **Lowering** (`Lower.lowS_every`, from `lowR_every` and the other
  relations of `Code.lean`/`CodeStmt.lean`): the code the lowering of a
  `Typed1` function produces names only declared slots (`SlotsLt`: slot
  numbers below the number of the function's objects) and has no
  `ptrDiff` (`Typed1` has no pointer subtraction), so every `ptrDiff`
  scale condition holds (`Select.scaleOkB`).

Owner: lane T (totality).
-/

namespace VerifiedCC.IR.Lc

open VerifiedCC.IR

/-! ## Every item of an `Lc` statement -/

section
variable (PI : Instr → Prop) (PC : ∀ {w : Bits} {s : Bool}, Expr (.int w s) → Prop) (PR : Option AExpr → Prop)

/-- Every instruction of the statement satisfies `PI`, every condition of
an `ite` `PC`, and every returned value `PR`. -/
def Stmt.Every : Stmt → Prop
  | .skip | .exit _ => True
  | .instr i => PI i
  | .seq a b => a.Every ∧ b.Every
  | .ite c a b => PC c ∧ a.Every ∧ b.Every
  | .block b | .loop b | .scope _ b => b.Every
  | .ret v => PR v
end

section
variable {PI PI' : Instr → Prop} {PC PC' : ∀ {w : Bits} {s : Bool}, Expr (.int w s) → Prop}
  {PR PR' : Option AExpr → Prop}

theorem Stmt.Every.and (s : Stmt) (h : s.Every PI PC PR) (h' : s.Every PI' PC' PR') :
    s.Every (fun i => PI i ∧ PI' i) (fun c => PC c ∧ PC' c) (fun v => PR v ∧ PR' v) := by
  induction s with
  | skip | exit _ => trivial
  | instr _ => exact ⟨h, h'⟩
  | seq a b iha ihb => exact ⟨iha h.1 h'.1, ihb h.2 h'.2⟩
  | ite c a b iha ihb => exact ⟨⟨h.1, h'.1⟩, iha h.2.1 h'.2.1, ihb h.2.2 h'.2.2⟩
  | block b ih | loop b ih | scope _ b ih => exact ih h h'
  | ret _ => exact ⟨h, h'⟩

theorem Stmt.Every.mono (hI : ∀ i, PI i → PI' i) (hC : ∀ {w s} (c : Expr (.int w s)), PC c → PC' c)
    (hR : ∀ v, PR v → PR' v) (s : Stmt) (h : s.Every PI PC PR) : s.Every PI' PC' PR' := by
  induction s with
  | skip | exit _ => trivial
  | instr _ => exact hI _ h
  | seq a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | ite c a b iha ihb => exact ⟨hC _ h.1, iha h.2.1, ihb h.2.2⟩
  | block b ih | loop b ih | scope _ b ih => exact ih h
  | ret _ => exact hR _ h

/-- An `Lc.Ok` body (`Stmt.check`): calls agree with their signatures,
returned values have the result type. -/
theorem Stmt.Every.of_check {ret : Option Sty} (s : Stmt) : ∀ {depth : Nat}, s.check ret depth = true →
    s.Every (fun i => i.sigOk = true) (fun _ => True) (fun v => ∀ e, v = some e → some e.1 = ret) := by
  induction s with
  | skip | exit _ => intros; trivial
  | instr _ => intro _ h; exact h
  | seq a b iha ihb =>
    intro _ h; simp only [Stmt.check, Bool.and_eq_true] at h; exact ⟨iha h.1, ihb h.2⟩
  | ite c a b iha ihb =>
    intro _ h; simp only [Stmt.check, Bool.and_eq_true] at h; exact ⟨trivial, iha h.1, ihb h.2⟩
  | block b ih | loop b ih | scope _ b ih => intro _ h; simp only [Stmt.check] at h; exact ih h
  | ret v =>
    intro _ h e he; subst he
    simp only [Stmt.check, beq_iff_eq, Option.map_some] at h; exact h

theorem every_seqList : ∀ {l : List Stmt}, (∀ s ∈ l, s.Every PI PC PR) → (Compile.Lower.seqList l).Every PI PC PR
  | [], _ => trivial
  | [s], h => h s (by simp)
  | s :: t :: l, h => ⟨h s (by simp), every_seqList fun s' hs' => h s' (List.mem_cons_of_mem _ hs')⟩

end

end VerifiedCC.IR.Lc

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR

/-! ## Every item of the linearised code -/

section
variable (PI : IR.Instr → Prop) (PC : ∀ {w : Bits} {s : Bool}, Expr (.int w s) → Prop) (PR : Option AExpr → Prop)

/-- A `Cfg` instruction whose operation satisfies `PI`. -/
def InstEvery : Cfg.Inst → Prop
  | .op i => PI i
  | .alloc _ | .free _ => True

/-- A terminator: a jump without arguments, a branch on a `PC` condition
with argument-free edges, or a `PR` return. -/
def TermEvery : Cfg.Term → Prop
  | .jump e => e.args = []
  | .branch c t f => PC c ∧ t.args = [] ∧ f.args = []
  | .ret v => PR v

def TailEvery (t : Tail) : Prop := (∀ i ∈ t.1, InstEvery PI i) ∧ TermEvery PC PR t.2

/-- A block linearisation builds: no parameters, its instructions and
terminator as above. -/
def BlockEvery (b : Cfg.Block) : Prop :=
  b.params = [] ∧ (∀ i ∈ b.body, InstEvery PI i) ∧ TermEvery PC PR b.term

def StEvery (st : St) : Prop := ∀ lb ∈ st.blocks, BlockEvery PI PC PR lb.2
end

section
variable {PI : IR.Instr → Prop} {PC : ∀ {w : Bits} {s : Bool}, Expr (.int w s) → Prop} {PR : Option AExpr → Prop}

theorem stEvery_emit {l : IR.Label} {t : Tail} {st : St} (hs : StEvery PI PC PR st) (ht : TailEvery PI PC PR t) :
    StEvery PI PC PR (emit l t st) := by
  intro lb hlb
  simp only [emit, List.mem_append, List.mem_singleton] at hlb
  rcases hlb with h | rfl
  · exact hs lb h
  · exact ⟨rfl, ht.1, ht.2⟩

theorem stEvery_fresh {st : St} (hs : StEvery PI PC PR st) : StEvery PI PC PR (fresh st).2 := hs

theorem stEvery_mat {t : Tail} {st : St} (hs : StEvery PI PC PR st) (ht : TailEvery PI PC PR t) :
    StEvery PI PC PR (mat t st).2 := by
  unfold mat
  split
  · exact hs
  · exact stEvery_emit (stEvery_fresh hs) ht

theorem tailEvery_branch {w : Bits} {s : Bool} {c : Expr (.int w s)} {l₁ l₂ : IR.Label} (h : PC c) :
    TailEvery PI PC PR ([], .branch c ⟨l₁, []⟩ ⟨l₂, []⟩) := by
  exact And.intro (fun _ hx => nomatch hx) (And.intro h (And.intro rfl rfl))

theorem tailEvery_ret {v : Option AExpr} (h : PR v) : TailEvery PI PC PR ([], .ret v) := by
  exact And.intro (fun _ hx => nomatch hx) h

theorem tailEvery_goto (l : IR.Label) : TailEvery PI PC PR ([], goto l) := ⟨by simp, rfl⟩

theorem tailEvery_exit (hn : PR none) : ∀ (env : List Ctl) (n : Nat) (acc : List SlotId),
    TailEvery PI PC PR (exitTail env n acc)
  | [], _, _ => ⟨by simp [exitTail], hn⟩
  | .scope _ :: env, n, _ => by simp only [exitTail]; exact tailEvery_exit hn env n _
  | .target _ :: _, 0, acc => by
    refine ⟨fun i hi => ?_, rfl⟩
    cases acc with
    | nil => simp [exitTail, freeOf] at hi
    | cons a acc => simp only [exitTail, freeOf, List.mem_singleton] at hi; subst hi; trivial
  | .target _ :: env, n + 1, _ => by simp only [exitTail]; exact tailEvery_exit hn env n _

/-- **Linearising an `Every` statement** in front of an `Every` tail,
from `Every` blocks: the tail and the blocks it returns are `Every`. -/
theorem go_every (hn : PR none) : ∀ (s : Lc.Stmt) (env : List Ctl) (k : Tail) (st : St),
    s.Every PI PC PR → TailEvery PI PC PR k → StEvery PI PC PR st →
      TailEvery PI PC PR (go s env k st).1 ∧ StEvery PI PC PR (go s env k st).2
  | .skip, _, _, _, _, hk, hs => ⟨hk, hs⟩
  | .instr i, _, k, _, h, hk, hs => by
    refine ⟨⟨fun x hx => ?_, hk.2⟩, hs⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h
    · exact hk.1 x hx
  | .seq a b, env, k, st, h, hk, hs => by
    obtain ⟨hk', hs'⟩ := go_every hn b env k st h.2 hk hs
    exact go_every hn a env _ _ h.1 hk' hs'
  | .ite c a b, env, k, st, h, hk, hs => by
    have h1 := stEvery_mat hs hk
    obtain ⟨ka, sa⟩ := go_every hn a env ([], goto (mat k st).1) _ h.2.1 (tailEvery_goto _) h1
    have h2 := stEvery_mat sa ka
    obtain ⟨kb, sb⟩ := go_every hn b env ([], goto (mat k st).1) _ h.2.2 (tailEvery_goto _) h2
    exact ⟨tailEvery_branch h.1, stEvery_mat sb kb⟩
  | .block b, env, k, st, h, hk, hs =>
    go_every hn b _ ([], goto (mat k st).1) _ h (tailEvery_goto _) (stEvery_mat hs hk)
  | .loop b, env, k, st, h, hk, hs => by
    obtain ⟨kb, sb⟩ := go_every hn b (.target (mat k st).1 :: env) ([], goto (fresh (mat k st).2).1)
      (fresh (mat k st).2).2 h (tailEvery_goto _) (stEvery_fresh (stEvery_mat hs hk))
    exact ⟨tailEvery_goto _, stEvery_emit sb kb⟩
  | .exit n, env, _, _, _, _, hs => ⟨tailEvery_exit hn env n [], hs⟩
  | .scope ss b, env, k, st, h, hk, hs => by
    obtain ⟨kb, sb⟩ := go_every hn b (.scope ss :: env) (.free ss :: k.1, k.2) st h
      ⟨fun i hi => by
        rcases List.mem_cons.1 hi with rfl | hi
        · trivial
        · exact hk.1 i hi, hk.2⟩ hs
    refine ⟨⟨fun i hi => ?_, kb.2⟩, sb⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · trivial
    · exact kb.1 i hi
  | .ret v, _, _, _, h, _, hs => ⟨tailEvery_ret h, hs⟩

/-- **Every block of a linearised function** is `BlockEvery`, if its
body is `Every`. -/
theorem every_blocks (hn : PR none) {f : Lc.Func} (h : f.body.Every PI PC PR) :
    ∀ lb ∈ (lineariseFunc f).blocks, BlockEvery PI PC PR lb.2 := by
  have := go_every hn f.body [] ([], .ret none) ⟨0, []⟩ h ⟨by simp, hn⟩ (fun _ h => nomatch h)
  exact stEvery_emit (stEvery_fresh this.2) this.1

end

end VerifiedCC.Compile.Linearise

namespace VerifiedCC.Proof.Lower

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Backend.X64.Select (exprSlots argsSlots instrSlots scaleOkB)

/-! ## The slots and instructions of the lowered code -/

/-- Every slot an expression names is below `N`. -/
def SlotsLt (N : Nat) {t : Sty} (e : Expr t) : Prop := ∀ s ∈ exprSlots e, s < N

/-- An instruction naming only slots below `N`, with no `ptrDiff` scale
out of range. -/
def IOk (N : Nat) (i : IR.Instr) : Prop := scaleOkB i = true ∧ ∀ s ∈ instrSlots i, s < N

def COk (N : Nat) {w : Bits} {s : Bool} (c : Expr (.int w s)) : Prop := SlotsLt N c

def ROk (N : Nat) (v : Option AExpr) : Prop := ∀ e, v = some e → SlotsLt N e.2

/-- Lowered code all of whose statements are `Every (IOk N) (COk N) (ROk N)`. -/
def CodeOk (N : Nat) (code : List St) : Prop := ∀ st ∈ code, st.Every (IOk N) (COk N) (ROk N)

section simps
variable {N : Nat}

@[simp] theorem slotsLt_temp {t : Sty} (x : Temp t) : SlotsLt N (.temp x) ↔ True := by simp [SlotsLt, exprSlots]
@[simp] theorem slotsLt_const {w : Bits} {s : Bool} (v : BitVec w.n) : SlotsLt N (Expr.const (w := w) (s := s) v) ↔ True := by
  simp [SlotsLt, exprSlots]
@[simp] theorem slotsLt_sym (g : SymRef) : SlotsLt N (.sym g) ↔ True := by simp [SlotsLt, exprSlots]
@[simp] theorem slotsLt_null : SlotsLt N (.null) ↔ True := by simp [SlotsLt, exprSlots]
@[simp] theorem slotsLt_slot (s : SlotId) : SlotsLt N (.slot s) ↔ s < N := by simp [SlotsLt, exprSlots]
@[simp] theorem slotsLt_bin {w s} {o} (a b : Expr (.int w s)) : SlotsLt N (.bin o a b) ↔ SlotsLt N a ∧ SlotsLt N b := by
  simp [SlotsLt, exprSlots, or_imp, forall_and]
@[simp] theorem slotsLt_shift {w s w' s'} {o} (a : Expr (.int w s)) (b : Expr (.int w' s')) :
    SlotsLt N (.shift o a b) ↔ SlotsLt N a ∧ SlotsLt N b := by
  simp [SlotsLt, exprSlots, or_imp, forall_and]
@[simp] theorem slotsLt_cmp {w s} {o} (a b : Expr (.int w s)) : SlotsLt N (.cmp o a b) ↔ SlotsLt N a ∧ SlotsLt N b := by
  simp [SlotsLt, exprSlots, or_imp, forall_and]
@[simp] theorem slotsLt_un {w s} {o} (a : Expr (.int w s)) : SlotsLt N (.un o a) ↔ SlotsLt N a := by simp [SlotsLt, exprSlots]
@[simp] theorem slotsLt_lnot {w s} (a : Expr (.int w s)) : SlotsLt N (.lnot a) ↔ SlotsLt N a := by simp [SlotsLt, exprSlots]
@[simp] theorem slotsLt_conv {w s w' s'} (a : Expr (.int w s)) : SlotsLt N (.conv (w' := w') (s' := s') a) ↔ SlotsLt N a := by
  simp [SlotsLt, exprSlots]

theorem argsSlots_lt {args : List AExpr} : (∀ s ∈ argsSlots args, s < N) ↔ ∀ a ∈ args, SlotsLt N a.2 := by
  induction args with
  | nil => simp [argsSlots]
  | cons a l ih =>
    obtain ⟨t, e⟩ := a
    simp only [argsSlots, List.mem_append, or_imp, forall_and, ih, List.mem_cons, forall_eq_or_imp]; simp [SlotsLt]

@[simp] theorem rOk_none : ROk N none ↔ True := by simp [ROk]
@[simp] theorem rOk_some (e : AExpr) : ROk N (some e) ↔ SlotsLt N e.2 := by simp [ROk]
@[simp] theorem cOk_iff {w s} (c : Expr (.int w s)) : COk N c ↔ SlotsLt N c := Iff.rfl

@[simp] theorem codeOk_nil : CodeOk N [] ↔ True := by simp [CodeOk]
@[simp] theorem codeOk_cons {st : St} {l : List St} :
    CodeOk N (st :: l) ↔ st.Every (IOk N) (COk N) (ROk N) ∧ CodeOk N l := by simp [CodeOk]
@[simp] theorem codeOk_append {a b : List St} : CodeOk N (a ++ b) ↔ CodeOk N a ∧ CodeOk N b := by
  simp [CodeOk, or_imp, forall_and]

@[simp] theorem every_instr {i : IR.Instr} : (Lc.Stmt.instr i).Every (IOk N) (COk N) (ROk N) ↔ IOk N i := Iff.rfl
@[simp] theorem every_skip : (Lc.Stmt.skip).Every (IOk N) (COk N) (ROk N) ↔ True := Iff.rfl
@[simp] theorem every_exit {k} : (Lc.Stmt.exit k).Every (IOk N) (COk N) (ROk N) ↔ True := Iff.rfl
@[simp] theorem every_ret {v} : (Lc.Stmt.ret v).Every (IOk N) (COk N) (ROk N) ↔ ROk N v := Iff.rfl
@[simp] theorem every_seq {a b : St} : (Lc.Stmt.seq a b).Every (IOk N) (COk N) (ROk N) ↔
    a.Every (IOk N) (COk N) (ROk N) ∧ b.Every (IOk N) (COk N) (ROk N) := Iff.rfl
@[simp] theorem every_ite {w s} {c : Expr (.int w s)} {a b : St} : (Lc.Stmt.ite c a b).Every (IOk N) (COk N) (ROk N) ↔
    SlotsLt N c ∧ a.Every (IOk N) (COk N) (ROk N) ∧ b.Every (IOk N) (COk N) (ROk N) := Iff.rfl
@[simp] theorem every_block {b : St} : (Lc.Stmt.block b).Every (IOk N) (COk N) (ROk N) ↔
    b.Every (IOk N) (COk N) (ROk N) := Iff.rfl
@[simp] theorem every_loop {b : St} : (Lc.Stmt.loop b).Every (IOk N) (COk N) (ROk N) ↔
    b.Every (IOk N) (COk N) (ROk N) := Iff.rfl
@[simp] theorem every_scope {ss} {b : St} : (Lc.Stmt.scope ss b).Every (IOk N) (COk N) (ROk N) ↔
    b.Every (IOk N) (COk N) (ROk N) := Iff.rfl

theorem every_seqList' {l : List St} (h : CodeOk N l) : (seqList l).Every (IOk N) (COk N) (ROk N) :=
  Lc.every_seqList h

@[simp] theorem iOk_set {t} (x : Temp t) (e : Expr t) : IOk N (.set x e) ↔ SlotsLt N e := by
  simp [IOk, scaleOkB, instrSlots, SlotsLt]
@[simp] theorem iOk_load {t} (x : Temp t) (p : Expr .ptr) (al : Nat) : IOk N (.load x p al) ↔ SlotsLt N p := by
  simp [IOk, scaleOkB, instrSlots, SlotsLt]
@[simp] theorem iOk_store {t} (p : Expr .ptr) (v : Expr t) (al : Nat) :
    IOk N (.store p v al) ↔ SlotsLt N p ∧ SlotsLt N v := by
  simp [IOk, scaleOkB, instrSlots, SlotsLt, or_imp, forall_and]
@[simp] theorem iOk_init {t} (p : Expr .ptr) (v : Expr t) (al : Nat) :
    IOk N (.init p v al) ↔ SlotsLt N p ∧ SlotsLt N v := by
  simp [IOk, scaleOkB, instrSlots, SlotsLt, or_imp, forall_and]
@[simp] theorem iOk_ptrAdd (x : Temp .ptr) (p : Expr .ptr) (k : Expr .offset) (sc : Nat) :
    IOk N (.ptrAdd x p k sc) ↔ SlotsLt N p ∧ SlotsLt N k := by
  simp [IOk, scaleOkB, instrSlots, SlotsLt, or_imp, forall_and]
@[simp] theorem iOk_ptrCmp (x : Temp .cint) (o : Cmp) (p q : Expr .ptr) :
    IOk N (.ptrCmp x o p q) ↔ SlotsLt N p ∧ SlotsLt N q := by
  simp [IOk, scaleOkB, instrSlots, SlotsLt, or_imp, forall_and]
@[simp] theorem iOk_ptrToInt {w s} (x : Temp (.int w s)) (p : Expr .ptr) : IOk N (.ptrToInt x p) ↔ SlotsLt N p := by
  simp [IOk, scaleOkB, instrSlots, SlotsLt]
@[simp] theorem iOk_intToPtr {w s} (x : Temp .ptr) (e : Expr (.int w s)) : IOk N (.intToPtr x e) ↔ SlotsLt N e := by
  simp [IOk, scaleOkB, instrSlots, SlotsLt]
@[simp] theorem iOk_ptrTruth (x : Temp .cint) (p : Expr .ptr) : IOk N (.ptrTruth x p) ↔ SlotsLt N p := by
  simp [IOk, scaleOkB, instrSlots, SlotsLt]
@[simp] theorem iOk_callDirect (d : Option ATemp) (f : SymRef) (sig : Sig) (args : List AExpr) :
    IOk N (.call d (.direct f) sig args) ↔ ∀ a ∈ args, SlotsLt N a.2 := by
  simp only [IOk, scaleOkB, instrSlots, true_and]; exact argsSlots_lt

end simps

/-! ## The relations of the lowering -/

section rels
variable {N : Nat}

theorem condR_ok {v n cc cv n'} (h : CondR v n cc cv n') (hv : SlotsLt N v.2) :
    CodeOk N cc ∧ SlotsLt N cv.2.2 := by
  cases h <;> simp_all

theorem truthR_ok {x v st} (h : TruthR x v st) (hv : SlotsLt N v.2) : st.Every (IOk N) (COk N) (ROk N) := by
  cases h <;> simp_all [constOf]

theorem ptrAddR_ok {p sc vi sub n code x n'} (h : PtrAddR p sc vi sub n code x n') (hp : SlotsLt N p)
    (hv : SlotsLt N vi.2) : CodeOk N code ∧ SlotsLt N x := by
  cases h <;> simp_all

theorem offR_ok {base off n code a n'} (h : OffR base off n code a n') (hb : SlotsLt N base) :
    CodeOk N code ∧ SlotsLt N a := by
  cases h <;> simp_all [constOf]

theorem arithR_ok {op va vb r} (h : ArithR op va vb r) (ha : SlotsLt N va.2) (hb : SlotsLt N vb.2) :
    SlotsLt N r.2 := by
  cases h <;> simp_all

theorem zeroR_ok {base es off k n cs n'} (h : ZeroR base es off k n cs n') (hb : SlotsLt N base) : CodeOk N cs := by
  induction h with
  | nil => simp
  | cons _ ho _ ih =>
    obtain ⟨h1, h2⟩ := offR_ok ho hb
    simp_all [constOf]

/-- The callee of a `Typed1` call is direct and has no code. -/
theorem calleeR_direct {X : ECtx} {Y : Typed1.Ctx} {fn n code callee n'} (h : CalleeR X fn n code callee n')
    (ht : Typed1.callee Y fn = true) : code = [] ∧ ∃ f, callee = .direct f := by
  cases h with
  | direct => exact ⟨rfl, _, rfl⟩
  | indirect hd =>
    exfalso
    unfold Typed1.callee at ht
    split at ht
    · simp [directOf] at hd
    · cases ht

end rels

/-! ## Lowered expressions -/

theorem node_cmp {Y : Typed1.Ctx} {op k a b ty} (h : Typed1.node' Y ty (.cmp op k a b) = true) :
    Typed1.expr Y a = true ∧ Typed1.expr Y b = true := by
  cases k <;> simp_all [Typed1.node']
  all_goals (rename_i n; split at h <;> simp_all)

theorem node_conv {Y : Typed1.Ctx} {k e ty} (hk : k = .intPromotion ∨ k = .usualArith ∨ k = .defaultArgPromotion ∨ k = .assign ∨ k = .cast)
    (h : Typed1.node' Y ty (.conv k e) = true) : Typed1.expr Y e = true := by
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp_all [Typed1.node']


section exprs
variable {N : Nat} {X : ECtx} (hN : ∀ x s, X.slotOf x = some s → s < N) {Y : Typed1.Ctx}
include hN

mutual
theorem lowR_ok : ∀ {e n code r n'}, LowR X e n code r n' → Typed1.expr Y e = true → CodeOk N code ∧ ROk N r
  | _, _, _, _, _, .intConst _, _ => by simp [constOf]
  | _, _, _, _, _, .load hl _ _, ht => by
    have := lowL_ok hl (by simp_all [Typed1.expr, Typed1.node'])
    simp_all
  | _, _, _, _, _, .arrayDecay hl, ht => by
    have := lowL_ok hl (by simp_all [Typed1.expr, Typed1.node'])
    simp_all
  | _, _, _, _, _, .funDecay _, ht => by simp [Typed1.expr, Typed1.node', Typed1.intConv] at ht
  | _, _, _, _, _, .toVoid h, ht => by
    have := lowR_ok h (by simp_all [Typed1.expr, Typed1.node'])
    simp_all
  | _, _, _, _, _, .nullPtr h _, ht => by
    have := lowR_ok h (by simp_all [Typed1.expr, Typed1.node'])
    simp_all
  | _, _, _, _, _, .nullKeep h, ht => by
    have := lowR_ok h (by simp_all [Typed1.expr, Typed1.node'])
    simp_all
  | _, _, _, _, _, .ptrPtr h, ht => by
    have := lowR_ok h (by simp_all [Typed1.expr, Typed1.node'])
    simp_all
  | _, _, _, _, _, .ptrToInt h _, ht => by simp [Typed1.expr, Typed1.node', Typed1.intConv] at ht
  | _, _, _, _, _, .intToPtr h, ht => by simp [Typed1.expr, Typed1.node', Typed1.intConv] at ht
  | _, _, _, _, _, .convInt hk h _, ht => by
    have := lowR_ok h (node_conv hk ht)
    simp_all
  | _, _, _, _, _, .convPtr hk h _, ht => by
    have := lowR_ok h (node_conv hk ht)
    simp_all
  | _, _, _, _, _, .unary h _, ht => by
    have := lowR_ok h (by simp_all [Typed1.expr, Typed1.node'])
    simp_all
  | _, _, _, _, _, .logNot h hc, ht => by
    have := lowR_ok h (by simp_all [Typed1.expr, Typed1.node'])
    have := condR_ok (N := N) hc (by simp_all)
    simp_all
  | _, _, _, _, _, .arith ha hb _ hr, ht => by
    have h1 := lowR_ok ha (by simp_all [Typed1.expr, Typed1.node'])
    have h2 := lowR_ok hb (by simp_all [Typed1.expr, Typed1.node'])
    have := arithR_ok (N := N) hr (by simp_all) (by simp_all)
    simp_all
  | _, _, _, _, _, .cmpPtr ha hb, ht => by
    have h1 := lowR_ok ha (by simp_all [Typed1.expr, Typed1.node'])
    have h2 := lowR_ok hb (by simp_all [Typed1.expr, Typed1.node'])
    simp_all
  | _, _, _, _, _, .cmpInt _ ha hb, ht => by
    have hh := node_cmp ht
    have h1 := lowR_ok ha hh.1
    have h2 := lowR_ok hb hh.2
    simp_all
  | _, _, _, _, _, .ptrAdd hp hi hx, ht => by
    have h1 := lowR_ok hp (by simp_all [Typed1.expr, Typed1.node'])
    have h2 := lowR_ok hi (by simp_all [Typed1.expr, Typed1.node'])
    have := ptrAddR_ok (N := N) hx (by simp_all) (by simp_all)
    simp_all
  | _, _, _, _, _, .ptrDiff _ _ _, ht => by simp [Typed1.expr, Typed1.node'] at ht
  | _, _, _, _, _, .logAnd ha hc hb hs, ht => by
    have h1 := lowR_ok ha (by simp_all [Typed1.expr, Typed1.node'])
    have h2 := lowR_ok hb (by simp_all [Typed1.expr, Typed1.node'])
    have h3 := condR_ok (N := N) hc (by simp_all)
    have h4 := truthR_ok (N := N) hs (by simp_all)
    simp_all [constOf, every_seqList']
  | _, _, _, _, _, .logOr ha hc hb hs, ht => by
    have h1 := lowR_ok ha (by simp_all [Typed1.expr, Typed1.node'])
    have h2 := lowR_ok hb (by simp_all [Typed1.expr, Typed1.node'])
    have h3 := condR_ok (N := N) hc (by simp_all)
    have h4 := truthR_ok (N := N) hs (by simp_all)
    simp_all [constOf, every_seqList']
  | _, _, _, _, _, .condVoid _ hc hcr ha hb, ht => by
    have h1 := lowR_ok hc (by simp_all [Typed1.expr, Typed1.node'])
    have h2 := lowR_ok ha (by simp_all [Typed1.expr, Typed1.node'])
    have h3 := lowR_ok hb (by simp_all [Typed1.expr, Typed1.node'])
    have h4 := condR_ok (N := N) hcr (by simp_all)
    simp_all [every_seqList']
  | _, _, _, _, _, .condVal _ hc hcr _ ha hb, ht => by
    have h1 := lowR_ok hc (by simp_all [Typed1.expr, Typed1.node'])
    have h2 := lowR_ok ha (by simp_all [Typed1.expr, Typed1.node'])
    have h3 := lowR_ok hb (by simp_all [Typed1.expr, Typed1.node'])
    have h4 := condR_ok (N := N) hcr (by simp_all)
    simp_all [every_seqList']
  | _, _, _, _, _, .comma ha hb, ht => by
    have h1 := lowR_ok ha (by simp_all [Typed1.expr, Typed1.node'])
    have h2 := lowR_ok hb (by simp_all [Typed1.expr, Typed1.node'])
    simp_all
  | _, _, _, _, _, .addrOf hl, ht => by
    have := lowL_ok hl (by simp_all [Typed1.expr, Typed1.node'])
    simp_all
  | _, _, _, _, _, .assign hl _ hr _, ht => by
    have h1 := lowL_ok hl (by simp_all [Typed1.expr, Typed1.node'])
    have h2 := lowR_ok hr (by simp_all [Typed1.expr, Typed1.node'])
    simp_all
  | _, _, _, _, _, .compound hl hr _ _ _ _ ha, ht => by
    have h1 := lowL_ok hl (by simp_all [Typed1.expr, Typed1.node'])
    have h2 := lowR_ok hr (by simp_all [Typed1.expr, Typed1.node'])
    have := arithR_ok (N := N) ha (by simp) (by simp_all)
    simp_all
  | _, _, _, _, _, .ptrCompound hl hi _ hx, ht => by
    have h1 := lowL_ok hl (by simp_all [Typed1.expr, Typed1.node'])
    have h2 := lowR_ok hi (by simp_all [Typed1.expr, Typed1.node'])
    have := ptrAddR_ok (N := N) hx (by simp) (by simp_all)
    simp_all
  | _, _, _, _, _, .incDec (pre := pre) hl _ _ _ _, ht => by
    have := lowL_ok hl (by simp_all [Typed1.expr, Typed1.node'])
    cases pre <;> simp_all [constOf]
  | _, _, _, _, _, .ptrIncDec hl _, ht => by
    have := lowL_ok hl (by simp_all [Typed1.expr, Typed1.node'])
    simp_all [constOf]
  | _, _, _, _, _, .callVoid hc ha _ _, ht => by
    simp only [Typed1.expr, Typed1.node', Bool.and_eq_true] at ht
    obtain ⟨rfl, f, rfl⟩ := calleeR_direct hc ht.1.1.1.1.1
    have := lowArgs_ok ha _ ht.1.2
    simp_all
  | _, _, _, _, _, .callVal hc ha _ _, ht => by
    simp only [Typed1.expr, Typed1.node', Bool.and_eq_true] at ht
    obtain ⟨rfl, f, rfl⟩ := calleeR_direct hc ht.1.1.1.1.1
    have := lowArgs_ok ha _ ht.1.2
    simp_all

theorem lowL_ok : ∀ {e n code p n'}, LowL X e n code p n' → Typed1.lvalue Y e = true → CodeOk N code ∧ SlotsLt N p
  | _, _, _, _, _, .local hs, _ => by simpa using hN _ _ hs
  | _, _, _, _, _, .global _, _ => by simp
  | _, _, _, _, _, .deref h, ht => by
    have := lowR_ok h (by simp_all [Typed1.lvalue])
    simp_all

theorem lowArgs_ok : ∀ {es n code vs n'}, LowArgs X es n code vs n' → ∀ qs, Typed1.argList Y es qs = true →
    CodeOk N code ∧ ∀ v ∈ vs, SlotsLt N v.2
  | _, _, _, _, _, .nil, _, _ => by simp
  | _, _, _, _, _, .cons h hs, [], ht => by simp [Typed1.argList] at ht
  | _, _, _, _, _, .cons h hs, _ :: qs, ht => by
    simp only [Typed1.argList, Bool.and_eq_true] at ht
    have h1 := lowR_ok h ht.1.1.1
    have h2 := lowArgs_ok hs qs ht.2
    simp_all
end

end exprs

end VerifiedCC.Proof.Lower
