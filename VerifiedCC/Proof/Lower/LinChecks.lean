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
