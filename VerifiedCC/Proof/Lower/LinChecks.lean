/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.AtomPins
import VerifiedCC.Proof.Lower.BfPins
import VerifiedCC.Proof.Lower.BfSim
import VerifiedCC.Compile.X64
import VerifiedCC.Proof.Lower.SliceFacts
import VerifiedCC.Proof.Iface.Lower
import VerifiedCC.Proof.Lower.SELow
import VerifiedCC.Proof.Lower.SliceV

import VerifiedCC.Proof.Lower.VlaTyped
/-!
# The checks after linearisation pass on a lowered unit

`lin_checks_of_lower`: the linearisation of a lowered unit passes the
pipeline's checks after linearisation (`Compile.checkLinearised`): lane
D's `ShapeExtra`, in its strict form `ShapeExtraI` (which gives it), and
the bridge's `progExtra`, of `linearise q`. `Main.lin_checks_of_slice`
composes it with the prune, SSA construction and the scheduled passes,
which keep both, and `ShapeExtraI.toShapeExtra`, into
`Main.total_of_passes`'s premise `lin_checks` (about `middleAt o q`).

The proof has three layers, each reusable for other facts about the code
the passes produce:

* **`Lc` statements** (`Lc.Stmt.Every PI PC PR s`): every instruction of
  `s` satisfies `PI`, every condition of an `ite` `PC`, every returned
  value `PR`. `Every.of_check`: a static `Lc.Ok` function's body has calls
  agreeing with their signatures and returns of its result type.
* **Linearisation** (`Linearise.every_blocks`): if a function body is
  `Every PI PC PR` (and `PR none`), every block of its linearisation is
  `BlockEvery PI PC PR`: no block parameters, every `op` instruction
  `PI`, every branch condition `PC` with argument-free edges, every jump
  argument-free, every return `PR`.
* **Lowering** (`Lower.lowS_every`, from `lowR_every` and the other
  relations of `Code.lean`/`CodeStmt.lean`): the code the lowering of a
  `Typed` function produces names only declared slots (`SlotsLt`: slot
  numbers below the number of the function's objects), and every
  `ptrDiff` it emits has the element size of a `Typed` subtraction,
  positive (`Typed.node'`'s `0 < sz`) and below `2 ^ 63`
  (`Slice.ptrDiffScaleOk`), so its scale
  condition holds (`Select.scaleOkI`).

Owner: lane T (totality).
-/

namespace VerifiedCC.IR.Lc

open VerifiedCC.IR

/-! ## Every item of an `Lc` statement -/

section
variable (PI : Instr → Prop) (PC : ∀ {w : Bits} {s : Bool}, Expr (.int w s) → Prop) (PR : Option AExpr → Prop)

/-- Every instruction of the statement satisfies `PI`, every condition of
an `ite` `PC`, and every returned value `PR`; a dynamic statement
(milestone 9) is allowed when `PD` holds (by default it does not: the
lowering makes none). -/
def Stmt.Every (s : Stmt) (PD : Prop := False) : Prop :=
  match s with
  | .skip | .exit _ | .trap => True
  | .instr i => PI i
  | .seq a b => a.Every PD ∧ b.Every PD
  | .ite c a b => PC c ∧ a.Every PD ∧ b.Every PD
  | .block b | .loop b | .scope _ b => b.Every PD
  | .ret v => PR v
  | .label _ b | .case _ _ _ b | .dflt _ b => b.Every PD
  | .goto _ _ => True
  -- The compare chain's tests (`Linearise.caseTest`) branch on `e`.
  | .switch e b => (PC (.cmp .eq e e) ∧ ∀ lo hi, PC (Compile.Linearise.caseTest e lo hi)) ∧ b.Every PD
  | .dynAlloc .. | .dynFree _ | .alloca .. | .callMem .. | .endFull => PD
  | .dynExit _ j => PD ∧ j.Every PD
end

section
variable {PI PI' : Instr → Prop} {PC PC' : ∀ {w : Bits} {s : Bool}, Expr (.int w s) → Prop}
  {PR PR' : Option AExpr → Prop}

theorem Stmt.Every.and (s : Stmt) (h : s.Every PI PC PR) (h' : s.Every PI' PC' PR') :
    s.Every (fun i => PI i ∧ PI' i) (fun c => PC c ∧ PC' c) (fun v => PR v ∧ PR' v) := by
  induction s with
  | skip | exit _ | trap => trivial
  | instr _ => exact ⟨h, h'⟩
  | seq a b iha ihb => exact ⟨iha h.1 h'.1, ihb h.2 h'.2⟩
  | ite c a b iha ihb => exact ⟨⟨h.1, h'.1⟩, iha h.2.1 h'.2.1, ihb h.2.2 h'.2.2⟩
  | block b ih | loop b ih | scope _ b ih => exact ih h h'
  | ret _ => exact ⟨h, h'⟩
  | label _ b ih | case _ _ _ b ih | dflt _ b ih => exact ih h h'
  | goto => trivial
  | switch e b ih => exact ⟨⟨⟨h.1.1, h'.1.1⟩, fun lo hi => ⟨h.1.2 lo hi, h'.1.2 lo hi⟩⟩, ih h.2 h'.2⟩
  | dynAlloc | dynFree | alloca | callMem | endFull => exact h.elim
  | dynExit => exact h.1.elim

theorem Stmt.Every.mono (hI : ∀ i, PI i → PI' i) (hC : ∀ {w s} (c : Expr (.int w s)), PC c → PC' c)
    (hR : ∀ v, PR v → PR' v) (s : Stmt) (h : s.Every PI PC PR) : s.Every PI' PC' PR' := by
  induction s with
  | skip | exit _ | trap => trivial
  | instr _ => exact hI _ h
  | seq a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | ite c a b iha ihb => exact ⟨hC _ h.1, iha h.2.1, ihb h.2.2⟩
  | block b ih | loop b ih | scope _ b ih => exact ih h
  | ret _ => exact hR _ h
  | label _ b ih | case _ _ _ b ih | dflt _ b ih => exact ih h
  | goto => trivial
  | switch e b ih => exact ⟨⟨hC _ h.1.1, fun lo hi => hC _ (h.1.2 lo hi)⟩, ih h.2⟩
  | dynAlloc | dynFree | alloca | callMem | endFull => exact h.elim
  | dynExit => exact h.1.elim

/-- A statement with every item as given is static: `Every` refuses the
dynamic statements. -/
theorem Stmt.Every.isStatic {s : Stmt} (h : s.Every PI PC PR) : s.isStatic = true := by
  induction s with
  | skip | exit _ | trap | instr _ | ret _ | goto => rfl
  | seq a b iha ihb => simp only [Stmt.isStatic, Bool.and_eq_true]; exact ⟨iha h.1, ihb h.2⟩
  | ite c a b iha ihb => simp only [Stmt.isStatic, Bool.and_eq_true]; exact ⟨iha h.2.1, ihb h.2.2⟩
  | block b ih | loop b ih | scope _ b ih | label _ b ih | case _ _ _ b ih | dflt _ b ih =>
    simp only [Stmt.isStatic]; exact ih h
  | switch e b ih => simp only [Stmt.isStatic]; exact ih h.2
  | dynAlloc | dynFree | alloca | callMem | endFull => exact h.elim
  | dynExit => exact h.1.elim

/-- A static `Lc.Ok` body (`Stmt.check`): calls agree with their
signatures, returned values have the result type. -/
theorem Stmt.Every.of_check {ret : Option Sty} (s : Stmt) : ∀ {depth : Nat}, s.check ret depth = true →
    s.isStatic = true →
    s.Every (fun i => i.sigOk = true) (fun _ => True) (fun v => ∀ e, v = some e → some e.1 = ret) := by
  induction s with
  | skip | exit _ | trap => intros; trivial
  | instr _ => intro _ h _; exact h
  | seq a b iha ihb =>
    intro _ h hs; simp only [Stmt.check, Stmt.isStatic, Bool.and_eq_true] at h hs
    exact ⟨iha h.1 hs.1, ihb h.2 hs.2⟩
  | ite c a b iha ihb =>
    intro _ h hs; simp only [Stmt.check, Stmt.isStatic, Bool.and_eq_true] at h hs
    exact ⟨trivial, iha h.1 hs.1, ihb h.2 hs.2⟩
  | block b ih | loop b ih | scope _ b ih =>
    intro _ h hs; simp only [Stmt.check, Stmt.isStatic] at h hs; exact ih h hs
  | label _ b ih | case _ _ _ b ih | dflt _ b ih =>
    intro _ h hs; simp only [Stmt.check, Stmt.isStatic] at h hs; exact ih h hs
  | goto => intros; trivial
  | switch e b ih =>
    intro _ h hs; simp only [Stmt.check, Stmt.isStatic, Bool.and_eq_true] at h hs
    exact ⟨⟨trivial, fun _ _ => trivial⟩, ih h.1 hs⟩
  | ret v =>
    intro _ h _ e he; subst he
    simp only [Stmt.check, beq_iff_eq, Option.map_some] at h; exact h
  | dynAlloc | dynFree | dynExit | alloca => intro _ _ hs; simp [Stmt.isStatic] at hs
  | callMem | endFull => intro _ h _; simp [Stmt.check] at h

/-- An `Lc.Ok` body (`Stmt.check`), its dynamic statements allowed: calls
agree with their signatures, returned values have the result type. -/
theorem Stmt.Every.of_check_dyn {ret : Option Sty} (s : Stmt) : ∀ {depth : Nat}, s.check ret depth = true →
    s.Every (fun i => i.sigOk = true) (fun _ => True) (fun v => ∀ e, v = some e → some e.1 = ret) True := by
  induction s with
  | skip | exit _ | trap | dynAlloc | dynFree | alloca => intros; trivial
  | instr _ => intro _ h; exact h
  | callMem | endFull => intro _ h; simp [Stmt.check] at h
  | seq a b iha ihb =>
    intro _ h; simp only [Stmt.check, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | ite c a b iha ihb =>
    intro _ h; simp only [Stmt.check, Bool.and_eq_true] at h
    exact ⟨trivial, iha h.1, ihb h.2⟩
  | block b ih | loop b ih | scope _ b ih =>
    intro _ h; simp only [Stmt.check] at h; exact ih h
  | label _ b ih | case _ _ _ b ih | dflt _ b ih =>
    intro _ h; simp only [Stmt.check] at h; exact ih h
  | goto => intros; trivial
  | switch e b ih =>
    intro _ h; simp only [Stmt.check, Bool.and_eq_true] at h
    exact ⟨⟨trivial, fun _ _ => trivial⟩, ih h.1⟩
  | ret v =>
    intro _ h e he; subst he
    simp only [Stmt.check, beq_iff_eq, Option.map_some] at h; exact h
  | dynExit _ j ih =>
    intro _ h; simp only [Stmt.check, Bool.and_eq_true] at h
    exact ⟨trivial, ih h.2⟩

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

/-- A `Cfg` instruction whose operation satisfies `PI`; a dynamic
allocation (milestone 9) when `PD` holds (by default it does not:
linearisation of a lowered unit makes none). -/
def InstEvery (i : Cfg.Inst) (PD : Prop := False) : Prop :=
  match i with
  | .op i => PI i
  | .alloc _ | .free _ => True
  | .dynAlloc .. | .alloca .. | .callMem .. | .endFull => PD

/-- A terminator: a jump without arguments, a branch on a `PC` condition
with argument-free edges, or a `PR` return with an empty `first` (any
`first` when `PD` holds). -/
def TermEvery (t : Cfg.Term) (PD : Prop := False) : Prop :=
  match t with
  | .jump e => e.args = []
  | .branch c t f => PC c ∧ t.args = [] ∧ f.args = []
  | .ret v first => PR v ∧ (first = [] ∨ PD)
  | .trap => True

def TailEvery (t : Tail) (PD : Prop := False) : Prop := (∀ i ∈ t.1, InstEvery PI i PD) ∧ TermEvery PC PR t.2 PD

/-- A block linearisation builds: no parameters, its instructions and
terminator as above. -/
def BlockEvery (b : Cfg.Block) (PD : Prop := False) : Prop :=
  b.params = [] ∧ (∀ i ∈ b.body, InstEvery PI i PD) ∧ TermEvery PC PR b.term PD

def StEvery (st : St) (PD : Prop := False) : Prop := ∀ lb ∈ st.blocks, BlockEvery PI PC PR lb.2 PD
end

section
variable {PI : IR.Instr → Prop} {PC : ∀ {w : Bits} {s : Bool}, Expr (.int w s) → Prop} {PR : Option AExpr → Prop}
  {PD : Prop}

theorem stEvery_emit {l : IR.Label} {t : Tail} {st : St} (hs : StEvery PI PC PR st PD) (ht : TailEvery PI PC PR t PD) :
    StEvery PI PC PR (emit l t st) PD := by
  intro lb hlb
  simp only [emit, List.mem_append, List.mem_singleton] at hlb
  rcases hlb with h | rfl
  · exact hs lb h
  · exact ⟨rfl, ht.1, ht.2⟩

theorem stEvery_fresh {st : St} (hs : StEvery PI PC PR st PD) : StEvery PI PC PR (fresh st).2 PD := hs

theorem stEvery_mat {t : Tail} {st : St} (hs : StEvery PI PC PR st PD) (ht : TailEvery PI PC PR t PD) :
    StEvery PI PC PR (mat t st).2 PD := by
  unfold mat
  split
  · exact hs
  · exact stEvery_emit (stEvery_fresh hs) ht

theorem tailEvery_branch {w : Bits} {s : Bool} {c : Expr (.int w s)} {l₁ l₂ : IR.Label} (h : PC c) :
    TailEvery PI PC PR ([], .branch c ⟨l₁, []⟩ ⟨l₂, []⟩) PD := by
  exact And.intro (fun _ hx => nomatch hx) (And.intro h (And.intro rfl rfl))

theorem tailEvery_ret {v : Option AExpr} (h : PR v) : TailEvery PI PC PR ([], .ret v []) PD := by
  exact And.intro (fun _ hx => nomatch hx) ⟨h, .inl rfl⟩

theorem tailEvery_goto (l : IR.Label) : TailEvery PI PC PR ([], goto l) PD := ⟨by simp, rfl⟩

theorem tailEvery_exit (hn : PR none) : ∀ (env : List Ctl) (n : Nat) (acc : List SlotId),
    TailEvery PI PC PR (exitTail env n acc) PD
  | [], _, _ => ⟨by simp [exitTail], hn, .inl rfl⟩
  | .scope _ :: env, n, _ => by simp only [exitTail]; exact tailEvery_exit hn env n _
  | .target _ :: _, 0, acc => by
    refine ⟨fun i hi => ?_, rfl⟩
    cases acc with
    | nil => simp [exitTail, freeOf] at hi
    | cons a acc => simp only [exitTail, freeOf, List.mem_singleton] at hi; subst hi; trivial
  | .target _ :: env, n + 1, _ => by simp only [exitTail]; exact tailEvery_exit hn env n _

theorem tailEvery_enter (sss : List (List SlotId)) (l : IR.Label) : TailEvery PI PC PR (enterTail sss l) PD :=
  ⟨by simp [enterTail, allocs, InstEvery], rfl⟩

theorem tailEvery_gotoCode (fr : List SlotId) (sss : List (List SlotId)) (l : IR.Label) :
    TailEvery PI PC PR (freeOf fr ++ allocs sss, goto l) PD := by
  refine ⟨fun i hi => ?_, rfl⟩
  rcases List.mem_append.1 hi with hi | hi
  · unfold freeOf at hi; split at hi
    · simp at hi
    · simp only [List.mem_singleton] at hi; subst hi; trivial
  · simp only [allocs, List.mem_map] at hi; obtain ⟨_, -, rfl⟩ := hi; trivial

theorem chain_every : ∀ (cs : List (Expr .cint × Tail)) (fb : Tail) (st : St),
    (∀ c ∈ cs, PC c.1 ∧ TailEvery PI PC PR c.2 PD) → TailEvery PI PC PR fb PD → StEvery PI PC PR st PD →
      TailEvery PI PC PR (chain cs fb st).1 PD ∧ StEvery PI PC PR (chain cs fb st).2 PD
  | [], _, _, _, hf, hs => ⟨hf, hs⟩
  | (c, tt) :: cs, fb, st, h, hf, hs => by
    obtain ⟨hk, hs'⟩ := chain_every cs fb st (fun c hc => h c (List.mem_cons_of_mem _ hc)) hf hs
    have h0 := h (c, tt) (List.mem_cons_self ..)
    exact ⟨tailEvery_branch h0.1, stEvery_mat (stEvery_mat hs' hk) h0.2⟩

theorem switch_every {w : Bits} {s : Bool} {e : Expr (.int w s)} {body : Lc.Stmt} {fb : Tail}
    (h : PC (.cmp .eq e e) ∧ ∀ lo hi, PC (caseTest e lo hi)) (hf : TailEvery PI PC PR fb PD) :
    ∀ c ∈ switchTests e body fb, PC c.1 ∧ TailEvery PI PC PR c.2 PD := by
  intro c hc
  unfold switchTests at hc
  split at hc
  · simp only [List.mem_singleton] at hc; subst hc; exact ⟨h.1, hf⟩
  · simp only [List.mem_map] at hc; obtain ⟨_, -, rfl⟩ := hc; exact ⟨h.2 _ _, tailEvery_enter _ _⟩

theorem fallback_every (body : Lc.Stmt) (l : IR.Label) : TailEvery PI PC PR (switchFallback body l) PD := by
  unfold switchFallback; split
  · exact tailEvery_enter _ _
  · exact tailEvery_goto _

/-- A `dynExit`'s frees, in front of its jump's code, when the dynamic
forms are allowed. -/
theorem tailEvery_dynExitTail (hd : PD) (ss : List SlotId) :
    ∀ {t : Tail}, TailEvery PI PC PR t PD → TailEvery PI PC PR (dynExitTail ss t) PD
  | ([], .ret _ _), h => by
    simp only [dynExitTail, TailEvery, TermEvery] at h ⊢; exact ⟨fun _ hx => (nomatch hx), h.2.1, Or.inr hd⟩
  | (.free xs :: rest, t), h => by
    simp only [dynExitTail]
    refine ⟨fun i hi => ?_, h.2⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · trivial
    · exact h.1 i (List.mem_cons_of_mem _ hi)
  | ([], .jump _), h | ([], .branch ..), h | ([], .trap), h
  | (.op _ :: _, _), h | (.alloc _ :: _, _), h | (.dynAlloc .. :: _, _), h | (.alloca .. :: _, _), h
  | (.callMem .. :: _, _), h | (.endFull :: _, _), h => by
    simp only [dynExitTail]
    refine ⟨fun i hi => ?_, h.2⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · trivial
    · exact h.1 i hi

/-- **Linearising an `Every` statement** in front of an `Every` tail,
from `Every` blocks: the tail and the blocks it returns are `Every`. -/
theorem go_every (hn : PR none) : ∀ (s : Lc.Stmt) (env : List Ctl) (k : Tail) (st : St),
    s.Every PI PC PR PD → TailEvery PI PC PR k PD → StEvery PI PC PR st PD →
      TailEvery PI PC PR (go s env k st).1 PD ∧ StEvery PI PC PR (go s env k st).2 PD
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
  | .trap, _, _, _, _, _, hs => ⟨And.intro (fun _ hx => nomatch hx) trivial, hs⟩
  | .dynAlloc .., _, k, _, h, hk, hs | .alloca .., _, k, _, h, hk, hs
  | .callMem .., _, k, _, h, hk, hs | .endFull, _, k, _, h, hk, hs => by
    refine ⟨⟨fun i hi => ?_, hk.2⟩, hs⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact h
    · exact hk.1 i hi
  | .dynFree _, _, k, _, _, hk, hs => by
    refine ⟨⟨fun i hi => ?_, hk.2⟩, hs⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · trivial
    · exact hk.1 i hi
  | .dynExit ss j, env, k, st, h, hk, hs => by
    obtain ⟨kj, sj⟩ := go_every hn j env k st h.2 hk hs
    exact ⟨tailEvery_dynExitTail h.1 ss kj, sj⟩
  | .label l b, env, k, st, h, hk, hs | .case l _ _ b, env, k, st, h, hk, hs | .dflt l b, env, k, st, h, hk, hs => by
    obtain ⟨kb, sb⟩ := go_every hn b env k st h hk hs
    exact ⟨tailEvery_goto _, stEvery_emit sb kb⟩
  | .goto l path, env, _, _, _, _, hs => ⟨tailEvery_gotoCode _ _ _, hs⟩
  | .switch e b, env, k, st, h, hk, hs => by
    obtain ⟨-, sb⟩ := go_every hn b (.target (mat k st).1 :: env) ([], goto (mat k st).1) _ h.2 (tailEvery_goto _)
      (stEvery_mat hs hk)
    exact chain_every _ _ _ (switch_every h.1 (fallback_every _ _)) (fallback_every _ _) sb

/-- **Every block of a linearised function** is `BlockEvery`, if its
body is `Every`. -/
theorem every_blocks (hn : PR none) {f : Lc.Func} (h : f.body.Every PI PC PR PD) :
    ∀ lb ∈ (lineariseFunc f).blocks, BlockEvery PI PC PR lb.2 PD := by
  have := go_every hn f.body [] ([], .ret none []) ⟨firstLabel f.body, []⟩ h ⟨by simp, hn, .inl rfl⟩
    (fun _ h => nomatch h)
  exact stEvery_emit (stEvery_fresh this.2) this.1

end

end VerifiedCC.Compile.Linearise

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Backend.X64.Select (exprSlots argsSlots instrSlots scaleOkI)

/-! ## The slots and instructions of the lowered code -/

/-- Every slot an expression names is below `N`. -/
def SlotsLt (N : Nat) {t : Sty} (e : Expr t) : Prop := ∀ s ∈ exprSlots e, s < N

/-- An instruction of lowered code that names only slots below `N`, has the
scale condition (`Select.scaleOkI`) and, at the flag `vol := false` of the
typing, is no volatile access (`Cfg.isVol`); with `vol` (volatile part (c),
c-2a-iii-2a), volatile accesses too. -/
def IOkAt (vo : Bool) (N : Nat) (i : IR.Instr) : Prop :=
  scaleOkI i = true ∧ (∀ s ∈ instrSlots i, s < N) ∧ (vo = false → Cfg.isVol i = false)

/-- `IOkAt` at `vol := false`: not a volatile access. -/
abbrev IOk (N : Nat) : IR.Instr → Prop := IOkAt false N

def COk (N : Nat) {w : Bits} {s : Bool} (c : Expr (.int w s)) : Prop := SlotsLt N c

def ROk (N : Nat) (v : Option AExpr) : Prop := ∀ e, v = some e → SlotsLt N e.2

/-- Lowered code all of whose statements are `Every (IOkAt vo N) (COk N) (ROk N)`. -/
def CodeOkAt (vo : Bool) (N : Nat) (code : List St) : Prop := ∀ st ∈ code, st.Every (IOkAt vo N) (COk N) (ROk N)

/-- `CodeOkAt` at `vol := false`. -/
abbrev CodeOk (N : Nat) : List St → Prop := CodeOkAt false N

section simps
variable {N : Nat} {vo : Bool}

@[simp] theorem slotsLt_temp {t : Sty} (x : Temp t) : SlotsLt N (.temp x) ↔ True := by simp [SlotsLt, exprSlots]
@[simp] theorem slotsLt_const {w : Bits} {s : Bool} (v : BitVec w.n) : SlotsLt N (Expr.const (w := w) (s := s) v) ↔ True := by
  simp [SlotsLt, exprSlots]
@[simp] theorem slotsLt_sym (g : SymRef) : SlotsLt N (.sym g) ↔ True := by simp [SlotsLt, exprSlots]
@[simp] theorem slotsLt_null : SlotsLt N (.null) ↔ True := by simp [SlotsLt, exprSlots]
@[simp] theorem slotsLt_slot (s : SlotId) : SlotsLt N (.slot s) ↔ s < N := by simp [SlotsLt, exprSlots]
@[simp] theorem slotsLt_bin {w s} {o} (a b : Expr (.int w s)) : SlotsLt N (.bin o a b) ↔ SlotsLt N a ∧ SlotsLt N b := by
  simp [SlotsLt, exprSlots, Bool.and_eq_true, and_assoc, and_comm, and_left_comm, or_imp, forall_and]
@[simp] theorem slotsLt_shift {w s w' s'} {o} (a : Expr (.int w s)) (b : Expr (.int w' s')) :
    SlotsLt N (.shift o a b) ↔ SlotsLt N a ∧ SlotsLt N b := by
  simp [SlotsLt, exprSlots, Bool.and_eq_true, and_assoc, and_comm, and_left_comm, or_imp, forall_and]
@[simp] theorem slotsLt_cmp {w s} {o} (a b : Expr (.int w s)) : SlotsLt N (.cmp o a b) ↔ SlotsLt N a ∧ SlotsLt N b := by
  simp [SlotsLt, exprSlots, Bool.and_eq_true, and_assoc, and_comm, and_left_comm, or_imp, forall_and]
@[simp] theorem slotsLt_un {w s} {o} (a : Expr (.int w s)) : SlotsLt N (.un o a) ↔ SlotsLt N a := by simp [SlotsLt, exprSlots]
@[simp] theorem slotsLt_lnot {w s} (a : Expr (.int w s)) : SlotsLt N (.lnot a) ↔ SlotsLt N a := by simp [SlotsLt, exprSlots]
@[simp] theorem slotsLt_conv {w s w' s'} (a : Expr (.int w s)) : SlotsLt N (.conv (w' := w') (s' := s') a) ↔ SlotsLt N a := by
  simp [SlotsLt, exprSlots, and_comm]

@[simp] theorem slotsLt_fconst {f : C.FFmt} (b : BitVec f.bits) : SlotsLt N (Expr.fconst (f := f) b) ↔ True := by
  simp [SlotsLt, exprSlots]
@[simp] theorem slotsLt_fneg {f} (a : Expr (.flt f)) : SlotsLt N (.fneg a) ↔ SlotsLt N a := by simp [SlotsLt, exprSlots]
@[simp] theorem slotsLt_ftruth {f} (a : Expr (.flt f)) : SlotsLt N (.ftruth a) ↔ SlotsLt N a := by
  simp [SlotsLt, exprSlots]
@[simp] theorem slotsLt_itof {w s f} (a : Expr (.int w s)) : SlotsLt N (.itof (f := f) a) ↔ SlotsLt N a := by
  simp [SlotsLt, exprSlots]
@[simp] theorem slotsLt_ftoi {f w s} (a : Expr (.flt f)) : SlotsLt N (.ftoi (w := w) (s := s) a) ↔ SlotsLt N a := by
  simp [SlotsLt, exprSlots]
@[simp] theorem slotsLt_fcmp {f} {o} (a b : Expr (.flt f)) : SlotsLt N (.fcmp o a b) ↔ SlotsLt N a ∧ SlotsLt N b := by
  simp [SlotsLt, exprSlots, or_imp, forall_and]

theorem argsSlots_lt {args : List AExpr} :
    (∀ s ∈ argsSlots args, s < N) ↔ ∀ a ∈ args, SlotsLt N a.2 := by
  induction args with
  | nil => simp [argsSlots]
  | cons a l ih =>
    obtain ⟨t, e⟩ := a
    rw [List.forall_mem_cons, ← ih]
    simp only [argsSlots, List.mem_append, or_imp, forall_and, SlotsLt]

section
open BitOps

@[simp] theorem slotsLt_c64 (v : Nat) : SlotsLt N (c64 v) := by simp [SlotsLt, exprSlots, c64]

theorem slotsLt_popE {x : U64} (hx : SlotsLt N x) : ∀ n, SlotsLt N (popE x n)
  | 0 => by simp [popE]
  | n + 1 => by simp [popE, bitAt, hx, slotsLt_popE hx n]

theorem slotsLt_clzE {x : U64} (hx : SlotsLt N x) : ∀ n, SlotsLt N (clzE x n)
  | 0 => by simp [clzE]
  | n + 1 => by simp [clzE, hx, slotsLt_clzE hx n]

theorem slotsLt_ctzE {x : U64} (hx : SlotsLt N x) : ∀ n, SlotsLt N (ctzE x n)
  | 0 => by simp [ctzE]
  | n + 1 => by simp [ctzE, hx, slotsLt_ctzE hx n]

theorem slotsLt_bswapE : ∀ {x : U64} (_ : SlotsLt N x) (n : Nat), SlotsLt N (bswapE x n)
  | _, _, 0 => by simp [bswapE]
  | x, hx, n + 1 => by
    have h' : SlotsLt N (.shift .shr x (c64 8) : U64) := by simp [hx]
    simp [bswapE, hx, slotsLt_bswapE h' n]

/-- The lowered byte swap or bit count names the operand's slots. -/
theorem slotsLt_bitExpr {b : Builtin} {w s} {v : IR.Expr (.int w s)} {r : IR.AExpr}
    (h : bitExpr? b v = some r) (hv : SlotsLt N v) : SlotsLt N r.2 := by
  unfold bitExpr? at h
  split at h
  · cases h
    have hl : SlotsLt N (lowBits v) := by simp [lowBits, hv]
    simp only [slotsLt_conv]
    cases b <;> first
      | exact slotsLt_popE hl _ | exact slotsLt_clzE hl _ | exact slotsLt_ctzE hl _
      | exact slotsLt_bswapE hl _ | simp [tree]
  · cases h
end

@[simp] theorem rOk_none : ROk N none ↔ True := by simp [ROk]
@[simp] theorem rOk_some (e : AExpr) : ROk N (some e) ↔ SlotsLt N e.2 := by simp [ROk]
@[simp] theorem cOk_iff {w s} (c : Expr (.int w s)) : COk N c ↔ SlotsLt N c := Iff.rfl

@[simp] theorem codeOk_nil : CodeOkAt vo N [] ↔ True := by simp [CodeOkAt]
@[simp] theorem codeOk_cons {st : St} {l : List St} :
    CodeOkAt vo N (st :: l) ↔ st.Every (IOkAt vo N) (COk N) (ROk N) ∧ CodeOkAt vo N l := by simp [CodeOkAt]
@[simp] theorem codeOk_append {a b : List St} : CodeOkAt vo N (a ++ b) ↔ CodeOkAt vo N a ∧ CodeOkAt vo N b := by
  simp [CodeOkAt, or_imp, forall_and]

@[simp] theorem every_instr {i : IR.Instr} : (Lc.Stmt.instr i).Every (IOkAt vo N) (COk N) (ROk N) ↔ IOkAt vo N i := Iff.rfl
@[simp] theorem every_skip : (Lc.Stmt.skip).Every (IOkAt vo N) (COk N) (ROk N) ↔ True := Iff.rfl
@[simp] theorem every_exit {k} : (Lc.Stmt.exit k).Every (IOkAt vo N) (COk N) (ROk N) ↔ True := Iff.rfl
@[simp] theorem every_ret {v} : (Lc.Stmt.ret v).Every (IOkAt vo N) (COk N) (ROk N) ↔ ROk N v := Iff.rfl
@[simp] theorem every_seq {a b : St} : (Lc.Stmt.seq a b).Every (IOkAt vo N) (COk N) (ROk N) ↔
    a.Every (IOkAt vo N) (COk N) (ROk N) ∧ b.Every (IOkAt vo N) (COk N) (ROk N) := Iff.rfl
@[simp] theorem every_ite {w s} {c : Expr (.int w s)} {a b : St} : (Lc.Stmt.ite c a b).Every (IOkAt vo N) (COk N) (ROk N) ↔
    SlotsLt N c ∧ a.Every (IOkAt vo N) (COk N) (ROk N) ∧ b.Every (IOkAt vo N) (COk N) (ROk N) := Iff.rfl
@[simp] theorem every_block {b : St} : (Lc.Stmt.block b).Every (IOkAt vo N) (COk N) (ROk N) ↔
    b.Every (IOkAt vo N) (COk N) (ROk N) := Iff.rfl
@[simp] theorem every_loop {b : St} : (Lc.Stmt.loop b).Every (IOkAt vo N) (COk N) (ROk N) ↔
    b.Every (IOkAt vo N) (COk N) (ROk N) := Iff.rfl
@[simp] theorem every_scope {ss} {b : St} : (Lc.Stmt.scope ss b).Every (IOkAt vo N) (COk N) (ROk N) ↔
    b.Every (IOkAt vo N) (COk N) (ROk N) := Iff.rfl

theorem every_seqList' {l : List St} (h : CodeOkAt vo N l) : (seqList l).Every (IOkAt vo N) (COk N) (ROk N) :=
  Lc.every_seqList h

@[simp] theorem iOk_set {t} (x : Temp t) (e : Expr t) : IOkAt vo N (.set x e) ↔ SlotsLt N e := by
  simp [IOkAt, Cfg.isVol, scaleOkI, instrSlots, SlotsLt, and_comm]
@[simp] theorem iOk_load {t} (x : Temp t) (p : Expr .ptr) (al : Nat) (ch : LoadKind) : IOkAt vo N (.load x p al ch) ↔ SlotsLt N p := by
  simp [IOkAt, Cfg.isVol, scaleOkI, instrSlots, SlotsLt, and_comm]
@[simp] theorem iOk_store {t} (p : Expr .ptr) (v : Expr t) (al : Nat) :
    IOkAt vo N (.store p v al) ↔ SlotsLt N p ∧ SlotsLt N v := by
  simp [IOkAt, Cfg.isVol, scaleOkI, instrSlots, SlotsLt, Bool.and_eq_true, and_assoc, and_comm, and_left_comm, or_imp, forall_and]
@[simp] theorem iOk_init {t} (p : Expr .ptr) (v : Expr t) (al : Nat) :
    IOkAt vo N (.init p v al) ↔ SlotsLt N p ∧ SlotsLt N v := by
  simp [IOkAt, Cfg.isVol, scaleOkI, instrSlots, SlotsLt, Bool.and_eq_true, and_assoc, and_comm, and_left_comm, or_imp, forall_and]
@[simp] theorem iOk_ptrAdd (x : Temp .ptr) (p : Expr .ptr) (k : Expr .offset) (sc : Nat) (w : Option Nat) :
    IOkAt vo N (.ptrAdd x p k sc w) ↔ SlotsLt N p ∧ SlotsLt N k := by
  simp [IOkAt, Cfg.isVol, scaleOkI, instrSlots, SlotsLt, Bool.and_eq_true, and_assoc, and_comm, and_left_comm, or_imp, forall_and]
@[simp] theorem iOk_ptrCmp (x : Temp .cint) (o : Cmp) (p q : Expr .ptr) :
    IOkAt vo N (.ptrCmp x o p q) ↔ SlotsLt N p ∧ SlotsLt N q := by
  simp [IOkAt, Cfg.isVol, scaleOkI, instrSlots, SlotsLt, Bool.and_eq_true, and_assoc, and_comm, and_left_comm, or_imp, forall_and]
@[simp] theorem iOk_ptrDiff (x : Temp .offset) (p q : Expr .ptr) (sc : Nat) :
    IOkAt vo N (.ptrDiff x p q sc) ↔ (0 < sc ∧ sc < 2 ^ 63) ∧ SlotsLt N p ∧ SlotsLt N q := by
  simp [IOkAt, Cfg.isVol, scaleOkI, instrSlots, SlotsLt, Bool.and_eq_true, and_assoc, and_comm, and_left_comm, or_imp, forall_and]
@[simp] theorem iOk_ptrToInt {w s} (x : Temp (.int w s)) (p : Expr .ptr) : IOkAt vo N (.ptrToInt x p) ↔ SlotsLt N p := by
  simp [IOkAt, Cfg.isVol, scaleOkI, instrSlots, SlotsLt, and_comm]
@[simp] theorem iOk_intToPtr {w s} (x : Temp .ptr) (e : Expr (.int w s)) : IOkAt vo N (.intToPtr x e) ↔ SlotsLt N e := by
  simp [IOkAt, Cfg.isVol, scaleOkI, instrSlots, SlotsLt, and_comm]
@[simp] theorem iOk_ptrTruth (x : Temp .cint) (p : Expr .ptr) : IOkAt vo N (.ptrTruth x p) ↔ SlotsLt N p := by
  simp [IOkAt, Cfg.isVol, scaleOkI, instrSlots, SlotsLt, and_comm]
@[simp] theorem iOk_callDirect (d : Option ATemp) (f : SymRef) (sig : Sig) (args : List AExpr) :
    IOkAt vo N (.call d (.direct f) sig args) ↔ ∀ a ∈ args, SlotsLt N a.2 := by
  simp only [IOkAt, Cfg.isVol, scaleOkI, instrSlots, true_and, and_true, implies_true, ← argsSlots_lt]
@[simp] theorem iOk_callIndirect (d : Option ATemp) (p : Expr .ptr) (sig : Sig) (args : List AExpr) :
    IOkAt vo N (.call d (.indirect p) sig args) ↔ SlotsLt N p ∧ ∀ a ∈ args, SlotsLt N a.2 := by
  rw [← argsSlots_lt]
  simp only [IOkAt, Cfg.isVol, scaleOkI, instrSlots, true_and, and_true, implies_true, SlotsLt, List.mem_append, or_imp, forall_and]
@[simp] theorem iOk_farith {f} (x : Temp (.flt f)) (o : FBin) (a b : Expr (.flt f)) :
    IOkAt vo N (.farith x o a b) ↔ SlotsLt N a ∧ SlotsLt N b := by
  simp [IOkAt, Cfg.isVol, scaleOkI, instrSlots, SlotsLt, or_imp, forall_and]
@[simp] theorem iOk_fconv {f f'} (x : Temp (.flt f')) (a : Expr (.flt f)) : IOkAt vo N (.fconv x a) ↔ SlotsLt N a := by
  simp [IOkAt, Cfg.isVol, scaleOkI, instrSlots, SlotsLt]

@[simp] theorem iOk_bfload {w s} (x : Temp (.int w s)) (p : Expr .ptr) (bf : BitFieldLayout) (sz : Nat) :
    IOkAt vo N (.bfload x p bf sz) ↔ Backend.X64.Rules.BfSel bf ∧ SlotsLt N p := by
  simp [IOkAt, Cfg.isVol, scaleOkI, instrSlots, SlotsLt]
@[simp] theorem iOk_bfstore {w s} (p : Expr .ptr) (v : Expr (.int w s)) (bf : BitFieldLayout) (sz : Nat) :
    IOkAt vo N (.bfstore p v bf sz false) ↔ Backend.X64.Rules.BfSel bf ∧ SlotsLt N p ∧ SlotsLt N v := by
  simp [IOkAt, Cfg.isVol, scaleOkI, instrSlots, SlotsLt, or_imp, forall_and]

@[simp] theorem iOkAt_vload {t} (x : Temp t) (p : Expr .ptr) (al : Nat) (ch : LoadKind) :
    IOkAt vo N (.vload x p al ch) ↔ vo = true ∧ SlotsLt N p := by
  cases vo <;> simp [IOkAt, Cfg.isVol, scaleOkI, instrSlots, SlotsLt]
@[simp] theorem iOkAt_vstore {t} (p : Expr .ptr) (v : Expr t) (al : Nat) :
    IOkAt vo N (.vstore p v al) ↔ vo = true ∧ SlotsLt N p ∧ SlotsLt N v := by
  cases vo <;> simp [IOkAt, Cfg.isVol, scaleOkI, instrSlots, SlotsLt, or_imp, forall_and]

end simps

/-! ## The relations of the lowering -/

section rels
variable {N : Nat} {vo : Bool}

theorem condR_ok {fl v n cc cv n'} (h : CondRAt fl v n cc cv n') (hv : SlotsLt N v.2) :
    CodeOkAt vo N cc ∧ SlotsLt N cv.2.2 := by
  cases h <;> simp_all

theorem truthR_ok {fl x v st} (h : TruthRAt x fl v st) (hv : SlotsLt N v.2) : st.Every (IOkAt vo N) (COk N) (ROk N) := by
  cases h <;> simp_all [constOf]

theorem ptrAddR_ok {p sc vi sub n code x n'} (h : PtrAddR p sc vi sub n code x n') (hp : SlotsLt N p)
    (hv : SlotsLt N vi.2) : CodeOkAt vo N code ∧ SlotsLt N x := by
  cases h <;> simp_all

theorem offR_ok {base off n code a n'} (h : OffR base off n code a n') (hb : SlotsLt N base) :
    CodeOkAt vo N code ∧ SlotsLt N a := by
  cases h <;> simp_all [constOf]

theorem arithR_ok {op va vb r} (h : ArithR op va vb r) (ha : SlotsLt N va.2) (hb : SlotsLt N vb.2) :
    SlotsLt N r.2 := by
  cases h <;> simp_all

theorem zeroL_ok {base es k n cs n'} (h : ZeroL base es k n cs n') (hb : SlotsLt N base) : CodeOkAt vo N cs := by
  cases h <;> simp_all [constOf, zeroBody, CodeOk]

theorem setsFrom_ok : ∀ (n : Nat) (es : List AExpr), (∀ e ∈ es, SlotsLt N e.2) → CodeOkAt vo N (Overflow.setsFrom n es)
  | _, [], _ => by simp [Overflow.setsFrom, CodeOk]
  | n, ⟨t, e⟩ :: es, h => by
    intro st hst
    simp only [Overflow.setsFrom, List.mem_cons] at hst
    rcases hst with rfl | hst
    · simpa using h ⟨t, e⟩ (by simp)
    · exact setsFrom_ok (n + 1) es (fun e' he' => h e' (List.mem_cons_of_mem _ he')) st hst

theorem ovfSets_ok {o : OverflowOp} {wa sa wb sb} {ea : Expr (.int wa sa)} {eb : Expr (.int wb sb)}
    {wk sk n es} (h : Overflow.sets o ea eb wk sk n = some es) (ha : SlotsLt N ea) (hb : SlotsLt N eb) :
    ∀ e ∈ es, SlotsLt N e.2 := by
  cases o <;> simp only [Overflow.sets, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp_all [Overflow.fit, Overflow.lowOf, Overflow.highOf, Overflow.lo32, Overflow.hi32]

/-- A floating conversion's instruction names its operand's slots. -/
theorem fltConvR_ok {v t n st} (h : FltConvR v t n st) (hv : SlotsLt N v.2) : st.Every (IOkAt vo N) (COk N) (ROk N) := by
  cases h <;> simp_all

/-- The callee of a `Typed` call is direct and has no code. -/
theorem calleeR_direct {X : ECtx} {Y : Typed.Ctx} {fl fn n code callee n'} (h : CalleeRAt X fl fn n code callee n')
    (ht : Typed.callee Y fn = true) : code = [] ∧ ∃ f, callee = .direct f := by
  cases h with
  | direct => exact ⟨rfl, _, rfl⟩
  | indirect hd =>
    exfalso
    unfold Typed.callee at ht
    split at ht
    · simp [directOf] at hd
    · cases ht

/-- An indirect callee (`directOf fn = none`) of a typed call is a typed
expression: `Typed.callee` admits only named functions. -/
theorem callee_expr_of_indirect {Y : Typed.Ctx} {fn : Ast.Expr} {fl am bf : Bool} (hd : directOf fn = none)
    (h : (Typed.callee Y fn || Typed.expr Y fn fl false vo am bf && Typed.isFnPtrE Y.P.enums fn vo) = true) :
    Typed.expr Y fn fl false vo am bf = true := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exfalso
    unfold Typed.callee at h
    split at h
    · simp [directOf] at hd
    · cases h
  · exact (Bool.and_eq_true_iff.1 h).1

end rels

/-! ## Lowered expressions -/

theorem node_cmp {am bf : Bool} {fl fe vo : Bool} {Y : Typed.Ctx} {op k a b ty} (h : Typed.node' Y ty (.cmp op k a b fe) fl false vo am bf = true) :
    Typed.expr Y a fl false vo am bf = true ∧ Typed.expr Y b fl false vo am bf = true := by
  cases k <;> simp_all [Typed.node']
  all_goals (rename_i n; split at h <;> simp_all)

theorem node_conv {am bf : Bool} {fl cf fe : Bool} {rp} {Y : Typed.Ctx} {k e ty}
    (hk : k = .intPromotion ∨ k = .usualArith ∨ k = .defaultArgPromotion ∨ k = .assign ∨ k = .cast)
    {vo : Bool} (h : Typed.node' Y ty (.conv k e cf fe rp) fl false vo am bf = true) : Typed.expr Y e fl false vo am bf = true := by
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp_all [Typed.node']

/-- The operands' typing facts, from either rule of the node
(`expr_node`). -/
macro "typed_op" ht:ident : tactic => `(tactic|
  (rcases expr_node $ht:ident with h' | ⟨rfl, h'⟩ <;>
    (try (have hnb := LowLAt.not_bf ‹LowLAt _ _ _ _ _ _ _›; simp only [bf_nb, hnb] at h')) <;>
    simp +decide [Typed.node', Typed.nodeF, Typed.lvalue, Slice.fltConvOk, Bool.and_eq_true] at h' <;>
    simp_all))

section exprs
variable {N : Nat} {X : ECtx} (hN : ∀ x s, X.slotOf x = some s → s < N) {Y : Typed.Ctx} {vo bf : Bool}
  (hC : bf = true → X.P.composites = Y.P.composites)
include hN hC

set_option maxHeartbeats 400000 in
mutual
theorem lowR_ok : ∀ {fl e n code r n'}, LowRAt X fl e n code r n' → Typed.expr Y e fl false vo false bf = true →
    CodeOkAt vo N code ∧ ROk N r
  | _, _, _, _, _, _, .intConst _, _ => by simp [constOf]
  | _, _, _, _, _, _, .sizeofType _, _ => by simp [constOf]
  | _, _, _, _, _, _, .alignofType _, _ => by simp [constOf]
  | _, _, _, _, _, _, .vlaSizeof .., ht | _, _, _, _, _, _, .vlaBoundExpr .., ht
  | _, _, _, _, _, _, .vmPtrAdd .., ht | _, _, _, _, _, _, .vmPtrDiff .., ht
  | _, _, _, _, _, _, .vmPtrCompound .., ht | _, _, _, _, _, _, .vmPtrIncDec .., ht =>
    -- At `vla := false` only until VLA PR 5: `IOkAt`'s `scaleOkI` refuses `ptrAddDyn`, `ptrDiffDyn`.
    (typed_not_vlaNode ht trivial).elim
  | _, _, _, _, _, _, .vload hl _ _ _ _, ht => by
    have hvo : vo = true := by
      cases h : vo
      · exact (typed_not_volNode (h ▸ ht) (by simp only [VolNode]; assumption)).elim
      · rfl
    have := lowL_ok hl (by typed_op ht)
    simp_all
  | _, _, _, _, _, _, .vassign hl hs hr _ _ _, ht => by
    have hvo : vo = true := by
      cases h : vo
      · exact (typed_not_volNode (h ▸ ht) (by simp only [VolNode]; assumption)).elim
      · rfl
    obtain ⟨h₁, h₂⟩ := expr_assignScalar ht (styOf?_noComp hs) (fun _ => hl.not_bf)
    have h1 := lowL_ok hl h₁
    have h2 := lowR_ok hr h₂
    simp_all
  | _, _, _, _, _, _, .vcompound hl hr _ _ _ _ ha _, ht => by
    have hvo : vo = true := by
      cases h : vo
      · exact (typed_not_volNode (h ▸ ht) (by simp only [VolNode]; assumption)).elim
      · rfl
    have h1 := lowL_ok hl (by typed_op ht)
    have h2 := lowR_ok hr (by typed_op ht)
    have := arithR_ok (N := N) ha (by simp) (by simp_all)
    simp_all
  | _, _, _, _, _, _, .vptrCompound hl hi _ hx _ _, ht => by
    have hvo : vo = true := by
      cases h : vo
      · exact (typed_not_volNode (h ▸ ht) (by simp only [VolNode]; assumption)).elim
      · rfl
    have h1 := lowL_ok hl (by typed_op ht)
    have h2 := lowR_ok hi (by typed_op ht)
    have := ptrAddR_ok (N := N) (vo := vo) hx (by simp) (by simp_all)
    simp_all
  | _, _, _, _, _, _, .vincDec (pre := pre) hl _ _ _ _ _, ht => by
    have hvo : vo = true := by
      cases h : vo
      · exact (typed_not_volNode (h ▸ ht) (by simp only [VolNode]; assumption)).elim
      · rfl
    have := lowL_ok hl (by typed_op ht)
    cases pre <;> simp_all [constOf]
  -- atom: generalised by A5-4. `scaleOkI` (the strict `scaleOkB`) accepts the atomic operations since A4, but for a
  -- bitwise `armw`, which an atomic `x &= 3` lowers to: the generalised check takes A6's
  -- intake refusal of the bitwise read-modify-writes as a premise (A7's loop lifts it).
  | _, _, _, _, _, _, .aload .., ht | _, _, _, _, _, _, .astore .., ht | _, _, _, _, _, _, .axchg .., ht
  | _, _, _, _, _, _, .armwOld .., ht | _, _, _, _, _, _, .armwNew .., ht | _, _, _, _, _, _, .afence, ht
  | _, _, _, _, _, _, .asfence, ht => by
    atom_untyped ht
  -- The bit-field accesses (BF-4b): the structure's address, and a layout
  -- selection lowers (`Rules.BfSel`: `Typed.bfMemberOk`'s eight bytes).
  | fl, _, _, _, _, _, .bfload (x := x) (c' := c') (i := i) (bty := bty) (c₀ := c₀) (l₀ := l₀) hl hacc, ht => by
    rcases Bool.eq_false_or_eq_true bf with hbf | hbf
    rotate_left
    · rw [hbf] at ht; bf_untyped ht
    rw [hbf] at ht
    · obtain ⟨-, -, ⟨mb, hm, hb⟩, -, -, h0, -⟩ := bfAcc_spec hacc
      have hbl : Typed.bfLvalue Y (.mk (.bitField x c' i) bty c₀ l₀) fl false vo false = true := by
        rcases expr_node ht with h' | ⟨rfl, h'⟩
        · simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, typed_lvalue_bf (by rfl : isBfDesig (.mk (.bitField x c' i) bty c₀ l₀) = true),
            Bool.false_eq_true, false_or] at h'
          exact h'.1.1
        · rw [typed_nodeF_bf (by simp [BfNode, isBfDesig])] at h'; cases h'
      obtain ⟨hx, h8⟩ := bfLvalue_spec hbl (hC hbf ▸ hm) hb
      have := lowL_ok hl (hbf ▸ hx)
      simp_all [Backend.X64.Rules.BfSel]
  | fl, _, _, _, _, _, .bfassign (rv := rv) (x := x) (c' := c') (i := i) (bty := bty) (c₀ := c₀) (l₀ := l₀) hl hacc hr, ht => by
    rcases Bool.eq_false_or_eq_true bf with hbf | hbf
    rotate_left
    · rw [hbf] at ht; bf_untyped ht
    rw [hbf] at ht
    · obtain ⟨-, -, ⟨mb, hm, hb⟩, -, hsty, h0, -⟩ := bfAcc_spec hacc
      have hbl : Typed.bfLvalue Y (.mk (.bitField x c' i) bty c₀ l₀) fl false vo false = true ∧ Typed.expr Y rv fl false vo false true = true := by
        rcases expr_node ht with h' | ⟨rfl, h'⟩
        · simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, typed_lvalue_bf (by rfl : isBfDesig (.mk (.bitField x c' i) bty c₀ l₀) = true),
            Bool.false_eq_true, false_or] at h'
          rcases h'.2 with h | h
          · exact ⟨h'.1, h.1.1.2⟩
          · obtain ⟨_, _, _, _, _, _, _, _, -, hk, -⟩ := aggAssignOk_spec h
            simp only [Ast.Expr.ty] at hk; rw [hk, styOf?_comp] at hsty; cases hsty
        · rw [typed_nodeF_bf (by simp [BfNode, isBfDesig])] at h'; cases h'
      obtain ⟨hx, h8⟩ := bfLvalue_spec hbl.1 (hC hbf ▸ hm) hb
      have h1 := lowL_ok hl (hbf ▸ hx)
      have h2 := lowR_ok hr (hbf ▸ hbl.2)
      simp_all [Backend.X64.Rules.BfSel, ROk]
  | fl, _, _, _, _, _, .bfcompound (rv := rv) (x := x) (c' := c') (i := i) (bty := bty) (c₀ := c₀) (l₀ := l₀) hl hacc hr _ _ ha, ht => by
    rcases Bool.eq_false_or_eq_true bf with hbf | hbf
    rotate_left
    · rw [hbf] at ht; bf_untyped ht
    rw [hbf] at ht
    · obtain ⟨-, -, ⟨mb, hm, hb⟩, -, -, h0, -⟩ := bfAcc_spec hacc
      have hbl : Typed.bfLvalue Y (.mk (.bitField x c' i) bty c₀ l₀) fl false vo false = true ∧ Typed.expr Y rv fl false vo false true = true := by
        rcases expr_node ht with h' | ⟨rfl, h'⟩
        · simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, typed_lvalue_bf (by rfl : isBfDesig (.mk (.bitField x c' i) bty c₀ l₀) = true),
            Bool.false_eq_true, false_or] at h'
          exact ⟨h'.1.1.1.1.1.1.1.1.2, h'.1.1.1.1.1.2⟩
        · rw [typed_nodeF_bf (by simp [BfNode, isBfDesig])] at h'; cases h'
      obtain ⟨hx, h8⟩ := bfLvalue_spec hbl.1 (hC hbf ▸ hm) hb
      have h1 := lowL_ok hl (hbf ▸ hx)
      have h2 := lowR_ok hr (hbf ▸ hbl.2)
      have := arithR_ok (N := N) ha (by simp) (by simp_all [ROk])
      simp_all [Backend.X64.Rules.BfSel, ROk]
  | fl, _, _, _, _, _, .bfincDec (pre := pre) (x := x) (c' := c') (i := i) (bty := bty) (c₀ := c₀) (l₀ := l₀) hl hacc _ _, ht => by
    rcases Bool.eq_false_or_eq_true bf with hbf | hbf
    rotate_left
    · rw [hbf] at ht; bf_untyped ht
    rw [hbf] at ht
    · obtain ⟨-, -, ⟨mb, hm, hb⟩, -, -, h0, -⟩ := bfAcc_spec hacc
      have hbl : Typed.bfLvalue Y (.mk (.bitField x c' i) bty c₀ l₀) fl false vo false = true := by
        rcases expr_node ht with h' | ⟨rfl, h'⟩
        · simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, typed_lvalue_bf (by rfl : isBfDesig (.mk (.bitField x c' i) bty c₀ l₀) = true),
            Bool.false_eq_true, false_or] at h'
          exact h'.1.1.1.1.1.2
        · rw [typed_nodeF_bf (by simp [BfNode, isBfDesig])] at h'; cases h'
      obtain ⟨hx, h8⟩ := bfLvalue_spec hbl (hC hbf ▸ hm) hb
      have := lowL_ok hl (hbf ▸ hx)
      cases pre <;> simp_all [Backend.X64.Rules.BfSel, ROk, constOf]
  | _, _, _, _, _, _, .vptrIncDec hl _ _ _, ht => by
    have hvo : vo = true := by
      cases h : vo
      · exact (typed_not_volNode (h ▸ ht) (by simp only [VolNode]; assumption)).elim
      · rfl
    have := lowL_ok hl (by typed_op ht)
    simp_all [constOf]
  | _, _, _, _, _, _, .load hl _ _ _ _, ht => by
    have := lowL_ok hl (by typed_op ht)
    simp_all
  | _, _, _, _, _, _, .arrayDecay hl, ht => by
    have := lowL_ok hl (by typed_op ht)
    simp_all
  | _, _, _, _, _, _, .funDecay hl, ht => by
    have := lowL_ok hl (by
      rcases expr_node ht with h' | ⟨rfl, h'⟩
      · simp only [Typed.node', Bool.and_eq_true] at h'; exact h'.1.1.1
      · simp only [Typed.nodeF, Bool.and_eq_true] at h'
        simp +decide [Slice.fltConvOk] at h')
    simp_all
  | _, _, _, _, _, _, .toVoid h, ht => by
    have := lowR_ok h (by typed_op ht)
    simp_all
  | _, _, _, _, _, _, .nullPtr h _, ht => by
    have := lowR_ok h (by typed_op ht)
    simp_all
  | _, _, _, _, _, _, .nullKeep h, ht => by
    have := lowR_ok h (by typed_op ht)
    simp_all
  | _, _, _, _, _, _, .ptrPtr h, ht => by
    have := lowR_ok h (by typed_op ht)
    simp_all
  | _, _, _, _, _, _, .ptrToInt h _, ht => by
    have := lowR_ok h (by typed_op ht)
    simp_all
  | _, _, _, _, _, _, .intToPtr h, ht => by
    have := lowR_ok h (by typed_op ht)
    simp_all
  | _, _, _, _, _, _, .convInt hk h _, ht => by
    have := lowR_ok h (by
      rcases expr_node ht with h' | ⟨rfl, h'⟩
      · exact node_conv hk h'
      · rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp_all [Typed.nodeF])
    simp_all
  | _, _, _, _, _, _, .convPtr hk h _, ht => by
    have := lowR_ok h (by
      rcases expr_node ht with h' | ⟨rfl, h'⟩
      · exact node_conv hk h'
      · rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp_all [Typed.nodeF])
    simp_all
  | _, _, _, _, _, _, .unary (op := op) h _, ht => by
    have := lowR_ok h (by cases op <;> typed_op ht)
    simp_all
  | _, _, _, _, _, _, .builtin (b := b) h hb, ht => by
    have hnv : b ≠ .vaStart ∧ b ≠ .vaEnd := by
      constructor <;> rintro rfl <;> simp [Compile.BitOps.bitExpr?, Compile.BitOps.widthOf] at hb
    have := lowR_ok h (by
      rcases expr_node ht with h' | ⟨rfl, h'⟩
      · rw [node'_bit hnv] at h'; simp only [Bool.and_eq_true] at h'; exact h'.1
      · simp +decide [Typed.nodeF] at h')
    have hs := slotsLt_bitExpr hb (by simpa using this.2)
    simp_all
  | _, _, _, _, _, _, .vaStart h, ht | _, _, _, _, _, _, .vaEnd h, ht => by
    have := lowR_ok h (by
      rcases expr_node ht with h' | ⟨rfl, h'⟩ <;>
        simp +decide [Typed.node', Typed.nodeF, Bool.and_eq_true] at h' <;> exact h'.1.1)
    refine ⟨fun st hs => ?_, by simp [ROk]⟩
    rcases List.mem_append.1 hs with hs | hs
    · exact this.1 st hs
    · simp only [List.mem_singleton] at hs; subst hs
      have h2 := this.2
      simp_all [Lc.Stmt.Every, IOkAt, Cfg.isVol, scaleOkI, instrSlots, SlotsLt]
  | _, _, _, _, _, _, .vaArg _ _ h, ht => by
    have := lowR_ok h (by typed_op ht)
    refine ⟨fun st hs => ?_, by simp [ROk]⟩
    rcases List.mem_append.1 hs with hs | hs
    · exact this.1 st hs
    · simp only [List.mem_singleton] at hs; subst hs
      have h2 := this.2
      simp_all [Lc.Stmt.Every, IOkAt, Cfg.isVol, scaleOkI, instrSlots, SlotsLt]
  | _, _, _, _, _, _, .unreachable, ht => by simp_all
  | _, _, _, _, _, _, .trap, ht => ⟨fun st hst => by simp at hst; subst hst; trivial, fun _ h => by cases h⟩
  | _, _, _, _, _, _, .logNot h hc, ht => by
    have := lowR_ok h (by typed_op ht)
    have := condR_ok (N := N) (vo := vo) hc (by simp_all)
    simp_all
  | _, _, _, _, _, _, .toBool (cv := cv) h hc, ht => by
    have := lowR_ok h (by typed_op ht)
    have := condR_ok (N := N) (vo := vo) hc (by simp_all)
    have h0 : SlotsLt N (constOf cv.1 cv.2.1 0) := by
      obtain ⟨w, s, _⟩ := cv; cases w <;> cases s <;> simp [constOf, SlotsLt, exprSlots]
    simp_all
  | _, _, _, _, _, _, .arith ha hb _ hr, ht => by
    have h1 := lowR_ok ha (by typed_op ht)
    have h2 := lowR_ok hb (by typed_op ht)
    have := arithR_ok (N := N) hr (by simp_all) (by simp_all)
    simp_all
  | _, _, _, _, _, _, .cmpPtr ha hb, ht => by
    have h1 := lowR_ok ha (by typed_op ht)
    have h2 := lowR_ok hb (by typed_op ht)
    simp_all
  | fl, _, _, _, _, _, .cmpInt (a := a) (b := b) _ ha hb, ht => by
    have hh : Typed.expr Y a fl false vo false bf = true ∧ Typed.expr Y b fl false vo false bf = true := by
      rcases expr_node ht with h' | ⟨rfl, h'⟩
      · exact node_cmp h'
      · simp_all [Typed.nodeF]
    have h1 := lowR_ok ha hh.1
    have h2 := lowR_ok hb hh.2
    simp_all
  | _, _, _, _, _, _, .ptrAdd hp hi hx, ht => by
    have h1 := lowR_ok hp (by typed_op ht)
    have h2 := lowR_ok hi (by typed_op ht)
    have := ptrAddR_ok (N := N) (vo := vo) hx (by simp_all) (by simp_all)
    simp_all
  | _, _, _, _, _, _, .ptrDiff ha hb _, ht => by
    rcases expr_node ht with h' | ⟨rfl, h'⟩
    · have h1 := lowR_ok ha (by simp_all [Typed.node'])
      have h2 := lowR_ok hb (by simp_all [Typed.node'])
      simp_all [Typed.node', Slice.ptrDiffScaleOk]
    · simp [Typed.nodeF] at h'
  | _, _, _, _, _, _, .logAnd ha hc hb hs, ht => by
    have h1 := lowR_ok ha (by typed_op ht)
    have h2 := lowR_ok hb (by typed_op ht)
    have h3 := condR_ok (N := N) (vo := vo) hc (by simp_all)
    have h4 := truthR_ok (N := N) (vo := vo) hs (by simp_all)
    simp_all [constOf, every_seqList']
  | _, _, _, _, _, _, .logOr ha hc hb hs, ht => by
    have h1 := lowR_ok ha (by typed_op ht)
    have h2 := lowR_ok hb (by typed_op ht)
    have h3 := condR_ok (N := N) (vo := vo) hc (by simp_all)
    have h4 := truthR_ok (N := N) (vo := vo) hs (by simp_all)
    simp_all [constOf, every_seqList']
  | _, _, _, _, _, _, .condVoid _ hc hcr ha hb, ht => by
    have h1 := lowR_ok hc (by typed_op ht)
    have h2 := lowR_ok ha (by typed_op ht)
    have h3 := lowR_ok hb (by typed_op ht)
    have h4 := condR_ok (N := N) (vo := vo) hcr (by simp_all)
    simp_all [every_seqList']
  | _, _, _, _, _, _, .condVal _ hc hcr _ ha hb, ht => by
    have h1 := lowR_ok hc (by typed_op ht)
    have h2 := lowR_ok ha (by typed_op ht)
    have h3 := lowR_ok hb (by typed_op ht)
    have h4 := condR_ok (N := N) (vo := vo) hcr (by simp_all)
    simp_all [every_seqList']
  | _, _, _, _, _, _, .comma ha hb, ht => by
    have h1 := lowR_ok ha (by typed_op ht)
    have h2 := lowR_ok hb (by typed_op ht)
    simp_all
  | _, _, _, _, _, _, .addrOf hl, ht => by
    have := lowL_ok hl (by typed_op ht)
    simp_all
  | _, _, _, _, _, _, .assign hl hs hr _ _, ht => by
    obtain ⟨h₁, h₂⟩ := expr_assignScalar ht (styOf?_noComp hs) (fun _ => hl.not_bf)
    have h1 := lowL_ok hl h₁
    have h2 := lowR_ok hr h₂
    simp_all
  | _, _, _, _, _, _, .assignAgg (a := a) (b := b) hrv hk hl he _, ht => by
    subst hrv
    obtain ⟨h₁, h₂, -⟩ := expr_assignAgg ht hk
    have k₁ := lowL_ok hl h₁
    have k₂ := lowL_ok he h₂
    have hi : ∀ n pad, IOkAt vo N (.copy a b n pad) := fun n pad => by
      refine ⟨rfl, fun s hs => ?_, fun _ => rfl⟩
      simp only [instrSlots, List.mem_append] at hs
      rcases hs with hs | hs
      · exact k₁.2 s hs
      · exact k₂.2 s hs
    refine ⟨?_, by simp [ROk]⟩
    simp only [codeOk_append, codeOk_cons, codeOk_nil, every_instr, List.append_nil]
    exact ⟨⟨k₁.1, k₂.1⟩, hi _ _, trivial⟩
  | _, _, _, _, _, _, .compound hl hr _ _ _ _ ha, ht => by
    have h1 := lowL_ok hl (by typed_op ht)
    have h2 := lowR_ok hr (by typed_op ht)
    have := arithR_ok (N := N) ha (by simp) (by simp_all)
    simp_all
  | _, _, _, _, _, _, .ptrCompound hl hi _ hx, ht => by
    have h1 := lowL_ok hl (by typed_op ht)
    have h2 := lowR_ok hi (by typed_op ht)
    have := ptrAddR_ok (N := N) (vo := vo) hx (by simp) (by simp_all)
    simp_all
  | _, _, _, _, _, _, .incDec (pre := pre) hl _ _ _ _, ht => by
    have := lowL_ok hl (by typed_op ht)
    cases pre <;> simp_all [constOf]
  | _, _, _, _, _, _, .ptrIncDec hl _, ht => by
    have := lowL_ok hl (by typed_op ht)
    simp_all [constOf]
  | fl, _, _, _, _, _, .overflow (a := a) (b := b) (p := pp) _ (.cons h₁ (.cons h₂ (.cons h₃ .nil))) _ _ hs, ht => by
    have ht' : Typed.expr Y a fl false vo false bf = true ∧ Typed.expr Y b fl false vo false bf = true ∧ Typed.expr Y pp fl false vo false bf = true := by
      rcases expr_node ht with h' | ⟨rfl, h'⟩
      · simp only [Typed.node', Bool.and_eq_true, and_assoc] at h'
        exact ⟨h'.1, h'.2.1, h'.2.2.1⟩
      · simp [Typed.nodeF] at h'
    have k₁ := lowR_ok h₁ ht'.1
    have k₂ := lowR_ok h₂ ht'.2.1
    have k₃ := lowR_ok h₃ ht'.2.2
    have hes := ovfSets_ok (N := N) hs (k₁.2 _ rfl) (k₂.2 _ rfl)
    refine ⟨?_, by simp [ROk]⟩
    intro st hst
    simp only [Overflow.code, List.mem_append, List.append_nil, List.mem_singleton, or_assoc] at hst
    rcases hst with hst | hst | hst | hst | rfl
    · exact k₁.1 st hst
    · exact k₂.1 st hst
    · exact k₃.1 st hst
    · exact setsFrom_ok (vo := vo) _ _ hes st hst
    · simpa using k₃.2 _ rfl
  | _, _, _, _, _, _, .memcpyLen _, _ => by simp [constOf]
  | fl, _, _, _, _, _, .memcpy (d := d) (s := sx) (k := k) (pd := pd) (ps := ps) _
      (.cons h₁ (.cons h₂ (.cons h₃ .nil))), ht => by
    have ht' : Typed.expr Y d fl false vo false bf = true ∧ Typed.expr Y sx fl false vo false bf = true ∧ Typed.expr Y k fl false vo false bf = true := by
      rcases expr_node ht with h' | ⟨rfl, h'⟩
      · simp only [Typed.node', Bool.and_eq_true, and_assoc] at h'
        exact ⟨h'.1, h'.2.1, h'.2.2.1⟩
      · simp [Typed.nodeF] at h'
    have k₁ := lowR_ok h₁ ht'.1
    have k₂ := lowR_ok h₂ ht'.2.1
    have k₃ := lowR_ok h₃ ht'.2.2
    have p₁ : SlotsLt N pd := k₁.2 _ rfl
    have p₂ : SlotsLt N ps := k₂.2 _ rfl
    have hi : ∀ n, IOkAt vo N (.copy pd ps n []) := fun n => by
      refine ⟨rfl, fun s hs => ?_, fun _ => rfl⟩
      simp only [instrSlots, List.mem_append] at hs
      rcases hs with hs | hs
      · exact p₁ s hs
      · exact p₂ s hs
    refine ⟨?_, k₁.2⟩
    simp only [codeOk_append, codeOk_cons, codeOk_nil, every_instr, List.append_nil]
    exact ⟨⟨k₁.1, k₂.1, k₃.1⟩, hi _, trivial⟩
  | fl, _, _, _, _, _, .vaCopy (d := d) (s := sx) (pd := pd) (ps := ps) (.cons h₁ (.cons h₂ .nil)), ht => by
    have ht' : Typed.expr Y d fl false vo false bf = true ∧ Typed.expr Y sx fl false vo false bf = true := by
      rcases expr_node ht with h' | ⟨rfl, h'⟩
      · simp only [Typed.node', Bool.and_eq_true] at h'
        exact ⟨h'.1.1.1.1, h'.1.1.2⟩
      · simp [Typed.nodeF] at h'
    have k₁ := lowR_ok h₁ ht'.1
    have k₂ := lowR_ok h₂ ht'.2
    have p₁ : SlotsLt N pd := k₁.2 _ rfl
    have p₂ : SlotsLt N ps := k₂.2 _ rfl
    have hi : IOkAt vo N (.vaCopy pd ps) := by
      refine ⟨rfl, fun s hs => ?_, fun _ => rfl⟩
      simp only [instrSlots, List.mem_append] at hs
      rcases hs with hs | hs
      · exact p₁ s hs
      · exact p₂ s hs
    refine ⟨?_, by simp [ROk]⟩
    simp only [codeOk_append, codeOk_cons, codeOk_nil, every_instr, List.append_nil]
    exact ⟨⟨k₁.1, k₂.1⟩, hi, trivial⟩
  | _, _, _, _, _, _, .fconst32 _, _ => by simp
  | _, _, _, _, _, _, .fconst64 _, _ => by simp
  | _, _, _, _, _, _, .fltConv hk h _ _ hc, ht => by
    have := lowR_ok h (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> typed_op ht)
    have := fltConvR_ok (N := N) (vo := vo) hc (by simp_all)
    simp_all
  | _, _, _, _, _, _, .fneg h _, ht => by
    have := lowR_ok h (by typed_op ht)
    simp_all
  | _, _, _, _, _, _, .farith ha hb _ _, ht => by
    have h1 := lowR_ok ha (by typed_op ht)
    have h2 := lowR_ok hb (by typed_op ht)
    simp_all
  | _, _, _, _, _, _, .fcmp _ ha hb _, ht => by
    have h1 := lowR_ok ha (by typed_op ht)
    have h2 := lowR_ok hb (by typed_op ht)
    simp_all
  | _, _, _, _, _, _, .fcompound hl hr _ _ _ _ _ _ hy hz, ht => by
    have h1 := lowL_ok hl (by typed_op ht)
    have h2 := lowR_ok hr (by typed_op ht)
    have h3 := fltConvR_ok (N := N) (vo := vo) hy (by simp)
    have h4 := fltConvR_ok (N := N) (vo := vo) hz (by simp)
    simp_all
  | _, _, _, _, _, _, .fincDec (f := f) (pre := pre) hl _ _ _ _, ht => by
    have := lowL_ok hl (by typed_op ht)
    have h1 : SlotsLt N (fltOneE f) := by cases f <;> simp [fltOneE]
    cases pre <;> simp_all
  | fl, _, _, _, _, _, .callVoid (fn := fn) (args := args) (fty := fty) hc ha _ _, ht => by
    have ht' : (Typed.callee Y fn || Typed.expr Y fn fl false vo false bf && Typed.isFnPtrE Y.P.enums fn vo) = true ∧
        Typed.argList Y args.toList (Frontend.Slice.callType fty args).params fl false vo false bf = true := by
      rcases expr_node ht with h' | ⟨rfl, h'⟩
      · simp only [Typed.node', Bool.and_eq_true] at h'
        exact ⟨h'.1.1.1.1.1, h'.1.2⟩
      · simp [Typed.nodeF] at h'
    have := lowArgs_ok ha _ ht'.2
    have h0 := calleeR_ok hc (fun hd => callee_expr_of_indirect hd ht'.1)
    cases hc with
    | direct => simp_all
    | indirect hd hr => simp_all
  | fl, _, _, _, _, _, .callVal (fn := fn) (args := args) (fty := fty) hc ha _ _, ht => by
    have ht' : (Typed.callee Y fn || Typed.expr Y fn fl false vo false bf && Typed.isFnPtrE Y.P.enums fn vo) = true ∧
        Typed.argList Y args.toList (Frontend.Slice.callType fty args).params fl false vo false bf = true := by
      rcases expr_node ht with h' | ⟨rfl, h'⟩
      · simp only [Typed.node', Bool.and_eq_true] at h'
        exact ⟨h'.1.1.1.1.1, h'.1.2⟩
      · simp [Typed.nodeF] at h'
    have := lowArgs_ok ha _ ht'.2
    have h0 := calleeR_ok hc (fun hd => callee_expr_of_indirect hd ht'.1)
    cases hc with
    | direct => simp_all
    | indirect hd hr => simp_all

/-- A callee's code, and an indirect one's pointer, use declared slots. -/
theorem calleeR_ok : ∀ {fl fn n code callee n'}, CalleeRAt X fl fn n code callee n' →
    (directOf fn = none → Typed.expr Y fn fl false vo false bf = true) → CodeOkAt vo N code ∧ ∀ p, callee = .indirect p → SlotsLt N p
  | _, _, _, _, _, _, .direct _ _, _ => by simp
  | _, _, _, _, _, _, .indirect hd hr, ht => by
    have := lowR_ok hr (ht hd)
    simp_all [ROk]

theorem lowL_ok : ∀ {fl e n code p n'}, LowLAt X fl e n code p n' → Typed.lvalue Y e fl false vo false bf = true →
    CodeOkAt vo N code ∧ SlotsLt N p
  | _, _, _, _, _, _, .local hs, _ => by simpa using hN _ _ hs
  | _, _, _, _, _, _, .global _, _ => by simp
  | _, _, _, _, _, _, .str _ _, _ => by simp
  | _, _, _, _, _, _, .deref h, ht => by
    have := lowR_ok h (by simp_all [Typed.lvalue])
    simp_all
  | _, _, _, _, _, _, .member h _, ht => by
    have := lowL_ok h (by simp_all [Typed.lvalue])
    simp_all [constOf]

theorem lowArgs_ok : ∀ {fl es n code vs n'}, LowArgsAt X fl es n code vs n' → ∀ qs, Typed.argList Y es qs fl false vo false bf = true →
    CodeOkAt vo N code ∧ ∀ v ∈ vs, SlotsLt N v.2
  | _, _, _, _, _, _, .nil, _, _ => by simp
  | _, _, _, _, _, _, .cons h hs, [], ht => by cases ‹Bool› <;> simp [Typed.argList] at ht
  | fl, _, _, _, _, _, .cons (e := e) (es := es) h hs, _ :: qs, ht => by
    have ht' : Typed.expr Y e fl false vo false bf = true ∧ Typed.argList Y es qs fl false vo false bf = true := by
      cases fl <;> simp only [Typed.argList, Bool.and_eq_true] at ht
      · exact ⟨ht.1.1.1, ht.2⟩
      · exact ⟨ht.1.1.1, ht.2⟩
    have h1 := lowR_ok h ht'.1
    have h2 := lowArgs_ok hs qs ht'.2
    simp_all
end

end exprs

/-! ## Lowered statements -/

section stmts
variable {N : Nat} {Y : Typed.Ctx}

theorem condS_ok {vo : Bool} {fl : Bool} {X : SCtx} (hN : ∀ x s, X.E.slotOf x = some s → s < N) {c n sc cv n'}
    (h : CondSAt fl X c n sc cv n') (ht : Typed.expr Y c fl false vo = true) :
    sc.Every (IOkAt vo N) (COk N) (ROk N) ∧ SlotsLt N cv.2.2 := by
  cases h with
  | mk hl hc =>
    have h1 := lowR_ok hN (bf := false) (fun h => nomatch h) hl ht
    have h2 := condR_ok (N := N) (vo := vo) hc (by simp_all)
    exact ⟨every_seqList' (by simp_all), h2.2⟩

theorem testS_ok {vo : Bool} {fl : Bool} {X : SCtx} (hN : ∀ x s, X.E.slotOf x = some s → s < N) {c n sc n'}
    (h : TestSAt fl X c n sc n') (ht : Typed.expr Y c fl false vo = true) : sc.Every (IOkAt vo N) (COk N) (ROk N) := by
  cases h with
  | mk hc =>
    have := condS_ok hN hc ht
    simp_all

theorem initStep_store_expr {vo : Bool} {fl : Bool} {ty path e} (h : Typed.initStep Y ty (.store path e) fl false vo = true) :
    Typed.expr Y e fl false vo = true := by
  cases fl <;> (revert h; simp only [Typed.initStep]; split <;> simp_all)

theorem strSt_ok {vo : Bool} {sl : SlotId} (hs : sl < N) {off bs n cs n'} (h : StrSt sl off bs n cs n') : CodeOkAt vo N cs := by
  induction h with
  | nil => simp [CodeOk]
  | cons _ _ ho _ ih =>
    have h3 := offR_ok (N := N) (vo := vo) ho (by simpa using hs)
    simp_all [constOf]

theorem strFill_ok {vo : Bool} {sl : SlotId} (hs : sl < N) {o w count M n cs n'} (h : StrFill sl o w count M n cs n') :
    CodeOkAt vo N cs := by
  cases h with
  | none => simp [CodeOk]
  | some _ ho hz =>
    have h3 := offR_ok (N := N) (vo := vo) ho (by simpa using hs)
    have h4 := zeroL_ok (vo := vo) hz h3.2
    simp_all

/-- At `vol := false`, no subobject of an object of the context `X` is
volatile-qualified: for every path `C.subobject` accepts, the empty one
included (the object itself, an array type for an array), the
subobject's type has no `volatile`. `lowIs_ok` uses it only for
`IOkAt`'s clause at that flag (the lowered code makes no volatile
access), at the `.store` steps, whose `initInstr` is then `init`. It is
vacuous at `vol := true`, where a `.store` step into a volatile scalar
subobject lowers to a `vstore` and `IOkAt` admits it. -/
def LocNV (vo : Bool) (X : SCtx) : Prop :=
  vo = false → ∀ x lv, X.vars.find? (·.name == x) = some lv → ∀ path off sty,
    C.subobject X.E.T X.E.P.composites X.E.P.enums lv.type path = some (off, sty) → sty.quals.volatile = false

theorem lowIs_ok {vo : Bool} {fl : Bool} {X : SCtx} (hN : ∀ x s, X.E.slotOf x = some s → s < N) {sl ty} (hs : sl < N) :
    ∀ {steps n sts n'}, LowIsAt fl X sl ty steps n sts n' →
      (vo = false → ∀ path off sty, C.subobject X.E.T X.E.P.composites X.E.P.enums ty path = some (off, sty) →
        sty.quals.volatile = false) →
      (∀ st ∈ steps, ∀ path e, st = .store path e → Typed.expr Y e fl false vo = true) → CodeOkAt vo N sts
  | _, _, _, _, .nil, _, _ => by simp
  | _, _, _, _, .cons hi his, hnv, ht => by
    have h2 := lowIs_ok hN hs his hnv fun st hst => ht st (List.mem_cons_of_mem _ hst)
    refine codeOk_cons.2 ⟨?_, h2⟩
    cases hi with
    | store hsub _ _ hl ho =>
      have h1 := lowR_ok hN (bf := false) (fun h => nomatch h) hl (ht _ (List.mem_cons_self ..) _ _ rfl)
      have h3 := offR_ok (N := N) (vo := vo) ho (by simpa using hs)
      refine every_seqList' (codeOk_append.2 ⟨codeOk_append.2 ⟨h1.1, h3.1⟩, ?_⟩)
      refine codeOk_cons.2 ⟨⟨?_, ?_, fun h => ?_⟩, by simp [CodeOkAt]⟩
      · unfold initInstr; split <;> rfl
      · unfold initInstr
        split <;> simp only [instrSlots, List.mem_append] <;> exact fun s hs => hs.elim (h3.2 s) (h1.2 _ rfl s)
      · rw [hnv h _ _ _ hsub]; rfl
    | zero _ _ ho hz =>
      have h3 := offR_ok (N := N) (vo := vo) ho (by simpa using hs)
      have h4 := zeroL_ok (vo := vo) hz h3.2
      exact every_seqList' (by simp_all)
    | string _ _ hst hf =>
      exact every_seqList' (codeOk_append.2 ⟨strSt_ok hs hst, strFill_ok hs hf⟩)
  | _, _, _, _, .zrun _ _ _ _ ho hz his, hnv, ht => by
    have h2 := lowIs_ok hN hs his hnv fun st hst => ht st (List.mem_cons_of_mem _ (List.mem_append_right _ hst))
    refine codeOk_cons.2 ⟨?_, h2⟩
    have h3 := offR_ok (N := N) (vo := vo) ho (by simpa using hs)
    have h4 := zeroL_ok (vo := vo) hz h3.2
    exact every_seqList' (by simp_all)

theorem lowStep_ok {vo : Bool} {fl : Bool} {X : SCtx} (hN : ∀ x s, X.E.slotOf x = some s → s < N) {step n st n'}
    (h : LowStepAt fl X step n st n') (ht : ∀ e, step = some e → Typed.expr Y e fl false vo = true) :
    st.Every (IOkAt vo N) (COk N) (ROk N) := by
  cases h with
  | some hl => exact every_seqList' (lowR_ok hN (bf := false) (fun h => nomatch h) hl (ht _ rfl)).1
  | none => trivial

theorem stmts_toList {X : Typed.Ctx} {ret : QualType} {fl vo : Bool} (b : Array Ast.Stmt) :
    Typed.stmts X ret b fl false vo = Typed.stmtList X ret b.toList fl false vo := by
  cases b; rw [Typed.stmts]

theorem stmt_ret {fl vo : Bool} {ret e} (h : Typed.stmt Y ret (.ret (some e)) fl false vo = true)
    (he : ∀ k, e.ty.ty ≠ .composite k) : Typed.expr Y e fl false vo = true := by
  cases fl <;> cases vo <;> simp only [Typed.stmt, C.typed_retMem_of_eNotComp he, Bool.or_false, Bool.and_eq_true] at h <;>
    exact h.1.1

mutual
theorem lowS_ok {vo : Bool} {fl : Bool} {ret : QualType} :
    ∀ {X : SCtx} {st n s n'}, LowSAt fl X st n s n' →
    (∀ x s, X.E.slotOf x = some s → s < N) → LocNV vo X → Typed.stmt Y ret st fl false vo = true →
      s.Every (IOkAt vo N) (COk N) (ROk N)
  | _, _, _, _, _, .expr _ hl, hN, hV, ht => by
    rw [Typed.stmt] at ht
    split at ht
    · next hv => rw [lowR_view_none hl] at hv; cases hv
    · simp only [Bool.not_false, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_false] at ht
      exact every_seqList' (lowR_ok hN (bf := false) (fun h => nomatch h) hl ht).1
  | _, _, _, _, _, .callMem hm _, _, _, ht => by rw [typed_stmt_memStmt? ht] at hm; cases hm
  | _, _, _, _, _, .assignMem hm _ _ _ _ _, _, _, ht => by rw [typed_stmt_memStmt? ht] at hm; cases hm
  | _, _, _, _, _, .stmtExpr hv _ hl, hN, hV, ht => by
    rw [Typed.stmt] at ht
    split at ht
    · next body' hv' =>
      rw [hv] at hv'; cases hv'
      simp only [Bool.and_eq_true, stmts_toList] at ht
      exact every_seqList' (lowSL_ok hl hN hV ht.2)
    · next hn => rw [hv] at hn; cases hn
  | _, _, _, _, _, .init hsl hlv his, hN, hV, ht => by
    simp only [Typed.stmt] at ht
    split at ht
    · exact every_seqList' (lowIs_ok hN (hN _ _ hsl) his (fun h => hV h _ _ hlv) fun st hst path e he => by
        subst he; simp only [List.all_eq_true] at ht; exact initStep_store_expr (ht _ (CStep.store_mem_initPre hst)))
    · cases ht
  | _, _, _, _, _, .block _ hl, hN, hV, ht => by
    simp only [Typed.stmt, Bool.and_eq_true, stmts_toList] at ht
    exact every_seqList' (lowSL_ok hl hN hV ht.2)
  | _, _, _, _, _, .ite hc ht' he, hN, hV, ht => by
    have hh := stmt_ite ht
    have h1 := condS_ok hN hc hh.1
    exact ⟨h1.1, h1.2, lowS_ok ht' hN hV hh.2.1, lowS_ok he hN hV hh.2.2⟩
  | _, _, _, _, _, .while hc hb, hN, hV, ht => by
    have hh := stmt_while ht
    have hb' := lowS_ok hb hN hV hh.2.2
    exact ⟨testS_ok hN hc hh.1, hb'⟩
  | _, _, _, _, _, .doWhile hb hc, hN, hV, ht => by
    have hh := stmt_doWhile ht
    have hb' := lowS_ok hb hN hV hh.2.2
    exact ⟨hb', testS_ok hN hc hh.1⟩
  | _, _, _, _, _, .forTest hc hb hs, hN, hV, ht => by
    have hh := stmt_for ht
    have hb' := lowS_ok hb hN hV hh.2.2
    exact ⟨testS_ok hN hc (hh.1 _ rfl).1, hb', lowStep_ok hN hs hh.2.1⟩
  | _, _, _, _, _, .forNone hb hs, hN, hV, ht => by
    have hh := stmt_for ht
    have hb' := lowS_ok hb hN hV hh.2.2
    exact ⟨trivial, hb', lowStep_ok hN hs hh.2.1⟩
  | _, _, _, _, _, .brk _, _, _, _ => trivial
  | _, _, _, _, _, .cont _, _, _, _ => trivial
  | _, _, _, _, _, .retMem _ _ _ hl, hN, _, _ => by
    -- `return x;` in memory: the slot of `x`, and `resTemp`.
    cases hl
    rename_i hs
    have := hN _ _ hs
    simp [Lc.Stmt.Every, seqList, IOkAt, scaleOkI, instrSlots, exprSlots, ROk, SlotsLt, Cfg.isVol, this]
  | _, _, _, _, _, .retSome hne hl, hN, hV, ht => by
    have := lowR_ok hN (bf := false) (fun h => nomatch h) hl (stmt_ret ht hne)
    exact ⟨every_seqList' this.1, this.2⟩
  | _, _, _, _, _, .retNone, _, _, _ => by simp
  | _, _, _, _, _, .null, _, _, _ => trivial
  | _, _, _, _, _, .switch hv hb, hN, hV, ht => by
    simp only [Typed.stmt, Bool.and_eq_true] at ht
    cases hv with
    | mk hl =>
      have h1 := lowR_ok hN (bf := false) (fun h => nomatch h) hl ht.1.1.1
      have hx := h1.2 _ rfl
      exact ⟨every_seqList' h1.1, ⟨by simpa [COk, SlotsLt, exprSlots] using hx,
        fun lo hi => by simpa [COk, SlotsLt, exprSlots, Compile.Linearise.caseTest] using hx⟩,
        lowS_ok hb hN hV ht.1.2⟩
  | _, _, _, _, _, .case hb, hN, hV, ht | _, _, _, _, _, .dflt hb, hN, hV, ht | _, _, _, _, _, .label _ hb, hN, hV, ht => by
    have := lowS_ok hb hN hV (by simpa [Typed.stmt] using ht)
    exact this
  | _, _, _, _, _, .goto _, _, _, _ => trivial
  | _, _, _, _, _, .vlaBound .., _, _, ht | _, _, _, _, _, .vmDecl, _, _, ht | _, _, _, _, _, .vmStatic, _, _, ht =>
    -- At `vla := false` only until VLA PR 5, with `lowR_ok` (`scaleOkI`).
    (typed_not_vlaStmt ht trivial).elim

theorem lowSL_ok {vo : Bool} {fl : Bool} {ret : QualType} :
    ∀ {X : SCtx} {ss n sts n'}, LowSLAt fl X ss n sts n' →
    (∀ x s, X.E.slotOf x = some s → s < N) → LocNV vo X → Typed.stmtList Y ret ss fl false vo = true → CodeOkAt vo N sts
  | _, _, _, _, _, .nil, _, _, _ => by simp
  | _, _, _, _, _, .cons h hs, hN, hV, ht => by
    simp only [Typed.stmtList, Bool.and_eq_true] at ht
    exact codeOk_cons.2 ⟨lowS_ok h hN hV ht.1, lowSL_ok hs hN hV ht.2⟩
end

/-- `lowS_ok` for the entry statement's lowering (`LowEntryAt`): the
body's, or `C.volEntry`'s. -/
theorem lowEntry_ok {ret : QualType} {fl : Bool} {X : SCtx} {b : FunctionBody} {n S n'}
    (h : LowEntryAt fl X b n S n') (hN : ∀ x s, X.E.slotOf x = some s → s < N) (hV : LocNV true X)
    (ht : Typed.stmt Y ret b.body fl false true = true)
    (hvt : C.hasVolParam b = true → Typed.stmt Y ret (C.volEntry b) fl false true = true) :
    S.Every (IOkAt true N) (COk N) (ROk N) := by
  rcases h with ⟨-, h⟩ | ⟨hv, h⟩
  · exact lowS_ok h hN hV ht
  · exact lowS_ok h hN hV (hvt hv)

end stmts

/-! ## Lowered functions -/

section funcs
open Backend.X64.Select (ShapeExtraI FuncExtraI instExtraI termExtra paramOkB blockSlots instSlots termSlots isTempArg)
open SliceCheck (check_function slice_size)
open SF (func_slot some_of_length slots_length params_length func_param funcVars_param)
open Frontend.Slice (Ty)

variable {p : Ast.Program} {f : FunctionDecl} {b : FunctionBody} {fn : Lc.Func}

/-- The predicate every lowered function body has, as `every_blocks` takes
it: declared slots, `ptrDiff` scales in range, calls of their signature, returns of
the result type. -/
def BodyI (N : Nat) (i : IR.Instr) : Prop := IOkAt true N i ∧ i.sigOk = true
def BodyC (N : Nat) {w : Bits} {s : Bool} (c : Expr (.int w s)) : Prop := COk N c ∧ True
def BodyR (N : Nat) (ret : Option Sty) (v : Option AExpr) : Prop := ROk N v ∧ ∀ e, v = some e → some e.1 = ret

theorem slotOf_lt {vars : List LocalVar} {x : String} {s : SlotId} (h : vars.findIdx? (·.name == x) = some s) :
    s < vars.length := (List.findIdx?_eq_some_iff_getElem.1 h).1

theorem typed_func' (ht : Typed p) (hf : f ∈ p.functions.toList) (hb : f.body = some b) :
    Typed.func Target.x86_64_linux p f b true false true = true := by
  have := ht.funcs f hf; rw [hb] at this; exact this

/-- **The body of a lowered `Typed` function**, for `every_blocks`: its
slots are the function's objects'. -/
theorem body_every (ht : Typed p) (hf : f ∈ p.functions.toList) (hb : f.body = some b)
    (hfn : func Target.x86_64_linux p.view f b true = .ok fn) (hck : fn.check = true) :
    fn.body.Every (BodyI fn.slots.length) (BodyC fn.slots.length) (BodyR fn.slots.length fn.sig.ret) := by
  have htf := typed_func' ht hf hb
  simp only [Typed.func, Bool.and_eq_true] at htf
  have h1 : fn.body.Every (IOkAt true fn.slots.length) (COk fn.slots.length) (ROk fn.slots.length) := by
    obtain ⟨n₀, n, hl⟩ : ∃ n₀ n, LowEntryAt true (funcCtx Target.x86_64_linux p b) b n₀ fn.body n := by
      cases hm : C.retInMem Target.x86_64_linux p.composites p.enums f.type.ret.ty
      · obtain ⟨-, -, -, -, n, hl⟩ := func_inv hfn hm
        exact ⟨0, n, hl⟩
      · obtain ⟨n, hl⟩ := funcMem_body hfn hm
        exact ⟨1, n, hl⟩
    rw [slots_length hfn]
    exact lowEntry_ok (N := (funcVars b).length) (Y := { T := Target.x86_64_linux, P := p, vars := funcVars b })
      hl (fun x s hs => slotOf_lt hs) (fun h => nomatch h) htf.1.1.1.2 (fun _ => Progress.volEntry_typed (typed_func' ht hf hb))
  have h2 : fn.body.check fn.sig.ret 0 = true := by
    simp only [Lc.Func.check, Bool.and_eq_true] at hck; exact hck.1.1.1.1.1.2
  exact (h1.and _ (Lc.Stmt.Every.of_check _ h2 h1.isStatic)) |>.mono (fun _ h => h) (fun _ h => h) (fun _ h => h)

/-- A slot number below the number of slots is declared. -/
theorem slot_declared (hfn : func Target.x86_64_linux p.view f b true = .ok fn) {s : SlotId} (hs : s < fn.slots.length) :
    s ∈ fn.slots.map (·.id) := by
  rw [slots_length hfn] at hs
  obtain ⟨d, hd, -, hid, -⟩ := func_slot hfn (List.getElem?_eq_getElem hs)
  exact List.mem_map.2 ⟨d, List.mem_of_getElem? hd, hid⟩

/-- A slot declaration of a lowered function is that of one of its objects. -/
theorem slot_of_mem (hfn : func Target.x86_64_linux p.view f b true = .ok fn) {d : SlotDecl} (hd : d ∈ fn.slots) :
    ∃ v ∈ funcVars b, C.objSize Target.x86_64_linux p.composites p.enums v.type.ty = some d.size ∧
      d.align = C.localAlign Target.x86_64_linux p.composites p.enums v := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hd
  obtain ⟨v, hv⟩ := some_of_length (slots_length hfn) hi
  obtain ⟨d', hd', hsz, -, hal, -⟩ := func_slot hfn hv
  rw [hi] at hd'; cases hd'
  exact ⟨v, List.mem_of_getElem? hv, hsz, hal⟩

theorem ty_size_dvd (t : Ty) : 16 % t.size = 0 := by
  cases t with
  | int k =>
    cases k <;> first | rfl |
      (rename_i w; show 16 % (Target.x86_64_linux.intLayout (.bits _ w)).size = 0
       simp only [Target.x86_64_linux]; (repeat' split) <;> decide)
  | ptr => simp [Ty.size]
  | comp => simp [Ty.size]
  | void => simp [Ty.size]
  | fn => simp [Ty.size]
  | arr => simp [Ty.size]
  | flt k => cases k <;> decide
  | vla => simp [Ty.size]

/-- The objects of a definition of an `InSlice` unit are of positive size
and of an alignment dividing 16. -/
theorem var_facts (ht : Typed p) (hf : f ∈ p.functions.toList) (hb : f.body = some b) {v : LocalVar}
    (hv : v ∈ funcVars b) : (∀ n, C.objSize Target.x86_64_linux p.composites p.enums v.type.ty = some n → 0 < n) ∧
      0 < v.align ∧ 16 % v.align = 0 := by
  have htf := typed_func' ht hf hb
  simp only [Typed.func, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at htf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hsz⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := htf
  obtain ⟨⟨-, ha⟩, h16, hpos⟩ := hsz v hv
  refine ⟨fun n hn => ?_, ha, h16⟩
  rw [hn] at hpos; simpa using hpos

/-- A slice type's size, at either flag `vo` (`sliceAt?`). -/
theorem sliceAt_size {vo : Bool} {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.sliceAt? es vo q = some τ) :
    C.sizeOf Target.x86_64_linux es q.ty = some τ.size :=
  SF.sliceAt_size_ty h

theorem width_styAt {es : Array LeanCFrontend.Ast.EnumInfo} {vo : Bool} {q : QualType} {τ : Ty} (h : Slice.QualType.sliceAt? es vo q = some τ) :
    (Backend.X64.Mx.width (sty τ)).bytes = τ.size := by
  obtain ⟨t, qs, w, rfl, ⟨k, hk, -, rfl⟩ | ⟨q', τ', rfl, rfl⟩⟩ := sliceAt_shape h
  · cases k <;> first | rfl | cases hk
  · simp [sty, Backend.X64.Mx.width, Ty.size, Bits.bytes]; rfl

theorem width_sty {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {τ : Ty} (hτ : Slice.QualType.slice? es q = some τ) :
    (Backend.X64.Mx.width (sty τ)).bytes = τ.size := by
  cases τ with
  | int k =>
    have hk := intKindOk_of_slice hτ
    cases k <;> first | rfl | cases hk
  | ptr => simp [sty, Backend.X64.Mx.width, Ty.size, Bits.bytes]; rfl
  | comp => exact (slice_ne_comp hτ).elim
  | void => exact (slice_ne_voidTy hτ).elim
  | fn => exact (slice_ne_fn hτ).elim
  | arr => exact (slice_ne_arr hτ).elim
  | flt => exact (slice_ne_flt hτ).elim
  | vla => exact (slice_ne_vla hτ).elim

/-- The parameters of a lowered `Typed` function have declared slots as
large as their types. -/
theorem param_ok (ht : Typed p) (hf : f ∈ p.functions.toList) (hb : f.body = some b)
    (hfn : func Target.x86_64_linux p.view f b true = .ok fn) {q : SlotId × Sty} (hq : q ∈ fn.params) :
    paramOkB (lineariseFunc fn) q = true := by
  obtain ⟨i, prm, hprm, hi, hst⟩ := SF.func_params_cases hfn hq
  obtain ⟨q₁, t⟩ := q
  dsimp only at hi hst; subst hi
  obtain ⟨d, hd, hsz, hid, -⟩ := func_slot hfn (funcVars_param hprm)
  have htf := typed_func' ht hf hb
  simp only [Typed.func, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at htf
  simp only [paramOkB, lineariseFunc, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  rcases (htf.1.1.1.1.1.1.1.1.2 prm (List.mem_of_getElem? hprm)) with hs | hs
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (SF.sliceAt_isSome_of_sigTyOk hs)
    have hτ' : Slice.QualType.sliceAt? p.enums true prm.var.type = some τ := hτ
    rw [styOf?_sliceAtFl hτ'] at hst; cases hst
    rw [CStep.objSize_of_sizeOf (sliceAt_size hτ')] at hsz
    have hsz' := Option.some.inj hsz
    exact ⟨d, List.mem_of_getElem? hd, hid, by rw [width_styAt hτ', hsz']; exact Nat.le_refl _⟩
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hs
    rw [(flt_sty hk).1] at hst; cases hst
    rw [flt?_ty hk] at hsz
    refine ⟨d, List.mem_of_getElem? hd, hid, ?_⟩
    rcases flt?_kind hk with rfl | rfl <;> simp only [C.objSize] at hsz
    · have h4 : C.scalarSize Target.x86_64_linux p.enums (.float .float) = some 4 := rfl
      rw [h4] at hsz; rw [← Option.some.inj hsz]; decide
    · have h8 : C.scalarSize Target.x86_64_linux p.enums (.float .double) = some 8 := rfl
      rw [h8] at hsz; rw [← Option.some.inj hsz]; decide

end funcs

/-! ## The unit -/

section unit
open Backend.X64.Select (ShapeExtraI FuncExtraI instExtraI termExtra paramOkB blockSlots instSlots termSlots isTempArg)
open SF (func_slot)
open Linearise (BlockEvery InstEvery TermEvery every_blocks)

/-- The functions of a lowered unit, with their sources. -/
theorem lowered_func {p : Ast.Program} {q : Lc.Unit} (hq : lower p = .ok q) {fn : Lc.Func} (h : fn ∈ q.funcs) :
    ∃ f ∈ p.functions.toList, ∃ b, f.body = some b ∧ func Target.x86_64_linux p.view f b true = .ok fn :=
  Iface.funcsOf_mem_right (unit_funcs (lower_ok hq).2.2) fn h

/-- The blocks of the linearisation of a lowered function. -/
theorem lin_blocks {p : Ast.Program} {q : Lc.Unit} (hq : lower p = .ok q) (hok : Lc.Ok q)
    {fn : Lc.Func} (h : fn ∈ q.funcs) :
    ∃ N, (∀ s < N, s ∈ fn.slots.map (·.id)) ∧
      ∀ lb ∈ (lineariseFunc fn).blocks, BlockEvery (BodyI N) (BodyC N) (BodyR N fn.sig.ret) lb.2 := by
  obtain ⟨f, hf, b, hb, hfn⟩ := lowered_func hq h
  have hck : fn.check = true := by
    simp only [Lc.Ok, Lc.Unit.check, Bool.and_eq_true, List.all_eq_true] at hok; exact hok.2 fn h
  have ht := (lower_ok hq).2.1
  exact ⟨_, fun s hs' => slot_declared hfn hs',
    every_blocks (by simp [BodyR]) (body_every ht hf hb hfn hck)⟩

theorem blockSlots_of {N : Nat} {ret : Option Sty} {b : Cfg.Block} (h : BlockEvery (BodyI N) (BodyC N) (BodyR N ret) b) :
    ∀ s ∈ blockSlots b, s < N := by
  obtain ⟨-, hi, ht⟩ := h
  intro s hs
  simp only [blockSlots, List.mem_append, List.mem_flatMap] at hs
  rcases hs with ⟨i, hi', hs⟩ | hs
  · have := hi i hi'
    cases i with
    | op i => exact this.1.2.1 s hs
    | alloc _ | free _ => simp [instSlots] at hs
    | dynAlloc _ _ _ | alloca _ _ | callMem _ _ _ _ _ _ | endFull => simp [InstEvery] at this
  · cases hb : b.term with
    | jump e =>
      rw [hb] at ht hs; simp only [TermEvery] at ht
      simp [termSlots, ht, argsSlots] at hs
    | branch c t f =>
      rw [hb] at ht hs; simp only [TermEvery] at ht
      obtain ⟨⟨hc, -⟩, ht1, hf1⟩ := ht
      simp only [termSlots, ht1, hf1, argsSlots, List.append_nil] at hs
      exact hc s hs
    | ret v =>
      rw [hb] at ht hs; simp only [TermEvery] at ht
      cases v with
      | none => simp [termSlots] at hs
      | some e => exact (ht.1.1 e rfl) s (by simpa [termSlots] using hs)
    | trap => rw [hb] at hs; simp [termSlots] at hs

/-- A lowered unit is `Lc.Ok`. -/
theorem lower_lcOk {p : Ast.Program} {q : Lc.Unit} (hq : lower p = .ok q) : Lc.Ok q := by
  obtain ⟨hsrc, ht, hu⟩ := lower_ok hq
  have hc := (SliceCheck.isEmpty_append.1 (SliceCheck.isEmpty_append.1 hsrc).1).1
  obtain ⟨q', hq', hok⟩ := unit_ok ht (fun g hg hk => by
    obtain ⟨y, -, hgy⟩ := Proof.Iface.mem_of_global hu hg hk
    exact Proof.Iface.global_volScope hgy)
    (fun d hd b hb r hr =>
      SliceCheck.checkFunction_paramsErase hb (SliceCheck.check_functionAt hc hd (by simp [hb])) r hr)
    fun g hg hk => by
      obtain ⟨y, -, hgy⟩ := Proof.Iface.mem_of_global hu hg hk
      exact Proof.Iface.global_constCommon hgy
  rw [hu] at hq'; cases hq'; exact hok

/-- The lowering makes no dynamic statement (milestone 9's interim:
PR 3's lowering makes them, docs/design/VLA.md section 10). -/
theorem lower_static {p : Ast.Program} {q : Lc.Unit} (hq : lower p = .ok q) :
    ∀ fn ∈ q.funcs, fn.body.isStatic = true := by
  intro fn hfn
  obtain ⟨f, hf, b, hb, hlow⟩ := lowered_func hq hfn
  have hck : fn.check = true := by
    have hok := lower_lcOk hq
    simp only [Lc.Ok, Lc.Unit.check, Bool.and_eq_true, List.all_eq_true] at hok; exact hok.2 fn hfn
  exact (body_every (lower_ok hq).2.1 hf hb hlow hck).isStatic

/-- **A lowered unit is dynamically scoped** (`Lc.Unit.DynScoped`,
`Linearise.correct`'s premise). Milestone 9's interim: it holds because
the lowering makes no dynamic statement (`lower_static`); PR 3's
lowering is to prove it of the dynamic statements it makes. -/
theorem lower_dynScoped {p : Ast.Program} {q : Lc.Unit} (hq : lower p = .ok q) : q.DynScoped := by
  intro f hf
  have hck : f.check = true := by
    have hok := lower_lcOk hq
    simp only [Lc.Ok, Lc.Unit.check, Bool.and_eq_true, List.all_eq_true] at hok; exact hok.2 f hf
  simp only [Lc.Func.check, Bool.and_eq_true] at hck
  exact Lc.Func.dynScoped_static hck.1.1.1.1.1.2 (lower_static hq f hf)

/-- **The checks after linearisation pass on a lowered unit**
(the first step of `Main.total_of_passes`'s `lin_checks`, which
`Main.lin_checks_of_slice` carries through the prune, SSA construction
and the scheduled passes, then `ShapeExtraI.toShapeExtra`): lane D's
`ShapeExtraI` and the bridge's `progExtra` of its linearisation. -/
theorem lin_checks_of_lower {p : Ast.Program} {q : Lc.Unit} (h1 : Slice.InSlice p) (hq : lower p = .ok q) :
    ShapeExtraI (linearise q) ∧ progExtra (linearise q) = true := by
  have hok := lower_lcOk hq
  have ht := (lower_ok hq).2.1
  have hmem : ∀ g ∈ (linearise q).funcs, ∃ fn ∈ q.funcs, g = lineariseFunc fn := fun g hg => by
    simpa [linearise, eq_comm] using hg
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro g hg lb hlb
    obtain ⟨fn, hfn, rfl⟩ := hmem g hg
    obtain ⟨N, -, hb⟩ := lin_blocks hq hok hfn
    rw [(hb lb hlb).1]; exact List.nodup_nil
  · intro g hg lb hlb s hs
    obtain ⟨fn, hfn, rfl⟩ := hmem g hg
    obtain ⟨N, hN, hb⟩ := lin_blocks hq hok hfn
    exact hN s (blockSlots_of (hb lb hlb) s hs)
  · have : (q.funcs.map (·.name)).Nodup := by
      simp only [Lc.Ok, Lc.Unit.check, Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1
    simpa [linearise, List.map_map, Function.comp_def, lineariseFunc] using this
  · intro g hg
    obtain ⟨fn, hfn, rfl⟩ := hmem g hg
    obtain ⟨N, -, hb⟩ := lin_blocks hq hok hfn
    obtain ⟨f, hf, b, hfb, hlow⟩ := lowered_func hq hfn
    refine ⟨fun lb hlb i hi => ?_, fun lb hlb => ?_, fun q hq' => param_ok ht hf hfb hlow hq',
      func_dyns hlow⟩
    · have := (hb lb hlb).2.1 i hi
      cases i with
      | op i => simp only [instExtraI, Bool.and_eq_true]; exact ⟨this.1.1, this.2⟩
      | alloc _ | free _ => rfl
      | dynAlloc _ _ _ | alloca _ _ | callMem _ _ _ _ _ _ | endFull => simp [InstEvery] at this
    · have := (hb lb hlb).2.2
      cases hterm : lb.2.term with
      | branch c t f =>
        rw [hterm] at this; simp only [TermEvery] at this
        simp [termExtra, this.2.1, this.2.2]
      | ret _ _ =>
        rw [hterm] at this; simp only [TermEvery, or_false] at this
        simp [termExtra, this.2]
      | jump _ | trap => rfl
  · simp only [progExtra, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    intro g hg
    obtain ⟨fn, hfn, rfl⟩ := hmem g hg
    obtain ⟨N, -, hb⟩ := lin_blocks hq hok hfn
    obtain ⟨f, hf, b, hfb, hlow⟩ := lowered_func hq hfn
    refine ⟨fun d hd => ?_, fun lb hlb => ⟨fun i hi => ?_, ?_⟩⟩
    · obtain ⟨v, hv, hsz, hal⟩ := slot_of_mem hlow hd
      obtain ⟨hpos, ha1, ha2⟩ := var_facts ht hf hfb hv
      have hla := CStep.localAlign_ok (T := Target.x86_64_linux) (cs := p.composites) (es := p.enums) ha1 ha2
      exact ⟨hpos _ hsz, by rw [hal]; exact hla.1, by rw [hal]; exact hla.2⟩
    · have := (hb lb hlb).2.1 i hi
      cases i with
      | op i => exact this.2
      | alloc _ | free _ => rfl
      | dynAlloc _ _ _ | alloca _ _ | callMem _ _ _ _ _ _ | endFull => simp [InstEvery] at this
    · have := (hb lb hlb).2.2
      cases hterm : lb.2.term with
      | ret v =>
        rw [hterm] at this; simp only [TermEvery] at this
        cases v with
        | none => rfl
        | some e => exact decide_eq_true (this.1.2 e rfl)
      | jump _ => rfl
      | branch _ _ _ => rfl
      | trap => rfl

end unit

end VerifiedCC.Proof.Lower
