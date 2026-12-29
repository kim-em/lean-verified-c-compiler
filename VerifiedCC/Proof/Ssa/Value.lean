/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Ssa.Form

/-!
# The SSA value lemma

docs/design/OPT.md, section 2.3 (M2). In units whose non-floating
temporaries are in SSA form (`Cfg.SsaInt`), an equation `x := e` of a
function (`Eqn`: an instruction `set` with a non-floating destination,
every temporary `e` reads non-floating, and no slot address, `noSlot`)
holds at every point of an execution's activation of the function that
the definition strictly precedes (`Scope`: earlier in the same block,
or in another block that dominates the point's): `e`, evaluated there,
gives `x`'s value (`ssa_value_at`, at the point the execution tracks,
`Track`; `ssa_value`, at some point, for a reachable state).

The proof is an invariant of the states with their execution's points
(`At`, kept at the points `adv` gives, `at_step`): every running
activation and every suspended caller is at its point, where every
equation in scope holds (`Holds`). An instruction keeps it
(`holds_step`): its destination is no in-scope equation's destination
(one definition site) and no operand of one (dominance, and dominance
between distinct reachable blocks is antisymmetric, `dom_antisymm`);
an edge keeps the equations in scope at its target (`holds_edge`): the
target's parameters are likewise neither their destinations nor their
operands; an entry has no equation in scope (`holds_entry`). A slot
address is excluded because a slot's instance changes during an
activation (`Step.alloc` rebinds a fixed-size automatic slot on
reentry into its block, `Step.dynAlloc` a variable-length one on
executing its declaration), the
floating temporaries because construction does not rename them
(docs/design/SSA.md, section 3.4).
-/

namespace VerifiedCC.Proof.Ssa

open VerifiedCC.IR VerifiedCC.IR.Cfg

/-! ### Paths and dominance -/

/-- A path reaches each label it passes by a path that is a suffix of
it. -/
theorem path_suffix {f : Func} {l₀ : IR.Label} : ∀ {ls : List IR.Label} {l : IR.Label}, Path f l₀ ls l →
    ∀ {m}, m ∈ ls → ∃ ls', Path f l₀ ls' m ∧ ls' <:+ ls
  | _, _, .refl, m, h => by
    rw [List.mem_singleton] at h; subst h; exact ⟨_, .refl, List.suffix_refl _⟩
  | _, _, .step hp hs, m, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, .step hp hs, List.suffix_refl _⟩
    · obtain ⟨ls', h1, h2⟩ := path_suffix hp h
      exact ⟨ls', h1, h2.trans (List.suffix_cons _ _)⟩

/-- A label that dominates a reachable one is reachable. -/
theorem reachable_of_dom {f : Func} {d l : IR.Label} (hr : Reachable f l) (hd : Dominates f d l) : Reachable f d := by
  obtain ⟨ls, hp⟩ := hr
  obtain ⟨ls', h, -⟩ := path_suffix hp (hd ls hp)
  exact ⟨ls', h⟩

/-- **Dominance between reachable labels is antisymmetric.** -/
theorem dom_antisymm {f : Func} {a l : IR.Label} (hr : Reachable f l) (h₁ : Dominates f a l) (h₂ : Dominates f l a) :
    a = l := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨ls, hp⟩ := reachable_of_dom hr h₁
  obtain ⟨ls', hp', hnt⟩ := path_simple ls hp
  have hl : l ∈ ls' := h₂ ls' hp'
  rw [path_head hp'] at hl
  rcases List.mem_cons.mp hl with e | hl
  · exact hne e.symm
  obtain ⟨ls'', hp'', hsuf⟩ := path_suffix hp' (by rw [path_head hp']; exact List.mem_cons_of_mem _ hl)
  have ha : a ∈ ls'' := h₁ ls'' hp''
  -- `ls''` starts at `l ≠ a`, so it is a suffix of `ls'`'s tail, which has no `a`.
  have hsuf' : ls'' <:+ ls'.tail := by
    rw [path_head hp'] at hsuf
    rcases List.suffix_cons_iff.mp hsuf with e | h
    · rw [path_head hp''] at e
      simp only [List.cons.injEq] at e
      exact absurd e.1 (Ne.symm hne)
    · exact h
  exact hnt (hsuf'.subset ha)

/-- A label that dominates the target of an edge, and is not the target,
dominates its source. -/
theorem dom_succ {f : Func} {d p t : IR.Label} (hs : Succ f p t) (hd : Dominates f d t) (hne : d ≠ t) :
    Dominates f d p := by
  intro ls hp
  have := hd _ (.step hp hs)
  rcases List.mem_cons.mp this with e | h
  · exact absurd e hne
  · exact h

/-! ### Equations -/

/-- No slot address in an expression. -/
def noSlot : {t : Sty} → Expr t → Bool
  | _, .temp _ | _, .const _ | _, .sym _ | _, .null | _, .fconst _ => true
  | _, .slot _ => false
  | _, .bin _ a b | _, .shift _ a b | _, .cmp _ a b | _, .fcmp _ a b => noSlot a && noSlot b
  | _, .un _ a | _, .lnot a | _, .conv a | _, .fneg a | _, .ftruth a | _, .itof a | _, .ftoi a => noSlot a

/-- An expression with no slot address evaluates alike in contexts with
the same symbols. -/
theorem eval_noSlot {X X' : Ctx} (hs : X.sym = X'.sym) (ρ : Temps) :
    ∀ {t : Sty} (e : Expr t), noSlot e = true → e.eval X ρ = e.eval X' ρ
  | _, .temp _, _ => rfl
  | _, .const _, _ => rfl
  | _, .null, _ => rfl
  | _, .fconst _, _ => rfl
  | _, .sym _, _ => by simp only [Expr.eval, hs]
  | _, .slot _, h => by simp [noSlot] at h
  | _, .bin _ a b, h => by
    simp only [noSlot, Bool.and_eq_true] at h
    simp only [Expr.eval, eval_noSlot hs ρ a h.1, eval_noSlot hs ρ b h.2]
  | _, .shift _ a b, h => by
    simp only [noSlot, Bool.and_eq_true] at h
    simp only [Expr.eval, eval_noSlot hs ρ a h.1, eval_noSlot hs ρ b h.2]
  | _, .cmp _ a b, h => by
    simp only [noSlot, Bool.and_eq_true] at h
    simp only [Expr.eval, eval_noSlot hs ρ a h.1, eval_noSlot hs ρ b h.2]
  | _, .fcmp _ a b, h => by
    simp only [noSlot, Bool.and_eq_true] at h
    simp only [Expr.eval, eval_noSlot hs ρ a h.1, eval_noSlot hs ρ b h.2]
  | _, .un _ a, h => by simp only [noSlot] at h; simp only [Expr.eval, eval_noSlot hs ρ a h]
  | _, .lnot a, h => by simp only [noSlot] at h; simp only [Expr.eval, eval_noSlot hs ρ a h]
  | _, .conv a, h => by simp only [noSlot] at h; simp only [Expr.eval, eval_noSlot hs ρ a h]
  | _, .fneg a, h => by simp only [noSlot] at h; simp only [Expr.eval, eval_noSlot hs ρ a h]
  | _, .ftruth a, h => by simp only [noSlot] at h; simp only [Expr.eval, eval_noSlot hs ρ a h]
  | _, .itof a, h => by simp only [noSlot] at h; simp only [Expr.eval, eval_noSlot hs ρ a h]
  | _, .ftoi a, h => by simp only [noSlot] at h; simp only [Expr.eval, eval_noSlot hs ρ a h]

/-- **An equation of `f`**: `x := e` at position `j` of block `l`, with a
non-floating destination, every temporary `e` reads non-floating
(constants of any type are allowed), and no slot address (the SSA value
lemma's hypotheses, docs/design/OPT.md, sections 2.3 and 3.3, M2). -/
structure Eqn (f : Func) {t : Sty} (x : Temp t) (e : Expr t) (l : IR.Label) (j : Nat) : Prop where
  site : ∃ b, f.block l = some b ∧ b.body[j]? = some (.op (.set x e))
  nf : t.isFlt = false
  ops : ∀ y ∈ exprVars e, y.1.isFlt = false
  noSlot : noSlot e = true

/-- The definition at position `j` of block `l'` strictly precedes the
point before position `i` of block `l`: earlier in the same block, or
in another block that dominates `l`. (At an unreachable `l`,
dominance is vacuous; `Holds` asks `l` reachable, and `Eqn` the
definition's site.) -/
def Scope (f : Func) (l' : IR.Label) (j : Nat) (l : IR.Label) (i : Nat) : Prop :=
  (l' = l ∧ j < i) ∨ (l' ≠ l ∧ Dominates f l' l)

/-- **The equations in scope hold** at the point before position `i` of
block `l`, reachable, with context `X` and temporaries `ρ`. -/
def Holds (f : Func) (X : Ctx) (ρ : Temps) (l : IR.Label) (i : Nat) : Prop :=
  Reachable f l ∧ ∀ (t : Sty) (x : Temp t) (e : Expr t) (l' : IR.Label) (j : Nat),
    Eqn f x e l' j → Scope f l' j l i → e.eval X ρ = some (ρ ⟨t, x⟩)

theorem Eqn.defAt {f : Func} {t : Sty} {x : Temp t} {e : Expr t} {l : IR.Label} {j : Nat} (h : Eqn f x e l j) :
    DefAt f ⟨t, x⟩ l (some j) := by
  obtain ⟨b, hb, hj⟩ := h.site
  exact ⟨b, hb, _, hj, by simp [Inst.defs, instrDef]⟩

theorem Eqn.useAt {f : Func} {t : Sty} {x : Temp t} {e : Expr t} {l : IR.Label} {j : Nat} (h : Eqn f x e l j)
    {y : ATemp} (hy : y ∈ exprVars e) : UseAt f y l j := by
  obtain ⟨b, hb, hj⟩ := h.site
  exact ⟨b, hb, .inl ⟨_, hj, by simpa [Inst.uses, instrUses] using hy⟩⟩

/-- The block of a definition in scope at a point of a reachable block
is reachable. -/
theorem Scope.reachable {f : Func} {l' l : IR.Label} {j i : Nat} (hr : Reachable f l) (h : Scope f l' j l i) :
    Reachable f l' := by
  rcases h with ⟨rfl, _⟩ | ⟨_, hd⟩
  · exact hr
  · exact reachable_of_dom hr hd

/-- In SSA form of the non-floating temporaries, a temporary defined at
position `i` of reachable block `l` is no operand of an equation in
scope there. -/
theorem not_operand {f : Func} (hs : SsaIntF f) {l : IR.Label} {i : Nat} (hr : Reachable f l) {y : ATemp}
    (hy : y.1.isFlt = false) (hd : DefAt f y l (some i)) {t : Sty} {x : Temp t} {e : Expr t} {l' : IR.Label}
    {j : Nat} (he : Eqn f x e l' j) (hsc : Scope f l' j l i) (hu : y ∈ exprVars e) : False := by
  rcases hs.dom y l' j l (some i) hy (hsc.reachable hr) (he.useAt hu) hd with ⟨rfl, hb⟩ | ⟨hne, hdom⟩
  · have h1 : i < j := hb
    rcases hsc with ⟨_, hji⟩ | ⟨hne', _⟩
    · omega
    · exact hne' rfl
  · rcases hsc with ⟨e', _⟩ | ⟨_, hdom'⟩
    · exact hne e'.symm
    · exact hne (dom_antisymm hr hdom' hdom).symm

/-! ### The steps -/

/-- Every equation in scope at an earlier position of a block is in
scope at a later one, so the later position's `Holds` gives the
earlier's. -/
theorem Holds.mono {f : Func} {X : Ctx} {ρ : Temps} {l : IR.Label} {i i' : Nat} (hi : i ≤ i')
    (h : Holds f X ρ l i') : Holds f X ρ l i :=
  ⟨h.1, fun t x e l' j he hsc => h.2 t x e l' j he (hsc.imp (fun ⟨a, b⟩ => ⟨a, by omega⟩) id)⟩

/-- **An instruction keeps the equations** (other than its own, which it
establishes): `ins` at position `i` of block `l`, which changes only
its destinations' values (`hρ`), and, a `set`, gives its destination
its expression's value (`hset`), in a context with the same symbols. -/
theorem holds_step {f : Func} (hs : SsaIntF f) {X X' : Ctx} {ρ ρ' : Temps} {l : IR.Label} {i : Nat}
    {b : Block} {ins : Inst} (hb : f.block l = some b) (hi : b.body[i]? = some ins) (hH : Holds f X ρ l i)
    (hX : X.sym = X'.sym) (hρ : ∀ y, y ∉ ins.defs → ρ' y = ρ y)
    (hset : ∀ (t : Sty) (z : Temp t) (e₀ : Expr t), ins = .op (.set z e₀) → e₀.eval X ρ = some (ρ' ⟨t, z⟩)) :
    Holds f X' ρ' l (i + 1) := by
  refine ⟨hH.1, fun t x e l' j he hsc => ?_⟩
  have hdefs : ∀ y ∈ ins.defs, DefAt f y l (some i) := fun y hy => ⟨b, hb, ins, hi, hy⟩
  -- The operands keep their values.
  have hops : ∀ (hsc' : Scope f l' j l i ∨ (l' = l ∧ j = i)), ∀ y ∈ exprVars e, ρ' y = ρ y := by
    intro hsc' y hy
    refine hρ y fun hyd => ?_
    have hyf := he.ops y hy
    rcases hsc' with hsc' | ⟨rfl, rfl⟩
    · exact not_operand hs hH.1 hyf (hdefs y hyd) he hsc' hy
    · rcases hs.dom y l' j l' (some j) hyf hH.1 (he.useAt hy) (hdefs y hyd) with ⟨_, hb'⟩ | ⟨hne, _⟩
      · exact absurd (hb' : j < j) (Nat.lt_irrefl _)
      · exact hne rfl
  have heval : ∀ (hsc' : Scope f l' j l i ∨ (l' = l ∧ j = i)), e.eval X' ρ' = e.eval X ρ := fun hsc' => by
    rw [← eval_noSlot hX ρ' e he.noSlot]
    exact eval_congr X e (hops hsc')
  by_cases hj : l' = l ∧ j = i
  · -- The instruction is the equation's own.
    obtain ⟨rfl, rfl⟩ := hj
    obtain ⟨b', hb', hj'⟩ := he.site
    rw [hb] at hb'; cases hb'
    rw [hi] at hj'; cases hj'
    rw [heval (.inr ⟨rfl, rfl⟩)]
    exact hset t x e rfl
  · have hsc' : Scope f l' j l i := by
      rcases hsc with ⟨rfl, hji⟩ | h
      · exact .inl ⟨rfl, by have : j ≠ i := fun e => hj ⟨rfl, e⟩; omega⟩
      · exact .inr h
    rw [heval (.inl hsc'), hH.2 t x e l' j he hsc']
    congr 1
    refine (hρ _ fun hxd => hj ?_).symm
    obtain ⟨h1, h2⟩ := hs.oneDef _ l (some i) l' (some j) he.nf (hdefs _ hxd) he.defAt
    exact ⟨h1.symm, (Option.some.inj h2).symm⟩

/-- **No equation is in scope at a function's entry.** -/
theorem holds_entry (f : Func) (X : Ctx) (ρ : Temps) : Holds f X ρ f.entry 0 := by
  refine ⟨⟨_, .refl⟩, fun t x e l' j _ hsc => ?_⟩
  rcases hsc with ⟨_, hj⟩ | ⟨hne, hd⟩
  · exact absurd hj (Nat.not_lt_zero _)
  · have := hd _ .refl
    rw [List.mem_singleton] at this
    exact absurd this hne

/-- **An edge keeps the equations**: from the end of block `p`, along an
edge of its terminator to `blk`, whose parameters take new values. -/
theorem holds_edge {f : Func} (hs : SsaIntF f) {X : Ctx} {ρ : Temps} {p : IR.Label} {b : Block}
    (hb : f.block p = some b) {e : Edge} (he : e ∈ b.term.edges) {blk : Block} (hblk : f.block e.target = some blk)
    (hH : Holds f X ρ p b.body.length) (vs : List C.Val) :
    Holds f X (ρ.setAll (blk.params.zip vs)) e.target 0 := by
  have hsucc : Succ f p e.target := ⟨b, hb, e, he, rfl⟩
  obtain ⟨ls, hp⟩ := hH.1
  have hrt : Reachable f e.target := ⟨_, .step hp hsucc⟩
  refine ⟨hrt, fun t x ex l' j hq hsc => ?_⟩
  rcases hsc with ⟨_, hj⟩ | ⟨hne, hd⟩
  · exact absurd hj (Nat.not_lt_zero _)
  -- In scope at the end of `p`.
  have hsc' : Scope f l' j p b.body.length := by
    by_cases hl : l' = p
    · subst hl
      obtain ⟨b', hb', hj⟩ := hq.site
      rw [hb] at hb'; cases hb'
      exact .inl ⟨rfl, (List.getElem?_eq_some_iff.mp hj).1⟩
    · exact .inr ⟨hl, dom_succ hsucc hd hne⟩
  have hpar : ∀ y, y ∈ blk.params → DefAt f y e.target none := fun y hy => ⟨blk, hblk, .inl hy⟩
  have hkeep : ∀ y, y.1.isFlt = false → (y ∈ exprVars ex ∨ y = ⟨t, x⟩) →
      ρ.setAll (blk.params.zip vs) y = ρ y := by
    intro y hyf hy
    refine setAll_not_mem fun hm => ?_
    have hyp : y ∈ blk.params := by
      obtain ⟨⟨y', v⟩, hm', rfl⟩ := List.mem_map.mp hm
      exact (List.of_mem_zip hm').1
    rcases hy with hy | rfl
    · rcases hs.dom y l' j e.target none hyf (hsc'.reachable ⟨_, hp⟩) (hq.useAt hy) (hpar y hyp) with
        ⟨e', _⟩ | ⟨_, hd'⟩
      · exact hne e'.symm
      · exact hne (dom_antisymm hrt hd hd')
    · exact hne (hs.oneDef _ e.target none l' (some j) hyf (hpar _ hyp) hq.defAt).1.symm
  rw [eval_congr X ex fun y hy => hkeep y (hq.ops y hy) (.inl hy), hH.2 t x ex l' j hq hsc',
    hkeep _ hq.nf (.inr rfl)]

/-! ### The instruction rules' destinations -/

/-- An instruction other than a call or a volatile access changes only
its destination. -/
theorem instrStep_frame {X : Ctx} {ρ ρ' : Temps} {i : IR.Instr} {m m' : C.Mem} (h : InstrStep X ρ i m ρ' m') :
    ∀ y, y ∉ (Inst.op i).defs → ρ' y = ρ y := by
  intro y hy
  cases h <;> simp_all [Inst.defs, instrDef, Temps.set]

/-- A volatile access changes only its destination. -/
theorem volInstrStep_frame {X : Ctx} {ρ ρ' : Temps} {i : IR.Instr} {m m' : C.Mem} {ev : C.Event}
    (h : VolInstrStep X ρ i m ev ρ' m') : ∀ y, y ∉ (Inst.op i).defs → ρ' y = ρ y := by
  intro y hy
  cases h <;> simp_all [Inst.defs, instrDef, Temps.set]

/-- An atomic access that hits a volatile bit keeps every temporary
outside the instruction's definitions. -/
theorem atomVolInstrStep_frame {X : Ctx} {ρ ρ' : Temps} {i : IR.Instr} {m m' : C.Mem} {ev : C.Event}
    (h : AtomVolInstrStep X ρ i m ev ρ' m') : ∀ y, y ∉ (Inst.op i).defs → ρ' y = ρ y := by
  intro y hy
  cases h <;> simp_all [Inst.defs, instrDef, Temps.set]

/-- A `set` gives its destination its expression's value. -/
theorem instrStep_set {X : Ctx} {ρ ρ' : Temps} {i : IR.Instr} {m m' : C.Mem} (h : InstrStep X ρ i m ρ' m') :
    ∀ (t : Sty) (z : Temp t) (e₀ : Expr t), Inst.op i = .op (.set z e₀) → e₀.eval X ρ = some (ρ' ⟨t, z⟩) := by
  intro t z e₀ he
  cases he
  cases h with
  | set hv => simp only [Temps.set]; exact hv

/-- A volatile access is no `set`. -/
theorem vol_not_set {i : IR.Instr} (hv : isVol i = true) :
    ∀ (t : Sty) (z : Temp t) (e₀ : Expr t), Inst.op i ≠ .op (.set z e₀) := by
  intro t z e₀ he; cases he; cases hv

/-! ### The invariant -/

theorem drop_eq_cons {α : Type} : ∀ {l : List α} {n : Nat} {x : α} {r : List α}, l.drop n = x :: r →
    l[n]? = some x ∧ l.drop (n + 1) = r
  | [], _, _, _, h => by simp at h
  | a :: l, 0, x, r, h => by simp only [List.drop_zero, List.cons.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | a :: l, n + 1, x, r, h => by
    simp only [List.drop_succ_cons] at h
    simpa using drop_eq_cons h

theorem length_le_of_drop_nil {α : Type} {l : List α} {n : Nat} (h : l.drop n = []) : l.length ≤ n :=
  List.drop_eq_nil_iff.mp h

theorem funcIn_mem {gs : List Cfg.Unit} {u : Nat} {sym : String} {fn : Func} (h : funcIn gs u sym = some fn) :
    ∃ g ∈ gs, fn ∈ g.funcs := by
  unfold funcIn at h
  split at h
  · next g hg => exact ⟨g, List.mem_of_getElem? hg, List.mem_of_find?_eq_some h⟩
  · cases h

theorem length_recordEv : ∀ (stk : List Frame) (ev : C.Event), (recordEv stk ev).length = stk.length
  | [], _ => rfl
  | .pending .. :: _, _ => rfl
  | .internal .. :: stk, ev => by simp [recordEv, length_recordEv stk ev]

/-! ### Points of an execution

A point is a block label and a position in its body (`Pt`). Along an
execution, `adv` gives the points of the new state's activations from
the old state's (`Track`): the running activation's first, then each
suspended caller's, innermost first, at its call; a terminal state has
none. The point of an
activation is the execution's, not the state's: two executions can
reach one state with different points. -/

/-- A point: a block label and a position in its body. -/
abbrev Pt := IR.Label × Nat

/-- **The points after a step** from `s`, with points `pts`, to `s'`: the
next position after an instruction or a returned call; the edge's
target, at 0, after a jump or the taken branch edge; a callee's entry,
at 0, pushed in front of its caller's point (kept at its call) after an
internal call or a callback; the caller's point dropped into its pending
frame after an external call, and the returning activation's dropped
after a return out; none in a terminal state (undefined behaviour, the
environment's breach, termination, a trap), which has no activations. -/
def adv (gs : List Cfg.Unit) : State → List Pt → State → List Pt
  | _, _, .wrong | _, _, .envWrong | _, _, .halted | _, _, .trapped | _, _, .refused => []
  | .run (_ :: _) _ _ stk _, (l, i) :: ps, .run _ _ a' stk' _ =>
    if stk'.length = stk.length then (l, i + 1) :: ps else (a'.fn.entry, 0) :: (l, i) :: ps
  | .run [] (.jump e) _ _ _, _ :: ps, .run _ _ _ _ _ => (e.target, 0) :: ps
  | .run [] (.branch c t f) a _ m, _ :: ps, .run _ _ _ _ _ =>
    match (instrSem.eval (a.ctx gs) a.temps c).bind (C.truth m) with
    | some b => ((if b then t else f).target, 0) :: ps
    | none => ps
  | .run [] (.ret _ _) _ _ _, _ :: (l, i) :: ps, .run _ _ _ _ _ => (l, i + 1) :: ps
  | .run [] (.ret _ _) _ _ _, _ :: ps, .wait _ _ => ps
  | .wait stk _, pts, .run _ _ a' stk' _ =>
    if stk'.length = stk.length then (a'.fn.entry, 0) :: pts
    else match pts with
      | (l, i) :: ps => (l, i + 1) :: ps
      | [] => []
  | _, pts, _ => pts

/-- **An execution's points**: `Track gs E m₀ c pts` when `c` is
reached from `(.wait [] m₀, [])` along an execution whose points, by
`adv` at each step, are `pts` at `c`. -/
inductive Track (gs : List Cfg.Unit) (E : C.EnvSpec) (m₀ : C.Mem) : State × List C.Event → List Pt → Prop
  | start : Track gs E m₀ (.wait [] m₀, []) []
  | step {c c' : State × List C.Event} {pts : List Pt} {ev : Option C.Event} :
      Track gs E m₀ c pts → (lts gs E).step c ev c' → Track gs E m₀ c' (adv gs c.1 pts c'.1)

/-- Every execution has its points. -/
theorem track_of_star {gs : List Cfg.Unit} {E : C.EnvSpec} {m₀ : C.Mem} {c c' : State × List C.Event}
    {tr : List C.Event} (h : Sem.Star (lts gs E) c tr c') {pts : List Pt} (ht : Track gs E m₀ c pts) :
    ∃ pts', Track gs E m₀ c' pts' := by
  induction h generalizing pts with
  | refl => exact ⟨pts, ht⟩
  | step hs _ ih => exact ih (.step ht hs)

/-! ### The invariant -/

/-- An activation of `a.fn` running `body` then `term` at point `p`:
in SSA form of its non-floating temporaries, at position `p.2` (at most
the length of block `p.1`'s whole body) of block `p.1`, where the
equations in scope hold. -/
def ActAt (gs : List Cfg.Unit) (a : Act) (body : List Inst) (term : Term) (p : Pt) : Prop :=
  SsaIntF a.fn ∧ ∃ b, a.fn.block p.1 = some b ∧ p.2 ≤ b.body.length ∧ body = b.body.drop p.2 ∧ term = b.term ∧
    Holds a.fn (a.ctx gs) a.temps p.1 p.2

/-- A suspended caller at point `p`: at a call with destination `dst`,
at position `p.2` of block `p.1`, its rest of the block `body` then
`term`, where the equations in scope before the call hold; or at a call
returning in memory (`Inst.callMem`, no destination in the frame), an
activation at the call before it, with the result object's address
written to the call's temporary. -/
def CallerAt (gs : List Cfg.Unit) (dst : Option ATemp) (body : List Inst) (term : Term) (a : Act) (p : Pt) : Prop :=
  (SsaIntF a.fn ∧ ∃ b f sig args, a.fn.block p.1 = some b ∧ b.body[p.2]? = some (.op (.call dst f sig args)) ∧
    body = b.body.drop (p.2 + 1) ∧ term = b.term ∧ Holds a.fn (a.ctx gs) a.temps p.1 p.2) ∨
  (dst = none ∧ ∃ a₀ x f sig n al args bt, ActAt gs a₀ (.callMem x f sig n al args :: body) term p ∧
    a = a₀.withRes x bt)

def FrameAt (gs : List Cfg.Unit) : Frame → Pt → Prop
  | .internal dst body term a, p => CallerAt gs dst body term a p
  | .pending _ _ _ _ dst body term a, p => CallerAt gs dst body term a p

/-- Each suspended frame at its point, innermost first. -/
inductive FramesAt (gs : List Cfg.Unit) : List Frame → List Pt → Prop
  | nil : FramesAt gs [] []
  | cons {fr : Frame} {p : Pt} {stk : List Frame} {ps : List Pt} : FrameAt gs fr p → FramesAt gs stk ps →
      FramesAt gs (fr :: stk) (p :: ps)

/-- **The invariant** of a state with points `pts`: the running
activation, then each suspended caller, at its point; no point in a
terminal state. -/
def At (gs : List Cfg.Unit) : State → List Pt → Prop
  | .run body term a stk _, p :: ps => ActAt gs a body term p ∧ FramesAt gs stk ps
  | .run _ _ _ _ _, [] => False
  | .wait stk _, ps => FramesAt gs stk ps
  | _, ps => ps = []

theorem framesAt_recordEv {gs : List Cfg.Unit} : ∀ {stk : List Frame} {ps : List Pt} (ev : C.Event),
    FramesAt gs stk ps → FramesAt gs (recordEv stk ev) ps
  | [], _, _, h => by cases h; exact .nil
  | .pending .. :: _, _ :: _, _, .cons h₁ h₂ => .cons h₁ h₂
  | .internal .. :: _, _ :: _, ev, .cons h₁ h₂ => .cons h₁ (framesAt_recordEv ev h₂)

/-- A started activation is at its entry, where no equation is in scope. -/
theorem actAt_start {gs : List Cfg.Unit} (hgs : ∀ g ∈ gs, SsaInt g) {u : Nat} {sym : String} {fn : Func}
    (hf : funcIn gs u sym = some fn) {eb : Block} (heb : fn.block fn.entry = some eb) (σ : SlotId → Option C.BlockId)
    (bs : List C.BlockId) (va : Option C.VaFrame) {vs : List C.Val} :
    ActAt gs { Act.start u fn σ bs vs with va } eb.body eb.term (fn.entry, 0) := by
  obtain ⟨g, hg, hfn⟩ := funcIn_mem hf
  exact ⟨hgs g hg fn hfn, eb, heb, Nat.zero_le _, rfl, rfl, holds_entry _ _ _⟩

/-- An activation after an instruction at its point. -/
theorem actAt_next {gs : List Cfg.Unit} {a a' : Act} {ins : Inst} {body : List Inst} {term : Term} {l : IR.Label}
    {i : Nat} (h : ActAt gs a (ins :: body) term (l, i)) (hfn : a'.fn = a.fn) (hX : (a.ctx gs).sym = (a'.ctx gs).sym)
    (hρ : ∀ y, y ∉ ins.defs → a'.temps y = a.temps y)
    (hset : ∀ (t : Sty) (z : Temp t) (e₀ : Expr t), ins = .op (.set z e₀) →
      e₀.eval (a.ctx gs) a.temps = some (a'.temps ⟨t, z⟩)) :
    ActAt gs a' body term (l, i + 1) := by
  obtain ⟨hs, b, hb, -, hbody, hterm, hH⟩ := h
  obtain ⟨hi, hrest⟩ := drop_eq_cons hbody.symm
  have hlt : i < b.body.length := (List.getElem?_eq_some_iff.mp hi).1
  unfold ActAt; rw [hfn]
  exact ⟨hs, b, hb, hlt, hrest.symm, hterm, holds_step hs hb hi hH hX hρ hset⟩

/-- An activation at a call, suspended. -/
theorem callerAt_of {gs : List Cfg.Unit} {a : Act} {dst : Option ATemp} {f : Callee} {sig : Sig} {args : List AExpr}
    {body : List Inst} {term : Term} {p : Pt} (h : ActAt gs a (.op (.call dst f sig args) :: body) term p) :
    CallerAt gs dst body term a p := by
  obtain ⟨hs, b, hb, -, hbody, hterm, hH⟩ := h
  obtain ⟨hi, hrest⟩ := drop_eq_cons hbody.symm
  exact .inl ⟨hs, b, f, sig, args, hb, hi, hrest.symm, hterm, hH⟩

/-- The caller after its call returns `v` into `dst`. -/
theorem actAt_ret {gs : List Cfg.Unit} {dst : Option ATemp} {body : List Inst} {term : Term} {a : Act} (v : C.Val)
    {l : IR.Label} {i : Nat} (h : CallerAt gs dst body term a (l, i)) : ActAt gs (a.setDst dst v) body term (l, i + 1) := by
  rcases h with h | ⟨rfl, a₀, x, f, sig, n, al, args, bt, ha, rfl⟩
  rotate_left
  · refine actAt_next ha rfl rfl (fun y hy => ?_) (fun _ _ _ he => by cases he)
    simp only [Inst.defs, List.mem_singleton] at hy
    simp [Act.setDst, Act.withRes, Temps.set, hy]
  obtain ⟨hs, b, f, sig, args, hb, hi, hbody, hterm, hH⟩ := h
  have hfn : (a.setDst dst v).fn = a.fn := by cases dst <;> rfl
  have hX : (a.ctx gs).sym = ((a.setDst dst v).ctx gs).sym := by cases dst <;> rfl
  have hlt : i < b.body.length := (List.getElem?_eq_some_iff.mp hi).1
  unfold ActAt; rw [hfn]
  refine ⟨hs, b, hb, hlt, hbody, hterm, holds_step hs hb hi hH hX ?_ ?_⟩
  · intro y hy
    cases dst with
    | none => rfl
    | some x =>
      simp only [Inst.defs, instrDef, Option.toList_some, List.mem_singleton] at hy
      simp [Act.setDst, Temps.set, hy]
  · intro t z e₀ he; cases he

/-- An activation at the end of its block, taking an edge of its
terminator, at the edge's target. -/
theorem actAt_take {gs : List Cfg.Unit} {a a' : Act} {term : Term} {e : Edge} {blk : Block} {p : Pt}
    (h : ActAt gs a [] term p) (he : e ∈ term.edges) (ht : Take instrSem gs a e blk a') :
    ActAt gs a' blk.body blk.term (e.target, 0) := by
  obtain ⟨hs, b, hb, -, hbody, rfl, hH⟩ := h
  obtain ⟨hblk, vs, -, -, rfl⟩ := ht
  exact ⟨hs, blk, hblk, Nat.zero_le _, rfl, rfl,
    holds_edge hs hb he hblk (hH.mono (length_le_of_drop_nil hbody.symm)) vs⟩

theorem run_pts {gs : List Cfg.Unit} {body : List Inst} {term : Term} {a : Act} {stk : List Frame} {m : C.Mem}
    {pts : List Pt} (h : At gs (.run body term a stk m) pts) : ∃ l i ps, pts = (l, i) :: ps := by
  cases pts with
  | nil => exact h.elim
  | cons p ps => exact ⟨p.1, p.2, ps, rfl⟩

/-- **The invariant is kept by every step**, at the points `adv` gives,
in units in SSA form of their non-floating temporaries. -/
theorem at_step {gs : List Cfg.Unit} (hgs : ∀ g ∈ gs, SsaInt g) {E : C.EnvSpec} {log : List C.Event}
    {s s' : State} {pts : List Pt} {ev : Option C.Event} (hi : At gs s pts) (h : Step instrSem gs E log s ev s') :
    At gs s' (adv gs s pts s') := by
  cases h with
  | op _ _ hx =>
    obtain ⟨l, i, ps, rfl⟩ := run_pts hi
    obtain ⟨ha, hstk⟩ := hi
    simp only [adv, ite_true]
    exact ⟨actAt_next ha rfl rfl (instrStep_frame hx) (instrStep_set hx), hstk⟩
  | vol hv _ hx =>
    obtain ⟨l, i, ps, rfl⟩ := run_pts hi
    obtain ⟨ha, hstk⟩ := hi
    simp only [adv, length_recordEv, ite_true]
    exact ⟨actAt_next ha rfl rfl (volInstrStep_frame hx) (fun t z e₀ he => absurd he (vol_not_set hv t z e₀)),
      framesAt_recordEv _ hstk⟩
  | atomVol hat _ hx =>
    obtain ⟨l, i, ps, rfl⟩ := run_pts hi
    obtain ⟨ha, hstk⟩ := hi
    simp only [adv, length_recordEv, ite_true]
    exact ⟨actAt_next ha rfl rfl (atomVolInstrStep_frame hx) (fun t z e₀ he => by cases he; cases hat),
      framesAt_recordEv _ hstk⟩
  | call hc =>
    obtain ⟨l, i, ps, rfl⟩ := run_pts hi
    obtain ⟨ha, hstk⟩ := hi
    cases hc with
    | internal _ _ _ _ _ _ hf _ _ _ _ heb =>
      simp only [adv, List.length_cons, Nat.succ_ne_self, ite_false]
      exact ⟨actAt_start hgs hf heb _ _ _, .cons (callerAt_of ha) hstk⟩
    | external => exact FramesAt.cons (callerAt_of ha) hstk
    | placeRefused => simp only [adv, At]
  | callMem hc =>
    obtain ⟨l, i, ps, rfl⟩ := run_pts hi
    obtain ⟨ha, hstk⟩ := hi
    cases hc with
    | internal _ _ _ _ _ _ hf _ _ _ _ _ _ heb =>
      simp only [adv, List.length_cons, Nat.succ_ne_self, ite_false]
      exact ⟨actAt_start hgs hf heb _ _ none, .cons (.inr ⟨rfl, _, _, _, _, _, _, _, _, ha, rfl⟩) hstk⟩
    | external => exact FramesAt.cons (.inr ⟨rfl, _, _, _, _, _, _, _, _, ha, rfl⟩) hstk
    | placeRefused => simp only [adv, At]
    | placeMemRefused => simp only [adv, At]
  | endFull =>
    obtain ⟨l, i, ps, rfl⟩ := run_pts hi
    obtain ⟨ha, hstk⟩ := hi
    simp only [adv, ite_true]
    exact ⟨actAt_next ha rfl rfl (fun _ _ => rfl) (fun _ _ _ he => by cases he), hstk⟩
  | alloc _ =>
    obtain ⟨l, i, ps, rfl⟩ := run_pts hi
    obtain ⟨ha, hstk⟩ := hi
    simp only [adv, ite_true]
    exact ⟨actAt_next ha rfl rfl (fun _ _ => rfl) (fun _ _ _ he => by cases he), hstk⟩
  | free =>
    obtain ⟨l, i, ps, rfl⟩ := run_pts hi
    obtain ⟨ha, hstk⟩ := hi
    simp only [adv, ite_true]
    exact ⟨actAt_next ha rfl rfl (fun _ _ => rfl) (fun _ _ _ he => by cases he), hstk⟩
  | dynAlloc =>
    obtain ⟨l, i, ps, rfl⟩ := run_pts hi
    obtain ⟨ha, hstk⟩ := hi
    simp only [adv, ite_true]
    exact ⟨actAt_next ha rfl rfl (fun _ _ => rfl) (fun _ _ _ he => by cases he), hstk⟩
  | alloca =>
    obtain ⟨l, i, ps, rfl⟩ := run_pts hi
    obtain ⟨ha, hstk⟩ := hi
    simp only [adv, ite_true]
    refine ⟨actAt_next ha rfl rfl (fun y hy => ?_) (fun _ _ _ he => by cases he), hstk⟩
    simp only [Inst.defs, List.mem_singleton] at hy
    simp [Temps.set, hy]
  | jump ht =>
    obtain ⟨l, i, ps, rfl⟩ := run_pts hi
    obtain ⟨ha, hstk⟩ := hi
    exact ⟨actAt_take ha (by simp [Term.edges]) ht, hstk⟩
  | branch hv hb ht =>
    obtain ⟨l, i, ps, rfl⟩ := run_pts hi
    obtain ⟨ha, hstk⟩ := hi
    have hv' : instrSem.eval _ _ _ = _ := hv
    simp only [adv, hv', Option.bind_some, hb]
    refine ⟨actAt_take ha ?_ ht, hstk⟩
    split <;> simp [Term.edges]
  | retInternal =>
    obtain ⟨l, i, ps, rfl⟩ := run_pts hi
    obtain ⟨_, hstk⟩ := hi
    cases hstk with
    | cons hq hrest =>
      rename_i q ps'
      obtain ⟨l', i'⟩ := q
      exact ⟨actAt_ret _ hq, hrest⟩
  | retOut =>
    obtain ⟨l, i, ps, rfl⟩ := run_pts hi
    obtain ⟨_, hstk⟩ := hi
    simp only [adv]
    exact framesAt_recordEv _ hstk
  | extRet =>
    cases hi with
    | cons hq hrest =>
      rename_i q ps
      obtain ⟨l, i⟩ := q
      simp only [adv, List.length_cons, ite_false, Nat.ne_of_lt (Nat.lt_succ_self _)]
      exact ⟨actAt_ret _ hq, hrest⟩
  | callIn _ ht _ _ _ heb =>
    obtain ⟨_, _, _, _, _, _, _, hf⟩ := ht
    simp only [adv, length_recordEv, ite_true]
    exact ⟨actAt_start hgs hf.2.1 heb _ _ none, framesAt_recordEv _ hi⟩
  | envIdle => exact hi
  | envStep =>
    cases hi with
    | cons hq hrest => exact FramesAt.cons hq hrest
  | _ => simp only [adv, At]

/-- **An execution's points carry the invariant.** -/
theorem track_at {gs : List Cfg.Unit} (hgs : ∀ g ∈ gs, SsaInt g) {E : C.EnvSpec} {m₀ : C.Mem}
    {c : State × List C.Event} {pts : List Pt} (h : Track gs E m₀ c pts) : At gs c.1 pts := by
  induction h with
  | start => exact FramesAt.nil
  | step _ hs ih => exact at_step hgs ih hs.1

/-- **The SSA value lemma** (docs/design/OPT.md, sections 2.3 and 3.3,
M2). In units in SSA form of their non-floating temporaries
(`Cfg.SsaInt`), along an execution from `(.wait [] m₀, [])` (`Track`)
whose state runs an activation `a` at point `(l, i)`: `l` is a reachable
block of `a.fn`, `i` at most its body's length, the state's
instructions and terminator are that block's from position `i`, and every
equation `x := e` of the function (`Eqn`: a non-floating destination,
every temporary `e` reads non-floating, no slot address) whose
definition strictly precedes the point (`Scope`) holds there: `e`,
evaluated in the activation's context and temporaries, is `x`'s value. -/
theorem ssa_value_at {gs : List Cfg.Unit} (hgs : ∀ g ∈ gs, SsaInt g) {E : C.EnvSpec} {m₀ : C.Mem}
    {body : List Inst} {term : Term} {a : Act} {stk : List Frame} {m : C.Mem} {log : List C.Event}
    {l : IR.Label} {i : Nat} {ps : List Pt} (h : Track gs E m₀ (.run body term a stk m, log) ((l, i) :: ps)) :
    ∃ b, a.fn.block l = some b ∧ i ≤ b.body.length ∧ body = b.body.drop i ∧ term = b.term ∧ Reachable a.fn l ∧
      ∀ (t : Sty) (x : Temp t) (e : Expr t) (l' : IR.Label) (j : Nat), Eqn a.fn x e l' j → Scope a.fn l' j l i →
        e.eval (a.ctx gs) a.temps = some (a.temps ⟨t, x⟩) := by
  obtain ⟨⟨_, b, hb, hle, hbody, hterm, hH⟩, -⟩ := track_at hgs h
  exact ⟨b, hb, hle, hbody, hterm, hH.1, hH.2⟩

/-- The value lemma at some point of every reachable running state
(`ssa_value_at`, at the point of an execution reaching it). -/
theorem ssa_value {gs : List Cfg.Unit} (hgs : ∀ g ∈ gs, SsaInt g) {E : C.EnvSpec} {m₀ : C.Mem}
    {tr : List C.Event} {body : List Inst} {term : Term} {a : Act} {stk : List Frame} {m : C.Mem}
    {log : List C.Event} (h : Sem.Star (lts gs E) (.wait [] m₀, []) tr (.run body term a stk m, log)) :
    ∃ l i b, a.fn.block l = some b ∧ i ≤ b.body.length ∧ body = b.body.drop i ∧ term = b.term ∧ Reachable a.fn l ∧
      ∀ (t : Sty) (x : Temp t) (e : Expr t) (l' : IR.Label) (j : Nat), Eqn a.fn x e l' j → Scope a.fn l' j l i →
        e.eval (a.ctx gs) a.temps = some (a.temps ⟨t, x⟩) := by
  obtain ⟨pts, ht⟩ := track_of_star h .start
  obtain ⟨l, i, ps, rfl⟩ := run_pts (track_at hgs ht)
  exact ⟨l, i, ssa_value_at hgs ht⟩

end VerifiedCC.Proof.Ssa
