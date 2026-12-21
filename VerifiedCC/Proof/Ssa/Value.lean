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
whose operands are non-floating temporaries, and with no slot address,
`noSlot`) holds at every point of an activation of the function that
the definition strictly precedes (`Scope`: earlier in the same block,
or in another block that dominates the point's): `e`, evaluated there,
gives `x`'s value (`ssa_value`).

The proof is an invariant of `Cfg.lts`'s reachable states (`ValInv`): every
running activation and every suspended caller is at a point of its
function where every equation in scope holds (`Holds`). An instruction
keeps it (`holds_step`): its destination is no in-scope equation's
destination (one definition site) and no operand of one (dominance, and
dominance between distinct reachable blocks is antisymmetric,
`dom_antisymm`); an edge keeps it (`holds_edge`): the target's
parameters are likewise neither; an entry has no equation in scope
(`holds_entry`). A slot address is excluded because a dynamic slot's
instance changes during an activation (`Step.dynAlloc`), the floating
temporaries because construction does not rename them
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
non-floating destination, non-floating operands and no slot address
(the SSA value lemma's hypotheses, docs/design/OPT.md, section 5, M2). -/
structure Eqn (f : Func) {t : Sty} (x : Temp t) (e : Expr t) (l : IR.Label) (j : Nat) : Prop where
  site : ∃ b, f.block l = some b ∧ b.body[j]? = some (.op (.set x e))
  nf : t.isFlt = false
  ops : ∀ y ∈ exprVars e, y.1.isFlt = false
  noSlot : noSlot e = true

/-- The definition at position `j` of block `l'` strictly precedes the
point before position `i` of block `l`: earlier in the same block, or
in another block that dominates `l`. -/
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

/-- The block of a point in scope is reachable. -/
theorem Scope.reachable {f : Func} {l' l : IR.Label} {j i : Nat} (hr : Reachable f l) (h : Scope f l' j l i) :
    Reachable f l' := by
  rcases h with ⟨rfl, _⟩ | ⟨_, hd⟩
  · exact hr
  · exact reachable_of_dom hr hd

/-- A temporary defined at position `i` of reachable block `l` is no
operand of an equation in scope there. -/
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

/-- Equations in scope at a later position are in scope at an earlier
one but for the definition between them. -/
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
  have hpar : ∀ y, y ∈ blk.params → DefAt f y e.target none := fun y hy => ⟨blk, hblk, hy⟩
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

/-- An activation of `a.fn` running `body` then `term`: at a point of a
block of its function, in SSA form of its non-floating temporaries,
where the equations in scope hold. -/
def ActOk (gs : List Cfg.Unit) (a : Act) (body : List Inst) (term : Term) : Prop :=
  SsaIntF a.fn ∧ ∃ l i b, a.fn.block l = some b ∧ body = b.body.drop i ∧ term = b.term ∧
    Holds a.fn (a.ctx gs) a.temps l i

/-- A suspended caller, at a call with destination `dst` (its rest of the
block `body` then `term`), where the equations in scope before the call
hold. -/
def CallerOk (gs : List Cfg.Unit) (dst : Option ATemp) (body : List Inst) (term : Term) (a : Act) : Prop :=
  SsaIntF a.fn ∧ ∃ l i b f sig args, a.fn.block l = some b ∧ b.body[i]? = some (.op (.call dst f sig args)) ∧
    body = b.body.drop (i + 1) ∧ term = b.term ∧ Holds a.fn (a.ctx gs) a.temps l i

def FrameOk (gs : List Cfg.Unit) : Frame → Prop
  | .internal dst body term a => CallerOk gs dst body term a
  | .pending _ _ _ _ dst body term a => CallerOk gs dst body term a

/-- **The invariant** of the reachable states. -/
def ValInv (gs : List Cfg.Unit) : State → Prop
  | .run body term a stk _ => ActOk gs a body term ∧ ∀ fr ∈ stk, FrameOk gs fr
  | .wait stk _ => ∀ fr ∈ stk, FrameOk gs fr
  | _ => True

theorem framesOk_recordEv {gs : List Cfg.Unit} : ∀ {stk : List Frame} (ev : C.Event), (∀ fr ∈ stk, FrameOk gs fr) →
    ∀ fr ∈ recordEv stk ev, FrameOk gs fr
  | [], _, _ => by simp [recordEv]
  | .pending f args hist rt dst body term a :: stk, ev, h => by
    simp only [recordEv, List.mem_cons, forall_eq_or_imp] at h ⊢
    exact ⟨h.1, h.2⟩
  | .internal dst body term a :: stk, ev, h => by
    simp only [recordEv, List.mem_cons, forall_eq_or_imp] at h ⊢
    exact ⟨h.1, framesOk_recordEv ev h.2⟩

theorem funcIn_mem {gs : List Cfg.Unit} {u : Nat} {sym : String} {fn : Func} (h : funcIn gs u sym = some fn) :
    ∃ g ∈ gs, fn ∈ g.funcs := by
  unfold funcIn at h
  split at h
  · next g hg => exact ⟨g, List.mem_of_getElem? hg, List.mem_of_find?_eq_some h⟩
  · cases h

/-- A started activation is at its entry, where no equation is in scope. -/
theorem actOk_start {gs : List Cfg.Unit} (hgs : ∀ g ∈ gs, SsaInt g) {u : Nat} {sym : String} {fn : Func}
    (hf : funcIn gs u sym = some fn) {eb : Block} (heb : fn.block fn.entry = some eb) (σ : SlotId → Option C.BlockId)
    (bs : List C.BlockId) : ActOk gs (Act.start u fn σ bs) eb.body eb.term := by
  obtain ⟨g, hg, hfn⟩ := funcIn_mem hf
  exact ⟨hgs g hg fn hfn, fn.entry, 0, eb, heb, rfl, rfl, holds_entry _ _ _⟩

/-- An activation after an instruction at its point. -/
theorem actOk_next {gs : List Cfg.Unit} {a a' : Act} {ins : Inst} {body : List Inst} {term : Term}
    (h : ActOk gs a (ins :: body) term) (hfn : a'.fn = a.fn) (hX : (a.ctx gs).sym = (a'.ctx gs).sym)
    (hρ : ∀ y, y ∉ ins.defs → a'.temps y = a.temps y)
    (hset : ∀ (t : Sty) (z : Temp t) (e₀ : Expr t), ins = .op (.set z e₀) →
      e₀.eval (a.ctx gs) a.temps = some (a'.temps ⟨t, z⟩)) :
    ActOk gs a' body term := by
  obtain ⟨hs, l, i, b, hb, hbody, hterm, hH⟩ := h
  obtain ⟨hi, hrest⟩ := drop_eq_cons hbody.symm
  unfold ActOk; rw [hfn]
  exact ⟨hs, l, i + 1, b, hb, hrest.symm, hterm, holds_step hs hb hi hH hX hρ hset⟩

/-- The caller after its call returns `v` into `dst`. -/
theorem actOk_ret {gs : List Cfg.Unit} {dst : Option ATemp} {body : List Inst} {term : Term} {a : Act} (v : C.Val)
    (h : CallerOk gs dst body term a) : ActOk gs (a.setDst dst v) body term := by
  obtain ⟨hs, l, i, b, f, sig, args, hb, hi, hbody, hterm, hH⟩ := h
  have hfn : (a.setDst dst v).fn = a.fn := by cases dst <;> rfl
  have hX : (a.ctx gs).sym = ((a.setDst dst v).ctx gs).sym := by cases dst <;> rfl
  unfold ActOk; rw [hfn]
  refine ⟨hs, l, i + 1, b, hb, hbody, hterm, holds_step hs hb hi hH hX ?_ ?_⟩
  · intro y hy
    cases dst with
    | none => rfl
    | some x =>
      simp only [Inst.defs, instrDef, Option.toList_some, List.mem_singleton] at hy
      simp [Act.setDst, Temps.set, hy]
  · intro t z e₀ he; cases he

/-- An activation at the end of its block, taking an edge of its
terminator. -/
theorem actOk_take {gs : List Cfg.Unit} {a a' : Act} {term : Term} {e : Edge} {blk : Block}
    (h : ActOk gs a [] term) (he : e ∈ term.edges) (ht : Take instrSem gs a e blk a') :
    ActOk gs a' blk.body blk.term := by
  obtain ⟨hs, l, i, b, hb, hbody, rfl, hH⟩ := h
  obtain ⟨hblk, vs, -, -, rfl⟩ := ht
  exact ⟨hs, e.target, 0, blk, hblk, rfl, rfl,
    holds_edge hs hb he hblk (hH.mono (length_le_of_drop_nil hbody.symm)) vs⟩

/-- **The invariant is kept by every step** of units in SSA form of their
non-floating temporaries. -/
theorem valInv_step {gs : List Cfg.Unit} (hgs : ∀ g ∈ gs, SsaInt g) {E : C.EnvSpec} {log : List C.Event}
    {s s' : State} {ev : Option C.Event} (hi : ValInv gs s) (h : Step instrSem gs E log s ev s') : ValInv gs s' := by
  cases h with
  | op _ _ hx =>
    obtain ⟨ha, hstk⟩ := hi
    exact ⟨actOk_next ha rfl rfl (instrStep_frame hx) (instrStep_set hx), hstk⟩
  | opUB => trivial
  | vol hv _ hx =>
    obtain ⟨ha, hstk⟩ := hi
    exact ⟨actOk_next ha rfl rfl (volInstrStep_frame hx) (fun t z e₀ he => absurd he (vol_not_set hv t z e₀)),
      framesOk_recordEv _ hstk⟩
  | volUB => trivial
  | call hc =>
    obtain ⟨ha, hstk⟩ := hi
    obtain ⟨hs, l, i, b, hb, hbody, hterm, hH⟩ := ha
    obtain ⟨hi', hrest⟩ := drop_eq_cons hbody.symm
    have hco : CallerOk gs _ _ _ _ := ⟨hs, l, i, b, _, _, _, hb, hi', hrest.symm, hterm, hH⟩
    cases hc with
    | internal _ _ _ _ _ _ hf _ _ _ heb =>
      refine ⟨actOk_start hgs hf heb _ _, ?_⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hco, hstk⟩
    | external =>
      simp only [ValInv, List.mem_cons, forall_eq_or_imp]
      exact ⟨hco, hstk⟩
  | callUB => trivial
  | alloc _ =>
    obtain ⟨ha, hstk⟩ := hi
    exact ⟨actOk_next ha rfl rfl (fun _ _ => rfl) (fun _ _ _ he => by cases he), hstk⟩
  | allocUB => trivial
  | free =>
    obtain ⟨ha, hstk⟩ := hi
    exact ⟨actOk_next ha rfl rfl (fun _ _ => rfl) (fun _ _ _ he => by cases he), hstk⟩
  | dynAlloc =>
    obtain ⟨ha, hstk⟩ := hi
    exact ⟨actOk_next ha rfl rfl (fun _ _ => rfl) (fun _ _ _ he => by cases he), hstk⟩
  | dynAllocUB => trivial
  | alloca =>
    obtain ⟨ha, hstk⟩ := hi
    refine ⟨actOk_next ha rfl rfl (fun y hy => ?_) (fun _ _ _ he => by cases he), hstk⟩
    simp only [Inst.defs, List.mem_singleton] at hy
    simp [Temps.set, hy]
  | allocaUB => trivial
  | jump ht =>
    obtain ⟨ha, hstk⟩ := hi
    exact ⟨actOk_take ha (by simp [Term.edges]) ht, hstk⟩
  | branch _ _ ht =>
    obtain ⟨ha, hstk⟩ := hi
    refine ⟨actOk_take ha ?_ ht, hstk⟩
    split <;> simp [Term.edges]
  | branchUB => trivial
  | edgeUB => trivial
  | branchEdgeUB => trivial
  | retInternal =>
    obtain ⟨_, hstk⟩ := hi
    simp only [List.mem_cons, forall_eq_or_imp] at hstk
    exact ⟨actOk_ret _ hstk.1, hstk.2⟩
  | retIndetUB => trivial
  | retOut =>
    obtain ⟨_, hstk⟩ := hi
    exact framesOk_recordEv _ hstk
  | retOutUB => trivial
  | retUB => trivial
  | trap => trivial
  | extRet =>
    simp only [ValInv, List.mem_cons, forall_eq_or_imp] at hi
    exact ⟨actOk_ret _ hi.1, hi.2⟩
  | callIn _ ht _ _ _ heb =>
    obtain ⟨_, _, _, _, _, _, _, hf⟩ := ht
    exact ⟨actOk_start hgs hf.2 heb _ _, framesOk_recordEv _ hi⟩
  | callInUB => trivial
  | exit => trivial
  | abort => trivial
  | envIdle => exact hi
  | envStep =>
    simp only [ValInv, List.mem_cons, forall_eq_or_imp] at hi ⊢
    exact hi
  | envBad => trivial

/-- The invariant holds of every state reachable from a waiting one. -/
theorem valInv_star {gs : List Cfg.Unit} (hgs : ∀ g ∈ gs, SsaInt g) {E : C.EnvSpec} {c c' : State × List C.Event}
    {tr : List C.Event} (h : Sem.Star (lts gs E) c tr c') (hi : ValInv gs c.1) : ValInv gs c'.1 := by
  induction h with
  | refl => exact hi
  | step hs _ ih => exact ih (valInv_step hgs hi hs.1)

/-- **The SSA value lemma** (docs/design/OPT.md, sections 2.3 and 5, M2).
In units in SSA form of their non-floating temporaries (`Cfg.SsaInt`),
in every state reachable from the start `(.wait [] m₀, [])` that runs an
activation `a`, the activation is at the point before position `i` of a
reachable block `l` of its function, and every equation `x := e` of the
function (`Eqn`: non-floating destination and operands, no slot
address) whose definition strictly precedes that point (`Scope`) holds
there: `e`, evaluated in the activation's context and temporaries, is
`x`'s value. -/
theorem ssa_value {gs : List Cfg.Unit} (hgs : ∀ g ∈ gs, SsaInt g) {E : C.EnvSpec} {m₀ : C.Mem}
    {tr : List C.Event} {body : List Inst} {term : Term} {a : Act} {stk : List Frame} {m : C.Mem}
    {log : List C.Event} (h : Sem.Star (lts gs E) (.wait [] m₀, []) tr (.run body term a stk m, log)) :
    ∃ l i b, a.fn.block l = some b ∧ body = b.body.drop i ∧ term = b.term ∧ Reachable a.fn l ∧
      ∀ (t : Sty) (x : Temp t) (e : Expr t) (l' : IR.Label) (j : Nat), Eqn a.fn x e l' j → Scope a.fn l' j l i →
        e.eval (a.ctx gs) a.temps = some (a.temps ⟨t, x⟩) := by
  obtain ⟨⟨_, l, i, b, hb, hbody, hterm, hH⟩, -⟩ := valInv_star hgs h (by simp [ValInv])
  exact ⟨l, i, b, hb, hbody, hterm, hH.1, hH.2⟩

end VerifiedCC.Proof.Ssa
