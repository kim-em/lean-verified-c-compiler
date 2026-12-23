/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.Live

/-!
# SSA form of `Cfg`, and a checker

docs/design/SSA.md, section 2. `Cfg.Ssa f` is stated in terms of the
function's paths: `f` is well formed (edge arity and types), every
temporary has at most one definition site (a parameter of one block, the
function's temp entry parameter, bound at the entry when the activation
starts, or the destination of one instruction), and every use in a block reachable
from the entry is dominated by its temporary's definition site, if it has
one: a definition earlier in the same block (a parameter, and the temp
entry parameter, is before every instruction), or a definition in another block that every path from the
entry to the use's block passes (`Dominates`). The use site of an edge
argument is the end of its source block. A temporary with no definition
site is defined at the entry, with the indeterminate value.

`Ssa.check` decides it, and `Ssa.check_sound` proves the check sound. It
computes the blocks reachable from the entry by a depth-first search,
and the dominator sets from the definition: `d` dominates `b` if `b` is
`d` or is not reachable from the entry without passing `d` (one search
per reachable label; Cooper and Torczon, *Engineering a Compiler*,
chapter 9, and Appel, chapter 19, state the same sets as the greatest
solution of `Dom(entry) = {entry}`, `Dom(b) = {b} ∪ ⋂ Dom(p)`). The
soundness proof reads neither computation (`checkWith_sound`): the check
verifies that the reachable set contains the entry and is closed under
the edges, and that the dominator sets satisfy `Dom(entry) ⊆ {entry}` and
`Dom(b) ⊆ {b} ∪ Dom(p)` for every edge from a reachable `p` to `b`. By
induction on a path from the entry, every label in `Dom(b)` is then on
every path to `b`. The search terminates on its own measure (the labels
not yet reached), with no fuel.
-/

namespace VerifiedCC.IR.Cfg

/-! ### The invariant -/

/-- `l'` is a successor of `l` in `f`. -/
def Succ (f : Func) (l l' : Label) : Prop := ∃ b, f.block l = some b ∧ ∃ e ∈ b.term.edges, e.target = l'

/-- A path of `f` from `l₀` to `l` along the terminators' edges, visiting
the labels `ls` (latest first, both ends included). -/
inductive Path (f : Func) (l₀ : Label) : List Label → Label → Prop
  | refl : Path f l₀ [l₀] l₀
  | step {ls : List Label} {l l' : Label} : Path f l₀ ls l → Succ f l l' → Path f l₀ (l' :: ls) l'

/-- `l` is reachable from the entry. -/
def Reachable (f : Func) (l : Label) : Prop := ∃ ls, Path f f.entry ls l

/-- `d` dominates `l`: every path from the entry to `l` passes `d`. -/
def Dominates (f : Func) (d l : Label) : Prop := ∀ ls, Path f f.entry ls l → d ∈ ls

/-- A definition site of `x`: a parameter of block `l` (`none`), or the
function's temp entry parameter (`Func.resParam`), bound when the
activation starts, at the entry block (`none`); or the destination of
the instruction at position `i` of its body (`some i`). -/
def DefAt (f : Func) (x : ATemp) (l : Label) : Option Nat → Prop
  | none => ∃ b, f.block l = some b ∧ (x ∈ b.params ∨ (l = f.entry ∧ f.resParam = some x))
  | some i => ∃ b, f.block l = some b ∧ ∃ ins, b.body[i]? = some ins ∧ x ∈ ins.defs

/-- A use of `x` at position `i` of block `l`: by the instruction there,
or, at the body's length, by the terminator (its operands and its
edges' arguments, read before the transfer). -/
def UseAt (f : Func) (x : ATemp) (l : Label) (i : Nat) : Prop :=
  ∃ b, f.block l = some b ∧ ((∃ ins, b.body[i]? = some ins ∧ x ∈ ins.uses) ∨ (i = b.body.length ∧ x ∈ b.term.uses))

/-- A definition at `pos` comes before position `i` of its block. -/
def Before : Option Nat → Nat → Prop
  | none, _ => True
  | some j, i => j < i

/-- **SSA form** (docs/design/SSA.md, section 2). -/
structure Ssa (f : Func) : Prop where
  ok : FuncOk f
  /-- One definition site per temporary, and distinct block parameters. -/
  params : ∀ l b, f.block l = some b → b.params.Nodup
  oneDef : ∀ x l pos l' pos', DefAt f x l pos → DefAt f x l' pos' → l = l' ∧ pos = pos'
  /-- A definition dominates every reachable use. -/
  dom : ∀ x l i l' pos, Reachable f l → UseAt f x l i → DefAt f x l' pos →
    (l' = l ∧ Before pos i) ∨ (l' ≠ l ∧ Dominates f l' l)

/-- A unit in SSA form: every function is. -/
def Unit.Ssa (g : Unit) : Prop := ∀ f ∈ g.funcs, Cfg.Ssa f

/-- **SSA form of the non-floating temporaries** (docs/design/OPT.md,
section 2.3; M2): `Ssa`'s conditions, with at most one definition site,
which dominates every reachable use if it exists, asked of the
temporaries of non-floating type only. SSA
construction renames only those (docs/design/SSA.md, section 3.4), so
its output has this form, for an input with `Cfg.Ok` and distinct block
parameters, whatever its floating temporaries do
(`Proof.Ssa.construct_ssaInt`); every middle-end pass keeps it
(`Opt.Pass.Correct.keepsSsa`, of an input with `Opt.Pre`). -/
structure SsaIntF (f : Func) : Prop where
  ok : FuncOk f
  params : ∀ l b, f.block l = some b → b.params.Nodup
  oneDef : ∀ x l pos l' pos', x.1.isFlt = false → DefAt f x l pos → DefAt f x l' pos' → l = l' ∧ pos = pos'
  dom : ∀ x l i l' pos, x.1.isFlt = false → Reachable f l → UseAt f x l i → DefAt f x l' pos →
    (l' = l ∧ Before pos i) ∨ (l' ≠ l ∧ Dominates f l' l)

/-- A unit in SSA form of its non-floating temporaries: every function
is. -/
def SsaInt (g : Unit) : Prop := ∀ f ∈ g.funcs, SsaIntF f

/-- SSA form gives SSA form of the non-floating temporaries. -/
theorem Ssa.int {f : Func} (h : Cfg.Ssa f) : SsaIntF f :=
  ⟨h.ok, h.params, fun x l pos l' pos' _ => h.oneDef x l pos l' pos', fun x l i l' pos _ => h.dom x l i l' pos⟩

theorem Unit.Ssa.int {g : Unit} (h : g.Ssa) : SsaInt g := fun f hf => (h f hf).int

namespace Ssa

/-! ### The checker -/

/-- The labels of the blocks of `f`. -/
def labels (f : Func) : List Label := f.blocks.map (·.1)

/-- The targets of block `l`'s edges. -/
def succs (f : Func) (l : Label) : List Label :=
  ((f.block l).map fun b => b.term.edges.map (·.target)).getD []

/-- `succs`, through an index of the blocks. -/
def succsIn (ix : Std.HashMap Label Block) (l : Label) : List Label :=
  ((ix[l]?).map fun b => b.term.edges.map (·.target)).getD []

theorem succsIn_index (f : Func) (l : Label) : succsIn f.index l = succs f l := by
  simp only [succsIn, succs, Func.index_get]

/-- Depth-first search along `sc` from the stack `st`, over the labels of
`all` (those of `labels`), skipping the labels of `vis`; the labels
reached are added to `acc`. Each label is pushed once per edge into it
and expanded once. Terminates because each expansion marks one more of
`labels`, and every other step shortens the stack. -/
def dfsGo (all : Std.HashSet Label) (labels : List Label) (hall : ∀ l, all.contains l = true → l ∈ labels)
    (sc : Label → List Label) (vis : Std.HashSet Label) (st acc : List Label) : List Label :=
  match st with
  | [] => acc
  | l :: st =>
    if _h : all.contains l = true ∧ vis.contains l = false then
      dfsGo all labels hall sc (vis.insert l) (sc l ++ st) (l :: acc)
    else dfsGo all labels hall sc vis st acc
termination_by ((labels.filter fun x => !vis.contains x).length, st.length)
decreasing_by
  · refine Prod.Lex.left _ _ (Live.length_filter_lt_of (fun x _ hx => ?_) (hall l _h.1) ?_ ?_)
    · simp only [Std.HashSet.contains_insert, Bool.not_or, Bool.and_eq_true] at hx
      exact hx.2
    · simpa using _h.2
    · simp [Std.HashSet.contains_insert]
  · exact Prod.Lex.right _ (by simp)

/-- The labels of `f` as a hash set. -/
def labelSet (f : Func) : Std.HashSet Label := .ofList (labels f)

theorem labelSet_mem (f : Func) : ∀ l, (labelSet f).contains l = true → l ∈ labels f := fun l h => by
  simpa [labelSet, Std.HashSet.contains_ofList] using h

/-- The labels reachable from the entry without passing `d` (`all` the
label set, built once by the caller). A search visits only the labels it
reaches. -/
def reachAvoid (f : Func) (all : Std.HashSet Label) (hall : ∀ l, all.contains l = true → l ∈ labels f)
    (sc : Label → List Label) (d : Option Label) : List Label :=
  let vis : Std.HashSet Label := match d with | some d => ({} : Std.HashSet Label).insert d | none => {}
  dfsGo all (labels f) hall sc vis [f.entry] []

/-- The blocks reachable from the entry, in storage order. -/
def reach (f : Func) : List Label :=
  let R : Std.HashSet Label := .ofList (reachAvoid f (labelSet f) (labelSet_mem f) (succsIn f.index) none)
  (labels f).filter R.contains

/-- The dominator sets of the labels of `r` (reachable): `d` dominates
`b` if `b` is `d` or is not reachable without passing `d`. Each search's
reachable set is used for its contribution and then dropped, so memory
stays linear in the result. -/
def doms (f : Func) (r : List Label) : Std.HashMap Label (List Label) :=
  let sc := succsIn f.index
  let all := labelSet f
  let D0 : Std.HashMap Label (List Label) := r.foldl (fun m b => m.insert b [b]) {}
  r.foldl (fun m d =>
    let R : Std.HashSet Label := .ofList (reachAvoid f all (labelSet_mem f) sc (some d))
    r.foldl (fun m b => if b != d && !R.contains b then m.insert b (d :: m.getD b []) else m) m) D0

/-- The temp entry parameter's site, at block `l` if it is the entry. -/
def entrySites (f : Func) (l : Label) : List (ATemp × Label × Option Nat) :=
  if l = f.entry then f.resParam.toList.map fun x => (x, l, none) else []

theorem mem_entrySites {f : Func} {l : Label} {s : ATemp × Label × Option Nat} :
    s ∈ entrySites f l ↔ ∃ x, l = f.entry ∧ f.resParam = some x ∧ s = (x, l, none) := by
  unfold entrySites
  split
  · rename_i h
    cases hr : f.resParam
    · simp
    · simp [h]
  · rename_i h; simp [h]

/-- Every definition site of `f`, with its temporary. -/
def defSites (f : Func) : List (ATemp × Label × Option Nat) :=
  f.blocks.flatMap fun lb =>
    lb.2.params.map (fun x => (x, lb.1, none)) ++ entrySites f lb.1 ++
      lb.2.body.zipIdx.flatMap fun (ins, i) => ins.defs.map fun x => (x, lb.1, some i)

/-- The first definition site of each temporary. -/
def defMap (f : Func) : Std.HashMap ATemp (Label × Option Nat) :=
  (defSites f).foldr (fun s m => m.insert s.1 s.2) {}

def beforeB : Option Nat → Nat → Bool
  | none, _ => true
  | some j, i => decide (j < i)

/-- A use of `x` at position `i` of block `l` is dominated by its
definition site in `dm`, if it has one (`inD l d`: `d` is in the
dominator set of `l`). -/
def useOk (dm : Std.HashMap ATemp (Label × Option Nat)) (inD : Label → Label → Bool) (l : Label) (i : Nat)
    (x : ATemp) : Bool :=
  match dm[x]? with
  | none => true
  | some (l', pos) => (l' == l && beforeB pos i) || (l' != l && inD l l')

/-- The facts the checker verifies, for any successor function `sc`,
reachable set `r` (with a membership test `inR`, exact for `r`),
dominator sets `D` (with a membership test `inD`, which need only be
sound for `D`) and definition map `dm`: the soundness proof reads only
these. -/
def checkWith (f : Func) (sc : Label → List Label) (r : List Label) (inR : Label → Bool)
    (D : Label → List Label) (inD : Label → Label → Bool) (dm : Std.HashMap ATemp (Label × Option Nat)) :
    Bool :=
  checkFunc f && nodupB {} ((defSites f).map (·.1)) &&
    inR f.entry && r.all (fun l => (sc l).all inR) &&
    (D f.entry).all (· == f.entry) &&
    r.all (fun p => (sc p).all fun b => (D b).all fun d => d == b || inD p d) &&
    f.blocks.all fun lb => !inR lb.1 ||
      (lb.2.body.zipIdx.all fun (ins, i) => ins.uses.all (useOk dm inD lb.1 i)) &&
        lb.2.term.uses.all (useOk dm inD lb.1 lb.2.body.length)

/-- **The SSA checker.** The linear checks (`checkFunc`, one definition
per temporary) run first, so a malformed function is refused before the
dominators are computed. -/
def check (f : Func) : Bool :=
  checkFunc f && nodupB {} ((defSites f).map (·.1)) &&
    let r := reach f
    let D := doms f r
    let DS : Std.HashMap Label (Std.HashSet Label) := D.map fun _ ds => .ofList ds
    let RS : Std.HashSet Label := .ofList r
    checkWith f (succsIn f.index) r RS.contains (fun l => D.getD l []) (fun p d => (DS.getD p {}).contains d)
      (defMap f)

/-- Decide SSA form of a unit. -/
def checkUnit (g : Unit) : Bool := g.funcs.all check

/-! ### Soundness -/

section
variable {f : Func}

theorem mem_succs {l l' : Label} (h : Succ f l l') : l' ∈ succs f l := by
  obtain ⟨b, hb, e, he, rfl⟩ := h
  simp only [succs, hb, Option.map_some, Option.getD_some]
  exact List.mem_map_of_mem he

theorem reach_path {r : List Label} (he : f.entry ∈ r) (hc : ∀ l ∈ r, ∀ l' ∈ succs f l, l' ∈ r) :
    ∀ {ls l}, Path f f.entry ls l → l ∈ r ∧ ∀ x ∈ ls, x ∈ r := by
  intro ls l h
  induction h with
  | refl => exact ⟨he, by simp [he]⟩
  | step _ hs ih =>
    have := hc _ ih.1 _ (mem_succs hs)
    exact ⟨this, by simpa [this] using ih.2⟩

theorem dom_path {r : List Label} {D : Label → List Label} (he : f.entry ∈ r)
    (hc : ∀ l ∈ r, ∀ l' ∈ succs f l, l' ∈ r) (hde : ∀ d ∈ D f.entry, d = f.entry)
    (hdp : ∀ p ∈ r, ∀ b ∈ succs f p, ∀ d ∈ D b, d = b ∨ d ∈ D p) :
    ∀ {ls l}, Path f f.entry ls l → ∀ d ∈ D l, d ∈ ls := by
  intro ls l h
  induction h with
  | refl => intro d hd; rw [hde d hd]; exact List.mem_singleton_self _
  | @step ls l l' hp hs ih =>
    intro d hd
    rcases hdp l (reach_path he hc hp).1 l' (mem_succs hs) d hd with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih d h)

theorem lookup_foldr {β : Type} : ∀ (L : List (ATemp × β)) (x : ATemp),
    (L.foldr (fun s m => m.insert s.1 s.2) ({} : Std.HashMap ATemp β))[x]? = L.lookup x
  | [], _ => by simp
  | (y, v) :: L, x => by
    rw [List.foldr_cons, Std.HashMap.getElem?_insert, lookup_foldr L x]
    by_cases h : y = x
    · subst h; simp [List.lookup]
    · have : (y == x) = false := by simpa using h
      have h' : (x == y) = false := by simpa using Ne.symm h
      simp only [this, Bool.false_eq_true, ↓reduceIte, List.lookup, h']

theorem mem_of_lookup {β : Type} : ∀ {L : List (ATemp × β)} {x : ATemp} {v : β}, L.lookup x = some v → (x, v) ∈ L
  | [], _, _, h => by simp at h
  | (y, w) :: L, x, v, h => by
    by_cases e : x = y
    · subst e; simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h; subst h; exact List.mem_cons_self
    · have : (x == y) = false := by simpa using e
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem lookup_isSome {β : Type} : ∀ {L : List (ATemp × β)} {x : ATemp} {v : β}, (x, v) ∈ L → (L.lookup x).isSome
  | [], _, _, h => by cases h
  | (y, w) :: L, x, v, h => by
    by_cases e : x = y
    · subst e; simp [List.lookup]
    · have : (x == y) = false := by simpa using e
      simp only [List.lookup, this]
      rcases List.mem_cons.1 h with h | h
      · simp only [Prod.mk.injEq] at h; exact absurd h.1 e
      · exact lookup_isSome h

theorem mem_defSites {x : ATemp} {l : Label} {pos : Option Nat} (h : DefAt f x l pos) : (x, l, pos) ∈ defSites f := by
  simp only [defSites, List.mem_flatMap, List.mem_append, List.mem_map]
  cases pos with
  | none =>
    obtain ⟨b, hb, hx | ⟨rfl, hx⟩⟩ := h
    · exact ⟨(l, b), Func.block_mem hb, .inl (.inl ⟨x, hx, rfl⟩)⟩
    · exact ⟨(f.entry, b), Func.block_mem hb, .inl (.inr (mem_entrySites.2 ⟨x, rfl, hx, rfl⟩))⟩
  | some i =>
    obtain ⟨b, hb, ins, hi, hx⟩ := h
    exact ⟨(l, b), Func.block_mem hb, .inr ⟨(ins, i), List.mk_mem_zipIdx_iff_getElem?.2 hi, x, hx, rfl⟩⟩

theorem defAt_of_mem (hl : (f.blocks.map (·.1)).Nodup) {x : ATemp} {l : Label} {pos : Option Nat}
    (h : (x, l, pos) ∈ defSites f) : DefAt f x l pos := by
  simp only [defSites, List.mem_flatMap, List.mem_append, List.mem_map] at h
  obtain ⟨⟨l', b⟩, hb, h⟩ := h
  have hb' := Func.block_of_mem hl hb
  rcases h with (⟨y, hy, e⟩ | he) | ⟨⟨ins, i⟩, hi, y, hy, e⟩
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨b, hb', .inl hy⟩
  · obtain ⟨y, rfl, hy, e⟩ := mem_entrySites.1 he
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨b, hb', .inr ⟨rfl, hy⟩⟩
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨b, hb', ins, List.mk_mem_zipIdx_iff_getElem?.1 hi, hy⟩

theorem eq_of_nodup_fst {α β : Type} : ∀ {L : List (α × β)}, (L.map (·.1)).Nodup → ∀ {a b : α × β},
    a ∈ L → b ∈ L → a.1 = b.1 → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | c :: L, hn, a, b, ha, hb, e => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with h₁ | h₁ <;> rcases List.mem_cons.1 hb with h₂ | h₂
    · rw [h₁, h₂]
    · subst h₁; exact absurd (e ▸ List.mem_map_of_mem h₂) hn.1
    · subst h₂; exact absurd (e.symm ▸ List.mem_map_of_mem h₁) hn.1
    · exact eq_of_nodup_fst hn.2 h₁ h₂ e

theorem params_sub {l : Label} {b : Block} (hb : (l, b) ∈ f.blocks) :
    List.Sublist (b.params.map fun x => (x, l, (none : Option Nat))) (defSites f) := by
  unfold defSites
  rw [List.flatMap_def]
  exact ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans (List.sublist_flatten_of_mem (List.mem_map.2 ⟨(l, b), hb, rfl⟩))

/-- The membership test `check` uses: a hash set per dominator set. -/
theorem inD_sound (D : Std.HashMap Label (List Label)) (p d : Label)
    (h : ((D.map fun _ ds => (Std.HashSet.ofList ds : Std.HashSet Label)).getD p {}).contains d = true) :
    d ∈ D.getD p [] := by
  rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_map] at h
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases hp : D[p]? with
  | none => rw [hp] at h; simp at h
  | some ds =>
    rw [hp] at h
    simp only [Option.map_some, Option.getD_some, Std.HashSet.contains_ofList] at h
    simpa using h

/-- **The checks are sound**, whatever the reachable set and dominator
sets they are given. -/
theorem checkWith_sound {sc : Label → List Label} {r : List Label} {inR : Label → Bool}
    {D : Label → List Label} {inD : Label → Label → Bool} {dm : Std.HashMap ATemp (Label × Option Nat)}
    (hsc : ∀ l, sc l = succs f l) (hR : ∀ l, inR l = true ↔ l ∈ r)
    (hin : ∀ p d, inD p d = true → d ∈ D p)
    (hdm : ∀ x, dm[x]? = (defSites f).lookup x) (h : checkWith f sc r inR D inD dm = true) : Cfg.Ssa f := by
  simp only [checkWith, hsc, hR, nodupB_nil, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨hok, hnd⟩, he⟩, hc⟩, hde⟩, hdp⟩, huse⟩ := h
  replace hdp : ∀ p ∈ r, ∀ b ∈ succs f p, ∀ d ∈ D b, d = b ∨ d ∈ D p :=
    fun p hp b hb d hd => (hdp p hp b hb d hd).imp id (hin p d)
  have hf := (checkFunc_iff f).1 hok
  have hdef : ∀ {x l pos l' pos'}, DefAt f x l pos → DefAt f x l' pos' → l = l' ∧ pos = pos' := by
    intro x l pos l' pos' h₁ h₂
    have := eq_of_nodup_fst hnd (mem_defSites h₁) (mem_defSites h₂) rfl
    simp only [Prod.mk.injEq] at this
    exact ⟨this.2.1, this.2.2⟩
  refine ⟨hf, ?_, fun x l pos l' pos' h₁ h₂ => hdef h₁ h₂, ?_⟩
  · intro l b hb
    have := (hnd.sublist ((params_sub (Func.block_mem hb)).map (·.1)))
    simpa [List.map_map, Function.comp_def] using this
  · intro x l i l' pos hr hu hd
    obtain ⟨ls, hp⟩ := hr
    have hlr := (reach_path he hc hp).1
    obtain ⟨b, hb, hu⟩ := hu
    have hu' := huse (l, b) (Func.block_mem hb)
    rcases hu' with hn | hu'
    · rw [(hR l).2 hlr] at hn; cases hn
    have hok' : useOk dm inD l i x = true := by
      rcases hu with ⟨ins, hi, hx⟩ | ⟨rfl, hx⟩
      · exact hu'.1 (ins, i) (List.mk_mem_zipIdx_iff_getElem?.2 hi) x hx
      · exact hu'.2 x hx
    unfold useOk at hok'
    rw [hdm x] at hok'
    cases hfd : (defSites f).lookup x with
    | none =>
      have := lookup_isSome (mem_defSites hd)
      rw [hfd] at this; cases this
    | some s =>
      obtain ⟨l'', pos'⟩ := s
      have hm := mem_of_lookup hfd
      obtain ⟨rfl, rfl⟩ := hdef (defAt_of_mem hf.labels hm) hd
      rw [hfd] at hok'
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hok'
      rcases hok' with ⟨rfl, hbf⟩ | ⟨hne, hm'⟩
      · refine .inl ⟨rfl, ?_⟩
        cases pos' with
        | none => trivial
        | some j => exact (by simpa [beforeB] using hbf : j < i)
      · exact .inr ⟨hne, fun ls hp => dom_path he hc hde hdp hp _ (hin _ _ hm')⟩

/-- **The checker is sound.** -/
theorem check_sound (h : check f = true) : Cfg.Ssa f := by
  simp only [check, Bool.and_eq_true] at h
  exact checkWith_sound (succsIn_index f) (fun l => by simp [Std.HashSet.contains_ofList]) (inD_sound _)
    (lookup_foldr _) h.2

end

/-- The unit checker is sound. -/
theorem checkUnit_sound {g : Unit} (h : checkUnit g = true) : g.Ssa :=
  fun f hf => check_sound (List.all_eq_true.1 h f hf)

end Ssa

end VerifiedCC.IR.Cfg
