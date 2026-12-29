/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallAsgL
import TrackerTheorems.Logic.NoCall

/-!
# A call inside an otherwise pure expression, and `&&`/`||` over such operands

* Wrappers (`WFrame`, `Wrap`, `Wrap.plug`): the places of an operand of `&&`, `||`, `,` or
  a `?:` test, before and after its sequence point. A wrapper frame has the hole as its only
  kid, so every redex of `w.plug r` other than `r`'s own is a frame node, which has no step
  while its kid is not done (`Wrap.plug_inv`, `WFrame.red_fill`). A call returning inside
  settles the footprints of the `seqd` frames on its path (`PlugRet.seqd`), so after a call
  the wrapper is `w.settleCall` (`Wrap.plugRet_inv`).
* `OpReach`: an integer operand evaluated under any wrapper; `reach_andG`, `reach_orG`
  (C17 6.5.13p3-4, 6.5.14p3-4).
* `reach_nestG`: a one-call context `e = C[call]` (`OneCall`) under a wrapper. Its states are
  `NT H S e k`: the spine unfolded down to an innermost state `H`, the siblings `S`. Before
  the return (`reach_nestEnter`), the innermost state is the call's run (`CallRun`) or a spine
  source, and the siblings read at `m₀` in every memory of the run. After it
  (`reach_nestPost`), the innermost state is a value, the context's at that node (`NestVal`),
  and the siblings read in the return memory as at `m₀` (`NestStable`). `OpReach.nest` makes
  it an operand of `&&`/`||`; `reach_callRunG` is the call alone (`OneCall.here`).
* Over the frame (`FrB`): `reach_vcg_nestG`, `OpReach.vcg_nest`, `OpReach.vcg_pure`, and
  `reach_vcg_andG`/`reach_vcg_orG` for operands that leave no store pending.

## Limits

Operands are integer-valued only: a pointer left operand (`p && ..`) is not covered.

`OpReach` takes a wrapper with no pending store (`Wrap.PendFree`), so an operand evaluated
while a sibling's store is pending above it is not covered. Example: in `(x = 1) + (c && d)`
the store to `x` lifts past `+` and wraps the evaluation of `c && d`.

`reach_nestG` covers one-call contexts with no assignment on the spine (`AsgFree e = true`):
`x = f(..)` and `(x = f(..)) >= 0` are not covered by it (`CallAsgCmp.lean` covers
`(x = f(..)) op B` as an operand, `OpReach.asgCallCmp`).

The context's values are integers (`NestVal` has no pointer clauses; `OpReach.nest` asks the
value to be one, `hint`). In nauty 2.9.3's nauty.c, naugraph.c, nautil.c, schreier.c and
nautinv.c no internal call returning a pointer sits under `&&`, `||` or a comparison; the
pointer results compared there are the allocators' (`(p = (T*)ALLOCS(..)) == NULL` in
`DYNALLOC1`/`DYNALLOC2`/`DYNREALLOC`, 89 uses, and nauty.c:576 and :736), which are external
calls with an assignment on the spine, outside `reach_nestG` on both counts.

The conversions a context may apply to the call's value are the integer ones (`CastKind`): a
conversion to `_Bool` (`.toBool`, C17 6.3.1.2p1: `(_Bool)f()` is `1` for a result of `256`) is
not one, so `(_Bool)f()` is not covered. No nauty row named here needs it.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### Wrappers -/

/-- The sequenced operators. -/
def SeqNode : ExprNode → Prop
  | .logAnd .. | .logOr .. | .comma .. | .cond .. => True
  | _ => False

/-- **A one-hole wrapper frame with no sibling left to evaluate**: the place of an operand of
`&&`, `||`, `,` or a `?:` test, before (`kid`) and after (`seqd`) the sequence point. -/
inductive WFrame
  | andL (a b : Ast.Expr) (ty : QualType)          -- .op (.logAnd a b) ty [·]
  | orL (a b : Ast.Expr) (ty : QualType)           -- .op (.logOr a b) ty [·]
  | commaL (a b : Ast.Expr) (ty : QualType)        -- .op (.comma a b) ty [·]
  | condL (c t e : Ast.Expr) (ty : QualType)       -- .op (.cond c t e) ty [·]
  | seqd (n : ExprNode) (ty : QualType) (fp : Footprint) (hn : SeqNode n)   -- .seqd n ty fp (·), n one of the four
  | pend (st : PendStore)                          -- .pend st (·)

/-- The frame with `r` in its hole. -/
def WFrame.fill : WFrame → RExpr → RExpr
  | .andL a b ty, r => .op (.logAnd a b) ty [r]
  | .orL a b ty, r => .op (.logOr a b) ty [r]
  | .commaL a b ty, r => .op (.comma a b) ty [r]
  | .condL c t e ty, r => .op (.cond c t e) ty [r]
  | .seqd n ty fp _, r => .seqd n ty fp r
  | .pend st, r => .pend st r

/-- The frame after a call returned through it (`PlugRet.seqd`). -/
def WFrame.settleCall : WFrame → WFrame
  | .seqd n ty fp hn => .seqd n ty fp.settleCall hn
  | f => f

abbrev Wrap := List WFrame                          -- innermost first

/-- The wrapper with `r` in its hole. -/
def Wrap.plug : Wrap → RExpr → RExpr
  | [], r => r
  | f :: w, r => Wrap.plug w (f.fill r)

/-- The wrapper after a call returned through it. -/
def Wrap.settleCall (w : Wrap) : Wrap := w.map WFrame.settleCall

@[simp] theorem Wrap.plug_nil (r : RExpr) : Wrap.plug [] r = r := rfl
@[simp] theorem Wrap.plug_cons (f : WFrame) (w : Wrap) (r : RExpr) : Wrap.plug (f :: w) r = w.plug (f.fill r) := rfl

theorem Footprint.settleCall_idem (fp : Footprint) : fp.settleCall.settleCall = fp.settleCall := by
  simp [Footprint.settleCall, List.map_map, Function.comp_def]

theorem WFrame.settleCall_idem (f : WFrame) : f.settleCall.settleCall = f.settleCall := by
  cases f <;> simp [WFrame.settleCall, Footprint.settleCall_idem]

theorem Wrap.settleCall_idem (w : Wrap) : w.settleCall.settleCall = w.settleCall := by
  simp [Wrap.settleCall, List.map_map, Function.comp_def, WFrame.settleCall_idem]

@[simp] theorem Wrap.settleCall_cons (f : WFrame) (w : Wrap) :
    Wrap.settleCall (f :: w) = f.settleCall :: w.settleCall := rfl

@[simp] theorem Wrap.settleCall_nil : Wrap.settleCall [] = [] := rfl

/-- Not a pending store. -/
def NotPend (r : RExpr) : Prop := ∀ st e, r ≠ .pend st e

/-- A frame that is not a pending store. -/
def WFrame.NoPend (f : WFrame) : Prop := ∀ st, f ≠ .pend st

/-- **A wrapper with no pending store.** -/
def Wrap.PendFree (w : Wrap) : Prop := ∀ st, WFrame.pend st ∉ w

theorem Wrap.PendFree.head {f : WFrame} {w : Wrap} (h : Wrap.PendFree (f :: w)) : f.NoPend :=
  fun st he => h st (by simp [he])

theorem Wrap.PendFree.tail {f : WFrame} {w : Wrap} (h : Wrap.PendFree (f :: w)) : w.PendFree :=
  fun st hm => h st (List.mem_cons_of_mem _ hm)

theorem Wrap.PendFree.cons {f : WFrame} {w : Wrap} (hf : f.NoPend) (h : w.PendFree) : Wrap.PendFree (f :: w) := by
  intro st hm
  rcases List.mem_cons.mp hm with he | hm
  · exact hf st he.symm
  · exact h st hm

theorem Wrap.PendFree.nil : Wrap.PendFree [] := fun _ h => by cases h

theorem Wrap.PendFree.settleCall {w : Wrap} (h : w.PendFree) : w.settleCall.PendFree := by
  intro st hm
  simp only [Wrap.settleCall, List.mem_map] at hm
  obtain ⟨f, hf, he⟩ := hm
  cases f <;> simp [WFrame.settleCall] at he
  subst he; exact h _ hf

/-- A frame a pending store can lift out of (`Red.pendLiftSeqd`) or sit beside: `seqd` and `pend`. -/
def WFrame.Lifts : WFrame → Prop
  | .seqd .. | .pend _ => True
  | _ => False

/-- **`w'` is `w` with pending stores `ps` inserted**: frames `.pend st`, `st ∈ ps` (innermost
first), placed only before `w`'s first frame that is not `Lifts` (andL/orL/commaL/condL:
a store cannot cross them, `liftThrough = false`; it must fire first). -/
inductive Wrap.PendIn : Wrap → List PendStore → Wrap → Prop
  | nil (w) : Wrap.PendIn w [] w
  | pend {w ps w'} (st) : Wrap.PendIn w ps w' → Wrap.PendIn w (st :: ps) (.pend st :: w')
  | lift {w ps w'} (f) : f.Lifts → Wrap.PendIn w ps w' → Wrap.PendIn (f :: w) ps (f :: w')

/-- **Firing pending stores**, in any order (`Red.pendFire` may take any of them). The memory
step is `Red.pendFire`'s own term, `m.update st.blk (Mem.setBytes blk st.off st.bytes)`, under its
own premises (`m.blocks st.blk = some blk`, `blk.alive`; it has no other check); the lemma
`PendsFired.red` below states it as that step. -/
inductive PendsFired : List PendStore → Mem → Mem → Prop
  | nil (M) : PendsFired [] M M
  | fire {ps M M' blk} (i : Nat) (st) : ps[i]? = some st → M.blocks st.blk = some blk → blk.alive →
      PendsFired (ps.eraseIdx i) (M.update st.blk (Mem.setBytes blk st.off st.bytes)) M' →
      PendsFired ps M M'

theorem PendsFired.red {X : Ctx} {st : PendStore} {e : RExpr} {M : Mem} {blk} (hb : M.blocks st.blk = some blk)
    (ha : blk.alive) : Red X (.pend st e) M e (M.update st.blk (Mem.setBytes blk st.off st.bytes)) :=
  .pendFire hb ha

/-- Every pending store's object is alive (firing keeps this: `Mem.update` keeps `alive`). -/
def PendsLive (ps : List PendStore) (M : Mem) : Prop :=
  ∀ st ∈ ps, ∃ blk, M.blocks st.blk = some blk ∧ blk.alive

theorem WFrame.fill_done (f : WFrame) (r : RExpr) : (f.fill r).done = none := by
  cases f <;> rfl

theorem WFrame.fill_notPend {f : WFrame} (hf : f.NoPend) (r : RExpr) : NotPend (f.fill r) := by
  cases f with
  | pend st => exact absurd rfl (hf st)
  | _ => simp [WFrame.fill, NotPend]

theorem Wrap.plug_done : ∀ (w : Wrap) {r : RExpr}, r.done = none → (w.plug r).done = none
  | [], _, h => h
  | f :: w, _, _ => Wrap.plug_done w (f.fill_done _)

theorem Wrap.plug_notPend : ∀ (w : Wrap) {r : RExpr}, w.PendFree → NotPend r → NotPend (w.plug r)
  | [], _, _, h => h
  | _ :: w, _, hw, _ => Wrap.plug_notPend w hw.tail (WFrame.fill_notPend hw.head _)

theorem Wrap.plug_rmwOpen : ∀ (w : Wrap) {r : RExpr}, w.PendFree → r.rmwOpen = false → (w.plug r).rmwOpen = false
  | [], _, _, h => h
  | f :: w, r, hw, h => Wrap.plug_rmwOpen w hw.tail (by
      cases f with
      | pend st => exact absurd rfl (hw.head st)
      | _ => simp [WFrame.fill, RExpr.rmwOpen, heldRead, rmwOpenList, h])

/-! ### Positions through a wrapper -/

theorem WFrame.plug_inv {f : WFrame} {r r₀ x r' : RExpr} (h : Plug (f.fill r) r₀ x r') :
    (r₀ = f.fill r ∧ r' = x) ∨ ∃ r'', Plug r r₀ x r'' ∧ r' = f.fill r'' := by
  cases f with
  | seqd => exact plug_seqd_inv h
  | pend =>
    cases h with
    | here => exact .inl ⟨rfl, rfl⟩
    | pend hp => exact .inr ⟨_, hp, rfl⟩
  | _ => exact plug_single h

theorem WFrame.plugRet_inv {f : WFrame} {r r₀ x r' : RExpr} (h : PlugRet (f.fill r) r₀ x r') :
    (r₀ = f.fill r ∧ r' = x) ∨ ∃ r'', PlugRet r r₀ x r'' ∧ r' = f.settleCall.fill r'' := by
  cases f with
  | seqd => exact plugRet_seqd_inv h
  | pend =>
    cases h with
    | here => exact .inl ⟨rfl, rfl⟩
    | pend hp => exact .inr ⟨_, hp, rfl⟩
  | _ => exact plugRet_single_eq h

theorem WFrame.plug_lift (f : WFrame) {r r₀ x r'' : RExpr} (h : Plug r r₀ x r'') :
    Plug (f.fill r) r₀ x (f.fill r'') := by
  cases f with
  | seqd => exact .seqd h
  | pend => exact .pend h
  | _ => exact .kid (i := 0) rfl h

theorem WFrame.plugRet_lift (f : WFrame) {r r₀ x r'' : RExpr} (h : PlugRet r r₀ x r'') :
    PlugRet (f.fill r) r₀ x (f.settleCall.fill r'') := by
  cases f with
  | seqd => exact .seqd h
  | pend => exact .pend h
  | _ => exact .kid (i := 0) rfl h

theorem Wrap.plug_lift : ∀ (w : Wrap) {r r₀ x r'' : RExpr}, Plug r r₀ x r'' → Plug (w.plug r) r₀ x (w.plug r'')
  | [], _, _, _, _, h => h
  | f :: w, _, _, _, _, h => Wrap.plug_lift w (f.plug_lift h)

theorem Wrap.plugRet_lift : ∀ (w : Wrap) {r r₀ x r'' : RExpr}, PlugRet r r₀ x r'' →
    PlugRet (w.plug r) r₀ x (w.settleCall.plug r'')
  | [], _, _, _, _, h => h
  | f :: w, _, _, _, _, h => Wrap.plugRet_lift w (f.plugRet_lift h)

/-- **The positions of `w.plug r`**: a frame node over a kid that is not done, or a
position of `r`. -/
theorem Wrap.plug_inv : ∀ (w : Wrap) {r r₀ x r' : RExpr}, w.PendFree → r.done = none → NotPend r →
    Plug (w.plug r) r₀ x r' →
    (∃ (f : WFrame) (k : RExpr), f.NoPend ∧ r₀ = f.fill k ∧ k.done = none ∧ NotPend k) ∨ ∃ r'', Plug r r₀ x r'' ∧ r' = w.plug r''
  | [], _, _, _, _, _, _, _, h => .inr ⟨_, h, rfl⟩
  | f :: w, r, r₀, x, r', hw, hd, hn, h => by
    rcases Wrap.plug_inv w hw.tail (f.fill_done r) (WFrame.fill_notPend hw.head r) h with hfr | ⟨r'', hp, rfl⟩
    · exact .inl hfr
    · rcases f.plug_inv hp with ⟨rfl, rfl⟩ | ⟨r₁, hp₁, rfl⟩
      · exact .inl ⟨f, r, hw.head, rfl, hd, hn⟩
      · exact .inr ⟨r₁, hp₁, rfl⟩

theorem Wrap.plugRet_inv : ∀ (w : Wrap) {r r₀ x r' : RExpr}, w.PendFree → r.done = none → NotPend r →
    PlugRet (w.plug r) r₀ x r' →
    (∃ (f : WFrame) (k : RExpr), f.NoPend ∧ r₀ = f.fill k ∧ k.done = none ∧ NotPend k) ∨ ∃ r'', PlugRet r r₀ x r'' ∧ r' = w.settleCall.plug r''
  | [], _, _, _, _, _, _, _, h => .inr ⟨_, h, rfl⟩
  | f :: w, r, r₀, x, r', hw, hd, hn, h => by
    rcases Wrap.plugRet_inv w hw.tail (f.fill_done r) (WFrame.fill_notPend hw.head r) h with hfr | ⟨r'', hp, rfl⟩
    · exact .inl hfr
    · rcases f.plugRet_inv hp with ⟨rfl, rfl⟩ | ⟨r₁, hp₁, rfl⟩
      · exact .inl ⟨f, r, hw.head, rfl, hd, hn⟩
      · exact .inr ⟨r₁, hp₁, rfl⟩

/-- A frame node over a kid that is not done has no step. -/
theorem WFrame.red_fill {X : Ctx} {f : WFrame} {k x : RExpr} {m m' : Mem} (hf : f.NoPend) (hd : k.done = none)
    (hn : NotPend k) (h : Red X (f.fill k) m x m') : False := by
  cases f <;> (first | exact (hf _ rfl).elim | skip) <;> simp only [WFrame.fill] at h <;> cases h <;>
    first
    | (simp_all [RExpr.done]; done)
    | (rename_i hi; exact hn _ _ (List.mem_singleton.mp (List.mem_of_getElem? hi)).symm)
    | (exact hn _ _ rfl)
    | skip

/-- A frame node over a kid that is not done is inert. -/
theorem WFrame.inert_fill {L : Linked} {a : Act} {m : Mem} {f : WFrame} {k : RExpr} (hf : f.NoPend)
    (hd : k.done = none) : Inert L a m (f.fill k) := by
  have hsl : ¬ RedInSlice L.target (L.enums a.unit) (f.fill k) := by
    cases f <;> (first | exact (hf _ rfl).elim | skip) <;> simp [RedInSlice, WFrame.fill, hd]
  exact {
    notBuiltin := by cases f <;> (first | exact (hf _ rfl).elim | skip) <;> rfl
    notCall := by intros; cases f <;> (first | exact (hf _ rfl).elim | skip) <;> simp [WFrame.fill]
    notVol := by intro _ _ _ _ hv; cases f <;> (first | exact (hf _ rfl).elim | skip) <;> cases hv
    notVolRedex := by cases f <;> (first | exact (hf _ rfl).elim | skip) <;> simp [VolRedex, WFrame.fill]
    notAtomic := by intro _ _ _ _ _ h; cases f <;> (first | exact (hf _ rfl).elim | skip) <;> cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases f <;> (first | exact (hf _ rfl).elim | skip) <;> cases h
    notAtomicRedex := by cases f <;> (first | exact (hf _ rfl).elim | skip) <;> simp [AtomicRedex, AtomicNodeIn, WFrame.fill]
    notAtomicUBSome := by intro _ _ h; cases f <;> (first | exact (hf _ rfl).elim | skip) <;> cases h
    notAgg := by intro _ _ _ he; cases f <;> (first | exact (hf _ rfl).elim | skip) <;> simp [WFrame.fill] at he <;> obtain ⟨rfl, rfl, rfl⟩ := he <;> simp [AggNodeIn]
    notStmtExpr := by intros; cases f <;> (first | exact (hf _ rfl).elim | skip) <;> simp [WFrame.fill]
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases f <;> (first | exact (hf _ rfl).elim | skip) <;> cases h
    notVolRMWRedex := by cases f <;> (first | exact (hf _ rfl).elim | skip) <;> simp [VolRMWRedex, WFrame.fill]
    notUB := by
      intro hu
      cases f <;> (first | exact (hf _ rfl).elim | skip) <;> simp only [WFrame.fill] at hu hsl <;> cases hu <;>
        first
        | exact hsl ‹_›
        | (cases ‹BFRedex _ _ _›; done)
        | simp_all [accessed, NullptrRedex]
    slice := fun hs => (hsl hs).elim }

/-- No conflict is added by a wrapper: its frame nodes have one kid. -/
theorem Wrap.not_conflict (w : Wrap) {r : RExpr} (hw : w.PendFree) (hd : r.done = none) (hn : NotPend r) (h : ¬ ExprConflict r) :
    ¬ ExprConflict (w.plug r) := by
  rintro ⟨n, ty, kids, r', e', hp, hc⟩
  rcases w.plug_inv hw hd hn hp with ⟨f, k, -, he, -, -⟩ | ⟨r'', hp', -⟩
  · obtain ⟨i, j, ki, kj, hij, hi, hj, -⟩ := hc.of_unseq
    have hk : kids = [k] := by cases f <;> simp [WFrame.fill] at he <;> exact he.2.2
    subst hk
    rw [List.getElem?_eq_some_iff] at hi hj
    obtain ⟨hi, -⟩ := hi; obtain ⟨hj, -⟩ := hj
    simp at hi hj; omega
  · exact h ⟨n, ty, kids, _, _, hp', hc⟩

/-- The redexes of `w.plug r`: the frame nodes are inert. -/
theorem Wrap.redexes {L : Linked} {a : Act} {m : Mem} (w : Wrap) {r : RExpr} (hw : w.PendFree) (hd : r.done = none) (hn : NotPend r)
    (h : Redexes L a m r) : Redexes L a m (w.plug r) where
  plug r₀ x r' hp := by
    rcases w.plug_inv hw hd hn hp with ⟨f, k, hf, rfl, hk, -⟩ | ⟨r'', hp', -⟩
    · exact .inl (WFrame.inert_fill hf hk)
    · exact h.plug _ _ _ hp'
  plugRet r₀ x r' hp := by
    rcases w.plugRet_inv hw hd hn hp with ⟨f, k, hf, rfl, hk, -⟩ | ⟨r'', hp', -⟩
    · exact .inl (WFrame.inert_fill hf hk)
    · exact h.plugRet _ _ _ hp'

/-- The inert positions of `w.plug r`. -/
theorem Wrap.inert {L : Linked} {a : Act} {m : Mem} (w : Wrap) {r : RExpr} (hw : w.PendFree) (hd : r.done = none) (hn : NotPend r)
    (h : ∀ r₀ x r', Plug r r₀ x r' → Inert L a m r₀) : ∀ r₀ x r', Plug (w.plug r) r₀ x r' → Inert L a m r₀ := by
  intro r₀ x r' hp
  rcases w.plug_inv hw hd hn hp with ⟨f, k, hf, rfl, hk, -⟩ | ⟨r'', hp', -⟩
  · exact WFrame.inert_fill hf hk
  · exact h _ _ _ hp'

theorem Wrap.inertRet {L : Linked} {a : Act} {m : Mem} (w : Wrap) {r : RExpr} (hw : w.PendFree) (hd : r.done = none) (hn : NotPend r)
    (h : ∀ r₀ x r', PlugRet r r₀ x r' → Inert L a m r₀) :
    ∀ r₀ x r', PlugRet (w.plug r) r₀ x r' → Inert L a m r₀ := by
  intro r₀ x r' hp
  rcases w.plugRet_inv hw hd hn hp with ⟨f, k, hf, rfl, hk, -⟩ | ⟨r'', hp', -⟩
  · exact WFrame.inert_fill hf hk
  · exact h _ _ _ hp'

/-- A step of `w.plug r` is a step of `r`. -/
theorem Wrap.red_inv {X : Ctx} {m m' : Mem} (w : Wrap) {r r₀ x r' : RExpr} (hw : w.PendFree) (hd : r.done = none) (hn : NotPend r)
    (hp : Plug (w.plug r) r₀ x r') (hr : Red X r₀ m x m') : ∃ r'', Plug r r₀ x r'' ∧ r' = w.plug r'' := by
  rcases w.plug_inv hw hd hn hp with ⟨f, k, hf, rfl, hk, hkn⟩ | h
  · exact (WFrame.red_fill hf hk hkn hr).elim
  · exact h

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {log : List Event}

/-- **The ordinary steps of `w.plug r`**, every redex of `r` inert: those of `r`, under
the wrapper. -/
theorem reach_wsteps {w : Wrap} {r : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}
    (hw : w.PendFree) (hc : NotAsm c) (hd : r.done = none) (hn : NotPend r)
    (hin : ∀ r₀ x r', Plug r r₀ x r' → Inert L a m r₀) (hinR : ∀ r₀ x r', PlugRet r r₀ x r' → Inert L a m r₀)
    (hnc : ¬ ExprConflict r) (hex : ∃ r₀ x r' m', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ m x m')
    (hI : I (.expr (w.plug r) c k a stk m, log))
    (hk : ∀ r₀ x r' m', Plug r r₀ x r' → Red ⟨L, a⟩ r₀ m x m' →
      Reach (openLTS L E) I W Q (.expr (w.plug r') c k a stk m', log)) :
    Reach (openLTS L E) I W Q (.expr (w.plug r) c k a stk m, log) := by
  have hd' := w.plug_done hd
  have hnc' := w.not_conflict hw hd hn hnc
  obtain ⟨r₀, x, r', m', hp, hb, hr⟩ := hex
  refine reach_silent hI (step_of_red hnc' hb (w.plug_lift hp) hr)
    (fun l s hs => (step_inert (w.inert hw hd hn hin) (w.inertRet hw hd hn hinR) hnc' hd' hc hs).1) fun s hs => ?_
  obtain ⟨-, r₀, x, r', m', hp, hr, rfl⟩ := step_inert (w.inert hw hd hn hin) (w.inertRet hw hd hn hinR) hnc' hd' hc hs
  obtain ⟨r'', hp', rfl⟩ := w.red_inv hw hd hn hp hr
  exact hk _ _ _ _ hp' hr
end

/-! ### The steps of `&&` and `||` -/

section
variable {X : Ctx} {m m' : Mem} {A B : Ast.Expr} {ty : QualType} {cat : ValueCat} {l : SrcPos} {x : RExpr}

theorem red_logAnd_src (h : Red X (.src (.mk (.logAnd A B) ty cat l)) m x m') :
    x = .op (.logAnd A B) ty [.src A] ∧ m' = m := by
  cases h <;> simp_all [kidsOf, vmKids]

theorem red_logOr_src (h : Red X (.src (.mk (.logOr A B) ty cat l)) m x m') :
    x = .op (.logOr A B) ty [.src A] ∧ m' = m := by
  cases h <;> simp_all [kidsOf, vmKids]

theorem red_logAnd_val {z : Int} {fp : Footprint} (h : Red X (.op (.logAnd A B) ty [.val (.int z) fp]) m x m') :
    x = (if z != 0 then .seqd (.logAnd A B) ty fp.settle (.src B) else .val (.int 0) fp.settle) ∧ m' = m := by
  cases h with
  | logAndL ht => simp [truth] at ht; subst ht; exact ⟨rfl, rfl⟩
  | pendLift _ hi => exact absurd (List.mem_singleton.mp (List.mem_of_getElem? hi)) (by simp)
  | _ => simp_all [vmStride, storeLhs, compoundLhs]

theorem red_logOr_val {z : Int} {fp : Footprint} (h : Red X (.op (.logOr A B) ty [.val (.int z) fp]) m x m') :
    x = (if z != 0 then .val (.int 1) fp.settle else .seqd (.logOr A B) ty fp.settle (.src B)) ∧ m' = m := by
  cases h with
  | logOrL ht => simp [truth] at ht; subst ht; exact ⟨rfl, rfl⟩
  | pendLift _ hi => exact absurd (List.mem_singleton.mp (List.mem_of_getElem? hi)) (by simp)
  | _ => simp_all [vmStride, storeLhs, compoundLhs]

theorem red_logR {n : ExprNode} {fp fp' : Footprint} {y : Int} (hn : (∃ a b, n = .logAnd a b) ∨ ∃ a b, n = .logOr a b)
    (h : Red X (.seqd n ty fp (.val (.int y) fp')) m x m') :
    x = .val (.int (if y != 0 then 1 else 0)) (fp ++ fp') ∧ m' = m := by
  cases h with
  | logR _ ht => simp [truth] at ht; subst ht; exact ⟨rfl, rfl⟩
  | valR hn' => rcases hn with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases hn' with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | _ => rcases hn with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
end

section
variable {L : Linked} {a : Act} {m : Mem} {A B : Ast.Expr} {ty : QualType}

/-- A node with a step in every memory, of no other kind, is inert. -/
theorem inert_logOp {n : ExprNode} {k : RExpr} (hn : (∃ a b, n = .logAnd a b) ∨ ∃ a b, n = .logOr a b)
    (hex : ∀ m₁, ∃ r' m', Red ⟨L, a⟩ (.op n ty [k]) m₁ r' m') (hk : ∀ st r, k ≠ .pend st r) :
    Inert L a m (.op n ty [k]) := by
  rcases hn with ⟨A, B, rfl⟩ | ⟨A, B, rfl⟩ <;> exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intro _ _ _ he hagg; cases he; simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu
      all_goals first
        | exact ‹¬ ∃ _ _, _› (hex _)
        | (cases ‹BFRedex _ _ _›; done)
        | simp_all [accessed, vaAccessed]
    slice := fun _ => hex _ }

theorem inert_logSeqd {n : ExprNode} {fp : Footprint} {k : RExpr}
    (hn : (∃ a b, n = .logAnd a b) ∨ ∃ a b, n = .logOr a b)
    (hex : ∀ m₁, ∃ r' m', Red ⟨L, a⟩ (.seqd n ty fp k) m₁ r' m') :
    Inert L a m (.seqd n ty fp k) := by
  rcases hn with ⟨A, B, rfl⟩ | ⟨A, B, rfl⟩ <;> exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intros; simp_all
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu
      all_goals first
        | exact ‹¬ ∃ _ _, _› (hex _)
        | (cases ‹BFRedex _ _ _›; done)
        | simp_all [accessed, vaAccessed]
    slice := fun _ => hex _ }
end

/-! ### Operands under a wrapper -/

theorem not_exprConflict_opVal {n : ExprNode} {ty : QualType} {v : Val} {fp : Footprint} :
    ¬ ExprConflict (.op n ty [.val v fp]) := by
  rintro ⟨n', ty', kids, r', e', hp, hc⟩
  rcases plug_single hp with ⟨he, -⟩ | ⟨k', hp', -⟩
  · cases he
    obtain ⟨i, j, ki, kj, hij, hi, hj, -⟩ := hc.of_unseq
    rw [List.getElem?_eq_some_iff] at hi hj
    obtain ⟨hi, -⟩ := hi; obtain ⟨hj, -⟩ := hj
    simp at hi hj; omega
  · cases (plug_val hp').1

theorem not_exprConflict_seqdVal {n : ExprNode} {ty : QualType} {fp fp' : Footprint} {v : Val} :
    ¬ ExprConflict (.seqd n ty fp (.val v fp')) := by
  rintro ⟨n', ty', kids, r', e', hp, -⟩
  rcases plug_seqd_inv hp with ⟨he, -⟩ | ⟨k', hp', -⟩
  · cases he
  · cases (plug_val hp').1

theorem Wrap.mem_trans {w w' w'' : Wrap} (h₁ : w' = w ∨ w' = w.settleCall) (h₂ : w'' = w' ∨ w'' = w'.settleCall) :
    w'' = w ∨ w'' = w.settleCall := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr rfl
  · exact .inr w.settleCall_idem

/-! ### Pending stores under a wrapper -/

/-- No pending store targets a protected block. -/
def PendsOut (K : BlockId → Prop) (ps : List PendStore) : Prop := ∀ st ∈ ps, ¬ K st.blk

theorem Wrap.plug_append : ∀ (w₁ w₂ : Wrap) (r : RExpr), Wrap.plug (w₁ ++ w₂) r = w₂.plug (w₁.plug r)
  | [], _, _ => rfl
  | f :: w₁, w₂, r => Wrap.plug_append w₁ w₂ (f.fill r)

/-- A position of a plugged wrapper is a frame node or inside the plugged term. -/
theorem Wrap.plug_split : ∀ (V : Wrap) {r r₀ x r' : RExpr}, Plug (V.plug r) r₀ x r' →
    (∃ (V₁ : Wrap) (f : WFrame) (V₂ : Wrap), V = V₁ ++ f :: V₂ ∧ r₀ = f.fill (V₁.plug r) ∧ r' = V₂.plug x) ∨
    ∃ r'', Plug r r₀ x r'' ∧ r' = V.plug r''
  | [], _, _, _, _, h => .inr ⟨_, h, rfl⟩
  | f :: V, r, r₀, x, r', h => by
    rcases Wrap.plug_split V h with ⟨V₁, g, V₂, rfl, rfl, rfl⟩ | ⟨r'', hp, rfl⟩
    · exact .inl ⟨f :: V₁, g, V₂, rfl, rfl, rfl⟩
    · rcases f.plug_inv hp with ⟨rfl, rfl⟩ | ⟨r₁, hp₁, rfl⟩
      · exact .inl ⟨[], f, V, rfl, rfl, rfl⟩
      · exact .inr ⟨r₁, hp₁, rfl⟩

theorem Wrap.plugRet_split : ∀ (V : Wrap) {r r₀ x r' : RExpr}, PlugRet (V.plug r) r₀ x r' →
    (∃ (V₁ : Wrap) (f : WFrame) (V₂ : Wrap), V = V₁ ++ f :: V₂ ∧ r₀ = f.fill (V₁.plug r)) ∨ ∃ r'', PlugRet r r₀ x r''
  | [], _, _, _, _, h => .inr ⟨_, h⟩
  | f :: V, r, r₀, x, r', h => by
    rcases Wrap.plugRet_split V h with ⟨V₁, g, V₂, rfl, rfl⟩ | ⟨r'', hp⟩
    · exact .inl ⟨f :: V₁, g, V₂, rfl, rfl⟩
    · rcases f.plugRet_inv hp with ⟨rfl, -⟩ | ⟨r₁, hp₁, -⟩
      · exact .inl ⟨[], f, V, rfl, rfl⟩
      · exact .inr ⟨r₁, hp₁⟩

/-- No conflict in a wrapper over a value: its operator nodes have one kid. -/
theorem Wrap.not_conflict_val (V : Wrap) {v : Val} {fp : Footprint} : ¬ ExprConflict (V.plug (.val v fp)) := by
  rintro ⟨n, ty, kids, r', e', hp, hc⟩
  rcases V.plug_split hp with ⟨V₁, g, V₂, -, he, -⟩ | ⟨r'', hp', -⟩
  · cases g <;> simp only [WFrame.fill] at he <;> cases he <;>
      (obtain ⟨i, j, ki, kj, hij, hi, hj, -⟩ := hc.of_unseq
       rw [List.getElem?_eq_some_iff] at hi hj
       obtain ⟨hi, -⟩ := hi; obtain ⟨hj, -⟩ := hj
       simp at hi hj; omega)
  · cases (plug_val hp').1

/-- A frame over a pending store steps only by lifting it out, and only if the frame lets it. -/
theorem WFrame.red_fill_pend {X : Ctx} {f : WFrame} {st : PendStore} {e x : RExpr} {m m' : Mem} (hf : f.NoPend)
    (h : Red X (f.fill (.pend st e)) m x m') : f.Lifts ∧ x = .pend st (f.fill e) ∧ m' = m := by
  cases f <;> (first | exact (hf _ rfl).elim | skip) <;> simp only [WFrame.fill] at h <;> cases h <;>
    first
    | exact ⟨trivial, rfl, rfl⟩
    | (simp_all [liftThrough, RExpr.done]; done)
    | skip

/-- A measure of the pending frames: each counts the frames outside it. -/
def Wrap.pm : Wrap → Nat
  | [] => 0
  | .pend _ :: w => w.length + 1 + Wrap.pm w
  | _ :: w => Wrap.pm w

theorem Wrap.pm_fire : ∀ (V₁ : Wrap) (st : PendStore) (V₂ : Wrap), Wrap.pm (V₁ ++ V₂) < Wrap.pm (V₁ ++ .pend st :: V₂)
  | [], st, V₂ => by simp [Wrap.pm]
  | f :: V₁, st, V₂ => by
    have := Wrap.pm_fire V₁ st V₂
    cases f <;> simp [Wrap.pm] at this ⊢ <;> omega

theorem Wrap.pm_lift {g : WFrame} (hg : g.NoPend) (st : PendStore) (V₂ : Wrap) : ∀ V₁ : Wrap,
    Wrap.pm (V₁ ++ g :: .pend st :: V₂) < Wrap.pm (V₁ ++ .pend st :: g :: V₂)
  | [] => by cases g <;> first | exact absurd rfl (hg _) | (simp [Wrap.pm]; try omega)
  | f :: V₁ => by
    have := Wrap.pm_lift hg st V₂ V₁
    cases f <;> simp [Wrap.pm] at this ⊢ <;> omega

/-- Firing a pending frame of `w'` removes its store from the list. -/
theorem Wrap.PendIn.fire : ∀ (V₁ : Wrap) {w : Wrap} {ps : List PendStore} {st : PendStore} {V₂ : Wrap},
    w.PendFree → Wrap.PendIn w ps (V₁ ++ .pend st :: V₂) →
    ∃ i, ps[i]? = some st ∧ Wrap.PendIn w (ps.eraseIdx i) (V₁ ++ V₂)
  | [], w, ps, st, V₂, hw, h => by
    simp only [List.nil_append] at h ⊢
    cases h with
    | nil => exact (hw st (by simp)).elim
    | pend _ h => exact ⟨0, rfl, h⟩
    | lift _ _ _ => exact (hw st (by simp)).elim
  | g :: V₁, w, ps, st, V₂, hw, h => by
    simp only [List.cons_append] at h ⊢
    cases h with
    | nil => exact (hw st (by simp)).elim
    | pend st' h =>
      obtain ⟨i, hi, h'⟩ := Wrap.PendIn.fire V₁ hw h
      exact ⟨i + 1, by simpa using hi, by simpa using Wrap.PendIn.pend st' h'⟩
    | lift _ hf h =>
      obtain ⟨i, hi, h'⟩ := Wrap.PendIn.fire V₁ hw.tail h
      exact ⟨i, hi, .lift _ hf h'⟩

/-- Lifting a pending frame out of a frame that lets it keeps the list. -/
theorem Wrap.PendIn.liftOver {g : WFrame} (hg : g.Lifts) (hgp : g.NoPend) {st : PendStore} {V₂ : Wrap} :
    ∀ (V₁ : Wrap) {w : Wrap} {ps : List PendStore}, w.PendFree → Wrap.PendIn w ps (V₁ ++ .pend st :: g :: V₂) →
    Wrap.PendIn w ps (V₁ ++ g :: .pend st :: V₂)
  | [], w, ps, hw, h => by
    simp only [List.nil_append] at h ⊢
    cases h with
    | nil => exact (hw st (by simp)).elim
    | pend _ h =>
      cases h with
      | nil => exact .lift g hg (.pend st (.nil _))
      | pend st' _ => exact (hgp st' rfl).elim
      | lift _ _ h => exact .lift g hg (.pend st h)
    | lift _ _ _ => exact (hw st (by simp)).elim
  | f :: V₁, w, ps, hw, h => by
    simp only [List.cons_append] at h ⊢
    cases h with
    | nil => exact (hw st (by simp)).elim
    | pend st' h => exact .pend st' (Wrap.PendIn.liftOver hg hgp V₁ hw (by simpa using h))
    | lift _ hf h => exact .lift _ hf (Wrap.PendIn.liftOver hg hgp V₁ hw.tail (by simpa using h))

/-- The innermost frame that is not a pending store is the wrapper's first. -/
theorem Wrap.PendIn.head {f g : WFrame} {wr V : Wrap} {ps : List PendStore} (hg : g.NoPend)
    (h : Wrap.PendIn (f :: wr) ps (g :: V)) : g = f ∧ Wrap.PendIn wr ps V ∧ (¬ f.Lifts → ps = [] ∧ V = wr) := by
  cases h with
  | nil => exact ⟨rfl, .nil _, fun _ => ⟨rfl, rfl⟩⟩
  | pend st _ => exact (hg st rfl).elim
  | lift _ hl h => exact ⟨rfl, h, fun hn => (hn hl).elim⟩

theorem Wrap.PendIn.nil_eq {w ps V} (h : Wrap.PendIn w ps V) : w = [] → V = ps.map .pend := by
  induction h with
  | nil w => intro h; subst h; rfl
  | pend st _ ih => intro h; simp [ih h]
  | lift f _ _ _ => intro h; cases h

theorem perm_eraseIdx {ps : List PendStore} {i : Nat} {st : PendStore} (h : ps[i]? = some st) :
    ps.Perm (st :: ps.eraseIdx i) := by
  induction ps generalizing i with
  | nil => simp at h
  | cons p ps ih =>
    cases i with
    | zero => simp at h; subst h; simp
    | succ i =>
      simp at h
      simpa using ((ih h).cons p).trans (List.Perm.swap st p _)

/-- Firing in any order: the list may be permuted. -/
theorem PendsFired.perm {ps : List PendStore} {M M' : Mem} (h : PendsFired ps M M') :
    ∀ {qs : List PendStore}, qs.Perm ps → PendsFired qs M M' := by
  induction h with
  | nil => intro qs hq; rw [List.Perm.eq_nil hq]; exact .nil _
  | fire i st hi hb ha _ ih =>
    intro qs hq
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (hq.mem_iff.mpr (List.mem_of_getElem? hi))
    exact .fire j st hj hb ha (ih (((perm_eraseIdx hj).symm.trans (hq.trans (perm_eraseIdx hi))).cons_inv))

theorem PendsLive.fire {ps : List PendStore} {M : Mem} {i : Nat} {st : PendStore} {blk : Block}
    (h : PendsLive ps M) (hb : M.blocks st.blk = some blk) :
    PendsLive (ps.eraseIdx i) (M.update st.blk (Mem.setBytes blk st.off st.bytes)) := by
  intro st' hm
  obtain ⟨blk', hb', ha'⟩ := h st' (List.mem_of_mem_eraseIdx hm)
  by_cases he : st'.blk = st.blk
  · rw [he, hb] at hb'; cases hb'
    exact ⟨Mem.setBytes blk st.off st.bytes, by simp [Mem.update, he], by simpa [Mem.setBytes] using ha'⟩
  · exact ⟨blk', by simp [Mem.update, he, hb'], ha'⟩

theorem PendsOut.fire {K : BlockId → Prop} {ps : List PendStore} {i : Nat} (h : PendsOut K ps) :
    PendsOut K (ps.eraseIdx i) := fun st hm => h st (List.mem_of_mem_eraseIdx hm)

/-- **The stores left after some fire are live**: firing keeps every object alive. -/
theorem PendsLive.after {qs : List PendStore} {M M' : Mem} (h : PendsFired qs M M') :
    ∀ {ps' : List PendStore}, PendsLive (qs ++ ps') M → PendsLive ps' M' := by
  induction h with
  | nil => intro ps' h; simpa using h
  | @fire qs M M' blk i st hi hb ha _ ih =>
    intro ps' hl
    have hlt : i < qs.length := (List.getElem?_eq_some_iff.mp hi).1
    have := hl.fire (i := i) hb
    rw [List.eraseIdx_append_of_lt_length hlt] at this
    exact ih this

/-- The same through a permutation: the stores `ps'` that remain of `psB` once `psf` fire. -/
theorem PendsLive.perm_after {psB psf ps' : List PendStore} {M M' : Mem} (hl : PendsLive psB M)
    (hp : psB.Perm (psf ++ ps')) (hf : PendsFired psf M M') : PendsLive ps' M' :=
  PendsLive.after hf fun st hm => hl st (hp.mem_iff.mpr hm)

theorem PendsOut.perm_after {K : BlockId → Prop} {psB psf ps' : List PendStore} (h : PendsOut K psB)
    (hp : psB.Perm (psf ++ ps')) : PendsOut K ps' :=
  fun st hm => h st (hp.mem_iff.mpr (List.mem_append_right _ hm))

theorem kept_fire {K : BlockId → Prop} {M : Mem} {st : PendStore} {blk : Block} (hb : M.blocks st.blk = some blk)
    (hk : ¬ K st.blk) : Kept K M (M.update st.blk (Mem.setBytes blk st.off st.bytes)) :=
  Kept.update hb rfl fun h => absurd h hk

/-- A pending store to a live block is inert (its step, `pendFire`, is made in every memory
the reveals leave). -/
theorem inert_pend {L : Linked} {a : Act} {m : Mem} {st : PendStore} {e : RExpr} {blk : Block}
    (hb : m.blocks st.blk = some blk) (ha : blk.alive) : Inert L a m (.pend st e) := by
  have hfire : ∀ m₁, Mem.RevealMore m m₁ → ∃ r' m', Red ⟨L, a⟩ (.pend st e) m₁ r' m' := by
    intro m₁ hr
    rcases (shapeLE_revealMore hr st.blk).core with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, -, -, e3, -, -, -⟩
    · rw [hb] at h₂; cases h₂
    · rw [hb] at h₂; cases h₂
      exact ⟨_, _, .pendFire h₁ (by rw [e3]; exact ha)⟩
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ h; cases h
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intros; simp_all
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm _ hn => exact hn (hfire _ hrm)
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ .refl }

/-- Every position of a wrapper with pending stores over a value is inert. -/
theorem pendsVal_inert {L : Linked} {a : Act} {f : WFrame} {wr : Wrap} (hwf : Wrap.PendFree (f :: wr))
    {v : Val} {fp : Footprint} {M : Mem} (hin₀ : Inert L a M (f.fill (.val v fp))) {V : Wrap}
    {ps : List PendStore} (hP : Wrap.PendIn (f :: wr) ps V) (hlv : PendsLive ps M) {V₁ : Wrap} {h : WFrame}
    {V₂ : Wrap} (he : V = V₁ ++ h :: V₂) : Inert L a M (h.fill (V₁.plug (.val v fp))) := by
  subst he
  by_cases hh : h.NoPend
  · rcases List.eq_nil_or_concat V₁ with rfl | ⟨V₀, h₀, rfl⟩
    · obtain ⟨rfl, -⟩ := Wrap.PendIn.head hh hP
      exact hin₀
    · exact WFrame.inert_fill hh (by rw [List.concat_eq_append, Wrap.plug_append]; exact WFrame.fill_done _ _)
  · obtain ⟨st, rfl⟩ : ∃ st, h = .pend st := by simpa [WFrame.NoPend] using hh
    obtain ⟨i, hi, -⟩ := Wrap.PendIn.fire V₁ hwf hP
    obtain ⟨blk, hb, ha⟩ := hlv st (List.mem_of_getElem? hi)
    exact inert_pend hb ha

/-- **`A` evaluates to an integer under any wrapper**: from `w.plug (.src A)` with `Pre`, every
run reaches `w'.plug (.val (.int z) fp)`, where `w'` is `w` or `w.settleCall` with the stores
`ps` still pending inserted (`Wrap.PendIn`), with `P z ps` of the memory (before those stores)
and trace there, or stays in `W`, as Reach allows. -/
def OpReach (L : Linked) (E : EnvSpec) (I W Q : State × List Event → Prop) (a : Act) (A : Ast.Expr)
    (Pre : Mem → List Event → Prop) (P : Int → List PendStore → Mem → List Event → Prop) : Prop :=
  ∀ (w : Wrap) (c : ExprCont) (k : Cont) (stk : List Frame) (M : Mem) (log : List Event),
    NotAsm c → Internal stk → w.PendFree → Pre M log → I (.expr (w.plug (.src A)) c k a stk M, log) →
    (∀ w₁ ps w', (w₁ = w ∨ w₁ = w.settleCall) → Wrap.PendIn w₁ ps w' →
      ∀ z fp M' log', P z ps M' log' → I (.expr (w'.plug (.val (.int z) fp)) c k a stk M', log') →
        Reach (openLTS L E) I W Q (.expr (w'.plug (.val (.int z) fp)) c k a stk M', log')) →
    Reach (openLTS L E) I W Q (.expr (w.plug (.src A)) c k a stk M, log)

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {a : Act}

/-- The source of a node with one operand evaluated first (`&&`, `||`) unfolds. -/
theorem reach_wsrc {w : Wrap} {e : Ast.Expr} {ty : QualType} {cat : ValueCat} {l : SrcPos} {n : ExprNode}
    {A : Ast.Expr} (hkd : kidsOf n = some [A]) {c : ExprCont} {k : Cont} {stk : List Frame} {M : Mem}
    {log : List Event} (he : e = .mk n ty cat l) (hst : ∀ xs body v ty cat loc, e ≠ .mk (.stmtExpr xs body v) ty cat loc)
    (hu : ∀ x m', Red ⟨L, a⟩ (.src e) M x m' → x = .op n ty [.src A] ∧ m' = M) (hw : w.PendFree) (hc : NotAsm c)
    (hIK : IKeep I K)
    (hI : I (.expr (w.plug (.src e)) c k a stk M, log))
    (h : I (.expr (w.plug (.op n ty [.src A])) c k a stk M, log) →
      Reach (openLTS L E) I W Q (.expr (w.plug (.op n ty [.src A])) c k a stk M, log)) :
    Reach (openLTS L E) I W Q (.expr (w.plug (.src e)) c k a stk M, log) := by
  refine reach_wsteps hw hc rfl (by simp [NotPend, WFrame.fill]) (fun r₀ x r' hp => ?_) (fun r₀ x r' hp => ?_)
    not_exprConflict_src ⟨_, _, _, _, .here, rfl, by subst he; exact Red.unfold hkd⟩ hI fun r₀ x r' m' hp hr => ?_
  · obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src hst
  · obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src hst
  · obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := hu _ _ hr
    exact h (hIK.same rfl rfl hI)

/-- **A value under a wrapper with pending stores** (`Wrap.PendIn` over `f :: wr`): every run
fires the stores or lifts them out through the frames that let them, in any order, until the
redex `f.fill (.val v fp)` steps; `hk` takes it from there, with the stores fired (`psf`) and
those still pending (`ps₁`). -/
theorem reach_pendsVal (hIK : IKeep I K) {f : WFrame} {wr : Wrap} (hf : f.NoPend) (hwr : wr.PendFree)
    {v : Val} {fp : Footprint} {c : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm c)
    (hin₀ : ∀ m, Inert L a m (f.fill (.val v fp)))
    (hex₀ : ∀ m, ∃ r' m', Red ⟨L, a⟩ (f.fill (.val v fp)) m r' m') :
    ∀ (V : Wrap) (ps : List PendStore) (M : Mem) (log : List Event),
    Wrap.PendIn (f :: wr) ps V → PendsLive ps M → PendsOut K ps →
    (∀ (ps₁ : List PendStore) (V₂ : Wrap) (M₁ : Mem) (psf : List PendStore) (r' : RExpr) (m' : Mem),
      Wrap.PendIn (f :: wr) ps₁ (f :: V₂) → ps.Perm (psf ++ ps₁) → PendsFired psf M M₁ →
      Red ⟨L, a⟩ (f.fill (.val v fp)) M₁ r' m' → I (.expr (V₂.plug (f.fill (.val v fp))) c k a stk M₁, log) →
      Reach (openLTS L E) I W Q (.expr (V₂.plug r') c k a stk m', log)) →
    I (.expr (V.plug (.val v fp)) c k a stk M, log) →
    Reach (openLTS L E) I W Q (.expr (V.plug (.val v fp)) c k a stk M, log) := by
  have hwf : Wrap.PendFree (f :: wr) := hwr.cons hf
  intro V
  induction hμ : V.pm using Nat.strongRecOn generalizing V with
  | _ n ih =>
  intro ps M log hP hlv hko hk hI
  obtain ⟨g, V', rfl⟩ : ∃ g V', V = g :: V' := by
    cases V with
    | nil => cases hP
    | cons g V' => exact ⟨g, V', rfl⟩
  have hd : (Wrap.plug (g :: V') (.val v fp)).done = none := Wrap.plug_done V' (WFrame.fill_done g _)
  have hnc := Wrap.not_conflict_val (g :: V') (v := v) (fp := fp)
  have hin : ∀ r₀ x r', Plug (Wrap.plug (g :: V') (.val v fp)) r₀ x r' → Inert L a M r₀ := by
    intro r₀ x r' hp
    rcases Wrap.plug_split _ hp with ⟨V₁, h, V₂, he, rfl, -⟩ | ⟨r'', hp', -⟩
    · exact pendsVal_inert hwf (hin₀ M) hP hlv he
    · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  have hinR : ∀ r₀ x r', PlugRet (Wrap.plug (g :: V') (.val v fp)) r₀ x r' → Inert L a M r₀ := by
    intro r₀ x r' hp
    rcases Wrap.plugRet_split _ hp with ⟨V₁, h, V₂, he, rfl⟩ | ⟨r'', hp'⟩
    · exact pendsVal_inert hwf (hin₀ M) hP hlv he
    · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  have hex : ∃ s', Step L E log (.expr (Wrap.plug (g :: V') (.val v fp)) c k a stk M) none s' := by
    by_cases hg : g.NoPend
    · obtain ⟨rfl, -⟩ := Wrap.PendIn.head hg hP
      obtain ⟨r', m', hr⟩ := hex₀ M
      exact step_of_red hnc (hin₀ M).notBuiltin (Wrap.plug_lift V' .here) hr
    · obtain ⟨st, rfl⟩ : ∃ st, g = .pend st := by simpa [WFrame.NoPend] using hg
      obtain ⟨i, hi, -⟩ := Wrap.PendIn.fire [] hwf hP
      obtain ⟨blk, hb, ha⟩ := hlv st (List.mem_of_getElem? hi)
      exact step_of_red hnc rfl (Wrap.plug_lift V' .here) (.pendFire hb ha)
  refine reach_silent hI hex (fun l s hs => (step_inert hin hinR hnc hd hc hs).1) fun s hs => ?_
  obtain ⟨-, r₀, x, r', m', hp, hr, rfl⟩ := step_inert hin hinR hnc hd hc hs
  rcases Wrap.plug_split _ hp with ⟨V₁, h, V₂, he, rfl, rfl⟩ | ⟨r'', hp', -⟩
  rotate_left
  · obtain ⟨rfl, -⟩ := plug_val hp'; cases hr
  rw [he] at hP hμ
  by_cases hh : h.NoPend
  · rcases List.eq_nil_or_concat V₁ with rfl | ⟨V₀, h₀, rfl⟩
    · obtain ⟨rfl, -⟩ := Wrap.PendIn.head hh hP
      exact hk ps V₂ M [] x m' hP (by simp) (.nil M) hr (by rw [he] at hI; exact hI)
    · rw [List.concat_eq_append] at hP hμ hr
      rw [Wrap.plug_append] at hr
      by_cases hh₀ : h₀.NoPend
      · exact (WFrame.red_fill hh (WFrame.fill_done _ _) (WFrame.fill_notPend hh₀ _) hr).elim
      · obtain ⟨st, rfl⟩ : ∃ st, h₀ = .pend st := by simpa [WFrame.NoPend] using hh₀
        obtain ⟨hl, rfl, hm⟩ := WFrame.red_fill_pend hh hr
        subst m'
        have hP' := Wrap.PendIn.liftOver hl hh V₀ hwf (by simpa using hP)
        have hlt := Wrap.pm_lift hh st V₂ V₀
        have heq : V₂.plug (.pend st (h.fill (Wrap.plug V₀ (.val v fp)))) =
            Wrap.plug (V₀ ++ h :: .pend st :: V₂) (.val v fp) := by
          rw [Wrap.plug_append]; rfl
        rw [heq]
        rw [he] at hI
        refine ih _ (by simp only [List.append_assoc, List.cons_append, List.nil_append] at hμ; omega) _ rfl ps M log
          hP' hlv hko hk (hIK.same (s := .expr (Wrap.plug (V₀.concat (WFrame.pend st) ++ h :: V₂) (.val v fp)) c k a stk M)
            rfl rfl hI)
  · obtain ⟨st, rfl⟩ : ∃ st, h = .pend st := by simpa [WFrame.NoPend] using hh
    simp only [WFrame.fill] at hr
    cases hr with
    | pendFire hb ha =>
      obtain ⟨i, hi, hP'⟩ := Wrap.PendIn.fire V₁ hwf hP
      have hlt := Wrap.pm_fire V₁ st V₂
      have heq : V₂.plug (V₁.plug (.val v fp)) = Wrap.plug (V₁ ++ V₂) (.val v fp) := (Wrap.plug_append _ _ _).symm
      rw [heq]
      have hst : st ∈ ps := List.mem_of_getElem? hi
      refine ih _ (by omega) _ rfl (ps.eraseIdx i) _ log hP' (hlv.fire hb) hko.fire ?_
        (hIK _ _ log M _ rfl rfl (kept_fire hb (hko st hst)) (by rw [he] at hI; exact hI)
          (HeapSame.update_same (blk' := Mem.setBytes _ _ _) hb rfl rfl rfl rfl).ok)
      intro ps₁ V₃ M₁ psf r'' m'' h1 hperm hpf hr' hI''
      exact hk ps₁ V₃ M₁ (st :: psf) r'' m'' h1 ((perm_eraseIdx hi).trans (hperm.cons st))
        (.fire 0 st rfl hb ha hpf) hr' hI''

/-- **The stores still pending at the root** are made, in any order, before the value is used. -/
theorem reach_firePends_aux (hIK : IKeep I K) {v : Val} {fp : Footprint} {c : ExprCont} {k : Cont}
    {stk : List Frame} (hc : NotAsm c) : ∀ (V : Wrap) (ps : List PendStore) (M : Mem) (log : List Event),
    PendsLive ps M → PendsOut K ps →
    (∀ M₁, PendsFired ps M M₁ → I (.expr (.val v fp) c k a stk M₁, log) →
      Reach (openLTS L E) I W Q (.expr (.val v fp) c k a stk M₁, log)) →
    Wrap.PendIn [] ps V → I (.expr (V.plug (.val v fp)) c k a stk M, log) →
    Reach (openLTS L E) I W Q (.expr (V.plug (.val v fp)) c k a stk M, log) := by
  intro V
  induction hμ : V.length using Nat.strongRecOn generalizing V with
  | _ n ih =>
  intro ps M log hlv hko h hP hI
  have hV := hP.nil_eq rfl
  have hall : ∀ g ∈ V, ∃ st, g = .pend st ∧ st ∈ ps := by
    intro g hg; rw [hV] at hg; simp at hg; obtain ⟨st, hst, rfl⟩ := hg; exact ⟨st, rfl, hst⟩
  have hwf : Wrap.PendFree [] := Wrap.PendFree.nil
  cases V with
  | nil =>
    obtain rfl : ps = [] := by simpa using hV.symm
    exact h M (.nil M) hI
  | cons g V' =>
  have hd : (Wrap.plug (g :: V') (.val v fp)).done = none := Wrap.plug_done V' (WFrame.fill_done g _)
  have hnc := Wrap.not_conflict_val (g :: V') (v := v) (fp := fp)
  have hpos : ∀ (V₁ : Wrap) (h : WFrame) (V₂ : Wrap), g :: V' = V₁ ++ h :: V₂ →
      Inert L a M (h.fill (V₁.plug (.val v fp))) := by
    intro V₁ h V₂ he
    obtain ⟨st, rfl, hst⟩ := hall h (by rw [he]; simp)
    obtain ⟨blk, hb, ha⟩ := hlv st hst
    exact inert_pend hb ha
  have hin : ∀ r₀ x r', Plug (Wrap.plug (g :: V') (.val v fp)) r₀ x r' → Inert L a M r₀ := by
    intro r₀ x r' hp
    rcases Wrap.plug_split _ hp with ⟨V₁, h, V₂, he, rfl, -⟩ | ⟨r'', hp', -⟩
    · exact hpos V₁ h V₂ he
    · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  have hinR : ∀ r₀ x r', PlugRet (Wrap.plug (g :: V') (.val v fp)) r₀ x r' → Inert L a M r₀ := by
    intro r₀ x r' hp
    rcases Wrap.plugRet_split _ hp with ⟨V₁, h, V₂, he, rfl⟩ | ⟨r'', hp'⟩
    · exact hpos V₁ h V₂ he
    · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  have hex : ∃ s', Step L E log (.expr (Wrap.plug (g :: V') (.val v fp)) c k a stk M) none s' := by
    obtain ⟨st, rfl, hst⟩ := hall g (by simp)
    obtain ⟨blk, hb, ha⟩ := hlv st hst
    exact step_of_red hnc rfl (Wrap.plug_lift V' .here) (.pendFire hb ha)
  refine reach_silent hI hex (fun l s hs => (step_inert hin hinR hnc hd hc hs).1) fun s hs => ?_
  obtain ⟨-, r₀, x, r', m', hp, hr, rfl⟩ := step_inert hin hinR hnc hd hc hs
  rcases Wrap.plug_split _ hp with ⟨V₁, h, V₂, he, rfl, rfl⟩ | ⟨r'', hp', -⟩
  rotate_left
  · obtain ⟨rfl, -⟩ := plug_val hp'; cases hr
  obtain ⟨st, rfl, hst⟩ := hall h (by rw [he]; simp)
  simp only [WFrame.fill] at hr
  cases hr with
  | pendFire hb ha =>
    rw [he] at hP hμ
    obtain ⟨i, hi, hP'⟩ := Wrap.PendIn.fire V₁ hwf hP
    have heq : V₂.plug (V₁.plug (.val v fp)) = Wrap.plug (V₁ ++ V₂) (.val v fp) := (Wrap.plug_append _ _ _).symm
    rw [heq]
    refine ih _ (by simp at hμ ⊢; omega) _ rfl (ps.eraseIdx i) _ log (hlv.fire hb) hko.fire ?_ hP'
      (hIK _ _ log M _ rfl rfl (kept_fire hb (hko st hst)) (by rw [he] at hI; exact hI)
        (HeapSame.update_same (blk' := Mem.setBytes _ _ _) hb rfl rfl rfl rfl).ok)
    intro M₁ hpf hI'
    exact h M₁ (.fire i st hi hb ha hpf) hI'

/-- **Top level**: the stores still pending at the root are made before the value is used. -/
theorem reach_firePends {ps : List PendStore} {M : Mem} {v : Val} {fp : Footprint} {c : ExprCont} {k : Cont}
    {stk : List Frame} {log : List Event} {w' : Wrap} (hIK : IKeep I K) (hlive : PendsLive ps M)
    (hK : PendsOut K ps) (hc : NotAsm c)
    (h : ∀ M₁, PendsFired ps M M₁ → I (.expr (.val v fp) c k a stk M₁, log) →
      Reach (openLTS L E) I W Q (.expr (.val v fp) c k a stk M₁, log))
    (hw : Wrap.PendIn [] ps w') (hI : I (.expr (w'.plug (.val v fp)) c k a stk M, log)) :
    Reach (openLTS L E) I W Q (.expr (w'.plug (.val v fp)) c k a stk M, log) :=
  reach_firePends_aux hIK hc w' ps M log hlive hK h hw hI

/-- **The right operand of `&&` or `||`** in its sequenced frame: `B` runs, then its stores are
fired or lifted out of the frame, in any order, and the frame takes `B`'s truth value. -/
theorem reach_logB (hIK : IKeep I K) {n : ExprNode} (hn : (∃ a b, n = .logAnd a b) ∨ ∃ a b, n = .logOr a b)
    {ty : QualType} {fp₀ : Footprint} {B : Ast.Expr} {w' : Wrap} (hw'f : w'.PendFree) {c : ExprCont} {k : Cont}
    {stk : List Frame} (hc : NotAsm c) (hstk : Internal stk) {M₂ : Mem} {log₁ : List Event}
    {PB' : Int → List PendStore → Mem → List Event → Prop}
    (hB : OpReach L E I W Q a B (fun M' log' => M' = M₂ ∧ log' = log₁) PB')
    (hliveB : ∀ y psB MB log', PB' y psB MB log' → PendsLive psB MB ∧ PendsOut K psB)
    (hI : I (.expr (w'.plug (.seqd n ty fp₀ (.src B))) c k a stk M₂, log₁))
    (hfin : ∀ (w'' : Wrap) (ps₁ : List PendStore) (V₂ : Wrap) (y : Int) (psB : List PendStore) (MB : Mem)
      (psf : List PendStore) (M₃ : Mem) (log' : List Event) (fp' : Footprint),
      (w'' = w' ∨ w'' = w'.settleCall) → Wrap.PendIn w'' ps₁ V₂ →
      PB' y psB MB log' → psB.Perm (psf ++ ps₁) → PendsFired psf MB M₃ →
      I (.expr (V₂.plug (.val (.int (if y ≠ 0 then 1 else 0)) fp')) c k a stk M₃, log') →
      Reach (openLTS L E) I W Q (.expr (V₂.plug (.val (.int (if y ≠ 0 then 1 else 0)) fp')) c k a stk M₃, log')) :
    Reach (openLTS L E) I W Q (.expr (w'.plug (.seqd n ty fp₀ (.src B))) c k a stk M₂, log₁) := by
  have hsn : SeqNode n := by rcases hn with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  have hfS : WFrame.NoPend (.seqd n ty fp₀ hsn) := fun _ h => by cases h
  refine hB (.seqd n ty fp₀ hsn :: w') c k stk M₂ log₁ hc hstk (hw'f.cons hfS) ⟨rfl, rfl⟩ hI ?_
  intro w₂ psB V hw₂ hPB' y fp' MB logB hPB hIB
  obtain ⟨fp₂, w'', hw'', rfl⟩ : ∃ fp₂ w'', (w'' = w' ∨ w'' = w'.settleCall) ∧
      w₂ = .seqd n ty fp₂ hsn :: w'' := by
    rcases hw₂ with rfl | rfl
    · exact ⟨_, w', .inl rfl, rfl⟩
    · exact ⟨_, w'.settleCall, .inr rfl, rfl⟩
  have hw''f : w''.PendFree := by rcases hw'' with h | h <;> rw [h] <;> first | exact hw'f | exact hw'f.settleCall
  have hex₂ : ∀ m₁, ∃ r' m', Red ⟨L, a⟩ (.seqd n ty fp₂ (.val (.int y) fp')) m₁ r' m' :=
    fun _ => ⟨_, _, .logR hn (t := y != 0) (by simp [truth])⟩
  obtain ⟨hlvB, hkoB⟩ := hliveB _ _ _ _ hPB
  refine reach_pendsVal hIK (fun _ h => by cases h) hw''f hc (fun _ => inert_logSeqd hn hex₂) hex₂ V psB MB logB hPB'
    hlvB hkoB ?_ hIB
  intro ps₁ V₂ M₃ psf r' m' hP₁ hperm hpf₃ hr hI₃
  obtain ⟨-, hP₂, -⟩ := Wrap.PendIn.head (fun _ h => by cases h) hP₁
  obtain ⟨rfl, hm⟩ := red_logR hn hr
  subst m'
  have hy : (if (y != 0) = true then (1 : Int) else 0) = if y ≠ 0 then 1 else 0 := by
    by_cases hy : y = 0 <;> simp [hy]
  rw [hy]
  exact hfin w'' ps₁ V₂ y psB MB psf M₃ logB _ hw'' hP₂ hPB hperm hpf₃ (hIK.same rfl rfl hI₃)

/-- **`A && B`** (C17 6.5.13p3-4). `A`'s pending stores are made before the sequence point
(they cannot lift past `andL`), so they must be live; `B` starts in any memory they leave. -/
theorem reach_andG {A B : Ast.Expr} {ty : QualType} {cat : ValueCat} {l : SrcPos}
    {Pre : Mem → List Event → Prop} {PA : Int → List PendStore → Mem → List Event → Prop}
    {PB : Mem → List Event → Int → List PendStore → Mem → List Event → Prop}
    (hIK : IKeep I K)
    (hA : OpReach L E I W Q a A Pre PA)
    (hlive : ∀ z ps M log, PA z ps M log → PendsLive ps M ∧ PendsOut K ps)
    (hB : ∀ z ps M log M₁, PA z ps M log → PendsFired ps M M₁ → z ≠ 0 →
      OpReach L E I W Q a B (fun M' log' => M' = M₁ ∧ log' = log) (PB M₁ log))
    (hliveB : ∀ M₁ log₁ y psB MB log', PB M₁ log₁ y psB MB log' → PendsLive psB MB ∧ PendsOut K psB) :
    OpReach L E I W Q a (.mk (.logAnd A B) ty cat l) Pre fun r ps' M' log' =>
      (∃ ps M, PA 0 ps M log' ∧ PendsFired ps M M' ∧ ps' = [] ∧ r = 0) ∨
      ∃ z ps M M₁ log₁ y psB MB psf, PA z ps M log₁ ∧ PendsFired ps M M₁ ∧ z ≠ 0 ∧
        PB M₁ log₁ y psB MB log' ∧ psB.Perm (psf ++ ps') ∧ PendsFired psf MB M' ∧
        r = if y ≠ 0 then 1 else 0 := by
  intro w c k stk M log hc hstk hw hpre hI hcont
  refine reach_wsrc (n := .logAnd A B) (A := A) rfl rfl (by intros; simp) (fun _ _ h => red_logAnd_src h) hw hc hIK hI
    fun hI₀ => ?_
  have hfA : WFrame.NoPend (.andL A B ty) := fun _ h => by cases h
  refine hA (.andL A B ty :: w) c k stk M log hc hstk (hw.cons hfA) hpre hI₀ ?_
  intro w₁ ps V hw₁ hPV z fp M₁ log₁ hPA hI₁
  obtain ⟨w', hw', rfl⟩ : ∃ w', (w' = w ∨ w' = w.settleCall) ∧ w₁ = .andL A B ty :: w' := by
    rcases hw₁ with rfl | rfl
    · exact ⟨w, .inl rfl, rfl⟩
    · exact ⟨w.settleCall, .inr rfl, rfl⟩
  have hw'f : w'.PendFree := by rcases hw' with h | h <;> rw [h] <;> first | exact hw | exact hw.settleCall
  have hex : ∀ m₁, ∃ r' m', Red ⟨L, a⟩ (.op (.logAnd A B) ty [.val (.int z) fp]) m₁ r' m' :=
    fun _ => ⟨_, _, .logAndL (t := z != 0) (by simp [truth])⟩
  obtain ⟨hlv, hko⟩ := hlive z ps M₁ log₁ hPA
  refine reach_pendsVal hIK hfA hw'f hc (fun _ => inert_logOp (.inl ⟨_, _, rfl⟩) hex (by simp)) hex V ps M₁ log₁
    hPV hlv hko ?_ hI₁
  intro ps₁ V₂ M₂ psf r' m' hP₁ hperm hpf hr hI₂
  obtain ⟨-, -, hnl⟩ := Wrap.PendIn.head hfA hP₁
  obtain ⟨rfl, hV⟩ := hnl (by simp [WFrame.Lifts])
  subst V₂
  have hpf' : PendsFired ps M₁ M₂ := hpf.perm (by simpa using hperm)
  obtain ⟨rfl, hm⟩ := red_logAnd_val hr
  subst m'
  by_cases hz : z = 0
  · subst hz
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact hcont w' [] w' hw' (.nil w') 0 _ M₂ log₁ (.inl ⟨ps, M₁, hPA, hpf', rfl, rfl⟩) (hIK.same rfl rfl hI₂)
  · have hz' : (z != 0) = true := by simpa using hz
    simp only [hz', ↓reduceIte]
    refine reach_logB hIK (.inl ⟨_, _, rfl⟩) hw'f hc hstk (hB z ps M₁ log₁ M₂ hPA hpf' hz)
      (fun y psB MB log' h => hliveB _ _ _ _ _ _ h) (hIK.same rfl rfl hI₂) ?_
    intro w'' ps₁ V₂ y psB MB psf M₃ log' fp' hw'' hP₂ hPB hperm hpf₃ hI₃
    exact hcont w'' ps₁ V₂ (Wrap.mem_trans hw' hw'') hP₂ _ _ M₃ log'
      (.inr ⟨z, ps, M₁, M₂, log₁, y, psB, MB, psf, hPA, hpf', hz, hPB, hperm, hpf₃, rfl⟩) hI₃

/-- **`A || B`** (C17 6.5.14p3-4): the same with the branches exchanged. -/
theorem reach_orG {A B : Ast.Expr} {ty : QualType} {cat : ValueCat} {l : SrcPos}
    {Pre : Mem → List Event → Prop} {PA : Int → List PendStore → Mem → List Event → Prop}
    {PB : Mem → List Event → Int → List PendStore → Mem → List Event → Prop}
    (hIK : IKeep I K)
    (hA : OpReach L E I W Q a A Pre PA)
    (hlive : ∀ z ps M log, PA z ps M log → PendsLive ps M ∧ PendsOut K ps)
    (hB : ∀ ps M log M₁, PA 0 ps M log → PendsFired ps M M₁ →
      OpReach L E I W Q a B (fun M' log' => M' = M₁ ∧ log' = log) (PB M₁ log))
    (hliveB : ∀ M₁ log₁ y psB MB log', PB M₁ log₁ y psB MB log' → PendsLive psB MB ∧ PendsOut K psB) :
    OpReach L E I W Q a (.mk (.logOr A B) ty cat l) Pre fun r ps' M' log' =>
      (∃ z ps M, PA z ps M log' ∧ PendsFired ps M M' ∧ z ≠ 0 ∧ ps' = [] ∧ r = 1) ∨
      ∃ ps M M₁ log₁ y psB MB psf, PA 0 ps M log₁ ∧ PendsFired ps M M₁ ∧ PB M₁ log₁ y psB MB log' ∧
        psB.Perm (psf ++ ps') ∧ PendsFired psf MB M' ∧ r = if y ≠ 0 then 1 else 0 := by
  intro w c k stk M log hc hstk hw hpre hI hcont
  refine reach_wsrc (n := .logOr A B) (A := A) rfl rfl (by intros; simp) (fun _ _ h => red_logOr_src h) hw hc hIK hI
    fun hI₀ => ?_
  have hfA : WFrame.NoPend (.orL A B ty) := fun _ h => by cases h
  refine hA (.orL A B ty :: w) c k stk M log hc hstk (hw.cons hfA) hpre hI₀ ?_
  intro w₁ ps V hw₁ hPV z fp M₁ log₁ hPA hI₁
  obtain ⟨w', hw', rfl⟩ : ∃ w', (w' = w ∨ w' = w.settleCall) ∧ w₁ = .orL A B ty :: w' := by
    rcases hw₁ with rfl | rfl
    · exact ⟨w, .inl rfl, rfl⟩
    · exact ⟨w.settleCall, .inr rfl, rfl⟩
  have hw'f : w'.PendFree := by rcases hw' with h | h <;> rw [h] <;> first | exact hw | exact hw.settleCall
  have hex : ∀ m₁, ∃ r' m', Red ⟨L, a⟩ (.op (.logOr A B) ty [.val (.int z) fp]) m₁ r' m' :=
    fun _ => ⟨_, _, .logOrL (t := z != 0) (by simp [truth])⟩
  obtain ⟨hlv, hko⟩ := hlive z ps M₁ log₁ hPA
  refine reach_pendsVal hIK hfA hw'f hc (fun _ => inert_logOp (.inr ⟨_, _, rfl⟩) hex (by simp)) hex V ps M₁ log₁
    hPV hlv hko ?_ hI₁
  intro ps₁ V₂ M₂ psf r' m' hP₁ hperm hpf hr hI₂
  obtain ⟨-, -, hnl⟩ := Wrap.PendIn.head hfA hP₁
  obtain ⟨rfl, hV⟩ := hnl (by simp [WFrame.Lifts])
  subst V₂
  have hpf' : PendsFired ps M₁ M₂ := hpf.perm (by simpa using hperm)
  obtain ⟨rfl, hm⟩ := red_logOr_val hr
  subst m'
  by_cases hz : z = 0
  · subst hz
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    refine reach_logB hIK (.inr ⟨_, _, rfl⟩) hw'f hc hstk (hB ps M₁ log₁ M₂ hPA hpf')
      (fun y psB MB log' h => hliveB _ _ _ _ _ _ h) (hIK.same rfl rfl hI₂) ?_
    intro w'' ps₁ V₂ y psB MB psf M₃ log' fp' hw'' hP₂ hPB hperm hpf₃ hI₃
    exact hcont w'' ps₁ V₂ (Wrap.mem_trans hw' hw'') hP₂ _ _ M₃ log'
      (.inr ⟨ps, M₁, M₂, log₁, y, psB, MB, psf, hPA, hpf', hPB, hperm, hpf₃, rfl⟩) hI₃
  · have hz' : (z != 0) = true := by simpa using hz
    simp only [hz', ↓reduceIte]
    exact hcont w' [] w' hw' (.nil w') 1 _ M₂ log₁ (.inl ⟨z, ps, M₁, hPA, hpf', hz, rfl, rfl⟩) (hIK.same rfl rfl hI₂)

end

/-! ### The pure leaf -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {a : Act}

/-- **A pure integer expression partly evaluated under a wrapper** runs to its value, the
memory and trace unchanged, the wrapper too (no call returns through it). -/
theorem reach_wPE (hIK : IKeep I K) {A : Ast.Expr} {z : Int} {w : Wrap} {c : ExprCont} {k : Cont}
    {stk : List Frame} {M : Mem} {log : List Event} (hw : w.PendFree) (hc : NotAsm c) (hz : pureVal ⟨L, a⟩ M A = some z)
    (h : ∀ fp, I (.expr (w.plug (.val (.int z) fp)) c k a stk M, log) →
      Reach (openLTS L E) I W Q (.expr (w.plug (.val (.int z) fp)) c k a stk M, log)) :
    ∀ r, PE ⟨L, a⟩ M A r → I (.expr (w.plug r) c k a stk M, log) →
      Reach (openLTS L E) I W Q (.expr (w.plug r) c k a stk M, log) := by
  intro r
  induction hμ : μ r using Nat.strongRecOn generalizing r with
  | _ n ih =>
    intro hpe hI
    cases hd : r.done with
    | some fp =>
      obtain ⟨v, fp', hv, -, rfl⟩ := hpe.done_val (by simp [hd]) (by simp [hz])
      rw [hz] at hv; cases hv
      exact h _ hI
    | none =>
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red hpe hd
      refine reach_wsteps hw hc hd (fun st e he => by subst he; exact hpe.not_pend)
        (fun r₀ x r' hp => (plug_PE hp hpe).choose_spec.1.inert)
        (fun r₀ x r' hp => (plugRet_PE hp hpe).choose_spec.inert)
        (not_exprConflict_of_reads hpe.reads) ⟨r₀, x, r', M, hp, he₀.not_builtin, hr⟩ hI
        fun r₀ x r' m' hp hr => ?_
      obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red hpe hp hr
      exact ih _ (hμ ▸ hlt) r' rfl hpe' (hIK.same rfl rfl hI)

/-- **The pure leaf**: an integer expression with a value in every memory of `Pre`
evaluates to it, the memory and the trace unchanged. -/
theorem OpReach.pure (hIK : IKeep I K) {A : Ast.Expr} {Pre : Mem → List Event → Prop}
    (hv : ∀ M log, Pre M log → (pureVal ⟨L, a⟩ M A).isSome) :
    OpReach L E I W Q a A Pre fun z ps M' log' => ps = [] ∧ Pre M' log' ∧ pureVal ⟨L, a⟩ M' A = some z := by
  intro w c k stk M log hc _ hw hpre hI hcont
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hv M log hpre)
  exact reach_wPE hIK hw hc hz (fun fp hI' => hcont w [] w (.inl rfl) (.nil w) z fp M log ⟨rfl, hpre, hz⟩ hI') _
    (.src (good_of_pureVal hz)) hI
end

/-! ### One-call contexts -/

/-- **No call node** in `e` (a pure sibling or lvalue target). -/
def NoCall (e : Ast.Expr) : Bool := VerifiedCC.Logic.NoCall.exprNC e

/-- The conversions a one-call context applies to the call's integer value: the integer
conversions (C17 6.3.1.1, 6.3.1.3, 6.3.1.8), `Conv.int`'s kinds. -/
def CastKind (k : ConvKind) (_a : Ast.Expr) : Prop :=
  k = .intPromotion ∨ k = .usualArith ∨ k = .defaultArgPromotion ∨ k = .assign ∨ k = .cast

/-- **One-call contexts** (design 1): `e` is `C[call]`, `call` the one call node. Sequencing
operators (&&, ||, comma, ?:) are not contexts (design 6); they compose at the condition level. -/
inductive OneCall (call : Ast.Expr) : Ast.Expr → Prop
  | here : OneCall call call
  | unary {op k a ty cat l} : OneCall call a → OneCall call (.mk (.unary op k a) ty cat l)
  | logNot {a ty cat l} : OneCall call a → OneCall call (.mk (.logNot a) ty cat l)
  /-- an integer conversion -/
  | conv {k a cst fe rp ty cat l} : CastKind k a → OneCall call a → OneCall call (.mk (.conv k a cst fe rp) ty cat l)
  | arithL {o k a b fe ty cat l} : OneCall call a → NoCall b = true → OneCall call (.mk (.arith o k a b fe) ty cat l)
  | arithR {o k a b fe ty cat l} : NoCall a = true → OneCall call b → OneCall call (.mk (.arith o k a b fe) ty cat l)
  | cmpL {o k a b fe ty cat l} : OneCall call a → NoCall b = true → OneCall call (.mk (.cmp o k a b fe) ty cat l)
  | cmpR {o k a b fe ty cat l} : NoCall a = true → OneCall call b → OneCall call (.mk (.cmp o k a b fe) ty cat l)
  /-- `x = C` (int or pointer variable) and `lv = C` (a place, row B's AsgPlace); chains are this twice -/
  | asg {lv e ty cat l} : NoCall lv = true → OneCall call e → OneCall call (.mk (.assign lv e) ty cat l)

/-- No assignment node on the context's spine. -/
def AsgFree : Ast.Expr → Bool
  | .mk (.assign ..) _ _ _ => false
  | .mk (.unary _ _ a) _ _ _ | .mk (.logNot a) _ _ _ | .mk (.conv _ a _ _ _) _ _ _ => AsgFree a
  | .mk (.arith _ _ a b _) _ _ _ | .mk (.cmp _ _ a b _) _ _ _ => AsgFree a && AsgFree b
  | _ => true

/-- **The context's value once the call returns `w` in `M`** (design 2, C⟦w⟧):
`NestVal X m₀ M call e w v M'`. Siblings are read in `m₀` (their stability is `NestStable`).
Each operator node computes its value as its step does (`Red.unary`, `Red.logNot`,
`Red.conv` with `Conv.int`, `Red.arith`, `Red.cmpInt`), from its operand's value and its
sibling's `pureVal` at `m₀`. -/
inductive NestVal (X : Ctx) (m₀ M : Mem) (call : Ast.Expr) : Ast.Expr → Val → Val → Mem → Prop
  | here {w} : NestVal X m₀ M call call w w M
  | unary {op k a ty cat l w x M' s wd v} : NestVal X m₀ M call a w (.int x) M' → arithIntOf k = some (s, wd) →
      intUnary op s wd x = some v → NestVal X m₀ M call (.mk (.unary op k a) ty cat l) w (.int v) M'
  | logNot {a ty cat l w x M'} : NestVal X m₀ M call a w (.int x) M' →
      NestVal X m₀ M call (.mk (.logNot a) ty cat l) w (.int (if x = 0 then 1 else 0)) M'
  | conv {k a cst fe rp ty cat l w x M' k₁ k₂} : CastKind k a → NestVal X m₀ M call a w (.int x) M' →
      intKindIn (X.L.prog X.act.unit).enums a.ty.ty = some k₁ → intKindIn (X.L.prog X.act.unit).enums ty.ty = some k₂ →
      NestVal X m₀ M call (.mk (.conv k a cst fe rp) ty cat l) w (.int (convInt X.L.target k₂ x)) M'
  | arithL {o k a b fe ty cat l w x y M' s wd v} : NestVal X m₀ M call a w (.int x) M' → pureVal X m₀ b = some y →
      arithIntOf k = some (s, wd) → intArith o s wd x y = some v →
      NestVal X m₀ M call (.mk (.arith o k a b fe) ty cat l) w (.int v) M'
  | arithR {o k a b fe ty cat l w x y M' s wd v} : pureVal X m₀ a = some x → NestVal X m₀ M call b w (.int y) M' →
      arithIntOf k = some (s, wd) → intArith o s wd x y = some v →
      NestVal X m₀ M call (.mk (.arith o k a b fe) ty cat l) w (.int v) M'
  | cmpL {o k a b fe ty cat l w x y M'} : NestVal X m₀ M call a w (.int x) M' → pureVal X m₀ b = some y →
      cmpIsInt k = true → NestVal X m₀ M call (.mk (.cmp o k a b fe) ty cat l) w (.int (if cmpNum o x y then 1 else 0)) M'
  | cmpR {o k a b fe ty cat l w x y M'} : pureVal X m₀ a = some x → NestVal X m₀ M call b w (.int y) M' →
      cmpIsInt k = true → NestVal X m₀ M call (.mk (.cmp o k a b fe) ty cat l) w (.int (if cmpNum o x y then 1 else 0)) M'

/-- **What the call may not disturb** (design 4, sign-off (a)): in the return memory `M`,
every sibling on the context's spine reads as in `m₀` (`AllSub (ValsAgree X M m₀)`). -/
inductive NestStable (X : Ctx) (m₀ M : Mem) (call : Ast.Expr) : Ast.Expr → Prop
  | here : NestStable X m₀ M call call
  | unary {op k a ty cat l} : NestStable X m₀ M call a → NestStable X m₀ M call (.mk (.unary op k a) ty cat l)
  | logNot {a ty cat l} : NestStable X m₀ M call a → NestStable X m₀ M call (.mk (.logNot a) ty cat l)
  | conv {k a cst fe rp ty cat l} : NestStable X m₀ M call a → NestStable X m₀ M call (.mk (.conv k a cst fe rp) ty cat l)
  | arithL {o k a b fe ty cat l} : NestStable X m₀ M call a → AllSub (ValsAgree X M m₀) b →
      NestStable X m₀ M call (.mk (.arith o k a b fe) ty cat l)
  | arithR {o k a b fe ty cat l} : AllSub (ValsAgree X M m₀) a → NestStable X m₀ M call b →
      NestStable X m₀ M call (.mk (.arith o k a b fe) ty cat l)
  | cmpL {o k a b fe ty cat l} : NestStable X m₀ M call a → AllSub (ValsAgree X M m₀) b →
      NestStable X m₀ M call (.mk (.cmp o k a b fe) ty cat l)
  | cmpR {o k a b fe ty cat l} : AllSub (ValsAgree X M m₀) a → NestStable X m₀ M call b →
      NestStable X m₀ M call (.mk (.cmp o k a b fe) ty cat l)

/-- The blocks the context's assignments write (for `Kept`): none in an assignment-free
context. -/
def NestTargets (_X : Ctx) (_m₀ : Mem) (_e : Ast.Expr) : List BlockId := []

/-! ### The call subtree's run -/

/-- A run of the call subtree `f(e₁, …, eₙ)` up to the point where the call is ready,
from the memory `m₀`. It plays the part of CallG's API (VCG/CallG.lean). The engine
(reach_nestG, PR3c) builds reach_calls' `P` from `R`, placed in the one-call context. -/
structure CallRun (L : Linked) (a : Act) (m₀ : Mem) (f : Ast.Expr) (es : Array Ast.Expr) (fty : FunType)
    (gen : Bool) (ty : QualType) (cat : ValueCat) (l : SrcPos) (bg : BlockId) (vs : List Val) where
  /-- The subtree `k` partly evaluated, in memory `M`. -/
  R : Mem → RExpr → Prop
  /-- What the run keeps of `m₀`. For a47d's HInv: the same blocks, and only `ambChoice` changes. -/
  Rel : Mem → Prop
  init : R m₀ (.src (callGE f es fty gen ty cat l))
  rel : ∀ M k, R M k → Rel M
  rel_blocks : ∀ M, Rel M → M.blocks = m₀.blocks
  rel_next : ∀ M, Rel M → m₀.next ≤ M.next
  rel_memOK : ∀ M, MemOK m₀ → Rel M → MemOK M
  done : ∀ M k, R M k → k.done = none
  redexes : ∀ M k, R M k → Redexes L a M k
  reads : ∀ M k, R M k → Reads k.touched
  rmwOpen : ∀ M k, R M k → k.rmwOpen = false
  not_plugRet_hole : ∀ M k y k' fp, R M k → PlugRet k (.hole fp) y k' → False
  /-- Each step inside the subtree keeps `R` and lowers `μ` (as in CallG.step, but the memory may change). -/
  step : ∀ M k r₀ x k' M', R M k → Plug k r₀ x k' → Inert L a M r₀ → Red ⟨L, a⟩ r₀ M x M' →
    R M' k' ∧ μ k' < μ k
  /-- Not yet ready: there is a builtin-free step. Otherwise the call is ready (CallG.progress). -/
  progress : ∀ M k, R M k →
    (∃ r₀ x k' M', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ M x M') ∨
      ∃ fpf kas, Reads fpf ∧ ArgVals kas vs ∧ k = readyG f es fty gen ty bg fpf kas
  /-- The only call node with its operands done is the ready call (CallG.call_pos). -/
  call_pos : ∀ M k x k' fn args fty' gen' ty' kids, R M k →
    Plug k (.op (.call fn args fty' gen') ty' kids) x k' → (∀ kd ∈ kids, kd.done.isSome) →
    k' = x ∧ ∃ fpf kas, Reads fpf ∧ ArgVals kas vs ∧ k = readyG f es fty gen ty bg fpf kas

/-- CallG with `argVals` (PR3a). Its `Rel M` is `M = m₀`. -/
def CallRun.pure {L : Linked} {a : Act} {m₀ : Mem} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType}
    {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {bg : BlockId} {vs : List Val}
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs) :
    CallRun L a m₀ f es fty gen ty cat l bg vs where
  R M k := M = m₀ ∧ CallG ⟨L, a⟩ M f es fty gen ty cat l bg k
  Rel M := M = m₀
  init := ⟨rfl, .src⟩
  rel _ _ h := h.1
  rel_blocks _ h := by rw [h]
  rel_next _ h := by rw [h]; exact Nat.le_refl _
  rel_memOK _ h hr := by rw [hr]; exact h
  done _ _ h := h.2.done
  redexes _ _ h := h.2.redexes
  reads _ _ h := h.2.reads
  rmwOpen _ _ h := h.2.rmwOpen
  not_plugRet_hole _ _ _ _ _ h hp := h.2.not_plugRet_hole hp
  step M k r₀ x k' M' h hp hi hr := by
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, h', hlt⟩ := h.step hfs hv hp hi hr
    exact ⟨⟨rfl, h'⟩, hlt⟩
  progress M k h := by
    obtain ⟨rfl, h⟩ := h
    rcases h.progress hv with ⟨r₀, x, k', hp, hb, hr⟩ | h
    · exact .inl ⟨r₀, x, k', _, hp, hb, hr⟩
    · exact .inr h
  call_pos M k x k' fn args fty' gen' ty' kids h hp hd := by
    obtain ⟨rfl, h⟩ := h
    exact h.call_pos hv hp hd

/-! ### The one-call engine: the context partly evaluated -/

/-- **Every sibling on the spine has an integer value at `m₀`**: a sibling may be evaluated
before the call, so it must be defined there. -/
inductive NestSibs (X : Ctx) (m₀ : Mem) (call : Ast.Expr) : Ast.Expr → Prop
  | here : NestSibs X m₀ call call
  | unary {op k a ty cat l} : NestSibs X m₀ call a → NestSibs X m₀ call (.mk (.unary op k a) ty cat l)
  | logNot {a ty cat l} : NestSibs X m₀ call a → NestSibs X m₀ call (.mk (.logNot a) ty cat l)
  | conv {k a cst fe rp ty cat l} : NestSibs X m₀ call a → NestSibs X m₀ call (.mk (.conv k a cst fe rp) ty cat l)
  | arithL {o k a b fe ty cat l} : NestSibs X m₀ call a → (pureVal X m₀ b).isSome →
      NestSibs X m₀ call (.mk (.arith o k a b fe) ty cat l)
  | arithR {o k a b fe ty cat l} : (pureVal X m₀ a).isSome → NestSibs X m₀ call b →
      NestSibs X m₀ call (.mk (.arith o k a b fe) ty cat l)
  | cmpL {o k a b fe ty cat l} : NestSibs X m₀ call a → (pureVal X m₀ b).isSome →
      NestSibs X m₀ call (.mk (.cmp o k a b fe) ty cat l)
  | cmpR {o k a b fe ty cat l} : (pureVal X m₀ a).isSome → NestSibs X m₀ call b →
      NestSibs X m₀ call (.mk (.cmp o k a b fe) ty cat l)

/-- The operator nodes of a one-call context's spine. -/
def SpineNode : ExprNode → Prop
  | .unary .. | .logNot _ | .arith .. | .cmp .. => True
  | .conv k a .. => CastKind k a
  | _ => False

/-- **A one-call context partly evaluated**: `NT H S e k`, the spine of `e` unfolded down to an
innermost subexpression `x` in a state `H x k`, each sibling `b` partly evaluated as `S b`. -/
inductive NT (H S : Ast.Expr → RExpr → Prop) : Ast.Expr → RExpr → Prop
  | inner {e k} : H e k → NT H S e k
  | unary {op kd a ty cat l k} : NT H S a k →
      NT H S (.mk (.unary op kd a) ty cat l) (.op (.unary op kd a) ty [k])
  | logNot {a ty cat l k} : NT H S a k → NT H S (.mk (.logNot a) ty cat l) (.op (.logNot a) ty [k])
  | conv {kd a cst fe rp ty cat l k} : CastKind kd a → NT H S a k →
      NT H S (.mk (.conv kd a cst fe rp) ty cat l) (.op (.conv kd a cst fe rp) ty [k])
  | arithL {o kd a b fe ty cat l k kb} : NT H S a k → S b kb →
      NT H S (.mk (.arith o kd a b fe) ty cat l) (.op (.arith o kd a b fe) ty [k, kb])
  | arithR {o kd a b fe ty cat l ka k} : S a ka → NT H S b k →
      NT H S (.mk (.arith o kd a b fe) ty cat l) (.op (.arith o kd a b fe) ty [ka, k])
  | cmpL {o kd a b fe ty cat l k kb} : NT H S a k → S b kb →
      NT H S (.mk (.cmp o kd a b fe) ty cat l) (.op (.cmp o kd a b fe) ty [k, kb])
  | cmpR {o kd a b fe ty cat l ka k} : S a ka → NT H S b k →
      NT H S (.mk (.cmp o kd a b fe) ty cat l) (.op (.cmp o kd a b fe) ty [ka, k])

section
variable {H S : Ast.Expr → RExpr → Prop}

theorem NT.mono {H' S' : Ast.Expr → RExpr → Prop} (hH : ∀ e k, H e k → H' e k) (hS : ∀ e k, S e k → S' e k)
    {e : Ast.Expr} {k : RExpr} (h : NT H S e k) : NT H' S' e k := by
  induction h with
  | inner h => exact .inner (hH _ _ h)
  | unary _ ih => exact .unary ih
  | logNot _ ih => exact .logNot ih
  | conv hc _ ih => exact .conv hc ih
  | arithL _ hb ih => exact .arithL ih (hS _ _ hb)
  | arithR ha _ ih => exact .arithR (hS _ _ ha) ih
  | cmpL _ hb ih => exact .cmpL ih (hS _ _ hb)
  | cmpR ha _ ih => exact .cmpR (hS _ _ ha) ih

theorem NT.reads (hH : ∀ e k, H e k → Reads k.touched) (hS : ∀ e k, S e k → Reads k.touched) {e : Ast.Expr}
    {k : RExpr} (h : NT H S e k) : Reads k.touched := by
  induction h with
  | inner h => exact hH _ _ h
  | unary _ ih | logNot _ ih | conv _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | arithL _ hb ih | cmpL _ hb ih => simpa [RExpr.touched, touchedList] using reads_append ih (hS _ _ hb)
  | arithR ha _ ih | cmpR ha _ ih => simpa [RExpr.touched, touchedList] using reads_append (hS _ _ ha) ih

theorem NT.rmwOpen (hH : ∀ e k, H e k → k.rmwOpen = false) (hS : ∀ e k, S e k → k.rmwOpen = false) {e : Ast.Expr}
    {k : RExpr} (h : NT H S e k) : k.rmwOpen = false := by
  induction h with
  | inner h => exact hH _ _ h
  | arithL _ hb ih | cmpL _ hb ih => simp_all [RExpr.rmwOpen, heldRead, rmwOpenList, hS _ _ hb]
  | arithR ha _ ih | cmpR ha _ ih => simp_all [RExpr.rmwOpen, heldRead, rmwOpenList, hS _ _ ha]
  | _ => simp_all [RExpr.rmwOpen, heldRead, rmwOpenList]

theorem NT.notPend (hH : ∀ e k, H e k → NotPend k) {e : Ast.Expr} {k : RExpr} (h : NT H S e k) : NotPend k := by
  cases h with
  | inner h => exact hH _ _ h
  | _ => simp [NotPend]

/-- A node that is not the innermost one is not done. -/
theorem NT.done_inner {e : Ast.Expr} {k : RExpr} (h : NT H S e k) (hd : k.done.isSome) : H e k := by
  cases h with
  | inner h => exact h
  | _ => simp [RExpr.done] at hd

theorem NT.done (hH : ∀ e k, H e k → k.done = none) {e : Ast.Expr} {k : RExpr} (h : NT H S e k) : k.done = none := by
  cases h with
  | inner h => exact hH _ _ h
  | _ => rfl

end

/-- The spine nodes, one by one. -/
theorem SpineNode.cases {n : ExprNode} (hn : SpineNode n) :
    (∃ op kd a, n = .unary op kd a) ∨ (∃ a, n = .logNot a) ∨
    (∃ kd a cst fe rp, n = .conv kd a cst fe rp ∧ (kd = .intPromotion ∨ kd = .usualArith ∨
      kd = .defaultArgPromotion ∨ kd = .assign ∨ kd = .cast)) ∨
    (∃ o kd a b fe, n = .arith o kd a b fe) ∨ (∃ o kd a b fe, n = .cmp o kd a b fe) := by
  cases n <;> simp_all [SpineNode, CastKind]

/-- A spine node with an operand not done has no step. -/
theorem red_spine_notDone {X : Ctx} {n : ExprNode} {ty : QualType} {kids : List RExpr} {m m' : Mem} {x : RExpr}
    (hn : SpineNode n) (hp : ∀ kd ∈ kids, NotPend kd) (hd : ∃ kd ∈ kids, kd.done = none)
    (h : Red X (.op n ty kids) m x m') : False := by
  obtain ⟨kd, hkd, hkdd⟩ := hd
  rcases hn.cases with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl, hk⟩ | ⟨_, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, rfl⟩ <;>
    (try rcases hk with rfl | rfl | rfl | rfl | rfl) <;>
    cases h <;> simp_all [RExpr.done, vmStride, storeLhs, compoundLhs] <;>
    first
    | (rename_i hi; exact hp _ (List.mem_of_getElem? hi) _ _ rfl)
    | (rcases hkd with rfl | rfl <;> simp [RExpr.done] at hkdd)
    | (subst hkd; simp [RExpr.done] at hkdd)
    | skip

/-- A spine node is inert if it steps in every memory where it is in the slice. -/
theorem inert_spine {L : Linked} {a : Act} {m : Mem} {n : ExprNode} {ty : QualType} {kids : List RExpr}
    (hn : SpineNode n)
    (hsl : ∀ m₁, RedInSlice L.target (L.enums a.unit) (.op n ty kids) → ∃ r' m', Red ⟨L, a⟩ (.op n ty kids) m₁ r' m') :
    Inert L a m (.op n ty kids) := by
  rcases hn.cases with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl, hk⟩ | ⟨_, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, rfl⟩ <;>
    (try rcases hk with rfl | rfl | rfl | rfl | rfl) <;>
  exact {
    notBuiltin := rfl
    notCall := by intro _ _ _ _ _ _ he; cases he
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intro _ _ _ he; cases he; simp [AggNodeIn]
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed _ hs hno => exact hno (hsl _ hs)
      | picked _ _ _ hs hno => exact hno (hsl _ hs)
      | bitField _ hbf => cases hbf
      | _ => simp_all [NullptrRedex, accessed, bfAccessed, vaAccessed, compoundLhs]
    slice := fun hs => hsl _ hs }

/-- A spine node with an operand not done is inert. -/
theorem inert_spine_notDone {L : Linked} {a : Act} {m : Mem} {n : ExprNode} {ty : QualType} {kids : List RExpr}
    (hn : SpineNode n) (hd : ∃ kd ∈ kids, kd.done = none) : Inert L a m (.op n ty kids) := by
  refine inert_spine hn fun m₁ hs => ?_
  obtain ⟨kd, hkd, hkdd⟩ := hd
  simp only [RedInSlice] at hs
  have := hs.1 kd hkd
  simp [hkdd] at this

/-- The unfolding of a spine node's source. -/
theorem red_src_spine {X : Ctx} {n : ExprNode} {ty : QualType} {cat : ValueCat} {l : SrcPos} {m m' : Mem} {x : RExpr}
    (hn : SpineNode n) (h : Red X (.src (.mk n ty cat l)) m x m') :
    ∃ es, kidsOf n = some es ∧ x = .op n ty (es.map .src) ∧ m' = m := by
  rcases hn.cases with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl, hk⟩ | ⟨_, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, rfl⟩ <;>
    (try rcases hk with rfl | rfl | rfl | rfl | rfl) <;>
  cases h <;> first | exact ⟨_, ‹_›, rfl, rfl⟩ | simp_all [vmKids]



/-- **The call subtree's root**: the call's source, or its node (its operands partly
evaluated). Every state the run reaches from the source has this root, so it is never a
pending store (`Red.pendLift` does not lift out of a call's operands). -/
def TopCall (f : Ast.Expr) (es : Array Ast.Expr) (fty : FunType) (gen : Bool) (ty : QualType) (cat : ValueCat)
    (l : SrcPos) (k : RExpr) : Prop :=
  k = .src (callGE f es fty gen ty cat l) ∨ ∃ kids, k = .op (.call f es fty gen) ty kids

theorem TopCall.notPend {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType}
    {cat : ValueCat} {l : SrcPos} {k : RExpr} (h : TopCall f es fty gen ty cat l k) : NotPend k := by
  rcases h with rfl | ⟨_, rfl⟩ <;> simp [NotPend]

theorem TopCall.step {X : Ctx} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType}
    {cat : ValueCat} {l : SrcPos} {k r₀ x k' : RExpr} {m m' : Mem} (h : TopCall f es fty gen ty cat l k)
    (hp : Plug k r₀ x k') (hr : Red X r₀ m x m') : TopCall f es fty gen ty cat l k' := by
  rcases h with rfl | ⟨kids, rfl⟩
  · obtain ⟨rfl, rfl⟩ := plug_src hp
    exact .inr ⟨_, (red_call_src hr).1⟩
  · cases hp with
    | here => cases hr <;> simp_all [liftThrough, vmStride, storeLhs, compoundLhs]
    | kid _ _ => exact .inr ⟨_, rfl⟩


section
variable {X : Ctx} {m₀ M : Mem} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {tyg : QualType}
  {catg : ValueCat} {lg : SrcPos}

theorem NestSibs.noCall {x : Ast.Expr} (h : NestSibs X m₀ (callGE f es fty gen tyg catg lg) x) : NoCall x = false := by
  induction h <;> simp_all [NoCall, VerifiedCC.Logic.NoCall.exprNC, VerifiedCC.Logic.NoCall.nodeNC]

theorem NestStable.noCall {x : Ast.Expr} (h : NestStable X m₀ M (callGE f es fty gen tyg catg lg) x) :
    NoCall x = false := by
  induction h <;> simp_all [NoCall, VerifiedCC.Logic.NoCall.exprNC, VerifiedCC.Logic.NoCall.nodeNC]

end

theorem ValsAgree.symm {X : Ctx} {m m' : Mem} {e : Ast.Expr} (h : ValsAgree X m' m e) : ValsAgree X m m' e :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

section
variable {L : Linked} {a : Act} {m₀ : Mem} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool}
  {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {vs : List Val}

/-- **The innermost state before the call returns**: a spine source not unfolded yet (only in
`m₀`), or the call subtree's run, from its root. -/
def Hpre (R : CallRun L a m₀ f es fty gen tyg catg lg bg vs) (M : Mem) (x : Ast.Expr) (k : RExpr) : Prop :=
  (k = .src x ∧ OneCall (callGE f es fty gen tyg catg lg) x ∧ x ≠ callGE f es fty gen tyg catg lg ∧
    NestSibs ⟨L, a⟩ m₀ (callGE f es fty gen tyg catg lg) x ∧ AsgFree x = true ∧
    (∀ M', R.Rel M' → NestStable ⟨L, a⟩ m₀ M' (callGE f es fty gen tyg catg lg) x) ∧ M = m₀) ∨
  (x = callGE f es fty gen tyg catg lg ∧ R.R M k ∧ TopCall f es fty gen tyg catg lg k)

/-- **A sibling before the call returns**: partly evaluated at `m₀`, with no call, and with the
same values in every memory of the run. -/
def Spre (R : CallRun L a m₀ f es fty gen tyg catg lg bg vs) (b : Ast.Expr) (kb : RExpr) : Prop :=
  PE ⟨L, a⟩ m₀ b kb ∧ NoCall b = true ∧ (∀ M', R.Rel M' → AllSub (ValsAgree ⟨L, a⟩ M' m₀) b) ∧
    (pureVal ⟨L, a⟩ m₀ b).isSome

variable (R : CallRun L a m₀ f es fty gen tyg catg lg bg vs)

theorem Hpre.done {M : Mem} {x : Ast.Expr} {k : RExpr} (h : Hpre R M x k) : k.done = none := by
  rcases h with ⟨rfl, -⟩ | ⟨-, hR, -⟩
  · rfl
  · exact R.done _ _ hR

theorem Hpre.notPend {M : Mem} {x : Ast.Expr} {k : RExpr} (h : Hpre R M x k) : NotPend k := by
  rcases h with ⟨rfl, -⟩ | ⟨-, -, ht⟩
  · simp [NotPend]
  · exact ht.notPend

theorem Hpre.reads {M : Mem} {x : Ast.Expr} {k : RExpr} (h : Hpre R M x k) : Reads k.touched := by
  rcases h with ⟨rfl, -⟩ | ⟨-, hR, -⟩
  · exact reads_nil
  · exact R.reads _ _ hR

theorem Hpre.rmwOpen {M : Mem} {x : Ast.Expr} {k : RExpr} (h : Hpre R M x k) : k.rmwOpen = false := by
  rcases h with ⟨rfl, -⟩ | ⟨-, hR, -⟩
  · rfl
  · exact R.rmwOpen _ _ hR

theorem Spre.reads {b : Ast.Expr} {kb : RExpr} (h : Spre R b kb) : Reads kb.touched := h.1.reads

/-- The state of an operand just unfolded: the call's source starts the run; another spine
source waits. -/
theorem Hpre.of_src {x : Ast.Expr} (hO : OneCall (callGE f es fty gen tyg catg lg) x)
    (hs : NestSibs ⟨L, a⟩ m₀ (callGE f es fty gen tyg catg lg) x) (ha : AsgFree x = true)
    (hst : ∀ M', R.Rel M' → NestStable ⟨L, a⟩ m₀ M' (callGE f es fty gen tyg catg lg) x) :
    Hpre R m₀ x (.src x) := by
  by_cases hx : x = callGE f es fty gen tyg catg lg
  · subst hx; exact .inr ⟨rfl, R.init, .inl rfl⟩
  · exact .inl ⟨rfl, hO, hx, hs, ha, hst, rfl⟩

/-- A sibling just unfolded. -/
theorem Spre.of_src {b : Ast.Expr} (hb : (pureVal ⟨L, a⟩ m₀ b).isSome) (hnc : NoCall b = true)
    (hst : ∀ M', R.Rel M' → AllSub (ValsAgree ⟨L, a⟩ M' m₀) b) : Spre R b (.src b) :=
  ⟨.src (.inl hb), hnc, hst, hb⟩

/-- **The unfolding of a spine source** keeps the context's shape and lowers `μ`. -/
theorem Hpre.unfold {S : Ast.Expr → RExpr → Prop} (hS : ∀ b kb, Spre R b kb → S b kb) {x : Ast.Expr}
    (hO : OneCall (callGE f es fty gen tyg catg lg) x) (hx : x ≠ callGE f es fty gen tyg catg lg)
    (hs : NestSibs ⟨L, a⟩ m₀ (callGE f es fty gen tyg catg lg) x) (ha : AsgFree x = true)
    (hst : ∀ M', R.Rel M' → NestStable ⟨L, a⟩ m₀ M' (callGE f es fty gen tyg catg lg) x) {r' : RExpr} {M' : Mem}
    (hr : Red ⟨L, a⟩ (.src x) m₀ r' M') : M' = m₀ ∧ NT (Hpre R m₀) S x r' ∧ μ r' < μ (.src x) := by
  cases hO with
  | here => exact (hx rfl).elim
  | unary hO =>
    obtain ⟨es', hk, rfl, hm⟩ := red_src_spine (n := .unary _ _ _) trivial hr
    subst M'
    simp [kidsOf] at hk; subst hk
    refine ⟨rfl, .unary (.inner (Hpre.of_src R hO ?_ (by simpa [AsgFree] using ha) ?_)), by simp [μ, μl, esz]⟩
    · cases hs; assumption
    · intro M' hM'; cases hst M' hM'; assumption
  | logNot hO =>
    obtain ⟨es', hk, rfl, hm⟩ := red_src_spine (n := .logNot _) trivial hr
    subst M'
    simp [kidsOf] at hk; subst hk
    refine ⟨rfl, .logNot (.inner (Hpre.of_src R hO ?_ (by simpa [AsgFree] using ha) ?_)), by simp [μ, μl, esz]⟩
    · cases hs; assumption
    · intro M' hM'; cases hst M' hM'; assumption
  | conv hk₀ hO =>
    obtain ⟨es', hk, rfl, hm⟩ := red_src_spine (n := .conv _ _ _ _ _) hk₀ hr
    subst M'
    simp [kidsOf] at hk; subst hk
    refine ⟨rfl, .conv hk₀ (.inner (Hpre.of_src R hO ?_ (by simpa [AsgFree] using ha) ?_)), by simp [μ, μl, esz]⟩
    · cases hs; assumption
    · intro M' hM'; cases hst M' hM'; assumption
  | @arithL o kd a₁ b₁ fe ty cat l hO hnc =>
    obtain ⟨es', hk, rfl, hm⟩ := red_src_spine (n := .arith _ _ _ _ _) trivial hr
    subst M'
    simp [kidsOf] at hk; subst hk
    have hsa : NestSibs ⟨L, a⟩ m₀ (callGE f es fty gen tyg catg lg) a₁ ∧ (pureVal ⟨L, a⟩ m₀ b₁).isSome := by
      cases hs with
      | arithL h1 h2 => exact ⟨h1, h2⟩
      | arithR _ h2 => simp [h2.noCall] at hnc
    have hsta : ∀ M', R.Rel M' → NestStable ⟨L, a⟩ m₀ M' (callGE f es fty gen tyg catg lg) a₁ ∧
        AllSub (ValsAgree ⟨L, a⟩ M' m₀) b₁ := by
      intro M' hM'
      cases hst M' hM' with
      | arithL h1 h2 => exact ⟨h1, h2⟩
      | arithR _ h2 => simp [h2.noCall] at hnc
    refine ⟨rfl, .arithL (.inner (Hpre.of_src R hO hsa.1 (by simp [AsgFree] at ha; exact ha.1)
      fun M' h => (hsta M' h).1)) (hS _ _ (Spre.of_src R hsa.2 hnc fun M' h => (hsta M' h).2)), by simp [μ, μl, esz]⟩
  | @arithR o kd a₁ b₁ fe ty cat l hnc hO =>
    obtain ⟨es', hk, rfl, hm⟩ := red_src_spine (n := .arith _ _ _ _ _) trivial hr
    subst M'
    simp [kidsOf] at hk; subst hk
    have hsa : (pureVal ⟨L, a⟩ m₀ a₁).isSome ∧ NestSibs ⟨L, a⟩ m₀ (callGE f es fty gen tyg catg lg) b₁ := by
      cases hs with
      | arithR h1 h2 => exact ⟨h1, h2⟩
      | arithL h1 _ => simp [h1.noCall] at hnc
    have hsta : ∀ M', R.Rel M' → AllSub (ValsAgree ⟨L, a⟩ M' m₀) a₁ ∧
        NestStable ⟨L, a⟩ m₀ M' (callGE f es fty gen tyg catg lg) b₁ := by
      intro M' hM'
      cases hst M' hM' with
      | arithR h1 h2 => exact ⟨h1, h2⟩
      | arithL h1 _ => simp [h1.noCall] at hnc
    refine ⟨rfl, .arithR (hS _ _ (Spre.of_src R hsa.1 hnc fun M' h => (hsta M' h).1))
      (.inner (Hpre.of_src R hO hsa.2 (by simp [AsgFree] at ha; exact ha.2) fun M' h => (hsta M' h).2)),
      by simp [μ, μl, esz]⟩
  | @cmpL o kd a₁ b₁ fe ty cat l hO hnc =>
    obtain ⟨es', hk, rfl, hm⟩ := red_src_spine (n := .cmp _ _ _ _ _) trivial hr
    subst M'
    simp [kidsOf] at hk; subst hk
    have hsa : NestSibs ⟨L, a⟩ m₀ (callGE f es fty gen tyg catg lg) a₁ ∧ (pureVal ⟨L, a⟩ m₀ b₁).isSome := by
      cases hs with
      | cmpL h1 h2 => exact ⟨h1, h2⟩
      | cmpR _ h2 => simp [h2.noCall] at hnc
    have hsta : ∀ M', R.Rel M' → NestStable ⟨L, a⟩ m₀ M' (callGE f es fty gen tyg catg lg) a₁ ∧
        AllSub (ValsAgree ⟨L, a⟩ M' m₀) b₁ := by
      intro M' hM'
      cases hst M' hM' with
      | cmpL h1 h2 => exact ⟨h1, h2⟩
      | cmpR _ h2 => simp [h2.noCall] at hnc
    refine ⟨rfl, .cmpL (.inner (Hpre.of_src R hO hsa.1 (by simp [AsgFree] at ha; exact ha.1)
      fun M' h => (hsta M' h).1)) (hS _ _ (Spre.of_src R hsa.2 hnc fun M' h => (hsta M' h).2)), by simp [μ, μl, esz]⟩
  | @cmpR o kd a₁ b₁ fe ty cat l hnc hO =>
    obtain ⟨es', hk, rfl, hm⟩ := red_src_spine (n := .cmp _ _ _ _ _) trivial hr
    subst M'
    simp [kidsOf] at hk; subst hk
    have hsa : (pureVal ⟨L, a⟩ m₀ a₁).isSome ∧ NestSibs ⟨L, a⟩ m₀ (callGE f es fty gen tyg catg lg) b₁ := by
      cases hs with
      | cmpR h1 h2 => exact ⟨h1, h2⟩
      | cmpL h1 _ => simp [h1.noCall] at hnc
    have hsta : ∀ M', R.Rel M' → AllSub (ValsAgree ⟨L, a⟩ M' m₀) a₁ ∧
        NestStable ⟨L, a⟩ m₀ M' (callGE f es fty gen tyg catg lg) b₁ := by
      intro M' hM'
      cases hst M' hM' with
      | cmpR h1 h2 => exact ⟨h1, h2⟩
      | cmpL h1 _ => simp [h1.noCall] at hnc
    refine ⟨rfl, .cmpR (hS _ _ (Spre.of_src R hsa.1 hnc fun M' h => (hsta M' h).1))
      (.inner (Hpre.of_src R hO hsa.2 (by simp [AsgFree] at ha; exact ha.2) fun M' h => (hsta M' h).2)),
      by simp [μ, μl, esz]⟩
  | asg => simp [AsgFree] at ha

end


section
variable {L : Linked} {a : Act} {m₀ : Mem} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool}
  {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {vs : List Val}
  (R : CallRun L a m₀ f es fty gen tyg catg lg bg vs)

theorem Spre.notPend {b : Ast.Expr} {kb : RExpr} (h : Spre R b kb) : NotPend kb :=
  fun _ _ he => by subst he; exact h.1.not_pend

/-- A sibling's step: in the memory of the run, which leaves it unchanged. -/
theorem Spre.step {M : Mem} (hrel : R.Rel M) {b : Ast.Expr} {kb r₀ x kb' : RExpr} {M' : Mem} (h : Spre R b kb)
    (hp : Plug kb r₀ x kb') (hr : Red ⟨L, a⟩ r₀ M x M') : M' = M ∧ Spre R b kb' ∧ μ kb' < μ kb := by
  have hag := h.2.2.1 M hrel
  obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red (h.1.agree hag) hp hr
  exact ⟨rfl, ⟨hpe'.agree fun e₀ he₀ => (hag e₀ he₀).symm, h.2.1, h.2.2.1, h.2.2.2⟩, hlt⟩

/-- **A step of the context before the call returns** keeps its shape and lowers `μ`. -/
theorem NT.pre_step {M : Mem} (hrel : R.Rel M) {e : Ast.Expr} {k : RExpr} (h : NT (Hpre R M) (Spre R) e k)
    {r₀ x k' : RExpr} {M' : Mem} (hp : Plug k r₀ x k') (hin : Inert L a M r₀) (hr : Red ⟨L, a⟩ r₀ M x M') :
    R.Rel M' ∧ NT (Hpre R M') (Spre R) e k' ∧ μ k' < μ k := by
  have hpn := fun {e k} (h : NT (Hpre R M) (Spre R) e k) => h.notPend (fun _ _ h => Hpre.notPend R h)
  have hdn := fun {e k} (h : NT (Hpre R M) (Spre R) e k) => h.done (fun _ _ h => Hpre.done R h)
  induction h generalizing r₀ x k' with
  | inner h =>
    rcases h with ⟨rfl, hO, hx, hs, ha, hst, rfl⟩ | ⟨rfl, hR, ht⟩
    · obtain ⟨rfl, rfl⟩ := plug_src hp
      obtain ⟨rfl, hnt, hlt⟩ := Hpre.unfold R (fun _ _ h => h) hO hx hs ha hst hr
      exact ⟨hrel, hnt, hlt⟩
    · obtain ⟨hR', hlt⟩ := R.step _ _ _ _ _ _ hR hp hin hr
      exact ⟨R.rel _ _ hR', .inner (.inr ⟨rfl, hR', ht.step hp hr⟩), hlt⟩
  | unary h ih =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact (red_spine_notDone (n := .unary _ _ _) trivial (by simpa using hpn h) ⟨_, by simp, hdn h⟩ hr).elim
    · obtain ⟨h1, h2, h3⟩ := ih hp₁ hin hr
      exact ⟨h1, .unary h2, by simp [μ, μl]; omega⟩
  | logNot h ih =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact (red_spine_notDone (n := .logNot _) trivial (by simpa using hpn h) ⟨_, by simp, hdn h⟩ hr).elim
    · obtain ⟨h1, h2, h3⟩ := ih hp₁ hin hr
      exact ⟨h1, .logNot h2, by simp [μ, μl]; omega⟩
  | conv hc h ih =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact (red_spine_notDone (n := .conv _ _ _ _ _) hc (by simpa using hpn h) ⟨_, by simp, hdn h⟩ hr).elim
    · obtain ⟨h1, h2, h3⟩ := ih hp₁ hin hr
      exact ⟨h1, .conv hc h2, by simp [μ, μl]; omega⟩
  | arithL h hb ih =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact (red_spine_notDone (n := .arith _ _ _ _ _) trivial (by simpa using ⟨hpn h, hb.notPend R⟩)
        ⟨_, by simp, hdn h⟩ hr).elim
    · obtain ⟨h1, h2, h3⟩ := ih hp₁ hin hr
      exact ⟨h1, .arithL h2 hb, by simp [μ, μl]; omega⟩
    · obtain ⟨rfl, h2, h3⟩ := hb.step R hrel hp₁ hr
      exact ⟨hrel, .arithL h h2, by simp [μ, μl]; omega⟩
  | arithR ha h ih =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact (red_spine_notDone (n := .arith _ _ _ _ _) trivial (by simpa using ⟨ha.notPend R, hpn h⟩)
        ⟨_, by simp, hdn h⟩ hr).elim
    · obtain ⟨rfl, h2, h3⟩ := ha.step R hrel hp₁ hr
      exact ⟨hrel, .arithR h2 h, by simp [μ, μl]; omega⟩
    · obtain ⟨h1, h2, h3⟩ := ih hp₁ hin hr
      exact ⟨h1, .arithR ha h2, by simp [μ, μl]; omega⟩
  | cmpL h hb ih =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact (red_spine_notDone (n := .cmp _ _ _ _ _) trivial (by simpa using ⟨hpn h, hb.notPend R⟩)
        ⟨_, by simp, hdn h⟩ hr).elim
    · obtain ⟨h1, h2, h3⟩ := ih hp₁ hin hr
      exact ⟨h1, .cmpL h2 hb, by simp [μ, μl]; omega⟩
    · obtain ⟨rfl, h2, h3⟩ := hb.step R hrel hp₁ hr
      exact ⟨hrel, .cmpL h h2, by simp [μ, μl]; omega⟩
  | cmpR ha h ih =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact (red_spine_notDone (n := .cmp _ _ _ _ _) trivial (by simpa using ⟨ha.notPend R, hpn h⟩)
        ⟨_, by simp, hdn h⟩ hr).elim
    · obtain ⟨rfl, h2, h3⟩ := ha.step R hrel hp₁ hr
      exact ⟨hrel, .cmpR h2 h, by simp [μ, μl]; omega⟩
    · obtain ⟨h1, h2, h3⟩ := ih hp₁ hin hr
      exact ⟨h1, .cmpR ha h2, by simp [μ, μl]; omega⟩

end


section
variable {H S : Ast.Expr → RExpr → Prop}

theorem getElem?_pair {k kb y : RExpr} {i : Nat} (h : [k, kb][i]? = some y) : (i = 0 ∧ y = k) ∨ (i = 1 ∧ y = kb) := by
  match i, h with
  | 0, h => simp at h; exact .inl ⟨rfl, h.symm⟩
  | 1, h => simp at h; exact .inr ⟨rfl, h.symm⟩
  | n + 2, h => simp at h

theorem getElem?_one {k y : RExpr} {i : Nat} (h : [k][i]? = some y) : i = 0 ∧ y = k := by
  match i, h with
  | 0, h => simp at h; exact ⟨rfl, h.symm⟩
  | n + 1, h => simp at h

/-- **The positions of a context partly evaluated**: in the innermost state (the context is
rebuilt around any new innermost state), a spine node over an operand of the context, or in a
sibling. -/
theorem NT.plug_cases {e : Ast.Expr} {k r₀ x k' : RExpr} (h : NT H S e k) (hp : Plug k r₀ x k') :
    (∃ x₀ k₀ k₀', H x₀ k₀ ∧ Plug k₀ r₀ x k₀' ∧ ∀ H' : Ast.Expr → RExpr → Prop, H' x₀ k₀' → NT H' S e k') ∨
    (∃ n ty kids, r₀ = .op n ty kids ∧ SpineNode n ∧ ∃ kd ∈ kids, ∃ e₁, NT H S e₁ kd) ∨
    (∃ b kb kb', S b kb ∧ Plug kb r₀ x kb') := by
  induction h generalizing r₀ x k' with
  | inner h => exact .inl ⟨_, _, _, h, hp, fun _ h' => .inner h'⟩
  | unary h ih =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact .inr (.inl ⟨_, _, _, rfl, trivial, _, by simp, _, h⟩)
    · rcases ih hp₁ with ⟨x₀, k₀, k₀', h1, h2, h3⟩ | h | h
      · exact .inl ⟨x₀, k₀, k₀', h1, h2, fun H' h' => .unary (h3 H' h')⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  | logNot h ih =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact .inr (.inl ⟨_, _, _, rfl, trivial, _, by simp, _, h⟩)
    · rcases ih hp₁ with ⟨x₀, k₀, k₀', h1, h2, h3⟩ | h | h
      · exact .inl ⟨x₀, k₀, k₀', h1, h2, fun H' h' => .logNot (h3 H' h')⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  | conv hc h ih =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact .inr (.inl ⟨_, _, _, rfl, hc, _, by simp, _, h⟩)
    · rcases ih hp₁ with ⟨x₀, k₀, k₀', h1, h2, h3⟩ | h | h
      · exact .inl ⟨x₀, k₀, k₀', h1, h2, fun H' h' => .conv hc (h3 H' h')⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  | arithL h hb ih =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact .inr (.inl ⟨_, _, _, rfl, trivial, _, by simp, _, h⟩)
    · rcases ih hp₁ with ⟨x₀, k₀, k₀', h1, h2, h3⟩ | h | h
      · exact .inl ⟨x₀, k₀, k₀', h1, h2, fun H' h' => .arithL (h3 H' h') hb⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · exact .inr (.inr ⟨_, _, _, hb, hp₁⟩)
  | arithR ha h ih =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact .inr (.inl ⟨_, _, _, rfl, trivial, _, by simp, _, h⟩)
    · exact .inr (.inr ⟨_, _, _, ha, hp₁⟩)
    · rcases ih hp₁ with ⟨x₀, k₀, k₀', h1, h2, h3⟩ | h | h
      · exact .inl ⟨x₀, k₀, k₀', h1, h2, fun H' h' => .arithR ha (h3 H' h')⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  | cmpL h hb ih =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact .inr (.inl ⟨_, _, _, rfl, trivial, _, by simp, _, h⟩)
    · rcases ih hp₁ with ⟨x₀, k₀, k₀', h1, h2, h3⟩ | h | h
      · exact .inl ⟨x₀, k₀, k₀', h1, h2, fun H' h' => .cmpL (h3 H' h') hb⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · exact .inr (.inr ⟨_, _, _, hb, hp₁⟩)
  | cmpR ha h ih =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact .inr (.inl ⟨_, _, _, rfl, trivial, _, by simp, _, h⟩)
    · exact .inr (.inr ⟨_, _, _, ha, hp₁⟩)
    · rcases ih hp₁ with ⟨x₀, k₀, k₀', h1, h2, h3⟩ | h | h
      · exact .inl ⟨x₀, k₀, k₀', h1, h2, fun H' h' => .cmpR ha (h3 H' h')⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)

/-- The same for the positions a call returns to. -/
theorem NT.plugRet_cases {e : Ast.Expr} {k r₀ x k' : RExpr} (h : NT H S e k) (hp : PlugRet k r₀ x k') :
    (∃ x₀ k₀ k₀', H x₀ k₀ ∧ PlugRet k₀ r₀ x k₀' ∧ ∀ H' : Ast.Expr → RExpr → Prop, H' x₀ k₀' → NT H' S e k') ∨
    (∃ n ty kids, r₀ = .op n ty kids ∧ SpineNode n ∧ ∃ kd ∈ kids, ∃ e₁, NT H S e₁ kd) ∨
    (∃ b kb kb', S b kb ∧ PlugRet kb r₀ x kb') := by
  induction h generalizing r₀ x k' with
  | inner h => exact .inl ⟨_, _, _, h, hp, fun _ h' => .inner h'⟩
  | unary h ih | logNot h ih =>
    cases hp with
    | here => exact .inr (.inl ⟨_, _, _, rfl, trivial, _, by simp, _, h⟩)
    | kid hi hp₁ =>
      obtain ⟨rfl, rfl⟩ := getElem?_one hi
      rcases ih hp₁ with ⟨x₀, k₀, k₀', h1, h2, h3⟩ | h | h
      · first
        | exact .inl ⟨x₀, k₀, k₀', h1, h2, fun H' h' => .unary (h3 H' h')⟩
        | exact .inl ⟨x₀, k₀, k₀', h1, h2, fun H' h' => .logNot (h3 H' h')⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  | conv hc h ih =>
    cases hp with
    | here => exact .inr (.inl ⟨_, _, _, rfl, hc, _, by simp, _, h⟩)
    | kid hi hp₁ =>
      obtain ⟨rfl, rfl⟩ := getElem?_one hi
      rcases ih hp₁ with ⟨x₀, k₀, k₀', h1, h2, h3⟩ | h | h
      · exact .inl ⟨x₀, k₀, k₀', h1, h2, fun H' h' => .conv hc (h3 H' h')⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  | arithL h hb ih | cmpL h hb ih =>
    cases hp with
    | here => exact .inr (.inl ⟨_, _, _, rfl, trivial, _, by simp, _, h⟩)
    | kid hi hp₁ =>
      rcases getElem?_pair hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih hp₁ with ⟨x₀, k₀, k₀', h1, h2, h3⟩ | h | h
        · first
          | exact .inl ⟨x₀, k₀, k₀', h1, h2, fun H' h' => .arithL (h3 H' h') hb⟩
          | exact .inl ⟨x₀, k₀, k₀', h1, h2, fun H' h' => .cmpL (h3 H' h') hb⟩
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · exact .inr (.inr ⟨_, _, _, hb, hp₁⟩)
  | arithR ha h ih | cmpR ha h ih =>
    cases hp with
    | here => exact .inr (.inl ⟨_, _, _, rfl, trivial, _, by simp, _, h⟩)
    | kid hi hp₁ =>
      rcases getElem?_pair hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inr ⟨_, _, _, ha, hp₁⟩)
      · rcases ih hp₁ with ⟨x₀, k₀, k₀', h1, h2, h3⟩ | h | h
        · first
          | exact .inl ⟨x₀, k₀, k₀', h1, h2, fun H' h' => .arithR ha (h3 H' h')⟩
          | exact .inl ⟨x₀, k₀, k₀', h1, h2, fun H' h' => .cmpR ha (h3 H' h')⟩
        · exact .inr (.inl h)
        · exact .inr (.inr h)

end


section
variable {L : Linked} {a : Act} {m₀ : Mem} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool}
  {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {vs : List Val}
  (R : CallRun L a m₀ f es fty gen tyg catg lg bg vs)

/-- The only call node with its operands done is the ready call, in the call subtree. -/
theorem NT.pre_pos {M : Mem} {e : Ast.Expr} {k : RExpr} (h : NT (Hpre R M) (Spre R) e k) :
    ∀ fn args fty' gen' ty' kids x e', Plug k (.op (.call fn args fty' gen') ty' kids) x e' →
      (∀ kd ∈ kids, kd.done.isSome) → ∃ fn'' gen'' ty'' fpf kas, Reads fpf ∧ ArgVals kas vs ∧
        RExpr.op (.call fn args fty' gen') ty' kids = .op (.call fn'' es fty gen'') ty'' (.val (.ptr (.blk bg 0 .whole)) fpf :: kas) := by
  intro fn args fty' gen' ty' kids y e' hp hkd
  rcases h.plug_cases hp with ⟨x₀, k₀, k₀', hH, hp₀, -⟩ | ⟨n, ty, kids', he, hn, -⟩ | ⟨b, kb, kb', hb, hp₁⟩
  · rcases hH with ⟨rfl, -⟩ | ⟨-, hR, -⟩
    · cases (plug_src hp₀).1
    · obtain ⟨-, fpf, kas, hrf, hav, rfl⟩ := R.call_pos _ _ _ _ _ _ _ _ _ _ hR hp₀ hkd
      rcases readyG_plug hav hp₀ with ⟨he, -⟩ | ⟨_, _, he⟩
      · exact ⟨_, _, _, fpf, kas, hrf, hav, he⟩
      · cases he
  · cases he; simp [SpineNode] at hn
  · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hb.1; cases he₀

/-- Every position before the call returns is inert or the call. -/
theorem NT.pre_inert {M : Mem} (hrel : R.Rel M) {e : Ast.Expr} {k : RExpr} (h : NT (Hpre R M) (Spre R) e k)
    {r₀ x k' : RExpr} (hp : Plug k r₀ x k') : InertOrCall L a M r₀ := by
  rcases h.plug_cases hp with ⟨x₀, k₀, k₀', hH, hp₀, -⟩ | ⟨n, ty, kids, rfl, hn, kd, hkd, e₁, hkd'⟩ | ⟨b, kb, kb', hb, hp₁⟩
  · rcases hH with ⟨rfl, hO, -⟩ | ⟨-, hR, -⟩
    · obtain ⟨rfl, -⟩ := plug_src hp₀
      exact .inl (inert_src fun xs body v ty cat loc he => by subst he; cases hO)
    · exact (R.redexes _ _ hR).plug _ _ _ hp₀
  · exact .inl (inert_spine_notDone hn ⟨kd, hkd, hkd'.done fun _ _ h => Hpre.done R h⟩)
  · exact .inl (PE.inert_agree (hb.2.2.1 M hrel) hb.1 hp₁)

theorem NT.pre_inertRet {M : Mem} (hrel : R.Rel M) {e : Ast.Expr} {k : RExpr} (h : NT (Hpre R M) (Spre R) e k)
    {r₀ x k' : RExpr} (hp : PlugRet k r₀ x k') : InertOrCall L a M r₀ := by
  rcases h.plugRet_cases hp with ⟨x₀, k₀, k₀', hH, hp₀, -⟩ | ⟨n, ty, kids, rfl, hn, kd, hkd, e₁, hkd'⟩ |
    ⟨b, kb, kb', hb, hp₁⟩
  · rcases hH with ⟨rfl, hO, -⟩ | ⟨-, hR, -⟩
    · obtain ⟨rfl, -⟩ := plugRet_src hp₀
      exact .inl (inert_src fun xs body v ty cat loc he => by subst he; cases hO)
    · exact (R.redexes _ _ hR).plugRet _ _ _ hp₀
  · exact .inl (inert_spine_notDone hn ⟨kd, hkd, hkd'.done fun _ _ h => Hpre.done R h⟩)
  · exact .inl (PE.inertRet_agree (hb.2.2.1 M hrel) hb.1 hp₁)

/-- Before the call returns, there is a step inside, or the call is ready. -/
theorem NT.pre_progress {M : Mem} {e : Ast.Expr} {k : RExpr} (h : NT (Hpre R M) (Spre R) e k) :
    (∃ r₀ x k' M', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ M x M') ∨
      ∃ fpf kas x k', Reads fpf ∧ ArgVals kas vs ∧ Plug k (readyG f es fty gen tyg bg fpf kas) x k' := by
  induction h with
  | inner h =>
    rcases h with ⟨rfl, hO, hx, -⟩ | ⟨rfl, hR, -⟩
    · cases hO with
      | here => exact (hx rfl).elim
      | _ => exact .inl ⟨_, _, _, M, .here, rfl, .unfold rfl⟩
    · rcases R.progress _ _ hR with h | ⟨fpf, kas, hrf, hav, rfl⟩
      · exact .inl h
      · exact .inr ⟨fpf, kas, .hole [], _, hrf, hav, .here⟩
  | unary _ ih | logNot _ ih | conv _ _ ih | arithL _ _ ih | cmpL _ _ ih =>
    rcases ih with ⟨r₀, x, k', M', hp, hb, hr⟩ | ⟨fpf, kas, x, k', hrf, hav, hp⟩
    · exact .inl ⟨r₀, x, _, M', .kid (i := 0) rfl hp, hb, hr⟩
    · exact .inr ⟨fpf, kas, x, _, hrf, hav, .kid (i := 0) rfl hp⟩
  | arithR _ _ ih | cmpR _ _ ih =>
    rcases ih with ⟨r₀, x, k', M', hp, hb, hr⟩ | ⟨fpf, kas, x, k', hrf, hav, hp⟩
    · exact .inl ⟨r₀, x, _, M', .kid (i := 1) rfl hp, hb, hr⟩
    · exact .inr ⟨fpf, kas, x, _, hrf, hav, .kid (i := 1) rfl hp⟩

end


theorem Wrap.μ_lt : ∀ (w : Wrap) {k k' : RExpr}, μ k' < μ k → μ (w.plug k') < μ (w.plug k)
  | [], _, _, h => h
  | f :: w, k, k', h => Wrap.μ_lt w (by cases f <;> simp [WFrame.fill, μ, μl] <;> omega)

section
variable {L : Linked} {a : Act} {m₀ : Mem} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool}
  {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {vs : List Val}
  (R : CallRun L a m₀ f es fty gen tyg catg lg bg vs)

/-- The ready calls under the wrapper are the call. -/
theorem NT.pre_posW {wr : Wrap} (hw : wr.PendFree) {M : Mem} {e : Ast.Expr} {k : RExpr}
    (h : NT (Hpre R M) (Spre R) e k) :
    ∀ fn args fty' gen' ty' kids x e', Plug (wr.plug k) (.op (.call fn args fty' gen') ty' kids) x e' →
      (∀ kd ∈ kids, kd.done.isSome) → ∃ fn'' gen'' ty'' fpf kas, Reads fpf ∧ ArgVals kas vs ∧
        RExpr.op (.call fn args fty' gen') ty' kids = .op (.call fn'' es fty gen'') ty'' (.val (.ptr (.blk bg 0 .whole)) fpf :: kas) := by
  intro fn args fty' gen' ty' kids y e' hp hkd
  rcases wr.plug_inv hw (h.done fun _ _ h => Hpre.done R h) (h.notPend fun _ _ h => Hpre.notPend R h) hp with
    ⟨f', k₁, hf, he, -, -⟩ | ⟨r'', hp', -⟩
  · cases f' <;> first | exact (hf _ rfl).elim | simp [WFrame.fill] at he
  · exact h.pre_pos R _ _ _ _ _ _ _ _ hp' hkd

/-- **Before the call**: every run of the context under the wrapper, from a state of the
context partly evaluated, reaches the callee's entry, the caller's expression the context with
a hole in the call's place. -/
theorem reach_nestEnter {I W : State × List Event → Prop} {K : BlockId → Prop} {E : EnvSpec} {u : Nat}
    {sym : String} {d : FunctionDecl} {b : FunctionBody} {e : Ast.Expr} {wr : Wrap} {c : ExprCont} {kk : Cont}
    {stk : List Frame} {log : List Event} (hc : NotAsm c) (hw : wr.PendFree)
    (hk : ∀ M₁, R.Rel M₁ → CallOK L a u sym d b fty bg es vs M₁)
    (hIK : IKeep I K) {s₀ : State} (hm₀ : memOf s₀ = some m₀) (hI : I (s₀, log)) :
    ∀ M r, (R.Rel M ∧ ∃ k, r = wr.plug k ∧ NT (Hpre R M) (Spre R) e k) →
    Reach (openLTS L E) I W (fun c' => ∃ M₁ k₁ fp, R.Rel M₁ ∧ Reads fp ∧
        NT (fun x k => x = callGE f es fty gen tyg catg lg ∧ k = .hole fp) (Spre R) e k₁ ∧
        c' = (entryState L u d b M₁ vs (.internal (wr.plug k₁) c kk a :: stk), log))
      (.expr r c kk a stk M, log) := by
  refine reach_calls (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M r => R.Rel M ∧ ∃ k, r = wr.plug k ∧ NT (Hpre R M) (Spre R) e k) μ hc ?_ ?_ ?_ ?_ ?_ ?_
  · rintro M r ⟨hrel, k, rfl, h⟩
    exact hIK _ _ log m₀ M hm₀ rfl (Kept.of_blocks (R.rel_blocks M hrel) (R.rel_next M hrel)) hI
      (HeapSame.of_blocks (R.rel_blocks M hrel)).ok
  · rintro M r ⟨hrel, k, rfl, h⟩ hd
    simp [Wrap.plug_done wr (h.done fun _ _ h => Hpre.done R h)] at hd
  · rintro M r ⟨hrel, k, rfl, h⟩ hd
    have hkd := h.done fun _ _ h => Hpre.done R h
    have hkn := h.notPend fun _ _ h => Hpre.notPend R h
    have hnc := wr.not_conflict hw hkd hkn
      (not_exprConflict_of_reads (h.reads (fun _ _ h => Hpre.reads R h) (fun _ _ h => Spre.reads R h)))
    refine ⟨preOK_of_pos (hk M hrel).fn (h.pre_posW R hw), fun r₀ x r' hp => ?_, fun r₀ x r' hp => ?_, hnc, ?_⟩
    · rcases wr.plug_inv hw hkd hkn hp with ⟨f', k₁, hf, rfl, hk₁, -⟩ | ⟨r'', hp', -⟩
      · exact .inl (WFrame.inert_fill hf hk₁)
      · exact h.pre_inert R hrel hp'
    · rcases wr.plugRet_inv hw hkd hkn hp with ⟨f', k₁, hf, rfl, hk₁, -⟩ | ⟨r'', hp', -⟩
      · exact .inl (WFrame.inert_fill hf hk₁)
      · exact h.pre_inertRet R hrel hp'
    · intro fn args fty' gen' ty' kids y e' hp hkd' _
      obtain ⟨fn'', gen'', ty'', fpf, kas, hrf, hav, he⟩ := h.pre_posW R hw _ _ _ _ _ _ _ _ hp hkd'
      rw [he] at hp
      have hkM := hk M hrel
      obtain ⟨s, hs'⟩ := hkM.callee.callStep hkM.fit hkM.agree hkM.ok hkM.fn hkM.pass hrf hp hav
      exact ⟨none, s, hs'⟩
  · rintro M r ⟨hrel, k, rfl, h⟩ hd
    have hkd := h.done fun _ _ h => Hpre.done R h
    have hkn := h.notPend fun _ _ h => Hpre.notPend R h
    have hnc := wr.not_conflict hw hkd hkn
      (not_exprConflict_of_reads (h.reads (fun _ _ h => Hpre.reads R h) (fun _ _ h => Spre.reads R h)))
    rcases h.pre_progress R with ⟨r₀, x, k', M', hp, hb, hr⟩ | ⟨fpf, kas, x, k', hrf, hav, hp⟩
    · exact step_of_red hnc hb (wr.plug_lift hp) hr
    · have hkM := hk M hrel
      obtain ⟨s, hs'⟩ := hkM.callee.callStep hkM.fit hkM.agree hkM.ok hkM.fn hkM.pass hrf (wr.plug_lift hp) hav
      exact ⟨s, .call hnc hs' (wr.plug_rmwOpen hw (h.rmwOpen (fun _ _ h => Hpre.rmwOpen R h)
        fun _ _ h => h.1.rmwOpen))⟩
  · rintro M r ⟨hrel, k, rfl, h⟩ hd r₀ y r' m' hp hin hred
    have hkd := h.done fun _ _ h => Hpre.done R h
    have hkn := h.notPend fun _ _ h => Hpre.notPend R h
    obtain ⟨r'', hp', rfl⟩ := wr.red_inv hw hkd hkn hp hred
    obtain ⟨h1, h2, h3⟩ := h.pre_step R hrel hp' hin hred
    exact ⟨⟨h1, _, rfl, h2⟩, Wrap.μ_lt wr h3⟩
  · rintro M r ⟨hrel, k, rfl, h⟩ hd l' s hcs'
    have hkd := h.done fun _ _ h => Hpre.done R h
    have hkn := h.notPend fun _ _ h => Hpre.notPend R h
    have hkM := hk M hrel
    obtain ⟨rfl, fn, gen', ty', fpf, kas, f', e', hrf, hav, hp, hfr, rfl⟩ :=
      hkM.callee.enter hkM.fit hkM.fn (h.pre_posW R hw) hcs'
    rcases wr.plug_inv hw hkd hkn hp with ⟨f'', k₁, hf, he, -, -⟩ | ⟨r'', hp', rfl⟩
    · cases f'' <;> first | exact (hf _ rfl).elim | simp [WFrame.fill] at he
    rcases h.plug_cases hp' with ⟨x₀, k₀, k₀', hH, hp₀, hre⟩ | ⟨n, ty, kids', he, hn, -⟩ | ⟨b', kb, kb', hb, hp₁⟩
    · rcases hH with ⟨rfl, -⟩ | ⟨rfl, hR, -⟩
      · cases (plug_src hp₀).1
      · obtain ⟨rfl, -⟩ := R.call_pos _ _ _ _ _ _ _ _ _ _ hR hp₀ (fun kd hkd => by
          simp at hkd; rcases hkd with rfl | hkd
          · simp [RExpr.done]
          · exact hav.done kd hkd)
        exact ⟨rfl, .done (.inl ⟨M, _, f', hrel, hfr, hre _ ⟨rfl, rfl⟩, rfl⟩)⟩
    · cases he; simp [SpineNode] at hn
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hb.1; cases he₀

end

section
variable {X : Ctx} {m₀ M : Mem} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {tyg : QualType}
  {catg : ValueCat} {lg : SrcPos}

theorem NestVal.noCall {x : Ast.Expr} {w v : Val} {M' : Mem}
    (h : NestVal X m₀ M (callGE f es fty gen tyg catg lg) x w v M') : NoCall x = false := by
  induction h <;> simp_all [NoCall, VerifiedCC.Logic.NoCall.exprNC, VerifiedCC.Logic.NoCall.nodeNC]

theorem OneCall.noCall {x : Ast.Expr} (h : OneCall (callGE f es fty gen tyg catg lg) x) : NoCall x = false := by
  induction h <;> simp_all [NoCall, VerifiedCC.Logic.NoCall.exprNC, VerifiedCC.Logic.NoCall.nodeNC]

theorem NestVal.mem {x : Ast.Expr} {w v : Val} {M' : Mem}
    (h : NestVal X m₀ M (callGE f es fty gen tyg catg lg) x w v M') : M' = M := by
  induction h <;> simp_all

/-- **The context's value is a function of the call's**, in a one-call context. -/
theorem NestVal.func {x : Ast.Expr} {w v₁ v₂ : Val} {M₁ M₂ : Mem}
    (hO : OneCall (callGE f es fty gen tyg catg lg) x)
    (h₁ : NestVal X m₀ M (callGE f es fty gen tyg catg lg) x w v₁ M₁)
    (h₂ : NestVal X m₀ M (callGE f es fty gen tyg catg lg) x w v₂ M₂) : v₁ = v₂ := by
  induction h₁ generalizing v₂ M₂ with
  | here => cases h₂; rfl
  | unary h hk hu ih =>
    cases h₂ with
    | unary h' hk' hu' =>
      cases hO with
      | unary hO =>
        cases ih hO h'; rw [hk] at hk'; cases hk'; rw [hu] at hu'; cases hu'; rfl
  | logNot h ih =>
    cases h₂ with
    | logNot h' => cases hO with | logNot hO => cases ih hO h'; rfl
  | conv hc h h₁ h₂' ih =>
    cases h₂ with
    | conv _ h' _ h₂'' => cases hO with | conv _ hO => cases ih hO h'; rw [h₂'] at h₂''; cases h₂''; rfl
  | arithL h hb hk hv ih =>
    cases h₂ with
    | arithL h' hb' hk' hv' =>
      cases hO with
      | arithL hO _ => cases ih hO h'; rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'; rw [hv] at hv'; cases hv'; rfl
      | arithR hna _ => simp [h.noCall] at hna
    | arithR _ h' =>
      cases hO with
      | arithL _ hnb => simp [h'.noCall] at hnb
      | arithR hna _ => simp [h.noCall] at hna
  | arithR ha h hk hv ih =>
    cases h₂ with
    | arithR ha' h' hk' hv' =>
      cases hO with
      | arithR _ hO => cases ih hO h'; rw [ha] at ha'; cases ha'; rw [hk] at hk'; cases hk'; rw [hv] at hv'; cases hv'; rfl
      | arithL _ hnb => simp [h.noCall] at hnb
    | arithL h' _ =>
      cases hO with
      | arithL _ hnb => simp [h.noCall] at hnb
      | arithR hna _ => simp [h'.noCall] at hna
  | cmpL h hb hk ih =>
    cases h₂ with
    | cmpL h' hb' _ =>
      cases hO with
      | cmpL hO _ => cases ih hO h'; rw [hb] at hb'; cases hb'; rfl
      | cmpR hna _ => simp [h.noCall] at hna
    | cmpR _ h' =>
      cases hO with
      | cmpL _ hnb => simp [h'.noCall] at hnb
      | cmpR hna _ => simp [h.noCall] at hna
  | cmpR ha h hk ih =>
    cases h₂ with
    | cmpR ha' h' _ =>
      cases hO with
      | cmpR _ hO => cases ih hO h'; rw [ha] at ha'; cases ha'; rfl
      | cmpL _ hnb => simp [h.noCall] at hnb
    | cmpL h' _ =>
      cases hO with
      | cmpL _ hnb => simp [h.noCall] at hnb
      | cmpR hna _ => simp [h'.noCall] at hna

/-- What the steps after the return need of the context: one call, and a value. -/
def PostOK (X : Ctx) (m₀ M : Mem) (call : Ast.Expr) (w : Val) (x : Ast.Expr) : Prop :=
  OneCall call x ∧ ∃ v, NestVal X m₀ M call x w v M

variable {w : Val}

theorem PostOK.unary {op kd a ty cat l} (h : PostOK X m₀ M (callGE f es fty gen tyg catg lg) w (.mk (.unary op kd a) ty cat l)) :
    PostOK X m₀ M (callGE f es fty gen tyg catg lg) w a := by
  obtain ⟨hO, v, hv⟩ := h
  cases hO with | unary hO => cases hv with | unary hv _ _ => exact ⟨hO, _, hv⟩

theorem PostOK.logNot {a ty cat l} (h : PostOK X m₀ M (callGE f es fty gen tyg catg lg) w (.mk (.logNot a) ty cat l)) :
    PostOK X m₀ M (callGE f es fty gen tyg catg lg) w a := by
  obtain ⟨hO, v, hv⟩ := h
  cases hO with | logNot hO => cases hv with | logNot hv => exact ⟨hO, _, hv⟩

theorem PostOK.conv {kd a cst fe rp ty cat l}
    (h : PostOK X m₀ M (callGE f es fty gen tyg catg lg) w (.mk (.conv kd a cst fe rp) ty cat l)) :
    PostOK X m₀ M (callGE f es fty gen tyg catg lg) w a := by
  obtain ⟨hO, v, hv⟩ := h
  cases hO with | conv _ hO => cases hv with | conv _ hv _ _ => exact ⟨hO, _, hv⟩

theorem PostOK.arithL {o kd a b fe ty cat l} (hb : NoCall b = true)
    (h : PostOK X m₀ M (callGE f es fty gen tyg catg lg) w (.mk (.arith o kd a b fe) ty cat l)) :
    PostOK X m₀ M (callGE f es fty gen tyg catg lg) w a := by
  obtain ⟨hO, v, hv⟩ := h
  cases hO with
  | arithL hO _ =>
    cases hv with
    | arithL hv _ _ _ => exact ⟨hO, _, hv⟩
    | arithR _ hv _ _ => simp [hv.noCall] at hb
  | arithR _ hO => simp [hO.noCall] at hb

theorem PostOK.arithR {o kd a b fe ty cat l} (ha : NoCall a = true)
    (h : PostOK X m₀ M (callGE f es fty gen tyg catg lg) w (.mk (.arith o kd a b fe) ty cat l)) :
    PostOK X m₀ M (callGE f es fty gen tyg catg lg) w b := by
  obtain ⟨hO, v, hv⟩ := h
  cases hO with
  | arithR _ hO =>
    cases hv with
    | arithR _ hv _ _ => exact ⟨hO, _, hv⟩
    | arithL hv _ _ _ => simp [hv.noCall] at ha
  | arithL hO _ => simp [hO.noCall] at ha

theorem PostOK.cmpL {o kd a b fe ty cat l} (hb : NoCall b = true)
    (h : PostOK X m₀ M (callGE f es fty gen tyg catg lg) w (.mk (.cmp o kd a b fe) ty cat l)) :
    PostOK X m₀ M (callGE f es fty gen tyg catg lg) w a := by
  obtain ⟨hO, v, hv⟩ := h
  cases hO with
  | cmpL hO _ =>
    cases hv with
    | cmpL hv _ _ => exact ⟨hO, _, hv⟩
    | cmpR _ hv _ => simp [hv.noCall] at hb
  | cmpR _ hO => simp [hO.noCall] at hb

theorem PostOK.cmpR {o kd a b fe ty cat l} (ha : NoCall a = true)
    (h : PostOK X m₀ M (callGE f es fty gen tyg catg lg) w (.mk (.cmp o kd a b fe) ty cat l)) :
    PostOK X m₀ M (callGE f es fty gen tyg catg lg) w b := by
  obtain ⟨hO, v, hv⟩ := h
  cases hO with
  | cmpR _ hO =>
    cases hv with
    | cmpR _ hv _ => exact ⟨hO, _, hv⟩
    | cmpL hv _ _ => simp [hv.noCall] at ha
  | cmpL hO _ => simp [hO.noCall] at ha

end
section
variable {X : Ctx} {m m' : Mem} {ty : QualType} {y : RExpr} {fp : Footprint} {x : Int}

theorem red_unary_val {op : UnaryArith} {kd : ArithKind} {a : Ast.Expr} {s : Bool} {wd : Nat}
    (hk : arithIntOf kd = some (s, wd)) (h : Red X (.op (.unary op kd a) ty [.val (.int x) fp]) m y m') :
    ∃ r, intUnary op s wd x = some r ∧ y = .val (.int r) fp ∧ m' = m := by
  cases h with
  | unary hk' hu => rw [hk] at hk'; cases hk'; exact ⟨_, hu, rfl, rfl⟩
  | fneg hk' => cases kd <;> simp_all [arithIntOf, arithFltOf]
  | cneg hk' => cases kd <;> simp_all [arithIntOf, cplxArithOf]
  | pendLift _ hi => exact absurd (List.mem_singleton.mp (List.mem_of_getElem? hi)) (by simp)
  | _ => simp_all [vmStride, storeLhs, compoundLhs, liftThrough]

theorem red_logNot_val {a : Ast.Expr} (h : Red X (.op (.logNot a) ty [.val (.int x) fp]) m y m') :
    y = .val (.int (if x = 0 then 1 else 0)) fp ∧ m' = m := by
  cases h with
  | logNot ht =>
    simp only [truth, Option.some.injEq] at ht; subst ht
    by_cases h0 : x = 0 <;> simp [h0]
  | pendLift _ hi => exact absurd (List.mem_singleton.mp (List.mem_of_getElem? hi)) (by simp)
  | _ => simp_all [vmStride, storeLhs, compoundLhs, liftThrough]

theorem red_conv_val {kd : ConvKind} {a : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {k₁ k₂ : IntKind}
    (hc : CastKind kd a) (h₁ : intKindIn (X.L.prog X.act.unit).enums a.ty.ty = some k₁)
    (h₂ : intKindIn (X.L.prog X.act.unit).enums ty.ty = some k₂)
    (h : Red X (.op (.conv kd a cst fe rp) ty [.val (.int x) fp]) m y m') :
    y = .val (.int (convInt X.L.target k₂ x)) fp ∧ m' = m := by
  unfold CastKind at hc
  cases h with
  | conv hcv =>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> cases hcv <;> simp_all [intKindIn] <;>
      (obtain h | h := ‹a.ty.ty = _ ∨ a.ty.ty = _› <;> simp [h] at h₁)
  | pendLift _ hi => exact absurd (List.mem_singleton.mp (List.mem_of_getElem? hi)) (by simp)
  | _ => rcases hc with h | h | h | h | h <;> cases h

theorem red_conv_val_ex {kd : ConvKind} {a : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {k₁ k₂ : IntKind}
    (hc : CastKind kd a) (h₁ : intKindIn (X.L.prog X.act.unit).enums a.ty.ty = some k₁)
    (h₂ : intKindIn (X.L.prog X.act.unit).enums ty.ty = some k₂) :
    Red X (.op (.conv kd a cst fe rp) ty [.val (.int x) fp]) m (.val (.int (convInt X.L.target k₂ x)) fp) m :=
  .conv (.int hc h₁ h₂)

end

section
variable {L : Linked} {a : Act} {m₀ : Mem} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool}
  {tyg : QualType} {catg : ValueCat} {lg : SrcPos}

/-- **The innermost state after the call returns**: a value, the context's at that node. -/
def Hpost (L : Linked) (a : Act) (m₀ : Mem) (call : Ast.Expr) (Mr : Mem) (w : Val) (x : Ast.Expr) (k : RExpr) : Prop :=
  ∃ v fp, k = .val v fp ∧ Reads fp ∧ NestVal ⟨L, a⟩ m₀ Mr call x w v Mr

/-- **A sibling after the call returns**: partly evaluated in the return memory, where it
has its value at `m₀`. -/
def Spost (L : Linked) (a : Act) (m₀ Mr : Mem) (b : Ast.Expr) (kb : RExpr) : Prop :=
  PE ⟨L, a⟩ Mr b kb ∧ NoCall b = true ∧ ∃ y, pureVal ⟨L, a⟩ Mr b = some y ∧ pureVal ⟨L, a⟩ m₀ b = some y

/-- A node whose step exists in every memory and leads to `P`. -/
def NodeStep (X : Ctx) (P : RExpr → Prop) (k : RExpr) : Prop :=
  (∀ m₁, ∃ y m', Red X k m₁ y m') ∧ ∀ m₁ y m', Red X k m₁ y m' → m' = m₁ ∧ P y ∧ μ y < μ k

variable {Mr : Mem} {w : Val}

theorem Spost.notPend {b : Ast.Expr} {kb : RExpr} (h : Spost L a m₀ Mr b kb) : NotPend kb :=
  fun _ _ he => by subst he; exact h.1.not_pend

theorem Spost.val {b : Ast.Expr} {kb : RExpr} (h : Spost L a m₀ Mr b kb) (hd : kb.done.isSome) :
    ∃ y fb, pureVal ⟨L, a⟩ m₀ b = some y ∧ Reads fb ∧ kb = .val (.int y) fb := by
  obtain ⟨y, hy, hy₀⟩ := h.2.2
  obtain ⟨y', fb, hy', hfb, rfl⟩ := h.1.done_val hd (by simp [hy])
  rw [hy] at hy'; cases hy'
  exact ⟨y, fb, hy₀, hfb, rfl⟩

theorem Hpost.notPend {call x : Ast.Expr} {k : RExpr} (h : Hpost L a m₀ call Mr w x k) : NotPend k := by
  obtain ⟨v, fp, rfl, -⟩ := h; simp [NotPend]

/-- **A spine node after the call returns**: an operand not done, or a step to the context's
value at the node. -/
theorem NT.post_here {e : Ast.Expr} {k : RExpr}
    (h : NT (Hpost L a m₀ (callGE f es fty gen tyg catg lg) Mr w) (Spost L a m₀ Mr) e k)
    (hok : PostOK ⟨L, a⟩ m₀ Mr (callGE f es fty gen tyg catg lg) w e) (hd : k.done = none) :
    ∃ n ty kids, k = .op n ty kids ∧ SpineNode n ∧ (∀ kd ∈ kids, NotPend kd) ∧
      ((∃ kd ∈ kids, kd.done = none) ∨ NodeStep ⟨L, a⟩ (Hpost L a m₀ (callGE f es fty gen tyg catg lg) Mr w e) k) := by
  have hpn := fun {e k} (h : NT (Hpost L a m₀ (callGE f es fty gen tyg catg lg) Mr w) (Spost L a m₀ Mr) e k) =>
    h.notPend fun _ _ h => Hpost.notPend h
  obtain ⟨hO, v₀, hv₀⟩ := hok
  cases h with
  | inner hH => obtain ⟨v, fp, rfl, -⟩ := hH; simp [RExpr.done] at hd
  | @unary op kd a' ty cat l k₁ h₁ =>
    refine ⟨_, _, _, rfl, trivial, by simpa using hpn h₁, ?_⟩
    cases hk₁ : k₁.done with
    | none => exact .inl ⟨k₁, by simp, hk₁⟩
    | some _ =>
      obtain ⟨v, fp, rfl, hfp, hv⟩ := h₁.done_inner (by simp [hk₁])
      cases hO with | unary hO =>
      cases hv₀ with | unary hv' hk hu =>
      cases hv.func hO hv'
      refine .inr ⟨fun m₁ => ⟨_, _, .unary hk hu⟩, fun m₁ y m' hr => ?_⟩
      obtain ⟨r, hr', rfl, rfl⟩ := red_unary_val hk hr
      rw [hu] at hr'; cases hr'
      exact ⟨rfl, ⟨_, fp, rfl, hfp, .unary hv' hk hu⟩, by simp [μ, μl]⟩
  | @logNot a' ty cat l k₁ h₁ =>
    refine ⟨_, _, _, rfl, trivial, by simpa using hpn h₁, ?_⟩
    cases hk₁ : k₁.done with
    | none => exact .inl ⟨k₁, by simp, hk₁⟩
    | some _ =>
      obtain ⟨v, fp, rfl, hfp, hv⟩ := h₁.done_inner (by simp [hk₁])
      cases hO with | logNot hO =>
      cases hv₀ with | logNot hv' =>
      cases hv.func hO hv'
      refine .inr ⟨fun m₁ => ⟨_, _, .logNot rfl⟩, fun m₁ y m' hr => ?_⟩
      obtain ⟨rfl, rfl⟩ := red_logNot_val hr
      exact ⟨rfl, ⟨_, fp, rfl, hfp, .logNot hv'⟩, by simp [μ, μl]⟩
  | @conv kd a' cst fe rp ty cat l k₁ hc h₁ =>
    refine ⟨_, _, _, rfl, hc, by simpa using hpn h₁, ?_⟩
    cases hk₁ : k₁.done with
    | none => exact .inl ⟨k₁, by simp, hk₁⟩
    | some _ =>
      obtain ⟨v, fp, rfl, hfp, hv⟩ := h₁.done_inner (by simp [hk₁])
      cases hO with | conv _ hO =>
      cases hv₀ with | conv _ hv' hk₁' hk₂' =>
      cases hv.func hO hv'
      refine .inr ⟨fun m₁ => ⟨_, _, red_conv_val_ex hc hk₁' hk₂'⟩, fun m₁ y m' hr => ?_⟩
      obtain ⟨rfl, rfl⟩ := red_conv_val hc hk₁' hk₂' hr
      exact ⟨rfl, ⟨_, fp, rfl, hfp, .conv hc hv' hk₁' hk₂'⟩, by simp [μ, μl]⟩
  | @arithL o kd a' b ffe ty cat l k₁ kb h₁ hb =>
    refine ⟨_, _, _, rfl, trivial, ?_, ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro kd' (rfl | rfl)
      · exact hpn h₁
      · exact hb.notPend
    cases hk₁ : k₁.done with
    | none => exact .inl ⟨k₁, by simp, hk₁⟩
    | some _ =>
    cases hkb : kb.done with
    | none => exact .inl ⟨kb, by simp, hkb⟩
    | some _ =>
      obtain ⟨v, fp, rfl, hfp, hv⟩ := h₁.done_inner (by simp [hk₁])
      obtain ⟨y, fb, hy, hfb, rfl⟩ := hb.val (by simp [hkb])
      have hb₂ := hb.2.1
      cases hO with
      | arithR _ hO => simp [hO.noCall] at hb₂
      | arithL hO _ =>
      cases hv₀ with
      | arithR _ hv' _ _ => simp [hv'.noCall] at hb₂
      | arithL hv' hy' hk hz =>
      cases hv.func hO hv'
      rw [hy] at hy'; cases hy'
      have hnc : NoConflict [fp, fb] := noConflict_reads (by simp [hfp, hfb])
      refine .inr ⟨fun m₁ => ⟨_, _, .arith hk hnc hz⟩, fun m₁ y' m' hr => ?_⟩
      obtain ⟨x₁, f₁, y₁, f₂, z, he₁, he₂, hz', rfl, rfl⟩ := red_arith_int hk (by simp) (by simp)
        (by simp) (by simp) hr
      cases he₁; cases he₂; rw [hz] at hz'; cases hz'
      exact ⟨rfl, ⟨_, _, rfl, reads_append hfp hfb, .arithL hv' hy hk hz⟩, by simp [μ, μl]⟩
  | @arithR o kd a' b ffe ty cat l ka k₁ ha h₁ =>
    refine ⟨_, _, _, rfl, trivial, ?_, ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro kd' (rfl | rfl)
      · exact ha.notPend
      · exact hpn h₁
    cases hka : ka.done with
    | none => exact .inl ⟨ka, by simp, hka⟩
    | some _ =>
    cases hk₁ : k₁.done with
    | none => exact .inl ⟨k₁, by simp, hk₁⟩
    | some _ =>
      obtain ⟨v, fp, rfl, hfp, hv⟩ := h₁.done_inner (by simp [hk₁])
      obtain ⟨y, fa, hy, hfa, rfl⟩ := ha.val (by simp [hka])
      have ha₂ := ha.2.1
      cases hO with
      | arithL hO _ => simp [hO.noCall] at ha₂
      | arithR _ hO =>
      cases hv₀ with
      | arithL hv' _ _ _ => simp [hv'.noCall] at ha₂
      | arithR hy' hv' hk hz =>
      cases hv.func hO hv'
      rw [hy] at hy'; cases hy'
      have hnc : NoConflict [fa, fp] := noConflict_reads (by simp [hfp, hfa])
      refine .inr ⟨fun m₁ => ⟨_, _, .arith hk hnc hz⟩, fun m₁ y' m' hr => ?_⟩
      obtain ⟨x₁, f₁, y₁, f₂, z, he₁, he₂, hz', rfl, rfl⟩ := red_arith_int hk (by simp) (by simp)
        (by simp) (by simp) hr
      cases he₁; cases he₂; rw [hz] at hz'; cases hz'
      exact ⟨rfl, ⟨_, _, rfl, reads_append hfa hfp, .arithR hy hv' hk hz⟩, by simp [μ, μl]⟩
  | @cmpL o kd a' b ffe ty cat l k₁ kb h₁ hb =>
    refine ⟨_, _, _, rfl, trivial, ?_, ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro kd' (rfl | rfl)
      · exact hpn h₁
      · exact hb.notPend
    cases hk₁ : k₁.done with
    | none => exact .inl ⟨k₁, by simp, hk₁⟩
    | some _ =>
    cases hkb : kb.done with
    | none => exact .inl ⟨kb, by simp, hkb⟩
    | some _ =>
      obtain ⟨v, fp, rfl, hfp, hv⟩ := h₁.done_inner (by simp [hk₁])
      obtain ⟨y, fb, hy, hfb, rfl⟩ := hb.val (by simp [hkb])
      have hb₂ := hb.2.1
      cases hO with
      | cmpR _ hO => simp [hO.noCall] at hb₂
      | cmpL hO _ =>
      cases hv₀ with
      | cmpR _ hv' _ => simp [hv'.noCall] at hb₂
      | cmpL hv' hy' hk =>
      cases hv.func hO hv'
      rw [hy] at hy'; cases hy'
      have hnc : NoConflict [fp, fb] := noConflict_reads (by simp [hfp, hfb])
      refine .inr ⟨fun m₁ => ⟨_, _, .cmpInt hk hnc⟩, fun m₁ y' m' hr => ?_⟩
      obtain ⟨rfl, y₁, f₂, he, rfl⟩ := red_cmpV hk (by simp) hr
      cases he
      exact ⟨rfl, ⟨_, _, rfl, reads_append hfp hfb, .cmpL hv' hy hk⟩, by simp [μ, μl]⟩
  | @cmpR o kd a' b ffe ty cat l ka k₁ ha h₁ =>
    refine ⟨_, _, _, rfl, trivial, ?_, ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro kd' (rfl | rfl)
      · exact ha.notPend
      · exact hpn h₁
    cases hka : ka.done with
    | none => exact .inl ⟨ka, by simp, hka⟩
    | some _ =>
    cases hk₁ : k₁.done with
    | none => exact .inl ⟨k₁, by simp, hk₁⟩
    | some _ =>
      obtain ⟨v, fp, rfl, hfp, hv⟩ := h₁.done_inner (by simp [hk₁])
      obtain ⟨y, fa, hy, hfa, rfl⟩ := ha.val (by simp [hka])
      have ha₂ := ha.2.1
      cases hO with
      | cmpL hO _ => simp [hO.noCall] at ha₂
      | cmpR _ hO =>
      cases hv₀ with
      | cmpL hv' _ _ => simp [hv'.noCall] at ha₂
      | cmpR hy' hv' hk =>
      cases hv.func hO hv'
      rw [hy] at hy'; cases hy'
      have hnc : NoConflict [fa, fp] := noConflict_reads (by simp [hfp, hfa])
      refine .inr ⟨fun m₁ => ⟨_, _, .cmpInt hk hnc⟩, fun m₁ y' m' hr => ?_⟩
      obtain ⟨rfl, y₁, f₂, he, rfl⟩ := red_cmpV hk (by simp) hr
      cases he
      exact ⟨rfl, ⟨_, _, rfl, reads_append hfa hfp, .cmpR hy hv' hk⟩, by simp [μ, μl]⟩

theorem Hpost.reads {call x : Ast.Expr} {k : RExpr} (h : Hpost L a m₀ call Mr w x k) : Reads k.touched := by
  obtain ⟨v, fp, rfl, hfp, -⟩ := h; simpa [RExpr.touched] using hfp

/-- A node of the context after the return, done or not, steps to its value. -/
theorem NT.post_hereStep {e : Ast.Expr} {k y : RExpr} {M' : Mem}
    (h : NT (Hpost L a m₀ (callGE f es fty gen tyg catg lg) Mr w) (Spost L a m₀ Mr) e k)
    (hok : PostOK ⟨L, a⟩ m₀ Mr (callGE f es fty gen tyg catg lg) w e) (hr : Red ⟨L, a⟩ k Mr y M') :
    M' = Mr ∧ NT (Hpost L a m₀ (callGE f es fty gen tyg catg lg) Mr w) (Spost L a m₀ Mr) e y ∧ μ y < μ k := by
  cases hd : k.done with
  | some _ => obtain ⟨v, fp, rfl, -⟩ := h.done_inner (by simp [hd]); cases hr
  | none =>
    obtain ⟨n, ty, kids, rfl, hn, hpn, hnd | ⟨-, hst⟩⟩ := h.post_here hok hd
    · exact (red_spine_notDone hn hpn hnd hr).elim
    · obtain ⟨rfl, hH, hlt⟩ := hst _ _ _ hr
      exact ⟨rfl, .inner hH, hlt⟩

theorem NT.post_hereInert {e : Ast.Expr} {k : RExpr} {M : Mem}
    (h : NT (Hpost L a m₀ (callGE f es fty gen tyg catg lg) Mr w) (Spost L a m₀ Mr) e k)
    (hok : PostOK ⟨L, a⟩ m₀ Mr (callGE f es fty gen tyg catg lg) w e) : Inert L a M k := by
  cases hd : k.done with
  | some _ => obtain ⟨v, fp, rfl, -⟩ := h.done_inner (by simp [hd]); exact inert_val
  | none =>
    obtain ⟨n, ty, kids, rfl, hn, hpn, hnd | ⟨hex, -⟩⟩ := h.post_here hok hd
    · exact inert_spine_notDone hn hnd
    · exact inert_spine hn fun m₁ _ => hex m₁

theorem NT.post_hereEx {e : Ast.Expr} {n : ExprNode} {ty : QualType} {kids : List RExpr}
    (h : NT (Hpost L a m₀ (callGE f es fty gen tyg catg lg) Mr w) (Spost L a m₀ Mr) e (.op n ty kids))
    (hok : PostOK ⟨L, a⟩ m₀ Mr (callGE f es fty gen tyg catg lg) w e) (hall : ∀ kd ∈ kids, kd.done.isSome) :
    ∃ y m', Red ⟨L, a⟩ (.op n ty kids) Mr y m' := by
  obtain ⟨n', ty', kids', he, hn, hpn, ⟨kd, hkd, hkdn⟩ | ⟨hex, -⟩⟩ := h.post_here hok rfl
  · cases he; simpa [hkdn] using hall kd hkd
  · exact hex Mr

section
variable {e : Ast.Expr} {k r₀ y k' : RExpr}

theorem NT.post_inert (h : NT (Hpost L a m₀ (callGE f es fty gen tyg catg lg) Mr w) (Spost L a m₀ Mr) e k)
    (hok : PostOK ⟨L, a⟩ m₀ Mr (callGE f es fty gen tyg catg lg) w e) (hp : Plug k r₀ y k') :
    Inert L a Mr r₀ := by
  induction h generalizing r₀ y k' with
  | inner hH => obtain ⟨v, fp, rfl, -⟩ := hH; obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val
  | unary h₁ ih =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₂, hp₁, rfl⟩
    · exact NT.post_hereInert (.unary h₁) hok
    · exact ih hok.unary hp₁
  | logNot h₁ ih =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₂, hp₁, rfl⟩
    · exact NT.post_hereInert (.logNot h₁) hok
    · exact ih hok.logNot hp₁
  | conv hc h₁ ih =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₂, hp₁, rfl⟩
    · exact NT.post_hereInert (.conv hc h₁) hok
    · exact ih hok.conv hp₁
  | arithL h₁ hb ih =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₂, hp₁, rfl⟩ | ⟨k₂, hp₁, rfl⟩
    · exact NT.post_hereInert (.arithL h₁ hb) hok
    · exact ih (hok.arithL hb.2.1) hp₁
    · exact (plug_PE hp₁ hb.1).choose_spec.1.inert
  | arithR ha h₁ ih =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₂, hp₁, rfl⟩ | ⟨k₂, hp₁, rfl⟩
    · exact NT.post_hereInert (.arithR ha h₁) hok
    · exact (plug_PE hp₁ ha.1).choose_spec.1.inert
    · exact ih (hok.arithR ha.2.1) hp₁
  | cmpL h₁ hb ih =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₂, hp₁, rfl⟩ | ⟨k₂, hp₁, rfl⟩
    · exact NT.post_hereInert (.cmpL h₁ hb) hok
    · exact ih (hok.cmpL hb.2.1) hp₁
    · exact (plug_PE hp₁ hb.1).choose_spec.1.inert
  | cmpR ha h₁ ih =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₂, hp₁, rfl⟩ | ⟨k₂, hp₁, rfl⟩
    · exact NT.post_hereInert (.cmpR ha h₁) hok
    · exact (plug_PE hp₁ ha.1).choose_spec.1.inert
    · exact ih (hok.cmpR ha.2.1) hp₁

theorem NT.post_inertRet (h : NT (Hpost L a m₀ (callGE f es fty gen tyg catg lg) Mr w) (Spost L a m₀ Mr) e k)
    (hok : PostOK ⟨L, a⟩ m₀ Mr (callGE f es fty gen tyg catg lg) w e) (hp : PlugRet k r₀ y k') :
    Inert L a Mr r₀ := by
  induction h generalizing r₀ y k' with
  | inner hH => obtain ⟨v, fp, rfl, -⟩ := hH; obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val
  | unary h₁ ih =>
    cases hp with
    | here => exact NT.post_hereInert (.unary h₁) hok
    | kid hi hp₁ => obtain ⟨rfl, rfl⟩ := getElem?_one hi; exact ih hok.unary hp₁
  | logNot h₁ ih =>
    cases hp with
    | here => exact NT.post_hereInert (.logNot h₁) hok
    | kid hi hp₁ => obtain ⟨rfl, rfl⟩ := getElem?_one hi; exact ih hok.logNot hp₁
  | conv hc h₁ ih =>
    cases hp with
    | here => exact NT.post_hereInert (.conv hc h₁) hok
    | kid hi hp₁ => obtain ⟨rfl, rfl⟩ := getElem?_one hi; exact ih hok.conv hp₁
  | arithL h₁ hb ih =>
    cases hp with
    | here => exact NT.post_hereInert (.arithL h₁ hb) hok
    | kid hi hp₁ =>
      rcases getElem?_pair hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ih (hok.arithL hb.2.1) hp₁
      · exact (plugRet_PE hp₁ hb.1).choose_spec.inert
  | arithR ha h₁ ih =>
    cases hp with
    | here => exact NT.post_hereInert (.arithR ha h₁) hok
    | kid hi hp₁ =>
      rcases getElem?_pair hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (plugRet_PE hp₁ ha.1).choose_spec.inert
      · exact ih (hok.arithR ha.2.1) hp₁
  | cmpL h₁ hb ih =>
    cases hp with
    | here => exact NT.post_hereInert (.cmpL h₁ hb) hok
    | kid hi hp₁ =>
      rcases getElem?_pair hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ih (hok.cmpL hb.2.1) hp₁
      · exact (plugRet_PE hp₁ hb.1).choose_spec.inert
  | cmpR ha h₁ ih =>
    cases hp with
    | here => exact NT.post_hereInert (.cmpR ha h₁) hok
    | kid hi hp₁ =>
      rcases getElem?_pair hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (plugRet_PE hp₁ ha.1).choose_spec.inert
      · exact ih (hok.cmpR ha.2.1) hp₁

theorem NT.post_step (h : NT (Hpost L a m₀ (callGE f es fty gen tyg catg lg) Mr w) (Spost L a m₀ Mr) e k)
    (hok : PostOK ⟨L, a⟩ m₀ Mr (callGE f es fty gen tyg catg lg) w e) {M' : Mem} (hp : Plug k r₀ y k')
    (hr : Red ⟨L, a⟩ r₀ Mr y M') :
    M' = Mr ∧ NT (Hpost L a m₀ (callGE f es fty gen tyg catg lg) Mr w) (Spost L a m₀ Mr) e k' ∧ μ k' < μ k := by
  induction h generalizing r₀ y k' with
  | inner hH => obtain ⟨v, fp, rfl, -⟩ := hH; obtain ⟨rfl, -⟩ := plug_val hp; cases hr
  | unary h₁ ih =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₂, hp₁, rfl⟩
    · exact NT.post_hereStep (.unary h₁) hok hr
    · obtain ⟨h1, h2, h3⟩ := ih hok.unary hp₁ hr
      exact ⟨h1, .unary h2, by simp [μ, μl]; omega⟩
  | logNot h₁ ih =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₂, hp₁, rfl⟩
    · exact NT.post_hereStep (.logNot h₁) hok hr
    · obtain ⟨h1, h2, h3⟩ := ih hok.logNot hp₁ hr
      exact ⟨h1, .logNot h2, by simp [μ, μl]; omega⟩
  | conv hc h₁ ih =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₂, hp₁, rfl⟩
    · exact NT.post_hereStep (.conv hc h₁) hok hr
    · obtain ⟨h1, h2, h3⟩ := ih hok.conv hp₁ hr
      exact ⟨h1, .conv hc h2, by simp [μ, μl]; omega⟩
  | arithL h₁ hb ih =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₂, hp₁, rfl⟩ | ⟨k₂, hp₁, rfl⟩
    · exact NT.post_hereStep (.arithL h₁ hb) hok hr
    · obtain ⟨h1, h2, h3⟩ := ih (hok.arithL hb.2.1) hp₁ hr
      exact ⟨h1, .arithL h2 hb, by simp [μ, μl]; omega⟩
    · obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red hb.1 hp₁ hr
      exact ⟨rfl, .arithL h₁ ⟨hpe', hb.2⟩, by simp [μ, μl]; omega⟩
  | arithR ha h₁ ih =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₂, hp₁, rfl⟩ | ⟨k₂, hp₁, rfl⟩
    · exact NT.post_hereStep (.arithR ha h₁) hok hr
    · obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red ha.1 hp₁ hr
      exact ⟨rfl, .arithR ⟨hpe', ha.2⟩ h₁, by simp [μ, μl]; omega⟩
    · obtain ⟨h1, h2, h3⟩ := ih (hok.arithR ha.2.1) hp₁ hr
      exact ⟨h1, .arithR ha h2, by simp [μ, μl]; omega⟩
  | cmpL h₁ hb ih =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₂, hp₁, rfl⟩ | ⟨k₂, hp₁, rfl⟩
    · exact NT.post_hereStep (.cmpL h₁ hb) hok hr
    · obtain ⟨h1, h2, h3⟩ := ih (hok.cmpL hb.2.1) hp₁ hr
      exact ⟨h1, .cmpL h2 hb, by simp [μ, μl]; omega⟩
    · obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red hb.1 hp₁ hr
      exact ⟨rfl, .cmpL h₁ ⟨hpe', hb.2⟩, by simp [μ, μl]; omega⟩
  | cmpR ha h₁ ih =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₂, hp₁, rfl⟩ | ⟨k₂, hp₁, rfl⟩
    · exact NT.post_hereStep (.cmpR ha h₁) hok hr
    · obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red ha.1 hp₁ hr
      exact ⟨rfl, .cmpR ⟨hpe', ha.2⟩ h₁, by simp [μ, μl]; omega⟩
    · obtain ⟨h1, h2, h3⟩ := ih (hok.cmpR ha.2.1) hp₁ hr
      exact ⟨h1, .cmpR ha h2, by simp [μ, μl]; omega⟩

theorem NT.post_progress (h : NT (Hpost L a m₀ (callGE f es fty gen tyg catg lg) Mr w) (Spost L a m₀ Mr) e k)
    (hok : PostOK ⟨L, a⟩ m₀ Mr (callGE f es fty gen tyg catg lg) w e) (hd : k.done = none) :
    ∃ r₀ y k' M', Plug k r₀ y k' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ Mr y M' := by
  induction h with
  | inner hH => obtain ⟨v, fp, rfl, -⟩ := hH; simp [RExpr.done] at hd
  | @unary op kd a' ty cat l k₁ h₁ ih =>
    cases hk₁ : k₁.done with
    | none =>
      obtain ⟨r₀, y, k', M', hp, hb, hr⟩ := ih hok.unary hk₁
      exact ⟨r₀, y, _, M', .kid (i := 0) rfl hp, hb, hr⟩
    | some _ =>
      obtain ⟨y, m', hr⟩ := NT.post_hereEx (.unary h₁) hok (by simp [hk₁])
      exact ⟨_, y, y, m', .here, rfl, hr⟩
  | @logNot a' ty cat l k₁ h₁ ih =>
    cases hk₁ : k₁.done with
    | none =>
      obtain ⟨r₀, y, k', M', hp, hb, hr⟩ := ih hok.logNot hk₁
      exact ⟨r₀, y, _, M', .kid (i := 0) rfl hp, hb, hr⟩
    | some _ =>
      obtain ⟨y, m', hr⟩ := NT.post_hereEx (.logNot h₁) hok (by simp [hk₁])
      exact ⟨_, y, y, m', .here, rfl, hr⟩
  | @conv kd a' cst fe rp ty cat l k₁ hc h₁ ih =>
    cases hk₁ : k₁.done with
    | none =>
      obtain ⟨r₀, y, k', M', hp, hb, hr⟩ := ih hok.conv hk₁
      exact ⟨r₀, y, _, M', .kid (i := 0) rfl hp, hb, hr⟩
    | some _ =>
      obtain ⟨y, m', hr⟩ := NT.post_hereEx (.conv hc h₁) hok (by simp [hk₁])
      exact ⟨_, y, y, m', .here, rfl, hr⟩
  | @arithL o kd a' b fe ty cat l k₁ kb h₁ hb ih =>
    cases hk₁ : k₁.done with
    | none =>
      obtain ⟨r₀, y, k', M', hp, hb', hr⟩ := ih (hok.arithL hb.2.1) hk₁
      exact ⟨r₀, y, _, M', .kid (i := 0) rfl hp, hb', hr⟩
    | some _ =>
    cases hkb : kb.done with
    | none =>
      obtain ⟨r₀, y, kb', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red hb.1 hkb
      exact ⟨r₀, y, _, Mr, .kid (i := 1) rfl hp, he₀.not_builtin, hr⟩
    | some _ =>
      obtain ⟨y, m', hr⟩ := NT.post_hereEx (.arithL h₁ hb) hok (by simp [hk₁, hkb])
      exact ⟨_, y, y, m', .here, rfl, hr⟩
  | @arithR o kd a' b fe ty cat l ka k₁ ha h₁ ih =>
    cases hk₁ : k₁.done with
    | none =>
      obtain ⟨r₀, y, k', M', hp, hb', hr⟩ := ih (hok.arithR ha.2.1) hk₁
      exact ⟨r₀, y, _, M', .kid (i := 1) rfl hp, hb', hr⟩
    | some _ =>
    cases hka : ka.done with
    | none =>
      obtain ⟨r₀, y, ka', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red ha.1 hka
      exact ⟨r₀, y, _, Mr, .kid (i := 0) rfl hp, he₀.not_builtin, hr⟩
    | some _ =>
      obtain ⟨y, m', hr⟩ := NT.post_hereEx (.arithR ha h₁) hok (by simp [hk₁, hka])
      exact ⟨_, y, y, m', .here, rfl, hr⟩
  | @cmpL o kd a' b fe ty cat l k₁ kb h₁ hb ih =>
    cases hk₁ : k₁.done with
    | none =>
      obtain ⟨r₀, y, k', M', hp, hb', hr⟩ := ih (hok.cmpL hb.2.1) hk₁
      exact ⟨r₀, y, _, M', .kid (i := 0) rfl hp, hb', hr⟩
    | some _ =>
    cases hkb : kb.done with
    | none =>
      obtain ⟨r₀, y, kb', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red hb.1 hkb
      exact ⟨r₀, y, _, Mr, .kid (i := 1) rfl hp, he₀.not_builtin, hr⟩
    | some _ =>
      obtain ⟨y, m', hr⟩ := NT.post_hereEx (.cmpL h₁ hb) hok (by simp [hk₁, hkb])
      exact ⟨_, y, y, m', .here, rfl, hr⟩
  | @cmpR o kd a' b fe ty cat l ka k₁ ha h₁ ih =>
    cases hk₁ : k₁.done with
    | none =>
      obtain ⟨r₀, y, k', M', hp, hb', hr⟩ := ih (hok.cmpR ha.2.1) hk₁
      exact ⟨r₀, y, _, M', .kid (i := 1) rfl hp, hb', hr⟩
    | some _ =>
    cases hka : ka.done with
    | none =>
      obtain ⟨r₀, y, ka', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red ha.1 hka
      exact ⟨r₀, y, _, Mr, .kid (i := 0) rfl hp, he₀.not_builtin, hr⟩
    | some _ =>
      obtain ⟨y, m', hr⟩ := NT.post_hereEx (.cmpR ha h₁) hok (by simp [hk₁, hka])
      exact ⟨_, y, y, m', .here, rfl, hr⟩
end
end

section
variable {L : Linked} {a : Act} {m₀ : Mem} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool}
  {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {vs : List Val}
  {S : Ast.Expr → RExpr → Prop}

/-- **The return into the context**: the hole takes the call's value. -/
theorem NT.hole_ret {e : Ast.Expr} {k : RExpr} {fp : Footprint} (v : Val)
    (h : NT (fun x k => x = callGE f es fty gen tyg catg lg ∧ k = .hole fp) S e k) :
    ∃ k', PlugRet k (.hole fp) (.val v fp.settleCall) k' ∧
      NT (fun x k => x = callGE f es fty gen tyg catg lg ∧ k = .val v fp.settleCall) S e k' := by
  induction h with
  | inner h => obtain ⟨rfl, rfl⟩ := h; exact ⟨_, .here, .inner ⟨rfl, rfl⟩⟩
  | unary _ ih => obtain ⟨k', hp, h'⟩ := ih; exact ⟨_, .kid (i := 0) rfl hp, .unary h'⟩
  | logNot _ ih => obtain ⟨k', hp, h'⟩ := ih; exact ⟨_, .kid (i := 0) rfl hp, .logNot h'⟩
  | conv hc _ ih => obtain ⟨k', hp, h'⟩ := ih; exact ⟨_, .kid (i := 0) rfl hp, .conv hc h'⟩
  | arithL _ hb ih => obtain ⟨k', hp, h'⟩ := ih; exact ⟨_, .kid (i := 0) rfl hp, .arithL h' hb⟩
  | arithR ha _ ih => obtain ⟨k', hp, h'⟩ := ih; exact ⟨_, .kid (i := 1) rfl hp, .arithR ha h'⟩
  | cmpL _ hb ih => obtain ⟨k', hp, h'⟩ := ih; exact ⟨_, .kid (i := 0) rfl hp, .cmpL h' hb⟩
  | cmpR ha _ ih => obtain ⟨k', hp, h'⟩ := ih; exact ⟨_, .kid (i := 1) rfl hp, .cmpR ha h'⟩

/-- Every return into the context is that one. -/
theorem NT.hole_ret_inv {e : Ast.Expr} {k k' : RExpr} {fp fp' : Footprint} {v : Val} {X : Ctx}
    (hS : ∀ b kb, S b kb → ∃ e₀ m₀, PE X m₀ e₀ kb) (h : NT (fun x k => x = callGE f es fty gen tyg catg lg ∧ k = .hole fp) S e k)
    (hp : PlugRet k (.hole fp') (.val v fp'.settleCall) k') :
    fp' = fp ∧ NT (fun x k => x = callGE f es fty gen tyg catg lg ∧ k = .val v fp.settleCall) S e k' := by
  rcases h.plugRet_cases hp with ⟨x₀, k₀, k₀', ⟨rfl, rfl⟩, hp₀, hre⟩ | ⟨n, ty, kids, he, -⟩ | ⟨b, kb, kb', hb, hp₁⟩
  · obtain ⟨he, rfl⟩ := plugRet_hole hp₀
    cases he
    exact ⟨rfl, hre _ ⟨rfl, rfl⟩⟩
  · cases he
  · obtain ⟨e₀, m₀, hpe⟩ := hS b kb hb
    obtain ⟨_, he⟩ := plugRet_PE hp₁ hpe
    cases he

variable (R : CallRun L a m₀ f es fty gen tyg catg lg bg vs)

/-- **The siblings after the return**: in the return memory, which the call leaves them
alike in (`NestStable`). -/
theorem NT.toPost {e : Ast.Expr} {k : RExpr} {w : Val} {fp : Footprint} {Mr : Mem}
    (h : NT (fun x k => x = callGE f es fty gen tyg catg lg ∧ k = .val w fp) (Spre R) e k)
    (hst : NestStable ⟨L, a⟩ m₀ Mr (callGE f es fty gen tyg catg lg) e) (hfp : Reads fp) :
    NT (Hpost L a m₀ (callGE f es fty gen tyg catg lg) Mr w) (Spost L a m₀ Mr) e k := by
  have hsp : ∀ {b kb}, Spre R b kb → AllSub (ValsAgree ⟨L, a⟩ Mr m₀) b → Spost L a m₀ Mr b kb := by
    intro b kb hb hag
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hb.2.2.2
    exact ⟨hb.1.agree hag, hb.2.1, y, by rw [(hag b .refl).1, hy], hy⟩
  induction h with
  | inner h => obtain ⟨rfl, rfl⟩ := h; exact .inner ⟨_, _, rfl, hfp, .here⟩
  | unary _ ih => cases hst with | unary hst => exact .unary (ih hst)
  | logNot _ ih => cases hst with | logNot hst => exact .logNot (ih hst)
  | conv hc _ ih => cases hst with | conv hst => exact .conv hc (ih hst)
  | arithL _ hb ih =>
    cases hst with
    | arithL hst hag => exact .arithL (ih hst) (hsp hb hag)
    | arithR _ hst => exact absurd hb.2.1 (by simp [hst.noCall])
  | arithR ha _ ih =>
    cases hst with
    | arithR hag hst => exact .arithR (hsp ha hag) (ih hst)
    | arithL hst _ => exact absurd ha.2.1 (by simp [hst.noCall])
  | cmpL _ hb ih =>
    cases hst with
    | cmpL hst hag => exact .cmpL (ih hst) (hsp hb hag)
    | cmpR _ hst => exact absurd hb.2.1 (by simp [hst.noCall])
  | cmpR ha _ ih =>
    cases hst with
    | cmpR hag hst => exact .cmpR (hsp ha hag) (ih hst)
    | cmpL hst _ => exact absurd ha.2.1 (by simp [hst.noCall])
end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {a : Act}
  {m₀ : Mem} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool}
  {tyg : QualType} {catg : ValueCat} {lg : SrcPos}

/-- **After the call**: the context, its call returned, runs to its value in the return
memory, the trace unchanged. -/
theorem reach_nestPost (hIK : IKeep I K) {wr : Wrap} {c : ExprCont} {kk : Cont} {stk : List Frame}
    {Mr : Mem} {w : Val} {log : List Event} {e : Ast.Expr} (hw : wr.PendFree) (hc : NotAsm c)
    (hok : PostOK ⟨L, a⟩ m₀ Mr (callGE f es fty gen tyg catg lg) w e)
    (h : ∀ v fp, Reads fp → NestVal ⟨L, a⟩ m₀ Mr (callGE f es fty gen tyg catg lg) e w v Mr →
      I (.expr (wr.plug (.val v fp)) c kk a stk Mr, log) →
      Reach (openLTS L E) I W Q (.expr (wr.plug (.val v fp)) c kk a stk Mr, log)) :
    ∀ k, NT (Hpost L a m₀ (callGE f es fty gen tyg catg lg) Mr w) (Spost L a m₀ Mr) e k →
      I (.expr (wr.plug k) c kk a stk Mr, log) → Reach (openLTS L E) I W Q (.expr (wr.plug k) c kk a stk Mr, log) := by
  intro k
  induction hμ : μ k using Nat.strongRecOn generalizing k with
  | _ n ih =>
    intro hnt hI
    cases hd : k.done with
    | some _ =>
      obtain ⟨v, fp, rfl, hfp, hv⟩ := hnt.done_inner (by simp [hd])
      exact h v fp hfp hv hI
    | none =>
      obtain ⟨r₀, y, k', M', hp, hb, hr⟩ := hnt.post_progress hok hd
      refine reach_wsteps hw hc hd (hnt.notPend fun _ _ h => Hpost.notPend h)
        (fun r₀ x r' hp => hnt.post_inert hok hp) (fun r₀ x r' hp => hnt.post_inertRet hok hp)
        (not_exprConflict_of_reads (hnt.reads (fun _ _ h => Hpost.reads h) (fun _ _ h => h.1.reads)))
        ⟨r₀, y, k', M', hp, hb, hr⟩ hI fun r₀ x r' m' hp hr => ?_
      obtain ⟨rfl, hnt', hlt⟩ := hnt.post_step hok hp hr
      exact ih _ (hμ ▸ hlt) r' rfl hnt' (hIK.same rfl rfl hI)
end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {a : Act}
  {m₀ : Mem} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool}
  {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {vs : List Val}

/-- **reach_nestG: a call inside an otherwise pure integer expression `e`**, under a
wrapper `wr`. The call is a `CallRun` made at a memory `M₁` the run reaches (`R.Rel M₁`), of a
callee with an open specification. Once it returns `w` in `M`, `e`'s value is `v`
(`NestVal`), its siblings read as at `m₀` (`NestStable`), and the run goes on at `v`
under the wrapper, its calls settled. -/
theorem reach_nestG {Pre : List Event → List Val → Mem → Prop}
    {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {e : Ast.Expr} {wr : Wrap} {c : ExprCont}
    {kk : Cont} {stk : List Frame} {log : List Event}
    (hc : NotAsm c) (hw : wr.PendFree) (hO : OneCall (callGE f es fty gen tyg catg lg) e)
    (hsib : NestSibs ⟨L, a⟩ m₀ (callGE f es fty gen tyg catg lg) e) (ha : AsgFree e = true)
    (R : CallRun L a m₀ f es fty gen tyg catg lg bg vs)
    (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk)
    (hk : ∀ M₁, R.Rel M₁ → CallOK L a u sym d b fty bg es vs M₁)
    (hIK : IKeep I K) (hK : ∀ M₁, R.Rel M₁ → ∀ b, K b → b < M₁.next)
    (hI : I (.expr (wr.plug (.src e)) c kk a stk m₀, log))
    (hpre : ∀ M₁, R.Rel M₁ → Pre log vs M₁)
    (hsc : ∀ M₁ w log' M, R.Rel M₁ → Post log vs M₁ w log' M → ScalarVal w)
    (hst₀ : ∀ M₁, R.Rel M₁ → NestStable ⟨L, a⟩ m₀ M₁ (callGE f es fty gen tyg catg lg) e)
    (hstab : ∀ M₁ w log' M, R.Rel M₁ → Post log vs M₁ w log' M →
      NestStable ⟨L, a⟩ m₀ M (callGE f es fty gen tyg catg lg) e)
    (hdef : ∀ M₁ w log' M, R.Rel M₁ → Post log vs M₁ w log' M →
      ∃ v M', NestVal ⟨L, a⟩ m₀ M (callGE f es fty gen tyg catg lg) e w v M')
    (h : ∀ M₁ w log' M v M' fp, R.Rel M₁ → Post log vs M₁ w log' M → MemOK M → Reads fp →
      NestVal ⟨L, a⟩ m₀ M (callGE f es fty gen tyg catg lg) e w v M' →
      I (.expr (wr.settleCall.plug (.val v fp)) c kk a stk M', log') →
      Reach (openLTS L E) I W Q (.expr (wr.settleCall.plug (.val v fp)) c kk a stk M', log')) :
    Reach (openLTS L E) I W Q (.expr (wr.plug (.src e)) c kk a stk m₀, log) := by
  refine (reach_nestEnter R hc hw hk hIK (s₀ := .expr (wr.plug (.src e)) c kk a stk m₀) rfl hI m₀ _
    ⟨R.rel _ _ R.init, _, rfl, .inner (Hpre.of_src R hO hsib ha hst₀)⟩).bind ?_
  rintro _ ⟨M₁, k₁, fp, hrel, hfp, hnt, rfl⟩
  have hkM := hk M₁ hrel
  have hIe : I (entryState L u d b M₁ vs (.internal (wr.plug k₁) c kk a :: stk), log) :=
    hIK _ _ log m₀ _ rfl rfl
      (Kept.trans (Kept.of_blocks (R.rel_blocks M₁ hrel) (R.rel_next M₁ hrel)) (Kept.pushArgs hkM.fit hkM.ok.fresh (hK M₁ hrel))) hI
      ((HeapSame.of_blocks (R.rel_blocks M₁ hrel)).trans (HeapSame.pushArgs _ _ _ _)).ok
  refine hS log Q M₁ _ vs hstk hIe hkM.ok (hpre M₁ hrel) fun k' m₂ a' w log' hI' hfn hu hok₂ hpo => ?_
  have hkd : k₁.done = none := hnt.done fun _ _ h => by rw [h.2]; rfl
  have hkn : NotPend k₁ := hnt.notPend fun _ _ h => by rw [h.2]; simp [NotPend]
  obtain ⟨k₂, hp₂, -⟩ := hnt.hole_ret w
  refine reach_retInternal (by rw [hfn, hu]; exact hkM.callee.retMem) ((hsc _ _ _ _ hrel hpo).passable _)
    (by rw [hfn]; exact hkM.callee.noreturn) ⟨fp, _, wr.plugRet_lift hp₂⟩ hI' fun fp' e' hpr => ?_
  rcases wr.plugRet_inv hw hkd hkn hpr with ⟨f', k₀, hf, he, -, -⟩ | ⟨r'', hp', rfl⟩
  · cases f' <;> first | exact (hf _ rfl).elim | simp [WFrame.fill] at he
  obtain ⟨rfl, hnt'⟩ := hnt.hole_ret_inv (fun _ _ hb => ⟨_, _, hb.1⟩) hp'
  have hI₂ := hIK _ (.expr (wr.settleCall.plug r'') c kk a stk (m₂.freeAll k'.scopes)) log' m₂ _ rfl rfl
    (Kept.freeAll m₂ _) hI'
  obtain ⟨v, M', hv⟩ := hdef M₁ w log' _ hrel hpo
  cases hv.mem
  exact reach_nestPost hIK hw.settleCall hc ⟨hO, v, hv⟩
    (fun v fp hfp hv hI => h M₁ w log' _ v _ fp hrel hpo hok₂ hfp hv hI) r''
    (hnt'.toPost R (hstab M₁ w log' _ hrel hpo) (reads_settleCall hfp)) hI₂
end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {a : Act}
  {m₀ : Mem} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool}
  {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {vs : List Val}
  {Pre : List Event → List Val → Mem → Prop}
  {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
  {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody}

theorem NestVal.here_inv {w v : Val} {M M' : Mem} {X : Ctx}
    (h : NestVal X m₀ M (callGE f es fty gen tyg catg lg) (callGE f es fty gen tyg catg lg) w v M') :
    v = w ∧ M' = M := by
  cases h; exact ⟨rfl, rfl⟩

/-- **The call alone** (`OneCall.here`) under a wrapper: PR3a/PR3b's whole-expression rule
with a `CallRun`. -/
theorem reach_callRunG {wr : Wrap} {c : ExprCont} {kk : Cont} {stk : List Frame} {log : List Event}
    (hc : NotAsm c) (hw : wr.PendFree) (R : CallRun L a m₀ f es fty gen tyg catg lg bg vs)
    (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk)
    (hk : ∀ M₁, R.Rel M₁ → CallOK L a u sym d b fty bg es vs M₁)
    (hIK : IKeep I K) (hK : ∀ M₁, R.Rel M₁ → ∀ b, K b → b < M₁.next)
    (hI : I (.expr (wr.plug (.src (callGE f es fty gen tyg catg lg))) c kk a stk m₀, log))
    (hpre : ∀ M₁, R.Rel M₁ → Pre log vs M₁)
    (hsc : ∀ M₁ w log' M, R.Rel M₁ → Post log vs M₁ w log' M → ScalarVal w)
    (h : ∀ M₁ w log' M fp, R.Rel M₁ → Post log vs M₁ w log' M → MemOK M → Reads fp →
      I (.expr (wr.settleCall.plug (.val w fp)) c kk a stk M, log') →
      Reach (openLTS L E) I W Q (.expr (wr.settleCall.plug (.val w fp)) c kk a stk M, log')) :
    Reach (openLTS L E) I W Q (.expr (wr.plug (.src (callGE f es fty gen tyg catg lg))) c kk a stk m₀, log) :=
  reach_nestG hc hw .here .here rfl R hS hstk hk hIK hK hI hpre hsc (fun _ _ => .here) (fun _ _ _ _ _ _ => .here)
    (fun _ w' _ M' _ _ => ⟨w', M', .here⟩)
    fun M₁ w log' M v M' fp hrel hpo hok hfp hv hI' => by
      obtain ⟨rfl, rfl⟩ := hv.here_inv
      exact h M₁ _ log' _ fp hrel hpo hok hfp hI'

/-- **A one-call context is an operand** (`OpReach`), from one memory `m₀` and trace `log₀`:
its value `z` is the context's at the call's result (`NestVal`), with no store pending. -/
theorem OpReach.nest (hIK : IKeep I K) {e : Ast.Expr} {log₀ : List Event}
    (hO : OneCall (callGE f es fty gen tyg catg lg) e)
    (hsib : NestSibs ⟨L, a⟩ m₀ (callGE f es fty gen tyg catg lg) e) (ha : AsgFree e = true)
    (R : CallRun L a m₀ f es fty gen tyg catg lg bg vs)
    (hS : OpenSpec L E I W u d b Pre Post)
    (hk : ∀ M₁, R.Rel M₁ → CallOK L a u sym d b fty bg es vs M₁)
    (hK : ∀ M₁, R.Rel M₁ → ∀ b, K b → b < M₁.next)
    (hpre : ∀ M₁, R.Rel M₁ → Pre log₀ vs M₁)
    (hsc : ∀ M₁ w log' M, R.Rel M₁ → Post log₀ vs M₁ w log' M → ScalarVal w)
    (hst₀ : ∀ M₁, R.Rel M₁ → NestStable ⟨L, a⟩ m₀ M₁ (callGE f es fty gen tyg catg lg) e)
    (hstab : ∀ M₁ w log' M, R.Rel M₁ → Post log₀ vs M₁ w log' M →
      NestStable ⟨L, a⟩ m₀ M (callGE f es fty gen tyg catg lg) e)
    (hdef : ∀ M₁ w log' M, R.Rel M₁ → Post log₀ vs M₁ w log' M →
      ∃ v M', NestVal ⟨L, a⟩ m₀ M (callGE f es fty gen tyg catg lg) e w v M')
    (hint : ∀ M₁ w log' M v M', R.Rel M₁ → Post log₀ vs M₁ w log' M →
      NestVal ⟨L, a⟩ m₀ M (callGE f es fty gen tyg catg lg) e w v M' → ∃ z : Int, v = .int z) :
    OpReach L E I W Q a e (fun M log => M = m₀ ∧ log = log₀) fun z ps M' log' => ps = [] ∧
      ∃ M₁ w, R.Rel M₁ ∧ Post log₀ vs M₁ w log' M' ∧ MemOK M' ∧
        NestVal ⟨L, a⟩ m₀ M' (callGE f es fty gen tyg catg lg) e w (.int z) M' := by
  intro w c k stk M log hc hstk hw ⟨hM, hl⟩ hI hcont
  subst hM hl
  refine reach_nestG hc hw hO hsib ha R hS hstk hk hIK hK hI hpre hsc hst₀ hstab hdef
    fun M₁ w' log' M v M' fp hrel hpo hok hfp hv hI' => ?_
  obtain ⟨z, rfl⟩ := hint _ _ _ _ _ _ hrel hpo hv
  cases hv.mem
  exact hcont _ [] _ (.inr rfl) (.nil _) z fp M log' ⟨rfl, M₁, w', hrel, hpo, hok, hv⟩ hI'

/-- **`reach_nestG` over the frame** (design 5, sign-off (e)): the frame holds in every memory
of the call's run; the callee's postcondition gives its effect on the caller's memory
(`hPK`), and the frame holds after the return at the moved entry memory, the slots whose
block the call wrote forgotten. -/
theorem reach_vcg_nestG {m₀' : Mem} {S : List Scope} {e : Ast.Expr} {wr : Wrap} {c : ExprCont} {kk : Cont}
    {stk : List Frame} {log : List Event}
    (hc : NotAsm c) (hw : wr.PendFree) (hO : OneCall (callGE f es fty gen tyg catg lg) e)
    (hsib : NestSibs ⟨L, a⟩ m₀ (callGE f es fty gen tyg catg lg) e) (ha : AsgFree e = true)
    (R : CallRun L a m₀ f es fty gen tyg catg lg bg vs)
    (hF : ∀ M₁, R.Rel M₁ → FrB true L m₀' a S M₁)
    (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk)
    (hk : ∀ M₁, R.Rel M₁ → CallOK L a u sym d b fty bg es vs M₁)
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀'.next)
    (hI : I (.expr (wr.plug (.src e)) c kk a stk m₀, log))
    (hpre : ∀ M₁, R.Rel M₁ → Pre log vs M₁)
    (hsc : ∀ M₁ w log' M, R.Rel M₁ → Post log vs M₁ w log' M → ScalarVal w)
    (hst₀ : ∀ M₁, R.Rel M₁ → NestStable ⟨L, a⟩ m₀ M₁ (callGE f es fty gen tyg catg lg) e)
    (hstab : ∀ M₁ w log' M, R.Rel M₁ → Post log vs M₁ w log' M →
      NestStable ⟨L, a⟩ m₀ M (callGE f es fty gen tyg catg lg) e)
    (hdef : ∀ M₁ w log' M, R.Rel M₁ → Post log vs M₁ w log' M →
      ∃ v M', NestVal ⟨L, a⟩ m₀ M (callGE f es fty gen tyg catg lg) e w v M')
    (bs : List BlockId) (hPK : ∀ M₁ w log' M, R.Rel M₁ → Post log vs M₁ w log' M → ∃ cs, KeepsOn M₁ M bs cs)
    (h : ∀ M₁ w log' M v fp cs, R.Rel M₁ → Post log vs M₁ w log' M → KeepsOn M₁ M bs cs →
      FrB true L (overlay m₀' M bs cs) a (forget S bs) M → Reads fp →
      NestVal ⟨L, a⟩ m₀ M (callGE f es fty gen tyg catg lg) e w v M →
      I (.expr (wr.settleCall.plug (.val v fp)) c kk a stk M, log') →
      Reach (openLTS L E) I W Q (.expr (wr.settleCall.plug (.val v fp)) c kk a stk M, log')) :
    Reach (openLTS L E) I W Q (.expr (wr.plug (.src e)) c kk a stk m₀, log) :=
  reach_nestG hc hw hO hsib ha R hS hstk hk hIK
    (fun M₁ hrel b hb => Nat.lt_of_lt_of_le (hK b hb) (hF M₁ hrel).base.chain.next_le) hI hpre hsc hst₀ hstab hdef
    fun M₁ w log' M v M' fp hrel hpo hok hfp hv hI' => by
      cases hv.mem
      obtain ⟨cs, hC⟩ := hPK M₁ w log' M hrel hpo
      exact h M₁ w log' M v fp cs hrel hpo hC ((hF M₁ hrel).overwrite hC hok) hfp hv hI'

/-- **`OpReach.nest` over the frame**: the frame after the return is in the result. -/
theorem OpReach.vcg_nest (hIK : IKeep I K) {m₀' : Mem} {S : List Scope} {e : Ast.Expr} {log₀ : List Event}
    (hO : OneCall (callGE f es fty gen tyg catg lg) e)
    (hsib : NestSibs ⟨L, a⟩ m₀ (callGE f es fty gen tyg catg lg) e) (ha : AsgFree e = true)
    (R : CallRun L a m₀ f es fty gen tyg catg lg bg vs)
    (hF : ∀ M₁, R.Rel M₁ → FrB true L m₀' a S M₁)
    (hS : OpenSpec L E I W u d b Pre Post)
    (hk : ∀ M₁, R.Rel M₁ → CallOK L a u sym d b fty bg es vs M₁)
    (hK : ∀ b, K b → b < m₀'.next)
    (hpre : ∀ M₁, R.Rel M₁ → Pre log₀ vs M₁)
    (hsc : ∀ M₁ w log' M, R.Rel M₁ → Post log₀ vs M₁ w log' M → ScalarVal w)
    (hst₀ : ∀ M₁, R.Rel M₁ → NestStable ⟨L, a⟩ m₀ M₁ (callGE f es fty gen tyg catg lg) e)
    (hstab : ∀ M₁ w log' M, R.Rel M₁ → Post log₀ vs M₁ w log' M →
      NestStable ⟨L, a⟩ m₀ M (callGE f es fty gen tyg catg lg) e)
    (hdef : ∀ M₁ w log' M, R.Rel M₁ → Post log₀ vs M₁ w log' M →
      ∃ v M', NestVal ⟨L, a⟩ m₀ M (callGE f es fty gen tyg catg lg) e w v M')
    (hint : ∀ M₁ w log' M v M', R.Rel M₁ → Post log₀ vs M₁ w log' M →
      NestVal ⟨L, a⟩ m₀ M (callGE f es fty gen tyg catg lg) e w v M' → ∃ z : Int, v = .int z)
    (bs : List BlockId) (hPK : ∀ M₁ w log' M, R.Rel M₁ → Post log₀ vs M₁ w log' M → ∃ cs, KeepsOn M₁ M bs cs) :
    OpReach L E I W Q a e (fun M log => M = m₀ ∧ log = log₀) fun z ps M' log' => ps = [] ∧
      ∃ M₁ w cs, R.Rel M₁ ∧ Post log₀ vs M₁ w log' M' ∧ KeepsOn M₁ M' bs cs ∧
        FrB true L (overlay m₀' M' bs cs) a (forget S bs) M' ∧
        NestVal ⟨L, a⟩ m₀ M' (callGE f es fty gen tyg catg lg) e w (.int z) M' := by
  intro w c k stk M log hc hstk hw ⟨hM, hl⟩ hI hcont
  subst hM hl
  refine reach_vcg_nestG hc hw hO hsib ha R hF hS hstk hk hIK hK hI hpre hsc hst₀ hstab hdef bs hPK
    fun M₁ w' log' M v fp cs hrel hpo hC hF' hfp hv hI' => ?_
  obtain ⟨z, rfl⟩ := hint _ _ _ _ _ _ hrel hpo hv
  exact hcont _ [] _ (.inr rfl) (.nil _) z fp M log' ⟨rfl, M₁, w', cs, hrel, hpo, hC, hF', hv⟩ hI'
end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {a : Act}

theorem OpReach.mono {A : Ast.Expr} {Pre : Mem → List Event → Prop}
    {P P' : Int → List PendStore → Mem → List Event → Prop} (h : OpReach L E I W Q a A Pre P)
    (hP : ∀ z ps M log, P z ps M log → P' z ps M log) : OpReach L E I W Q a A Pre P' :=
  fun w c k stk M log hc hstk hw hpre hI hcont => h w c k stk M log hc hstk hw hpre hI
    fun w₁ ps w' h₁ h₂ z fp M' log' hp hI' => hcont w₁ ps w' h₁ h₂ z fp M' log' (hP _ _ _ _ hp) hI'

theorem PendsFired.nil_eq {M M' : Mem} (h : PendsFired [] M M') : M' = M := by
  cases h with
  | nil => rfl
  | fire i st hi => simp at hi

theorem perm_nil_append {psf ps' : List PendStore} (h : ([] : List PendStore).Perm (psf ++ ps')) :
    psf = [] ∧ ps' = [] := by
  have := List.perm_nil.mp h.symm
  simpa using this

/-- **The pure leaf over the frame**: the frame, in `Pre`, holds at the value (the memory is
unchanged). -/
theorem OpReach.vcg_pure (hIK : IKeep I K) {A : Ast.Expr} {Pre : Mem → List Event → Prop}
    (hv : ∀ M log, Pre M log → (pureVal ⟨L, a⟩ M A).isSome) :
    OpReach L E I W Q a A (fun M log => (∃ m₀' S', FrB true L m₀' a S' M) ∧ Pre M log)
      fun z ps M' log' => ps = [] ∧ (∃ m₀' S', FrB true L m₀' a S' M') ∧ Pre M' log' ∧
        pureVal ⟨L, a⟩ M' A = some z :=
  (OpReach.pure hIK fun M log h => hv M log h.2).mono fun _ _ _ _ ⟨h₁, ⟨hF, hp⟩, h₃⟩ => ⟨h₁, hF, hp, h₃⟩

/-- **`A && B` over the frame** (`reach_andG`), for operands that leave no store pending and
give the frame at their values: the frame holds at the result. -/
theorem reach_vcg_andG {A B : Ast.Expr} {ty : QualType} {cat : ValueCat} {l : SrcPos}
    {Pre : Mem → List Event → Prop} {PA : Int → List PendStore → Mem → List Event → Prop}
    {PB : Mem → List Event → Int → List PendStore → Mem → List Event → Prop}
    (hIK : IKeep I K)
    (hA : OpReach L E I W Q a A Pre PA)
    (hAF : ∀ z ps M log, PA z ps M log → ps = [] ∧ ∃ m₀' S', FrB true L m₀' a S' M)
    (hB : ∀ z M log, PA z [] M log → z ≠ 0 →
      OpReach L E I W Q a B (fun M' log' => M' = M ∧ log' = log) (PB M log))
    (hBF : ∀ M₁ log₁ y psB MB log', PB M₁ log₁ y psB MB log' → psB = [] ∧ ∃ m₀' S', FrB true L m₀' a S' MB) :
    OpReach L E I W Q a (.mk (.logAnd A B) ty cat l) Pre fun r ps' M' log' => ps' = [] ∧
      (∃ m₀' S', FrB true L m₀' a S' M') ∧
      ((PA 0 [] M' log' ∧ r = 0) ∨
        ∃ z M₁ log₁ y, PA z [] M₁ log₁ ∧ z ≠ 0 ∧ PB M₁ log₁ y [] M' log' ∧ r = if y ≠ 0 then 1 else 0) := by
  refine (reach_andG (PB := PB) hIK hA (fun z ps M log h => ?_) (fun z ps M log M₁ hPA hpf hz => ?_)
    (fun M₁ log₁ y psB MB log' h => ?_)).mono ?_
  · obtain ⟨rfl, -⟩ := hAF _ _ _ _ h
    exact ⟨by simp [PendsLive], by simp [PendsOut]⟩
  · obtain ⟨rfl, -⟩ := hAF _ _ _ _ hPA
    cases hpf.nil_eq
    exact hB z M log hPA hz
  · obtain ⟨rfl, -⟩ := hBF _ _ _ _ _ _ h
    exact ⟨by simp [PendsLive], by simp [PendsOut]⟩
  · rintro r ps' M' log' (⟨ps, M, hPA, hpf, rfl, rfl⟩ |
      ⟨z, ps, M, M₁, log₁, y, psB, MB, psf, hPA, hpf, hz, hPB, hperm, hpf₃, rfl⟩)
    · obtain ⟨rfl, hF⟩ := hAF _ _ _ _ hPA
      cases hpf.nil_eq
      exact ⟨rfl, hF, .inl ⟨hPA, rfl⟩⟩
    · obtain ⟨rfl, -⟩ := hAF _ _ _ _ hPA
      cases hpf.nil_eq
      obtain ⟨rfl, hF⟩ := hBF _ _ _ _ _ _ hPB
      obtain ⟨rfl, rfl⟩ := perm_nil_append hperm
      cases hpf₃.nil_eq
      exact ⟨rfl, hF, .inr ⟨z, M, log₁, y, hPA, hz, hPB, rfl⟩⟩

/-- **`A || B` over the frame** (`reach_orG`). -/
theorem reach_vcg_orG {A B : Ast.Expr} {ty : QualType} {cat : ValueCat} {l : SrcPos}
    {Pre : Mem → List Event → Prop} {PA : Int → List PendStore → Mem → List Event → Prop}
    {PB : Mem → List Event → Int → List PendStore → Mem → List Event → Prop}
    (hIK : IKeep I K)
    (hA : OpReach L E I W Q a A Pre PA)
    (hAF : ∀ z ps M log, PA z ps M log → ps = [] ∧ ∃ m₀' S', FrB true L m₀' a S' M)
    (hB : ∀ M log, PA 0 [] M log →
      OpReach L E I W Q a B (fun M' log' => M' = M ∧ log' = log) (PB M log))
    (hBF : ∀ M₁ log₁ y psB MB log', PB M₁ log₁ y psB MB log' → psB = [] ∧ ∃ m₀' S', FrB true L m₀' a S' MB) :
    OpReach L E I W Q a (.mk (.logOr A B) ty cat l) Pre fun r ps' M' log' => ps' = [] ∧
      (∃ m₀' S', FrB true L m₀' a S' M') ∧
      ((∃ z, PA z [] M' log' ∧ z ≠ 0 ∧ r = 1) ∨
        ∃ M₁ log₁ y, PA 0 [] M₁ log₁ ∧ PB M₁ log₁ y [] M' log' ∧ r = if y ≠ 0 then 1 else 0) := by
  refine (reach_orG (PB := PB) hIK hA (fun z ps M log h => ?_) (fun ps M log M₁ hPA hpf => ?_)
    (fun M₁ log₁ y psB MB log' h => ?_)).mono ?_
  · obtain ⟨rfl, -⟩ := hAF _ _ _ _ h
    exact ⟨by simp [PendsLive], by simp [PendsOut]⟩
  · obtain ⟨rfl, -⟩ := hAF _ _ _ _ hPA
    cases hpf.nil_eq
    exact hB M log hPA
  · obtain ⟨rfl, -⟩ := hBF _ _ _ _ _ _ h
    exact ⟨by simp [PendsLive], by simp [PendsOut]⟩
  · rintro r ps' M' log' (⟨z, ps, M, hPA, hpf, hz, rfl, rfl⟩ |
      ⟨ps, M, M₁, log₁, y, psB, MB, psf, hPA, hpf, hPB, hperm, hpf₃, rfl⟩)
    · obtain ⟨rfl, hF⟩ := hAF _ _ _ _ hPA
      cases hpf.nil_eq
      exact ⟨rfl, hF, .inl ⟨z, hPA, hz, rfl⟩⟩
    · obtain ⟨rfl, -⟩ := hAF _ _ _ _ hPA
      cases hpf.nil_eq
      obtain ⟨rfl, hF⟩ := hBF _ _ _ _ _ _ hPB
      obtain ⟨rfl, rfl⟩ := perm_nil_append hperm
      cases hpf₃.nil_eq
      exact ⟨rfl, hF, .inr ⟨M, log₁, y, hPA, hPB, rfl⟩⟩
end

end VerifiedCC.Logic.VCG
