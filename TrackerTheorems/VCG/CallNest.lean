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

## Limits

Operands are integer-valued only: a pointer left operand (`p && ..`) is not covered.

`OpReach` takes a wrapper with no pending store (`Wrap.PendFree`), so an operand evaluated
while a sibling's store is pending above it is not covered. Example: in `(x = 1) + (c && d)`
the store to `x` lifts past `+` and wraps the evaluation of `c && d`.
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

end VerifiedCC.Logic.VCG
