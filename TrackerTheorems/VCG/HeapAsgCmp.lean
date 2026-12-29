/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapCompound
import TrackerTheorems.VCG.AsgCmpS

/-!
# `(lv = e) op R` whose operands read through heap pointers

nauty's orbjoin (nautil.c:284, `if ((orbits[i] = orbits[orbits[i]]) == i)`)
compares an assignment with a pure operand, `orbits` a pointer that may
be held in a cell as an uncommitted ambiguous `malloc` result. This is
`AsgCmpV.lean`'s `A op R` (`A` the bare assignment `lv = e`, an integer
comparison) for `lv`, `e` and `R` of the fragment (`HFrag`) reading
through the pointer cells `E`: the trees run in the real memory, related
(`RRel`) to partly evaluated trees of the view (`hview`), as for
`reach_assignH` (`HeapAssign.lean`). `A`'s node stores the real value
through the real location. Through a still-uncommitted location (`*q`)
that store itself records the choice (its `MStep` component) and cannot
be deferred (`Red.defer` asks `m.commit p true = m`); through a location
whose class an earlier step committed (`q[1]`: the pointer step `q + 1`)
the store may be deferred and lifted past the comparison's node
(`Red.pendLift`).

`R` may step before `A`'s store, while it is pending (in the memory
before it), and after it. Its reads avoid the written block in the view
(`LoadsAvoid`), its subexpressions' values agree in the views of the
memories before and after the store (`ValsAgree`), and the written block
holds none of `E`'s cells: after the store, `R`'s tree is related to
the view of the written entry memory, the memory satisfying `HInv`
relative to `setMem M b off bs` (`HInv.setMem`); such a memory factors
as the write applied to one satisfying `HInv` relative to `M`, with the
same choices (`HInv.of_setMem`).

`reach_cmpAsgH` and `reach_iteAsgH` deliver `HInv` relative to the
written entry memory; `reach_vcg_iteAsgHDest` factors it into the write
of a memory with `HInv` relative to `M` and delivers the frame, the
destination and `HCells` after the write. None gives the choice made.

* `HAC`: the syntax and numbers. `AHv`, `AH`: the forms.
* `AH.step`, `AH.exists`; `reach_cmpAsgH`, `reach_iteAsgH`.
* `reach_vcg_iteAsgHDest`: the `if` into a destination block
  (`HeapDest`), the frame carried. orbjoin's comparison is an `if`
  condition; no `while` form is given.
-/

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

namespace VerifiedCC.Logic.VCG

/-! ### Written memories of the run -/

section
variable {m₀ m : Mem} {E : List HCell} {b : BlockId} {off : Nat} {bs : List AByte}

theorem setMem_withChoice (m : Mem) (f : Nat → Option Bool) (b : BlockId) (off : Nat) (bs : List AByte) :
    VerifiedCC.Logic.setMem { m with ambChoice := f } b off bs =
      { VerifiedCC.Logic.setMem m b off bs with ambChoice := f } := by
  rw [setMem_eq, setMem_eq (m := m)]
  simp only [setMem_blocks_congr (m₁ := { m with ambChoice := f }) (m₂ := m) rfl b off bs]

theorem setMem_choiceOf' (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) (i : Nat) :
    (VerifiedCC.Logic.setMem m b off bs).choiceOf i = m.choiceOf i := by
  rw [setMem_eq]; rfl

theorem setMem_ambRep' (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) :
    (VerifiedCC.Logic.setMem m b off bs).ambRep = m.ambRep := by
  rw [setMem_eq]

theorem setMem_ambChoice' (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) :
    (VerifiedCC.Logic.setMem m b off bs).ambChoice = m.ambChoice := by
  rw [setMem_eq]

/-- **One byte write applied to both memories keeps `HInv`**, relative
to the written entry memory. -/
theorem HInv.setMem (hI : HInv m₀ E m) :
    HInv (VerifiedCC.Logic.setMem m₀ b off bs) E (VerifiedCC.Logic.setMem m b off bs) := by
  obtain ⟨⟨f, rfl⟩, hF, hc, hmo⟩ := hI
  have he := setMem_withChoice m₀ f b off bs
  refine ⟨⟨f, he⟩, ⟨fun _ _ => by rw [he], fun _ => by rw [he]; rfl, fun _ => by rw [he]; rfl,
    by rw [setMem_ambRep', setMem_ambRep'], fun i => ?_⟩, fun j => ?_, fun i v hv => ?_⟩
  · rw [setMem_choiceOf', setMem_choiceOf']; exact hF.choice i
  · rw [setMem_choiceOf', setMem_choiceOf', setMem_ambRep']; exact hc j
  · rw [setMem_ambChoice'] at hv ⊢; exact hmo i v hv

/-- **A memory with `HInv` relative to the written entry memory factors**
as the write applied to a memory with `HInv` relative to the entry
memory, with the same choices (not a memory the run need have passed
through: a choice made after the write is already in it). -/
theorem HInv.of_setMem {m' : Mem} (hI : HInv (VerifiedCC.Logic.setMem m₀ b off bs) E m') :
    ∃ m₁, HInv m₀ E m₁ ∧ m' = VerifiedCC.Logic.setMem m₁ b off bs := by
  obtain ⟨⟨f, rfl⟩, hF, hc, hmo⟩ := hI
  have he := setMem_withChoice m₀ f b off bs
  refine ⟨{ m₀ with ambChoice := f }, ⟨⟨f, rfl⟩, ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun i => ?_⟩,
    fun j => ?_, fun i v hv => ?_⟩, he.symm⟩
  · have := hF.choice i
    rw [setMem_choiceOf', ← he, setMem_choiceOf'] at this; exact this
  · have := hc j
    rw [setMem_choiceOf', ← he, setMem_choiceOf', setMem_ambRep'] at this; exact this
  · have := hmo i v (by rw [setMem_ambChoice']; exact hv)
    rw [← he, setMem_ambChoice'] at this; exact this

end

/-! ### The syntax and premises -/

/-- The syntax and numbers of `A op R`: `A` is `.assign lhs rhs`, of
integer value `v`, stored as `bs` with chunk `c` at offset `off` of block
`b`; `y` is `R`'s value in the view. -/
structure HAC where
  lhs : Ast.Expr
  rhs : Ast.Expr
  tyA : QualType
  catA : ValueCat
  locA : SrcPos
  o : CmpOp
  kc : CmpKind
  R : Ast.Expr
  fe' : Bool
  ty : QualType
  cat : ValueCat
  loc : SrcPos
  b : BlockId
  off : Nat
  c : Chunk
  al : Nat
  v : Int
  bs : List AByte
  y : Int

namespace HAC
variable (S : HAC)

/-- `A`. -/
abbrev A : Ast.Expr := .mk (.assign S.lhs S.rhs) S.tyA S.catA S.locA
/-- `A op R`. -/
abbrev Ex : Ast.Expr := .mk (.cmp S.o S.kc S.A S.R S.fe') S.ty S.cat S.loc
/-- The comparison's value. -/
abbrev z : Int := cmpRes S.o S.v S.y
/-- `A`'s deferred store. -/
abbrev P : PendStore := asgLPend S.b S.off S.bs
/-- The written entry memory. -/
abbrev wm (M : Mem) : Mem := VerifiedCC.Logic.setMem M S.b S.off S.bs

end HAC

/-- **The premises of `A op R`** at entry memory `M` and cells `E`. -/
structure HAC.OK (L : Linked) (a : Act) (M : Mem) (E : List HCell) (S : HAC) : Prop where
  asg : AsgH ⟨L, a⟩ M E S.lhs S.rhs S.b S.off S.c S.al (.int S.v)
  enc : Mem.encode S.c (.int S.v) = some S.bs
  kc : cmpIsInt S.kc
  rf : HFrag S.R
  rv : pureVal ⟨L, a⟩ (hview M E) S.R = some S.y
  agR : ∀ e₀, Sub e₀ S.R → ValsAgree ⟨L, a⟩ (hview (S.wm M) E) (hview M E) e₀
  avR : LoadsAvoid ⟨L, a⟩ (hview M E) S.b S.R
  ne : ∀ c ∈ E, c.sb ≠ S.b

section
variable {L : Linked} {a : Act} {M : Mem} {E : List HCell} {S : HAC} (hS : S.OK L a M E)
include hS

theorem HAC.OK.cells' : HCells (S.wm M) E := hS.asg.cells.setMem hS.ne

theorem HAC.OK.rv' : pureVal ⟨L, a⟩ (hview (S.wm M) E) S.R = some S.y := by
  rw [(hS.agR _ .refl).1]; exact hS.rv

theorem HAC.OK.avR' : LoadsAvoid ⟨L, a⟩ (hview (S.wm M) E) S.b S.R := hS.avR.agree hS.agR

/-- `R`'s tree, rebased from the view of the entry memory to that of the
written one. -/
theorem HAC.OK.rebase {kRv : RExpr} (h : PE ⟨L, a⟩ (hview M E) S.R kRv) :
    PE ⟨L, a⟩ (hview (S.wm M) E) S.R kRv := h.agree hS.agR

/-- The base of `R`'s tree: the entry memory or the written one. -/
theorem HAC.OK.base {B : Mem} (hB : B = M ∨ B = S.wm M) :
    HCells B E ∧ pureVal ⟨L, a⟩ (hview B E) S.R = some S.y ∧ LoadsAvoid ⟨L, a⟩ (hview B E) S.b S.R := by
  rcases hB with rfl | rfl
  · exact ⟨hS.asg.cells, hS.rv, hS.avR⟩
  · exact ⟨hS.cells', hS.rv', hS.avR'⟩

end

/-! ### `R`'s tree, against a base -/

section
variable {L : Linked} {a : Act} {B m : Mem} {E : List HCell} {R : Ast.Expr} {bx : BlockId}

/-- **A step of `R`'s related tree**, as `RRel.step`, the view's twin
still avoiding `bx`. -/
theorem RRel.stepT (hE : HCells B E) (hI : HInv B E m) {r rv : RExpr} (hrel : RRel E r rv)
    (hpe : PE ⟨L, a⟩ (hview B E) R rv) (hav : LoadsAvoid ⟨L, a⟩ (hview B E) bx R) (ht : TAvoid bx rv)
    {r₀ x r' : RExpr} (hp : Plug r r₀ x r') {m' : Mem} (hr : Red ⟨L, a⟩ r₀ m x m') :
    ∃ rv', PE ⟨L, a⟩ (hview B E) R rv' ∧ RRel E r' rv' ∧ W rv' < W rv ∧ HInv B E m' ∧ TAvoid bx rv' := by
  obtain ⟨rv₀, h₀, ex, back⟩ := hrel.plugE hp
  obtain ⟨_, hpa⟩ := ex rv₀
  obtain ⟨e₀, he₀, -⟩ := plug_PE hpa hpe
  obtain ⟨xv, hrv, hx, hm⟩ := hred hE hI he₀ h₀ hr
  obtain ⟨rv', hpb, hr'⟩ := back hx
  obtain ⟨e₁, he₁, bk⟩ := plug_PE hpb hpe
  obtain ⟨-, hx₁, hw⟩ := red_PE he₁ hrv
  obtain ⟨-, -, ht', -⟩ := hpe.step_agree (fun e₀ _ => valsAgree_refl e₀) hav ht hpb hrv
  exact ⟨rv', bk hx₁, hr', plug_W hpb hw, (hm.hInv hI), ht'⟩

/-- `R`'s related tree, done, is the view's value. -/
theorem RRel.r_done {y : Int} (hy : pureVal ⟨L, a⟩ (hview B E) R = some y) {r rv : RExpr} (hrel : RRel E r rv)
    (hpe : PE ⟨L, a⟩ (hview B E) R rv) {fp : Footprint} (hd : r.done = some fp) :
    r = .val (.int y) fp ∧ rv = .val (.int y) fp ∧ Reads fp := by
  rw [hrel.done_eq] at hd
  obtain ⟨v, f, hv, hf, rfl⟩ := hpe.done_val (by simp [hd]) (by simp [hy])
  rw [hy] at hv; cases hv
  simp [RExpr.done] at hd; subst hd
  cases hrel with
  | val _ => exact ⟨rfl, rfl, hf⟩

/-- `R`'s real tree reads only, avoiding `bx`, so it conflicts with no
footprint writing only `bx`. -/
theorem RRel.not_conflictT {r rv : RExpr} (hrel : RRel E r rv) (hpe : PE ⟨L, a⟩ (hview B E) R rv)
    (ht : TAvoid bx rv) {g : Footprint} (hg : WAt bx g) : ¬ Conflict r.touched g ∧ ¬ Conflict g r.touched := by
  have hr := hrel.reads hpe
  rw [hrel.touched_eq] at hr ⊢
  exact not_conflict_avoid hr ht hg

end

/-! ### `A`'s node -/

section
variable {X : Ctx} {m₀ m : Mem} {E : List HCell} {lhs rhs : Ast.Expr} {b : BlockId} {off : Nat} {c : Chunk}
  {al : Nat} {v : Int} {bs : List AByte}

/-- **The steps of `A`'s node**, its value `v`, its footprint writing only
`b`: the store made, its location's commit (the `MStep` component of the
one `Red.assign`) then its bytes, or deferred (only when the commit
changes nothing, `Red.defer`). -/
theorem AsgH.red_node_wat (h : AsgH X m₀ E lhs rhs b off c al (.int v)) (he : Mem.encode c (.int v) = some bs)
    (hI : HInv m₀ E m) {ty : QualType} {kl klv kr kv : RExpr} (hrl : RRel E kl klv) (hpl : PE X (hview m₀ E) lhs klv)
    (hrel : RRel E kr kv) (hpv : PE X (hview m₀ E) rhs kv) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m r' m') :
    ∃ fp m₁, WAt b fp ∧ MStep E m m₁ ∧
      ((r' = .val (.int v) fp ∧ m' = setMem m₁ b off bs) ∨ (r' = .pend (asgLPend b off bs) (.val (.int v) fp) ∧ m' = m)) := by
  have hwv : ∀ v' fp' m'', Red X (.op (.assign lhs rhs) ty [kl, kr]) m (.val v' fp') m'' → WAt b fp' := by
    intro v' fp' m'' hr
    obtain ⟨-, -, -, -, -, -, -, -, hlast, hrd⟩ := h.red_val hI hrl hpl hrel hpv hr
    exact wat_of_last hlast rfl hrd
  have hwp : ∀ st w fp, r' = .pend st (.val w fp) → WAt b fp := by
    intro st w fp hr'
    subst hr'
    cases hred with
    | defer _ _ hin => exact hwv _ _ _ hin
  obtain ⟨w, bs', fp, m₁, hw, he', hms, hc⟩ := h.red_node hI hrl hpl hrel hpv hred
  rw [hw.int, he] at he'; cases he'
  rw [hw.int] at hc
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨fp, m₁, hwv _ _ _ hred, hms, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨fp, m₁, hwp _ _ _ rfl, hms, .inr ⟨rfl, rfl⟩⟩

end

section
variable {L : Linked} {a : Act} {m : Mem} {b : BlockId} {off n al : Nat} {bs : List AByte}

/-- The outer `.pend` redex of a pending store into a slot, over any
expression, is inert. -/
theorem inert_pendSlotE (hs : SlotAt m b off n al) {e : RExpr} : Inert L a m (.pend (asgLPend b off bs) e) := by
  have hfire : ∀ m₁, SlotAt m₁ b off n al → ∃ r' m', Red ⟨L, a⟩ (.pend (asgLPend b off bs) e) m₁ r' m' := by
    intro m₁ hs
    obtain ⟨blk, hb, hok, -⟩ := hs
    exact ⟨_, _, .pendFire (by simpa [asgLPend] using hb) hok.2.1⟩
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
      | placed hrm _ hn => exact hn (hfire _ (slotAt_revealMore hrm hs))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ hs }

/-- A step of a pending store into a slot over any expression is its
firing. -/
theorem red_pendSlotE (hs : SlotAt m b off n al) {e r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.pend (asgLPend b off bs) e) m r' m') : r' = e ∧ m' = setMem m b off bs := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', -⟩ := hs
    simp only [asgLPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [setMem, hb', asgLPend]⟩

theorem exists_pendSlotE (hs : SlotAt m b off n al) (e : RExpr) :
    ∃ r' m', Red ⟨L, a⟩ (.pend (asgLPend b off bs) e) m r' m' := by
  obtain ⟨blk, hb, hok, -⟩ := hs
  exact ⟨_, _, .pendFire (by simpa [asgLPend] using hb) hok.2.1⟩

end

/-! ### The forms -/

section
variable (L : Linked) (a : Act) (M : Mem) (E : List HCell) (S : HAC)

/-- The forms of `A`, before its store. -/
inductive AHv : RExpr → Prop
  | src : AHv (.src S.A)
  | node {kl klv kr kv} : RRel E kl klv → PE ⟨L, a⟩ (hview M E) S.lhs klv → RRel E kr kv →
      PE ⟨L, a⟩ (hview M E) S.rhs kv → AHv (.op (.assign S.lhs S.rhs) S.tyA [kl, kr])
  | pend {fp} : WAt S.b fp → AHv (.pend S.P (.val (.int S.v) fp))

/-- **The forms of `A op R`**: an invariant on the real tree and memory
(reachability is the step proof's, from `AH.src`). Before `A`'s store,
the memory has `HInv` relative to the entry memory and `R`'s tree is
related against its view; after it, both relative to the written entry
memory. -/
inductive AH : RExpr → Mem → Prop
  | src : AH (.src S.Ex) M
  | node {m kA kR kRv} : HInv M E m → AHv L a M E S kA → RRel E kR kRv → PE ⟨L, a⟩ (hview M E) S.R kRv →
      TAvoid S.b kRv → AH (.op (.cmp S.o S.kc S.A S.R S.fe') S.ty [kA, kR]) m
  | vd {m fp kR kRv} : HInv (S.wm M) E m → WAt S.b fp → RRel E kR kRv →
      PE ⟨L, a⟩ (hview (S.wm M) E) S.R kRv → TAvoid S.b kRv →
      AH (.op (.cmp S.o S.kc S.A S.R S.fe') S.ty [.val (.int S.v) fp, kR]) m
  | lift {m fp kR kRv} : HInv M E m → WAt S.b fp → RRel E kR kRv → PE ⟨L, a⟩ (hview M E) S.R kRv →
      TAvoid S.b kRv → AH (.pend S.P (.op (.cmp S.o S.kc S.A S.R S.fe') S.ty [.val (.int S.v) fp, kR])) m
  | pval {m fp} : HInv M E m → AH (.pend S.P (.val (.int S.z) fp)) m
  | done {m fp} : HInv (S.wm M) E m → AH (.val (.int S.z) fp) m

end

/-- The work left. -/
def ahW (lhs rhs R : Ast.Expr) : RExpr → Nat
  | .src _ => 2 * (ew lhs + ew rhs + 3) + ew R + 6
  | .op _ _ [kA, kR] => 2 * asgLW lhs rhs kA + W kR + 3
  | .pend _ (.op _ _ [_, kR]) => W kR + 4
  | .pend _ _ => 1
  | _ => 0

section
variable {L : Linked} {a : Act} {M m : Mem} {E : List HCell} {S : HAC}

theorem AHv.not_done {k : RExpr} (h : AHv L a M E S k) : k.done = none := by cases h <;> rfl

theorem AHv.wat {k : RExpr} (h : AHv L a M E S k) : WAt S.b k.touched := by
  cases h with
  | src => exact wat_nil
  | node hrl hpl hrel hpv =>
    simpa [RExpr.touched, touchedList] using
      wat_append (bx := S.b) (wat_reads (hrl.reads hpl)) (wat_append (wat_reads (hrel.reads hpv)) wat_nil)
  | pend hf => simpa [RExpr.touched] using hf

theorem AHv.nc {k : RExpr} (h : AHv L a M E S k) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hrl hpl hrel hpv => exact not_exprConflict_nodeH hrl hpl hrel hpv
  | pend => exact not_exprConflict_pend
end

/-! ### The comparison's node -/

section
variable {L : Linked} {a : Act} {B M m : Mem} {E : List HCell} {S : HAC}

theorem nc_pairH {fp : Footprint} {kR kRv : RExpr} (hf : WAt S.b fp) (hrel : RRel E kR kRv)
    (hpe : PE ⟨L, a⟩ (hview B E) S.R kRv) (ht : TAvoid S.b kRv) :
    ¬ KidsConflict (unseqKids (.cmp S.o S.kc S.A S.R S.fe') [.val (.int S.v) fp, kR]) := by
  obtain ⟨h₁, h₂⟩ := hrel.not_conflictT hpe ht (g := fp) hf
  exact not_kidsConflict_pair h₂ h₁

theorem inert_vdH (hk : cmpIsInt S.kc) (hy : pureVal ⟨L, a⟩ (hview B E) S.R = some S.y) {fp : Footprint}
    {kR kRv : RExpr} (hf : WAt S.b fp) (hrel : RRel E kR kRv) (hpe : PE ⟨L, a⟩ (hview B E) S.R kRv)
    (ht : TAvoid S.b kRv) : Inert L a m (.op (.cmp S.o S.kc S.A S.R S.fe') S.ty [.val (.int S.v) fp, kR]) :=
  inert_cmpV hk fun f₁ f₂ hd₁ hd₂ => by
    simp [RExpr.done] at hd₁; subst hd₁
    obtain ⟨h₁, h₂⟩ := hrel.not_conflictT hpe ht hf
    obtain ⟨rfl, -, -⟩ := hrel.r_done hy hpe hd₂
    exact ⟨_, _, rfl, rfl, noConflict_pair h₂ h₁⟩

theorem inert_nodeH (hk : cmpIsInt S.kc) {kA kR : RExpr} (hA : AHv L a M E S kA) :
    Inert L a m (.op (.cmp S.o S.kc S.A S.R S.fe') S.ty [kA, kR]) :=
  inert_cmpV hk fun f₁ f₂ hd₁ _ => by rw [hA.not_done] at hd₁; cases hd₁

theorem nc_vdH {fp : Footprint} {kR kRv : RExpr} (hf : WAt S.b fp) (hrel : RRel E kR kRv)
    (hpe : PE ⟨L, a⟩ (hview B E) S.R kRv) (ht : TAvoid S.b kRv) :
    ¬ ExprConflict (.op (.cmp S.o S.kc S.A S.R S.fe') S.ty [.val (.int S.v) fp, kR]) :=
  not_exprConflict_two (by rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1) (hrel.not_exprConflict hpe)
    (nc_pairH hf hrel hpe ht)

end

section
variable {L : Linked} {a : Act} {M : Mem} {E : List HCell} {S : HAC} (hS : S.OK L a M E)
include hS

omit hS in
theorem AH.nc {k : RExpr} {m : Mem} (h : AH L a M E S k m) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node _ hA hrel hpe ht =>
    refine not_exprConflict_two hA.nc (hrel.not_exprConflict hpe) ?_
    obtain ⟨h₁, h₂⟩ := hrel.not_conflictT hpe ht hA.wat
    exact not_kidsConflict_pair h₂ h₁
  | vd _ hf hrel hpe ht => exact nc_vdH hf hrel hpe ht
  | lift _ hf hrel hpe ht => exact not_exprConflict_pend' (nc_vdH hf hrel hpe ht)
  | pval => exact not_exprConflict_pend
  | done => rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1

theorem AHv.inert {k r₀ x k' : RExpr} {m : Mem} (hI : HInv M E m) (h : AHv L a M E S k) (hp : Plug k r₀ x k') :
    Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hrl hpl hrel hpv =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hS.asg.inert_node hI hrl hpl hrel hpv
    · exact hrl.inert_at hS.asg.cells hI hpl hp'
    · exact hrel.inert_at hS.asg.cells hI hpv hp'
  | pend =>
    cases hp with
    | here => exact inert_pendSlot (hS.asg.slotAt hI)
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val

theorem AHv.inertRet {k r₀ x k' : RExpr} {m : Mem} (hI : HInv M E m) (h : AHv L a M E S k)
    (hp : PlugRet k r₀ x k') : Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hrl hpl hrel hpv =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hS.asg.inert_node hI hrl hpl hrel hpv
    · exact hrl.inert_ret hS.asg.cells hI hpl hp'
    · exact hrel.inert_ret hS.asg.cells hI hpv hp'
  | pend =>
    cases hp with
    | here => exact inert_pendSlot (hS.asg.slotAt hI)
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val

theorem AH.inert {k r₀ x k' : RExpr} {m : Mem} (h : AH L a M E S k m) (hp : Plug k r₀ x k') :
    Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hI hA hrel hpe ht =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact inert_nodeH hS.kc hA
    · exact hA.inert hS hI hp'
    · exact hrel.inert_at hS.asg.cells hI hpe hp'
  | vd hI hf hrel hpe ht =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact inert_vdH hS.kc hS.rv' hf hrel hpe ht
    · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    · exact hrel.inert_at hS.cells' hI hpe hp'
  | lift hI hf hrel hpe ht =>
    cases hp with
    | here => exact inert_pendSlotE (hS.asg.slotAt hI)
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact inert_vdH hS.kc hS.rv hf hrel hpe ht
      · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
      · exact hrel.inert_at hS.asg.cells hI hpe hp'
  | pval hI =>
    cases hp with
    | here => exact inert_pendSlotE (hS.asg.slotAt hI)
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | done => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem AH.inertRet {k r₀ x k' : RExpr} {m : Mem} (h : AH L a M E S k m) (hp : PlugRet k r₀ x k') :
    Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hI hA hrel hpe ht =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact inert_nodeH hS.kc hA
    · exact hA.inertRet hS hI hp'
    · exact hrel.inert_ret hS.asg.cells hI hpe hp'
  | vd hI hf hrel hpe ht =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact inert_vdH hS.kc hS.rv' hf hrel hpe ht
    · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    · exact hrel.inert_ret hS.cells' hI hpe hp'
  | lift hI hf hrel hpe ht =>
    cases hp with
    | here => exact inert_pendSlotE (hS.asg.slotAt hI)
    | pend hp =>
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact inert_vdH hS.kc hS.rv hf hrel hpe ht
      · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
      · exact hrel.inert_ret hS.asg.cells hI hpe hp'
  | pval hI =>
    cases hp with
    | here => exact inert_pendSlotE (hS.asg.slotAt hI)
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | done => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

end

/-! ### Steps -/

section
variable {L : Linked} {a : Act} {M : Mem} {E : List HCell} {S : HAC} (hS : S.OK L a M E)
include hS

/-- **A step of `A`**, before its store, from a memory with `HInv`: an
unwritten form of less work with `HInv` again, or `A`'s value with the
memory the write applied to one with `HInv`. -/
theorem AHv.step {k r₀ x k' : RExpr} {m m' : Mem} (hI : HInv M E m) (h : AHv L a M E S k)
    (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ m x m') :
    (HInv M E m' ∧ AHv L a M E S k' ∧ asgLW S.lhs S.rhs k' < asgLW S.lhs S.rhs k) ∨
      (∃ fp m₁, k' = .val (.int S.v) fp ∧ WAt S.b fp ∧ HInv M E m₁ ∧ m' = setMem m₁ S.b S.off S.bs) := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact .inl ⟨hI, .node (.src hS.asg.lfrag) (.src hS.asg.lhs_good) (.src hS.asg.frag) (.src hS.asg.rhs_good),
        by simp [asgLW, Wl, W]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kl klv kr kv hrl hpl hrel hpv =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
    · obtain ⟨fp, m₁, hf, hms, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
        hS.asg.red_node_wat hS.enc hI hrl hpl hrel hpv hred
      · exact .inr ⟨fp, m₁, rfl, hf, hms.hInv hI, rfl⟩
      · exact .inl ⟨hI, .pend hf, by simp [asgLW]⟩
    · obtain ⟨klv', hpl', hrl', hlt, hI'⟩ := hrl.step hS.asg.cells hI hpl hp' hred
      refine .inl ⟨hI', .node hrl' hpl' hrel hpv, ?_⟩
      have h₁ := hrl.W_eq
      have h₂ := hrl'.W_eq
      simp [asgLW, Wl]; omega
    · obtain ⟨kv', hpv', hrel', hlt, hI'⟩ := hrel.step hS.asg.cells hI hpv hp' hred
      refine .inl ⟨hI', .node hrl hpl hrel' hpv', ?_⟩
      have h₁ := hrel.W_eq
      have h₂ := hrel'.W_eq
      simp [asgLW, Wl]; omega
  | @pend fp hf =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_pendSlot (hS.asg.slotAt hI) hred
      exact .inr ⟨fp, m, rfl, hf, hI, rfl⟩
    | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; cases hred

theorem AH.step {k r₀ x k' : RExpr} {m m' : Mem} (h : AH L a M E S k m) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ m x m') : AH L a M E S k' m' ∧ ahW S.lhs S.rhs S.R k' < ahW S.lhs S.rhs S.R k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.node (.refl M E) .src (.src hS.rf) (.src (.inl (by simp [hS.rv]))) TAvoid.src,
        by simp [ahW, asgLW, W]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node m kA kR kRv hI hA hrel hpe ht =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩ | ⟨kR', hp', rfl⟩
    · obtain ⟨st, e', rfl, rfl, rfl⟩ := red_cmpNode hS.kc hA.not_done
        (fun _ _ he => by subst he; exact hrel.not_pend rfl) hred
      cases hA with
      | pend hf => exact ⟨.lift hI hf hrel hpe ht, by simp [ahW, asgLW]; omega⟩
    · rcases hA.step hS hI hp' hred with ⟨hI', hA', hw⟩ | ⟨fp, m₁, rfl, hf, hI₁, rfl⟩
      · exact ⟨.node hI' hA' hrel hpe ht, by simp [ahW]; omega⟩
      · refine ⟨.vd hI₁.setMem hf hrel (hS.rebase hpe) ht, ?_⟩
        cases hA <;> simp [ahW, asgLW, Wl] <;> omega
    · obtain ⟨kRv', hpe', hrel', hlt, hI', ht'⟩ := hrel.stepT hS.asg.cells hI hpe hS.avR ht hp' hred
      refine ⟨.node hI' hA hrel' hpe' ht', ?_⟩
      have h₁ := hrel.W_eq
      have h₂ := hrel'.W_eq
      simp [ahW]; omega
  | @vd m fp kR kRv hI hf hrel hpe ht =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩ | ⟨kR', hp', rfl⟩
    · obtain ⟨rfl, y, fR, rfl, rfl⟩ := red_cmpV hS.kc (fun _ _ he => by subst he; exact hrel.not_pend rfl) hred
      obtain ⟨he, -, -⟩ := hrel.r_done hS.rv' hpe rfl
      cases he
      exact ⟨.done hI, by simp [ahW]⟩
    · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
    · obtain ⟨kRv', hpe', hrel', hlt, hI', ht'⟩ := hrel.stepT hS.cells' hI hpe hS.avR' ht hp' hred
      refine ⟨.vd hI' hf hrel' hpe' ht', ?_⟩
      have h₁ := hrel.W_eq
      have h₂ := hrel'.W_eq
      simp [ahW]; omega
  | @lift m fp kR kRv hI hf hrel hpe ht =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_pendSlotE (hS.asg.slotAt hI) hred
      exact ⟨.vd hI.setMem hf hrel (hS.rebase hpe) ht, by simp [ahW, asgLW]⟩
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩ | ⟨kR', hp', rfl⟩
      · obtain ⟨rfl, y, fR, rfl, rfl⟩ := red_cmpV hS.kc (fun _ _ he => by subst he; exact hrel.not_pend rfl) hred
        obtain ⟨he, -, -⟩ := hrel.r_done hS.rv hpe rfl
        cases he
        exact ⟨.pval hI, by simp [ahW]⟩
      · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
      · obtain ⟨kRv', hpe', hrel', hlt, hI', ht'⟩ := hrel.stepT hS.asg.cells hI hpe hS.avR ht hp' hred
        refine ⟨.lift hI' hf hrel' hpe' ht', ?_⟩
        have h₁ := hrel.W_eq
        have h₂ := hrel'.W_eq
        simp [ahW]; omega
  | @pval m fp hI =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_pendSlot (hS.asg.slotAt hI) hred
      exact ⟨.done hI.setMem, by simp [ahW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => obtain ⟨rfl, -⟩ := plug_val hp; cases hred

theorem AH.exists {k : RExpr} {m : Mem} (h : AH L a M E S k m) (hd : k.done = none) :
    ∃ r₀ x k' m', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ m x m' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node m kA kR kRv hI hA hrel hpe ht =>
    cases hA with
    | src => exact ⟨_, _, _, _, .kid (i := 0) rfl .here, .unfold rfl, rfl⟩
    | @node kl klv kr kv hrl hpl hrel' hpv =>
      have hp0 : ∀ {r₀ x k'}, Plug (.op (.assign S.lhs S.rhs) S.tyA [kl, kr]) r₀ x k' →
          ∃ k'', Plug (.op (.cmp S.o S.kc S.A S.R S.fe') S.ty [.op (.assign S.lhs S.rhs) S.tyA [kl, kr], kR]) r₀ x k'' :=
        fun hp => ⟨_, .kid (i := 0) rfl hp⟩
      cases hdl : kl.done with
      | none =>
        obtain ⟨r₀, x, r', m'', hp, hb, hred⟩ := hrl.exists_red hS.asg.cells hI hpl hdl
        obtain ⟨_, hp'⟩ := hp0 (.kid (i := 0) rfl hp)
        exact ⟨_, _, _, _, hp', hred, hb⟩
      | some _ =>
        cases hdr : kr.done with
        | none =>
          obtain ⟨r₀, x, r', m'', hp, hb, hred⟩ := hrel'.exists_red hS.asg.cells hI hpv hdr
          obtain ⟨_, hp'⟩ := hp0 (.kid (i := 1) rfl hp)
          exact ⟨_, _, _, _, hp', hred, hb⟩
        | some _ =>
          obtain ⟨r', m'', hred⟩ := hS.asg.red_exists (ty := S.tyA) hrl hpl hrel' hpv (by simp [hdl]) (by simp [hdr])
            (hS.asg.slotAt hI) (hS.asg.ptrTo hI hrl hpl)
          obtain ⟨_, hp'⟩ := hp0 .here
          exact ⟨_, _, _, _, hp', hred, rfl⟩
    | pend hf =>
      obtain ⟨r', m', hr⟩ := exists_pendSlotE (L := L) (a := a) (bs := S.bs) (hS.asg.slotAt hI) (.val (.int S.v) _)
      exact ⟨_, _, _, _, .kid (i := 0) rfl .here, hr, rfl⟩
  | @vd m fp kR kRv hI hf hrel hpe ht =>
    cases hdR : kR.done with
    | none =>
      obtain ⟨r₀, x, r', m'', hp, hb, hred⟩ := hrel.exists_red hS.cells' hI hpe hdR
      exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, hb⟩
    | some f =>
      obtain ⟨h₁, h₂⟩ := hrel.not_conflictT hpe ht hf
      obtain ⟨rfl, -, -⟩ := hrel.r_done hS.rv' hpe hdR
      exact ⟨_, _, _, _, .here, .cmpInt hS.kc (noConflict_pair h₂ h₁), rfl⟩
  | lift hI =>
    obtain ⟨r', m', hr⟩ := exists_pendSlotE (L := L) (a := a) (bs := S.bs) (hS.asg.slotAt hI) _
    exact ⟨_, _, _, _, .here, hr, rfl⟩
  | pval hI =>
    obtain ⟨r', m', hr⟩ := exists_pendSlotE (L := L) (a := a) (bs := S.bs) (hS.asg.slotAt hI) _
    exact ⟨_, _, _, _, .here, hr, rfl⟩
  | done => simp [RExpr.done] at hd

end

/-! ### Reach rules -/

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {M : Mem} {E : List HCell} {S : HAC}

/-- **`A op R` evaluates silently** to the comparison of `A`'s value with
`R`'s view value, the exit memory with `HInv` relative to the written
entry memory. -/
theorem reach_cmpAsgH (hIK : IKeep I K) (hS : S.OK L a M E) {ec : ExprCont} {k : Cont} {stk : List Frame}
    (hc : NotAsm ec) (hK : ¬ K S.b) (hI : I (.expr (.src S.Ex) ec k a stk M, log))
    (hk : ∀ m fp, HInv (S.wm M) E m → I (.expr (.val (.int S.z) fp) ec k a stk m, log) →
      Reach (openLTS L E') I W Q (.expr (.val (.int S.z) fp) ec k a stk m, log)) :
    Reach (openLTS L E') I W Q (.expr (.src S.Ex) ec k a stk M, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src S.Ex) ec k a stk M) rfl (AH L a M E S) (ahW S.lhs S.rhs S.R)
    ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m h
    have hw : Kept K M (S.wm M) := Kept.setMem hK _ _
    cases h with
    | src => exact Kept.refl _
    | node hI' => exact Kept.of_blocks hI'.blocks (Nat.le_of_eq hI'.next.symm)
    | vd hI' => exact Kept.blocks_congr hI'.blocks hI'.next hw
    | lift hI' => exact Kept.of_blocks hI'.blocks (Nat.le_of_eq hI'.next.symm)
    | pval hI' => exact Kept.of_blocks hI'.blocks (Nat.le_of_eq hI'.next.symm)
    | done hI' => exact Kept.blocks_congr hI'.blocks hI'.next hw
  · intro r m h hd
    obtain ⟨r₀, x, k', m', hp, hred, hb⟩ := h.exists hS hd
    exact step_of_red h.nc hb hp hred
  · intro r m h hd l st hs
    obtain ⟨rfl, r₀, x, r', m', hp, hred, rfl⟩ := step_inert (fun _ _ _ hp => h.inert hS hp)
      (fun _ _ _ hp => h.inertRet hS hp) h.nc hd hc hs
    obtain ⟨h', hw'⟩ := h.step hS hp hred
    exact ⟨rfl, r', m', rfl, h', hw'⟩
  · intro r m h hd hI'
    cases h with
    | done hI'' => exact hk _ _ hI'' hI'
    | _ => simp [RExpr.done] at hd

/-- **`if (A op R) t else e`**. -/
theorem reach_iteAsgH (hIK : IKeep I K) (hS : S.OK L a M E) {t e : Stmt} {k : Cont} {stk : List Frame}
    (hK : ¬ K S.b) (hI : I (.stmt (.ite S.Ex t e) k a stk M, log))
    (hk : ∀ m, HInv (S.wm M) E m → I (.stmt (if S.z ≠ 0 then t else e) k a stk m, log) →
      Reach (openLTS L E') I W Q (.stmt (if S.z ≠ 0 then t else e) k a stk m, log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite S.Ex t e) k a stk M, log) :=
  Only.reachSame hIK ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl rfl hI fun hI₀ =>
    reach_cmpAsgH hIK hS notAsm_ite hK hI₀ fun m _ hm hI₁ => Only.reachSame hIK only_iteV rfl rfl hI₁ (hk m hm)

end

/-! ### For a destination block, the frame carried -/

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`if ((lhs = e) op R) tb else eb` into a destination block**, the
comparison's left operand the bare assignment, an integer comparison
(`cmpIsInt`), `lhs` a non-volatile integer lvalue (`volFree`, of a type
`intTy` admits), `lhs`, `e` and `R` of the fragment, which may read
through the heap pointer cells `E` (orbjoin's `if ((orbits[i] = orbits[orbits[i]]) == i)`
through a cell that may hold an uncommitted ambiguous `malloc` result):
as `reach_vcg_assignHDestInt`, the view locating `lhs` at offset `off`
of a `HeapDest` block `b` and evaluating `e` to an integer `v`; `R` has
view value `y`, its reads avoid `b` in the view (`LoadsAvoid`), its
subexpressions' view values agree across the write (`ValsAgree`), and
`b` holds none of `E`'s cells. `M₁` is `M`'s bytes with the exit
choices (`HInv` relative to `M`; not the choice made), as the entry
memory `m₀'` is to `m₀`, the same choices `f` keeping every raw entry
(`some v`) of `m₀`'s table; the branch the comparison of `v` with `y`
picks runs at the branch memory `setMem M₁ b off …`, with the frame written on both
sides, the protected blocks' bound, the destination kept and the cells
in the written memory. -/
theorem reach_vcg_iteAsgHDest (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {lhs rhs : Ast.Expr}
    {E : List HCell} (hE : HCells M E) (hl : HFrag lhs) {pv : Ptr} (hloc : locVal ⟨L, A⟩ (hview M E) lhs = some pv)
    {b : BlockId} {off : Nat} (hlit : litC (hview M E) pv = .blk b off .whole) (hvol : volFree ⟨L, A⟩ lhs = true)
    {n : Nat} {sg : Bool} {al : Nat} (hacc : accessOf L.target (L.enums A.unit) lhs.ty = some (.int n sg, al))
    (hit : intTy lhs.ty = true) (hs : SlotAt M b off n al) (hd : HeapDest m₀ M b) (hf : HFrag rhs) {v : Int}
    (hv : pureVal ⟨L, A⟩ (hview M E) rhs = some v)
    {tyA : QualType} {catA : ValueCat} {locA : SrcPos} {o : CmpOp} {kcm : CmpKind} {R : Ast.Expr} {fe' : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {y : Int} (hkc : cmpIsInt kcm) (hR : HFrag R)
    (hy : pureVal ⟨L, A⟩ (hview M E) R = some y)
    (hag : ∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (hview (setMem M b off ((bytesOfInt n v).map AByte.int)) E)
      (hview M E) e₀)
    (hav : LoadsAvoid ⟨L, A⟩ (hview M E) b R) (hne : ∀ c ∈ E, c.sb ≠ b) {tS eS : Stmt}
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (.mk (.cmp o kcm (.mk (.assign lhs rhs) tyA catA locA) R fe') ty cat loc) tS eS) k A stk M,
      log))
    (h : ∀ m₀' M₁, FrB heap L m₀' A S M₁ → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HInv M E M₁ →
      (∃ f, M₁ = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) →
      FrB heap L (setMem m₀' b off ((bytesOfInt n v).map AByte.int)) A S
        (setMem M₁ b off ((bytesOfInt n v).map AByte.int)) →
      (∀ b', K b' → b' < (setMem m₀' b off ((bytesOfInt n v).map AByte.int)).next) →
      HeapDest (setMem m₀' b off ((bytesOfInt n v).map AByte.int)) (setMem M₁ b off ((bytesOfInt n v).map AByte.int))
        b →
      HCells (setMem M₁ b off ((bytesOfInt n v).map AByte.int)) E →
      I (.stmt (if cmpRes o v y ≠ 0 then tS else eS) k A stk (setMem M₁ b off ((bytesOfInt n v).map AByte.int)),
        log) →
      Reach (openLTS L E') I W Q
        (.stmt (if cmpRes o v y ≠ 0 then tS else eS) k A stk (setMem M₁ b off ((bytesOfInt n v).map AByte.int)),
          log)) :
    Reach (openLTS L E') I W Q
      (.stmt (.ite (.mk (.cmp o kcm (.mk (.assign lhs rhs) tyA catA locA) R fe') ty cat loc) tS eS) k A stk M,
        log) := by
  have ha : AsgH ⟨L, A⟩ M E lhs rhs b off (.int n sg) al (.int v) :=
    ⟨hl, ⟨pv, hloc, hlit⟩, hvol, hacc, by simpa [Chunk.size] using hs, hE, hf, .inl ⟨n, sg, v, rfl, rfl, hit, hv⟩⟩
  let J : HAC := ⟨lhs, rhs, tyA, catA, locA, o, kcm, R, fe', ty, cat, loc, b, off, .int n sg, al, v,
    (bytesOfInt n v).map AByte.int, y⟩
  have hJ : J.OK L A M E :=
    { asg := ha, enc := encode_int n sg v, kc := hkc, rf := hR, rv := hy, agR := hag, avR := hav, ne := hne }
  refine reach_iteAsgH (S := J) hIK hJ hKb hI fun m hm hI' => ?_
  obtain ⟨M₁, hI₁, rfl⟩ := HInv.of_setMem hm
  obtain ⟨m₀', hF', hfr, hn, f, hM, h₀⟩ := hF.heapInv hI₁
  -- The raw choices kept: `HInv.mono` from `M`, whose table is the entry memory's (`FrB.choice`).
  have hq : ∃ f, M₁ = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
      ∀ i v, m₀.ambChoice i = some v → f i = some v :=
    ⟨f, hM, h₀, fun i v hv => by
      have h' := hI₁.mono i v (by rw [hF.choice.1]; exact hv)
      rw [hM] at h'; exact h'⟩
  have hd₁ : HeapDest m₀' M₁ b := hd.heapInv hI₁ hn
  exact h m₀' M₁ hF' hfr hn hI₁ hq (hF'.setMemDest hd₁ _ off) (by simpa [hn] using hK) (hd₁.setMem b off _)
    ((hI₁.cells hE).setMem hne) hI'

end

end VerifiedCC.Logic.VCG
