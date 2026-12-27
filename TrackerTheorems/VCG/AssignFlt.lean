/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AssignLCS
import TrackerTheorems.VCG.Changes

/-!
# Assignment of a floating constant through an lvalue

`lhs = c`, for an lvalue `lhs` that `locVal` locates (a member `p->f`
of a pointer's object, a member of a static, an element), of a
non-volatile floating type, with no `volatile` object declaration found
through named variables (`volFree`), whose bytes are a writable slot of
a live, non-volatile object block (`SlotAt`: the whole block's type is
free of `volatile`, so a member of a struct with another, volatile member
is not covered), as in `VerifiedCCLogic/AssignLv.lean`, and a right operand
`c` that is a floating constant of the left operand's format: nauty's
`stats->grpsize1 = 1.0;` (nauty.c:469). The constant evaluates to its
bit pattern in one step and leaves memory unchanged (`Red.floatConst`).
The assignment then evaluates silently to that value, and its bytes are
written at the location (`setMem m b off (fltBytes f w)`,
`reach_assignLF`). The bytes are those of the unsigned integer of the
format's width (docs/design/FLOATS.md F11, `Mem.encode` of `.flt f`), so
the cell reads back as that integer (`cellValAt`).

* `fltBytes`, `fltBits`, `encode_fltConst`: a floating value's bytes and
  bits.
* `FC`: the forms of the constant's evaluation, `.src` and its value.
* `AsgLF`, `ALF` (the forms of the evaluation), `step_ALF`.
* `reach_assignLF`, `reach_assignLFStmt`.
* `reach_vcg_asgFltConstAt`: the statement over a frame of either mode,
  into a block whose frame entries, if it has any, all have layout
  `.obj` (`FrB.setMemAt`). Integer bytes are always `StoreOK`. The cell
  then reads back as the value's bits (`cellValAt_fltBytes`).
* `CellsAt.fltBytes64`: on a live block, a double cell of alignment 8
  holds the value's bits as one 8-byte unsigned cell (`CellsAt`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### A floating value's bytes -/

/-- The bytes of the floating value `w` in the format `f`: its bit
pattern, little-endian, as integer bytes. When `w` is a value of the
format `f` (`.f32` with `.f32`, `.f64` with `.f64`), this is
`Mem.encode (.flt f) w`; otherwise it is `[]`. -/
def fltBytes : FFmt → Val → List AByte
  | .f32, .f32 x => (bytesOfInt 4 x.toNat).map AByte.int
  | .f64, .f64 x => (bytesOfInt 8 x.toNat).map AByte.int
  | _, _ => []

/-- The bits of a floating value, as a nonnegative `Int` (the unsigned
integer of its width); `0` for a value that is not floating. -/
def fltBits : Val → Int
  | .f32 x => x.toNat
  | .f64 x => x.toNat
  | _ => 0

theorem encode_fltConst {f : FFmt} {n : FloatBits} {w : Val} (h : fltConst f n = some w) :
    Mem.encode (.flt f) w = some (fltBytes f w) := by
  cases f <;> cases n <;> simp [fltConst] at h <;> subst h <;> rfl

theorem fltBytes_eq {f : FFmt} {n : FloatBits} {w : Val} (h : fltConst f n = some w) :
    fltBytes f w = (bytesOfInt f.bytes (fltBits w)).map AByte.int := by
  cases f <;> cases n <;> simp [fltConst] at h <;> subst h <;> rfl

theorem fltBytes_length {f : FFmt} {n : FloatBits} {w : Val} (h : fltConst f n = some w) :
    (fltBytes f w).length = (Chunk.flt f).size := by
  rw [fltBytes_eq h]; simp [bytesOfInt, Chunk.size]

theorem wrapInt_fltBits {f : FFmt} {n : FloatBits} {w : Val} (h : fltConst f n = some w) :
    wrapInt false f.bytes (fltBits w) = fltBits w := by
  cases f <;> cases n <;> simp [fltConst] at h <;> subst h <;>
    simp [wrapInt, fltBits, FFmt.bytes] <;> omega

/-! ### The constant's evaluation -/

/-- **The forms of the evaluation of the right operand `rhs`**, a
floating constant of value `w`: the source, then the value with an empty
footprint. -/
inductive FC (rhs : Ast.Expr) (w : Val) : RExpr → Prop
  | src : FC rhs w (.src rhs)
  | val : FC rhs w (.val w [])

/-- `rhs` is a floating constant of value `w` in the format `f` of the
target. -/
def FltCst (X : Ctx) (rhs : Ast.Expr) (f : FFmt) (w : Val) : Prop :=
  ∃ n t c l fk, rhs = .mk (.floatConst n) t c l ∧ t.ty = .float fk ∧ fltFmt X.L.target fk = some f ∧
    fltConst f n = some w

section
variable {X : Ctx} {m : Mem} {rhs : Ast.Expr} {w : Val} {r : RExpr}

theorem FC.not_pend (h : FC rhs w r) : ∀ st r', r ≠ .pend st r' := by
  intro st r' he; subst he; cases h

theorem FC.done {fp : Footprint} (h : FC rhs w r) (hd : r.done = some fp) : r = .val w fp ∧ Reads fp := by
  cases h with
  | src => simp [RExpr.done] at hd
  | val => simp [RExpr.done] at hd; subst hd; exact ⟨rfl, reads_nil⟩

theorem FC.reads (h : FC rhs w r) : Reads r.touched := by
  cases h <;> exact reads_nil

theorem FC.step {f : FFmt} {m' : Mem} (hc : FltCst X rhs f w) (h : FC rhs w r) :
    ∀ {r₀ x r' : RExpr}, Plug r r₀ x r' → Red X r₀ m x m' → m' = m ∧ FC rhs w r' ∧ μ r' < μ r := by
  intro r₀ x r' hp hr
  obtain ⟨n, t, c, l, fk, rfl, ht, hf, hn⟩ := hc
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hr with
    | floatConst ht' hf' hn' =>
      rw [ht] at ht'; cases ht'
      rw [hf] at hf'; cases hf'
      rw [hn] at hn'; cases hn'
      exact ⟨rfl, .val, by simp [μ, esz]⟩
    | unfold hk => simp [kidsOf] at hk
    | vmUnfold hk => simp [vmKids] at hk
  | val => obtain ⟨rfl, -⟩ := plug_val hp; cases hr

theorem FC.progress {f : FFmt} (hc : FltCst X rhs f w) (h : FC rhs w r) (hd : r.done = none) :
    ∃ r₀ x r', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x m := by
  obtain ⟨n, t, c, l, fk, rfl, ht, hf, hn⟩ := hc
  cases h with
  | src => exact ⟨_, _, _, .here, rfl, .floatConst ht hf hn⟩
  | val => simp [RExpr.done] at hd

end

section
variable {L : Linked} {a : Act} {m : Mem} {rhs : Ast.Expr} {w : Val} {r : RExpr}

theorem FC.inert {f : FFmt} (hc : FltCst ⟨L, a⟩ rhs f w) (h : FC rhs w r) :
    ∀ r₀ x r', Plug r r₀ x r' → Inert L a m r₀ := by
  intro r₀ x r' hp
  obtain ⟨n, t, c, l, fk, rfl, -⟩ := hc
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem FC.inertRet {f : FFmt} (hc : FltCst ⟨L, a⟩ rhs f w) (h : FC rhs w r) :
    ∀ r₀ x r', PlugRet r r₀ x r' → Inert L a m r₀ := by
  intro r₀ x r' hp
  obtain ⟨n, t, c, l, fk, rfl, -⟩ := hc
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

end

/-! ### The assignment -/

/-- **The assignment `lhs = rhs` through an lvalue** writes the floating
value `w`, the value of the constant `rhs`, to the slot at offset `off`
of block `b`, accessed with chunk `.flt f` at alignment `al`. -/
structure AsgLF (X : Ctx) (m : Mem) (lhs rhs : Ast.Expr) (b off : Nat) (f : FFmt) (al : Nat) (w : Val) : Prop
    where
  loc : locVal X m lhs = some (.blk b off .whole)
  vol : volFree X lhs = true
  ty : (∃ fk, lhs.ty.ty = .float fk) ∧ lhs.ty.quals.volatile = false
  acc : accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some (.flt f, al)
  slot : SlotAt m b off (Chunk.flt f).size al
  cst : FltCst X rhs f w

/-- The forms of the evaluation. -/
inductive ALF (X : Ctx) (m : Mem) (lhs rhs : Ast.Expr) (ty : QualType) (cat : ValueCat) (loc : SrcPos)
    (b off : Nat) (f : FFmt) (w : Val) : RExpr → Mem → Prop
  | src : ALF X m lhs rhs ty cat loc b off f w (.src (.mk (.assign lhs rhs) ty cat loc)) m
  | node {kl kr} : PE X m lhs kl → FC rhs w kr → ALF X m lhs rhs ty cat loc b off f w (.op (.assign lhs rhs) ty [kl, kr]) m
  | pend {fp} : ALF X m lhs rhs ty cat loc b off f w (.pend (asgLPend b off (fltBytes f w)) (.val w fp)) m
  | done {fp} : ALF X m lhs rhs ty cat loc b off f w (.val w fp) (VerifiedCC.Logic.setMem m b off (fltBytes f w))

section
variable {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {b off : Nat} {f : FFmt} {al : Nat} {w : Val}

theorem AsgLF.enc (h : AsgLF X m lhs rhs b off f al w) : Mem.encode (.flt f) w = some (fltBytes f w) := by
  obtain ⟨_, _, _, _, _, -, -, -, hn⟩ := h.cst; exact encode_fltConst hn

theorem AsgLF.len (h : AsgLF X m lhs rhs b off f al w) : (fltBytes f w).length = (Chunk.flt f).size := by
  obtain ⟨_, _, _, _, _, -, -, -, hn⟩ := h.cst; exact fltBytes_length hn

theorem AsgLF.lhs_done (h : AsgLF X m lhs rhs b off f al w) {kl : RExpr} (hk : PE X m lhs kl)
    (hd : kl.done.isSome) : ∃ fp, Reads fp ∧ kl = .loc (.blk b off .whole) fp := by
  obtain ⟨q, fp, hq, hf, rfl⟩ := hk.done_loc hd (by simp [h.loc])
  rw [h.loc] at hq; cases hq; exact ⟨fp, hf, rfl⟩

theorem getElem_pair_pendFC {a : Ast.Expr} {ka kc r : RExpr} {i : Nat} {st : PendStore}
    (ha : PE X m a ka) (hc : FC rhs w kc) (h : [ka, kc][i]? = some (.pend st r)) : False := by
  match i, h with
  | 0, h => simp at h; subst h; exact ha.not_pend
  | 1, h => simp at h; subst h; exact hc.not_pend _ _ rfl

/-- The steps of the node with its operands evaluated that make a
value: the store. -/
theorem AsgLF.red_val (h : AsgLF X m lhs rhs b off f al w) {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : FC rhs w kr) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m (.val v' fp') m') :
    v' = w ∧ m' = VerifiedCC.Logic.setMem m b off (fltBytes f w) ∧
      fp'.getLast? = some (asgLTouch m lhs b off (.flt f)) ∧ Reads fp'.dropLast := by
  obtain ⟨⟨fk, htk⟩, htv⟩ := h.ty
  have ha := h.acc
  cases hred
  all_goals first
    | (simp_all [Ast.Expr.ty]; done)
    | (cases hl; done)
    | skip
  have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) _ = some _›
  have hst := ‹m.Store _ _ _ _ _ _ _›
  rw [ha] at hacc
  simp only [Option.some.injEq, Prod.mk.injEq] at hacc
  obtain ⟨rfl, rfl⟩ := hacc
  obtain ⟨f₁, hf₁, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
  cases hkl
  obtain ⟨hkr, hf₂⟩ := hr.done rfl
  cases hkr
  obtain ⟨rfl, rfl, rfl⟩ := store_slot_inv h.slot h.enc hst
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [asgLTouch]
  · simpa using reads_append hf₁ hf₂

/-- **The steps of the node**: the store, made or deferred. -/
theorem AsgLF.red_node (h : AsgLF X m lhs rhs b off f al w) {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : FC rhs w kr) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m r' m') :
    (∃ fp, r' = .val w fp ∧ m' = VerifiedCC.Logic.setMem m b off (fltBytes f w)) ∨
      (∃ fp, r' = .pend (asgLPend b off (fltBytes f w)) (.val w fp) ∧ m' = m) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := h.red_val hl hr hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f' ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨hv, rfl, hl', -⟩ := h.red_val hl hr hin
      subst v₀
      rw [hl'] at hlast
      cases hlast
      obtain ⟨blk, hb, -⟩ := h.slot
      have hlen := h.len
      simp only [asgLTouch] at hb₁ hb₂ ⊢
      rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
      rw [setMem_blocks_self hb] at hb₂
      have hbe := Option.some.inj hb₂; subst hbe
      refine .inr ⟨fp₀, ?_, ?_⟩
      · have := getBytes_setBytes_at blk off (fltBytes f w)
        rw [hlen] at this
        simp [asgLPend, this, rmwNode]
      · rw [← hlen]; exact setMem_revert hb rfl
    | pendLift _ hk => exact absurd hk (fun hk => getElem_pair_pendFC hl hr hk)
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .op _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- The node with both operands evaluated has a step, the store, in any
memory `m₁` where the destination satisfies `SlotAt`. -/
theorem AsgLF.red_exists (h : AsgLF X m lhs rhs b off f al w) {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : FC rhs w kr) (hdl : kl.done.isSome) (hdr : kr.done.isSome) {m₁ : Mem}
    (hs : SlotAt m₁ b off (Chunk.flt f).size al) : ∃ r' m', Red X (.op (.assign lhs rhs) ty [kl, kr]) m₁ r' m' := by
  obtain ⟨-, htv⟩ := h.ty
  obtain ⟨f₁, hf₁, rfl⟩ := h.lhs_done hl hdl
  obtain ⟨f₂, hf₂⟩ := Option.isSome_iff_exists.mp hdr
  obtain ⟨rfl, hf⟩ := hr.done hf₂
  exact ⟨_, _, .assign htv h.acc (noConflict_reads (by simp [hf₁, hf])) (store_slot hs h.enc)
    (not_writeClash_reads (reads_append hf₁ hf) _)⟩

/-- **The node is not undefined.** -/
theorem AsgLF.not_redUB (h : AsgLF X m lhs rhs b off f al w) {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : FC rhs w kr) : ¬ RedUB X (.op (.assign lhs rhs) ty [kl, kr]) m := by
  obtain ⟨⟨fk, htk⟩, htv⟩ := h.ty
  intro hu
  cases hu with
  | placed hrm hs hn =>
    exact hn (h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp)) (slotAt_revealMore hrm h.slot))
  | picked _ hrc =>
    obtain ⟨_, _, _, _, hrt, -⟩ := hrc
    simp [readTarget] at hrt
  | volObj hacc htv' hen hva hres hb₁ hvt hs =>
    obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨f₁', -, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
    cases hkl
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    exact not_volTouch (by simpa using namedObj_volFree h.vol) (h.slot.nonvol hb₁) hvt
  | volCplxStore hvol => simp [htv] at hvol
  | nullptrAccess hn =>
    cases kl <;> cases kr <;> simp only [NullptrRedex] at hn <;> simp_all
  | bitField _ hbf => cases hbf; cases hl
  | volBitField hba =>
    cases kl <;> cases kr <;> first | (simp [bfAccessed] at hba; done) | (cases hl <;> simp_all [bfAccessed])
  | volAgg hacc _ _ htc =>
    obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    simp_all
  | earlyRead hl' => simp [compoundLhs] at hl'
  | earlyVolObj hl' => simp [compoundLhs] at hl'
  | volVa hva => simp [vaAccessed] at hva

end

section
variable {L : Linked} {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {b off : Nat} {f : FFmt} {al : Nat} {w : Val}

theorem not_exprConflict_nodeFC {ty : QualType} {kl kr : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) (hr : FC rhs w kr) : ¬ ExprConflict (.op (.assign lhs rhs) ty [kl, kr]) :=
  not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hl.reads hr.reads)

theorem AsgLF.inert_node (h : AsgLF ⟨L, a⟩ m lhs rhs b off f al w) {ty : QualType} {kl kr : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) (hr : FC rhs w kr) : Inert L a m (.op (.assign lhs rhs) ty [kl, kr]) := by
  obtain ⟨⟨fk, htk⟩, htv⟩ := h.ty
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by
      intro _ _ _ _ hv
      cases hv with
      | store hvol => simp [htv] at hvol
    notVolRedex := by cases kl <;> cases kr <;> simp [VolRedex, htv]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn, htk] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := h.not_redUB hl hr
    slice := fun hs => h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp)) h.slot }

theorem AsgLF.red_pend (h : AsgLF ⟨L, a⟩ m lhs rhs b off f al w) {fp : Footprint} {r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.pend (asgLPend b off (fltBytes f w)) (.val w fp)) m r' m') :
    r' = .val w fp ∧ m' = VerifiedCC.Logic.setMem m b off (fltBytes f w) := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', -⟩ := h.slot
    simp only [asgLPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [VerifiedCC.Logic.setMem, hb', asgLPend]⟩

theorem AsgLF.inert_pend (h : AsgLF ⟨L, a⟩ m lhs rhs b off f al w) {fp : Footprint} :
    Inert L a m (.pend (asgLPend b off (fltBytes f w)) (.val w fp)) := by
  have hfire : ∀ m₁, SlotAt m₁ b off (Chunk.flt f).size al →
      ∃ r' m', Red ⟨L, a⟩ (.pend (asgLPend b off (fltBytes f w)) (.val w fp)) m₁ r' m' := by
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
      | placed hrm _ hn => exact hn (hfire _ (slotAt_revealMore hrm h.slot))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ h.slot }

/-- **The steps of the evaluation.** -/
theorem step_ALF {E : EnvSpec} {log : List Event} (ha : AsgLF ⟨L, a⟩ m lhs rhs b off f al w) {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {r : RExpr} {m' : Mem} (h : ALF ⟨L, a⟩ m lhs rhs ty cat loc b off f w r m')
    (hd : r.done = none) {c : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm c) {l : Option Event}
    {st : State} (hs : Step L E log (.expr r c k a stk m') l st) :
    l = none ∧ ∃ r' m'', st = .expr r' c k a stk m'' ∧ ALF ⟨L, a⟩ m lhs rhs ty cat loc b off f w r' m'' ∧
      acsW lhs rhs r' < acsW lhs rhs r := by
  cases h with
  | src =>
    have hin : Inert L a m (.src (.mk (.assign lhs rhs) ty cat loc)) := inert_src (by intros; simp)
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plug_src hp; exact hin)
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plugRet_src hp; exact hin)
      not_exprConflict_src hd hc hs
    obtain ⟨rfl, rfl⟩ := plug_src hp
    refine ⟨rfl, _, _, rfl, ?_⟩
    have hl : Good ⟨L, a⟩ m lhs := good_of_locVal ha.loc
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node (.src hl) .src, by simp [acsW, μl]⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node kl kr hl hr =>
    have hpos : ∀ r₀ x r', Plug (.op (.assign lhs rhs) ty [kl, kr]) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact ha.inert_node hl hr
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
      · exact hr.inert ha.cst _ _ _ hp'
    have hposr : ∀ r₀ x r', PlugRet (.op (.assign lhs rhs) ty [kl, kr]) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact ha.inert_node hl hr
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
      · exact hr.inertRet ha.cst _ _ _ hp'
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert hpos hposr (not_exprConflict_nodeFC hl hr) hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
    · rcases ha.red_node hl hr hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
      · exact ⟨.done, by simp [acsW]⟩
      · exact ⟨.pend, by simp [acsW]⟩
    · obtain ⟨rfl, hl', hlt⟩ := pe_plug_red hl hp' hred
      exact ⟨.node hl' hr, by simp only [acsW, μl]; omega⟩
    · obtain ⟨rfl, hr', hlt⟩ := hr.step ha.cst hp' hred
      exact ⟨.node hl hr', by simp only [acsW, μl]; omega⟩
  | @pend fp =>
    have hpos : ∀ r₀ x r', Plug (.pend (asgLPend b off (fltBytes f w)) (.val w fp)) r₀ x r' →
        Inert L a m r₀ := by
      intro r₀ x r' hp
      cases hp with
      | here => exact ha.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x r', PlugRet (.pend (asgLPend b off (fltBytes f w)) (.val w fp)) r₀ x r' →
        Inert L a m r₀ := by
      intro r₀ x r' hp
      cases hp with
      | here => exact ha.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert hpos hposr not_exprConflict_pend hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := ha.red_pend hred
      exact ⟨.done, by simp [acsW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => simp [RExpr.done] at hd

theorem step_ALF_exists {E : EnvSpec} {log : List Event} (ha : AsgLF ⟨L, a⟩ m lhs rhs b off f al w)
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {r : RExpr} {m' : Mem}
    (h : ALF ⟨L, a⟩ m lhs rhs ty cat loc b off f w r m') (hd : r.done = none) {c : ExprCont} {k : Cont}
    {stk : List Frame} : ∃ st, Step L E log (.expr r c k a stk m') none st := by
  cases h with
  | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
  | @node kl kr hl hr =>
    have hnc := not_exprConflict_nodeFC (ty := ty) (rhs := rhs) hl hr
    cases hdl : kl.done with
    | none =>
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
      exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
    | some _ =>
      cases hdr : kr.done with
      | none =>
        obtain ⟨r₀, x, r', hp, hb, hred⟩ := hr.progress ha.cst hdr
        exact step_of_red hnc hb (.kid (i := 1) rfl hp) hred
      | some _ =>
        obtain ⟨r', m'', hred⟩ := ha.red_exists (ty := ty) hl hr (by simp [hdl]) (by simp [hdr]) ha.slot
        exact step_of_red hnc rfl .here hred
  | pend =>
    obtain ⟨blk, hb, hok, -⟩ := ha.slot
    exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [asgLPend] using hb) hok.2.1)
  | done => simp [RExpr.done] at hd

end

/-! ### Reach rules -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}

/-- **An assignment of a floating constant through an lvalue evaluates
silently**, its bytes written, into a block not protected. -/
theorem reach_assignLF (hIK : IKeep I K) {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {b off : Nat} {f : FFmt}
    {al : Nat} {w : Val} (ha : AsgLF ⟨L, a⟩ m lhs rhs b off f al w) {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {c : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm c) (hK : ¬ K b)
    (hI : I (.expr (.src (.mk (.assign lhs rhs) ty cat loc)) c k a stk m, log))
    (hk : ∀ fp, I (.expr (.val w fp) c k a stk (VerifiedCC.Logic.setMem m b off (fltBytes f w)), log) →
      Reach (openLTS L E) I W Q (.expr (.val w fp) c k a stk (VerifiedCC.Logic.setMem m b off (fltBytes f w)), log)) :
    Reach (openLTS L E) I W Q (.expr (.src (.mk (.assign lhs rhs) ty cat loc)) c k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (.mk (.assign lhs rhs) ty cat loc)) c k a stk m) rfl
    (ALF ⟨L, a⟩ m lhs rhs ty cat loc b off f w) (acsW lhs rhs) ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m' h; cases h <;> first | exact Kept.refl _ | exact Kept.setMem hK _ _
  · intro r m' h hd; exact step_ALF_exists ha h hd
  · intro r m' h hd l st hs; exact step_ALF ha h hd hc hs
  · intro r m' h hd hI'
    cases h with
    | done => exact hk _ hI'
    | _ => simp [RExpr.done] at hd

/-- **A statement assigning a floating constant through an lvalue**, into
a block not protected. -/
theorem reach_assignLFStmt (hIK : IKeep I K) {lhs rhs : Ast.Expr} {ty cat loc} {k a stk m} {b off f al w}
    (ha : AsgLF ⟨L, a⟩ m lhs rhs b off f al w) (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m, log))
    (h : I (.stmt .null k a stk (VerifiedCC.Logic.setMem m b off (fltBytes f w)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (VerifiedCC.Logic.setMem m b off (fltBytes f w)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_assignLF hIK ha notAsm_discard hK hI₀ fun _ hI₁ => Only.reachSame hIK only_discardV rfl rfl hI₁ h

/-- **The written cell reads back as the value's bits**, as an unsigned
integer of the format's width (F11). -/
theorem cellValAt_fltBytes {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {b off : Nat} {f : FFmt} {al : Nat} {w : Val}
    (ha : AsgLF ⟨L, a⟩ m lhs rhs b off f al w) :
    cellValAt (VerifiedCC.Logic.setMem m b off (fltBytes f w)) b off f.bytes false al = some (fltBits w) := by
  obtain ⟨_, _, _, _, _, -, -, -, hn⟩ := ha.cst
  have hr : ReadAt m b off f.bytes al := by simpa [Chunk.size] using ha.slot.readAt
  rw [fltBytes_eq hn, cellValAt_setMem_self hr, wrapInt_fltBits hn]

variable {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`lhs = c;` through an lvalue, `c` a floating constant, into a block
whose frame entries, if it has any, all have layout `.obj`** (nauty.c:469,
`stats->grpsize1 = 1.0;`, into the caller-provided object that the
file-scope pointer `stats` points to). A floating value's bytes are
integer bytes, which satisfy `StoreOK` even into a shared block
(`StoreOK.ints`; the slot's own conditions are `SlotAt`'s). The
continuation receives the frame with `setMem` applied to both the entry
memory and the current one (`FrB.setMemAt`; for a block absent from the
entry memory, `setMem` leaves it as it is), the bound of `K`, and the cell
read back as the value's bits (`cellValAt_fltBytes`). -/
theorem reach_vcg_asgFltConstAt (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {lhs rhs : Ast.Expr} {b off : Nat}
    {f : FFmt} {al : Nat} {w : Val} (ha : AsgLF ⟨L, A⟩ M lhs rhs b off f al w)
    (hs : ∀ s ∈ flat S, s.b = b → ∃ n al, s.lay = .obj n al)
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log))
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ b off (fltBytes f w)) A S
        (VerifiedCC.Logic.setMem M b off (fltBytes f w)) →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off (fltBytes f w)).next) →
      cellValAt (VerifiedCC.Logic.setMem M b off (fltBytes f w)) b off f.bytes false al = some (fltBits w) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off (fltBytes f w)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off (fltBytes f w)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log) := by
  obtain ⟨_, _, _, _, _, -, -, -, hn⟩ := ha.cst
  have hF' := hF.setMemAt (bs := (bytesOfInt f.bytes (fltBits w)).map AByte.int) StoreOK.ints hs off
  rw [← fltBytes_eq hn] at hF'
  exact reach_assignLFStmt hIK ha hKb hI (h hF' (by simpa using hK) (cellValAt_fltBytes ha))

end

/-! ### A double cell -/

/-- **A double written into a live block holds its bits as one 8-byte
unsigned cell** (`CellsAt … 8 false [bits]`), when the access is
`(.flt .f64, 8)`, the x86-64 double's. This is the form downstream nauty
proofs state doubles in (their `DoubleAt`, `Spec/Mem.lean`, is this
`CellsAt`); no `DoubleAt` is defined in this repository. -/
theorem CellsAt.fltBytes64 {L : Linked} {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {b off : Nat} {w : Val}
    (ha : AsgLF ⟨L, a⟩ m lhs rhs b off .f64 8 w) (hl : LiveAt m b (off + 8) 8) :
    CellsAt (VerifiedCC.Logic.setMem m b off (fltBytes .f64 w)) b off 8 false [fltBits w] := by
  refine ⟨by simpa using hl.setMem, fun i hi => ?_⟩
  obtain rfl : i = 0 := by simpa using hi
  simpa [FFmt.bytes] using cellValAt_fltBytes ha

end VerifiedCC.Logic.VCG
