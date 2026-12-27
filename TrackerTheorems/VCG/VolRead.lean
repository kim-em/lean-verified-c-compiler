/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.PtrEq

/-!
# A volatile integer variable as a test

`if (v)` and `while (v)` on a `volatile` integer variable `v`, as nauty's
`if (nauty_kill_request)` (nauty.c:640, 751). The lvalue conversion of a
volatile-qualified lvalue is no `Red` step (`Red.load` asks a
non-volatile one) but a volatile access (`Step.vol`, `VolStep.load`):
an event `.vol false addr av`, the value read from memory, and the
address of the object revealed (docs/C-SEMANTICS.md, *Volatile accesses*).

The rules here cover a variable whose block already has an address
(`Block.addr`, as the startup gives every shared block, `InitMem`), so
the reveal is `Reveal.known` and the memory is unchanged; and whose
bytes are integer bytes (`vcellVal`, `cellValAt`'s reading without the
check that the block has no volatile bit). The event is recorded in the
history of the innermost pending frame (`recordEv`), and appended to the
trace, which the rules' invariant `I` must accept (`hIe`).

* `vcellVal`: the integer a volatile object holds.
* `reach_volRead`: the read, to its value; `reach_testVol`, a test of
  the value read; `reach_iteVol` and `reach_whileVol`, the statements.

The memory is unchanged, so a frame (`Fr`) of the memory holds in the
continuations as it is. The rules are not tagged `c_stmt`: their premise
`hIe` (the invariant accepts the event) is the caller's, so `c_vcg` stops
at such a statement, and the rule is applied by hand.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### The integer a volatile object holds -/

/-- `ReadOK` without the check that the block has no volatile bit. -/
def VReadOK (blk : Block) (off n al : Nat) : Prop :=
  0 < n ∧ blk.alive = true ∧ blk.isObject = true ∧ off + n ≤ blk.size ∧ BlkAligned blk al ∧ al ∣ off ∧ 0 < al

instance (blk : Block) (off n al : Nat) : Decidable (VReadOK blk off n al) := by unfold VReadOK; infer_instance

/-- **The integer at offset `off` of block `b`**, read with the chunk
`.int n s` and alignment `al`, whatever the block's volatile bits:
`cellValAt` but for `blockVolFree`. -/
def vcellVal (m : Mem) (b : BlockId) (off n : Nat) (s : Bool) (al : Nat) : Option Int :=
  match m.blocks b with
  | some blk => if VReadOK blk off n al then (intsOf (Mem.getBytes blk off n)).map (intOfBytes s) else none
  | none => none

theorem vcellVal_some {m : Mem} {b : BlockId} {off n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : vcellVal m b off n s al = some v) :
    ∃ blk ints, m.blocks b = some blk ∧ VReadOK blk off n al ∧ intsOf (Mem.getBytes blk off n) = some ints ∧
      v = intOfBytes s ints := by
  unfold vcellVal at h
  split at h
  · rename_i blk hb
    split at h
    · rename_i hok
      obtain ⟨ints, hi, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨blk, ints, hb, hok, hi, rfl⟩
    · cases h
  · cases h

/-- A non-volatile read's value is a volatile one's. -/
theorem vcellVal_of_cellValAt {m : Mem} {b : BlockId} {off n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : cellValAt m b off n s al = some v) : vcellVal m b off n s al = some v := by
  obtain ⟨blk, ints, hb, hok, hi, rfl⟩ := cellValAt_some h
  have hok' : VReadOK blk off n al := ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1, hok.2.2.2.2.2.1,
    hok.2.2.2.2.2.2.1⟩
  simp [vcellVal, hb, hok', hi]

theorem resolve_vat {m : Mem} {ps : PtrSub} {b : BlockId} {blk : Block} {off n al : Nat} (hb : m.blocks b = some blk)
    (hok : VReadOK blk off n al) : m.Resolve (.blk b off ps) n al b off :=
  .blk hb hok.2.1 hok.2.2.1 hok.2.2.2.1 (hok.2.2.2.2.1.aligned hb hok.2.2.2.2.2.1)

/-- **A volatile cell's read reads its value**, leaving the memory as it is. -/
theorem load_vcell {m : Mem} {ps : PtrSub} {b : BlockId} {off n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : vcellVal m b off n s al = some v) : m.Load (.int n s) al (.blk b off ps) b off m (.int v) := by
  obtain ⟨blk, ints, hb, hok, hi, rfl⟩ := vcellVal_some h
  exact .mk (resolve_vat hb hok) hb (.int (exposeFrags_of_ints _ hi) (intBytes_of_ints _ hi))

theorem load_vcell_inv {m : Mem} {b : BlockId} {off n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : vcellVal m b off n s al = some v) {ps : PtrSub} {b' off' : Nat} {m' : Mem} {v' : Val}
    (hl : m.Load (.int n s) al (.blk b off ps) b' off' m' v') : b' = b ∧ off' = off ∧ m' = m ∧ v' = .int v := by
  obtain ⟨blk, ints, hb, hok, hi, rfl⟩ := vcellVal_some h
  cases hl with
  | mk hr hb' hd =>
    obtain ⟨rfl, rfl⟩ := resolve_at_inv hr
    rw [hb] at hb'; cases hb'
    simp only [Mem.commit, Chunk.size] at hd
    cases hd with
    | int he hbytes =>
      obtain rfl := exposeFrags_ints hi he
      rw [intBytes_of_ints _ hi] at hbytes; cases hbytes
      exact ⟨rfl, rfl, rfl, rfl⟩
    | indet _ _ he hbytes =>
      obtain rfl := exposeFrags_ints hi he
      rw [intBytes_of_ints _ hi] at hbytes; cases hbytes

theorem loadV_vcell {m : Mem} {ps : PtrSub} {b : BlockId} {off n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : vcellVal m b off n s al = some v) : m.LoadV (.int n s) al (.blk b off ps) b off m (.int v) :=
  Mem.LoadV.ofLoad (load_vcell h) (by simp)

theorem vcellVal_byte {m : Mem} {b : BlockId} {off n : Nat} {s : Bool} {al : Nat} {v : Int} {blk : Block}
    (h : vcellVal m b off n s al = some v) (hb : m.blocks b = some blk) {i : Nat} (hi : i < n) :
    ∃ x, blk.contents (off + i) = .int x := by
  obtain ⟨blk', ints, hb', -, hints, -⟩ := vcellVal_some h
  rw [hb] at hb'; cases hb'
  exact intsOf_mem hints _ (by simp [Mem.getBytes]; exact ⟨i, hi, by simp⟩)

theorem loadV_vcell_inv {m : Mem} {b : BlockId} {off n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : vcellVal m b off n s al = some v) {ps : PtrSub} {b' off' : Nat} {m' : Mem} {v' : Val}
    (hl : m.LoadV (.int n s) al (.blk b off ps) b' off' m' v') : b' = b ∧ off' = off ∧ m' = m ∧ v' = .int v := by
  cases hl with
  | char hc =>
    cases hc with
    | load hl _ => exact load_vcell_inv h hl
    | regLike hl => exact absurd (load_vcell_inv h hl).2.2.2 (by simp)
    | undef hl => exact absurd (load_vcell_inv h hl).2.2.2 (by simp)
    | pick hl => exact absurd (load_vcell_inv h hl).2.2.2 (by simp)
  | wide _ hl hx hp _ =>
    obtain ⟨rfl, rfl, -, -⟩ := load_vcell_inv h hl
    cases hp with
    | mk hb _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      obtain ⟨x, hx'⟩ := vcellVal_byte h hb (i := i) (by simpa [hx, Chunk.size] using hi)
      rw [hx'] at hu; cases hu
  | other _ hl => exact load_vcell_inv h hl

/-- A volatile cell reads the same in a memory that reads at least as
`m` does (`ShapeLE`: more addresses revealed). -/
theorem vcellVal_le {m₁ m : Mem} {b : BlockId} (h : ShapeLE m₁ m b) {off n : Nat} {s : Bool} {al : Nat} {v : Int}
    (hv : vcellVal m b off n s al = some v) : vcellVal m₁ b off n s al = some v := by
  obtain ⟨blk, ints, hb, hok, hi, rfl⟩ := vcellVal_some hv
  rcases h with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, hle⟩
  · rw [hb] at h₂; cases h₂
  · rw [hb] at h₂; cases h₂
    have hg : Mem.getBytes blk₁ off n = Mem.getBytes blk off n := by simp [Mem.getBytes, hle.2.2.2.2.1]
    obtain ⟨e1, e2, e3, e4, -, -, e7⟩ := hle
    have hal : BlkAligned blk₁ al := by
      rcases hok.2.2.2.2.1 with h | ⟨a, ha, h⟩
      · exact .inl (e2 ▸ h)
      · exact .inr ⟨a, e7 a ha, h⟩
    have hobj : blk₁.isObject = blk.isObject := by simp [Block.isObject, e4]
    have hok₁ : VReadOK blk₁ off n al :=
      ⟨hok.1, e3 ▸ hok.2.1, hobj ▸ hok.2.2.1, e1 ▸ hok.2.2.2.1, hal, hok.2.2.2.2.2.1, hok.2.2.2.2.2.2⟩
    simp [vcellVal, h₁, hok₁, hg, hi]

/-! ### The steps of the read -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem}
  {r : VarRef} {t : QualType} {l : SrcPos} {cst fe : Bool} {rp : List ConvKind} {ty : QualType} {cat : ValueCat}
  {loc : SrcPos} {c : ExprCont} {k : Cont} {stk : List Frame}

/-- The conversion node over an operand not yet done is inert. -/
theorem inert_vconv {ik : IntKind} (ht : t.ty = .int ik) :
    Inert L a m (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [.src (.mk (.var r) t .lvalue l)]) := by
  have hk : (RExpr.src (.mk (.var r) t .lvalue l)).done = none := rfl
  have hsl : RedInSlice L.target (L.enums a.unit) (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty
      [.src (.mk (.var r) t .lvalue l)]) → False := fun hs => by have := hs.1 _ (List.mem_singleton_self _); simp [RExpr.done] at this
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by
      intro hv
      unfold VolRedex at hv
      split at hv <;> simp_all [RExpr.done]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      obtain ⟨-, -, ⟨c', hc'⟩, -⟩ := hagg
      change t.ty = _ at hc'
      rw [ht] at hc'; cases hc'
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu
      all_goals first
        | (simp [RExpr.done] at hk; done)
        | exact hsl ‹_›
        | (cases ‹BFRedex _ _ _›; done)
        | (simp_all [accessed, NullptrRedex]; done)
        | (cases ‹BFRedex _ _ _›)
    slice := fun hs => (hsl hs).elim }

/-- **The source of the read** unfolds to the conversion over the
variable. -/
theorem step_vsrc (hc : NotAsm c) {l' : Option Event} {s : State}
    (hs : Step L E log (.expr (.src (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc)) c k a stk m)
      l' s) :
    l' = none ∧ s = .expr (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [.src (.mk (.var r) t .lvalue l)])
      c k a stk m := by
  have hin : Inert L a m (.src (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc)) :=
    inert_src (by intros; simp)
  obtain ⟨rfl, r₀, x, r', m', hp, hred, rfl⟩ := step_inert
    (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plug_src hp; exact hin)
    (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plugRet_src hp; exact hin)
    not_exprConflict_src rfl hc hs
  obtain ⟨rfl, rfl⟩ := plug_src hp
  cases hred with
  | unfold hk => simp [kidsOf] at hk; subst hk; exact ⟨rfl, rfl⟩
  | vmUnfold hk => simp [vmKids] at hk

/-- **The variable** designates its block. -/
theorem step_vvar {ik : IntKind} (ht : t.ty = .int ik) {b : BlockId} (hb : refBlock ⟨L, a⟩ r = some b)
    (hc : NotAsm c) {l' : Option Event} {s : State}
    (hs : Step L E log (.expr (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [.src (.mk (.var r) t .lvalue l)])
      c k a stk m) l' s) :
    l' = none ∧ s = .expr (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [.loc (.blk b 0 .whole) []])
      c k a stk m := by
  have hpe : PE ⟨L, a⟩ m (.mk (.var r) t .lvalue l) (.src (.mk (.var r) t .lvalue l)) :=
    .src (.inr (.inl ⟨r, t, l, rfl, by simp [hb]⟩))
  obtain ⟨rfl, r₀, x, r', m', hp, hred, rfl⟩ := step_inert
    (fun r₀ x r' hp => by
      rcases plug_single hp with ⟨rfl, -⟩ | ⟨k', hp', -⟩
      · exact inert_vconv ht
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hpe; exact he₀.inert)
    (fun r₀ x r' hp => by
      rcases plugRet_single hp with rfl | ⟨k', hp'⟩
      · exact inert_vconv ht
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hpe; exact he₀.inert)
    (not_exprConflict_one not_exprConflict_src) rfl hc hs
  rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k', hp', rfl⟩
  · cases hred
    rename_i i _ _ _ hk
    match i, hk with
    | 0, hk => simp at hk
    | _ + 1, hk => simp at hk
  · obtain ⟨rfl, rfl⟩ := plug_src hp'
    refine ⟨rfl, ?_⟩
    cases r with
    | «local» x =>
      cases hred with
      | localVar hx => simp [refBlock] at hb; rw [hb] at hx; cases hx; rfl
      | unfold hk => simp [kidsOf] at hk
      | vmUnfold hk => simp [vmKids] at hk
    | global s nm =>
      cases hred with
      | globalVar hx => simp [refBlock] at hb; rw [hb] at hx; cases hx; rfl
      | unfold hk => simp [kidsOf] at hk
      | vmUnfold hk => simp [vmKids] at hk

/-- The event of the volatile read of `v` from the block at `ad`, `w`
bytes wide. -/
def volEv (ad w : Nat) (v : Int) : Event := .vol false (ad + 0) (.mk (8 * w) (BitVec.ofInt (8 * w) v))

/-- **The volatile access** of the variable's block: one step, with the
event `volEv`, to the value, the memory unchanged. -/
theorem step_vload {ik : IntKind} (ht : t.ty = .int ik) (hvol : t.quals.volatile = true) {n : Nat} {sg : Bool}
    {al : Nat} (ha : accessOf L.target (L.enums a.unit) t = some (.int n sg, al)) {b : BlockId} {v : Int}
    (hcell : vcellVal m b 0 n sg al = some v) {blk : Block} {ad : Nat} (hblk : m.blocks b = some blk)
    (hadr : blk.addr = some ad) {w : Nat} (hw : scalarSize L.target #[] (.int ik) = some w)
    (hc : NotAsm c) {l' : Option Event} {s : State}
    (hs : Step L E log (.expr (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [.loc (.blk b 0 .whole) []])
      c k a stk m) l' s) :
    l' = some (volEv ad w v) ∧ ∃ fp, s = .expr (.val (.int v) fp) c k a (recordEv stk (volEv ad w v)) m := by
  have hsl : ¬ RedInSlice L.target (L.enums a.unit)
      (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [.loc (.blk b 0 .whole) []]) := by
    intro hs; have := hs.2; simp only [NodeInSlice] at this; have h1 : t.quals.volatile = false := this.1
    simp [hvol] at h1
  have hnc : ¬ ExprConflict (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [.loc (.blk b 0 .whole) []]) :=
    not_exprConflict_one not_exprConflict_loc
  have hty : (Ast.Expr.mk (.var r) t .lvalue l).ty = t := rfl
  cases hs
  all_goals first
    | (exact absurd rfl (hc _ _ _ _ _))
    | (exact absurd ‹ExprCont.asmConflict _ _› (hc.noConflict _))
    | (simp [RExpr.done] at *; done)
    | skip
  case exprStep =>
    rename_i r₀ x r' m' _ hpr hr
    unfold PlugRed at hpr
    split at hpr
    · rename_i hbi
      rcases plugRet_single hpr with rfl | ⟨k', hp'⟩
      · nomatch hbi
      · obtain ⟨rfl, -⟩ := plugRet_loc hp'; nomatch hbi
    rcases plug_single hpr with ⟨rfl, rfl⟩ | ⟨k', hp', rfl⟩
    · cases hr
      all_goals first
        | (simp_all [storeLhs]; done)
        | (exfalso; rename_i hk; have := List.mem_of_getElem? hk; simp at this)
    · obtain ⟨rfl, rfl⟩ := plug_loc hp'; cases hr
  case vol =>
    rename_i r₀ x _ _ hp hv
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k', hp', rfl⟩
    · cases hv with
      | load _ ha' hl _ hrv hva =>
        rw [hty, ha] at ha'; cases ha'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_vcell_inv hcell hl
        cases hrv with
        | fresh hb' _ ha'' => rw [hblk] at hb'; cases hb'; rw [hadr] at ha''; cases ha''
        | known hb' _ ha'' =>
          rw [hblk] at hb'; cases hb'; rw [hadr] at ha''; cases ha''
          simp only [hty, ht] at hva
          cases hva with
          | int hw' => rw [hw] at hw'; cases hw'; exact ⟨rfl, _, rfl⟩
    · obtain ⟨rfl, rfl⟩ := plug_loc hp'; cases hv
  all_goals exfalso
  case exprUB =>
    rcases plug_single ‹Plug _ _ _ _› with ⟨rfl, -⟩ | ⟨k', hp', -⟩
    · exact hsl ‹_›
    · obtain ⟨rfl, -⟩ := plug_loc hp'; simp [RedInSlice] at *
  case exprUBSome =>
    rcases plug_single ‹Plug _ _ _ _› with ⟨rfl, -⟩ | ⟨k', hp', -⟩
    · cases ‹RedUB _ _ _›
      all_goals first
        | exact hsl ‹_›
        | (cases ‹BFRedex _ _ _›; done)
        | (simp_all [accessed, NullptrRedex, IsCplx]; done)
        | (rcases ‹_ ∨ _› with h | h <;> simp_all [accessed, NullptrRedex, IsCplx])
    · obtain ⟨rfl, -⟩ := plug_loc hp'; exact inert_loc.notUB ‹_›
  case exprConflictUB => exact hnc ‹_›
  case volUB =>
    have hp := ‹Plug _ _ _ _›
    have hvr := ‹VolRedex _ _ _›
    have hrp := ‹RevealPick _ _ _ _ _›
    have hno := ‹¬ ∃ _ _ _, VolStep _ _ _ _ _ _ _›
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨k', hp', -⟩
    · apply hno
      have hreach : ∀ m₀, Mem.RevealMore m m₀ → vcellVal m₀ b 0 n sg al = some v ∧
          ∃ blk₀, m₀.blocks b = some blk₀ ∧ blk₀.addr = some ad := by
        intro m₀ hm
        have hle := (cellsLE_revealMore hm).1 b
        refine ⟨vcellVal_le hle hcell, ?_⟩
        rcases hle with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, hbl⟩
        · rw [hblk] at h₂; cases h₂
        · rw [hblk] at h₂; cases h₂; exact ⟨blk₁, h₁, hbl.2.2.2.2.2.2 ad hadr⟩
      cases hrp with
      | reveal hm =>
        obtain ⟨hc₁, blk₀, hb₀, ha₀⟩ := hreach _ hm
        have hal₀ : blk₀.alive = true := by
          obtain ⟨_, _, hb', hok, -⟩ := vcellVal_some hc₁; rw [hb₀] at hb'; cases hb'; exact hok.2.1
        have hva : ∀ mm, VolAbi L.target (L.enums a.unit) mm (Ast.Expr.mk (.var r) t .lvalue l).ty.ty (.int v) mm
            (.mk (8 * w) (BitVec.ofInt (8 * w) v)) := fun _ => by rw [hty, ht]; exact .int hw
        exact ⟨_, _, _, VolStep.load (e := .mk (.var r) t .lvalue l) (p := .blk b 0 .whole) (fp := []) hvol ha
          (loadV_vcell hc₁) (by simp [WriteClash]) (.known hb₀ hal₀ ha₀) (hva _)⟩
      | pick hm hpk hpa =>
        obtain ⟨hc₀, -⟩ := hreach _ hm
        obtain ⟨t', p', c', al', hrt, ha', -, hsz, hres⟩ := hpk
        simp only [readTarget] at hrt; cases hrt
        rw [hty, ha] at ha'; cases ha'
        simp only [Mem.norm] at hres
        obtain ⟨rfl, rfl⟩ := resolve_at_inv hres
        cases hpa with
        | mk hb₀ _ _ hex =>
          obtain ⟨i, hi, hu⟩ := hex
          obtain ⟨x, hx⟩ := vcellVal_byte hc₀ hb₀ (i := i) (by simpa [Chunk.size, ← hsz] using hi)
          rw [hx] at hu; cases hu
    · obtain ⟨rfl, -⟩ := plug_loc hp'; simp [VolRedex] at hvr
  -- A redex of another shape: the node or its operand is none.
  case allocaUB | call | callUB | callPreUB | callPreCompUB | trap | stmtExprS | stmtExprUB =>
    first
      | (cases ‹CallStep _ _ _ _ _ _ _ _ _ _ _› <;>
          (rcases plug_single ‹Plug _ _ _ _› with ⟨h, -⟩ | ⟨_, hp', -⟩
           · cases h
           · obtain ⟨h, -⟩ := plug_loc hp'; cases h))
      | (rcases plug_single ‹Plug _ _ _ _› with ⟨h, -⟩ | ⟨_, hp', -⟩
         · cases h
         · obtain ⟨h, -⟩ := plug_loc hp'; cases h)
  case alloca =>
    rcases plugRet_single ‹PlugRet _ _ _ _› with h | ⟨_, hp'⟩
    · cases h
    · obtain ⟨h, -⟩ := plugRet_loc hp'; cases h
  case atomic | atomicVol =>
    rcases plugRet_single ‹PlugRet _ _ _ _› with rfl | ⟨_, hp'⟩
    · first | cases ‹AtomicStep _ _ _ _ _ _› | cases ‹AtomicVolStep _ _ _ _ _ _ _›
    · obtain ⟨rfl, -⟩ := plugRet_loc hp'
      first | cases ‹AtomicStep _ _ _ _ _ _› | cases ‹AtomicVolStep _ _ _ _ _ _ _›
  case atomicUB | atomicVolUB | atomicHitUB =>
    rcases plug_single ‹Plug _ _ _ _› with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · simp [AtomicRedex, AtomicNodeIn] at *
    · obtain ⟨rfl, -⟩ := plug_loc hp'; simp [AtomicRedex] at *
  case atomicUBSome =>
    rcases plug_single ‹Plug _ _ _ _› with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · cases ‹AtomicUBSome _ _ _›
    · obtain ⟨rfl, -⟩ := plug_loc hp'; cases ‹AtomicUBSome _ _ _›
  case exprAggUB =>
    rcases plug_single ‹Plug _ _ _ _› with ⟨h, -⟩ | ⟨_, hp', -⟩
    · cases h
      obtain ⟨-, -, ⟨c', hc'⟩, -⟩ := ‹AggNodeIn _ _ _ _ _ _›
      rw [hty, ht] at hc'; cases hc'
    · obtain ⟨h, -⟩ := plug_loc hp'; cases h
  case volRMW | volRMWReadConflictUB =>
    rcases plug_single ‹Plug2 _ _ _ _ _ _›.plug with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · cases ‹VolRMW _ _ _ _ _ _ _ _›
    · obtain ⟨rfl, -⟩ := plug_loc hp'; cases ‹VolRMW _ _ _ _ _ _ _ _›
  case volRMWUB =>
    rcases plug_single ‹Plug _ _ _ _› with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · simp [VolRMWRedex] at *
    · obtain ⟨rfl, -⟩ := plug_loc hp'; simp [VolRMWRedex] at *

theorem only_vsrc (hc : NotAsm c) :
    Only L E log (.expr (.src (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc)) c k a stk m)
      (.expr (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [.src (.mk (.var r) t .lvalue l)])
        c k a stk m) :=
  ⟨.exprStep not_exprConflict_src (by unfold PlugRed; exact .here)
    (Red.unfold (n := .conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) (es := [.mk (.var r) t .lvalue l]) rfl),
    fun _ _ hs => step_vsrc hc hs⟩

theorem only_vvar {ik : IntKind} (ht : t.ty = .int ik) {b : BlockId} (hb : refBlock ⟨L, a⟩ r = some b)
    (hc : NotAsm c) :
    Only L E log (.expr (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [.src (.mk (.var r) t .lvalue l)])
        c k a stk m)
      (.expr (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [.loc (.blk b 0 .whole) []]) c k a stk m) := by
  refine ⟨?_, fun _ _ hs => step_vvar ht hb hc hs⟩
  have hred : Red ⟨L, a⟩ (.src (.mk (.var r) t .lvalue l)) m (.loc (.blk b 0 .whole) []) m := by
    cases r with
    | «local» x => exact .localVar (by simpa [refBlock] using hb)
    | global s nm =>
      cases nm with
      | none => exact .globalVar (by simpa [refBlock] using hb)
      | some _ => simp [refBlock] at hb
  exact .exprStep (not_exprConflict_one not_exprConflict_src) (by unfold PlugRed; exact .kid (i := 0) rfl .here) hred

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {m : Mem} {r : VarRef} {t : QualType} {l : SrcPos} {cst fe : Bool} {rp : List ConvKind} {ty : QualType}
  {cat : ValueCat} {loc : SrcPos} {c : ExprCont} {k : Cont} {stk : List Frame}

/-- **The read of a volatile integer variable** runs to the value its
block holds, with one event (`volEv`), recorded in the innermost pending
frame and appended to the trace; the memory is unchanged. `hIe`: the
invariant accepts the event, from a state of memory `m` to another. -/
theorem reach_volRead (hIK : IKeep I K) {ik : IntKind} (ht : t.ty = .int ik) (hvol : t.quals.volatile = true)
    {n : Nat} {sg : Bool} {al : Nat} (ha : accessOf L.target (L.enums a.unit) t = some (.int n sg, al))
    {b : BlockId} (hb : refBlock ⟨L, a⟩ r = some b) {v : Int} (hcell : vcellVal m b 0 n sg al = some v)
    {blk : Block} {ad : Nat} (hblk : m.blocks b = some blk) (hadr : blk.addr = some ad) {w : Nat}
    (hw : scalarSize L.target #[] (.int ik) = some w) (hc : NotAsm c)
    (hI : I (.expr (.src (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc)) c k a stk m, log))
    (hIe : ∀ s s', memOf s = some m → memOf s' = some m → I (s, log) → I (s', log ++ [volEv ad w v]))
    (hk : ∀ fp, I (.expr (.val (.int v) fp) c k a (recordEv stk (volEv ad w v)) m, log ++ [volEv ad w v]) →
      Reach (openLTS L E) I W Q (.expr (.val (.int v) fp) c k a (recordEv stk (volEv ad w v)) m, log ++ [volEv ad w v])) :
    Reach (openLTS L E) I W Q
      (.expr (.src (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc)) c k a stk m, log) := by
  refine Only.reachSame hIK (only_vsrc hc) rfl rfl hI fun hI₁ => ?_
  refine Only.reachSame hIK (only_vvar ht hb hc) rfl rfl hI₁ fun hI₂ => ?_
  have hal : blk.alive = true := by
    obtain ⟨_, _, hb', hok, -⟩ := vcellVal_some hcell; rw [hblk] at hb'; cases hb'; exact hok.2.1
  have hva : VolAbi L.target (L.enums a.unit) m (Ast.Expr.mk (.var r) t .lvalue l).ty.ty (.int v) m
      (.mk (8 * w) (BitVec.ofInt (8 * w) v)) := by
    change VolAbi _ _ _ t.ty _ _ _; rw [ht]; exact .int hw
  have hstep : Step L E log
      (.expr (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [.loc (.blk b 0 .whole) []]) c k a stk m)
      (some (volEv ad w v)) (.expr (.val (.int v) _) c k a (recordEv stk (volEv ad w v)) m) :=
    .vol (not_exprConflict_one not_exprConflict_loc) .here
      (VolStep.load (e := .mk (.var r) t .lvalue l) (fp := []) hvol ha (loadV_vcell hcell) (by simp [WriteClash])
        (.known hblk hal hadr) hva)
  refine .step hI₂ (by simp [openLTS]) (by simp [openLTS]) (by simp [openLTS]) (by simp [openLTS])
    (by simp [openLTS]) ⟨some _, (_, log ++ [volEv ad w v]), hstep, rfl⟩ ?_
  rintro l' ⟨s', lg⟩ ⟨hs, hlg⟩
  obtain ⟨rfl, fp, rfl⟩ := step_vload ht hvol ha hcell hblk hadr hw hc hs
  simp only [Option.toList_some] at hlg; subst hlg
  exact hk fp (hIe _ _ rfl rfl hI₂)

/-- **A test of a volatile integer variable**: from a state whose only
successor reads it, to the value's only successor, `s₁` or `s₂` (of the
stack with the event recorded) as the value is nonzero or zero, after
the trace with the event. -/
theorem reach_testVol (hIK : IKeep I K) {ik : IntKind} (ht : t.ty = .int ik) (hvol : t.quals.volatile = true)
    {n : Nat} {sg : Bool} {al : Nat} (ha : accessOf L.target (L.enums a.unit) t = some (.int n sg, al))
    {b : BlockId} (hb : refBlock ⟨L, a⟩ r = some b) {v : Int} (hcell : vcellVal m b 0 n sg al = some v)
    {blk : Block} {ad : Nat} (hblk : m.blocks b = some blk) (hadr : blk.addr = some ad) {w : Nat}
    (hw : scalarSize L.target #[] (.int ik) = some w) (hc : NotAsm c) {s : State} {s₁ s₂ : List Frame → State}
    (h₀ : Only L E log s (.expr (.src (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc)) c k a stk m))
    (hs : memOf s = some m)
    (hV : ∀ fp stk', Only L E (log ++ [volEv ad w v]) (.expr (.val (.int v) fp) c k a stk' m)
      (if v ≠ 0 then s₁ stk' else s₂ stk'))
    (h₁ : ∀ stk', memOf (s₁ stk') = some m) (h₂ : ∀ stk', memOf (s₂ stk') = some m) (hI : I (s, log))
    (hIe : ∀ s s', memOf s = some m → memOf s' = some m → I (s, log) → I (s', log ++ [volEv ad w v]))
    (htt : v ≠ 0 → I (s₁ (recordEv stk (volEv ad w v)), log ++ [volEv ad w v]) →
      Reach (openLTS L E) I W Q (s₁ (recordEv stk (volEv ad w v)), log ++ [volEv ad w v]))
    (hff : v = 0 → I (s₂ (recordEv stk (volEv ad w v)), log ++ [volEv ad w v]) →
      Reach (openLTS L E) I W Q (s₂ (recordEv stk (volEv ad w v)), log ++ [volEv ad w v])) :
    Reach (openLTS L E) I W Q (s, log) := by
  refine Only.reachSame hIK h₀ hs rfl hI fun hI₀ => ?_
  refine reach_volRead hIK ht hvol ha hb hcell hblk hadr hw hc hI₀ (fun s s' hm hm' h => hIe s s' hm hm'
    (hIK.same (s := s) (s' := s) hm hm h)) fun fp hI₁ => ?_
  refine Only.reachSame hIK (hV fp _) rfl (by split <;> first | exact h₁ _ | exact h₂ _) hI₁ fun hI₂ => ?_
  by_cases hx : v = 0
  · have hn : ¬ (v ≠ 0) := by simp [hx]
    simp only [hn, ↓reduceIte] at hI₂ ⊢; exact hff hx hI₂
  · simp only [ne_eq, hx, not_false_eq_true, ↓reduceIte] at hI₂ ⊢; exact htt hx hI₂

/-- **`if (v) t else e`** on a volatile integer variable `v`. -/
theorem reach_iteVol (hIK : IKeep I K) {ik : IntKind} (ht : t.ty = .int ik) (hvol : t.quals.volatile = true)
    {n : Nat} {sg : Bool} {al : Nat} (ha : accessOf L.target (L.enums a.unit) t = some (.int n sg, al))
    {b : BlockId} (hb : refBlock ⟨L, a⟩ r = some b) {v : Int} (hcell : vcellVal m b 0 n sg al = some v)
    {blk : Block} {ad : Nat} (hblk : m.blocks b = some blk) (hadr : blk.addr = some ad) {w : Nat}
    (hw : scalarSize L.target #[] (.int ik) = some w) {s₁ s₂ : Stmt}
    (hI : I (.stmt (.ite (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc) s₁ s₂) k a stk m, log))
    (hIe : ∀ s s', memOf s = some m → memOf s' = some m → I (s, log) → I (s', log ++ [volEv ad w v]))
    (htt : v ≠ 0 → I (.stmt s₁ k a (recordEv stk (volEv ad w v)) m, log ++ [volEv ad w v]) →
      Reach (openLTS L E) I W Q (.stmt s₁ k a (recordEv stk (volEv ad w v)) m, log ++ [volEv ad w v]))
    (hff : v = 0 → I (.stmt s₂ k a (recordEv stk (volEv ad w v)) m, log ++ [volEv ad w v]) →
      Reach (openLTS L E) I W Q (.stmt s₂ k a (recordEv stk (volEv ad w v)) m, log ++ [volEv ad w v])) :
    Reach (openLTS L E) I W Q
      (.stmt (.ite (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc) s₁ s₂) k a stk m, log) := by
  refine reach_testVol hIK (s₁ := fun stk' => .stmt s₁ k a stk' m) (s₂ := fun stk' => .stmt s₂ k a stk' m) ht hvol ha hb
    hcell hblk hadr hw notAsm_ite ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl (fun _ _ => ?_) (fun _ => rfl)
    (fun _ => rfl) hI hIe htt hff
  have := only_iteV (L := L) (E := E) (log := log ++ [volEv ad w v]) (x := v) (fp := ‹_›) (t := s₁) (e := s₂) (k := k)
    (a := a) (stk := ‹_›) (m := m)
  by_cases hx : v = 0 <;> simp_all

/-- **A `while (v)` loop's test** on a volatile integer variable `v`. -/
theorem reach_whileVol (hIK : IKeep I K) {ik : IntKind} (ht : t.ty = .int ik) (hvol : t.quals.volatile = true)
    {n : Nat} {sg : Bool} {al : Nat} (ha : accessOf L.target (L.enums a.unit) t = some (.int n sg, al))
    {b : BlockId} (hb : refBlock ⟨L, a⟩ r = some b) {v : Int} (hcell : vcellVal m b 0 n sg al = some v)
    {blk : Block} {ad : Nat} (hblk : m.blocks b = some blk) (hadr : blk.addr = some ad) {w : Nat}
    (hw : scalarSize L.target #[] (.int ik) = some w) {body : Stmt}
    (hI : I (.stmt (.while (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc) body) k a stk m, log))
    (hIe : ∀ s s', memOf s = some m → memOf s' = some m → I (s, log) → I (s', log ++ [volEv ad w v]))
    (htt : v ≠ 0 →
      I (.stmt body (.loopWhile (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc) body k) a
        (recordEv stk (volEv ad w v)) m, log ++ [volEv ad w v]) →
      Reach (openLTS L E) I W Q (.stmt body (.loopWhile (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc)
        body k) a (recordEv stk (volEv ad w v)) m, log ++ [volEv ad w v]))
    (hff : v = 0 → I (.stmt .null k a (recordEv stk (volEv ad w v)) m, log ++ [volEv ad w v]) →
      Reach (openLTS L E) I W Q (.stmt .null k a (recordEv stk (volEv ad w v)) m, log ++ [volEv ad w v])) :
    Reach (openLTS L E) I W Q
      (.stmt (.while (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc) body) k a stk m, log) :=
  reach_testVol hIK
    (s₁ := fun stk' => .stmt body (.loopWhile (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc) body k)
      a stk' m)
    (s₂ := fun stk' => .stmt .null k a stk' m) ht hvol ha hb hcell hblk hadr hw notAsm_whileCond only_whileS rfl
    (fun _ _ => only_whileV) (fun _ => rfl) (fun _ => rfl) hI hIe htt hff

end

end VerifiedCC.Logic.VCG
