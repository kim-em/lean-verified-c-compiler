/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachRules
import VerifiedCCLogic.InitAgg

/-!
# Reach statement rules: all-zero initialisers of local structures, unions and arrays of them

The twins of `VerifiedCCLogic/InitAgg.lean`. `Step.initAgg` zeroes the
object's `n` bytes (`zeroMem`, into a block not protected, `¬ K b`); when
every later step stores zero into an eligible destination (`ZeroInitOK`,
`ZeroStepOK`; not `{1}`, whose store changes the memory), those steps
leave that memory as it is, so `I` moves along them by `IKeep.same`.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}

/-- `Step.initV`'s store of an integer value is the state's only step. -/
theorem initValIntAt_only {k a stk m} {b : BlockId} {off : Nat} {ty : QualType} {n : Nat} {s : Bool} {al : Nat}
    {v : Int} {fp : Footprint} (hcomp : holdsComp ty.ty = false)
    (hacc : accessOf L.target (L.enums a.unit) ty = some (.int n s, al)) (hvol : ty.quals.volatile = false)
    (hc : ReadAt m b off n al) :
    ∀ l st, Step L E log (.expr (.val (.int v) fp) (.init b off ty) k a stk m) l st →
      l = none ∧ st = .stmt .null k a stk (setMem m b off ((bytesOfInt n v).map VerifiedCC.C.AByte.int)) := by
  have hinit := initialise_intAt (s := s) hc v
  intro l st hs
  cases hs
  all_goals first | (exfalso; val_generic) | skip
  case initV =>
    rename_i c' al' m'' _ hacc' hin
    rw [hacc] at hacc'; cases hacc'
    exact ⟨rfl, by rw [initialise_intAt_inv hc hin]⟩
  all_goals exfalso
  case initAggUB => simp_all [holdsComp]
  all_goals (have hnp : ty.ty = .nullptr := ‹_›; simp [accessOf, chunkOf, hnp] at hacc)

/-- **An integer initialiser's value stored** into a subobject at offset
`off`, of a block not protected (`exec_initValIntAt`). -/
theorem reach_initValIntAt (hIK : IKeep I K) {k a stk m} {b : BlockId} {off : Nat} {ty : QualType} {n : Nat}
    {s : Bool} {al : Nat} {v : Int} {fp : Footprint} (hcomp : holdsComp ty.ty = false)
    (hacc : accessOf L.target (L.enums a.unit) ty = some (.int n s, al)) (hvol : ty.quals.volatile = false)
    (hc : ReadAt m b off n al) (hK : ¬ K b) (hI : I (.expr (.val (.int v) fp) (.init b off ty) k a stk m, log))
    (h : I (.stmt .null k a stk (setMem m b off ((bytesOfInt n v).map VerifiedCC.C.AByte.int)), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null k a stk (setMem m b off ((bytesOfInt n v).map VerifiedCC.C.AByte.int)), log)) :
    Reach (openLTS L E) I W Q (.expr (.val (.int v) fp) (.init b off ty) k a stk m, log) :=
  reach_det hI (.initV hacc hvol (initialise_intAt (s := s) hc v)) (initValIntAt_only hcomp hacc hvol hc)
    (h (hIK.of_kept rfl hI rfl (Kept.setMem hK _ _) (HeapSame.setMem _ _ _ _).ok))

variable {a : Act} {stk : List Frame} {b : BlockId} {blk : Block} {ty : QualType} {n : Nat} {m : Mem}

/-- **A value `0` initialising an `IntDestOK` subobject** of an all-zero
object leaves it all zero (`exec_initZeroVal`). -/
theorem reach_initZeroVal (hIK : IKeep I K) {path : Array SubobjectStep} {off : Nat} {sty : QualType}
    {fp : Footprint} {k : Cont} (hb : m.blocks b = some blk) (hd : IntDestOK L a blk ty n path)
    (hsub : subobject L.target (L.comps a.unit) (L.enums a.unit) ty path.toList = some (off, sty))
    (hI : I (.expr (.val (.int 0) fp) (.init b off sty) k a stk (zeroMem m b n), log))
    (h : I (.stmt .null k a stk (zeroMem m b n), log) → Reach (openLTS L E) I W Q (.stmt .null k a stk (zeroMem m b n), log)) :
    Reach (openLTS L E) I W Q (.expr (.val (.int 0) fp) (.init b off sty) k a stk (zeroMem m b n), log) := by
  obtain ⟨off', sty', kk, sg, al, hsub', -, hint, hacc, hok, hkn, -⟩ := hd
  rw [hsub] at hsub'; cases hsub'
  obtain ⟨ik, htk, -, hsv⟩ := intTy_ty hint
  have hstore : setMem (zeroMem m b n) b off ((bytesOfInt kk 0).map VerifiedCC.C.AByte.int) = zeroMem m b n := by
    rw [bytesOfInt_zero]; exact setMem_zeroMem hkn
  have hcomp : holdsComp sty.ty = false := by simp [htk, holdsComp]
  have hc := readAt_zeroMem (n := n) hb hok
  refine reach_det hI (.initV hacc hsv (initialise_intAt (s := sg) hc 0)) (initValIntAt_only hcomp hacc hsv hc) ?_
  rw [hstore]
  exact h (hIK.same rfl rfl hI)

/-- **The value of a store of `0` evaluated early**, then held
(`exec_initHoldZero`). -/
theorem reach_initHoldZero (hIK : IKeep I K) {pre post : List InitSlot} {path : Array SubobjectStep}
    {e : Ast.Expr} {k : Cont} (hv : pureVal ⟨L, a⟩ (zeroMem m b n) e = some 0)
    (hI : I (.expr (.src e) (.initHold b ty pre path e post) k a stk (zeroMem m b n), log))
    (h : ∀ fp, I (.stmt .null (.initSlots b ty (pre ++ .held path e (.int 0) fp :: post) k) a stk (zeroMem m b n), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null (.initSlots b ty (pre ++ .held path e (.int 0) fp :: post) k) a stk (zeroMem m b n), log)) :
    Reach (openLTS L E) I W Q (.expr (.src e) (.initHold b ty pre path e post) k a stk (zeroMem m b n), log) := by
  refine reach_pure hIK notAsm_initHold (by simp [hv]) hI ?_
  rintro _ ⟨v', fp, hv', -, rfl⟩ hI'
  rw [hv] at hv'; cases hv'
  refine reach_det hI' .initHoldV ?_ (h fp (hIK.same rfl rfl hI'))
  intro l st hs
  cases hs
  all_goals first | (exact ⟨rfl, rfl⟩) | (exfalso; val_generic)

/-- **The first remaining step of an all-zero initialiser**, when the
object is all zero (`exec_initRestHead`): either the head step completes
(`hrest`), or, with stores still pending, a later store's expression is
evaluated early and the initialiser enters `initHold` (`hearly`; C17
6.7.9p23 leaves the evaluation order unsequenced). -/
theorem reach_initRestHead (hIK : IKeep I K) (hb : m.blocks b = some blk) (hal : blk.alive = true)
    (hn : n ≤ blk.size) {s : InitStep} {rest : List InitStep} {k : Cont}
    (hs : ZeroInitOK L a blk (zeroMem m b n) ty n s)
    (hI : I (.stmt .null (.initRest b ty (s :: rest) k) a stk (zeroMem m b n), log))
    (hrest : I (.stmt .null (.initRest b ty rest k) a stk (zeroMem m b n), log) →
      Reach (openLTS L E) I W Q (.stmt .null (.initRest b ty rest k) a stk (zeroMem m b n), log))
    (hearly : ∀ pre path e post, s :: rest = pre ++ .store path e :: post → rest ≠ [] →
      I (.expr (.src e) (.initHold b ty (pre.map .step) path e (post.map .step)) k a stk (zeroMem m b n), log) →
      Reach (openLTS L E) I W Q
        (.expr (.src e) (.initHold b ty (pre.map .step) path e (post.map .step)) k a stk (zeroMem m b n), log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.initRest b ty (s :: rest) k) a stk (zeroMem m b n), log) := by
  rcases hs with ⟨path, off, sty, kz, rfl, hsub, hvol, hsz, hle, hbf, hva⟩ | ⟨path, e, rfl, hd, hv⟩
  · have hsv : sty.quals.volatile = false := by
      cases sty with
      | mk t q an =>
        unfold hasVolatile at hvol
        simp only [Bool.or_eq_false_iff] at hvol
        exact hvol.1
    have hb' := zeroMem_blocks_self (n := n) hb
    have hle' : off + kz ≤ (Mem.setBytes blk 0 (zeroBytes n)).size := by simp [Mem.setBytes]; omega
    have hz0 : (zeroMem m b n).update b (Mem.setBytes (Mem.setBytes blk 0 (zeroBytes n)) off (zeroBytes kz)) =
        zeroMem m b n := by
      have := setMem_zeroMem (m := m) (b := b) hle
      unfold setMem at this
      rw [hb'] at this
      exact this
    refine reach_silent hI ⟨_, .initZero hsub hvol (.inl (by simp [inheritsVol, hva])) hsz hb'
      (by simpa [Mem.setBytes] using hal) hle'⟩ ?_ ?_
    · intro l st hs
      cases hs with
      | initZeroVol hsub' hv' => rw [hsub] at hsub'; cases hsub'; simp [hsv, hva] at hv'
      | initZero => rfl
      | initZeroVolUB => rfl
      | initZeroSplit => rfl
      | initZeroBF => rfl
      | initZeroBFUB => rfl
      | initEarly => rfl
    · intro st hs
      cases hs with
      | initZero hsub' _ _ hsz' hb₂ =>
        rw [hsub] at hsub'; cases hsub'
        rw [hb'] at hb₂; cases hb₂
        rw [hsz] at hsz'; cases hsz'
        rw [hz0]; exact hrest (hIK.same rfl rfl hI)
      | initZeroVolUB hsub' hv' => rw [hsub] at hsub'; cases hsub'; simp [hsv, hva] at hv'
      | initZeroSplit hsub' _ hv' => rw [hsub] at hsub'; cases hsub'; simp [hvol, hva] at hv'
      | initZeroBF hbf' => rw [hbf] at hbf'; cases hbf'
      | initZeroBFUB hbf' => rw [hbf] at hbf'; cases hbf'
      | initEarly heq => exact hearly _ _ _ _ heq (List.cons_ne_nil _ _) (hIK.same rfl rfl hI)
  · obtain ⟨off, sty, -, -, -, hsub, hbf, -⟩ := id hd
    refine reach_silent hI ⟨_, .initStore hsub⟩ (by intro l st hs; cases hs <;> rfl) ?_
    intro st hs
    cases hs with
    | initStore hsub' =>
      rw [hsub] at hsub'; cases hsub'
      rw [hd.inheritVol]
      refine reach_pure hIK notAsm_init (by simp [hv]) (hIK.same rfl rfl hI) ?_
      rintro _ ⟨v', fp, hv', -, rfl⟩ hI'
      rw [hv] at hv'; cases hv'
      exact reach_initZeroVal hIK hb hd hsub hI' hrest
    | initStoreBF hbf' => rw [hbf] at hbf'; cases hbf'
    | initEarly heq => exact hearly _ _ _ _ heq (List.cons_ne_nil _ _) (hIK.same rfl rfl hI)

/-- **An all-zero initialiser's single remaining step** (`exec_initRestOne`). -/
theorem reach_initRestOne (hIK : IKeep I K) (hb : m.blocks b = some blk) (hal : blk.alive = true)
    (hn : n ≤ blk.size) {s : InitStep} {k : Cont} (hs : ZeroInitOK L a blk (zeroMem m b n) ty n s)
    (hI : I (.stmt .null (.initRest b ty [s] k) a stk (zeroMem m b n), log))
    (h : I (.stmt .null k a stk (zeroMem m b n), log) → Reach (openLTS L E) I W Q (.stmt .null k a stk (zeroMem m b n), log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.initRest b ty [s] k) a stk (zeroMem m b n), log) :=
  reach_initRestHead hIK hb hal hn hs hI
    (fun hI' => reach_det hI' .initNil (by intro l st hs; cases hs <;> simp_all) (h (hIK.same rfl rfl hI')))
    (fun _ _ _ _ _ hne => absurd rfl hne)

/-- **The remaining slots of an all-zero initialiser**, when the object is
all zero (`exec_initSlotsZero`). -/
theorem reach_initSlotsZero (hIK : IKeep I K) (hb : m.blocks b = some blk) (hal : blk.alive = true)
    (hn : n ≤ blk.size) :
    ∀ {sl : List InitSlot} {k : Cont}, (∀ x ∈ sl, ZeroSlotOK L a blk (zeroMem m b n) ty n x) →
      I (.stmt .null (.initSlots b ty sl k) a stk (zeroMem m b n), log) →
      (I (.stmt .null k a stk (zeroMem m b n), log) → Reach (openLTS L E) I W Q (.stmt .null k a stk (zeroMem m b n), log)) →
      Reach (openLTS L E) I W Q (.stmt .null (.initSlots b ty sl k) a stk (zeroMem m b n), log) := by
  intro sl
  induction hμ : (sl.map slotWeight).sum using Nat.strongRecOn generalizing sl with
  | _ μ ih =>
    intro k hsl hI h
    have hearly : ∀ pre path e post, sl = pre ++ .step (.store path e) :: post →
        I (.expr (.src e) (.initHold b ty pre path e post) k a stk (zeroMem m b n), log) →
        Reach (openLTS L E) I W Q (.expr (.src e) (.initHold b ty pre path e post) k a stk (zeroMem m b n), log) := by
      intro pre path e post heq hI'
      have hv : pureVal ⟨L, a⟩ (zeroMem m b n) e = some 0 := by
        rcases (hsl (.step (.store path e)) (by rw [heq]; simp) :
          ZeroInitOK L a blk (zeroMem m b n) ty n (.store path e)) with ⟨_, _, _, _, h, -⟩ | ⟨_, _, h, -, hv⟩
        · cases h
        · cases h; exact hv
      refine reach_initHoldZero hIK hv hI' fun fp hI₂ => ih _ ?_ rfl (zeroSlotOK_held hsl heq fp) hI₂ h
      rw [← hμ, heq]
      simp [List.sum_append, slotWeight]
    match sl, hsl, hearly, hμ, hI with
    | [], _, _, _, hI => exact reach_det hI .initSlotsNil (by intro l st hs; cases hs <;> simp_all) (h (hIK.same rfl rfl hI))
    | .step s :: rest, hsl, hearly, hμ, hI =>
      have hrest := ih _ (by rw [← hμ]; cases s <;> simp [slotWeight]) rfl (k := k)
        (fun x hx => hsl x (List.mem_cons_of_mem _ hx))
      have hs : ZeroInitOK L a blk (zeroMem m b n) ty n s := hsl _ List.mem_cons_self
      refine reach_silent hI ⟨_, .initSlotsStep⟩ (by intro l st hs; cases hs <;> rfl) ?_
      intro st hst
      cases hst with
      | initSlotsStep => exact reach_initRestOne hIK hb hal hn hs (hIK.same rfl rfl hI) fun hI' => hrest hI' h
      | initSlotsEarly heq => exact hearly _ _ _ _ heq (hIK.same rfl rfl hI)
      | initSlotsSplit hsub' _ hv' =>
        rcases hs with ⟨path, off, sty, kz, he, hsub, hvol, -, -, -, hva⟩ | ⟨_, _, he, -⟩
        · cases he
          rw [hsub] at hsub'; cases hsub'; simp [hvol, hva] at hv'
        · cases he
    | .held path e v fp :: rest, hsl, hearly, hμ, hI =>
      have hrest := ih _ (by rw [← hμ]; simp [slotWeight]) rfl (k := k)
        (fun x hx => hsl x (List.mem_cons_of_mem _ hx))
      obtain ⟨rfl, hd⟩ : v = .int 0 ∧ IntDestOK L a blk ty n path := hsl _ List.mem_cons_self
      obtain ⟨off, sty, -, -, -, hsub, hbf, -⟩ := id hd
      refine reach_silent hI ⟨_, .initSlotsHeld hsub⟩ (by intro l st hs; cases hs <;> rfl) ?_
      intro st hst
      cases hst with
      | initSlotsHeld hsub' =>
        rw [hsub] at hsub'; cases hsub'
        rw [hd.inheritVol]
        exact reach_initZeroVal hIK hb hd hsub (hIK.same rfl rfl hI) fun hI' => hrest hI' h
      | initSlotsHeldBF hbf' => rw [hbf] at hbf'; cases hbf'
      | initSlotsEarly heq => exact hearly _ _ _ _ heq (hIK.same rfl rfl hI)

/-- **The remaining steps of an all-zero initialiser**, when the object is
all zero (`exec_initRestZero`). -/
theorem reach_initRestZero (hIK : IKeep I K) (hb : m.blocks b = some blk) (hal : blk.alive = true)
    (hn : n ≤ blk.size) :
    ∀ {ss : List InitStep} {k : Cont}, (∀ s ∈ ss, ZeroInitOK L a blk (zeroMem m b n) ty n s) →
      I (.stmt .null (.initRest b ty ss k) a stk (zeroMem m b n), log) →
      (I (.stmt .null k a stk (zeroMem m b n), log) → Reach (openLTS L E) I W Q (.stmt .null k a stk (zeroMem m b n), log)) →
      Reach (openLTS L E) I W Q (.stmt .null (.initRest b ty ss k) a stk (zeroMem m b n), log)
  | [], k, _, hI, h => reach_det hI .initNil (by intro l st hs; cases hs <;> simp_all) (h (hIK.same rfl rfl hI))
  | s :: ss, k, hz, hI, h => by
    refine reach_initRestHead hIK hb hal hn (hz s List.mem_cons_self) hI
      (fun hI' => reach_initRestZero hIK hb hal hn (fun s hs => hz s (List.mem_cons_of_mem _ hs)) hI' h) ?_
    intro pre path e post heq _ hI'
    have hsl : ∀ x ∈ (s :: ss).map InitSlot.step, ZeroSlotOK L a blk (zeroMem m b n) ty n x := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hz y hy
    have heq' : (s :: ss).map InitSlot.step = pre.map .step ++ .step (.store path e) :: post.map .step := by
      rw [heq]; simp
    have hv : pureVal ⟨L, a⟩ (zeroMem m b n) e = some 0 := by
      rcases hz (.store path e) (by rw [heq]; simp) with ⟨_, _, _, _, h, -⟩ | ⟨_, _, h, -, hv⟩
      · cases h
      · cases h; exact hv
    exact reach_initHoldZero hIK hv hI' fun fp hI₂ =>
      reach_initSlotsZero hIK hb hal hn (zeroSlotOK_held hsl heq' fp) hI₂ h

/-- **A declaration of a local structure, union or array of them whose
initialiser leaves it all zero**, its block not protected
(`exec_initZeros`). -/
theorem reach_initZeros (hIK : IKeep I K) {x : String} {steps : Array InitStep} {k : Cont} {lv : LocalVar}
    (hb : a.locals x = some b) (hlv : a.localVar x = some lv) (hcomp : holdsComp lv.type.ty = true)
    (hne : steps.toList ≠ []) (hw : wholeInit steps = false)
    (hn : objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty = some n) (hblk : m.blocks b = some blk)
    (hal : blk.alive = true) (hsz : n ≤ blk.size)
    (hz : ∀ s ∈ steps.toList, ZeroInitOK L a blk (zeroMem m b n) lv.type n s) (hK : ¬ K b)
    (hI : I (.stmt (.init x steps) k a stk m, log))
    (h : I (.stmt .null k a stk (zeroMem m b n), log) → Reach (openLTS L E) I W Q (.stmt .null k a stk (zeroMem m b n), log)) :
    Reach (openLTS L E) I W Q (.stmt (.init x steps) k a stk m, log) := by
  have hzm : m.update b (Mem.setBytes blk 0 (List.replicate n (.int 0))) = zeroMem m b n := by
    show _ = setMem m b 0 (zeroBytes n)
    simp only [setMem, hblk]
  refine reach_det hI (.initAgg hb hlv hcomp hw hn hblk hal hsz) ?_ ?_
  · intro l st hs
    cases hs with
    | initS hb' hlv' hc' =>
      rw [hlv] at hlv'; cases hlv'; simp [hcomp, hw] at hc'
    | initAgg hb' hlv' _ _ hn' hblk' =>
      rw [hb] at hb'; cases hb'; rw [hlv] at hlv'; cases hlv'; rw [hn] at hn'; cases hn'
      rw [hblk] at hblk'; cases hblk'; exact ⟨rfl, rfl⟩
    | initIndet => simp at hne
  rw [hzm]
  exact reach_initRestZero hIK hblk hal hsz hz (hIK.of_kept rfl hI rfl (Kept.zeroMem hK n) (HeapSame.zeroMem _ _ _).ok) h

/-- **A declaration `T x = {0};` of a local structure, union or array of
them**, its block not protected (`exec_initZeroAgg`). Only some such
declarations: the explicit store must target a non-volatile,
non-bit-field `.int` access, not `_Bool` and not an enumeration (`hint`,
`hacc`, `hbf`, `hva`; cf. `IntDestOK`), and every remaining step must satisfy `ZeroStepOK`;
`struct S { int *p; } x = {0};`, with a pointer first member, is not
covered. -/
theorem reach_initZeroAgg (hIK : IKeep I K) {x : String} {steps : Array InitStep} {path : Array SubobjectStep}
    {e : Ast.Expr} {zs : List InitStep} {k : Cont} {lv : LocalVar} {off : Nat} {sty : QualType} {kk : Nat} {sg : Bool}
    {al : Nat} (hb : a.locals x = some b) (hlv : a.localVar x = some lv) (hcomp : holdsComp lv.type.ty = true)
    (hsteps : steps.toList = .store path e :: zs) (hw : wholeInit steps = false)
    (hn : objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty = some n) (hblk : m.blocks b = some blk)
    (hal : blk.alive = true) (hsz : n ≤ blk.size)
    (hsub : subobject L.target (L.comps a.unit) (L.enums a.unit) lv.type path.toList = some (off, sty))
    (hbf : bfSubobject L.target (L.comps a.unit) (L.enums a.unit) lv.type path.toList = none) (hint : intTy sty = true)
    (hacc : accessOf L.target (L.enums a.unit) sty = some (.int kk sg, al)) (hok : ReadOK blk off kk al)
    (hkn : off + kk ≤ n) (hva : volAbove (L.comps a.unit) lv.type path.toList = false)
    (hv : pureVal ⟨L, a⟩ (zeroMem m b n) e = some 0) (hz : ∀ s ∈ zs, ZeroStepOK L a lv.type n s) (hK : ¬ K b)
    (hI : I (.stmt (.init x steps) k a stk m, log))
    (h : I (.stmt .null k a stk (zeroMem m b n), log) → Reach (openLTS L E) I W Q (.stmt .null k a stk (zeroMem m b n), log)) :
    Reach (openLTS L E) I W Q (.stmt (.init x steps) k a stk m, log) := by
  refine reach_initZeros hIK hb hlv hcomp (by simp [hsteps]) hw hn hblk hal hsz ?_ hK hI h
  rw [hsteps]
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact .inr ⟨path, e, rfl, ⟨off, sty, kk, sg, al, hsub, hbf, hint, hacc, hok, hkn, hva⟩, hv⟩
  · exact .inl (hz s hs)

end

end VerifiedCC.Logic.VCG
