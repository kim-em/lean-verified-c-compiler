/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.AssignLv

/-!
# Declarations of local arrays and aggregates

Two declarations of a local object that is not a scalar:

* (Sketch; the definition is normative.) **No initialiser**, `unsigned data[8];`: an array of scalars is no
  aggregate of structures (`holdsComp` false), so `exec_initNone`
  applies as for a scalar, with the array's size; the object's bytes are
  kept as they are or reset to indeterminate (`ResetOf`; C17 6.7.9p10
  makes its initial value indeterminate), and its slots stay slots
  (`slotAt_resetOf`).
* (Sketch; the definition is normative.) **An initialiser that leaves
  the object all zero**, `struct rec t = { 0, 0 };` or `struct rec
  recs[6] = {0};`, for a structure, union or array of them
  (`holdsComp`) whose elaboration has at least one step, each a store of
  a value `pureVal` computes as `0` into a non-bit-field integer
  subobject other than `_Bool` (`IntDestOK`: `intTy`, an `.int` access
  chunk, a nonvolatile aligned read, `ReadOK`; a `_Bool`, enumeration,
  pointer or bit-field destination is not covered) or an ordinary zero
  step (`ZeroStepOK`; C17 6.7.9p10, p21), in a live object block of
  sufficient size: `Step.initAgg` first sets every byte of the object to
  zero, padding included (the model's prefill: C17 6.7.9p10, p21 already
  make the padding of an implicitly initialized subaggregate zero bits,
  and the model also zeroes the padding of the explicitly initialized
  object, which 6.2.6.1p6 leaves unspecified, and the bytes belonging
  only to a union's members other than the one initialized, which
  6.2.6.1p7 leaves unspecified), each store writes a zero and each zero
  step zero bytes within the object, so every execution ends with the
  object all zero bytes (`zeroMem`), on each order of the values'
  evaluations the semantics allows: each in its store's turn
  (`Step.initStore` starts the evaluation, `Step.initV` writes the
  bytes) or, while at least two steps remain, early and held for its
  turn (`Step.initEarly`, `Step.initSlotsEarly`; C17 6.7.9p19, p23)
  (`exec_initZeros`; for `= {0}`, one store first, `exec_initZeroAgg`).
  A volatile object is not covered (a store wants `ReadOK`, no volatile
  range in the block, and a zero step `hasVolatile` false, so not
  `volatile struct S { int n; } s = {0};`, 6.7.3p7), nor are arrays of
  scalars (`unsigned a[3] = {0};`, `holdsComp` false).
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- `n` zero bytes. -/
abbrev zeroBytes (n : Nat) : List AByte := List.replicate n (.int 0)

/-- The memory with the first `n` bytes of block `b` zero. -/
abbrev zeroMem (m : Mem) (b : BlockId) (n : Nat) : Mem := setMem m b 0 (zeroBytes n)

theorem bytesOfInt_zero (n : Nat) : (bytesOfInt n 0).map VerifiedCC.C.AByte.int = zeroBytes n := by
  apply List.ext_getElem (by simp [bytesOfInt])
  intro i h1 h2
  simp [bytesOfInt]

section
variable {m : Mem} {b : BlockId}

theorem setBytes_zero_idem (blk : Block) {n off k : Nat} (h : off + k ≤ n) :
    Mem.setBytes (Mem.setBytes blk 0 (zeroBytes n)) off (zeroBytes k) = Mem.setBytes blk 0 (zeroBytes n) := by
  cases blk
  simp only [Mem.setBytes, Block.mk.injEq, and_true, true_and]
  funext j
  simp only [List.length_replicate]
  by_cases h1 : off ≤ j ∧ j < off + k
  · have h2 : 0 ≤ j ∧ j < 0 + n := ⟨Nat.zero_le _, by omega⟩
    simp [h1, h2, List.getD_eq_getElem?_getD, show j - off < k by omega,
      show j < n by omega]
  · simp [h1]

/-- **A zero write inside an all-zero prefix changes nothing.** -/
theorem setMem_zeroMem {n off k : Nat} (h : off + k ≤ n) :
    setMem (zeroMem m b n) b off (zeroBytes k) = zeroMem m b n := by
  cases hb : m.blocks b with
  | none => simp [setMem, hb]
  | some blk =>
    simp only [setMem, hb, Mem.update]
    simp only [ite_true, setBytes_zero_idem blk h]
    congr 1
    funext b'
    split <;> simp_all

theorem zeroMem_blocks_self {n : Nat} {blk : Block} (hb : m.blocks b = some blk) :
    (zeroMem m b n).blocks b = some (Mem.setBytes blk 0 (zeroBytes n)) :=
  setMem_blocks_self hb

/-- An initialisation of an integer subobject at offset `off`. -/
theorem initialise_intAt {off al n : Nat} {s : Bool} (h : ReadAt m b off n al) (v : Int) :
    m.Initialise (.int n s) al (.blk b off .whole) (.int v) b off
      (setMem m b off ((bytesOfInt n v).map VerifiedCC.C.AByte.int)) := by
  obtain ⟨blk, hb, hok⟩ := h
  have := Mem.Initialise.mk (c := .int n s) (v := .int v) (p := .blk b off .whole) (resolve_at hb hok) hb (encode_int n s v)
  simpa [setMem, hb, Mem.commit] using this

theorem initialise_intAt_inv {off al n : Nat} {s : Bool} (h : ReadAt m b off n al) {x : Int} {b' off' : Nat}
    {m' : Mem} (hs : m.Initialise (.int n s) al (.blk b off .whole) (.int x) b' off' m') :
    m' = setMem m b off ((bytesOfInt n x).map VerifiedCC.C.AByte.int) := by
  obtain ⟨blk, hb, hok⟩ := h
  cases hs with
  | mk hr hb' he =>
    obtain ⟨rfl, rfl⟩ := resolve_at_inv hr
    rw [hb] at hb'; cases hb'
    rw [encode_int] at he; cases he
    simp [setMem, hb, Mem.commit]

/-- A slot stays one when the object's bytes are reset. -/
theorem slotAt_resetOf {n off k al : Nat} {m' : Mem} (h : SlotAt m b off k al) (hr : ResetOf m b n m') :
    SlotAt m' b off k al := by
  rcases hr with rfl | ⟨blk, hb, -, -, rfl⟩
  · exact h
  · simpa [setMem, hb] using slotAt_setMem (b := b) (off := 0) (bs := List.replicate n .undef) h
end

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop}

/-- **An integer initialiser's value stored** into a subobject at offset
`off` (`Step.initV`), with any continuation. -/
theorem exec_initValIntAt {k a stk m} {b : BlockId} {off : Nat} {ty : QualType} {n : Nat} {s : Bool} {al : Nat}
    {v : Int} {fp : Footprint} (hcomp : holdsComp ty.ty = false) (hacc : accessOf L.target (L.enums a.unit) ty = some (.int n s, al))
    (hvol : ty.quals.volatile = false) (hc : ReadAt m b off n al)
    (h : Exec L E log Q (.stmt .null k a stk (setMem m b off ((bytesOfInt n v).map VerifiedCC.C.AByte.int)))) :
    Exec L E log Q (.expr (.val (.int v) fp) (.init b off ty) k a stk m) := by
  have hinit := initialise_intAt (s := s) hc v
  refine Exec.det (.initV hacc hvol hinit) ?_ h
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

/-- A zero step of `ZeroStepOK`: its subobject, of `k` bytes at offset
`off`, inside the object's first `n` bytes, not a bit-field, and with
`hasVolatile` false of its type (the type's own qualifier, through
array element types; members of a structure or union are not inspected,
as the slice has no `volatile` member), and not inside a volatile object
(`volAbove` false). That premise suffices for `Step.initZero`; it is
stronger than the rule asks of a structure or union, or of a complex or
`nullptr_t` leaf, which `Step.initZero` also zeroes inside a volatile
object. -/
def ZeroStepOK (L : Linked) (a : Act) (ty : QualType) (n : Nat) (s : InitStep) : Prop :=
  ∃ path off sty k, s = .zero path ∧ subobject L.target (L.comps a.unit) (L.enums a.unit) ty path.toList = some (off, sty) ∧
    hasVolatile sty = false ∧ objSize L.target (L.comps a.unit) (L.enums a.unit) sty.ty = some k ∧ off + k ≤ n ∧
    bfSubobject L.target (L.comps a.unit) (L.enums a.unit) ty path.toList = none ∧
    volAbove (L.comps a.unit) ty path.toList = false

/-- The destination of a store of zero (`ZeroInitOK`): the store at
`path` of an object of type `ty` writes a subobject at offset `off`
that is no bit-field (`bfSubobject` none), of a type satisfying `intTy`
(an integer type other than `_Bool`, not `volatile`) with an `.int`
access chunk of `kk` bytes aligned to `al`, a nonvolatile, aligned read
in the object's block `blk` (`ReadOK`), within the object's first `n`
bytes, not inside a volatile object (`volAbove`: `Step.initStore` stores
at the declared type, `inheritVol`). -/
def IntDestOK (L : Linked) (a : Act) (blk : Block) (ty : QualType) (n : Nat) (path : Array SubobjectStep) :
    Prop :=
  ∃ off sty kk sg al, subobject L.target (L.comps a.unit) (L.enums a.unit) ty path.toList = some (off, sty) ∧
    bfSubobject L.target (L.comps a.unit) (L.enums a.unit) ty path.toList = none ∧ intTy sty = true ∧
    accessOf L.target (L.enums a.unit) sty = some (.int kk sg, al) ∧ ReadOK blk off kk al ∧ off + kk ≤ n ∧
    volAbove (L.comps a.unit) ty path.toList = false

/-- A step of an initialiser that leaves the object all zero: an
ordinary zero step (`ZeroStepOK`; C17 6.7.9p10, p21), or a store into a
non-bit-field integer subobject (`IntDestOK`) of a value that `pureVal`
computes as `0` in the memory `M` the object has once zeroed (so an
expression with no side effect and no call, whose value is the same
whenever it is evaluated, early or in its turn). -/
def ZeroInitOK (L : Linked) (a : Act) (blk : Block) (M : Mem) (ty : QualType) (n : Nat) (s : InitStep) : Prop :=
  ZeroStepOK L a ty n s ∨
    ∃ path e, s = .store path e ∧ IntDestOK L a blk ty n path ∧ pureVal ⟨L, a⟩ M e = some 0

/-- A remaining slot (`InitSlot`) of such an initialiser: a step not yet
taken that is `ZeroInitOK`, or a store's value evaluated early
(`Step.initEarly`, `Step.initSlotsEarly`) that is `0`, held for a
destination that is `IntDestOK`. -/
def ZeroSlotOK (L : Linked) (a : Act) (blk : Block) (M : Mem) (ty : QualType) (n : Nat) : InitSlot → Prop
  | .step s => ZeroInitOK L a blk M ty n s
  | .held path _ v _ => v = .int 0 ∧ IntDestOK L a blk ty n path

/-- The measure of the remaining slots that `exec_initSlotsZero` is by
induction on: a store whose value is not yet evaluated weighs `2`, any
other slot `1`. Every step from an `initSlots` state takes the first
slot (smaller by at least `1`) or evaluates a store's value early
(smaller by `1`). -/
def slotWeight : InitSlot → Nat
  | .step (.store _ _) => 2
  | _ => 1

theorem readAt_zeroMem {m : Mem} {b : BlockId} {blk : Block} {n off kk al : Nat} (hb : m.blocks b = some blk)
    (hok : ReadOK blk off kk al) : ReadAt (zeroMem m b n) b off kk al :=
  readAt_setMem ⟨blk, hb, hok⟩

theorem notAsm_initHold {b ty pre path e post} : NotAsm (.initHold b ty pre path e post) := by
  intro _ _ _ _ _ h; cases h

section
variable {a : Act} {stk : List Frame} {b : BlockId} {blk : Block} {ty : QualType} {n : Nat} {m : Mem}

/-- **A value `0` initialising an `IntDestOK` subobject** of an all-zero
object (`Step.initV`) leaves it all zero. -/
theorem exec_initZeroVal {path : Array SubobjectStep} {off : Nat} {sty : QualType} {fp : Footprint} {k : Cont}
    (hb : m.blocks b = some blk) (hd : IntDestOK L a blk ty n path)
    (hsub : subobject L.target (L.comps a.unit) (L.enums a.unit) ty path.toList = some (off, sty))
    (h : Exec L E log Q (.stmt .null k a stk (zeroMem m b n))) :
    Exec L E log Q (.expr (.val (.int 0) fp) (.init b off sty) k a stk (zeroMem m b n)) := by
  obtain ⟨off', sty', kk, sg, al, hsub', -, hint, hacc, hok, hkn, -⟩ := hd
  rw [hsub] at hsub'; cases hsub'
  obtain ⟨ik, htk, -, hsv⟩ := intTy_ty hint
  have hstore : setMem (zeroMem m b n) b off ((bytesOfInt kk 0).map VerifiedCC.C.AByte.int) =
      zeroMem m b n := by
    rw [bytesOfInt_zero]; exact setMem_zeroMem hkn
  exact exec_initValIntAt (by simp [htk, holdsComp]) hacc hsv (readAt_zeroMem hb hok) (by rw [hstore]; exact h)

/-- The store into an `IntDestOK` destination is at the subobject's
declared type (`inheritVol`: no enclosing object is volatile). -/
theorem IntDestOK.inheritVol {path : Array SubobjectStep} (hd : IntDestOK L a blk ty n path) (sty : QualType) :
    inheritVol (L.comps a.unit) ty path.toList sty = sty := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hva⟩ := hd
  simp [VerifiedCC.C.inheritVol, inheritsVol, hva]

/-- **The value of a store of `0` evaluated early** (`Step.initEarly`,
`Step.initSlotsEarly`; C17 6.7.9p23) in the all-zero object, then held
(`Step.initHoldV`). -/
theorem exec_initHoldZero {pre post : List InitSlot} {path : Array SubobjectStep} {e : Ast.Expr} {k : Cont}
    (hv : pureVal ⟨L, a⟩ (zeroMem m b n) e = some 0)
    (h : ∀ fp, Exec L E log Q (.stmt .null (.initSlots b ty (pre ++ .held path e (.int 0) fp :: post) k) a stk
      (zeroMem m b n))) :
    Exec L E log Q (.expr (.src e) (.initHold b ty pre path e post) k a stk (zeroMem m b n)) := by
  refine (exec_pure notAsm_initHold (by simp [hv])).bind ?_
  rintro _ ⟨v', fp, hv', -, rfl⟩
  rw [hv] at hv'; cases hv'
  refine Exec.det .initHoldV ?_ (h fp)
  intro l st hs
  cases hs
  all_goals first | (exact ⟨rfl, rfl⟩) | (exfalso; val_generic)

/-- **The first remaining step of an all-zero initialiser** (`initRest`),
when the object is all zero: a zero step (`Step.initZero`) or a store of
`0` taken in its turn (`Step.initStore`, then `Step.initV`), followed by
the rest (`hrest`), or, when at least two steps remain, any store's
value evaluated early (`Step.initEarly`, `hearly`). -/
theorem exec_initRestHead (hb : m.blocks b = some blk) (hal : blk.alive = true) (hn : n ≤ blk.size)
    {s : InitStep} {rest : List InitStep} {k : Cont} (hs : ZeroInitOK L a blk (zeroMem m b n) ty n s)
    (hrest : Exec L E log Q (.stmt .null (.initRest b ty rest k) a stk (zeroMem m b n)))
    (hearly : ∀ pre path e post, s :: rest = pre ++ .store path e :: post → rest ≠ [] →
      Exec L E log Q (.expr (.src e) (.initHold b ty (pre.map .step) path e (post.map .step)) k a stk
        (zeroMem m b n))) :
    Exec L E log Q (.stmt .null (.initRest b ty (s :: rest) k) a stk (zeroMem m b n)) := by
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
    refine .step ⟨_, .initZero hsub hvol (.inl (by simp [inheritsVol, hva])) hsz hb'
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
        rw [hz0]; exact hrest
      | initZeroVolUB hsub' hv' => rw [hsub] at hsub'; cases hsub'; simp [hsv, hva] at hv'
      | initZeroSplit hsub' _ hv' => rw [hsub] at hsub'; cases hsub'; simp [hvol, hva] at hv'
      | initZeroBF hbf' => rw [hbf] at hbf'; cases hbf'
      | initZeroBFUB hbf' => rw [hbf] at hbf'; cases hbf'
      | initEarly heq => exact hearly _ _ _ _ heq (List.cons_ne_nil _ _)
  · obtain ⟨off, sty, -, -, -, hsub, hbf, -⟩ := id hd
    refine .step ⟨_, .initStore hsub⟩ (by intro l st hs; cases hs <;> rfl) ?_
    intro st hs
    cases hs with
    | initStore hsub' =>
      rw [hsub] at hsub'; cases hsub'
      rw [hd.inheritVol]
      refine (exec_pure notAsm_init (by simp [hv])).bind ?_
      rintro _ ⟨v', fp, hv', -, rfl⟩
      rw [hv] at hv'; cases hv'
      exact exec_initZeroVal hb hd hsub hrest
    | initStoreBF hbf' => rw [hbf] at hbf'; cases hbf'
    | initEarly heq => exact hearly _ _ _ _ heq (List.cons_ne_nil _ _)

/-- **An all-zero initialiser's single remaining step** (`initRest` of
one step, as `Step.initSlotsStep` makes it), when the object is all zero,
leaves it all zero. -/
theorem exec_initRestOne (hb : m.blocks b = some blk) (hal : blk.alive = true) (hn : n ≤ blk.size)
    {s : InitStep} {k : Cont} (hs : ZeroInitOK L a blk (zeroMem m b n) ty n s)
    (h : Exec L E log Q (.stmt .null k a stk (zeroMem m b n))) :
    Exec L E log Q (.stmt .null (.initRest b ty [s] k) a stk (zeroMem m b n)) :=
  exec_initRestHead hb hal hn hs (Exec.det .initNil (by intro l st hs; cases hs <;> simp_all) h)
    (fun _ _ _ _ _ hne => absurd rfl hne)

/-- The slots of an early evaluation: every step of `pre` and `post` is
one of the initialiser's, and the store's value, `0`, is held for its
destination. -/
theorem zeroSlotOK_held {M : Mem} {sl : List InitSlot} {pre post : List InitSlot} {path : Array SubobjectStep}
    {e : Ast.Expr} (hsl : ∀ x ∈ sl, ZeroSlotOK L a blk M ty n x) (heq : sl = pre ++ .step (.store path e) :: post)
    (fp : Footprint) : ∀ x ∈ pre ++ .held path e (.int 0) fp :: post, ZeroSlotOK L a blk M ty n x := by
  have hst : ZeroInitOK L a blk M ty n (.store path e) := hsl (.step (.store path e)) (by rw [heq]; simp)
  have hd : IntDestOK L a blk ty n path := by
    rcases hst with ⟨_, _, _, _, h, -⟩ | ⟨_, _, h, hd, -⟩
    · cases h
    · cases h; exact hd
  intro x hx
  simp only [List.mem_append, List.mem_cons] at hx
  rcases hx with hx | rfl | hx
  · exact hsl x (by rw [heq]; simp [hx])
  · exact ⟨rfl, hd⟩
  · exact hsl x (by rw [heq]; simp [hx])

/-- **The remaining slots of an all-zero initialiser** (`initSlots`,
after a value evaluated early), when the object is all zero, leave it
all zero, on every order C17 6.7.9p23 allows the remaining values'
evaluations (`Step.initSlotsEarly`) while the writes stay in list order
(p19: `Step.initSlotsStep`, `Step.initSlotsHeld`). -/
theorem exec_initSlotsZero (hb : m.blocks b = some blk) (hal : blk.alive = true) (hn : n ≤ blk.size) :
    ∀ {sl : List InitSlot} {k : Cont}, (∀ x ∈ sl, ZeroSlotOK L a blk (zeroMem m b n) ty n x) →
      Exec L E log Q (.stmt .null k a stk (zeroMem m b n)) →
      Exec L E log Q (.stmt .null (.initSlots b ty sl k) a stk (zeroMem m b n)) := by
  intro sl
  induction hμ : (sl.map slotWeight).sum using Nat.strongRecOn generalizing sl with
  | _ μ ih =>
    intro k hsl h
    have hearly : ∀ pre path e post, sl = pre ++ .step (.store path e) :: post →
        Exec L E log Q (.expr (.src e) (.initHold b ty pre path e post) k a stk (zeroMem m b n)) := by
      intro pre path e post heq
      have hv : pureVal ⟨L, a⟩ (zeroMem m b n) e = some 0 := by
        rcases (hsl (.step (.store path e)) (by rw [heq]; simp) : ZeroInitOK L a blk (zeroMem m b n) ty n (.store path e)) with ⟨_, _, _, _, h, -⟩ | ⟨_, _, h, -, hv⟩
        · cases h
        · cases h; exact hv
      refine exec_initHoldZero hv fun fp => ih _ ?_ rfl (zeroSlotOK_held hsl heq fp) h
      rw [← hμ, heq]
      simp [List.sum_append, slotWeight]
    match sl, hsl, hearly, hμ with
    | [], _, _, _ => exact Exec.det .initSlotsNil (by intro l st hs; cases hs <;> simp_all) h
    | .step s :: rest, hsl, hearly, hμ =>
      have hrest := ih _ (by rw [← hμ]; cases s <;> simp [slotWeight]) rfl
        (fun x hx => hsl x (List.mem_cons_of_mem _ hx)) h
      have hs : ZeroInitOK L a blk (zeroMem m b n) ty n s := hsl _ List.mem_cons_self
      refine .step ⟨_, .initSlotsStep⟩ (by intro l st hs; cases hs <;> rfl) ?_
      intro st hst
      cases hst with
      | initSlotsStep => exact exec_initRestOne hb hal hn hs hrest
      | initSlotsEarly heq => exact hearly _ _ _ _ heq
      | initSlotsSplit hsub' _ hv' =>
        rcases hs with ⟨path, off, sty, kz, he, hsub, hvol, -, -, -, hva⟩ | ⟨_, _, he, -⟩
        · cases he
          rw [hsub] at hsub'; cases hsub'; simp [hvol, hva] at hv'
        · cases he
    | .held path e v fp :: rest, hsl, hearly, hμ =>
      have hrest := ih _ (by rw [← hμ]; simp [slotWeight]) rfl
        (fun x hx => hsl x (List.mem_cons_of_mem _ hx)) h
      obtain ⟨rfl, hd⟩ : v = .int 0 ∧ IntDestOK L a blk ty n path := hsl _ List.mem_cons_self
      obtain ⟨off, sty, -, -, -, hsub, hbf, -⟩ := id hd
      refine .step ⟨_, .initSlotsHeld hsub⟩ (by intro l st hs; cases hs <;> rfl) ?_
      intro st hst
      cases hst with
      | initSlotsHeld hsub' =>
        rw [hsub] at hsub'; cases hsub'
        rw [hd.inheritVol]
        exact exec_initZeroVal hb hd hsub hrest
      | initSlotsHeldBF hbf' => rw [hbf] at hbf'; cases hbf'
      | initSlotsEarly heq => exact hearly _ _ _ _ heq

/-- **The remaining steps of an all-zero initialiser** (`initRest`),
when the object is all zero, leave it all zero, on every path the
semantics allows: each step in its turn (`Step.initStore` then
`Step.initV`, `Step.initZero`), or, while at least two steps remain, a
store's value evaluated early and held (`Step.initEarly`, then
`exec_initSlotsZero`; C17 6.7.9p19, p23). -/
theorem exec_initRestZero (hb : m.blocks b = some blk) (hal : blk.alive = true) (hn : n ≤ blk.size) :
    ∀ {ss : List InitStep} {k : Cont}, (∀ s ∈ ss, ZeroInitOK L a blk (zeroMem m b n) ty n s) →
      Exec L E log Q (.stmt .null k a stk (zeroMem m b n)) →
      Exec L E log Q (.stmt .null (.initRest b ty ss k) a stk (zeroMem m b n))
  | [], k, _, h => Exec.det .initNil (by intro l st hs; cases hs <;> simp_all) h
  | s :: ss, k, hz, h => by
    refine exec_initRestHead hb hal hn (hz s List.mem_cons_self)
      (exec_initRestZero hb hal hn (fun s hs => hz s (List.mem_cons_of_mem _ hs)) h) ?_
    intro pre path e post heq _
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
    exact exec_initHoldZero hv fun fp => exec_initSlotsZero hb hal hn (zeroSlotOK_held hsl heq' fp) h

/-- **A declaration of a local structure, union or array of them whose
initialiser leaves it all zero** (`holdsComp`; not an array of scalars),
such as `struct rec t = { 0, 0 };` or `T x = {0};`: its steps, at least
one (with none the object is indeterminate, `Step.initIndet`), and not a
single store into the whole object (`wholeInit`, which `Step.initS`
takes), are each a zero step (`ZeroStepOK`) or a store of a value that
`pureVal` computes as `0` into a non-bit-field integer subobject other
than `_Bool` (`IntDestOK`), in a live block of at least `n` bytes. Every
execution leaves the object's `n` bytes zero (`zeroMem`), padding
included by `Step.initAgg`'s zero prefill (zero bits for an implicitly
initialized subaggregate's padding, C17 6.7.9p10, p21, and the model's
choice for the explicitly initialized object's padding, which 6.2.6.1p6
leaves unspecified, and for bytes belonging only to a union's members
other than the one initialized, which 6.2.6.1p7 leaves unspecified), on
every order of the values' evaluations the semantics allows: each in its
store's turn (`Step.initStore`, then `Step.initV`) or, while at least
two steps remain, early and held (`Step.initEarly`,
`Step.initSlotsEarly`; C17 6.7.9p23), the writes in list order (p19).
(Sketch; the definition is normative.) -/
theorem exec_initZeros {x : String} {steps : Array InitStep} {k : Cont} {lv : LocalVar}
    (hb : a.locals x = some b) (hlv : a.localVar x = some lv) (hcomp : holdsComp lv.type.ty = true)
    (hne : steps.toList ≠ []) (hw : wholeInit steps = false)
    (hn : objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty = some n) (hblk : m.blocks b = some blk)
    (hal : blk.alive = true) (hsz : n ≤ blk.size)
    (hz : ∀ s ∈ steps.toList, ZeroInitOK L a blk (zeroMem m b n) lv.type n s)
    (h : Exec L E log Q (.stmt .null k a stk (zeroMem m b n))) :
    Exec L E log Q (.stmt (.init x steps) k a stk m) := by
  have hzm : m.update b (Mem.setBytes blk 0 (List.replicate n (.int 0))) = zeroMem m b n := by
    show _ = setMem m b 0 (zeroBytes n)
    simp only [setMem, hblk]
  refine Exec.det (.initAgg hb hlv hcomp hw hn hblk hal hsz) ?_ ?_
  · intro l st hs
    cases hs with
    | initS hb' hlv' hc' =>
      rw [hlv] at hlv'; cases hlv'; simp [hcomp, hw] at hc'
    | initAgg hb' hlv' _ _ hn' hblk' =>
      rw [hb] at hb'; cases hb'; rw [hlv] at hlv'; cases hlv'; rw [hn] at hn'; cases hn'
      rw [hblk] at hblk'; cases hblk'; exact ⟨rfl, rfl⟩
    | initIndet => simp at hne
  rw [hzm]
  exact exec_initRestZero hblk hal hsz hz h

/-- **A declaration `T x = {0};` of a local structure, union or array of
them** (`holdsComp`; not an array of scalars): steps a store of `0` into
a non-bit-field subobject satisfying `intTy` with an `.int` access
chunk (the first scalar) and zero steps (`ZeroStepOK`) for the rest, in
a live block of at least `n` bytes. The caller supplies two facts about
the first scalar:
- its bytes are a nonvolatile, aligned read (`ReadOK`: no volatile range
  in the block, C17 6.7.3p7);
- no enclosing object along its path is volatile (`hva`, `volAbove`
  false), so it is stored at its declared type (`inheritVol`).
Together they exclude `volatile struct S { int n; } s = {0};`. Every execution leaves the object's `n` bytes zero
(`zeroMem`), as `exec_initZeros` gives, of which this is the instance
with one store, first. (Sketch; the definition is normative.) -/
theorem exec_initZeroAgg {x : String} {steps : Array InitStep} {path : Array SubobjectStep} {e : Ast.Expr}
    {zs : List InitStep} {k : Cont} {lv : LocalVar} {off : Nat} {sty : QualType} {kk : Nat} {sg : Bool} {al : Nat}
    (hb : a.locals x = some b) (hlv : a.localVar x = some lv) (hcomp : holdsComp lv.type.ty = true)
    (hsteps : steps.toList = .store path e :: zs) (hw : wholeInit steps = false)
    (hn : objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty = some n) (hblk : m.blocks b = some blk)
    (hal : blk.alive = true) (hsz : n ≤ blk.size)
    (hsub : subobject L.target (L.comps a.unit) (L.enums a.unit) lv.type path.toList = some (off, sty))
    (hbf : bfSubobject L.target (L.comps a.unit) (L.enums a.unit) lv.type path.toList = none) (hint : intTy sty = true)
    (hacc : accessOf L.target (L.enums a.unit) sty = some (.int kk sg, al)) (hok : ReadOK blk off kk al) (hkn : off + kk ≤ n)
    (hva : volAbove (L.comps a.unit) lv.type path.toList = false)
    (hv : pureVal ⟨L, a⟩ (zeroMem m b n) e = some 0) (hz : ∀ s ∈ zs, ZeroStepOK L a lv.type n s)
    (h : Exec L E log Q (.stmt .null k a stk (zeroMem m b n))) :
    Exec L E log Q (.stmt (.init x steps) k a stk m) := by
  refine exec_initZeros hb hlv hcomp (by simp [hsteps]) hw hn hblk hal hsz ?_ h
  rw [hsteps]
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact .inr ⟨path, e, rfl, ⟨off, sty, kk, sg, al, hsub, hbf, hint, hacc, hok, hkn, hva⟩, hv⟩
  · exact .inl (hz s hs)

end

end

end VerifiedCC.Logic
