/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Entry

/-!
# The simulation relation of `Select.correct`

Between `Mx.lts (selUnits O gs) FL (.windows FL)` and `Cfg.flatLTS gs FL`
(docs/design/COMPILER-ARCH.md, *Instruction selection*):

* activations (`ARel`): the same unit, frame base and frame layout, the
  selected function, the registers of the function's temporaries but the
  write-only ones (`selTemps`) holding the flat temporaries (`RegsOn`), and where the frame lies (below the top
  of the stack, above its lowest address);
* per activation, a rule list `opt` and a compare-and-branch mode `cb`
  witnessing its function's selection (`ARel gs opt cb FL`,
  `Bnd gs opt cb FL`: the function, and for a suspended frame its saved
  continuation, are the selection with `opt` and `cb` of the flat ones);
  a suspended frame's witness pair is its own (`FrRel`'s constructors
  bind both), so frames of units selected with different rules or modes
  stack. A witness need not be the unit's assigned pair where both pairs
  select the function alike;
* suspended activations (`FrRel`, `StkRel`): related activations whose
  rest is the selection of the flat rest; a pending external call's
  destination of the call's result type;
* the shape of the stack (`Nested`, `ActInv`, `StkInv`): each suspended
  frame above the frames below it, so that every reserved byte lies above
  the running frame (a new frame's parameter slots are not reserved);
* a tile boundary (`Bnd`): the `Mx` code is the selection of the flat
  block's rest; the same memory, with the stack mapped (`Mapped`).

`Select.R` (in `Proof/Select/Sim.lean`) adds the positions inside a tile.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx
open VerifiedCC.Bridge.Flat (frameBase)

/-- The bytes an ordinary program access of `Mx` activation `a` running
on stack `stk` may not touch (`Mx.ordReserved`). -/
def rsv (FL : FlatLayout) (a : Act) (stk : List Mx.Frame) : Nat → Bool := ordReserved FL a stk

/-- The bytes a volatile access of `Mx` activation `a` running on stack
`stk` may not touch (`Mx.accReserved`). -/
def vrsv (FL : FlatLayout) (a : Act) (stk : List Mx.Frame) : Nat → Bool := accReserved FL a stk

def _root_.VerifiedCC.Backend.X64.Mx.Frame.act : Mx.Frame → Act
  | .internal a .. | .pending a .. => a

def _root_.VerifiedCC.IR.Cfg.FFrame.act : Cfg.FFrame → Cfg.FAct
  | .internal a .. | .pending a .. => a

/-- The `Mx` stack is not inside an internal call. -/
def NotInt (stk : List Mx.Frame) : Prop := ∀ c ret is t stk', stk ≠ .internal c ret is t :: stk'

/-- Every suspended frame of `stk` lies at or above `B`, each above the
ones below it. -/
def Nested : Nat → List Mx.Frame → Prop
  | _, [] => True
  | B, .internal c .. :: stk => B ≤ c.sp ∧ c.sp ≤ c.base ∧ Nested c.base stk
  | B, .pending c .. :: stk => B ≤ frameBase c.sp ∧ c.sp ≤ c.base ∧ Nested c.base stk

theorem Nested.mono {B B' : Nat} (h : B' ≤ B) : ∀ {stk : List Mx.Frame}, Nested B stk → Nested B' stk
  | [], _ => trivial
  | .internal .. :: _, ⟨h1, h2⟩ => ⟨Nat.le_trans h h1, h2⟩
  | .pending .. :: _, ⟨h1, h2⟩ => ⟨Nat.le_trans h h1, h2⟩

theorem frameBase_le (x : Nat) : frameBase x ≤ x := by unfold frameBase; omega

theorem Act.reserved_ge {a : Act} {x : Nat} (h : a.reserved x = true) : a.sp ≤ x := by
  simp only [Act.reserved, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.1

/-- The reserved bytes of a nested stack lie at or above `B`. -/
theorem Nested.reserved : ∀ {B : Nat} {stk : List Mx.Frame}, Nested B stk → ∀ x, stkReserved stk x = true → B ≤ x
  | _, [], _, _, h => by simp [stkReserved] at h
  | B, .internal c .. :: stk, ⟨h1, hc, h2⟩, x, h => by
      simp only [stkReserved, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Nat.le_trans h1 (Act.reserved_ge h)
      · exact Nat.le_trans h1 (Nat.le_trans hc (h2.reserved x h))
  | B, .pending c .. :: stk, ⟨h1, hc, h2⟩, x, h => by
      simp only [stkReserved, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with (h | h) | h
      · exact Nat.le_trans h1 (Nat.le_trans (frameBase_le _) (Act.reserved_ge h))
      · exact Nat.le_trans h1 h.1
      · exact Nat.le_trans h1 (Nat.le_trans (frameBase_le _) (Nat.le_trans hc (h2.reserved x h)))

section

variable (gs : List Cfg.Unit) (opt : List Rules.Rule) (cb : Bool) (FL : FlatLayout)

/-- The invariant of an activation running (or suspended) on stack `stk`:
the stack is nested below its frame base, and if the activation was
called in by the environment, the environment's stack pointer to return
to keeps the stack nested. -/
def ActInv (a : Act) (stk : List Mx.Frame) : Prop :=
  Nested a.base stk ∧ (NotInt stk → Nested (Mx.envTop stk a.outSP) stk ∧ a.outSP ≤ FL.top)

def StkInv : List Mx.Frame → Prop
  | [] => True
  | f :: stk => ActInv FL f.act stk ∧ StkInv stk

/-- Related activations. -/
structure ARel (fa : Cfg.FAct) (a : Act) : Prop where
  on : ActOn (selTemps fa.fn) fa a
  fn : a.fn = selFunc opt cb fa.fn
  mem : (fa.unit, fa.fn) ∈ funcsOf gs
  fl : FL.frame (Cfg.symOfRef fa.unit fa.fn.name) = some fa.fl
  top : fa.base ≤ FL.top
  lo : FL.stackLo + fa.fl.size ≤ fa.base
  heap : a.heap = fa.heap
  /-- The flat stack pointer is the static frame's floor, `Mx`'s
  (`Cfg.FAct.SpStatic`; selection refuses the dynamic allocations). -/
  spFloor : fa.SpStatic
  /-- The overflow area of the variadic call the activation is
  suspended at (`Cfg.FAct.vaOut`). -/
  vaOut : a.vaOut = fa.vaOut
  /-- `Mx`'s activation has no live dynamic entry, and its stack pointer
  is its static frame's floor (`Mx.Act.SpStatic`; selection emits no
  dynamic-stack instruction). -/
  mspStatic : a.SpStatic

/-- `body` and `term` are the rest of a block of `fn`. -/
def BodyOf (fn : Cfg.Func) (body : List Cfg.Inst) (term : Cfg.Term) : Prop :=
  ∃ l blk pre, (l, blk) ∈ fn.blocks ∧ blk.body = pre ++ body ∧ blk.term = term

/-- The `Mx` code of the rest of a flat block of a function with variadic
offsets `va`, tiled from scratch index `k`. -/
def selRest (va : VaOffs) (k : Nat) (body : List Cfg.Inst) (term : Cfg.Term) : List Mx.Instr :=
  (selBody opt va body k).1 ++ (selTerm opt cb term (selBody opt va body k).2).1

/-- The `Mx` terminator of the rest of a flat block, tiled from scratch
index `k`. -/
def selEnd (va : VaOffs) (k : Nat) (body : List Cfg.Inst) (term : Cfg.Term) : Mx.Term :=
  (selTerm opt cb term (selBody opt va body k).2).2

theorem selRest_nil (va : VaOffs) (k : Nat) (term : Cfg.Term) : selRest opt cb va k [] term = (selTerm opt cb term k).1 := rfl

theorem selEnd_nil (va : VaOffs) (k : Nat) (term : Cfg.Term) : selEnd opt cb va k [] term = (selTerm opt cb term k).2 := rfl

inductive FrRel : Mx.Frame → Cfg.FFrame → Prop
  | internal {opt : List Rules.Rule} {cb : Bool} {k : Nat} {a : Act} {fa : Cfg.FAct} {dst : Option ATemp} {fret : Option Sty} {rest : List Cfg.Inst}
      {term : Cfg.Term} :
      ARel gs opt cb FL fa a → BodyOf fa.fn rest term → (∀ d, dst = some d → fret = some d.1) →
      FrRel (.internal a (selDst fret dst) (selRest opt cb fa.fn.va k rest term) (selEnd opt cb fa.fn.va k rest term)) (.internal fa dst rest term)
  | pending {opt : List Rules.Rule} {cb : Bool} {k : Nat} {a : Act} {fa : Cfg.FAct} {dst : Option ATemp} {fret : Option Sty} {f : String}
      {rest : List Cfg.Inst} {term : Cfg.Term} :
      ARel gs opt cb FL fa a → BodyOf fa.fn rest term → (∀ d, dst = some d → fret = some d.1) →
      FrRel (.pending a (selDst fret dst) (selRest opt cb fa.fn.va k rest term) (selEnd opt cb fa.fn.va k rest term))
        (.pending fa dst fret f rest term)

inductive StkRel : List Mx.Frame → List Cfg.FFrame → Prop
  | nil : StkRel [] []
  | cons {mf : Mx.Frame} {ff : Cfg.FFrame} {stk : List Mx.Frame} {fstk : List Cfg.FFrame} :
      FrRel gs FL mf ff → StkRel stk fstk → (Cfg.NotInternal fstk → mf.act.outSP = ff.act.callerSp) →
      StkRel (mf :: stk) (ff :: fstk)

/-- Related run states at a tile boundary, the rest of the block tiled
from scratch index `k`. -/
structure Bnd (k : Nat) (a : Act) (code : List Mx.Instr) (term : Mx.Term) (stk : List Mx.Frame) (m : Mx.FMem)
    (fa : Cfg.FAct) (body : List Cfg.Inst) (fterm : Cfg.Term) (fstk : List Cfg.FFrame) : Prop where
  code : code = selRest opt cb fa.fn.va k body fterm
  term : term = selEnd opt cb fa.fn.va k body fterm
  act : ARel gs opt cb FL fa a
  body : BodyOf fa.fn body fterm
  srel : StkRel gs FL stk fstk
  sinv : StkInv FL stk
  ainv : ActInv FL a stk
  out : Cfg.NotInternal fstk → a.outSP = fa.callerSp
  mem : Mapped FL m

end

/-! ### Basic facts -/

theorem Act.inSlot_eq {a : Act} {fa : Cfg.FAct} (hs : a.fn.slots = fa.fn.slots) (hb : a.base = fa.base)
    (hf : a.frame = fa.fl) : a.inSlot = fa.inSlot := by
  funext x
  simp only [Act.inSlot, Cfg.FAct.inSlot, hs, hb, hf]
  congr 1

theorem ARel.reserved {gs : List Cfg.Unit} {opt : List Rules.Rule} {cb : Bool} {FL : FlatLayout} {fa : Cfg.FAct} {a : Act} (h : ARel gs opt cb FL fa a) :
    a.reserved = fa.reserved := by
  have hs : a.fn.slots = fa.fn.slots := by rw [h.fn]; rfl
  have hsp : fa.sp = fa.base - fa.fl.size := h.spFloor.1
  have hva : a.fn.va = fa.fn.va := by rw [h.fn]; rfl
  have hiv : a.inVa = fa.inVa := by
    funext x; simp only [Act.inVa, Cfg.FAct.inVa, hva, h.on.base, h.on.frame]
    cases fa.fl.vaOff <;> rfl
  have hio : a.inOut = fa.inOut := by
    funext x; simp only [Act.inOut, Cfg.FAct.inOut, h.mspStatic.1, h.on.base, h.on.frame, hsp, h.vaOut]
  funext x
  simp only [Act.reserved, Cfg.FAct.reserved, Cfg.FAct.inDyn, Act.inDyn, h.spFloor.2, h.mspStatic.2, List.any_nil,
    Bool.not_false, Bool.and_true, h.mspStatic.1, hsp, Act.inSlot_eq hs h.on.base h.on.frame, h.on.base, h.on.frame, hiv, hio]
  by_cases h1 : fa.base - fa.fl.size ≤ x <;> by_cases h2 : x < fa.base <;> simp [h1, h2, Bool.and_assoc]

theorem FrRel.reserved {gs : List Cfg.Unit} {FL : FlatLayout} {mf : Mx.Frame} {ff : Cfg.FFrame}
    (h : FrRel gs FL mf ff) : mf.act.reserved = ff.act.reserved := by
  cases h with
  | internal ha _ => exact ha.reserved
  | pending ha _ _ => exact ha.reserved

theorem ARel.sp_le {gs : List Cfg.Unit} {opt : List Rules.Rule} {cb : Bool} {FL : FlatLayout} {fa : Cfg.FAct} {a : Act}
    (h : ARel gs opt cb FL fa a) : fa.sp ≤ fa.base := by
  have : fa.sp = fa.base - fa.fl.size := h.spFloor.1
  omega

theorem ARel.sp {gs : List Cfg.Unit} {opt : List Rules.Rule} {cb : Bool} {FL : FlatLayout} {fa : Cfg.FAct} {a : Act} (h : ARel gs opt cb FL fa a) :
    a.sp = fa.sp := by
  rw [h.mspStatic.1, h.on.base, h.on.frame]; exact h.spFloor.1.symm

theorem StkRel.reserved_at {gs : List Cfg.Unit} {FL : FlatLayout} (x : Nat) :
    ∀ {stk : List Mx.Frame} {fstk : List Cfg.FFrame}, StkRel gs FL stk fstk →
      stkReserved stk x = Cfg.stackReserved fstk x := by
  intro stk fstk hs
  induction hs with
  | nil => rfl
  | cons hf _ _ ih =>
      cases hf with
      | internal ha _ => simp only [stkReserved, Cfg.stackReserved, ha.reserved, ih]
      | @pending _ _ _ a fa _ _ _ _ _ ha _ _ =>
          simp only [stkReserved, Cfg.stackReserved, ha.reserved, ih, ha.sp]
          by_cases h1 : frameBase fa.sp ≤ x <;> by_cases h2 : x < fa.sp <;> simp [h1, h2] <;>
            cases Cfg.FAct.reserved fa x <;> simp

theorem StkRel.reserved {gs : List Cfg.Unit} {FL : FlatLayout} {stk : List Mx.Frame} {fstk : List Cfg.FFrame}
    (hs : StkRel gs FL stk fstk) : stkReserved stk = Cfg.stackReserved fstk :=
  funext fun x => StkRel.reserved_at x hs

theorem StkRel.pendSps {gs : List Cfg.Unit} {FL : FlatLayout} :
    ∀ {stk : List Mx.Frame} {fstk : List Cfg.FFrame}, StkRel gs FL stk fstk → Mx.pendSps stk = Cfg.pendSps fstk := by
  intro stk fstk hs
  induction hs with
  | nil => rfl
  | cons hf _ _ ih =>
      cases hf with
      | internal ha _ => exact ih
      | pending ha _ _ => simp only [Mx.pendSps, Cfg.pendSps, ha.sp, ih]

theorem StkRel.chainBase {gs : List Cfg.Unit} {FL : FlatLayout} :
    ∀ {stk : List Mx.Frame} {fstk : List Cfg.FFrame}, StkRel gs FL stk fstk →
      ∀ {a : Act} {fa : Cfg.FAct}, a.base = fa.base → Mx.chainBase a stk = Cfg.chainBase fa fstk := by
  intro stk fstk hs
  induction hs with
  | nil => intro a fa hb; exact hb
  | cons hf _ _ ih =>
      intro a fa hb
      cases hf with
      | internal ha _ => exact ih (by first | exact ha.on.base | exact ha.on.base.symm)
      | pending ha _ _ => exact hb

theorem StkRel.envReserved {gs : List Cfg.Unit} {FL : FlatLayout} {stk : List Mx.Frame} {fstk : List Cfg.FFrame}
    (hs : StkRel gs FL stk fstk) : Mx.envReserved FL stk = Cfg.envReserved FL fstk := by
  funext x; simp only [Mx.envReserved, Cfg.envReserved, hs.reserved, hs.pendSps]

theorem vrsv_eq {gs : List Cfg.Unit} {opt : List Rules.Rule} {cb : Bool} {FL : FlatLayout} {fa : Cfg.FAct} {a : Act} {stk : List Mx.Frame}
    {fstk : List Cfg.FFrame} (ha : ARel gs opt cb FL fa a) (hs : StkRel gs FL stk fstk) :
    vrsv FL a stk = Cfg.accReserved FL fa fstk := by
  funext x; simp only [vrsv, accReserved, Cfg.accReserved, Cfg.runReserved, ha.reserved, hs.reserved, hs.pendSps, ha.heap]

/-- Selection's ordinary accesses refuse the bytes the flat machine's
entry read does (`Cfg.entryReserved`): those of `vrsv_eq`, and the same
static volatile bytes (`FlatLayout.volB`; volatile part (c), c-1c-ii-b).
Every other flat instruction refuses at least these (`Cfg.instrReserved`,
`rsv_le`), and besides them any volatile bytes of the live frames
(`Cfg.frameVolB`, the third volatile flip; none when every live slot is
plain),
and a flat instruction defined under more is defined, with the same
result, under fewer (`Cfg.FAct.instr_mono`). `selInstr_on` runs a defined
flat instruction's tile under this predicate: the tile succeeds under
it, so its accesses avoid every byte it refuses, the static volatile
bytes included. `Mx` need not refuse the frames' volatile bytes: the
boundary's volatile ranges are the static objects'
(`Target.Open.volRangesOf`), and `Mx` may be more defined than the flat
machine. (It does not say the tile accesses the flat instruction's bytes
at its width; the current tiles do, e.g. `Rules.loadCode`'s one load of
the type's width, and a tile widening that load fails `load_sound`.) -/
theorem rsv_eq {gs : List Cfg.Unit} {opt : List Rules.Rule} {cb : Bool} {FL : FlatLayout} {fa : Cfg.FAct} {a : Act} {stk : List Mx.Frame}
    {fstk : List Cfg.FFrame} (ha : ARel gs opt cb FL fa a) (hs : StkRel gs FL stk fstk) :
    rsv FL a stk = Cfg.entryReserved FL fa fstk := by
  funext x
  have := congrFun (vrsv_eq ha hs) x
  simp only [vrsv] at this
  simp only [rsv, ordReserved, Cfg.entryReserved, this]

/-- Selection's ordinary accesses refuse no more than any flat
instruction's (`rsv_eq`, `Cfg.instrReserved_ge`). -/
theorem rsv_le {gs : List Cfg.Unit} {opt : List Rules.Rule} {cb : Bool} {FL : FlatLayout} {fa : Cfg.FAct} {a : Act} {stk : List Mx.Frame}
    {fstk : List Cfg.FFrame} (ha : ARel gs opt cb FL fa a) (hs : StkRel gs FL stk fstk) (i : IR.Instr) :
    ∀ x, rsv FL a stk x = true → Cfg.instrReserved FL fa fstk i x = true := by
  intro x h
  rw [rsv_eq ha hs] at h
  exact Cfg.instrReserved_ge i h

/-- An activation's volatile slot bytes are its flat one's: selection
keeps the slots and their tables (`selFunc`), and the frame. -/
theorem ARel.volSlotB {gs : List Cfg.Unit} {opt : List Rules.Rule} {cb : Bool} {FL : FlatLayout} {fa : Cfg.FAct}
    {a : Act} (h : ARel gs opt cb FL fa a) : a.volSlotB = fa.volSlotB := by
  funext x
  simp only [Act.volSlotB, Cfg.FAct.volSlotB, h.fn, h.on.unit, h.on.base, h.on.frame, selFunc]

theorem StkRel.volB {gs : List Cfg.Unit} {FL : FlatLayout} :
    ∀ {stk : List Mx.Frame} {fstk : List Cfg.FFrame}, StkRel gs FL stk fstk → stkVolB stk = Cfg.stackVolB fstk := by
  intro stk fstk hs
  induction hs with
  | nil => funext x; rfl
  | cons hf _ _ ih =>
      funext x
      cases hf with
      | internal ha _ => simp only [stkVolB, Cfg.stackVolB, ha.volSlotB, ih]
      | pending ha _ _ => simp only [stkVolB, Cfg.stackVolB, ha.volSlotB, ih]

/-- **The bytes an atomic access hits** are the flat machine's
(`Mx.volByte`, `Cfg.volAllB`): the static objects' and the live
frames' volatile bytes. -/
theorem volByte_eq {gs : List Cfg.Unit} {opt : List Rules.Rule} {cb : Bool} {FL : FlatLayout} {fa : Cfg.FAct}
    {a : Act} {stk : List Mx.Frame} {fstk : List Cfg.FFrame} (ha : ARel gs opt cb FL fa a)
    (hs : StkRel gs FL stk fstk) : volByte FL a stk = Cfg.volAllB FL fa fstk := by
  funext x
  simp only [volByte, Cfg.volAllB, Cfg.frameVolB, ha.volSlotB, hs.volB, Bool.or_assoc]

theorem StkRel.notInt {gs : List Cfg.Unit} {FL : FlatLayout} {stk : List Mx.Frame} {fstk : List Cfg.FFrame}
    (hs : StkRel gs FL stk fstk) : NotInt stk ↔ Cfg.NotInternal fstk := by
  constructor
  · intro h a dst rest term stk' he
    subst he
    cases hs with
    | cons hf _ _ => cases hf with
      | internal => exact h _ _ _ _ _ rfl
  · intro h c ret is t stk' he
    subst he
    cases hs with
    | cons hf _ _ => cases hf with
      | internal => exact h _ _ _ _ _ rfl

theorem StkRel.envTop {gs : List Cfg.Unit} {FL : FlatLayout} {stk : List Mx.Frame} {fstk : List Cfg.FFrame}
    (hs : StkRel gs FL stk fstk) (sp : Nat) : Mx.envTop stk sp = Cfg.envTop fstk sp := by
  cases hs with
  | nil => rfl
  | cons hf _ _ => cases hf <;> rfl

theorem funcsOf_mem {gs : List Cfg.Unit} {u : Nat} {fn : Cfg.Func} (h : (u, fn) ∈ funcsOf gs) :
    ∃ g ∈ gs, fn ∈ g.funcs := by
  simp only [Bridge.funcsOf, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨⟨g, u'⟩, hg, f', hf, rfl, rfl⟩ := h
  obtain ⟨-, hlt, he⟩ := List.mem_zipIdx hg
  exact ⟨g, he ▸ List.getElem_mem _, hf⟩

theorem mem_funcTemps {f : Cfg.Func} {l : IR.Label} {blk : Cfg.Block} (h : (l, blk) ∈ f.blocks) {p : Nat × Sty}
    (hp : p ∈ blockTemps blk) : p ∈ funcTemps f := by
  simp only [funcTemps, List.mem_eraseDups, List.mem_flatMap]
  exact ⟨(l, blk), h, hp⟩

/-- A temporary the function mentions and that is not write-only
(`wonlyB`) is one whose register selection keeps (`selTemps`). -/
theorem mem_selTemps {f : Cfg.Func} {l : IR.Label} {blk : Cfg.Block} (h : (l, blk) ∈ f.blocks) {p : Nat × Sty}
    (hp : p ∈ blockTemps blk) (hn : wonlyB f p = false) : p ∈ selTemps f := by
  simp only [selTemps, List.mem_filter, hn, Bool.not_false, and_true]
  exact mem_funcTemps h hp

theorem mem_funcTemps_of_selTemps {f : Cfg.Func} {p : Nat × Sty} (h : p ∈ selTemps f) : p ∈ funcTemps f :=
  (List.mem_filter.mp h).1

/-- A block's parameter is not write-only. -/
theorem wonlyB_param {f : Cfg.Func} {l : IR.Label} {blk : Cfg.Block} (h : (l, blk) ∈ f.blocks)
    {p : Nat × Sty} (hp : p ∈ blk.params.map fun q => (q.2.idx, q.1)) : wonlyB f p = false := by
  rw [Bool.eq_false_iff]; intro hw
  have := List.all_eq_true.mp hw (l, blk) h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  simp [hp] at this

/-- A temporary a terminator mentions is not write-only. -/
theorem wonlyB_term {f : Cfg.Func} {l : IR.Label} {blk : Cfg.Block} (h : (l, blk) ∈ f.blocks)
    {p : Nat × Sty} (hp : p ∈ termTemps blk.term) : wonlyB f p = false := by
  rw [Bool.eq_false_iff]; intro hw
  have := List.all_eq_true.mp hw (l, blk) h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  simp [hp] at this

/-- A temporary an instruction mentions is not write-only, unless the
instruction is a bitwise read-modify-write writing it (`wonlyAt`). -/
theorem wonlyB_inst {f : Cfg.Func} {l : IR.Label} {blk : Cfg.Block} (h : (l, blk) ∈ f.blocks)
    {i : Cfg.Inst} (hi : i ∈ blk.body) {p : Nat × Sty} (hp : p ∈ instTemps i) (hn : wonlyAt p i = false) :
    wonlyB f p = false := by
  rw [Bool.eq_false_iff]; intro hw
  have := List.all_eq_true.mp hw (l, blk) h
  simp only [Bool.and_eq_true] at this
  have hc := List.all_eq_true.mp this.2 i hi
  simp only [hn, Bool.or_false, Bool.not_eq_true'] at hc
  simp [hp] at hc

/-- The temporaries of a block's parameters and of its terminator are
kept, and so is each temporary `p` an instruction mentions for which
`wonlyAt p i = false` (for `t1 := atomic_fetch_or(p, t2)`, `t2`). -/
theorem mem_selTemps_param {f : Cfg.Func} {l : IR.Label} {blk : Cfg.Block} (h : (l, blk) ∈ f.blocks)
    {p : Nat × Sty} (hp : p ∈ blk.params.map fun q => (q.2.idx, q.1)) : p ∈ selTemps f :=
  mem_selTemps h (by simp only [blockTemps, List.mem_append]; exact .inl (.inl hp)) (wonlyB_param h hp)

theorem mem_selTemps_term {f : Cfg.Func} {l : IR.Label} {blk : Cfg.Block} (h : (l, blk) ∈ f.blocks)
    {p : Nat × Sty} (hp : p ∈ termTemps blk.term) : p ∈ selTemps f :=
  mem_selTemps h (by simp only [blockTemps, List.mem_append]; exact .inr hp) (wonlyB_term h hp)

theorem mem_selTemps_inst {f : Cfg.Func} {l : IR.Label} {blk : Cfg.Block} (h : (l, blk) ∈ f.blocks)
    {i : Cfg.Inst} (hi : i ∈ blk.body) {p : Nat × Sty} (hp : p ∈ instTemps i) (hn : wonlyAt p i = false) :
    p ∈ selTemps f :=
  mem_selTemps h (by simp only [blockTemps, List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨i, hi, hp⟩))
    (wonlyB_inst h hi hp hn)

end VerifiedCC.Backend.X64.Select
