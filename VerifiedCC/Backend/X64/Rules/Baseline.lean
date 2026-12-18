/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Scratch

/-!
# The baseline rules and the fixed rules

docs/design/SSA.md 6.2. One baseline rule per table signature (`TSig`):
an expression constructor at its operand and result types, or a
straight-line instruction at its types. Each has no side condition, a
pattern that is its constructor with a hole in every operand position
(so it covers its signature: `baselineFor_covers`), and today's tile as
its code (`Backend/X64/Rules/Code.lean`); their proofs are in
`Proof/Select/Sound.lean` and `Proof/Select/Scratch.lean`.

`baselineFor s` is the rule of signature `s`, by exhaustive matching on
`s`, and `baseline` lists them in the order of `Sigs.table`. The fixed
rules (`fixedFor`, `fixed`) lower calls, the lifetime instructions and the
terminators.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Rules

open VerifiedCC.IR VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx Select

/-! ### Expression rules -/

/-- `.temp x`: its register. -/
def tempRule (t : Sty) : Rule where
  name := "temp"
  pat := .temp t
  side := none
  code := holeCode
  sound := temp_sound t
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := holeCode_temp_ssa t
  flt_ok := fltOk_of_all fun _ _ _ _ => rfl

/-- `.const v`: an immediate. -/
def constRule (w : Bits) (s : Bool) : Rule where
  name := "const"
  pat := .const w s
  side := none
  code := holeCode
  sound := const_sound w s
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := holeCode_const_ssa w s
  flt_ok := fltOk_of_all fun _ _ _ _ => rfl

/-- An integer operator with an ALU operation. -/
def aluRule (w : Bits) (s : Bool) (op : IntBin) (alu : Alu) (h : aluOf op = some alu) : Rule where
  name := "bin"
  pat := .bin w s op .reg .expr
  side := none
  code := aluCode alu w
  sound := alu_sound w s op alu h
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_shaped fun _ _ _ _ h => ⟨by simp [slotsOf, aluCode, sx, Instr.slots, opnd_slots h],
    by simp [symsOf, aluCode, sx, Instr.refSyms, opnd_refSyms h]⟩
  scratch_ssa := aluCode_ssa w s op alu
  flt_ok := fltOk_of_all fun _ _ _ _ => rfl

/-- Division and remainder. -/
def divRule (w : Bits) (s : Bool) (op : IntBin) (h : aluOf op = none) : Rule where
  name := "div"
  pat := .bin w s op .reg .reg
  side := none
  code := divCode s w op
  sound := div_sound w s op h
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := divCode_ssa w s op h
  flt_ok := fltOk_of_all fun _ _ _ _ => rfl

/-- An integer operator: by its ALU operation, if any. -/
def binRule (w : Bits) (s : Bool) (op : IntBin) : Rule :=
  match h : aluOf op with
  | some alu => aluRule w s op alu h
  | none => divRule w s op h

/-- A shift. -/
def shiftRule (w : Bits) (s : Bool) (w' : Bits) (s' : Bool) (op : Shift) : Rule where
  name := "shift"
  pat := .shift w s w' s' op .reg .expr
  side := none
  code := shiftCode (shiftOp s op) w
  sound := shift_sound w s w' s' op
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_shaped fun _ _ _ _ h => ⟨by simp [slotsOf, shiftCode, sx, Instr.slots, opnd_slots h],
    by simp [symsOf, shiftCode, sx, Instr.refSyms, opnd_refSyms h]⟩
  scratch_ssa := shiftCode_ssa w s w' s' op _
  flt_ok := fltOk_of_all fun _ _ _ _ => rfl

/-- Negation and complement. -/
def unRule (w : Bits) (s : Bool) (op : IntUn) : Rule where
  name := "un"
  pat := .un w s op .reg
  side := none
  code := unCode op w
  sound := un_sound w s op
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_none fun _ _ _ _ => by cases op <;> exact ⟨rfl, rfl⟩
  scratch_ssa := unCode_ssa w s op
  flt_ok := fltOk_of_all fun _ _ _ _ => by cases op <;> rfl

/-- A comparison. -/
def cmpRule (w : Bits) (s : Bool) (op : Cmp) : Rule where
  name := "cmp"
  pat := .cmp w s op .reg .expr
  side := none
  code := cmpCode w (cmpCond s op)
  sound := cmp_sound w s op
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_shaped fun _ _ _ _ h => ⟨by simp [slotsOf, cmpCode, sx, Instr.slots, opnd_slots h],
    by simp [symsOf, cmpCode, sx, Instr.refSyms, opnd_refSyms h]⟩
  scratch_ssa := cmpCode_ssa w s op _
  flt_ok := fltOk_of_all fun _ _ _ _ => rfl

/-- Logical negation. -/
def lnotRule (w : Bits) (s : Bool) : Rule where
  name := "lnot"
  pat := .lnot w s .reg
  side := none
  code := lnotCode w
  sound := lnot_sound w s
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := lnotCode_ssa w s
  flt_ok := fltOk_of_all fun _ _ _ _ => rfl

/-- A conversion. -/
def convRule (w : Bits) (s : Bool) (w' : Bits) (s' : Bool) : Rule where
  name := "conv"
  pat := .conv w s w' s' .expr
  side := none
  code := convCode w s w'
  sound := conv_sound w s w' s'
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_shaped fun _ _ _ _ h => by
    simp only [convCode]; split <;> simp [slotsOf, symsOf, sx, Instr.slots, Instr.refSyms, opnd_slots h, opnd_refSyms h]
  scratch_ssa := convCode_ssa w s w' s'
  flt_ok := fltOk_of_all fun _ _ _ _ => by simp only [convCode]; split <;> rfl

/-- A symbol's address. -/
def symRule : Rule where
  name := "sym"
  pat := .sym
  side := none
  code := symCode
  sound := sym_sound
  code_ne_nil := fun h => nomatch h
  refs_ok := symCode_refs
  scratch_ssa := symCode_ssa
  flt_ok := fltOk_of_all fun _ _ _ _ => rfl

/-- A slot's address. -/
def slotRule : Rule where
  name := "slot"
  pat := .slot
  side := none
  code := slotCode
  sound := slot_sound
  code_ne_nil := fun h => nomatch h
  refs_ok := slotCode_refs
  scratch_ssa := slotCode_ssa
  flt_ok := fltOk_of_all fun _ _ _ _ => rfl

/-- The null pointer. -/
def nullRule : Rule where
  name := "null"
  pat := .null
  side := none
  code := nullCode
  sound := null_sound
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := nullCode_ssa
  flt_ok := fltOk_of_all fun _ _ _ _ => rfl

/-! ### Instruction rules -/

def setRule (t : Sty) : Rule where
  name := "set"
  pat := .set t .expr
  side := none
  code := setCode t
  sound := set_sound t
  code_ne_nil := fun _ _ _ _ _ => by simp [setCode]
  refs_ok := refs_shaped fun _ _ _ _ h => ⟨by simp [slotsOf, setCode, sx, Instr.slots, opnd_slots h],
    by simp [symsOf, setCode, sx, Instr.refSyms, opnd_refSyms h]⟩
  scratch_ssa := setCode_ssa t
  flt_ok := fltOk_of_all fun _ _ _ _ => rfl

def loadRule (t : Sty) : Rule where
  name := "load"
  pat := .load t .addr
  side := none
  code := loadCode t
  sound := load_sound t
  code_ne_nil := fun _ _ _ _ _ => by simp [loadCode]
  refs_ok := loadCode_refs t
  scratch_ssa := loadCode_ssa t
  flt_ok := fltOk_of_all fun _ _ _ _ => rfl

def storeRule (t : Sty) : Rule where
  name := "store"
  pat := .store t .addr .expr
  side := none
  code := storeCode t
  sound := store_sound t
  code_ne_nil := fun _ _ _ _ _ => by simp [storeCode]
  refs_ok := storeCode_refs_of t rfl
  scratch_ssa := storeCode_ssa_of t rfl rfl
  flt_ok := fltOk_of_all fun _ _ _ _ => rfl

/-- An initialisation: a store in the compiled image (see `FAct.instr`). -/
def initRule (t : Sty) : Rule where
  name := "init"
  pat := .init t .addr .expr
  side := none
  code := storeCode t
  sound := init_sound t
  code_ne_nil := fun _ _ _ _ _ => by simp [storeCode]
  refs_ok := storeCode_refs_of t rfl
  scratch_ssa := storeCode_ssa_of t rfl rfl
  flt_ok := fltOk_of_all fun _ _ _ _ => rfl

def ptrAddRule : Rule where
  name := "ptrAdd"
  pat := .ptrAdd .reg .reg
  side := none
  code := ptrAddCode
  sound := ptrAdd_sound
  code_ne_nil := fun _ _ _ _ _ => by simp [ptrAddCode]
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := ptrAddCode_ssa
  flt_ok := fltOk_of_all fun _ _ _ _ => rfl

def ptrCmpRule (op : Cmp) : Rule where
  name := "ptrCmp"
  pat := .ptrCmp op .reg .expr
  side := none
  code := ptrCmpCode op
  sound := ptrCmp_sound op
  code_ne_nil := fun _ _ _ _ _ => by simp [ptrCmpCode]
  refs_ok := refs_shaped fun _ _ _ _ h => ⟨by simp [slotsOf, ptrCmpCode, sx, Instr.slots, opnd_slots h],
    by simp [symsOf, ptrCmpCode, sx, Instr.refSyms, opnd_refSyms h]⟩
  scratch_ssa := ptrCmpCode_ssa op
  flt_ok := fltOk_of_all fun _ _ _ _ => rfl

def ptrDiffRule : Rule where
  name := "ptrDiff"
  pat := .ptrDiff .reg .reg
  side := none
  code := ptrDiffCode
  sound := ptrDiff_sound
  code_ne_nil := fun _ _ _ _ _ => by simp [ptrDiffCode]
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := ptrDiffCode_ssa
  flt_ok := fltOk_of_all fun _ _ _ _ => rfl

def ptrToIntRule (w : Bits) (s : Bool) : Rule where
  name := "ptrToInt"
  pat := .ptrToInt w s .expr
  side := none
  code := ptrToIntCode w
  sound := ptrToInt_sound w s
  code_ne_nil := fun _ _ _ _ _ => by simp [ptrToIntCode]
  refs_ok := refs_shaped fun _ _ _ _ h => ⟨by simp [slotsOf, ptrToIntCode, sx, Instr.slots, opnd_slots h],
    by simp [symsOf, ptrToIntCode, sx, Instr.refSyms, opnd_refSyms h]⟩
  scratch_ssa := ptrToIntCode_ssa w s
  flt_ok := fltOk_of_all fun _ _ _ _ => rfl

def intToPtrRule (w : Bits) (s : Bool) : Rule where
  name := "intToPtr"
  pat := .intToPtr w s .expr
  side := none
  code := intToPtrCode w s
  sound := intToPtr_sound w s
  code_ne_nil := fun _ _ _ _ _ => by simp [intToPtrCode]
  refs_ok := refs_shaped fun _ _ _ _ h => by
    simp only [slotsOf, symsOf, intToPtrCode, intToPtrInstr]
    constructor <;> split <;> simp [Instr.slots, Instr.refSyms, opnd_slots h, opnd_refSyms h]
  scratch_ssa := intToPtrCode_ssa w s
  flt_ok := fltOk_of_all fun _ _ _ _ => by simp only [intToPtrCode, intToPtrInstr]; split <;> rfl

def ptrTruthRule : Rule where
  name := "ptrTruth"
  pat := .ptrTruth .reg
  side := none
  code := ptrTruthCode
  sound := ptrTruth_sound
  code_ne_nil := fun _ _ _ _ _ => by simp [ptrTruthCode]
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := ptrTruthCode_ssa
  flt_ok := fltOk_of_all fun _ _ _ _ => rfl

theorem copyPieces_refs (w : Bits) (rd rs : VReg) :
    ∀ o j q, slotsOf (copyPieces w rd rs o j q) = [] ∧ symsOf (copyPieces w rd rs o j q) = []
  | _, _, 0 => ⟨rfl, rfl⟩
  | o, j, q + 1 => by
    obtain ⟨h1, h2⟩ := copyPieces_refs w rd rs (o + w.bytes) (j + 1) q
    simp only [slotsOf, symsOf] at h1 h2 ⊢
    simp only [copyPieces, List.flatMap_cons, h1, h2]
    exact ⟨rfl, rfl⟩

theorem copyPieces_noFlt (w : Bits) (rd rs : VReg) :
    ∀ o j q, ((copyPieces w rd rs o j q).all fun c => !c.val.isFlt) = true
  | _, _, 0 => rfl
  | o, j, q + 1 => by
    simp only [copyPieces, List.all_cons, copyPieces_noFlt w rd rs (o + w.bytes) (j + 1) q]
    rfl

theorem copyCode_fltOk : FltOk (.copy .reg .reg) copyCode :=
  fltOk_of_all fun m os _ k => by
    simp only [copyCode, copyTile]
    split
    · rfl
    · simp only [List.all_append, copyPieces_noFlt, Bool.and_self]

def copyRule : Rule where
  name := "copy"
  pat := .copy .reg .reg
  side := none
  code := copyCode
  sound := copy_sound
  code_ne_nil := fun _ _ _ _ _ => copyTile_ne_nil _ _ _ _
  refs_ok := refs_none fun m os _ k => by
    simp only [copyCode, copyTile]
    split
    · exact ⟨rfl, rfl⟩
    · have h1 := copyPieces_refs .b64 (os.reg 0) (os.reg 1) 0 k (m.nat 0 / 8)
      have h2 := copyPieces_refs .b8 (os.reg 0) (os.reg 1) (8 * (m.nat 0 / 8)) (k + m.nat 0 / 8) (m.nat 0 % 8)
      simp only [slotsOf, symsOf, List.flatMap_append] at h1 h2 ⊢
      exact ⟨by rw [h1.1, h2.1]; rfl, by rw [h1.2, h2.2]; rfl⟩
  scratch_ssa := copyCode_ssa
  flt_ok := copyCode_fltOk

/-! ### Floating point (docs/design/FLOATS.md, section 9) -/

/-- A floating constant: its bits as an immediate. -/
def fconstRule (f : C.FFmt) : Rule where
  name := "fconst"
  pat := .fconst f
  side := none
  code := fconstCode
  sound := fconst_sound f
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := fconstCode_ssa f
  flt_ok := fltOk_of_flt rfl

def fnegRule (f : C.FFmt) : Rule where
  name := "fneg"
  pat := .fneg f .reg
  side := none
  code := fnegCode f
  sound := fneg_sound f
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := fnegCode_ssa f
  flt_ok := fltOk_of_flt rfl

def fcmpRule (f : C.FFmt) (op : Cmp) : Rule where
  name := "fcmp"
  pat := .fcmp f op .reg .reg
  side := none
  code := fcmpCode f op
  sound := fcmp_sound f op
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := fcmpCode_ssa f op
  flt_ok := fltOk_of_flt rfl

def ftruthRule (f : C.FFmt) : Rule where
  name := "ftruth"
  pat := .ftruth f .reg
  side := none
  code := ftruthCode f
  sound := ftruth_sound f
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := ftruthCode_ssa f
  flt_ok := fltOk_of_flt rfl

def itofRule (w : Bits) (s : Bool) (f : C.FFmt) : Rule where
  name := "itof"
  pat := .itof w s f .reg
  side := none
  code := itofCode w s f
  sound := itof_sound w s f
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := itofCode_ssa w s f
  flt_ok := fltOk_of_flt rfl

/-- A floating value to an integer type other than `_Bool` (that one is
the truth value, `ftruthRule`): undefined when the truncated value
is out of the type's range, or for a NaN or an infinity (C17 6.3.1.4p1,
4p2), where the source is undefined too (`ftoi_sound`). -/
def ftoiRule (f : C.FFmt) (w : Bits) (s : Bool) : Rule where
  name := "ftoi"
  pat := .ftoi f w s .reg
  side := none
  code := ftoiCode f w s
  sound := ftoi_sound f w s
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := ftoiCode_ssa f w s
  flt_ok := fltOk_of_flt rfl

def farithRule (f : C.FFmt) (op : FBin) : Rule where
  name := "farith"
  pat := .farith f op .reg .reg
  side := none
  code := farithCode f op
  sound := farith_sound f op
  code_ne_nil := fun _ _ _ _ _ => by simp [farithCode]
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := farithCode_ssa f op
  flt_ok := fltOk_of_flt rfl

def fconvRule (f f' : C.FFmt) : Rule where
  name := "fconv"
  pat := .fconv f f' .reg
  side := none
  code := fconvCode f f'
  sound := fconv_sound f f'
  code_ne_nil := fun _ _ _ _ _ => by simp [fconvCode]
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := fconvCode_ssa f f'
  flt_ok := fltOk_of_flt rfl

/-! ### The table -/

/-- The baseline rule of a table signature. -/
def baselineFor : TSig → Rule
  | .temp t => tempRule t
  | .const w s => constRule w s
  | .bin w s op => binRule w s op
  | .shift w s w' s' op => shiftRule w s w' s' op
  | .un w s op => unRule w s op
  | .cmp w s op => cmpRule w s op
  | .lnot w s => lnotRule w s
  | .conv w s w' s' => convRule w s w' s'
  | .sym => symRule
  | .slot => slotRule
  | .null => nullRule
  | .set t => setRule t
  | .load t => loadRule t
  | .store t => storeRule t
  | .init t => initRule t
  | .ptrAdd => ptrAddRule
  | .ptrCmp op => ptrCmpRule op
  | .ptrDiff => ptrDiffRule
  | .ptrToInt w s => ptrToIntRule w s
  | .intToPtr w s => intToPtrRule w s
  | .ptrTruth => ptrTruthRule
  | .copy => copyRule
  | .fconst f => fconstRule f
  | .fneg f => fnegRule f
  | .fcmp f op => fcmpRule f op
  | .ftruth f => ftruthRule f
  | .itof w s f => itofRule w s f
  | .ftoi f w s => ftoiRule f w s
  | .farith f op => farithRule f op
  | .fconv f f' => fconvRule f f'

/-- The baseline rules, in the order of `Sigs.table`. -/
def baseline : List Rule := Sigs.table.map baselineFor

theorem baselineFor_mem {s : TSig} (h : s ∈ Sigs.table) : baselineFor s ∈ baseline := List.mem_map_of_mem h

/-- A baseline rule has no side condition. -/
theorem baselineFor_side (s : TSig) : (baselineFor s).side = none := by
  cases s <;> try rfl
  case bin w s op => simp only [baselineFor, binRule]; split <;> rfl

/-- A baseline rule covers its signature: it matches every node of it. -/
theorem baselineFor_covers (s : TSig) : (baselineFor s).pat.covers s = true := by
  cases s with
  | bin w s op =>
    simp only [baselineFor, binRule]
    split <;> simp [aluRule, divRule, Pat.covers, Pat.anyAt]
  | _ => simp [baselineFor, tempRule, constRule, shiftRule, unRule, cmpRule, lnotRule, convRule, symRule, slotRule,
      nullRule, setRule, loadRule, storeRule, initRule, ptrAddRule, ptrCmpRule, ptrDiffRule, ptrToIntRule,
      intToPtrRule, ptrTruthRule, copyRule, fconstRule, fnegRule, fcmpRule, ftruthRule, itofRule, ftoiRule,
      farithRule, fconvRule, Pat.covers, Pat.anyAt]

/-! ### Fixed rules -/

/-- A direct call: the arguments into registers, then `call`. -/
def callDirectRule (r : Option Sty) : FixedRule (.callDirect r) where
  name := "call"
  lower := fun T (dst, f, args) k =>
    let (ia, rs, k₁) := selArgs T args k
    (ia ++ [.call f rs (selDst r dst)], k₁)

/-- An indirect call: the callee pointer into a register, then the
arguments, then `callInd`. -/
def callIndRule (r : Option Sty) : FixedRule (.callInd r) where
  name := "callInd"
  lower := fun T (dst, p, args) k =>
    let (ip, rp, k₁) := toReg (T _ p k)
    let (ia, rs, k₂) := selArgs T args k₁
    (ip ++ ia ++ [.callInd rp rs (selDst r dst)], k₂)

/-- Slot lifetimes have no code. -/
def allocRule : FixedRule .alloc := { name := "alloc", lower := fun _ _ k => ([], k) }

def freeRule : FixedRule .free := { name := "free", lower := fun _ _ k => ([], k) }

/-- A jump: its arguments into registers first. -/
def jumpRule : FixedRule .jump where
  name := "jump"
  lower := fun T e k =>
    let (is, e', k₁) := selEdge T e k
    ((is, .jmp e'), k₁)

/-- A branch on an integer: the condition into a register, then each
edge's arguments, then `br ne` against 0. -/
def branchRule (w : Bits) (s : Bool) : FixedRule (.branch w s) where
  name := "branch"
  lower := fun T (c, t, f) k =>
    let (ic, rc, k₁) := toReg (T _ c k)
    let (it, et, k₂) := selEdge T t k₁
    let (iF, ef, k₃) := selEdge T f k₂
    ((ic ++ it ++ iF, .br w .ne rc (.imm 0) et ef), k₃)

def retNoneRule : FixedRule (.ret none) := { name := "ret", lower := fun _ _ k => (([], .ret none), k) }

/-- A return of a value: the value into a register. -/
def retRule (t : Sty) : FixedRule (.ret (some t)) where
  name := "ret"
  lower := fun T e k =>
    let (is, r, k₁) := toReg (T t e k)
    ((is, .ret (some (Mx.width t, r))), k₁)

def trapRule : FixedRule .trap := { name := "trap", lower := fun _ _ k => (([], .trap), k) }

/-- The fixed rule of a signature. -/
def fixedFor : (s : FSig) → FixedRule s
  | .callDirect r => callDirectRule r
  | .callInd r => callIndRule r
  | .alloc => allocRule
  | .free => freeRule
  | .jump => jumpRule
  | .branch w s => branchRule w s
  | .ret none => retNoneRule
  | .ret (some t) => retRule t
  | .trap => trapRule

/-- The fixed rules, in the order of `Sigs.fixed`. -/
def fixed : List AFixed := Sigs.fixed.map fun s => ⟨s, fixedFor s⟩

theorem fixedFor_mem {s : FSig} (h : s ∈ Sigs.fixed) : (⟨s, fixedFor s⟩ : AFixed) ∈ fixed :=
  List.mem_map_of_mem (f := fun s => (⟨s, fixedFor s⟩ : AFixed)) h

theorem fixedFor_covers (s : FSig) : AFixed.covers ⟨s, fixedFor s⟩ s = true := by
  simp [AFixed.covers]

end VerifiedCC.Backend.X64.Rules
