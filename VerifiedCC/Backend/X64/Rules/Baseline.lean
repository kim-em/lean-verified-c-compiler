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
rules (`fixedFor`, `fixed`) lower calls, the lifetime instructions, the
terminators, the volatile accesses, the varargs builtins and the
bit-field accesses.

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

def loadRule (t : Sty) : Rule where
  name := "load"
  pat := .load t .addr
  side := none
  code := loadCode t
  sound := load_sound t
  code_ne_nil := fun _ _ _ _ _ => by simp [loadCode]
  refs_ok := loadCode_refs t
  scratch_ssa := loadCode_ssa t

def storeRule (t : Sty) : Rule where
  name := "store"
  pat := .store t .addr .expr
  side := none
  code := storeCode t
  sound := store_sound t
  code_ne_nil := fun _ _ _ _ _ => by simp [storeCode]
  refs_ok := storeCode_refs_of t rfl
  scratch_ssa := storeCode_ssa_of t rfl rfl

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

def ptrAddRule : Rule where
  name := "ptrAdd"
  pat := .ptrAdd .reg .reg
  side := none
  code := ptrAddCode
  sound := ptrAdd_sound
  code_ne_nil := fun _ _ _ _ _ => by simp [ptrAddCode]
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := ptrAddCode_ssa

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

def ptrDiffRule : Rule where
  name := "ptrDiff"
  pat := .ptrDiff .reg .reg
  side := none
  code := ptrDiffCode
  sound := ptrDiff_sound
  code_ne_nil := fun _ _ _ _ _ => by simp [ptrDiffCode]
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := ptrDiffCode_ssa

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

def ptrTruthRule : Rule where
  name := "ptrTruth"
  pat := .ptrTruth .reg
  side := none
  code := ptrTruthCode
  sound := ptrTruth_sound
  code_ne_nil := fun _ _ _ _ _ => by simp [ptrTruthCode]
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := ptrTruthCode_ssa

theorem copyPieces_refs (w : Bits) (rd rs : VReg) :
    ∀ o j q, slotsOf (copyPieces w rd rs o j q) = [] ∧ symsOf (copyPieces w rd rs o j q) = []
  | _, _, 0 => ⟨rfl, rfl⟩
  | o, j, q + 1 => by
    obtain ⟨h1, h2⟩ := copyPieces_refs w rd rs (o + w.bytes) (j + 1) q
    simp only [slotsOf, symsOf] at h1 h2 ⊢
    simp only [copyPieces, List.flatMap_cons, h1, h2]
    exact ⟨rfl, rfl⟩

def copyRule : Rule where
  name := "copy"
  pat := .copy .reg .reg
  side := none
  code := copyCode
  sound := copy_sound
  code_ne_nil := fun _ _ _ _ _ h => copyTile_ne_nil _ _ _ _ (List.append_eq_nil_iff.1 h).1
  refs_ok := refs_none fun m os _ k => by
    have hz : slotsOf (zeroTile (os.reg 0) (m.nats 1)) = [] ∧ symsOf (zeroTile (os.reg 0) (m.nats 1)) = [] := by
      simp only [slotsOf, symsOf, zeroTile, List.flatMap_map, sx]
      exact ⟨List.flatMap_eq_nil_iff.2 fun _ _ => rfl, List.flatMap_eq_nil_iff.2 fun _ _ => rfl⟩
    simp only [copyCode, copyTile]
    split
    · simp only [slotsOf, symsOf, List.flatMap_append] at hz ⊢
      exact ⟨by rw [hz.1]; rfl, by rw [hz.2]; rfl⟩
    · have h1 := copyPieces_refs .b64 (os.reg 0) (os.reg 1) 0 k (m.nat 0 / 8)
      have h2 := copyPieces_refs .b8 (os.reg 0) (os.reg 1) (8 * (m.nat 0 / 8)) (k + m.nat 0 / 8) (m.nat 0 % 8)
      simp only [slotsOf, symsOf, List.flatMap_append] at h1 h2 hz ⊢
      exact ⟨by rw [h1.1, h2.1, hz.1]; rfl, by rw [h1.2, h2.2, hz.2]; rfl⟩
  scratch_ssa := copyCode_ssa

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

def fnegRule (f : C.FFmt) : Rule where
  name := "fneg"
  pat := .fneg f .reg
  side := none
  code := fnegCode f
  sound := fneg_sound f
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := fnegCode_ssa f

def fcmpRule (f : C.FFmt) (op : Cmp) : Rule where
  name := "fcmp"
  pat := .fcmp f op .reg .reg
  side := none
  code := fcmpCode f op
  sound := fcmp_sound f op
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := fcmpCode_ssa f op

def ftruthRule (f : C.FFmt) : Rule where
  name := "ftruth"
  pat := .ftruth f .reg
  side := none
  code := ftruthCode f
  sound := ftruth_sound f
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := ftruthCode_ssa f

def itofRule (w : Bits) (s : Bool) (f : C.FFmt) : Rule where
  name := "itof"
  pat := .itof w s f .reg
  side := none
  code := itofCode w s f
  sound := itof_sound w s f
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := itofCode_ssa w s f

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

def farithRule (f : C.FFmt) (op : FBin) : Rule where
  name := "farith"
  pat := .farith f op .reg .reg
  side := none
  code := farithCode f op
  sound := farith_sound f op
  code_ne_nil := fun _ _ _ _ _ => by simp [farithCode]
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := farithCode_ssa f op

def fconvRule (f f' : C.FFmt) : Rule where
  name := "fconv"
  pat := .fconv f f' .reg
  side := none
  code := fconvCode f f'
  sound := fconv_sound f f'
  code_ne_nil := fun _ _ _ _ _ => by simp [fconvCode]
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := fconvCode_ssa f f'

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

/-- A volatile load (volatile part (c)): its address (`selAddr`, as
`load`'s `?a` hole is tiled), then one `vload` of the type's width into
the destination's register. A table rule's code (`Rule.code`, of
`Mx.Straight`) cannot contain a volatile access, so no tile fuses it
into another instruction's memory operand, merges it with another access
or drops it. -/
def vloadRule (t : Sty) : FixedRule (.vload t) where
  name := "vload"
  lower := fun T (x, p) k =>
    let (ia, a, k₁) := selAddr T p k
    (ia ++ [.vload (Mx.width t) (tempReg x) a], k₁)

/-- A volatile store: its address and its value (as `store`'s `?a` and
`?e` holes are tiled), then one `vstore` of the type's width. -/
def vstoreRule (t : Sty) : FixedRule (.vstore t) where
  name := "vstore"
  lower := fun T (p, v) k =>
    let (ia, a, k₁) := selAddr T p k
    let (iv, o, k₂) := T t v k₁
    (ia ++ iv ++ [.vstore (Mx.width t) a o], k₂)

/-- The code of `va_start` (psABI §3.5.7) for the `va_list` object at
`a`, in a variadic function with offsets `gp` and `fp` and `o` bytes of
named parameters on the stack (`Cfg.Func.va`), with scratch registers
`k` and `k + 1`: `gp_offset` and `fp_offset` as 32-bit immediates at
`a` and `a + 4`, then `overflow_arg_area`, the incoming argument area
`o` bytes up, at `a + 8`, and `reg_save_area` at `a + 16`, each address
formed by a `lea` first. These are the bytes of `Cfg.fvaListBytes`, in
order (`Select.vaStart_flat`). -/
def vaStartCode (a : Mx.Addr) (gp fp o k : Nat) : List Mx.Instr :=
  [.store .b32 a (.imm (BitVec.ofNat 64 gp)),
   .store .b32 { a with disp := a.disp + 4 } (.imm (BitVec.ofNat 64 fp)),
   .lea (tmpReg k) { base := .inArgs, disp := o },
   .store .b64 { a with disp := a.disp + 8 } (.reg (tmpReg k)),
   .lea (tmpReg (k + 1)) { base := .regSave },
   .store .b64 { a with disp := a.disp + 16 } (.reg (tmpReg (k + 1)))]

/-- `va_start` (varargs-defs PR 1b-ii), given the function's variadic
offsets: its pointer as an address (`selAddr`, as `store`'s `?a` hole is
tiled), then `vaStartCode`. In a function that is not variadic (no
offsets) the flat `va_start` is undefined, and it has no code. -/
def vaStartRule : FixedRule .vaStart where
  name := "vaStart"
  lower := fun T (p, va) k =>
    match va with
    | some (gp, fp, o) =>
      let (ia, a, k₁) := selAddr T p k
      (ia ++ vaStartCode a gp fp o k₁, k₁ + 2)
    | none => ([], k)

/-- `va_end` has no code: the flat `va_end` changes nothing. -/
def vaEndRule : FixedRule .vaEnd := { name := "vaEnd", lower := fun _ _ k => ([], k) }

/-- The code of `va_copy` from the `va_list` object at `s` to the one at
`d`, with scratch registers `k` to `k + 2`: its three eightbytes loaded
in order, then stored in order, so that every byte stored is a byte the
source held before the copy, whatever the two objects share. These are
the flat `va_copy`'s 24 bytes, read whole and then written
(`Select.vaCopy_flat`). -/
def vaCopyCode (d s : Mx.Addr) (k : Nat) : List Mx.Instr :=
  [.mov .b64 (tmpReg k) (.mem s),
   .mov .b64 (tmpReg (k + 1)) (.mem { s with disp := s.disp + 8 }),
   .mov .b64 (tmpReg (k + 2)) (.mem { s with disp := s.disp + 16 }),
   .store .b64 d (.reg (tmpReg k)),
   .store .b64 { d with disp := d.disp + 8 } (.reg (tmpReg (k + 1))),
   .store .b64 { d with disp := d.disp + 16 } (.reg (tmpReg (k + 2)))]

/-- `va_copy` (varargs-defs PR 3): the destination's pointer as an
address, then the source's (`selAddr`, as `copy`'s operands are tiled in
order), then `vaCopyCode`. -/
def vaCopyRule : FixedRule .vaCopy where
  name := "vaCopy"
  lower := fun T (d, s) k =>
    let (cd, ad, k₁) := selAddr T d k
    let (cs, as, k₂) := selAddr T s k₁
    (cd ++ cs ++ vaCopyCode ad as k₂, k₂ + 3)

/-- The code of `va_arg` (psABI §3.5.7, one eightbyte) of type `t` for
the `va_list` object at `a`, into register `d`, with scratch registers
`k` to `k + 14`, each written once: branch-free, as `Cfg.fvaArgStep`
spells the step. `sse` (a floating `t`) picks the offset member
(`fp_offset` at 4, else `gp_offset` at 0), its limit (`176 - 16`, else
`48 - 8`) and its step (16, else 8).

* Load the offset `g` (32 bits, zero-extended), `overflow_arg_area` `o`
  and `reg_save_area` `r`.
* `c := g ≤ lim` (0 or 1, unsigned), and the mask `mk := -c`.
* The source `s := ((r + g - o) & mk) + o`: `r + g` in a register,
  else `o`; load the argument from it at `t`'s width into `v`.
* Store the offset `g + (c << sh)` (32 bits), then
  `o + ((c ^ 1) << 3)` (64 bits): each field moved past the argument or
  rewritten with its own value, the flat step's two stores in order.
* Copy `v` to `d` last, so that a destination register the address
  reads is written only after both stores (`Select.vaArg_flat`). -/
def vaArgCode (t : Sty) (d : Mx.VReg) (a : Mx.Addr) (k : Nat) : List Mx.Instr :=
  let sse := t.isFlt
  let offA : Mx.Addr := { a with disp := a.disp + (if sse then 4 else 0) }
  let lim : BitVec 64 := if sse then 160 else 40
  let sh : BitVec 64 := if sse then 4 else 3
  [.mov .b32 (tmpReg k) (.mem offA),
   .mov .b64 (tmpReg (k + 1)) (.mem { a with disp := a.disp + 8 }),
   .mov .b64 (tmpReg (k + 2)) (.mem { a with disp := a.disp + 16 }),
   .setcc .b64 .be (tmpReg (k + 3)) (tmpReg k) (.imm lim),
   .neg .b64 (tmpReg (k + 4)) (tmpReg (k + 3)),
   .alu .add .b64 (tmpReg (k + 5)) (tmpReg (k + 2)) (.reg (tmpReg k)),
   .alu .sub .b64 (tmpReg (k + 6)) (tmpReg (k + 5)) (.reg (tmpReg (k + 1))),
   .alu .and .b64 (tmpReg (k + 7)) (tmpReg (k + 6)) (.reg (tmpReg (k + 4))),
   .alu .add .b64 (tmpReg (k + 8)) (tmpReg (k + 7)) (.reg (tmpReg (k + 1))),
   .mov (Mx.width t) (tmpReg (k + 9)) (.mem { base := .reg (tmpReg (k + 8)) }),
   .shift .shl .b64 (tmpReg (k + 10)) (tmpReg (k + 3)) (.imm sh),
   .alu .add .b32 (tmpReg (k + 11)) (tmpReg k) (.reg (tmpReg (k + 10))),
   .store .b32 offA (.reg (tmpReg (k + 11))),
   .alu .xor .b64 (tmpReg (k + 12)) (tmpReg (k + 3)) (.imm 1),
   .shift .shl .b64 (tmpReg (k + 13)) (tmpReg (k + 12)) (.imm 3),
   .alu .add .b64 (tmpReg (k + 14)) (tmpReg (k + 1)) (.reg (tmpReg (k + 13))),
   .store .b64 { a with disp := a.disp + 8 } (.reg (tmpReg (k + 14))),
   .mov (Mx.width t) d (.reg (tmpReg (k + 9)))]

/-- `va_arg` (varargs-defs PR 2-ii): its pointer as an address
(`selAddr`, as `load`'s `?a` hole is tiled), then `vaArgCode` into the
destination's register. -/
def vaArgRule (t : Sty) : FixedRule (.vaArg t) where
  name := "vaArg"
  lower := fun T (x, p) k =>
    let (ia, a, k₁) := selAddr T p k
    (ia ++ vaArgCode t (tempReg x) a k₁, k₁ + 15)

/-! ### Bit-field accesses (BF-2, docs/design/BITFIELDS.md) -/

/-- The bytes `0` to `j - 1` from `a`, the highest first, combined into
one register: from the value of the bytes above them in `tmpReg k`,
each step loads byte `i` (zero-extended), shifts the value left by 8
and adds the byte, writing the scratch registers `k + 1` to `k + 3j`,
each once; the value of all of them is in `tmpReg (k + 3 * j)`. -/
def bfGather (a : Mx.Addr) : Nat → Nat → List Mx.Instr
  | 0, _ => []
  | j + 1, k =>
    [.mov .b8 (tmpReg (k + 1)) (.mem { a with disp := a.disp + (j : Int) }),
     .shift .shl .b64 (tmpReg (k + 2)) (tmpReg k) (.imm 8),
     .alu .add .b64 (tmpReg (k + 3)) (tmpReg (k + 2)) (.reg (tmpReg (k + 1)))] ++ bfGather a j (k + 3)

/-- The value of the `n` bytes from `a` (little-endian), in
`tmpReg (k + 3 * n)`: scratch `k` starts at 0, then `bfGather`. -/
def bfReadCode (a : Mx.Addr) (n k : Nat) : List Mx.Instr :=
  .mov .b64 (tmpReg k) (.imm 0) :: bfGather a n k

/-- The bytes `0` to `n - 1` of `src`, stored one at a time from `a`:
byte `i` shifted down into scratch `k + i`, then stored. -/
def bfScatter (a : Mx.Addr) (src : Mx.VReg) (k : Nat) : Nat → List Mx.Instr
  | 0 => []
  | n + 1 => bfScatter a src k n ++
    [.shift .shr .b64 (tmpReg (k + n)) src (.imm (BitVec.ofNat 64 (8 * n))),
     .store .b8 { a with disp := a.disp + (n : Int) } (.reg (tmpReg (k + n)))]

/-- The scratch registers of a bit-field load's code over `n` bytes. -/
def bfLoadScratch (n : Nat) : Nat := 3 * n + 3

/-- The scratch registers of a bit-field store's code over `n` bytes. -/
def bfStoreScratch (n : Nat) : Nat := 4 * n + 7

/-- The code of a load of the bit-field `bf` whose bytes start at `a`,
into register `d`, with scratch registers from `k`: the bytes that hold
it read one at a time (`bfReadCode`), exactly the flat load's, then the
field's bits shifted down to bit 0, up to bit 63, and down to bit 0
again, arithmetically for a signed field (its sign extended) and
logically for an unsigned one, into `d` last. The shifts are below 64
for a layout selection lowers (`BfSel`). -/
def bfLoadCode (bf : LeanCFrontend.Ast.BitFieldLayout) (d : Mx.VReg) (a : Mx.Addr) (k : Nat) : List Mx.Instr :=
  let n := C.bfCoverLen bf
  let g := k + 3 * n
  bfReadCode a n k ++
    [.shift .shr .b64 (tmpReg (g + 1)) (tmpReg g) (.imm (BitVec.ofNat 64 (C.bfShift bf))),
     .shift .shl .b64 (tmpReg (g + 2)) (tmpReg (g + 1)) (.imm (BitVec.ofNat 64 (64 - bf.width))),
     .shift (if bf.signed then .sar else .shr) .b64 d (tmpReg (g + 2)) (.imm (BitVec.ofNat 64 (64 - bf.width)))]

/-- The code of a store of the value of operand `o` (width `w`,
signedness `s`) to the bit-field `bf` whose bytes start at `a`, with
scratch registers from `k`: every byte that holds the field read, as the
flat store reads them (`bfReadCode`); the field's bits cleared (`u -
(u & mask)`); the value extended to 64 bits by its signedness, its low
`width` bits moved to the field's position (shifted up to bit 63, then
down), and added; then the bytes stored one at a time
(`bfScatter`), after every read. -/
def bfStoreCode (bf : LeanCFrontend.Ast.BitFieldLayout) (w : Bits) (s : Bool) (o : Mx.Opnd) (a : Mx.Addr)
    (k : Nat) : List Mx.Instr :=
  let n := C.bfCoverLen bf
  let g := k + 3 * n
  bfReadCode a n k ++
    [.alu .and .b64 (tmpReg (g + 1)) (tmpReg g)
        (.imm (BitVec.ofNat 64 ((2 ^ bf.width - 1) * 2 ^ C.bfShift bf))),
     .alu .sub .b64 (tmpReg (g + 2)) (tmpReg g) (.reg (tmpReg (g + 1))),
     .movx (if s then .sign else .zero) w (tmpReg (g + 3)) o,
     .shift .shl .b64 (tmpReg (g + 4)) (tmpReg (g + 3)) (.imm (BitVec.ofNat 64 (64 - bf.width))),
     .shift .shr .b64 (tmpReg (g + 5)) (tmpReg (g + 4))
        (.imm (BitVec.ofNat 64 (64 - bf.width - C.bfShift bf))),
     .alu .add .b64 (tmpReg (g + 6)) (tmpReg (g + 2)) (.reg (tmpReg (g + 5)))] ++
    bfScatter a (tmpReg (g + 6)) (g + 7) n

/-- A bit-field load (BF-2): its pointer as an address (`selAddr`, as
`load`'s `?a` hole is tiled), moved up to the bytes that hold the field,
then `bfLoadCode` into the destination's register. -/
def bfLoadRule (w : Bits) (s : Bool) : FixedRule (.bfload w s) where
  name := "bfload"
  lower := fun T (x, p, bf) k =>
    let (ia, a, k₁) := selAddr T p k
    (ia ++ bfLoadCode bf (tempReg x) { a with disp := a.disp + (C.bfCoverOff bf : Int) } k₁,
      k₁ + bfLoadScratch (C.bfCoverLen bf))

/-- A bit-field store (BF-2): its pointer as an address and its value as
an operand (as `store`'s `?a` and `?e` holes are tiled), then
`bfStoreCode` at the bytes that hold the field. An initialisation
(`init`) has the same code, as the flat semantics has the same step. -/
def bfStoreRule (w : Bits) (s : Bool) : FixedRule (.bfstore w s) where
  name := "bfstore"
  lower := fun T (p, v, bf) k =>
    let (ia, a, k₁) := selAddr T p k
    let (iv, o, k₂) := T (.int w s) v k₁
    (ia ++ iv ++ bfStoreCode bf w s o { a with disp := a.disp + (C.bfCoverOff bf : Int) } k₂,
      k₂ + bfStoreScratch (C.bfCoverLen bf))

/-- An atomic load (docs/design/ATOMICS.md, PR A4): its address
(`selAddr`, as `vload`'s), then one `aload` of the type's width into the
destination's register (`mov`'s sequence when emitted). -/
def aloadRule (t : Sty) : FixedRule (.aload t) where
  name := "aload"
  lower := fun T (x, p) k =>
    let (ia, a, k₁) := selAddr T p k
    (ia ++ [.aload (Mx.width t) (tempReg x) a], k₁)

/-- An atomic store: its address, its value in a register (a `?r` hole's
`toReg`), then one `astore` of the type's width, which keeps the order
for emission (`mov` for relaxed and release, `xchg` for every other
order; of C17's store orders, 7.17.7.1p2, that is `seq_cst`). -/
def astoreRule (t : Sty) : FixedRule (.astore t) where
  name := "astore"
  lower := fun T (p, v, o) k =>
    let (ia, a, k₁) := selAddr T p k
    let (iv, r, k₂) := toReg (T t v k₁)
    (ia ++ iv ++ [.astore (Mx.width t) o a r], k₂)

/-- The read-modify-writes that have a direct locked instruction
producing the old value (docs/design/ATOMICS.md, section 4): an exchange
(`axchg`), and an add or sub (`axadd`), whose old value goes to the
destination whether or not it is used. A bitwise one (`and`, `or`,
`xor`) has no such locked instruction: it is selected as `alock`, which
writes no destination, where its destination is write-only
(`Select.wonlyB`: a discarded fetch, PR A4d), and otherwise as the
`cmpxchg` loop `aloop` (PR A7), which `Select.scaleOkB` still refuses
(a volatile hit of the loop is ledger 233's). -/
def armwSel : IR.ARmwOp → Bool
  | .xchg | .add | .sub => true
  | .and | .or | .xor => false

/-- The `Mx` instruction of a bitwise read-modify-write `op`: `alock`,
which writes no register, where the destination is write-only (`wo`),
else the `cmpxchg` loop `aloop`, whose old value goes to `dst`. -/
def bitInstr (wo : Bool) (op : Mx.LockOp) (w : Bits) (dst : Mx.VReg) (a : Mx.Addr) (src : Mx.VReg) : Mx.Instr :=
  if wo then .alock op w a src else .aloop op w dst a src

/-- The `Mx` instruction of a read-modify-write: `axchg` for an
exchange, `axadd` for an add or a sub, into `dst`; for a bitwise
operation `bitInstr`, by whether its destination is write-only (`wo`).
It builds the instruction unconditionally; on the checked path
`ShapeExtra.check` (`Select.scaleOkB`) admits a bitwise one only where
its destination is write-only, so only `alock` is selected from a
checked unit. -/
def armwInstr (w : Bits) (dst : Mx.VReg) (a : Mx.Addr) (src : Mx.VReg) (wo : Bool) : IR.ARmwOp → Mx.Instr
  | .xchg => .axchg w dst a src
  | .sub => .axadd true w dst a src
  | .add => .axadd false w dst a src
  | .and => bitInstr wo .and w dst a src
  | .or => bitInstr wo .or w dst a src
  | .xor => bitInstr wo .xor w dst a src

/-- An atomic read-modify-write: its address and its operand in a
register (as `astoreRule`'s), then its `armwInstr` of the type's width,
into the destination's register (but for a bitwise operation's `alock`,
which writes none), with the write-only bit `wo` that selection gives
(`Select.wonlyB`). -/
def armwRule (t : Sty) : FixedRule (.armw t) where
  name := "armw"
  lower := fun T (op, x, p, v, wo) k =>
    let (ia, a, k₁) := selAddr T p k
    let (iv, r, k₂) := toReg (T t v k₁)
    (ia ++ iv ++ [armwInstr (Mx.width t) (tempReg x) a r wo op], k₂)

/-- A fence's code: `afence` (`mfence`) at `seq_cst`; none at a weaker
order, which x86-TSO's plain loads and stores already give
(docs/design/ATOMICS.md, section 4). -/
def fenceCode : LeanCFrontend.Ast.MemOrder → List Mx.Instr
  | .seqCst => [.afence]
  | .relaxed | .consume | .acquire | .release | .acqRel => []

def afenceRule : FixedRule .afence where
  name := "afence"
  lower := fun _ o k => (fenceCode o, k)

/-- The refusal of milestone 9's dynamic forms (`FSig.dyn`): no code.
`ShapeExtra` refuses every unit with one (`Select.instExtra`), so no
checked unit reaches it. -/
def dynRule : FixedRule .dyn := { name := "dyn (refused)", lower := fun _ _ k => ([], k) }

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
  | .vload t => vloadRule t
  | .vstore t => vstoreRule t
  | .vaStart => vaStartRule
  | .vaEnd => vaEndRule
  | .vaCopy => vaCopyRule
  | .vaArg t => vaArgRule t
  | .bfload w s => bfLoadRule w s
  | .bfstore w s => bfStoreRule w s
  | .aload t => aloadRule t
  | .astore t => astoreRule t
  | .armw t => armwRule t
  | .afence => afenceRule
  | .dyn => dynRule

/-- The fixed rules, in the order of `Sigs.fixed`. -/
def fixed : List AFixed := Sigs.fixed.map fun s => ⟨s, fixedFor s⟩

theorem fixedFor_mem {s : FSig} (h : s ∈ Sigs.fixed) : (⟨s, fixedFor s⟩ : AFixed) ∈ fixed :=
  List.mem_map_of_mem (f := fun s => (⟨s, fixedFor s⟩ : AFixed)) h

theorem fixedFor_covers (s : FSig) : AFixed.covers ⟨s, fixedFor s⟩ s = true := by
  simp [AFixed.covers]

end VerifiedCC.Backend.X64.Rules
