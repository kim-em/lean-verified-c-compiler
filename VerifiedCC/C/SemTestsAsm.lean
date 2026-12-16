/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# Semantics tests of GNU inline assembly

One or more tests per rule of docs/C-SEMANTICS.md, *Inline assembly*
(`Step.asmS`, `Step.asmNext`, `Step.asmEnter`, `Step.asmS0`,
`Step.asmConflictUB`, `Step.asmUB`, `Step.asmS0UB`, `Step.asmRet`,
`Step.asmStoreUB`, `Step.asmStep`, `Step.asmIdle`, `Step.asmBad`,
`AsmViolation`, `Mem.AsmOps`, `Mem.AsmBadOps`, `AsmArgs`, `recordEv`,
`ContractOK`). Like `SemTests.lean`, they import only the definitions;
`SemTestsAsmFrontend.lean` checks the AST the pinned frontend gives.

The memory has three `int` objects: `x` (block 0, at 16, holding 7), `y`
(block 1, at 32, holding 5), both private, and `g` (block 2, at 48),
shared with the environment and exposed.
-/

namespace VerifiedCC.C.SemTestsAsm

open CFrontend CFrontend.Ast

abbrev T : Target := Target.x86_64_linux

def L : Linked := { target := T, units := [] }

def intTy : QualType := .mk (.int .int) {} none
def boolTy : QualType := .mk (.int .bool) {} none
def cintTy : QualType := .mk (.int .int) { const := true } none

/-- An lvalue and an rvalue of type `t` (their nodes do not matter to the
rules: operands are given evaluated). -/
def lv (t : QualType) : Ast.Expr := .mk (.var (.global "x")) t .lvalue default
def rv (t : QualType) : Ast.Expr := .mk (.intConst 0) t .rvalue default

/-- The little-endian bytes of the `int` `v`. -/
def intBytes (v : Nat) : Nat → AByte := fun i => if i < 4 then .int ((BitVec.ofNat 32 v).extractLsb' (8 * i) 8) else .undef

def blkAt (addr : Nat) (contents : Nat → AByte) (shared : Bool := false) (alive : Bool := true)
    (kind : BlockKind := .object true) : Block :=
  { size := 4, align := 4, contents, alive, addr := some addr, exposed := shared, born := 0,
    died := if alive then none else some 0, shared, kind, owner := .unit }

/-- `x` (block 0), `y` (block 1), `g` (block 2, shared). `x` may be dead
or read-only for the undefined cases. -/
def mem (xAlive : Bool := true) (xKind : BlockKind := .object true) : Mem :=
  { blocks := fun b => if b = 0 then some (blkAt 16 (intBytes 7) false xAlive xKind)
      else if b = 1 then some (blkAt 32 (intBytes 5))
      else if b = 2 then some (blkAt 48 (intBytes 0) true) else none,
    next := 3, clock := 1 }

/-- Constraints and operands. -/
def cR : AsmConstraint := { places := [.reg .r] }
def cM : AsmConstraint := { places := [.mem] }
def oR (mode : AsmOutputMode) : AsmOutput := { mode, constraint := cR }
def oM : AsmOutput := { mode := .write, constraint := cM }
def iR : AsmInput := { constraint := cR }
def iM : AsmInput := { constraint := cM }

def mkInfo (outs : Array AsmOutput) (ins : Array AsmInput) (clobbers : Array String := #[]) : AsmInfo :=
  { template := "", volatile := true, outputs := outs, inputs := ins, clobbers }

/-- Two blocks: `asm ("addl %1, %0" : "+r"(x) : "r"(y))`, and the same
with a `"memory"` clobber. -/
def addInfo : AsmInfo := mkInfo #[oR .readWrite] #[iR]
def addMemInfo : AsmInfo := mkInfo #[oR .readWrite] #[iR] #["memory"]

theorem placed {m : Mem} {b : BlockId} {bk : Block} {a : Nat} {pl : BlockId → Nat} (hb : m.blocks b = some bk)
    (ha : bk.addr = some a) (h : m.Consistent pl) : pl b = a :=
  (h.1 b bk hb).2.2.2 a ha

theorem aligned {m : Mem} {b : BlockId} {bk : Block} {a al : Nat} (hb : m.blocks b = some bk) (ha : bk.addr = some a)
    (hal : a % al = 0) : m.Aligned (.blk b 0) al := fun _ hc => by
  simp only [Mem.locOf, placed hb ha hc]; exact hal

theorem exposeInts (m : Mem) : ∀ l : List (BitVec 8), Mem.ExposeFrags m (l.map .int) m
  | [] => .nil
  | _ :: l => .other (fun _ _ h => by cases h) (exposeInts m l)

theorem resolveX : (mem).Resolve (.blk 0 0) 4 4 0 0 := .blk rfl rfl rfl (by decide) (aligned rfl rfl (by decide))
theorem resolveY : (mem).Resolve (.blk 1 0) 4 4 1 0 := .blk rfl rfl rfl (by decide) (aligned rfl rfl (by decide))

theorem bytesX : Mem.getBytes (blkAt 16 (intBytes 7)) 0 (Chunk.int 4 true).size =
    ([7, 0, 0, 0] : List (BitVec 8)).map .int := by decide

theorem loadX : (mem).Load (.int 4 true) 4 (.blk 0 0) 0 0 mem (.int 7) :=
  .mk resolveX rfl (by rw [show (mem).commit (.blk 0 0) true = mem from rfl]; simp only [mem]
                       rw [bytesX]; exact .int (exposeInts _ [7, 0, 0, 0]) rfl)

theorem share_none {info : AsmInfo} {roots : List Val} {m : Mem} (h : asmMemory info = false) :
    AsmShare (asmMemory info) roots m m := h ▸ .none

/-- Reads alone never conflict. -/
theorem nc_reads {fs : List Footprint} (h : ∀ f ∈ fs, ∀ t ∈ f, t.write = false) : NoConflict fs := by
  intro i j f g _ hi hj ⟨x, hx, y, hy, _, hw⟩
  have hf := h f (List.mem_of_getElem? hi) x hx
  have hg := h g (List.mem_of_getElem? hj) y hy
  rcases hw with hw | hw <;> simp_all

theorem nc_single (f : Footprint) : NoConflict [f] := by
  intro i j _ _ hij hi hj
  match i, j, hi, hj with
  | 0, 0, _, _ => exact absurd rfl hij

/-! ### Starting a block: its operands, in any order -/

/-- **Any operand may be evaluated first** (they are unsequenced): the
output `x`, or the input `y`. -/
theorem asm_start_any (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    Step L E log (.stmt (.asm addInfo #[lv intTy] #[rv intTy]) k a stk mem) none
      (.expr (.src (lv intTy)) (.asmOp addInfo #[lv intTy] #[rv intTy] [none, none] 0) k a stk mem) ∧
    Step L E log (.stmt (.asm addInfo #[lv intTy] #[rv intTy]) k a stk mem) none
      (.expr (.src (rv intTy)) (.asmOp addInfo #[lv intTy] #[rv intTy] [none, none] 1) k a stk mem) :=
  ⟨.asmS rfl, .asmS rfl⟩

/-- **The next operand**: once `x` designates its object, `y` is
evaluated, and the evaluation of `x` is kept with its footprint. -/
theorem asm_next (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    Step L E log (.expr (.loc (.blk 0 0) []) (.asmOp addInfo #[lv intTy] #[rv intTy] [none, none] 0) k a stk mem) none
      (.expr (.src (rv intTy))
        (.asmOp addInfo #[lv intTy] #[rv intTy] [some (.loc (.blk 0 0) []), none] 1) k a stk mem) :=
  .asmNext rfl rfl rfl

/-- **The block starts**, every operand evaluated: it receives `x`'s
current value 7 (a read-write register output) and `y`'s value 5, as
32-bit ABI values; nothing is shared (no `"memory"` clobber); its
register output will be stored to `x`. The event is recorded for the
pending external call below it. -/
theorem asm_rw_enter (log : List Event) (k : Cont) (a : Act) (f : String) (args : List AbiVal)
    (rt : QualType) (e : RExpr) (c : ExprCont) (k' : Cont) (a' : Act) :
    Step L .any log (.expr (.val (.int 5) [])
        (.asmOp addInfo #[lv intTy] #[rv intTy] [some (.loc (.blk 0 0) []), none] 1) k a
        [.pending f args [] rt e c k' a'] mem)
      (some (.asm addInfo [some (.mk 32 7), some (.mk 32 5)]))
      (.wait [.asm addInfo [some (.mk 32 7), some (.mk 32 5)] [] [] [(.blk 0 0, intTy)] k a,
        .pending f args [.asm addInfo [some (.mk 32 7), some (.mk 32 5)]] rt e c k' a'] mem) :=
  .asmEnter (rs := [.loc (.blk 0 0) [], .val (.int 5) []]) rfl rfl
    (.outRW rfl rfl rfl rfl rfl rfl rfl loadX (.int rfl) (.inVal rfl rfl (.int rfl) .nil))
    (nc_reads (by simp [asmFootprints, asmItems, addInfo, mkInfo, RExpr.touched]))
    (nc_single _) (share_none (by simp [asmMemory, addInfo, mkInfo])) trivial

/-! ### The end of a block: register outputs are stored -/

/-- **The register output is stored after the block**: `asmRet` with the
value 12 stores it to `x`, whose bytes are then 12's, and the statement
after the `asm` runs. -/
theorem asm_ret_stores (log : List Event) (k : Cont) (a : Act) (ins : List (Option AbiVal)) :
    ∃ m', Step L .any log (.wait [.asm addInfo ins [] [] [(.blk 0 0, intTy)] k a] mem)
      (some (.asmRet [.mk 32 12] [] none)) (.stmt .null k a [] m') ∧
      (m'.blocks 0).map (fun b => Mem.getBytes b 0 4) = some (([12, 0, 0, 0] : List (BitVec 8)).map .int) :=
  ⟨_, .asmRet trivial .nil (.cons (OfAbi.int (n := 4) (by decide) rfl rfl) .nil)
    (.cons rfl (.mk resolveX rfl rfl rfl) .nil), by decide⟩

/-- `asm ("" : "=r"(b))` for a `_Bool b`. -/
def boolInfo : AsmInfo := mkInfo #[oR .write] #[]

/-- **An output value that is not one of its type is the environment's
violation**: a `_Bool` output of 2 (the ABI asks 0 or 1) steps only to
`envWrong`. -/
theorem asm_bool_out_bad (log : List Event) (k : Cont) (a : Act) :
    Step L .any log (.wait [.asm boolInfo [none] [] [] [(.blk 0 0, boolTy)] k a] mem)
      (some (.asmRet [.mk 8 2] [] none)) .envWrong ∧
    ∀ s', Step L .any log (.wait [.asm boolInfo [none] [] [] [(.blk 0 0, boolTy)] k a] mem)
      (some (.asmRet [.mk 8 2] [] none)) s' → s' = .envWrong := by
  have hno : ∀ m m₂ vs, ¬ OfAbiList T m [boolTy.ty] [.mk 8 2] m₂ vs := by
    intro m m₂ vs h
    cases h with
    | cons h _ =>
      generalize hav : AbiVal.mk 8 2 = av at h
      cases h with
      | int hk => exact hk rfl
      | bool hv => cases hav; exact absurd hv (by decide)
  refine ⟨.asmBad (.inr ⟨_, .nil, .inr (.inr fun ⟨m₂, vs, h⟩ => hno _ m₂ vs h)⟩), fun s' h => ?_⟩
  cases h with
  | asmRet _ _ hv => exact (hno _ _ _ hv).elim
  | asmStoreUB _ _ hv => exact (hno _ _ _ hv).elim
  | asmBad => rfl
  | envBad h => exact h.elim

/-- **No block has labels** (`asm goto` is rejected by the frontend): an
end that continues at a label is a violation, and nothing else. -/
theorem asm_label_bad (log : List Event) (k : Cont) (a : Act) :
    Step L .any log (.wait [.asm addInfo [] [] [] [(.blk 0 0, intTy)] k a] mem)
      (some (.asmRet [.mk 32 1] [] (some 0))) .envWrong ∧
    ∀ s', Step L .any log (.wait [.asm addInfo [] [] [] [(.blk 0 0, intTy)] k a] mem)
      (some (.asmRet [.mk 32 1] [] (some 0))) s' → s' = .envWrong := by
  refine ⟨.asmBad (.inr ⟨_, .nil, .inr (.inl (by simp))⟩), fun s' h => ?_⟩
  cases h with
  | asmBad => rfl
  | envBad h => exact h.elim

/-! ### The memory a block may access -/

/-- The memory after a write of `v` to `x`'s byte 0. -/
def memX (v : BitVec 8) : Mem := (mem).update 0 (Mem.setBytes (blkAt 16 (intBytes 7)) 0 [.int v])

/-- **A memory output's object may be written**: `asm ("" : "=m"(x))`
writes `x`'s first byte, inside its region. -/
theorem asm_mem_out_write_ok :
    Mem.AsmOps (fun _ => False) false [⟨0, 0, 4, true⟩] mem [.write 16 1] (memX 1) :=
  .write (b := 0) (blk := blkAt 16 (intBytes 7)) (base := 16)
    (.inl ⟨_, List.mem_singleton_self _, rfl, fun _ => rfl, rfl, rfl, rfl, by decide, by decide⟩) .nil

/-- **A memory input's object is read-only to the block**: writing it is
outside its permissions, a violation. -/
theorem asm_mem_in_write_bad :
    Mem.AsmBadOps (fun _ => False) false [⟨0, 0, 4, false⟩] mem [.write 16 1] :=
  .writeBad fun b blk base h => by
    rcases h with ⟨r, hr, -, hw, -⟩ | ⟨h, -⟩
    · simp at hr; subst hr; exact absurd (hw rfl) (by decide)
    · cases h

/-- Nothing is reachable from no root but the shared `g`. -/
theorem closure_mem : Mem.ExposeClosure [] mem mem := .done fun b blk hr hb => by
  obtain ⟨-, ⟨blk', hb', he⟩ | ⟨v, hv, -⟩ | ⟨b', blk', i, hb', -, hsh, hi, ⟨p, hw, -⟩⟩⟩ := hr
  · rw [hb] at hb'; cases hb'
    by_cases h0 : b = 0
    · subst h0; simp [mem, blkAt] at hb; subst hb; simp at he
    by_cases h1 : b = 1
    · subst h1; simp [mem, blkAt] at hb; subst hb; simp at he
    by_cases h2 : b = 2
    · subst h2; simp [mem, blkAt] at hb; subst hb; rfl
    · simp [mem, h0, h1, h2] at hb
  · cases hv
  · by_cases h2 : b' = 2
    · subst h2; simp [mem, blkAt] at hb'; subst hb'
      exact absurd hi (by simp)
    · by_cases h0 : b' = 0
      · subst h0; simp [mem, blkAt] at hb'; subst hb'; simp at hsh
      by_cases h1 : b' = 1
      · subst h1; simp [mem, blkAt] at hb'; subst hb'; simp at hsh
      · simp [mem, h0, h1, h2] at hb'

/-- **A memory input's object may be read**: the block sees `x`'s byte 7. -/
theorem asm_mem_in_read_ok :
    Mem.AsmOps (fun _ => False) false [⟨0, 0, 4, false⟩] mem [.read 16 7] mem :=
  .read (b := 0) (blk := blkAt 16 (intBytes 7)) (base := 16)
    (.inl ⟨_, List.mem_singleton_self _, rfl, nofun, rfl, rfl, rfl, by decide, by decide⟩)
    (exposeInts _ [7]) (.inl rfl) closure_mem .nil

theorem sharedG : Mem.SharedAt mem 48 2 (blkAt 48 (intBytes 0) true) 48 :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

/-- **Without `"memory"`, shared memory is out of reach**: a block with
no memory operand writing `g`, shared with the environment, breaks its
permissions. -/
theorem asm_nomem_write_shared_bad : Mem.AsmBadOps (fun _ => False) false [] mem [.write 48 1] :=
  .writeBad fun b blk base h => by
    rcases h with ⟨r, hr, -⟩ | ⟨h, -⟩
    · cases hr
    · cases h

/-- **With `"memory"`, it is not**: the same write is permitted. -/
theorem asm_memory_write_shared_ok :
    ∃ m', Mem.AsmOps (fun _ => False) (asmMemory addMemInfo) [] mem [.write 48 1] m' :=
  ⟨_, .write (.inr ⟨by simp [asmMemory, addMemInfo, mkInfo], sharedG, fun _ => rfl⟩) .nil⟩

/-- **Without `"memory"`, no allocation**: a block without the clobber
cannot allocate (a system call that maps memory), and doing so is a
violation. -/
theorem asm_nomem_alloc_bad (m' : Mem) :
    ¬ Mem.AsmOps (fun _ => False) false [] mem [.alloc 4096 8] m' ∧
    Mem.AsmBadOps (fun _ => False) false [] mem [.alloc 4096 8] :=
  by
    refine ⟨fun h => ?_, .allocBad (.inl rfl)⟩
    cases h with
    | alloc h => cases h

/-- **Input and output touch no memory**: a block without `"memory"` may
write a byte to a file (a `write` system call), which is in the trace. -/
theorem asm_output_io_ok : Mem.AsmOps (fun _ => False) false [] mem [.output 1 65] mem := .output .nil

/-! ### Undefined behaviour -/

/-- **Conflicting operands** (C11 6.5p2): an input that writes `x`
(`"r"(x = 1)`) while the output `x` was read (a read touch in its
footprint) is undefined as soon as both are made. -/
theorem asm_conflict_ub (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    Step L E log (.expr (.val (.int 1) [⟨true, 0, 0, 4, false⟩])
      (.asmOp addInfo #[lv intTy] #[rv intTy] [some (.loc (.blk 0 0) [⟨false, 0, 0, 4, false⟩]), none] 1) k a stk mem)
      none .wrong :=
  .asmConflictUB (j := 0) (r' := .loc (.blk 0 0) [⟨false, 0, 0, 4, false⟩]) rfl
    ⟨_, List.mem_singleton_self _, _, List.mem_singleton_self _, ⟨rfl, .inl ⟨rfl, rfl⟩⟩, .inl rfl⟩

/-- `asm ("" : "=r"(x))`. -/
def outInfo : AsmInfo := mkInfo #[oR .write] #[]

theorem outInfo_ok : AsmItemsOK T #[] (asmItems outInfo #[lv intTy] #[] [.loc (.blk 0 0) []]) := by
  intro it hit
  simp [asmItems, outInfo, mkInfo, oR] at hit
  subst hit
  exact ⟨fun _ => ⟨rfl, rfl⟩, fun ⟨h, _⟩ => absurd h (by decide)⟩

/-- **An output whose object is dead** (C11 6.2.4p2, 6.3.2.1p1) is
undefined when the block would start. -/
theorem asm_dead_output_ub (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    Step L .any log (.expr (.loc (.blk 0 0) []) (.asmOp outInfo #[lv intTy] #[] [none] 0) k a stk (mem false))
      none .wrong := by
  refine .asmUB (rs := [.loc (.blk 0 0) []]) rfl rfl outInfo_ok ?_
  rintro ⟨m₁, args, vals, regs, ds, xs, ws, roots, m₂, ha, -⟩
  cases ha with
  | outW _ _ hres _ _ hr =>
    simp only [RExpr.loc.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    cases hr with
    | blk hb hal => simp only [mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [blkAt] at hal
  | outRW _ h => exact absurd h (by decide)
  | outMem _ h => exact absurd h (by decide)
  | inVal h => exact absurd h (by decide)
  | inMem h => exact absurd h (by decide)

/-- `asm ("" :: "r"(v))`. -/
def inInfo : AsmInfo := mkInfo #[] #[iR]

theorem inInfo_ok (v : Val) : AsmItemsOK T #[] (asmItems inInfo #[] #[rv intTy] [.val v []]) := by
  intro it hit
  simp [asmItems, inInfo, mkInfo] at hit
  subst hit
  exact ⟨fun h => by simp [AsmItem.regOut] at h, fun ⟨_, h⟩ => by simp at h⟩

/-- **An indeterminate input** has no ABI value: undefined
(restriction 2, as for an argument). -/
theorem asm_indet_input_ub (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    Step L .any log (.expr (.val .undef []) (.asmOp inInfo #[] #[rv intTy] [none] 0) k a stk mem) none .wrong := by
  refine .asmUB (rs := [.val .undef []]) rfl rfl (inInfo_ok _) ?_
  rintro ⟨m₁, args, vals, regs, ds, xs, ws, roots, m₂, ha, -⟩
  cases ha with
  | outW h => exact absurd h (by decide)
  | outRW h => exact absurd h (by decide)
  | outMem h => exact absurd h (by decide)
  | inVal _ hres ht =>
    simp only [RExpr.val.injEq] at hres; obtain ⟨rfl, -⟩ := hres
    cases ht
  | inMem _ h => simp at h

/-- A contract whose precondition never holds (a block that needs what
the units never give it). -/
def neverSpec : EnvSpec := { asm := fun _ => { pre := fun _ _ _ => False } }

/-- **A block whose contract's precondition fails** is undefined
behaviour of the units, also with operands that could be passed. -/
theorem asm_pre_ub (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    Step L neverSpec log (.expr (.val (.int 5) []) (.asmOp inInfo #[] #[rv intTy] [none] 0) k a stk mem) none .wrong :=
  .asmUB (rs := [.val (.int 5) []]) rfl rfl (inInfo_ok _) fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩ => h

/-- **The same block without operands**: undefined at once. -/
theorem asm_s0_pre_ub (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    Step L neverSpec log (.stmt (.asm (mkInfo #[] #[]) #[] #[]) k a stk mem) none .wrong :=
  .asmS0UB rfl fun ⟨_, _, h⟩ => h

/-- `asm ("" : "=m"(x))`. -/
def memOutInfo : AsmInfo := mkInfo #[oM] #[]

/-- **A memory output that is read-only** (C11 6.7.3p6: `x` defined
`const`, its address cast) is undefined. -/
theorem asm_readonly_output_ub (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    Step L .any log (.expr (.loc (.blk 0 0) []) (.asmOp memOutInfo #[lv intTy] #[] [none] 0) k a stk
      (mem true (.object false))) none .wrong := by
  refine .asmUB (rs := [.loc (.blk 0 0) []]) rfl rfl ?_ ?_
  · intro it hit
    simp [asmItems, memOutInfo, mkInfo, oM] at hit
    subst hit
    exact ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, rfl⟩⟩
  · rintro ⟨m₁, args, vals, regs, ds, xs, ws, roots, m₂, ha, -⟩
    cases ha with
    | outW h => exact absurd h (by decide)
    | outRW h => exact absurd h (by decide)
    | outMem _ _ hres _ _ hr hb hw =>
      simp only [RExpr.loc.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
      cases hr
      simp only [mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [blkAt, Block.isWritable] at hw
    | inVal h => exact absurd h (by decide)
    | inMem h => exact absurd h (by decide)

/-- **A read-only register output** (C11 6.7.3p6) is undefined too. -/
theorem asm_readonly_reg_output_ub (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    Step L .any log (.expr (.loc (.blk 0 0) []) (.asmOp outInfo #[lv intTy] #[] [none] 0) k a stk
      (mem true (.object false))) none .wrong := by
  refine .asmUB (rs := [.loc (.blk 0 0) []]) rfl rfl outInfo_ok ?_
  rintro ⟨m₁, args, vals, regs, ds, xs, ws, roots, m₂, ha, -⟩
  cases ha with
  | outW _ _ hres _ _ hr hb hw =>
    simp only [RExpr.loc.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    cases hr
    simp only [mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [blkAt, Block.isWritable] at hw
  | outRW _ h => exact absurd h (by decide)
  | outMem _ h => exact absurd h (by decide)
  | inVal h => exact absurd h (by decide)
  | inMem h => exact absurd h (by decide)

/-- **The read of a read-write output is one of its operand's accesses**
(6.5p2): `asm ("" : "+r"(x) : "r"(x = 1))` is undefined, the input
writing `x` unsequenced with the block's read of it. -/
theorem asm_rw_read_conflict_ub (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    Step L .any log (.expr (.val (.int 1) [⟨true, 0, 0, 4, false⟩])
      (.asmOp addInfo #[lv intTy] #[rv intTy] [some (.loc (.blk 0 0) []), none] 1) k a stk mem) none .wrong := by
  refine .asmUB (rs := [.loc (.blk 0 0) [], .val (.int 1) [⟨true, 0, 0, 4, false⟩]]) rfl rfl ?_ ?_
  · intro it hit
    simp [asmItems, addInfo, mkInfo, oR] at hit
    rcases hit with rfl | rfl
    · exact ⟨fun _ => ⟨rfl, rfl⟩, fun ⟨h, _⟩ => absurd h (by decide)⟩
    · exact ⟨fun h => by simp [AsmItem.regOut] at h, fun ⟨_, h⟩ => by simp at h⟩
  · rintro ⟨m₁, args, vals, regs, ds, xs, ws, roots, m₂, ha, hnc, -⟩
    cases ha with
    | outW _ h => exact absurd h (by decide)
    | outRW _ _ hres _ hacc _ _ hl _ ha =>
      simp only [RExpr.loc.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
      have hacc2 : accessOf T intTy = some (.int 4 true, 4) := rfl
      change accessOf T intTy = _ at hacc; rw [hacc2] at hacc; cases hacc
      cases hl with
      | mk hr =>
        cases hr
        cases ha with
        | inVal _ _ _ ha =>
          cases ha
          refine hnc 0 1 _ _ (by decide) rfl rfl
            ⟨⟨false, 0, 0, 4, false⟩, ?_, ⟨true, 0, 0, 4, false⟩, ?_, ⟨rfl, .inl ⟨rfl, rfl⟩⟩, .inr rfl⟩ <;>
            simp [asmFootprints, asmItems, RExpr.touched, Chunk.size]
        | outW h => exact absurd h (by decide)
        | outRW h => exact absurd h (by decide)
        | outMem h => exact absurd h (by decide)
        | inMem _ h => cases h
    | outMem _ h => exact absurd h (by decide)
    | inVal h => exact absurd h (by decide)
    | inMem h => exact absurd h (by decide)

/-- **A memory input's object is the block's to read**: `asm ("" ::
"m"(y))` starts with the address of `y` (32) and a read-only region of
its 4 bytes. -/
theorem asm_mem_in_enter (log : List Event) (k : Cont) (a : Act) :
    Step L .any log (.expr (.loc (.blk 1 0) []) (.asmOp (mkInfo #[] #[iM]) #[] #[lv intTy] [none] 0) k a [] mem)
      (some (.asm (mkInfo #[] #[iM]) [some (.mk 64 32)]))
      (.wait [.asm (mkInfo #[] #[iM]) [some (.mk 64 32)] [] [⟨1, 0, 4, false⟩] [] k a] mem) :=
  .asmEnter (rs := [.loc (.blk 1 0) []]) (xs := [[]]) (ws := []) rfl rfl
    (.inMem (p := .blk 1 0) (fp := []) (n := 4) (al := 4) (b := 1) (off := 0) (base := 32) rfl rfl rfl rfl resolveY (.known rfl rfl rfl) .nil)
    (nc_reads (by simp [asmFootprints, asmItems, mkInfo, RExpr.touched])) (nc_reads (by simp))
    (share_none (by simp [asmMemory, mkInfo])) trivial

/-! ### Blocks without operands -/

/-- **A basic `asm`** (`asm ("nop")`) is an event at once, with nothing
received, and the environment has control. -/
theorem asm_s0_event (log : List Event) (k : Cont) (a : Act) :
    Step L .any log (.stmt (.asm (mkInfo #[] #[]) #[] #[]) k a [] mem) (some (.asm (mkInfo #[] #[]) []))
      (.wait [.asm (mkInfo #[] #[]) [] [] [] [] k a] mem) :=
  .asmS0 rfl (share_none (by simp [asmMemory, mkInfo])) trivial

/-- **`asm volatile ("" ::: "memory")`**: what the environment can reach
is shared first (here, `g`, already). -/
theorem asm_s0_memory (log : List Event) (k : Cont) (a : Act) :
    Step L .any log (.stmt (.asm (mkInfo #[] #[] #["memory"]) #[] #[]) k a [] mem)
      (some (.asm (mkInfo #[] #[] #["memory"]) []))
      (.wait [.asm (mkInfo #[] #[] #["memory"]) [] [] [] [] k a] mem) :=
  .asmS0 rfl ((show asmMemory (mkInfo #[] #[] #["memory"]) = true by simp [asmMemory, mkInfo]) ▸
    .memory closure_mem) trivial

/-! ### While a block runs -/

/-- **A register output whose object died during the block** (a
`"memory"` block may free what the environment allocated) cannot be
stored: undefined, after the block's end. -/
theorem asm_store_ub (log : List Event) (k : Cont) (a : Act) :
    Step L .any log (.wait [.asm addInfo [] [] [] [(.blk 0 0, intTy)] k a] (mem false))
      (some (.asmRet [.mk 32 1] [] none)) .wrong := by
  refine .asmStoreUB trivial .nil (.cons (OfAbi.int (n := 4) (by decide) rfl rfl) .nil) ?_
  rintro ⟨m₃, hs⟩
  cases hs with
  | cons _ hst =>
    cases hst with
    | mk hr => cases hr with | blk hb hal => simp only [mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [blkAt] at hal

/-- **Operations during a block** (a system call that writes a byte) are
in the trace and in the block's history; the block is still running. -/
theorem asm_step_ops (log : List Event) (k : Cont) (a : Act) (ins : List (Option AbiVal)) :
    Step L .any log (.wait [.asm addInfo ins [] [] [] k a] mem) (some (.asmStep [.output 1 65]))
      (.wait [.asm addInfo ins [.asmStep [.output 1 65]] [] [] k a] mem) :=
  .asmStep trivial (.output .nil)

/-- **A block may run for a while, or for ever**, silently. -/
theorem asm_idle (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) (ins : List (Option AbiVal)) :
    Step L E log (.wait [.asm addInfo ins [] [] [] k a] mem) none (.wait [.asm addInfo ins [] [] [] k a] mem) :=
  .asmIdle

/-- **Events during a block** (a callback's return) go to the block's
history, for its contract, and not to an external call below it. -/
theorem asm_record (ins : List (Option AbiVal)) (k : Cont) (a : Act) (f : String) (args : List AbiVal) (rt : QualType)
    (e : RExpr) (c : ExprCont) (k' : Cont) (a' : Act) :
    recordEv [.asm addInfo ins [] [] [] k a, .pending f args [] rt e c k' a'] (.retOut none) =
      [.asm addInfo ins [.retOut none] [] [] k a, .pending f args [] rt e c k' a'] := rfl

/-- A block that may not end the process. -/
def noExitSpec : EnvSpec := { asm := fun _ => { allowed := fun _ _ _ ev => ∀ s ops, ev ≠ .exit s ops } }

/-- **The block's contract governs every response while it runs**: an
`exit` it forbids (`ContractOK`, for an `asm` frame) is a violation, and
nothing else. -/
theorem asm_contract_exit (log : List Event) (k : Cont) (a : Act) :
    Step L noExitSpec log (.wait [.asm addInfo [] [] [] [] k a] mem) (some (.exit 0 [])) .envWrong ∧
    ∀ s', Step L noExitSpec log (.wait [.asm addInfo [] [] [] [] k a] mem) (some (.exit 0 [])) s' →
      s' = .envWrong := by
  have hc : ¬ ContractOK noExitSpec log [.asm addInfo [] [] [] [] k a] (.exit 0 []) := fun h => h 0 [] rfl
  refine ⟨.envBad (.inr ⟨mem, .nil, hc⟩), fun s' h => ?_⟩
  cases h with
  | exit h => exact absurd h hc
  | envBad => rfl
  | asmBad => rfl

/-- **A callback made by a block is held to the block's permissions**:
during a block without `"memory"`, a call into the units whose
operations write the shared `g` is a violation (`AsmViolation`), as the
same write in the block's own `asmStep` would be. -/
theorem asm_nomem_callIn_bad (log : List Event) (k : Cont) (a : Act) (f : Nat) :
    Step L EnvSpec.any log (.wait [.asm addInfo [] [] [] [] k a] mem) (some (.callIn f [] [.write 48 1]))
      .envWrong := by
  refine .asmBad ?_
  simp only [AsmViolation]
  have : asmMemory addInfo = false := by simp [asmMemory, addInfo, mkInfo]
  rw [this]
  exact asm_nomem_write_shared_bad

/-- **With `"memory"` it is not**: the same callback's write is within
the block's permissions. -/
theorem asm_memory_callIn_ok (log : List Event) (k : Cont) (a : Act) (f : Nat) :
    ¬ AsmViolation L EnvSpec.any log [.asm addMemInfo [] [] [] [] k a] mem (.callIn f [] [.write 48 1]) := by
  simp only [AsmViolation]
  have : asmMemory addMemInfo = true := by simp [asmMemory, addMemInfo, mkInfo]
  rw [this]
  intro h
  cases h with
  | writeBad h => exact h 2 _ 48 (.inr ⟨rfl, sharedG, fun _ => rfl⟩)
  | write _ h => cases h

/-! ### Refusals -/

/-- `asm ("" : "=r"(x), "=r"(x))`: two register outputs of one object. -/
def ovInfo : AsmInfo := mkInfo #[oR .write, oR .write] #[]

/-- **Two register outputs of one object are refused**: with both
evaluated, the block neither starts (their stores after it would
conflict) nor is undefined: the state is stuck. -/
theorem asm_overlap_stuck (log : List Event) (k : Cont) (a : Act) (stk : List Frame) (l : Option Event)
    (s' : State) :
    ¬ Step L .any log (.expr (.loc (.blk 0 0) []) (.asmOp ovInfo #[lv intTy, lv intTy] #[]
      [some (.loc (.blk 0 0) []), none] 1) k a stk mem) l s' := by
  intro h
  have hrs2 : ∀ {rs : List RExpr}, [some (RExpr.loc (.blk 0 0) []), none].set 1 (some (.loc (.blk 0 0) [])) =
      rs.map some → rs = [.loc (.blk 0 0) [], .loc (.blk 0 0) []] := by
    intro rs hh; rcases rs with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp at hh
    obtain ⟨rfl, rfl⟩ := hh; rfl
  cases h with
  | exprStep _ hp hr => cases hp; cases hr
  | exprUB hp hr => cases hp; cases hr
  | exprUBSome hp hr => cases hp; cases hr; simp [RedInSlice] at *
  | exprConflictUB hp => cases hp
  | call _ hc => cases hc <;> (have hp := ‹Plug _ _ _ _›; cases hp)
  | trap _ hp => cases hp
  | vol _ hp hr => cases hp; cases hr
  | volUB hp hr => cases hp; cases hr
  | callUB hp => cases hp
  | asmNext _ hj => have := List.mem_of_getElem? hj; simp [List.set] at this
  | asmConflictUB _ hc => obtain ⟨_, hx, -⟩ := hc; simp [RExpr.touched] at hx
  | asmEnter _ hrs ha _ hw =>
    obtain rfl := hrs2 hrs
    cases ha with
    | outW _ _ hres _ hacc hr _ _ ha =>
      simp only [RExpr.loc.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
      cases hr
      cases ha with
      | outW _ _ hres' _ hacc' hr' _ _ _ =>
        simp only [RExpr.loc.injEq] at hres'; obtain ⟨rfl, rfl⟩ := hres'
        cases hr'
        rw [hacc] at hacc'; cases hacc'
        exact hw 0 1 _ _ (by decide) rfl rfl
          ⟨_, List.mem_singleton_self _, _, List.mem_singleton_self _, ⟨rfl, .inl ⟨rfl, rfl⟩⟩, .inl rfl⟩
      | outRW _ h => exact absurd h (by decide)
      | outMem _ h => exact absurd h (by decide)
      | inVal h => exact absurd h (by decide)
      | inMem h => exact absurd h (by decide)
    | outRW _ h => exact absurd h (by decide)
    | outMem _ h => exact absurd h (by decide)
    | inVal h => exact absurd h (by decide)
    | inMem h => exact absurd h (by decide)
  | asmUB _ hrs _ hn =>
    obtain rfl := hrs2 hrs
    exact hn ⟨_, _, _, _, _, _, _, _, _,
      .outW rfl rfl rfl rfl rfl resolveX rfl rfl (.outW rfl rfl rfl rfl rfl resolveX rfl rfl .nil),
      (nc_reads (by simp [asmFootprints, asmItems, ovInfo, mkInfo, oR, RExpr.touched])),
      (share_none (by simp [asmMemory, ovInfo, mkInfo])), trivial⟩

end VerifiedCC.C.SemTestsAsm
