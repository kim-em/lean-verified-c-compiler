/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTests

/-!
# Regression tests of the C semantics: memory-aware contracts (#237)

The contracts of external calls (`Contract.pre`, `Contract.allowed`) and
of the top-level caller (`EnvSpec.topLevel`) see memory through the
shared view (`Mem.sharedView`; docs/C-SEMANTICS.md, *External
contracts*, *The shared view*). Definitions-only tests, like the earlier
`SemTests*.lean`; `scripts/mutation_check.py` checks that they reject
their mutations.

* the view: it hides private blocks and their bytes (`view_hides_private`),
  masks indeterminate bytes (`view_masks_undef`), does not change when
  blocks are renamed (`view_rename`), and keeps the `va_list` records of
  shared blocks, by address (`view_va_slot`);
* a `strlen` contract whose result is the length in memory: the string's
  length in the view is unique (`strlen_len`); the return of that length is
  allowed (`strlen_allowed`) and any other one refused
  (`strlen_three_refused`), the environment's violation
  (`strlen_wrong_envBad`); a string in a private block is not in the view,
  so the contract admits no return there (`strlen_private_refused`);
* `strlen`'s precondition sees the memory after the call shares its
  argument's block (`pre_sees_shared_buffer`): a local buffer, private
  before the call, is not in the view there (`pre_private_before_share`);
* a decrement that frees at zero: its `envStep` writes the count less one
  (`dec_write_ops`, `dec_step`); the return then judges the count in the
  memory just before it, after that write: it must free at zero
  (`dec_free_at_zero`; `dec_keep_refused`, `dec_keep_at_zero_envBad`) and
  must not free otherwise (`dec_free_before_zero_refused`);
* a top-level contract that requires a valid object behind a pointer
  argument: a call in with a pointer to a live shared `int` object is
  allowed (`toplevel_obj_ok`); one with a pointer to nothing
  (`toplevel_dangling_refused`, `toplevel_dangling_envBad`: the
  environment's violation, and nothing else), or whose own operations
  free the object first (`toplevel_freed_refused`,
  `toplevel_freed_envBad`: the check sees the memory after the event's
  operations), is refused.

`IR/Lc/SemTestsEnvMem.lean` and `IR/Cfg/SemTestsEnvMem.lean` run the
same contracts on the same memories in `Lc` and `Cfg`.
-/

namespace VerifiedCC.C.SemTestsEnvMem

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests

variable (log : List Event)

/-! ### Fixtures -/

/-- An object holding the bytes `bs` at `addr`, owned by `owner`, shared
or not. -/
def bytesBlk (bs : List (BitVec 8)) (addr : Nat) (shared : Bool) (owner : Owner := .unit) : Block :=
  { blk0 bs.length 1 (.object true) owner (some addr) shared with contents := fun i => .int (bs.getD i 0) }


/-- A two-block memory. -/
def mem2 (b0 b1 : Block) : Mem :=
  { blocks := fun b => if b = 0 then some b0 else if b = 1 then some b1 else none, next := 2, clock := 1,
    vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem mem1_blocks {b0 blk : Block} {b : BlockId} (h : (mem1 b0).blocks b = some blk) : b = 0 ∧ blk = b0 := by
  by_cases h0 : b = 0
  · subst h0; simp [mem1] at h; exact ⟨rfl, h.symm⟩
  · simp [mem1, h0] at h

theorem mem2_blocks {b0 b1 blk : Block} {b : BlockId} (h : (mem2 b0 b1).blocks b = some blk) :
    (b = 0 ∧ blk = b0) ∨ (b = 1 ∧ blk = b1) := by
  by_cases h0 : b = 0
  · subst h0; simp [mem2] at h; exact .inl ⟨rfl, h.symm⟩
  · by_cases h1 : b = 1
    · subst h1; simp [mem2] at h; exact .inr ⟨rfl, h.symm⟩
    · simp [mem2, h0, h1] at h

/-- A block of the view is a live shared block of the memory, at its
address. -/
theorem shBlock?_eq {m : Mem} {b : BlockId} {B : ShBlock} (h : m.shBlock? b = some B) :
    ∃ blk a, m.blocks b = some blk ∧ blk.alive = true ∧ blk.shared = true ∧ blk.addr = some a ∧
      B = ⟨a, blk.size, blk.shKind⟩ := by
  unfold Mem.shBlock? at h
  split at h
  · rename_i blk hb
    split at h
    · rename_i hs
      simp only [Bool.and_eq_true] at hs
      cases ha : blk.addr with
      | none => simp [ha] at h
      | some a =>
        simp only [ha, Option.map_some, Option.some.injEq] at h
        exact ⟨blk, a, hb, hs.1, hs.2, ha, h.symm⟩
    · cases h
  · cases h

/-- `"ab"` at `0x1000`, shared with the environment. -/
def strBlk : Block := bytesBlk [0x61, 0x62, 0] 0x1000 true

/-- `"xyz"` at `0x2000`, private: revealed, but not shared. -/
def privBlk : Block := bytesBlk [0x78, 0x79, 0x7a, 0] 0x2000 false

abbrev memS : Mem := mem2 strBlk privBlk

/-- A 64-bit ABI value. -/
def a64 (n : Nat) : AbiVal := .mk 64 (BitVec.ofNat 64 n)

/-- The bytes of `memS`'s view: those of `"ab"`, at `0x1000`. -/
theorem memS_byte {a : Nat} {v : BitVec 8} (h : memS.sharedView.byte a v) :
    0x1000 ≤ a ∧ a < 0x1003 ∧ v = [0x61, 0x62, 0].getD (a - 0x1000) 0 := by
  obtain ⟨b, blk, base, ⟨hb, -, -, hsh, ha, h1, h2⟩, hv⟩ := h
  rcases mem2_blocks hb with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · simp only [strBlk, bytesBlk, blk0, Option.some.injEq] at ha
    subst ha
    simp only [strBlk, bytesBlk, blk0, Mem.intByte, Option.some.injEq, List.length] at h2 hv
    exact ⟨h1, by omega, hv.symm⟩
  · exact absurd hsh (by decide)

/-- `"ab"`'s bytes are in the view of any memory with `strBlk`. -/
theorem strBlk_byte {m : Mem} {b : BlockId} (h : m.blocks b = some strBlk) (i : Nat) (hi : i < 3) :
    m.sharedView.byte (0x1000 + i) ([0x61, 0x62, 0].getD i 0) :=
  ⟨b, strBlk, 0x1000, ⟨h, rfl, rfl, rfl, rfl, by omega, by simp [strBlk, bytesBlk, blk0]; omega⟩,
    by simp [Mem.intByte, strBlk, bytesBlk, blk0]⟩

/-! ### The view -/

/-- **The view hides private blocks**: none of `"xyz"`'s bytes is in
`memS`'s view, and neither is its block. -/
theorem view_hides_private :
    (∀ i v, i < 4 → ¬ memS.sharedView.byte (0x2000 + i) v) ∧
      ∀ B : ShBlock, memS.sharedView.blocks B → B = ⟨0x1000, 3, .object true .unit⟩ := by
  refine ⟨fun i v _ h => by have := memS_byte h; omega, fun B ⟨b, hb⟩ => ?_⟩
  obtain ⟨blk, a, hb', -, hsh, ha, rfl⟩ := shBlock?_eq hb
  rcases mem2_blocks hb' with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · simp only [strBlk, bytesBlk, blk0, Option.some.injEq] at ha
    subst ha; rfl
  · exact absurd hsh (by decide)

/-- **Indeterminate bytes are masked**: a shared object whose bytes are
indeterminate has no byte in the view, though its block is there. -/
theorem view_masks_undef :
    (∀ a v, ¬ (mem1 (blk0 4 4 (.object true) .unit (some 0x40) true .undef)).sharedView.byte a v) ∧
      (mem1 (blk0 4 4 (.object true) .unit (some 0x40) true .undef)).sharedView.blocks ⟨0x40, 4, .object true .unit⟩ := by
  refine ⟨fun a v h => ?_, 0, rfl⟩
  obtain ⟨b, blk, base, ⟨hb, -⟩, hv⟩ := h
  obtain ⟨-, rfl⟩ := mem1_blocks hb
  simp [blk0, Mem.intByte] at hv

/-- Integer bytes do not depend on the memory. -/
theorem intByte_int (m m' : Mem) (v : BitVec 8) : m.intByte (.int v) = m'.intByte (.int v) := rfl

/-- `memS` with its blocks' identifiers swapped has the same blocks in
its view, at the same addresses. -/
theorem swap_shBlock {B : ShBlock} : (∃ b, (mem2 privBlk strBlk).shBlock? b = some B) ↔ ∃ b, memS.shBlock? b = some B := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨blk, a, hb', hal, hsh, ha, rfl⟩ := shBlock?_eq hb
    rcases mem2_blocks hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hsh (by decide)
    · exact ⟨0, by simp [Mem.shBlock?, mem2, hal, hsh, ha]⟩
  · rintro ⟨b, hb⟩
    obtain ⟨blk, a, hb', hal, hsh, ha, rfl⟩ := shBlock?_eq hb
    rcases mem2_blocks hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, by simp [Mem.shBlock?, mem2, hal, hsh, ha]⟩
    · exact absurd hsh (by decide)

theorem swap_byte {a : Nat} {v : BitVec 8} :
    (mem2 privBlk strBlk).sharedView.byte a v ↔ memS.sharedView.byte a v := by
  constructor
  · rintro ⟨b, blk, base, ⟨hb, h⟩, hv⟩
    rcases mem2_blocks hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, privBlk, base, ⟨rfl, h⟩, hv⟩
    · exact ⟨0, strBlk, base, ⟨rfl, h⟩, hv⟩
  · rintro ⟨b, blk, base, ⟨hb, h⟩, hv⟩
    rcases mem2_blocks hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, strBlk, base, ⟨rfl, h⟩, hv⟩
    · exact ⟨0, privBlk, base, ⟨rfl, h⟩, hv⟩

/-- **Renaming blocks does not change the view**: `memS` with its two
blocks' identifiers swapped has the same view. -/
theorem view_rename : (mem2 privBlk strBlk).sharedView = memS.sharedView := by
  unfold Mem.sharedView
  congr 1
  · funext B; exact propext swap_shBlock
  · funext a v; exact propext (swap_byte (a := a) (v := v))
  · funext a s; apply propext; simp [memS, mem2]
  · funext a; apply propext; simp [memS, mem2]

/-- A 16-byte object at `0x1000`, shared or not, whose offset 8 is a
variadic argument slot (of unit 0, an `int`, at cursor position 8, its
overflow area at offset 4 of block 0). -/
def vaMem (sh : Bool) : Mem :=
  { mem1 (blk0 16 8 (.object true) .unit (some 0x1000) sh) with
    vaSlots := fun b o => if b = 0 ∧ o = 8 then some (0, .int .int, 8, 0, 4) else none }

/-- **The `va_list` records of a shared block are in the view, by
address**: the slot at offset 8 of the shared block at `0x1000` is the
view's slot at `0x1008`, its overflow area by address; the same slot of
a private block is not in the view. -/
theorem view_va_slot :
    (vaMem true).sharedView.vaSlot 0x1008 ⟨0, .int .int, 8, some 0x1004⟩ ∧ ∀ a s, ¬ (vaMem false).sharedView.vaSlot a s := by
  refine ⟨⟨0, ⟨0x1000, 16, .object true .unit⟩, 8, 0, .int .int, 8, 0, 4, rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro a s ⟨b, B, -, -, -, -, -, -, hb, -⟩
  obtain ⟨blk, -, hb', -, hsh, -⟩ := shBlock?_eq hb
  obtain ⟨-, rfl⟩ := mem1_blocks (b0 := blk0 16 8 (.object true) .unit (some 0x1000) false) hb'
  exact absurd hsh (by decide)

/-! ### `strlen`: a result read from memory -/

/-- The string at `a` in the view `V` has length `n`: `n` nonzero bytes,
then a zero. -/
def StrLenIn (V : SharedView) (a n : Nat) : Prop := (∀ i < n, ∃ v, V.byte (a + i) v ∧ v ≠ 0) ∧ V.byte (a + n) 0

/-- `size_t strlen(const char *s)` (C17 7.24.6.3): the precondition, that
`s` is the address of a string in shared memory; the response, a return
of its length, with no operations. -/
def strlenC : Contract where
  pre _ _ args V := ∃ p a n, args = [.ptr p] ∧ p.addr = some a ∧ StrLenIn V a n
  allowed _ _ args _ V ev := ∀ r ops, ev = .extRet r ops →
    ∃ a n, args = [.mk 64 a] ∧ StrLenIn V a.toNat n ∧ r = some (.mk 64 (BitVec.ofNat 64 n)) ∧ ops = []

/-- Every function's contract is `strlenC` (the tests call only `strlen`). -/
def strlenE : EnvSpec := { contract := fun _ => strlenC }

def sizeTy : QualType := .mk (.int .ulong) {} none

/-- `strlen(s)` pending, with `s` at `a`. -/
def strFrame (a : Nat) : Frame := .pending "strlen" [a64 a] [] sizeTy (.hole []) .discard .stop actA

/-- Any memory holding `strBlk` has `"ab"` at `0x1000` in its view. -/
theorem strlen_two {m : Mem} {b : BlockId} (h : m.blocks b = some strBlk) : StrLenIn m.sharedView 0x1000 2 := by
  refine ⟨fun i hi => ⟨_, strBlk_byte h i (by omega), ?_⟩, strBlk_byte h 2 (by omega)⟩
  rcases i with _ | _ | i
  · decide
  · decide
  · omega

/-- **The length of `"ab"` in the view is 2, and nothing else.** -/
theorem strlen_len (n : Nat) : StrLenIn memS.sharedView 0x1000 n ↔ n = 2 := by
  constructor
  · rintro ⟨hnz, hz⟩
    obtain ⟨-, h3, hv⟩ := memS_byte hz
    rcases n with _ | _ | _ | n
    · simp at hv
    · simp at hv
    · rfl
    · omega
  · rintro rfl
    exact strlen_two (b := 0) rfl

/-- **The contract allows the return of the length in memory.** -/
theorem strlen_allowed :
    ContractOK L2 strlenE log memS.sharedView [strFrame 0x1000] (.extRet (some (a64 2)) []) := by
  intro r ops h
  cases h
  exact ⟨0x1000#64, 2, rfl, (strlen_len 2).mpr rfl, rfl, rfl⟩

/-- **The contract refuses a return of another length.** -/
theorem strlen_three_refused :
    ¬ ContractOK L2 strlenE log memS.sharedView [strFrame 0x1000] (.extRet (some (a64 3)) []) := by
  intro h
  obtain ⟨a, n, ha, hl, hr, -⟩ := h _ _ rfl
  simp only [a64, List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and, and_true] at ha
  subst ha
  have hn := (strlen_len n).mp hl
  subst hn
  simp only [a64, Option.some.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and] at hr
  exact absurd hr (by decide)

/-- **Any other return is the environment's violation**, and the step to
`envWrong` is the only one on that event. -/
theorem strlen_wrong_envBad :
    Step L2 strlenE log (.wait [strFrame 0x1000] memS) (some (.extRet (some (a64 3)) [])) .envWrong ∧
      ∀ s', Step L2 strlenE log (.wait [strFrame 0x1000] memS) (some (.extRet (some (a64 3)) [])) s' →
        s' = .envWrong := by
  have hc := strlen_three_refused log
  refine ⟨.envBad ⟨by exact rfl, .inr ⟨memS, .nil, .inr (.inl hc)⟩⟩, fun s' h => ?_⟩
  cases h with
  | extRet hal => exact absurd hal hc
  | extRetNoreturnUB hal => exact absurd hal hc
  | envBad => rfl
  | asmBad => rfl
  | envPlaceUB _ h => exact absurd h hc

/-- **A string in a private block is not in the view**: with `s` at
`"xyz"`, no return of `strlen` is allowed, whatever its result. -/
theorem strlen_private_refused (r : Option AbiVal) (ops : List EnvOp) :
    ¬ ContractOK L2 strlenE log memS.sharedView [strFrame 0x2000] (.extRet r ops) := by
  intro h
  obtain ⟨a, n, ha, ⟨-, hz⟩, -⟩ := h _ _ rfl
  simp only [a64, List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and, and_true] at ha
  subst ha
  have := memS_byte hz
  simp at this
  omega

/-! ### `strlen`'s precondition sees the memory after sharing -/

/-- The buffer `"ab"` at `0x1000`, not yet shared (a local of the caller
whose address is revealed). -/
def localBlk : Block := bytesBlk [0x61, 0x62, 0] 0x1000 false

/-- **Before the call shares it, the buffer is not in the view**: the
precondition fails at the memory before the call. -/
theorem pre_private_before_share (std : Std) (v : Val) :
    ¬ strlenC.pre std log [(mem1 localBlk).argView v] (mem1 localBlk).sharedView := by
  rintro ⟨p, a, n, -, -, -, ⟨b, blk, base, ⟨hb, -, -, hsh, -⟩, -⟩⟩
  obtain ⟨-, rfl⟩ := mem1_blocks hb
  exact absurd hsh (by decide)

/-- **At the call, after sharing, it is**: `strlen(buf)` is made (with
`buf` block 7), its precondition judged on the memory `m₂` after the call
has shared the argument's block (`CallStep.external`), in which the
buffer is a live shared object, whatever the memory `m` before. -/
theorem pre_sees_shared_buffer {L : Linked} {e e' : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {m m₁ m₂ : Mem} {fn : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType}
    {kids : List RExpr} {p : Ptr} {fps : List Footprint} {b : BlockId} {blk : Block} {h : Nat} {t : FunType}
    {knr : Bool} {abis : List AbiVal}
    (hp : Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e')
    (hv : valsOf kids = some (.ptr p :: [.ptr (.blk 7 0)], fps)) (hnc : NoConflict fps)
    (hn : m.norm p = .blk b 0) (hb : m.blocks b = some blk) (hal : blk.alive) (hk : blk.kind = .function none "strlen")
    (hx : ExtCallOK L strlenE m a.unit "strlen" fty (args.toList.map (·.ty.ty)) [.ptr (.blk 7 0)] h t knr)
    (hr : noAbiTy L.target fty.ret.ty = false) (hva : ¬ VarAggs t.params.length (args.toList.map (·.ty.ty)))
    (hta : ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m ((args.toList.map (·.ty.ty)).zip [.ptr (.blk 7 0)])
      m₁ abis)
    (hl : abis.length = 1) (hcl : m₁.ExposeClosure [.ptr (.blk 7 0)] m₂) (h7 : m₂.blocks 7 = some strBlk) :
    CallStep L strlenE log e c k a stk m (some (.extCall "strlen" abis))
      (.wait (.pending "strlen" abis [] fty.ret e' c k a :: stk) (m₂.bindExt "strlen" h t knr)) := by
  refine .external hp hv hnc hn hb hal hk hx hr hva ?_ hta hl hcl
  refine ⟨_, 0x1000, 2, rfl, ?_, strlen_two h7⟩
  simp [Mem.ptrView, Mem.norm, Mem.ptrAddr, h7, strBlk, bytesBlk, blk0]

/-! ### A decrement that frees at zero -/

/-- A reference count of one byte at `0x3000`, in storage the environment
allocated. -/
def cntBlk (c : BitVec 8) : Block := bytesBlk [c] 0x3000 true .envHeap

abbrev memC (c : BitVec 8) : Mem := mem1 (cntBlk c)

/-- `void dec(obj *p)`: one `envStep` writes the count less one; the
return then frees the object if, and only if, the count it sees is 0. -/
def decC : Contract where
  allowed _ _ args hist V ev :=
    (∀ ops, ev = .envStep ops → hist = [] ∧ ∃ a c, args = [.mk 64 a] ∧ V.byte a.toNat c ∧ ops = [.write a.toNat (c - 1)]) ∧
    (∀ r ops, ev = .extRet r ops → r = none ∧ (∃ ops', hist = [.envStep ops']) ∧ ∃ a, args = [.mk 64 a] ∧
      ((V.byte a.toNat 0 ∧ ops = [.free a.toNat]) ∨ (∃ c, V.byte a.toNat c ∧ c ≠ 0 ∧ ops = [])))

/-- Every function's contract is `decC` (the tests call only `dec`). -/
def decE : EnvSpec := { contract := fun _ => decC }

def voidTy : QualType := .mk .void {} none

/-- `dec(p)` pending, with the history `hist`. -/
def decFrame (hist : List Event) : Frame := .pending "dec" [a64 0x3000] hist voidTy (.hole []) .discard .stop actA

theorem memC_byte {c v : BitVec 8} {a : Nat} (h : (memC c).sharedView.byte a v) : a = 0x3000 ∧ v = c := by
  obtain ⟨b, blk, base, ⟨hb, -, -, -, ha, h1, h2⟩, hv⟩ := h
  obtain ⟨-, rfl⟩ := mem1_blocks hb
  simp only [cntBlk, bytesBlk, blk0, Option.some.injEq] at ha
  subst ha
  simp only [cntBlk, bytesBlk, blk0, List.length] at h2
  have ha : a = 0x3000 := by omega
  subst ha
  simp [Mem.intByte, cntBlk, bytesBlk, blk0] at hv
  exact ⟨rfl, hv.symm⟩

theorem memC_byte_at (c : BitVec 8) : (memC c).sharedView.byte 0x3000 c :=
  ⟨0, cntBlk c, 0x3000, ⟨rfl, rfl, rfl, rfl, rfl, by omega, by simp [cntBlk, bytesBlk, blk0]⟩,
    by simp [Mem.intByte, cntBlk, bytesBlk, blk0]⟩

/-- The memory after the decrement of a count of 1. -/
def memC₁ : Mem := (memC 1).update 0 (Mem.setBytes (cntBlk 1) (0x3000 - 0x3000) [.int 0])

theorem memC₁_eq : memC₁ = memC 0 := by
  unfold memC₁ memC mem1 Mem.update
  congr 1
  funext b
  by_cases h : b = 0
  · subst h; simp [Mem.setBytes, cntBlk, bytesBlk, blk0]; funext i; cases i <;> rfl
  · simp [h]

/-- The decrement's operations: writing 0 over the count of 1. -/
theorem dec_write_ops : (memC 1).EnvOps decE.imageArea [.write 0x3000 0] memC₁ :=
  .write ⟨rfl, rfl, rfl, rfl, rfl, by omega, by simp [cntBlk, bytesBlk, blk0]⟩ rfl .nil

/-- **The decrement**: from a count of 1 the environment writes 0, and
the call stays pending. -/
theorem dec_step :
    Step L2 decE log (.wait [decFrame []] (memC 1)) (some (.envStep [.write 0x3000 0]))
      (.wait [decFrame [.envStep [.write 0x3000 0]]] memC₁) :=
  .envStep ⟨fun ops h => (by cases h; exact ⟨rfl, 0x3000#64, 1, rfl, memC_byte_at 1, rfl⟩), fun r ops h => (by cases h)⟩
    dec_write_ops

/-- **At zero, the return must free**: the return that frees the object
is allowed, judged on the memory just before it, after the decrement. -/
theorem dec_free_at_zero :
    ContractOK L2 decE log memC₁.sharedView [decFrame [.envStep [.write 0x3000 0]]] (.extRet none [.free 0x3000]) := by
  rw [memC₁_eq]
  refine ⟨fun ops h => (by cases h), fun r ops h => ?_⟩
  cases h
  exact ⟨rfl, ⟨_, rfl⟩, 0x3000#64, rfl, .inl ⟨memC_byte_at 0, rfl⟩⟩

/-- ... and a return that keeps it is refused ... -/
theorem dec_keep_refused :
    ¬ ContractOK L2 decE log memC₁.sharedView [decFrame [.envStep [.write 0x3000 0]]] (.extRet none []) := by
  rw [memC₁_eq]
  rintro ⟨-, h⟩
  obtain ⟨-, -, a, -, ⟨-, h⟩ | ⟨c, hb, hc, -⟩⟩ := h _ _ rfl
  · cases h
  · exact hc (memC_byte hb).2

/-- ... so it is the environment's violation, and nothing else. -/
theorem dec_keep_at_zero_envBad :
    Step L2 decE log (.wait [decFrame [.envStep [.write 0x3000 0]]] memC₁) (some (.extRet none [])) .envWrong ∧
      ∀ s', Step L2 decE log (.wait [decFrame [.envStep [.write 0x3000 0]]] memC₁) (some (.extRet none [])) s' →
        s' = .envWrong := by
  have hc := dec_keep_refused log
  refine ⟨.envBad ⟨trivial, .inr ⟨memC₁, .nil, .inr (.inl hc)⟩⟩, fun s' h => ?_⟩
  cases h with
  | extRet hal => exact absurd hal hc
  | extRetNoreturnUB hal => exact absurd hal hc
  | envBad => rfl
  | asmBad => rfl
  | envPlaceUB _ h => exact absurd h hc

/-- **Above zero, the return must not free**: with the count at 1 (after
a decrement from 2), freeing is not allowed. -/
theorem dec_free_before_zero_refused :
    ¬ ContractOK L2 decE log (memC 1).sharedView [decFrame [.envStep [.write 0x3000 1]]] (.extRet none [.free 0x3000]) := by
  rintro ⟨-, h⟩
  obtain ⟨-, -, a, ha, ⟨hb, -⟩ | ⟨c, -, -, hops⟩⟩ := h _ _ rfl
  · exact absurd (memC_byte hb).2 (by decide)
  · cases hops

/-! ### A top-level contract that requires an object behind a pointer -/

/-- `int *`. -/
def intPtrTy : QualType := .mk (.pointer intTy) {} none

/-- `int g(int *p) { return 0; }`, exported. -/
def gTy : FunType := .mk intTy [intPtrTy] false true

def gBody : FunctionBody :=
  { params := #[⟨{ name := "p", type := intPtrTy, align := 8, loc := default }, intPtrTy, false, none⟩], locals := #[],
    body := .ret (some (ex (.intConst 0))) }

def gDecl : FunctionDecl := { fd "g" .external .external (some gBody) with type := gTy }

def unitG : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[gDecl]

def LG : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitG] }

/-- `g`'s block. -/
def gBlk : Block := blk0 1 1 (.function (some 0) "g") .unit (some 64) true

/-- An `int` object at `0x3000` the environment allocated. -/
def objBlk : Block := bytesBlk [7, 0, 0, 0] 0x3000 true .envHeap

/-- `g`'s block, shared at 64, and the object. -/
abbrev memG : Mem := mem2 gBlk objBlk

/-- Some live shared object of `V` holds the `n` bytes at `a`. -/
def ObjAt (V : SharedView) (a n : Nat) : Prop :=
  ∃ B, V.blocks B ∧ (∃ w o, B.kind = .object w o) ∧ B.base ≤ a ∧ a + n ≤ B.base + B.size

/-- The top-level caller calls in only with a pointer to an `int` object
in shared memory. -/
def objE : EnvSpec :=
  { topLevel := fun _ V ev => ∀ fa args ops, ev = .callIn fa args ops → ∃ a, args = [.mk 64 a] ∧ ObjAt V a.toNat 4 }

theorem callIn_g {m : Mem} (h : m.blocks 0 = some gBlk) : CallInTarget LG m 64 0 gDecl gBody :=
  ⟨0, _, "g", h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem shape_g {m : Mem} (h : m.blocks 0 = some gBlk) (a : Nat) : CallInShape LG m 64 [a64 a] :=
  .inr ⟨0, gDecl, gBody, callIn_g h, by decide, rfl⟩

theorem memG_obj {a n : Nat} (h : ObjAt memG.sharedView a n) : 0x3000 ≤ a ∧ a + n ≤ 0x3004 := by
  obtain ⟨B, ⟨b, hb⟩, ⟨w, o, hk⟩, h1, h2⟩ := h
  obtain ⟨blk, a', hb', -, -, ha, rfl⟩ := shBlock?_eq hb
  rcases mem2_blocks hb' with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · cases hk
  · simp only [objBlk, bytesBlk, blk0, Option.some.injEq] at ha
    subst ha
    simp only [objBlk, bytesBlk, blk0, List.length] at h1 h2
    omega

/-- **A call in with a pointer to the object is allowed.** -/
theorem toplevel_obj_ok : ContractOK LG objE log memG.sharedView [] (.callIn 64 [a64 0x3000] []) := by
  intro fa args ops h
  cases h
  exact ⟨0x3000#64, rfl, ⟨0x3000, 4, .object true .envHeap⟩, ⟨1, rfl⟩, ⟨true, .envHeap, rfl⟩, by decide, by decide⟩

/-- **A call in with a pointer to nothing is refused** ... -/
theorem toplevel_dangling_refused : ¬ ContractOK LG objE log memG.sharedView [] (.callIn 64 [a64 0x5000] []) := by
  intro h
  obtain ⟨a, ha, hobj⟩ := h _ _ _ rfl
  simp only [a64, List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and, and_true] at ha
  subst ha
  have := memG_obj hobj
  simp at this

/-- ... so it is the environment's violation, and the step to `envWrong`
is the only one on that event: `g` is not entered, so its body cannot be
blamed. -/
theorem toplevel_dangling_envBad :
    Step LG objE log (.wait [] memG) (some (.callIn 64 [a64 0x5000] [])) .envWrong ∧
      ∀ s', Step LG objE log (.wait [] memG) (some (.callIn 64 [a64 0x5000] [])) s' → s' = .envWrong := by
  have hc := toplevel_dangling_refused log
  refine ⟨.envBad (.inr ⟨memG, .nil, shape_g rfl _, .inl hc⟩), fun s' h => ?_⟩
  cases h with
  | callIn h _ _ hops => cases hops; exact absurd h hc
  | callInVol h _ _ hops => cases hops; exact absurd h hc
  | callInUB h _ _ hops => cases hops; exact absurd h hc
  | envBad => rfl
  | asmBad => rfl
  | envPlaceUB _ h => exact absurd h hc

/-- The memory after the environment frees the object. -/
def memGf : Mem := memG.free 1 objBlk

theorem memGf_shBlock {b : BlockId} {B : ShBlock} (h : memGf.shBlock? b = some B) : B.kind = .function := by
  obtain ⟨blk, a, hb, hal, -, -, rfl⟩ := shBlock?_eq h
  by_cases h1 : b = 1
  · subst h1
    simp [memGf, Mem.free, Mem.update] at hb
    subst hb
    simp at hal
  · have hb' : memG.blocks b = some blk := by simpa [memGf, Mem.free, Mem.update, h1] using hb
    rcases mem2_blocks hb' with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · rfl
    · exact absurd rfl h1

/-- The operations that free the object. -/
theorem toplevel_free_ops : memG.EnvOps objE.imageArea [.free 0x3000] memGf := .free rfl rfl rfl rfl .nil

/-- After them, no object is in the view, so a call in with the pointer
that was the object's is refused. -/
theorem toplevel_freed_refused :
    ¬ ContractOK LG objE log memGf.sharedView [] (.callIn 64 [a64 0x3000] [.free 0x3000]) := by
  intro h
  obtain ⟨a, -, B, ⟨b, hb⟩, ⟨w, o, hk⟩, -⟩ := h _ _ _ rfl
  rw [memGf_shBlock hb] at hk
  cases hk

/-- **The check sees the memory after the call in's operations**: a call
in whose operations free the object first passes a pointer to nothing,
so it is the environment's violation, though the object was there
before the operations (`toplevel_obj_ok`). -/
theorem toplevel_freed_envBad :
    Step LG objE log (.wait [] memG) (some (.callIn 64 [a64 0x3000] [.free 0x3000])) .envWrong :=
  .envBad (.inr ⟨memGf, toplevel_free_ops, shape_g rfl _, .inl (toplevel_freed_refused log)⟩)

end VerifiedCC.C.SemTestsEnvMem
