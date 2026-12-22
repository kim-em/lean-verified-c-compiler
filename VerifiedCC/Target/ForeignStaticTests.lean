/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsR4
import VerifiedCC.Target.OpenTests
import VerifiedCC.Proof.CStep.Mem
import VerifiedCC.C.WritableTactics

/-!
# Foreign static storage exposed through a call (PR 21's third review)

A foreign function that returns the address of its own static storage
(GCC's `int *get(void) { static int x = 7; return &x; }`) exposes an
object the source semantics has no block for: the units declare no `x`,
and the startup memory the main statements take (`Main.ImageMem`) has
only the blocks of the symbols and of the units' string literals
(`C.Linked.statics`; plain `C.InitMem` also admits blocks the
environment owns, `C.EnvStatic`).
The contract format describes it as an **announcement**: the response
that first hands out the address allocates the object (`EnvOp.alloc`) and
writes its current bytes (`EnvOp.write`), so the returned pointer has the
new block's provenance (`C.OfAbi` decodes it after the operations,
`C.Step.extRet`). docs/C-SEMANTICS.md, *External contracts*, *Foreign
static storage*. These tests check both sides of that reading, with `x`
at 4096:

* source: `announce_source`: the announcing operations are permitted
  (`Mem.EnvOps`), the object holds `7`, and the returned address is a
  pointer to it (`Mem.IntToPtr`, `OfAbi.ptr`); `announce_step`: the
  return steps on with that pointer as the call's value;
  `unannounced_no_provenance`:
  without the announcement the same address has empty provenance in the
  test's memory, which is empty (`Mem.empty`; so `*get()` is
  undefined, the reading Codex's finding describes);
* the contract (`getSpec`): its first return must announce `x`, later
  ones must not (the object is live already); `announce_allowed`, and
  `unannounced_envBad`: under it, the return without the announcement is
  a contract violation of the environment (`envWrong`), not undefined
  behaviour of the units;
* target: `announce_target`, a test of the target's memory-operation
  relation: the same operations are a listed operation sequence of the
  target's environment (`Open.Ops`) over the loaded bytes `7, 0, 0, 0`
  outside the read-only data, recording the allocation and leaving every
  byte as it was. It is not a target return step: those facts hold of a
  machine state with no pending return as well.
-/

namespace VerifiedCC.Target.ForeignStaticTests

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1
open VerifiedCC.Target.X64 (byte)

/-- The announcement of `x` (4 bytes at 4096, holding `7`). -/
def announceOps : List EnvOp := [.alloc 4096 4, .write 4096 7, .write 4097 0, .write 4098 0, .write 4099 0]

/-- `get`'s result: the address of `x`. -/
def getRet : Option AbiVal := some (.mk 64 4096)

/-- The event is a call of `get` with no arguments. -/
def isGetCall : Event → Bool
  | .extCall "get" [] _ => true
  | _ => false

@[simp] theorem filter_isGetCall_get :
    [Event.extCall "get" [] 0].filter isGetCall = [.extCall "get" [] 0] := rfl

/-- The contract of `get`: it returns the address of `x`; the first call's
return announces `x`, a later one does not (the object is live, and a
second allocation over it would be no valid address, `Mem.ValidAddr`). -/
def getSpec : EnvSpec :=
  { contract := fun f => if f = "get" then
      { type := none,
        allowed := fun _ log _ _ _ _ ev =>
          ev = .extRet getRet (if (log.filter isGetCall).length ≤ 1 then announceOps else []) }
    else Contract.any }

/-- The pending call of `get`, whose result is an `int *`. -/
def getFrame : Frame := .pending "get" [] [] ptrTy (.hole []) .discard .stop SemTests.actA

/-- The block `x` becomes. -/
def xBlk : Block :=
  { size := 4, align := 1, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .object true, owner := .envHeap, ty := .unknown }

theorem alloc_x : (Mem.empty.alloc 4 1 .unknown (.object true) .envHeap false).1 = mem1 xBlk := rfl

/-- The memory after the announcement's allocation, before its writes. -/
def mA : Mem := (mem1 xBlk).update 0 { xBlk with addr := some 4096, exposed := true, shared := true }

/-- `x` after the writes `bs` at offsets from 0. -/
def xAfter (bs : List AByte) : Block :=
  Mem.setBytes { xBlk with addr := some 4096, exposed := true, shared := true } 0 bs

theorem shared_x (bs : List AByte) (a : Nat) (ha : 4096 ≤ a ∧ a < 4100) :
    Mem.SharedAt ((mem1 xBlk).update 0 (xAfter bs)) a 0 (xAfter bs) 4096 := by
  refine ⟨by simp [Mem.update], rfl, rfl, rfl, rfl, ha.1, by simp [xAfter, Mem.setBytes, xBlk]; omega⟩

theorem update_update (m : Mem) (b : BlockId) (x y : Block) : (m.update b x).update b y = m.update b y := by
  unfold Mem.update
  congr 1
  funext b'
  by_cases h : b' = b <;> simp [h]

theorem setBytes_snoc (B : Block) (bs : List AByte) (k : Nat) (x : AByte) (hk : bs.length = k) :
    Mem.setBytes (Mem.setBytes B 0 bs) k [x] = Mem.setBytes B 0 (bs ++ [x]) := by
  unfold Mem.setBytes
  refine congrArg (fun c => { B with contents := c }) (funext fun j => ?_)
  simp only [Nat.zero_le, true_and, Nat.zero_add, List.length_append, List.length_cons, List.length_nil,
    Nat.sub_zero, hk]
  by_cases h1 : j < k
  · simp [h1, show j < k + 1 by omega, show ¬ (k ≤ j) by omega, List.getElem?_append_left (by omega : j < bs.length)]
  · by_cases h2 : j = k
    · subst h2; simp [hk]
    · simp [h1, show ¬ j < k + 1 by omega]

theorem write_x (bs : List AByte) (a : Nat) (v : BitVec 8) (hl : bs.length = a - 4096) :
    ((mem1 xBlk).update 0 (xAfter bs)).update 0 (Mem.setBytes (xAfter bs) (a - 4096) [.int v]) =
      (mem1 xBlk).update 0 (xAfter (bs ++ [.int v])) := by
  rw [update_update, xAfter, setBytes_snoc _ _ _ _ hl]; rfl

theorem cand_x : Mem.IntToPtr ((mem1 xBlk).update 0 (xAfter [.int 7, .int 0, .int 0, .int 0])) 4096 (.blk 0 0 .whole) := by
  have hc : Mem.Cand ((mem1 xBlk).update 0 (xAfter [.int 7, .int 0, .int 0, .int 0])) 4096 0
      (xAfter [.int 7, .int 0, .int 0, .int 0]) 4096 :=
    ⟨by simp [Mem.update], rfl, rfl, rfl, rfl, by decide, by simp [xAfter, Mem.setBytes, xBlk]⟩
  have := Mem.IntToPtr.one (v := 4096) hc fun b' blk' a' ⟨hb', _⟩ => by
    by_cases h : b' = 0
    · exact h
    · simp [Mem.update, mem1, h] at hb'
  simpa using this

/-- **The announcement is permitted** at the source: `x` becomes a live,
shared, exposed object holding `7, 0, 0, 0` at 4096, and the returned
address designates it. -/
theorem announce_source :
    ∃ m₁, Mem.EnvOps getSpec.imageArea Mem.empty announceOps m₁ ∧
      m₁.blocks 0 = some (xAfter [.int 7, .int 0, .int 0, .int 0]) ∧
      Mem.IntToPtr m₁ 4096 (.blk 0 0 .whole) ∧ ∀ cs es, OfAbi T cs es m₁ ptrTy.ty (.mk 64 4096) m₁.bumpAmb (.ptr (.blk 0 0 .whole)) := by
  have hcons : Mem.Consistent (mem1 xBlk) (fun _ => 4096) :=
    consistent_one xBlk 4096 (by decide) (by decide) (by decide) (fun _ h => by cases h)
  have h0 : mA = (mem1 xBlk).update 0 (xAfter []) := by
    simp only [mA, xAfter]; congr 1
  refine ⟨_, ?_, by simp [Mem.update], cand_x, fun _ _ => .ptr (fun f h => by cases h) cand_x⟩
  have hbd : Mem.Bounded (mem1 xBlk) (fun _ => 4096) := fun b blk hb => by
    by_cases h : b = 0
    · subst h; simp only [mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb; decide
    · simp [mem1, h] at hb
  refine .alloc (by decide) (fun _ _ h => h) (by rw [alloc_x]; rfl)
    ⟨Nat.mod_one _, by decide, by decide, ?_, ⟨_, by rw [alloc_x]; exact Mem.placement_of_bounded hcons hbd, rfl⟩⟩
    (by rw [alloc_x]; exact VerifiedCC.C.SemTestsR4.keeps_of_reveal (b := 0) (by simp [mem1]) hcons hbd rfl) ?_
  · intro b' blk' a' hne hb' _
    rw [alloc_x] at hb'
    by_cases h : b' = 0
    · exact absurd h hne
    · simp [mem1, h] at hb'
  · rw [alloc_x]
    change Mem.EnvOps _ mA _ _
    rw [h0]
    refine .write (shared_x [] 4096 (by decide)) (by writable_bytes) ?_
    rw [write_x [] 4096 7 rfl]
    refine .write (shared_x _ 4097 (by decide)) (by writable_bytes) ?_
    rw [write_x _ 4097 0 rfl]
    refine .write (shared_x _ 4098 (by decide)) (by writable_bytes) ?_
    rw [write_x _ 4098 0 rfl]
    refine .write (shared_x _ 4099 (by decide)) (by writable_bytes) ?_
    rw [write_x _ 4099 0 rfl]
    exact .nil

/-- **Without the announcement, the address has empty provenance**: in a
memory with no block of `x` (here none at all), the returned address
converts to a pointer of no object, so `*get()` is undefined. -/
theorem unannounced_no_provenance (p : Ptr) (h : Mem.IntToPtr Mem.empty 4096 p) : p = .addr 4096 := by
  cases h with
  | none => rfl
  | one hc => exact absurd hc.1 (by simp [Mem.empty])
  | two _ hc => exact absurd hc.1 (by simp [Mem.empty])

/-- The first return of `get` with the announcement is what `getSpec`
allows. -/
theorem announce_allowed :
    (getSpec.contract "get").allowed .c17 [.extCall "get" [] 0] [] [] Mem.empty.lastView Mem.empty.sharedView (.extRet getRet announceOps) := by
  simp [getSpec]

/-- The history counts only calls of `get` with no arguments: not a
return to the environment, a call of another function, or a call of
`get` with arguments. -/
theorem isGetCall_only (sn : Snapshot) :
    isGetCall (.retOut none sn) = false ∧ isGetCall (.extCall "put" [] 0) = false ∧
      isGetCall (.extCall "get" [.mk 64 1] 0) = false ∧ isGetCall (.extCall "get" [] 0) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- So the first call of `get` after other events, a callback's return
among them, is announced ... -/
theorem announce_after_callback (sn : Snapshot) :
    (getSpec.contract "get").allowed .c17
      [.extCall "put" [] 0, .callIn 0x10 [] [] 0 0, .retOut none sn, .extCall "get" [.mk 64 1] 0, .extCall "get" [] 0] [] [] Mem.empty.lastView Mem.empty.sharedView
      (.extRet getRet announceOps) := by
  simp only [getSpec, ite_true]
  split
  · rfl
  · rename_i h; exact absurd (Nat.le_of_ble_eq_true rfl) h

/-- ... and the second is not. -/
theorem second_get_unannounced (sn : Snapshot) :
    (getSpec.contract "get").allowed .c17 [.extCall "get" [] 0, .extRet getRet announceOps, .retOut none sn, .extCall "get" [] 0]
      [] [] Mem.empty.lastView Mem.empty.sharedView (.extRet getRet []) := by
  simp only [getSpec, ite_true]
  split
  · rename_i h; exact Bool.noConfusion (Nat.ble_eq_true_of_le h : false = true)
  · rfl

/-- **The announced return steps on**, with the pointer to `x` as the
call's value (`Step.extRet` decodes it after the operations). -/
theorem announce_step : ∃ fp m₂, Step L2 getSpec [.extCall "get" [] 0] (.wait [getFrame] Mem.empty)
    (some (.extRet getRet announceOps)) (.expr (.val (.ptr (.blk 0 0 .whole)) fp) .discard .stop SemTests.actA [] m₂) := by
  obtain ⟨m₁, hops, -, -, hofs⟩ := announce_source
  have hA : ∀ x, getSpec.area [.extCall "get" [] 0] x → getSpec.imageArea x :=
    fun _ h => h.elim id fun ⟨_, hc, _⟩ => by simp [activeCalls, ActiveCall.next] at hc
  exact ⟨_, _, .extRet announce_allowed (Proof.CStep.envOps_mono hA hops) (.val (hofs _ _)) .here
    (by simp [RetBreach, activeCalls, ActiveCall.next])⟩

/-- **Under `getSpec`, the unannounced return is the environment's
violation**: the step exists, and every step on that response goes to
`envWrong`, not to undefined behaviour of the units. -/
theorem unannounced_envBad (m : Mem) :
    Step L2 getSpec [.extCall "get" [] 0] (.wait [getFrame] m) (some (.extRet getRet [])) .envWrong ∧
      ∀ s', Step L2 getSpec [.extCall "get" [] 0] (.wait [getFrame] m) (some (.extRet getRet [])) s' →
        s' = .envWrong := by
  refine ⟨.envBad ⟨rfl, .inr ⟨m, .nil, .inr (.inl ?_)⟩⟩, fun s' h => ?_⟩
  · simp [ContractOK, getFrame, getSpec, announceOps, Mem.histView, histViewOf]
  · cases h with
    | extRet hal | extRetNoreturnUB hal => simp [getSpec, announceOps, Mem.histView, histViewOf] at hal
    | envBad => rfl
    | asmBad h => simp [AsmViolation] at h
    | envPlaceUB _ hc => simp [ContractOK, getFrame, getSpec, announceOps, Mem.histView, histViewOf] at hc

/-! ### The target side -/

open VerifiedCC.Target.Open VerifiedCC.Target.OpenTests

theorem byte_insert_same (m : DataMem) {a : Nat} (ha : a < 2 ^ 64) {v : BitVec 8} (hv : byte m a = some v) (x : Nat) :
    byte (m.insert (BitVec.ofNat 64 a) (UInt8.ofBitVec v)) x = byte m x := by
  by_cases h : x = a
  · subst h; rw [byte_insert_self m ha, hv]
  · exact byte_insert_ne m ha h v

/-- **The announcement is a listed operation sequence of the target's
environment** over loaded bytes `7, 0, 0, 0` at 4096 outside the
read-only data: the allocation is recorded, and every byte is as it
was. -/
theorem announce_target (I : Image) (m : DataMem) (h : Heap)
    (hm : byte m 4096 = some 7 ∧ byte m 4097 = some 0 ∧ byte m 4098 = some 0 ∧ byte m 4099 = some 0)
    (hro : ∀ x, 4096 ≤ x → x < 4100 → ¬ I.base.ReadOnlyAt x) :
    ∃ m', Ops I m h announceOps m' ((4096, 4100) :: h) ∧ ∀ x, byte m' x = byte m x := by
  obtain ⟨h0, h1, h2, h3⟩ := hm
  let m₁ := m.insert (BitVec.ofNat 64 4096) (UInt8.ofBitVec 7)
  have e₁ := byte_insert_same m (a := 4096) (by decide) h0
  let m₂ := m₁.insert (BitVec.ofNat 64 4097) (UInt8.ofBitVec 0)
  have e₂ := byte_insert_same m₁ (a := 4097) (by decide) (by rw [e₁]; exact h1)
  let m₃ := m₂.insert (BitVec.ofNat 64 4098) (UInt8.ofBitVec 0)
  have e₃ := byte_insert_same m₂ (a := 4098) (by decide) (by rw [e₂, e₁]; exact h2)
  let m₄ := m₃.insert (BitVec.ofNat 64 4099) (UInt8.ofBitVec 0)
  have e₄ := byte_insert_same m₃ (a := 4099) (by decide) (by rw [e₃, e₂, e₁]; exact h3)
  refine ⟨m₄, ?_, fun x => by rw [e₄, e₃, e₂, e₁]⟩
  refine .alloc (fun x hx hx' => ⟨?_, hro x hx hx'⟩) ?_
  · have : x = 4096 ∨ x = 4097 ∨ x = 4098 ∨ x = 4099 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]
  · refine .write (by simp [h0]) (.write (by rw [e₁, h1]; rfl) (.write (by rw [e₂, e₁, h2]; rfl)
      (.write (by rw [e₃, e₂, e₁, h3]; rfl) .nil)))

end VerifiedCC.Target.ForeignStaticTests
