/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Top.Realize

/-!
# Responses to `malloc` and `free` along a path

`GBase.exec_of_respond` (`TrackerTheorems/Top/Realize.lean`) asks for a
response at each waiting state of `main`'s derivation. For `putchar` and
`getchar` the response is the contract's own (`putW_good`, `getW_good`).
For `malloc` the contract leaves the placement to the environment, and a
placement exists only where there is room. So the row's waiting state
carries the room as a witness (`MallocRoom`): a nonzero request, a
16-aligned nonzero address, the memory after the allocation there
(`Mem.EnvOps` of `[.alloc p n]`, which holds the placement conditions,
`ValidAddr` and `KeepsBound`), and the pointer the address converts to
in it (`Mem.IntToPtr`). `main`'s derivation proves it at each call of
`malloc` (its `Wt`). For `free` the response's one operation releases
the environment's heap block at the argument's address (`FreeRoom`).
From each, `mallocW_good` and `freeW_good` give the response, which keeps
`Good` (with the witness `0` the return leaves no announcement in the
range below it, `Mem.not_envMeets_zero`).

`ExtWait sym` is the waiting state of a call of `sym` as the external-call
rules (`TrackerTheorems/VCG/CallExt.lean`, PR3b) leave it, under the same
name: a pending call whose operand is the whole hole, and the call the
last event of the trace.
-/

namespace TrackerTheorems.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common VerifiedCC.Proof.CallSpec

/-- **A state waiting in a call of `sym`**, the call's operand the whole
hole and the call the last event of the trace (PR3b's `ExtWait`). -/
def ExtWait (sym : String) (c : State × List Event) : Prop :=
  (∃ args hist rt fp c' k a stk m, c.1 = .wait (.pending sym args hist rt (.hole fp) c' k a :: stk) m) ∧
    ∃ p args sp, c.2 = p ++ [.extCall sym args sp]

abbrev MallocWait := ExtWait "malloc"
abbrev FreeWait := ExtWait "free"

/-- A state waiting in a call of a function of `W.libc` waits in a
pending call of the world's library. -/
theorem extWait_callW {W : World} {fn : LibFn} (hW : fn ∈ W.libc) {c : State × List Event} (h : ExtWait fn.name c) :
    CallW W c := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, hs⟩, p, args, sp, hp⟩ := h
  exact ⟨⟨_, _, _, _, _, _, _, _, _, _, hs⟩, p, fn.name, _, _, [], by simpa using hp, ⟨fn, hW, rfl⟩, by simp⟩

theorem mallocWait_callW {W : World} (hW : LibFn.malloc ∈ W.libc) {c : State × List Event} (h : MallocWait c) :
    CallW W c := extWait_callW hW h

theorem freeWait_callW {W : World} (hW : LibFn.free ∈ W.libc) {c : State × List Event} (h : FreeWait c) :
    CallW W c := extWait_callW hW h

/-- **Room for the `malloc` call the state waits in**, in the environment
`E`: the request `n` is nonzero, and some nonzero 16-aligned address `p`
has the allocation of `n` bytes there (`Mem.EnvOps` of `[.alloc p n]`
outside `E`'s area, to `m₁`), where `p` converts to a pointer; the
call's result is a pointer to an object type. -/
def MallocRoom (E : EnvSpec) (c : State × List Event) : Prop :=
  ∃ n : BitVec 64, ∃ hist rt fp c' k a stk m q,
    c.1 = .wait (.pending "malloc" [.mk 64 n] hist rt (.hole fp) c' k a :: stk) m ∧
    rt.ty.nonAtomic = .pointer q ∧ (∀ f, q.ty ≠ .function f) ∧ n ≠ 0 ∧
    ∃ p : BitVec 64, p ≠ 0 ∧ p.toNat % 16 = 0 ∧
      ∃ m₁, m.EnvOps (E.area c.2) [.alloc p.toNat n.toNat] m₁ ∧ ∃ r, m₁.IntToPtr p r

/-- **The block the `free` call the state waits in releases**: its
argument is an address `x`, the result `void`, and `x` is null or the
address of a live block of the environment's heap. -/
def FreeRoom (c : State × List Event) : Prop :=
  ∃ x : BitVec 64, ∃ hist rt fp c' k a stk m,
    c.1 = .wait (.pending "free" [.mk 64 x] hist rt (.hole fp) c' k a :: stk) m ∧ rt.ty.nonAtomic = .void ∧
    (x = 0 ∨ ∃ b blk, m.blocks b = some blk ∧ blk.alive ∧ blk.owner = .envHeap ∧ blk.addr = some x.toNat)

/-- No announcement meets the range below a call out of witness `0`. -/
theorem not_retBreach_zero {p : List Event} {f : String} {args : List AbiVal} (m : Mem) :
    ¬ RetBreach (p ++ [.extCall f args 0]) m := by
  unfold RetBreach activeCalls
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, ActiveCall.next]
  split
  · rename_i h; split at h
    · cases h; exact Mem.not_envMeets_zero _ _
    · cases h
  · exact id

/-- **At a wait in `malloc` with room, the allocation there goes on**,
and keeps `Good`, for `malloc`'s contract: `malloc` is no output
function, so its response fails no output call. -/
theorem mallocW_good {L : Linked} {E : EnvSpec} {c : State × List Event}
    (hE : E.contract "malloc" = Libc.malloc) (hw : MallocWait c) (hroom : MallocRoom E c) (hg : Good c) :
    ∃ l c', (openLTS L E).step c l c' ∧ ¬ (c' = c ∧ l = none) ∧ ¬ (openLTS L E).envBad c' ∧ Good c' := by
  obtain ⟨-, p, args, sp, hp⟩ := hw
  obtain ⟨n, hist, rt, fp, c', k, a, fs, m, q, hs, hrt, hq, hn, x, hx0, hx16, m₁, hops, r, hr⟩ := hroom
  rcases c with ⟨s, lg⟩
  simp only at hs hp hops; subst hs; subst hp
  have hsp : sp = 0 := hg.1.2 _ _ _ (List.mem_append_right _ (List.mem_singleton_self _))
  subst hsp
  have hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = false := by
    revert hrt; cases rt.ty <;> simp [retInMem, CType.nonAtomic]
  have hof : ExtRetVal L m₁ a rt (some (.mk 64 x)) m₁.bumpAmb (.ptr r) := by
    unfold ExtRetVal; simp only [hrm, Bool.false_eq_true, ↓reduceIte, hrt]; exact .val (OfAbi.ptr hq hr)
  have hscan : ∀ v ops, (scan (stk [] (p ++ [.extCall "malloc" args 0])) [.extRet v ops]).2 = false := by
    intro v ops; rw [stk_append]; rfl
  refine ⟨some (.extRet _ _), (_, _),
    ⟨.extRet (r := some (.mk 64 x)) (ops := [.alloc x.toNat n.toNat]) ?_ hops hof .here (not_retBreach_zero _), rfl⟩,
    by simp, by simp [openLTS], trOK_snoc hg.1 (hscan _ _) (fun _ _ _ he => by cases he), trivial⟩
  rw [hE]; exact ⟨n, rfl, x, _, rfl, .inr ⟨hn, hx0, hx16, rfl⟩⟩

/-- **At a wait in `free`, the release goes on**, and keeps `Good`, for
`free`'s contract: no operation for a null argument, else the release of
the environment's heap block at its address. -/
theorem freeW_good {L : Linked} {E : EnvSpec} {c : State × List Event}
    (hE : E.contract "free" = Libc.free) (hw : FreeWait c) (hroom : FreeRoom c) (hg : Good c) :
    ∃ l c', (openLTS L E).step c l c' ∧ ¬ (c' = c ∧ l = none) ∧ ¬ (openLTS L E).envBad c' ∧ Good c' := by
  obtain ⟨-, p, args, sp, hp⟩ := hw
  obtain ⟨x, hist, rt, fp, c', k, a, fs, m, hs, hrt, hx⟩ := hroom
  rcases c with ⟨s, lg⟩
  simp only at hs hp; subst hs; subst hp
  have hsp : sp = 0 := hg.1.2 _ _ _ (List.mem_append_right _ (List.mem_singleton_self _))
  subst hsp
  have hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = false := by
    revert hrt; cases rt.ty <;> simp [retInMem, CType.nonAtomic]
  have hof : ∀ m', ExtRetVal L m' a rt none m' .void := fun m' => by
    unfold ExtRetVal; simp only [hrm, Bool.false_eq_true, ↓reduceIte, hrt]; exact .void
  have hscan : ∀ v ops, (scan (stk [] (p ++ [.extCall "free" args 0])) [.extRet v ops]).2 = false := by
    intro v ops; rw [stk_append]; rfl
  by_cases h0 : x = 0
  · refine ⟨some (.extRet _ _), (_, _),
      ⟨.extRet (r := none) (ops := []) ?_ .nil (hof m) .here (not_retBreach_zero _), rfl⟩,
      by simp, by simp [openLTS], trOK_snoc hg.1 (hscan _ _) (fun _ _ _ he => by cases he), trivial⟩
    rw [hE]; exact ⟨x, rfl, _, rfl, .inl ⟨h0, rfl⟩⟩
  · obtain ⟨b, blk, hb, hal, how, had⟩ := hx.resolve_left h0
    refine ⟨some (.extRet _ _), (_, _),
      ⟨.extRet (r := none) (ops := [.free x.toNat]) ?_ (.free hb hal how had .nil) (hof _) .here
        (not_retBreach_zero _), rfl⟩,
      by simp, by simp [openLTS], trOK_snoc hg.1 (hscan _ _) (fun _ _ _ he => by cases he), trivial⟩
    rw [hE]; exact ⟨x, rfl, _, rfl, .inr ⟨h0, rfl⟩⟩

/-- In a world that lists `malloc`, its contract is `malloc`'s
(`mallocW_good`'s premise). -/
theorem envOf_malloc {W : World} {S : Linked} {syms : String → Nat} {A : Nat → Prop} (h : LibFn.malloc ∈ W.libc) :
    (envOf W S syms A).contract "malloc" = Libc.malloc := by
  show ((LibFn.ofName? LibFn.malloc.name).bind _).getD _ = _
  rw [LibFn.ofName?_name]
  simp only [Option.bind_some, LibFn.contract?, h, ↓reduceIte, Option.getD_some]

/-- In a world that lists `free`, its contract is `free`'s
(`freeW_good`'s premise). -/
theorem envOf_free {W : World} {S : Linked} {syms : String → Nat} {A : Nat → Prop} (h : LibFn.free ∈ W.libc) :
    (envOf W S syms A).contract "free" = Libc.free := by
  show ((LibFn.ofName? LibFn.free.name).bind _).getD _ = _
  rw [LibFn.ofName?_name]
  simp only [Option.bind_some, LibFn.contract?, h, ↓reduceIte, Option.getD_some]

end TrackerTheorems.Top
