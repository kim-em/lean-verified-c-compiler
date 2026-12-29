/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallExt
import TrackerTheorems.VCG.EnvMem
import TrackerTheorems.VCG.HeapPtr
import TrackerTheorems.Logic.Putchar
import TrackerTheorems.Logic.OutWait
import TrackerTheorems.Top.Outcome

/-!
# Calls of `malloc`, `free`, `putchar` and `getchar`

The rules of `TrackerTheorems/VCG/CallExt.lean` for the C library's
contracts (`VerifiedCCSpec/C/Libc.lean`, `VerifiedCCSpec/C/Libc/Alloc.lean`).

* `reach_mallocG`: `malloc(n)`, `0 < n`, returns a fresh block of the
  environment's heap (`HeapBlk`): live, `n` bytes, at a nonzero address
  that is a multiple of 16, its range of `n` bytes disjoint from the
  range of every block whose lifetime overlaps (`ValidAddr`; so its
  base differs from every other live block's of positive size), live in
  the trace (`Libc.mallocLive`, which `free` asks). Its value is a
  pointer to the block (`HeapPtr`): `.blk b 0 .whole`, or, when an
  exposed object ends exactly at the address, the ambiguous pointer
  between that object's end and the block (`Mem.IntToPtr.two`). An
  admissible access through the still-unresolved returned pointer
  resolves it to the new block. Other uses can commit it to the lower
  object first: a comparison, say (`SameObj.ambFirst`). `malloc(0)`
  returns the null pointer and changes no block (`MallocRet`).
* `reach_freeG`: `free(p)`, for `p` null or a `HeapPtr` to the start of
  a live `malloc` block (`HeapLive`, live in the trace), returns. For
  `p` non-null the block is dead and every other block unchanged; for
  null, every block is unchanged (`FreeRet`).
* `reach_putcharSG`: `putchar(c)` in a world whose units read `stdout`
  (`Libc.putcharS`, the nauty worlds'), the bytes of `stdout` settled
  (`ReadsSettled`): as `reach_putcharG`, the operations outputs and
  reads of `stdout` (`PutcharSRes`).
* `reach_putcharG`, `reach_getcharG`: `putchar(c)` and `getchar()`
  return an `int` (`PutcharRes`, `GetcharRes`: the byte written or
  read, or `EOF`) and change no block (`extMem`).

Each rule says what follows a successful return: a call may also
wait for ever or meet an environment's violation of the contract
(`Reach.wait`). Its continuation gets the memory after the call as an
explicit function of the memory of the call (`mallocMem`, `mallocMem0`,
`freeMem`, `freeMem0`, `extMem`), at the call's actual record and home
(with its `ExtCallOK`, so that a later call of the same function agrees
with it), `MemOK` of it, and `Kept`.

Two premises on the memory of the call are explicit, not yet proved
of every reachable state: `malloc`'s `FreshAmb` (the next ambiguity id
has no choice) and `NoEmptyExposed` (no live exposed object is empty).
`free`'s premise on the memory is the heap invariant (`HeapOK`, Reach.lean:
no live block of the environment's heap is empty, and each is at a
nonzero address live in the trace), which an invariant `I` carries
(`HeapInv`, `IKeep.heap`): the units' own changes keep it (`heapOK_step`,
HeapKeep.lean), `malloc`'s return keeps it at the trace with its events
(`heapOK_malloc`), `free`'s return gives its continuation no live block
at the freed address (`NoHeapAt`, so `heapOK_freeEvs` applies), and it
holds at the program's entry when the entry's environment operations
allocate nothing (`heapOK_entry`: from `InitMem`, with `Libc.NoAllocs`).

Only a call that is the whole expression is covered here; calls nested
in operands are a later step.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open TrackerTheorems.Run

/-! ### The trace of the heap -/

section
open VerifiedCC.C.Libc

/-- `heapOps` of a trace extended by events that do not start with a
return: the two parts' operations. -/
theorem heapOps_append (log t : List Event) (ht : ∀ r ops t', t ≠ .extRet r ops :: t') :
    heapOps (log ++ t) = heapOps log ++ heapOps t := by
  induction log using heapOps.induct with
  | case1 => simp [heapOps]
  | case2 a sp r ops rest ih => simp [heapOps, ih]
  | case3 e rest hne ih =>
    rw [List.cons_append, heapOps.eq_3, heapOps.eq_3 e rest hne, ih, List.append_assoc]
    intro a sp r ops l' he hl
    cases rest with
    | nil => exact ht r ops l' (by simpa using hl)
    | cons x rest' =>
      simp at hl; obtain ⟨rfl, rfl⟩ := hl; exact hne a sp r ops rest' he rfl

/-- **`malloc`'s block is live in the trace** after its call and return. -/
theorem mallocLive_malloc (log : List Event) (args : List AbiVal) (sp : Nat) (r : Option AbiVal) (p n : Nat) :
    mallocLive (log ++ [.extCall "malloc" args sp, .extRet r [.alloc p n]]) p = true := by
  rw [mallocLive, heapOps_append _ _ (by intro r ops t' h; cases h)]
  simp [heapOps, atBase]

/-- **`free`'s block is not live in the trace** after its call and return. -/
theorem mallocLive_free (log : List Event) (args : List AbiVal) (sp : Nat) (p : Nat) :
    mallocLive (log ++ [.extCall "free" args sp, .extRet none [.free p]]) p = false := by
  rw [mallocLive, heapOps_append _ _ (by intro r ops t' h; cases h)]
  simp [heapOps, atBase, evOps]

/-- **Events that touch no allocation at `p`** keep whether `p` is live in
the trace. -/
theorem mallocLive_append {log evs : List Event} {p : Nat} (ht : ∀ r ops t', evs ≠ .extRet r ops :: t')
    (hn : ∀ x ∈ heapOps evs, atBase p x.2 = false) : mallocLive (log ++ evs) p = mallocLive log p := by
  rw [mallocLive, mallocLive, heapOps_append _ _ ht, List.reverse_append, List.find?_append]
  rw [List.find?_eq_none.mpr (by intro x hx; simpa using hn x (List.mem_reverse.mp hx))]
  simp
end

/-! ### The contracts -/

theorem malloc_retOnly : RetOnly Libc.malloc := by
  intro _ _ _ _ _ _ ev h
  obtain ⟨_, -, p, ops, rfl, -⟩ := h
  exact ⟨_, _, rfl⟩

theorem malloc_retPlaces : RetPlaces Libc.malloc := by
  intro _ _ _ _ _ _ r ops h A m
  obtain ⟨_, -, p, ops', he, hc⟩ := h
  cases he
  apply not_placeFail_of_noRead
  rcases hc with ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> simp

theorem malloc_preAlways : PreAlways Libc.malloc := fun _ _ _ _ => trivial

end VerifiedCC.Logic.VCG

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open TrackerTheorems.Run

/-- **A live block of the environment's heap** (as `EnvOps.alloc` makes
it): live, of `n` bytes, an object of the environment's heap at address
`p`, exposed and shared with the environment, of no declared type (so
that a contract sees it writable, `Block.viewKind`). Stores keep it
(`HeapLive.update`); `free` asks it. -/
def HeapLive (M : Mem) (b : BlockId) (n p : Nat) : Prop :=
  ∃ blk, M.blocks b = some blk ∧ blk.alive = true ∧ blk.size = n ∧ blk.kind = .object true ∧
    blk.owner = .envHeap ∧ blk.addr = some p ∧ blk.exposed = true ∧ blk.shared = true ∧
    blk.ty = .unknown

/-- **A live block of the environment's heap is not at address 0**, under
the heap invariant. -/
theorem HeapLive.ne_zero {M : Mem} {b : BlockId} {n p : Nat} (h : HeapLive M b n p) {log : List Event}
    (hH : HeapOK M log) : p ≠ 0 := by
  obtain ⟨blk, hb, hal, -, -, ho, ha, -⟩ := h
  obtain ⟨y, hy, -, hy0⟩ := hH.2 b blk hb hal ho
  rw [ha] at hy; cases hy; exact hy0

/-- A store of new contents into a block keeps `HeapLive`. -/
theorem HeapLive.update {M : Mem} {b : BlockId} {n p : Nat} (h : HeapLive M b n p) {blk : Block}
    (hb : M.blocks b = some blk) (cs : Nat → AByte) : HeapLive (M.update b { blk with contents := cs }) b n p := by
  obtain ⟨blk', hb', hal, hsz, hk, ho, ha, he, hsh, hty⟩ := h
  rw [hb] at hb'; cases hb'
  exact ⟨{ blk with contents := cs }, by simp [Mem.update], hal, hsz, hk, ho, ha, he, hsh, hty⟩

/-- **The block `malloc` returned** (`EnvOps.alloc`): a live block of the
environment's heap (`HeapLive`), its contents indeterminate. -/
def HeapBlk (M : Mem) (b : BlockId) (n p : Nat) : Prop :=
  HeapLive M b n p ∧ ∀ blk, M.blocks b = some blk → ∀ i, blk.contents i = .undef

/-- **The memory after a call of `malloc` that allocates `n` bytes at
`p`**, from the memory `M` of the call: the call recorded
(`Mem.recordExt`, of home `h` and record `c`) and its view pushed, the
allocation (`Mem.EnvOps.alloc`, `envAlloc`), the conversion of the
returned address (`Mem.bumpAmb`), the view popped. -/
def mallocMem (M : Mem) (h : Nat) (c : ExtCall) (n p : Nat) : Mem :=
  (envAlloc ((M.recordExt "malloc" h c).pushView) n p).bumpAmb.popView

/-- **The memory after a call of `malloc(0)`.** -/
def mallocMem0 (M : Mem) (h : Nat) (c : ExtCall) : Mem :=
  ((M.recordExt "malloc" h c).pushView).bumpAmb.popView

/-- **What `malloc(n)` returns**, from the memory `m₀` of the call: for
`n = 0`, the null pointer and no block; otherwise a pointer `v` to
(`HeapPtr`) the new block `m₀.next` (`HeapBlk`) at `p`, nonzero and a
multiple of 16. The other blocks are `m₀`'s. `M` is the memory after
the call, of home `h` and record `c` (`mallocMem`, `mallocMem0`). The
pointer is exactly the conversion of `p` in the memory of the
allocation (`Mem.IntToPtr`): the block pointer, or the ambiguity of the
issued identifier `m₀.ambNext` between an object ending at `p` and the
new block. -/
def MallocRet (m₀ : Mem) (h : Nat) (c : ExtCall) (n p : BitVec 64) (v : Val) (M : Mem) : Prop :=
  (n = 0 ∧ p = 0 ∧ v = .ptr (.addr 0) ∧ M.blocks = m₀.blocks ∧ M = mallocMem0 m₀ h c) ∨
  (n ≠ 0 ∧ p ≠ 0 ∧ p.toNat % 16 = 0 ∧
    (∃ q, v = .ptr q ∧ HeapPtr M q m₀.next ∧
      (envAlloc ((m₀.recordExt "malloc" h c).pushView) n.toNat p.toNat).IntToPtr p q ∧
      (q = .blk m₀.next 0 .whole ∨ ∃ b₁, b₁ ≠ m₀.next ∧ q = .amb b₁ m₀.next m₀.ambNext .whole)) ∧
    HeapBlk M m₀.next n.toNat p.toNat ∧ (∀ b, b ≠ m₀.next → M.blocks b = m₀.blocks b) ∧
    M = mallocMem m₀ h c n.toNat p.toNat)

/-- **The address `malloc(n)` may return** (`Libc.malloc`): 0 for
`n = 0`, otherwise nonzero and a multiple of 16. -/
def MallocAddr (n p : BitVec 64) : Prop :=
  (n = 0 ∧ p = 0) ∨ (n ≠ 0 ∧ p ≠ 0 ∧ p.toNat % 16 = 0)

/-- **Where an allocation of `n` bytes at `p` may be placed**, from the
memory `M` of the waiting call (`Mem.EnvOps.alloc`): no byte in the
environment's reserved area `A`, and a valid address for the new block
(`ValidAddr`: in range, aligned, apart from every block whose lifetime
overlaps), and the memory after the allocation still has a bounded
placement if `M` had one (`KeepsBound`). These are the placement
conditions `Mem.EnvOps.alloc` puts on the response (`envOps_alloc`)
for an allocation whose size is already known to be positive, as in
`reach_mallocG`'s branch for `n ≠ 0`; `0 < n` is not among them. -/
def MallocPlaced (A : Nat → Prop) (M : Mem) (n p : Nat) : Prop :=
  (∀ i, i < n → ¬ A (p + i)) ∧ ValidAddr (M.alloc n 1 .unknown (.object true) .envHeap false).1 M.next (envBlk M n) p ∧
    KeepsBound M (envAlloc M n p)

/-- The events of a call of `malloc(n)` returning `p`. -/
def mallocEvs (n p : BitVec 64) (sp : Nat) : List Event :=
  [.extCall "malloc" [.mk 64 n] sp, .extRet (some (.mk 64 p)) (if n = 0 then [] else [.alloc p.toNat n.toNat])]

/-! ### The heap invariant across the calls' events and changes -/

/-- **Events that announce and free nothing keep the heap invariant**,
when they do not begin with a response (`extRet`): an `extCall`, a whole
`putchar` or `getchar` call with its response, a volatile access. -/
theorem heapOK_append {m : Mem} {log evs : List Event} (ht : ∀ r ops t', evs ≠ .extRet r ops :: t')
    (hn : ∀ y ∈ Libc.heapOps evs, ∀ a, Libc.atBase a y.2 = false) (h : HeapOK m log) : HeapOK m (log ++ evs) :=
  ⟨h.1, fun b blk hb ha ho => by
    obtain ⟨x, hx, hl⟩ := h.2 b blk hb ha ho
    exact ⟨x, hx, by rw [mallocLive_append ht fun y hy => hn y hy x]; exact hl.1, hl.2⟩⟩

/-- **`malloc`'s block is live in the trace** after the call's events
(`mallocEvs`), for a non-empty allocation. -/
theorem mallocLive_mallocEvs (log : List Event) {n p : BitVec 64} (sp : Nat) (hn : n ≠ 0) :
    Libc.mallocLive (log ++ mallocEvs n p sp) p.toNat = true := by
  simp only [mallocEvs, hn, ↓reduceIte]
  exact mallocLive_malloc log _ sp _ p.toNat n.toNat

/-- **`malloc`'s events keep the heap invariant** of any memory: they
announce at most the returned address, which is then live in the trace. -/
theorem heapOK_mallocEvs {m : Mem} {log : List Event} (n p : BitVec 64) (sp : Nat) (h : HeapOK m log) :
    HeapOK m (log ++ mallocEvs n p sp) := by
  refine ⟨h.1, fun b blk hb ha ho => ?_⟩
  obtain ⟨x, hx, hl, hx0⟩ := h.2 b blk hb ha ho
  refine ⟨x, hx, ?_, hx0⟩
  by_cases e : n ≠ 0 ∧ x = p.toNat
  · obtain ⟨hn, rfl⟩ := e; exact mallocLive_mallocEvs log sp hn
  · rw [mallocLive_append (by intro r ops t' h; cases h)]
    · exact hl
    · intro y hy
      by_cases hn : n = 0
      · simp [mallocEvs, Libc.heapOps, hn] at hy
      · simp [mallocEvs, Libc.heapOps] at hy
        obtain ⟨_, ⟨-, rfl⟩, rfl⟩ := hy
        simp only [Libc.atBase, beq_eq_false_iff_ne]
        exact fun h' => e ⟨hn, h'.symm⟩

/-- **`malloc`'s change of memory keeps the heap invariant** at a trace
in which its block's address is live (`mallocLive_mallocEvs`): the new
block is not empty, at a nonzero address; every other block is as it
was. -/
theorem heapOK_malloc {m₀ M : Mem} {h : Nat} {c : ExtCall} {n p : BitVec 64} {v : Val} {log : List Event}
    (hr : MallocRet m₀ h c n p v M) (hl : n ≠ 0 → Libc.mallocLive log p.toNat = true) :
    HeapOK m₀ log → HeapOK M log := by
  intro hH
  rcases hr with ⟨-, -, -, hbl, -⟩ | ⟨hn, hp, -, -, ⟨⟨blk₀, hb₀, -, hsz, -, -, ha₀, -⟩, -⟩, hold, -⟩
  · exact (HeapSame.of_blocks hbl).ok hH
  · have hn' : 0 < n.toNat := by
      rcases Nat.eq_zero_or_pos n.toNat with e | e
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using e)) hn
      · exact e
    have hp' : p.toNat ≠ 0 := fun e => hp (BitVec.eq_of_toNat_eq (by simpa using e))
    refine ⟨fun b blk hb ha ho => ?_, fun b blk hb ha ho => ?_⟩
    · by_cases e : b = m₀.next
      · subst e; rw [hb₀] at hb; cases hb; rw [hsz]; exact hn'
      · rw [hold b e] at hb; exact hH.1 b blk hb ha ho
    · by_cases e : b = m₀.next
      · subst e; rw [hb₀] at hb; cases hb; exact ⟨_, ha₀, hl hn, hp'⟩
      · rw [hold b e] at hb; exact hH.2 b blk hb ha ho

/-- No block of `m` is at address 0, so the conversion of 0 is the null
pointer. -/
theorem intToPtr_zero {m : Mem} {q : Ptr} (hm : MInv m) (h : m.IntToPtr 0 q) : q = .addr 0 := by
  have hno : ∀ b blk a, ¬ Cand m (0 : BitVec 64).toNat b blk a := by
    rintro b blk a ⟨hb, -, -, -, ha, hle, -⟩
    obtain ⟨pl, hpl, -⟩ := hm.consistent
    obtain ⟨-, hpos, -, hpa⟩ := hpl b blk hb
    have := hpa a ha
    simp at hle; omega
  cases h with
  | none => rfl
  | one hc => exact (hno _ _ _ hc).elim
  | two _ hc => exact (hno _ _ _ hc).elim

/-- Pure arguments' values name only ambiguities memory holds: integers,
and pointers a pure expression evaluates to (`ptrVal_held`). -/
theorem argVals_held {X : Ctx} {m : Mem} :
    ∀ {es : List Ast.Expr} {vs : List Val}, argVals X m es = some vs →
      ∀ b₁ b₂ j, ValsAmb vs b₁ b₂ j → m.AmbAt b₁ b₂ j
  | [], vs, h => by
    simp only [argVals, Option.some.injEq] at h; subst h
    rintro _ _ _ ⟨_, hw, -⟩; cases hw
  | e :: es, vs, h => by
    simp only [argVals] at h
    split at h
    · rename_i v vs' hv hvs
      cases h
      rintro b₁ b₂ j ⟨w, hw, ha⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · unfold argVal at hv
        split at hv
        · cases hv; simp [VerifiedCC.C.Val.HasAmb] at ha
        · simp only [Option.map_eq_some_iff] at hv
          obtain ⟨q, hq, rfl⟩ := hv
          obtain ⟨s, rfl⟩ := ha
          exact ptrVal_held _ hq _ _ _ _ rfl
      · exact argVals_held hvs b₁ b₂ j ⟨w, hw, ha⟩
    · cases h

/-- **Pure arguments' values may join the memory** (`argVals_held`). -/
theorem argVals_ambJoin {X : Ctx} {m : Mem} (hm : MemOK m) {es : List Ast.Expr} {vs : List Val}
    (h : argVals X m es = some vs) : AmbJoin m (ValsAmb vs) :=
  hm.ambJoin_held (argVals_held h)

theorem memOK_callMem {L : Linked} {a : Act} {m : Mem} {sym : String} {h : Nat} {fty : FunType} {es : Array Ast.Expr}
    {vs : List Val} (hm : MemOK m) (hv : AmbJoin m (ValsAmb vs) := by amb_none) :
    MemOK (callMem L a m sym h fty es vs) :=
  memOK_pushView (hm.recordExt _ _ _ hv)

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType} {cat : ValueCat}
  {l : SrcPos} {bg : BlockId} {vs : List Val} {c : ExprCont} {kk : Cont} {stk : List Frame}

/-- **A return of `malloc(n)` that its contract allows** (`reach_mallocG`'s
analysis): its events are `mallocEvs n p sp` for an address `p` the
contract may return (`MallocAddr`), the value and memory are `MallocRet`'s,
the placement is `MallocPlaced` for `n ≠ 0`, and the memory after the return is
sound and keeps the protected blocks `K`. The premises on `m₀` are
`reach_mallocG`'s. -/
theorem malloc_ret {m₀ : Mem} {n : BitVec 64} {t : QualType}
    (hrt : fty.ret.ty.nonAtomic = .pointer t) (hrf : ∀ g, t.ty ≠ .function g)
    (hab : ∀ abis, ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m₀ ((argTys es).zip vs) m₀ abis →
      abis = [.mk 64 n])
    (hok : MemOK m₀) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs) (hfa : m₀.choiceOf m₀.ambNext = none)
    (hz : NoEmptyExposed m₀)
    (hK : ∀ b, K b → b < m₀.next) (hKb : ∀ b blk, K b → m₀.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    {hh : Nat} {abis : List AbiVal} {sp : Nat} {r : Option AbiVal} {ops : List EnvOp} {m₁ m₂ : Mem} {v : Val}
    (hta : ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m₀ ((argTys es).zip vs) m₀ abis)
    (hal : Libc.malloc.allowed (L.profile a.unit).std (Event.eraseLog ((callMem L a m₀ "malloc" hh fty es vs).histView
          (log ++ [.extCall "malloc" abis sp]))) abis [] (callMem L a m₀ "malloc" hh fty es vs).lastView
        (callMem L a m₀ "malloc" hh fty es vs).sharedView (.extRet r ops))
    (hops : (callMem L a m₀ "malloc" hh fty es vs).EnvOps (E.area (log ++ [.extCall "malloc" abis sp])) ops m₁)
    (hof : OfAbiRet L (L.comps a.unit) (L.enums a.unit) m₁ fty.ret.ty.nonAtomic r m₂ v) :
    abis = [.mk 64 n] ∧ ∃ p, log ++ [.extCall "malloc" abis sp, .extRet r ops] = log ++ mallocEvs n p sp ∧
      MallocAddr n p ∧ MallocRet m₀ hh ⟨a.unit, fty, argTys es, vs⟩ n p v m₂.popView ∧
      (n ≠ 0 → MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp])) (callMem L a m₀ "malloc" hh fty es vs)
        n.toNat p.toNat) ∧
      MemOK m₂.popView ∧ (∀ q, v = .ptr q → AmbJoin m₂.popView (BytesAmb (ptrFrags q))) ∧
      Kept K m₀ m₂.popView := by
  obtain rfl := hab abis hta
  obtain ⟨n', hn', p, ops', he, hcase⟩ := hal
  simp only [List.cons.injEq, AbiVal.mk.injEq, and_true, true_and] at hn'
  subst hn'
  cases he
  rw [hrt] at hof
  obtain ⟨rfl, q, rfl, hq⟩ := ofAbiRet_ptr hof hrf
  have hok₁ := memOK_callMem (L := L) (a := a) (sym := "malloc") (h := hh) (fty := fty) (es := es) (vs := vs) hok (argVals_ambJoin hok hv)
  have hevs : log ++ [.extCall "malloc" [.mk 64 n] sp, .extRet (some (.mk 64 p)) ops] = log ++ mallocEvs n p sp := by
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨hn0, -, -, rfl⟩
    · simp [mallocEvs]
    · simp only [mallocEvs, ite_eq_right hn0]
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨hn0, hp0, hp16, rfl⟩
  · cases hops
    obtain rfl := intToPtr_zero hok₁.minv hq
    have hbl : ((callMem L a m₀ "malloc" hh fty es vs).bumpAmb.popView).blocks = m₀.blocks := rfl
    have hKt : Kept K m₀ (callMem L a m₀ "malloc" hh fty es vs).bumpAmb.popView := Kept.of_blocks hbl (Nat.le_refl _)
    exact ⟨rfl, 0, hevs, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl, rfl, hbl, rfl⟩, fun h0 => (h0 rfl).elim,
      memOK_popView (memOK_bumpAmb hok₁), fun q hq => by cases hq; exact AmbJoin.none (by
        intro _ _ _ h; obtain ⟨s, hs⟩ := BytesAmb.ptrFrags h; cases hs), hKt⟩
  · have hops' := hops
    obtain ⟨hpos, harea, hva, hkb, rfl⟩ := envOps_alloc hops
    have hq' := intToPtr_envAlloc hok₁.minv hz hpos hva rfl hq
    have hbl : ∀ b, ((envAlloc (callMem L a m₀ "malloc" hh fty es vs) n.toNat p.toNat).bumpAmb.popView).blocks b =
        if b = m₀.next then some { envBlk (callMem L a m₀ "malloc" hh fty es vs) n.toNat with
          addr := some p.toNat, exposed := true, shared := true } else m₀.blocks b := fun b => envAlloc_blocks b
    have hold : ∀ b, b ≠ m₀.next →
        ((envAlloc (callMem L a m₀ "malloc" hh fty es vs) n.toNat p.toNat).bumpAmb.popView).blocks b = m₀.blocks b := by
      intro b hb; rw [hbl, ite_eq_right hb]
    have hfr : m₀.blocks m₀.next = none := hok.minv.bounded _ (Nat.le_refl _)
    have hKt : Kept K m₀ (envAlloc (callMem L a m₀ "malloc" hh fty es vs) n.toNat p.toNat).bumpAmb.popView := by
      refine ⟨fun b blk' hb' => ?_, fun b blk hb => ?_, Nat.le_succ _⟩
      · by_cases e : b = m₀.next
        · subst e
          rw [hbl, ite_eq_left rfl] at hb'; cases hb'
          refine .inl ⟨fun hKn => Nat.lt_irrefl _ (hK _ hKn), ?_, .inl hfr⟩
          intro x hx b₀ blk₀ hK₀ hb₀' hax
          cases hx
          have hne : b₀ ≠ m₀.next := fun e => Nat.lt_irrefl _ (e ▸ hK _ hK₀)
          rw [hold _ hne] at hb₀'
          obtain ⟨hal₀, hsz₀⟩ := hKb _ _ hK₀ hb₀'
          obtain ⟨-, -, -, hdis, -⟩ := hva
          have hd := hdis b₀ blk₀ p.toNat hne (by rw [alloc_blocks_ne (m := callMem L a m₀ "malloc" hh fty es vs) hne]; exact hb₀') hax
            (by simp [lifetimesOverlap, hok.minv.died _ _ hb₀' hal₀])
          simp [envBlk] at hd
          omega
        · exact .inr ⟨blk', by rw [← hold _ e]; exact hb', rfl, fun _ => rfl⟩
      · have hne : b ≠ m₀.next := fun e => by rw [e, hfr] at hb; cases hb
        exact ⟨blk, by rw [hold _ hne]; exact hb⟩
    have hokE : MemOK (envAlloc (callMem L a m₀ "malloc" hh fty es vs) n.toNat p.toNat) :=
      hok₁.envOps hops' (by intro op hop a v; simp at hop; subst hop; simp)
    have hok₂ : MemOK (envAlloc (callMem L a m₀ "malloc" hh fty es vs) n.toNat p.toNat).bumpAmb.popView :=
      memOK_popView (memOK_bumpAmb hokE)
    have hH : HeapPtr (envAlloc (callMem L a m₀ "malloc" hh fty es vs) n.toNat p.toNat).bumpAmb.popView q m₀.next := by
      rcases hq' with rfl | ⟨b₁, hne, rfl⟩
      · exact .inl (by simp [Mem.norm]; rfl)
      · exact .inr ⟨rfl, b₁, _, hne, rfl, hfa⟩
    have hHB : HeapBlk (envAlloc (callMem L a m₀ "malloc" hh fty es vs) n.toNat p.toNat).bumpAmb.popView m₀.next
        n.toNat p.toNat := by
      refine ⟨⟨_, by rw [hbl, ite_eq_left rfl], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun blk hb => ?_⟩
      rw [hbl, ite_eq_left rfl] at hb; cases hb; exact fun _ => rfl
    exact ⟨rfl, p, hevs, .inr ⟨hn0, hp0, hp16⟩, .inr ⟨hn0, hp0, hp16, ⟨q, rfl, hH, hq, hq'⟩, hHB, hold, rfl⟩,
      fun _ => ⟨harea, hva, hkb⟩, hok₂, fun q' hq'' => by cases hq''; exact ambJoin_intToPtr hokE hq, hKt⟩
/-- **`malloc(n)`, the call** (C17 7.22.3.4; `Libc.malloc`), in the
open semantics: every execution makes the call; after a successful
return it goes on with what it returns (`MallocRet`), the trace
extended by the two events (`mallocEvs`), the new block's bytes outside
the environment's reserved area. `hIr` is asked only of addresses the
contract may return (`MallocAddr`). The invariant `I` is kept by the call's
change of memory (`Kept`, as the new block has an address apart from
the protected blocks'), and by the two events (`hIc`, `hIr`).

The premises on `m₀` beyond `MemOK`: `FreshAmb`, no choice recorded for
the next ambiguity identifier, and `NoEmptyExposed`, no live exposed
empty object, so that the address returned is ambiguous only with an
object ending there. Both hold in the states the semantics reaches from
a program the intake admits; that is the separate reachable-state
invariant task, which discharges them. -/
theorem reach_mallocG {m₀ : Mem} {n : BitVec 64} {t : QualType} (hc : NotAsm c)
    (hE : E.contract "malloc" = Libc.malloc) (hk : ExtOK L E a "malloc" fty bg es vs m₀)
    (hrt : fty.ret.ty.nonAtomic = .pointer t) (hrf : ∀ g, t.ty ≠ .function g)
    (hab : ∀ abis, ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m₀ ((argTys es).zip vs) m₀ abis →
      abis = [.mk 64 n])
    (hok : MemOK m₀) (hfa : m₀.choiceOf m₀.ambNext = none) (hz : NoEmptyExposed m₀)
    (hK : ∀ b, K b → b < m₀.next) (hKb : ∀ b blk, K b → m₀.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    (hIK : IKeep I K) (hI : I (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk m₀, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "malloc" [.mk 64 n] sp]))
    (hIr : ∀ s sp hh p, MallocAddr n p →
      (n ≠ 0 → MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp])) (callMem L a m₀ "malloc" hh fty es vs)
        n.toNat p.toNat) →
      I (s, log) → I (s, log ++ mallocEvs n p sp))
    (hW : ∀ c', MallocW c' → W c')
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (h : ∀ sp hh p v M fp, Reads fp → (∃ t knr, ExtCallOK L E m₀ a.unit "malloc" fty (argTys es) vs hh t knr) →
      MallocRet m₀ hh ⟨a.unit, fty, argTys es, vs⟩ n p v M →
      (n ≠ 0 → MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp])) (callMem L a m₀ "malloc" hh fty es vs)
        n.toNat p.toNat) →
      MemOK M → Kept K m₀ M →
      I (.expr (.val v fp) c kk a stk M, log ++ mallocEvs n p sp) →
      Reach (openLTS L E) I W Q (.expr (.val v fp) c kk a stk M, log ++ mallocEvs n p sp)) :
    Reach (openLTS L E) I W Q (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk m₀, log) := by
  obtain ⟨blk₀, hb₀, -, hkd₀⟩ := hk.blk
  refine reach_extG (C := Libc.malloc) hc hE malloc_retOnly (fun _ => malloc_retPlaces.at _) hk ?_ trivial hIK hI ?_
    (fun _ abis hta => ⟨⟨n, hab abis hta⟩, t, hrt, hrf⟩) hW hfs hv ?_
  · intro k h'
    exact preOK_ext hb₀ hkd₀ (by rw [hE]; exact malloc_preAlways) (h'.pos hv)
  · intro hh abis sp fp hI' hta
    obtain rfl := hab abis hta
    exact hIc _ sp (hIK _ _ log m₀ _ rfl rfl (Kept.of_blocks rfl (Nat.le_refl _)) hI')
  · intro hh abis sp r ops m₁ m₂ v fp hfp hta hx hal hops hof hIw
    obtain ⟨rfl, p, hevs, hma, hret, hpl', hok₂, -, hKt⟩ :=
      malloc_ret (K := K) (log := log) hrt hrf hab hok hv hfa hz hK hKb hta hal hops hof
    rw [hevs]
    exact h sp hh p _ _ _ (reads_settleCall hfp) hx hret hpl' hok₂ hKt
      (hIK _ _ (log ++ mallocEvs n p sp) m₀ _ rfl rfl hKt (hIr _ sp hh p hma hpl' hI)
        (heapOK_malloc hret fun hn => mallocLive_mallocEvs log sp hn))
end

end VerifiedCC.Logic.VCG

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open TrackerTheorems.Run

/-- **The memory after a call of the environment that changes none**,
from the memory `M` of the call: the call recorded (`Mem.recordExt`)
and its view pushed, then popped at the return. -/
def extMem (M : Mem) (sym : String) (h : Nat) (c : ExtCall) : Mem :=
  ((M.recordExt sym h c).pushView).popView

/-- A call of `putchar`: one `int` argument, an `int` result (the top
level's waits for `putchar`, as for `LibWait`). -/
abbrev PutWx := LibWait "putchar" fun args rt _ => (∃ cv, args = [.mk 32 cv]) ∧ rt.ty.nonAtomic = .int .int

/-- A call of `getchar`: no argument, an `int` result (the top level's
waits for `getchar`, as for `LibWait`). -/
abbrev GetWx := LibWait "getchar" fun args rt _ => args = [] ∧ rt.ty.nonAtomic = .int .int

/-- **What `putchar(c)` may return** (`Libc.putchar`): the byte written,
with its output, or `EOF`, with or without it. -/
def PutcharRes (cv r : BitVec 32) (ops : List EnvOp) : Prop :=
  (r = (cv.truncate 8).zeroExtend 32 ∧ ops = [.output 1 (cv.truncate 8)]) ∨
    (r = Libc.eof ∧ (ops = [] ∨ ops = [.output 1 (cv.truncate 8)]))

/-- **What `putchar(cv)` returns where the units read `stdout`**
(`Libc.putcharS so`): its operations are outputs and reads of the eight
bytes of `stdout` at `so` (`Libc.OutOps`), and its output is the byte,
with the byte as its value, or `EOF` with the byte or nothing output. -/
def PutcharSRes (so : Nat) (cv r : BitVec 32) (ops : List EnvOp) : Prop :=
  Libc.OutOps (Libc.StdoutRange so) ops ∧
    ((r = (cv.truncate 8).zeroExtend 32 ∧ Libc.outs ops = [cv.truncate 8]) ∨
      (r = Libc.eof ∧ (Libc.outs ops = [] ∨ Libc.outs ops = [cv.truncate 8])))

/-- **What `getchar()` returns** (`Libc.getcharFrom inp`) after `k`
completed calls: the next byte of the input, with its input operation,
or `EOF` at its end. -/
def GetcharRes (inp : List (BitVec 8)) (k : Nat) (r : BitVec 32) (ops : List EnvOp) : Prop :=
  match inp[k]? with
  | some c => r = c.zeroExtend 32 ∧ ops = [.input 0 c]
  | none => r = Libc.eof ∧ ops = []

section
open VerifiedCC.C.Libc

theorem doneStep_erase (f : String) (s : List String × Nat) (e : Event) : doneStep f s e.erase = doneStep f s e := by
  rcases s with ⟨_ | ⟨g, pend⟩, n⟩ <;> cases e <;> rfl

theorem foldl_doneStep_histViewOf (f : String) :
    ∀ (ms : List (Nat → Prop)) (l : List Event) (s : List String × Nat),
      (histViewOf ms l).foldl (doneStep f) s = l.foldl (doneStep f) s
  | _, [], _ => rfl
  | [], e :: t, s => by
    cases e <;> simp only [histViewOf, List.foldl_cons] <;>
      first | exact foldl_doneStep_histViewOf f [] t _ | (rcases s with ⟨_ | ⟨g, pend⟩, n⟩ <;> exact foldl_doneStep_histViewOf f [] t _)
  | M :: ms, e :: t, s => by
    cases e <;> simp only [histViewOf, List.foldl_cons] <;>
      first | exact foldl_doneStep_histViewOf f _ t _ | (rcases s with ⟨_ | ⟨g, pend⟩, n⟩ <;> exact foldl_doneStep_histViewOf f _ t _)

/-- **The contracts' view of the trace counts the same calls.** -/
theorem doneCalls_view (f : String) (m : Mem) (log : List Event) :
    doneCalls f (Event.eraseLog (m.histView log)) = doneCalls f log := by
  have he : ∀ (l : List Event) s, (Event.eraseLog l).foldl (doneStep f) s = l.foldl (doneStep f) s := by
    intro l; induction l with
    | nil => intro s; rfl
    | cons e t ih => intro s; simp only [Event.eraseLog_cons, List.foldl_cons, doneStep_erase, ih]
  simp only [doneCalls, he, Mem.histView, foldl_doneStep_histViewOf]

/-- A pending call does not count. -/
theorem doneCalls_call (f g : String) (log : List Event) (args : List AbiVal) (sp : Nat) :
    doneCalls f (log ++ [.extCall g args sp]) = doneCalls f log := by
  simp [doneCalls, List.foldl_append, doneStep]
end

theorem putchar_retOnly : RetOnly Libc.putchar := by
  intro _ _ _ _ _ _ ev h
  obtain ⟨_, -, r, ops, rfl, -⟩ := h
  exact ⟨_, _, rfl⟩

theorem putcharS_retOnly (so : Nat) : RetOnly (Libc.putcharS so) := by
  intro _ _ _ _ _ _ ev h
  obtain ⟨_, -, r, ops, rfl, -⟩ := h
  exact ⟨_, _, rfl⟩

/-- `putcharS`'s reads of `stdout` exclude the placement fallback in a
closed memory whose `stdout` bytes are settled (`ReadsSettled`). -/
theorem putcharS_retPlacesAt {so : Nat} {m : Mem} (hcl : m.EnvClosed)
    (hnf : ReadsSettled m (Libc.StdoutRange so)) : RetPlacesAt (Libc.putcharS so) m := by
  intro _ _ _ _ _ _ r ops h A
  obtain ⟨_, -, r', ops', he, hops, -⟩ := h
  cases he
  exact not_placeFail_outOps hcl hnf hops

theorem putchar_retPlaces : RetPlaces Libc.putchar := by
  intro _ _ _ _ _ _ r ops h A m
  obtain ⟨_, -, r', ops', he, hc⟩ := h
  cases he
  apply not_placeFail_of_noRead
  rcases hc with ⟨-, rfl⟩ | ⟨-, rfl | rfl⟩ <;> simp

theorem getchar_retOnly (inp : List (BitVec 8)) : RetOnly (Libc.getcharFrom inp) := by
  intro _ _ _ _ _ _ ev h
  obtain ⟨-, rfl⟩ := h
  split <;> exact ⟨_, _, rfl⟩

theorem getchar_retPlaces (inp : List (BitVec 8)) : RetPlaces (Libc.getcharFrom inp) := by
  intro _ _ _ _ _ _ r ops h A m
  obtain ⟨-, he⟩ := h
  apply not_placeFail_of_noRead
  split at he <;> cases he <;> simp

/-- Output and input operations change no memory. -/
theorem envOps_io {A : Nat → Prop} {m m' : Mem} {ops : List EnvOp}
    (hio : ∀ op ∈ ops, (∃ fd v, op = .output fd v) ∨ ∃ fd v, op = .input fd v) (h : m.EnvOps A ops m') : m' = m := by
  induction h with
  | nil => rfl
  | output _ ih => exact ih fun op hop => hio op (List.mem_cons_of_mem _ hop)
  | input _ ih => exact ih fun op hop => hio op (List.mem_cons_of_mem _ hop)
  | read => rcases hio _ (List.mem_cons_self ..) with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | write => rcases hio _ (List.mem_cons_self ..) with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | alloc => rcases hio _ (List.mem_cons_self ..) with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | free => rcases hio _ (List.mem_cons_self ..) with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | loaderWrite => rcases hio _ (List.mem_cons_self ..) with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | handoff => rcases hio _ (List.mem_cons_self ..) with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType} {cat : ValueCat}
  {l : SrcPos} {bg : BlockId} {vs : List Val} {c : ExprCont} {kk : Cont} {stk : List Frame}

/-- **`putchar(cv)`, the call** (C17 7.21.7.8; `Libc.putchar`), in the
open semantics: every execution makes the call; after a successful
return it goes on with the value returned (`PutcharRes`, as a signed
`int`) and the response's operations meeting `Mem.EnvOps` from the
memory waiting in the call (as `hIr` and `h` get them), the memory
changed only by the record of the call (`extMem`), the trace extended
by the two events. -/
theorem reach_putcharG {m₀ : Mem} {cv : BitVec 32} (hc : NotAsm c)
    (hE : E.contract "putchar" = Libc.putchar) (hk : ExtOK L E a "putchar" fty bg es vs m₀)
    (hrt : fty.ret.ty.nonAtomic = .int .int) (hsg : L.target.isSigned .int = true)
    (hab : ∀ abis, ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m₀ ((argTys es).zip vs) m₀ abis →
      abis = [.mk 32 cv])
    (hok : MemOK m₀) (hIK : IKeep I K) (hI : I (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk m₀, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "putchar" [.mk 32 cv] sp]))
    (hIr : ∀ s sp hh r ops, (callMem L a m₀ "putchar" hh fty es vs).EnvOps (E.area (log ++ [.extCall "putchar" [.mk 32 cv] sp])) ops
        (callMem L a m₀ "putchar" hh fty es vs) →
      PutcharRes cv r ops →
      I (s, log) → I (s, log ++ [.extCall "putchar" [.mk 32 cv] sp, .extRet (some (.mk 32 r)) ops]))
    (hW : ∀ c', PutWx c' → W c')
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (h : ∀ sp hh r ops M fp, Reads fp → (∃ t knr, ExtCallOK L E m₀ a.unit "putchar" fty (argTys es) vs hh t knr) →
      (callMem L a m₀ "putchar" hh fty es vs).EnvOps (E.area (log ++ [.extCall "putchar" [.mk 32 cv] sp])) ops
        (callMem L a m₀ "putchar" hh fty es vs) →
      PutcharRes cv r ops → M = extMem m₀ "putchar" hh ⟨a.unit, fty, argTys es, vs⟩ →
      M.blocks = m₀.blocks → MemOK M → Kept K m₀ M →
      I (.expr (.val (.int r.toInt) fp) c kk a stk M, log ++ [.extCall "putchar" [.mk 32 cv] sp, .extRet (some (.mk 32 r)) ops]) →
      Reach (openLTS L E) I W Q (.expr (.val (.int r.toInt) fp) c kk a stk M,
        log ++ [.extCall "putchar" [.mk 32 cv] sp, .extRet (some (.mk 32 r)) ops])) :
    Reach (openLTS L E) I W Q (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk m₀, log) := by
  obtain ⟨blk₀, hb₀, -, hkd₀⟩ := hk.blk
  refine reach_extG (C := Libc.putchar) hc hE putchar_retOnly (fun _ => putchar_retPlaces.at _) hk ?_ trivial hIK hI ?_
    (fun _ abis hta => ⟨⟨cv, hab abis hta⟩, hrt⟩) hW hfs hv ?_
  · intro k h'
    exact preOK_ext hb₀ hkd₀ (by rw [hE]; exact fun _ _ _ _ => trivial) (h'.pos hv)
  · intro hh abis sp fp hI' hta
    obtain rfl := hab abis hta
    exact hIc _ sp (hIK _ _ log m₀ _ rfl rfl (Kept.of_blocks rfl (Nat.le_refl _)) hI')
  · intro hh abis sp r ops m₁ m₂ v fp hfp hta hx hal hops hof hIw
    obtain rfl := hab abis hta
    obtain ⟨cv', hcv, r', ops', he, hres⟩ := hal
    simp only [List.cons.injEq, AbiVal.mk.injEq, and_true, true_and] at hcv
    subst hcv
    cases he
    have hm₁ := envOps_io (by
      rcases hres with ⟨-, rfl⟩ | ⟨-, rfl | rfl⟩ <;> simp) hops
    subst hm₁
    rw [hrt] at hof
    obtain ⟨rfl, rfl⟩ := ofAbiRet_int hsg hof
    have hKt : Kept K m₀ (callMem L a m₀ "putchar" hh fty es vs).popView := Kept.of_blocks rfl (Nat.le_refl _)
    exact h sp hh r' ops _ _ (reads_settleCall hfp) hx hops hres rfl rfl (memOK_popView (memOK_callMem hok (argVals_ambJoin hok hv))) hKt
      (hIr _ sp hh r' ops hops hres (hIK _ _ log m₀ _ rfl rfl hKt hI))

/-- **`putchar(cv)`, the call, where the units read `stdout`** (C17
7.21.7.8; `Libc.putcharS so`, the contract of a world that models
`stdout`, `stdoutModelled`), in the open semantics: every execution
makes the call; after a successful return it goes on with the value
returned (`PutcharSRes`) and the response's operations meeting
`Mem.EnvOps` from the memory waiting in the call (as `hIr` and `h` get
them), the memory changed only by the record of the
call (`extMem`: the reads of `stdout` change nothing, as its bytes are
settled, `ReadsSettled`), the trace extended by the two events. -/
theorem reach_putcharSG {m₀ : Mem} {so : Nat} {cv : BitVec 32} (hc : NotAsm c)
    (hE : E.contract "putchar" = Libc.putcharS so) (hk : ExtOK L E a "putchar" fty bg es vs m₀)
    (hrt : fty.ret.ty.nonAtomic = .int .int) (hsg : L.target.isSigned .int = true)
    (hab : ∀ abis, ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m₀ ((argTys es).zip vs) m₀ abis →
      abis = [.mk 32 cv])
    (hok : MemOK m₀) (hset : ReadsSettled m₀ (Libc.StdoutRange so))
    (hIK : IKeep I K) (hI : I (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk m₀, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "putchar" [.mk 32 cv] sp]))
    (hIr : ∀ s sp hh r ops, (callMem L a m₀ "putchar" hh fty es vs).EnvOps (E.area (log ++ [.extCall "putchar" [.mk 32 cv] sp])) ops
        (callMem L a m₀ "putchar" hh fty es vs) →
      PutcharSRes so cv r ops →
      I (s, log) → I (s, log ++ [.extCall "putchar" [.mk 32 cv] sp, .extRet (some (.mk 32 r)) ops]))
    (hW : ∀ c', PutWx c' → W c')
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (h : ∀ sp hh r ops M fp, Reads fp → (∃ t knr, ExtCallOK L E m₀ a.unit "putchar" fty (argTys es) vs hh t knr) →
      (callMem L a m₀ "putchar" hh fty es vs).EnvOps (E.area (log ++ [.extCall "putchar" [.mk 32 cv] sp])) ops
        (callMem L a m₀ "putchar" hh fty es vs) →
      PutcharSRes so cv r ops → M = extMem m₀ "putchar" hh ⟨a.unit, fty, argTys es, vs⟩ →
      M.blocks = m₀.blocks → MemOK M → Kept K m₀ M →
      I (.expr (.val (.int r.toInt) fp) c kk a stk M, log ++ [.extCall "putchar" [.mk 32 cv] sp, .extRet (some (.mk 32 r)) ops]) →
      Reach (openLTS L E) I W Q (.expr (.val (.int r.toInt) fp) c kk a stk M,
        log ++ [.extCall "putchar" [.mk 32 cv] sp, .extRet (some (.mk 32 r)) ops])) :
    Reach (openLTS L E) I W Q (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk m₀, log) := by
  obtain ⟨blk₀, hb₀, -, hkd₀⟩ := hk.blk
  refine reach_extG (C := Libc.putcharS so) hc hE (putcharS_retOnly so)
    (fun _ => putcharS_retPlacesAt hok.envClosed hset) hk ?_ trivial hIK hI ?_
    (fun _ abis hta => ⟨⟨cv, hab abis hta⟩, hrt⟩) hW hfs hv ?_
  · intro k h'
    exact preOK_ext hb₀ hkd₀ (by rw [hE]; exact fun _ _ _ _ => trivial) (h'.pos hv)
  · intro hh abis sp fp hI' hta
    obtain rfl := hab abis hta
    exact hIc _ sp (hIK _ _ log m₀ _ rfl rfl (Kept.of_blocks rfl (Nat.le_refl _)) hI')
  · intro hh abis sp r ops m₁ m₂ v fp hfp hta hx hal hops hof hIw
    obtain rfl := hab abis hta
    obtain ⟨cv', hcv, r', ops', he, hoo, hres⟩ := hal
    simp only [List.cons.injEq, AbiVal.mk.injEq, and_true, true_and] at hcv
    subst hcv
    cases he
    have hm₁ := envOps_outOps (m := callMem L a m₀ "putchar" hh fty es vs) hok.envClosed hset hoo hops
    subst hm₁
    rw [hrt] at hof
    obtain ⟨rfl, rfl⟩ := ofAbiRet_int hsg hof
    have hKt : Kept K m₀ (callMem L a m₀ "putchar" hh fty es vs).popView := Kept.of_blocks rfl (Nat.le_refl _)
    exact h sp hh r' ops _ _ (reads_settleCall hfp) hx hops ⟨hoo, hres⟩ rfl rfl (memOK_popView (memOK_callMem hok (argVals_ambJoin hok hv))) hKt
      (hIr _ sp hh r' ops hops ⟨hoo, hres⟩ (hIK _ _ log m₀ _ rfl rfl hKt hI))

/-- **`getchar()`, the call** (C17 7.21.7.6; `Libc.getcharFrom inp`),
in the open semantics: every execution makes the call; after a
successful return it goes on with the next byte of the input after the
`getchar` calls
of the trace that returned, or `EOF` at its end (`GetcharRes`), and the
response's operations meeting `Mem.EnvOps` from the memory waiting in
the call (as `hIr` and `h` get them), the memory changed only by the
record of the call (`extMem`). -/
theorem reach_getcharG {m₀ : Mem} {inp : List (BitVec 8)} (hc : NotAsm c)
    (hE : E.contract "getchar" = Libc.getcharFrom inp) (hk : ExtOK L E a "getchar" fty bg es vs m₀)
    (hrt : fty.ret.ty.nonAtomic = .int .int) (hsg : L.target.isSigned .int = true)
    (hab : ∀ abis, ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m₀ ((argTys es).zip vs) m₀ abis → abis = [])
    (hok : MemOK m₀) (hIK : IKeep I K) (hI : I (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk m₀, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "getchar" [] sp]))
    (hIr : ∀ s sp hh r ops, (callMem L a m₀ "getchar" hh fty es vs).EnvOps (E.area (log ++ [.extCall "getchar" [] sp])) ops
        (callMem L a m₀ "getchar" hh fty es vs) →
      GetcharRes inp (Libc.doneCalls "getchar" log) r ops →
      I (s, log) → I (s, log ++ [.extCall "getchar" [] sp, .extRet (some (.mk 32 r)) ops]))
    (hW : ∀ c', GetWx c' → W c')
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (h : ∀ sp hh r ops M fp, Reads fp → (∃ t knr, ExtCallOK L E m₀ a.unit "getchar" fty (argTys es) vs hh t knr) →
      (callMem L a m₀ "getchar" hh fty es vs).EnvOps (E.area (log ++ [.extCall "getchar" [] sp])) ops
        (callMem L a m₀ "getchar" hh fty es vs) →
      GetcharRes inp (Libc.doneCalls "getchar" log) r ops →
      M = extMem m₀ "getchar" hh ⟨a.unit, fty, argTys es, vs⟩ → M.blocks = m₀.blocks → MemOK M → Kept K m₀ M →
      I (.expr (.val (.int r.toInt) fp) c kk a stk M, log ++ [.extCall "getchar" [] sp, .extRet (some (.mk 32 r)) ops]) →
      Reach (openLTS L E) I W Q (.expr (.val (.int r.toInt) fp) c kk a stk M,
        log ++ [.extCall "getchar" [] sp, .extRet (some (.mk 32 r)) ops])) :
    Reach (openLTS L E) I W Q (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk m₀, log) := by
  obtain ⟨blk₀, hb₀, -, hkd₀⟩ := hk.blk
  refine reach_extG (C := Libc.getcharFrom inp) hc hE (getchar_retOnly inp) (fun _ => (getchar_retPlaces inp).at _) hk ?_ trivial hIK hI ?_
    (fun _ abis hta => ⟨hab abis hta, hrt⟩) hW hfs hv ?_
  · intro k h'
    exact preOK_ext hb₀ hkd₀ (by rw [hE]; exact fun _ _ _ _ => trivial) (h'.pos hv)
  · intro hh abis sp fp hI' hta
    obtain rfl := hab abis hta
    exact hIc _ sp (hIK _ _ log m₀ _ rfl rfl (Kept.of_blocks rfl (Nat.le_refl _)) hI')
  · intro hh abis sp r ops m₁ m₂ v fp hfp hta hx hal hops hof hIw
    obtain rfl := hab abis hta
    obtain ⟨-, he⟩ := hal
    rw [doneCalls_view, doneCalls_call] at he
    have hres : ∃ r', r = some (.mk 32 r') ∧ GetcharRes inp (Libc.doneCalls "getchar" log) r' ops := by
      unfold GetcharRes
      split at he <;> rename_i hx <;> cases he <;> exact ⟨_, rfl, by rw [hx]; exact ⟨rfl, rfl⟩⟩
    obtain ⟨r', rfl, hres⟩ := hres
    have hm₁ := envOps_io (by
      unfold GetcharRes at hres
      split at hres <;> obtain ⟨-, rfl⟩ := hres <;> simp) hops
    subst hm₁
    rw [hrt] at hof
    obtain ⟨rfl, rfl⟩ := ofAbiRet_int hsg hof
    have hKt : Kept K m₀ (callMem L a m₀ "getchar" hh fty es vs).popView := Kept.of_blocks rfl (Nat.le_refl _)
    exact h sp hh r' ops _ _ (reads_settleCall hfp) hx hops hres rfl rfl (memOK_popView (memOK_callMem hok (argVals_ambJoin hok hv))) hKt
      (hIr _ sp hh r' ops hops hres (hIK _ _ log m₀ _ rfl rfl hKt hI))
end

end VerifiedCC.Logic.VCG

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open TrackerTheorems.Run

/-! ### `free` -/

section
open VerifiedCC.C.Libc

/-- Erasing the layout witnesses keeps the trace's heap operations. -/
theorem heapOps_eraseLog (log : List Event) : heapOps (Event.eraseLog log) = heapOps log := by
  induction log using heapOps.induct with
  | case1 => rfl
  | case2 a sp r ops rest ih =>
    simp only [Event.eraseLog] at ih ⊢
    simp [heapOps, ih]
  | case3 e rest hne ih =>
    simp only [Event.eraseLog] at ih ⊢
    rw [List.map_cons, heapOps.eq_3 e rest hne, heapOps.eq_3 e.erase _ ?_, ih]
    · cases e <;> rfl
    · intro a' sp r ops l' he hl
      cases e <;> simp at he
      obtain ⟨rfl, rfl, -⟩ := he
      cases rest with
      | nil => simp at hl
      | cons y rest' =>
        simp only [List.map_cons, List.cons.injEq] at hl
        obtain ⟨hy, -⟩ := hl
        cases y <;> simp at hy
        obtain ⟨rfl, rfl⟩ := hy
        exact hne _ _ _ _ rest' rfl rfl

theorem histViewOf_cons (ms : List (Nat → Prop)) (e : Event) (t : List Event) :
    ∃ e' ms', histViewOf ms (e :: t) = e' :: histViewOf ms' t ∧ evOps e' = evOps e ∧
      (∀ f args sp, e' = .extCall f args sp ↔ e = .extCall f args sp) ∧
      (∀ r ops, e' = .extRet r ops ↔ e = .extRet r ops) := by
  cases e <;> cases ms <;> first
    | exact ⟨_, _, rfl, rfl, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
    | exact ⟨_, _, rfl, rfl, fun _ _ _ => by simp, fun _ _ => by simp⟩

/-- Projecting the snapshots keeps the trace's heap operations. -/
theorem heapOps_histViewOf (ms : List (Nat → Prop)) (log : List Event) :
    heapOps (histViewOf ms log) = heapOps log := by
  induction log using heapOps.induct generalizing ms with
  | case1 => cases ms <;> rfl
  | case2 a sp r ops rest ih =>
    obtain ⟨e₁, ms₁, h₁, -, -, -⟩ := histViewOf_cons ms (.extCall "malloc" a sp) (.extRet r ops :: rest)
    cases ms <;> simp [histViewOf, heapOps, ih]
  | case3 e rest hne ih =>
    obtain ⟨e', ms', h₁, hev, hc, -⟩ := histViewOf_cons ms e rest
    rw [h₁, heapOps.eq_3 e rest hne, heapOps.eq_3 e' _ ?_, ih, hev]
    intro a' sp r ops l' he hl
    rw [hc] at he
    cases rest with
    | nil => cases ms' <;> simp [histViewOf] at hl
    | cons y rest' =>
      obtain ⟨y', ms'', h₂, -, -, hr⟩ := histViewOf_cons ms' y rest'
      rw [h₂, List.cons.injEq] at hl
      exact hne _ _ _ _ rest' he (by rw [← (hr r ops).mp hl.1])

/-- **The contracts' view of the trace keeps `mallocLive`**: the
projection of the snapshots and the erasure of the layout witnesses
change no heap operation. -/
theorem mallocLive_eraseHist (m : Mem) (log : List Event) (p : Nat) :
    mallocLive (Event.eraseLog (m.histView log)) p = mallocLive log p := by
  simp only [mallocLive, Mem.histView, heapOps_eraseLog, heapOps_histViewOf]
end

theorem free_retOnly : RetOnly Libc.free := by
  intro _ _ _ _ _ _ ev h
  obtain ⟨_, -, ops, rfl, -⟩ := h
  exact ⟨_, _, rfl⟩

theorem free_retPlaces : RetPlaces Libc.free := by
  intro _ _ _ _ _ _ r ops h A m
  obtain ⟨_, -, ops', he, hc⟩ := h
  cases he
  apply not_placeFail_of_noRead
  rcases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp

/-- No address of a block is changed by an empty completion. -/
theorem withAddrs_none (m : Mem) : m.withAddrs (fun _ => none) = m := by
  cases m
  simp only [Mem.withAddrs, Mem.mk.injEq, and_true]
  funext b
  cases (‹BlockId → Option Block› b) <;> simp

/-- **`free`'s precondition** for the pointer `q`: null, or to the start
of a live `malloc` block. -/
theorem free_pre {std : Std} {m : Mem} {log : List Event} {q : Ptr} {x : BitVec 64} {b : BlockId}
    {V : SharedView}
    (hq : (q = .addr 0 ∧ x = 0) ∨ ∃ n, HeapPtr m q b ∧ HeapLive m b n x.toNat ∧
      Libc.mallocLive log x.toNat = true) :
    Libc.free.pre std (Event.eraseLog (m.histView log)) [.ptr (m.ptrView q)] V := by
  refine ⟨_, rfl, ?_⟩
  rcases hq with ⟨rfl, -⟩ | ⟨n, hH, ⟨blk, hb, hal, -, hk, ho, ha, -, hsh, hty'⟩, hml⟩
  · left; rfl
  · right
    have hsb : m.shBlock? b = some ⟨x.toNat, blk.size, .object true .envHeap⟩ := by
      simp [Mem.shBlock?, hb, hal, hsh, ha, Block.shKind, Block.viewKind, hk, ho, hty']
    have hab : m.aliveB b = true := by simp [Mem.aliveB, hb, hal]
    have hml' : Libc.mallocLive (Event.eraseLog (m.histView log)) x.toNat = true := by
      rw [mallocLive_eraseHist]; exact hml
    rcases hH.norm_live hab with hn | ⟨-, b₁, i, -, rfl, -, -, hn⟩
    · exact ⟨⟨x.toNat, blk.size, .object true .envHeap⟩, by simp [Mem.ptrView, hn, hsb],
        by simp [Mem.ptrView, hn, hsb], rfl, hml'⟩
    · exact ⟨⟨x.toNat, blk.size, .object true .envHeap⟩, by simp [Mem.ptrView, hn, hsb],
        by simp [Mem.ptrView, hn, hsb], rfl, hml'⟩

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {es : Array Ast.Expr}
  {fty : FunType} {bg : BlockId} {vs : List Val} {sym : String}

/-- **The ready calls' preconditions hold** (`PreOK`) when every ready
call of `r` is of `bg`, a function block of the environment's `sym`, the
handoff of its arguments changes no memory (`HandoffSame`), and the
contract's precondition holds of the arguments' views at `m` and at
every completion of them. -/
theorem preOK_handoff {m : Mem} {blk : Block} (hb : m.blocks bg = some blk) (hkd : blk.kind = .function none sym)
    (hho : HandoffSame L a m es vs) (hm : MInv m)
    (hpre : ∀ V, (E.contract sym).pre (L.profile a.unit).std (Event.eraseLog (m.histView log))
      (m.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) (argTys es) vs) V)
    (hfill : ∀ d V, (E.contract sym).pre (L.profile a.unit).std (Event.eraseLog (m.histView log))
      (m.argViewsFill L.target (L.comps a.unit) (L.enums a.unit) d (argTys es) vs) V)
    {r : RExpr}
    (hpos : ∀ fn args fty' gen ty kids x e', Plug r (.op (.call fn args fty' gen) ty kids) x e' →
      (∀ kd ∈ kids, kd.done.isSome) → ∃ fn' gen' ty' fpf kas, Reads fpf ∧ ArgVals kas vs ∧
        RExpr.op (.call fn args fty' gen) ty kids = .op (.call fn' es fty gen') ty' (.val (.ptr (.blk bg 0 .whole)) fpf :: kas)) :
    PreOK L E log r a m := by
  have key : ∀ fn args fty' gen ty kids x e' p vs' fps b blk' sym', Plug r (.op (.call fn args fty' gen) ty kids) x e' →
      C.valsOf kids = some (.ptr p :: vs', fps) → (∃ s, m.norm p = .blk b 0 s) → m.blocks b = some blk' →
      blk'.kind = .function none sym' → args = es ∧ vs' = vs ∧ sym' = sym := by
    intro fn args fty' gen ty kids x e' p vs' fps b blk' sym' hp hv hn hb' hkd'
    obtain ⟨fn', gen', ty', fpf, kas, -, hav, he⟩ := hpos _ _ _ _ _ _ _ _ hp (valsOf_done hv)
    cases he
    obtain ⟨fps₀, hv₀, -⟩ := hav.valsOf
    simp [C.valsOf, hv₀] at hv
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hv
    obtain ⟨s, hn⟩ := hn
    simp [Mem.norm] at hn; obtain ⟨rfl, -⟩ := hn
    rw [hb] at hb'; cases hb'
    rw [hkd] at hkd'; cases hkd'
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨fun fn args fty' gen ty kids e' p vs' fps b blk' sym' m₁ abis m₂ m₃ hp hv hn hb' hkd' hta hxc hrs => ?_,
    fun fn args fty' gen ty kids e' p vs' fps b s blk' sym' hp hv hn hb' hkd' _ => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := key _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hv hn hb' hkd'
    obtain ⟨-, rfl⟩ := hho.2.2.2 _ _ _ _ hta hxc hrs
    exact hpre _
  · obtain ⟨rfl, rfl, rfl⟩ := key _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hv ⟨s, hn⟩ hb' hkd'
    obtain ⟨⟨abis, hta, hlen⟩, hxc, -, -⟩ := hho
    obtain ⟨pl, hpl⟩ := hm.consistent
    exact ⟨fun _ => none, m, abis, m, fun _ => 0, fun _ _ => some 0, ⟨pl, hpl, fun _ _ h => by cases h⟩,
      by rw [withAddrs_none]; exact hta, hlen, hxc, hfill _ _⟩
end

/-- **The memory after a call `free(p)` of a non-null `p`**, the block
`b` (`blk`) at `p`, from the memory `M` of the call: the call recorded,
its view pushed, the block's lifetime ended (`Mem.free`, as
`EnvOps.free` does), the view popped. -/
def freeMem (M : Mem) (h : Nat) (c : ExtCall) (b : BlockId) (blk : Block) : Mem :=
  (((M.recordExt "free" h c).pushView).free b blk).popView

/-- **The memory after a call `free(NULL)`.** -/
def freeMem0 (M : Mem) (h : Nat) (c : ExtCall) : Mem :=
  ((M.recordExt "free" h c).pushView).popView

/-- **What `free(p)` leaves**, from the memory `m₀` of the call, for the
argument's address `x`: for `x = 0`, every block as it was; otherwise the
block `b` dead (`alive` false and `died` the clock of the call; every
other field, address and contents among them, as it was), every other
block as it was. `M` is the memory after the
call, of home `h` and record `c` (`freeMem`, `freeMem0`). -/
def FreeRet (m₀ : Mem) (h : Nat) (c : ExtCall) (x : BitVec 64) (b : BlockId) (M : Mem) : Prop :=
  (x = 0 ∧ M.blocks = m₀.blocks ∧ M = freeMem0 m₀ h c) ∨
  (x ≠ 0 ∧ ∃ blk, m₀.blocks b = some blk ∧ M.blocks b = some { blk with alive := false, died := some m₀.clock } ∧
    (∀ b', b' ≠ b → M.blocks b' = m₀.blocks b') ∧ M = freeMem m₀ h c b blk)

/-- The events of a call of `free(p)`, `p` at address `x`. -/
def freeEvs (x : BitVec 64) (sp : Nat) : List Event :=
  [.extCall "free" [.mk 64 x] sp, .extRet none (if x = 0 then [] else [.free x.toNat])]

/-- **After `free(p)`, `p`'s block is not live in the trace.** -/
theorem mallocLive_freeEvs (log : List Event) {x : BitVec 64} (hx : x ≠ 0) (sp : Nat) :
    Libc.mallocLive (log ++ freeEvs x sp) x.toNat = false := by
  simp only [freeEvs, ite_eq_right hx]
  exact mallocLive_free _ _ _ _

theorem envOps_free_one {A : Nat → Prop} {m m' : Mem} {x : Nat} (h : m.EnvOps A [.free x] m') :
    ∃ b blk, m.blocks b = some blk ∧ blk.alive ∧ blk.owner = .envHeap ∧ blk.addr = some x ∧ m' = m.free b blk := by
  cases h with
  | free hb hal ho ha hr => cases hr; exact ⟨_, _, hb, hal, ho, ha, rfl⟩

/-- **Two live blocks of the environment's heap at one address are one**,
in a memory with a consistent placement (`MInv`) where none is empty
(`HeapNonEmpty`). -/
theorem HeapNonEmpty.unique {m : Mem} (hm : MInv m) (hne : HeapNonEmpty m) {b b' : BlockId} {blk blk' : Block}
    {x : Nat} (hb : m.blocks b = some blk) (hal : blk.alive = true) (ho : blk.owner = .envHeap)
    (ha : blk.addr = some x) (hb' : m.blocks b' = some blk') (hal' : blk'.alive = true)
    (ho' : blk'.owner = .envHeap) (ha' : blk'.addr = some x) : b = b' :=
  Classical.byContradiction fun hbb => by
    obtain ⟨pl, hpl⟩ := hm.consistent
    have e₁ := (hpl.1 b blk hb).2.2.2 _ ha
    have e₂ := (hpl.1 b' blk' hb').2.2.2 _ ha'
    have hd := hpl.2.1 b' b blk' blk (Ne.symm hbb) hb' hb
      (by simp [lifetimesOverlap, hm.died _ _ hb hal])
      (by simp [lifetimesOverlap, hm.died _ _ hb' hal'])
    have s₁ := hne _ _ hb hal ho
    have s₂ := hne _ _ hb' hal' ho'
    omega

/-- **`free`'s events keep the heap invariant** of a memory with no live
block of the environment's heap at the freed address (`NoHeapAt`). -/
theorem heapOK_freeEvs {m : Mem} {log : List Event} {x : BitVec 64} (sp : Nat) (hx : NoHeapAt m x.toNat)
    (h : HeapOK m log) : HeapOK m (log ++ freeEvs x sp) := by
  refine ⟨h.1, fun b blk hb ha ho => ?_⟩
  obtain ⟨y, hy, hl, hy0⟩ := h.2 b blk hb ha ho
  have hne : y ≠ x.toNat := fun e => hx b blk hb ha ho (e ▸ hy)
  refine ⟨y, hy, ?_, hy0⟩
  rw [mallocLive_append (by intro r ops t' h; cases h)]
  · exact hl
  · intro z hz
    by_cases h0 : x = 0
    · simp [freeEvs, Libc.heapOps, Libc.evOps, h0] at hz
    · simp [freeEvs, Libc.heapOps, Libc.evOps] at hz
      obtain ⟨_, ⟨-, rfl⟩, rfl⟩ := hz
      simp only [Libc.atBase, beq_eq_false_iff_ne]
      exact fun e => hne e.symm

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType} {cat : ValueCat}
  {l : SrcPos} {bg : BlockId} {vs : List Val} {c : ExprCont} {kk : Cont} {stk : List Frame}

/-- **`free(p)`, the call** (C17 7.22.3.3; `Libc.free`), in the open
semantics, for `p` null or to the start of a live `malloc` block `b`
(`HeapPtr`, `HeapLive`, live in the trace): every execution makes the
call; after a successful return it goes on with `void`, for `p`
non-null the block dead, for null every block as it was (`FreeRet`), the trace extended by the two events (`freeEvs`). `I` is
kept by the call's change of memory (`Kept`: no block's address or
contents change) and by the two events (`hIc`, `hIr`).

The premise on `m₀` beyond `MemOK` is the heap invariant (`HeapOK`):
`b`'s address is then live in the trace, as `free`'s precondition asks,
and `b` is the only live block of the environment's heap at it
(`HeapNonEmpty.unique`), so that after the call none is (`NoHeapAt`, which
`hIr` gets). An invariant that implies the heap invariant
(`∀ c, I c → HeapInv c`) gives it at the call from `I` there, as in
Dynalloc; `IKeep.heap` says the heap invariant itself is kept by the rules'
changes of memory. -/
theorem reach_freeG {m₀ : Mem} {x : BitVec 64} {q : Ptr} {b : BlockId} (hc : NotAsm c)
    (hE : E.contract "free" = Libc.free) (hk : ExtOK L E a "free" fty bg es vs m₀)
    (hrt : fty.ret.ty.nonAtomic = .void) (hvs : vs = [.ptr q])
    (hab : ∀ abis, ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m₀ ((argTys es).zip vs) m₀ abis →
      abis = [.mk 64 x])
    (hq : (q = .addr 0 ∧ x = 0) ∨ ∃ n, HeapPtr m₀ q b ∧ HeapLive m₀ b n x.toNat)
    (hok : MemOK m₀) (hH : HeapOK m₀ log)
    (hIK : IKeep I K) (hI : I (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk m₀, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "free" [.mk 64 x] sp]))
    (hIr : ∀ s sp M, memOf s = some M → NoHeapAt M x.toNat → I (s, log) → I (s, log ++ freeEvs x sp))
    (hW : ∀ c', FreeW c' → W c')
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (h : ∀ sp hh M fp, Reads fp → (∃ t knr, ExtCallOK L E m₀ a.unit "free" fty (argTys es) vs hh t knr) →
      FreeRet m₀ hh ⟨a.unit, fty, argTys es, vs⟩ x b M → MemOK M → Kept K m₀ M →
      I (.expr (.val .void fp) c kk a stk M, log ++ freeEvs x sp) →
      Reach (openLTS L E) I W Q (.expr (.val .void fp) c kk a stk M, log ++ freeEvs x sp)) :
    Reach (openLTS L E) I W Q (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk m₀, log) := by
  obtain ⟨blk₀, hb₀, -, hkd₀⟩ := hk.blk
  subst hvs
  have hne := hH.1
  replace hq : (q = .addr 0 ∧ x = 0) ∨ ∃ n, HeapPtr m₀ q b ∧ HeapLive m₀ b n x.toNat ∧
      Libc.mallocLive log x.toNat = true := by
    rcases hq with hq | ⟨n, hp, hl⟩
    · exact .inl hq
    · obtain ⟨blk, hb, hal, -, -, ho, ha, -⟩ := id hl
      obtain ⟨y, hy, hml, -⟩ := hH.2 b blk hb hal ho
      rw [ha] at hy; cases hy
      exact .inr ⟨n, hp, hl, hml⟩
  obtain ⟨t, ts, hts⟩ : ∃ t ts, argTys es = t :: ts := by
    obtain ⟨abis₀, hta₀, -⟩ := hk.handoff.1
    have := hab _ hta₀
    subst this
    revert hta₀
    cases argTys es with
    | nil => intro hta₀; cases hta₀
    | cons t ts => intro _; exact ⟨t, ts, rfl⟩
  have hviews : ∀ (m : Mem), m.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) (argTys es) [.ptr q] =
      [.ptr (m.ptrView q)] := by
    intro m; rw [hts]; simp [Mem.argViewsAt, Mem.argViewAt, Mem.argView]
  have hfill : ∀ (m : Mem) d, m.argViewsFill L.target (L.comps a.unit) (L.enums a.unit) d (argTys es) [.ptr q] =
      [.ptr (m.ptrView q)] := by
    intro m d; rw [hts]; simp [Mem.argViewsFill, Mem.argViewFill, Mem.argView, List.zipIdx]
  refine reach_extG (C := Libc.free) hc hE free_retOnly (fun _ => free_retPlaces.at _) hk ?_
    (by rw [hviews]; exact free_pre hq) hIK hI ?_ ?_ hW hfs hv ?_
  · intro k h'
    exact preOK_handoff hb₀ hkd₀ hk.handoff hok.minv (fun V => by rw [hE, hviews]; exact free_pre hq)
      (fun d V => by rw [hE, hfill]; exact free_pre hq) (h'.pos hv)
  · intro hh abis sp fp hI' hta
    obtain rfl := hab abis hta
    exact hIc _ sp (hIK _ _ log m₀ _ rfl rfl (Kept.of_blocks rfl (Nat.le_refl _)) hI')
  · intro hh abis hta
    refine ⟨x, hab abis hta, hrt, ?_⟩
    rcases hq with ⟨-, rfl⟩ | ⟨n, -, ⟨blk, hb, hal, -, -, ho, ha, -⟩, -⟩
    · exact .inl rfl
    · exact .inr ⟨b, blk, hb, hal, ho, ha⟩
  · intro hh abis sp r ops m₁ m₂ v fp hfp hta hx hal hops hof hIw
    obtain rfl := hab abis hta
    obtain ⟨x', hx', ops', he, hcase⟩ := hal
    simp only [List.cons.injEq, AbiVal.mk.injEq, and_true, true_and] at hx'
    subst hx'
    cases he
    rw [hrt] at hof
    cases hof
    have hok₁ := memOK_callMem (L := L) (a := a) (sym := "free") (h := hh) (fty := fty) (es := es) (vs := [.ptr q]) hok (argVals_ambJoin hok hv)
    rcases hcase with ⟨rfl, rfl⟩ | ⟨hx0, rfl⟩
    · cases hops
      have hbl : ((callMem L a m₀ "free" hh fty es [.ptr q]).popView).blocks = m₀.blocks := rfl
      have hKt : Kept K m₀ (callMem L a m₀ "free" hh fty es [.ptr q]).popView := Kept.of_blocks hbl (Nat.le_refl _)
      have hevs : log ++ [.extCall "free" [.mk 64 0] sp, .extRet none []] = log ++ freeEvs 0 sp := by
        simp [freeEvs]
      rw [hevs]
      exact h sp hh _ _ (reads_settleCall hfp) hx (.inl ⟨rfl, hbl, rfl⟩) (memOK_popView hok₁) hKt
        (hIr _ sp _ rfl (fun b' blk' hb' ha ho e => by
            obtain ⟨y, hy, -, hy0⟩ := hH.2 b' blk' (by rw [← hbl]; exact hb') ha ho
            rw [e] at hy; cases hy; exact hy0 rfl)
          (hIK _ _ log m₀ _ rfl rfl hKt hI (HeapSame.of_blocks hbl).ok))
    · rcases hq with ⟨-, rfl⟩ | ⟨n, -, ⟨blk, hb, hal, -, -, ho, ha, -⟩, -⟩
      · exact absurd rfl hx0
      obtain ⟨b', blk', hb', hal', ho', ha', rfl⟩ := envOps_free_one hops
      change m₀.blocks b' = some blk' at hb'
      obtain rfl : b = b' := Classical.byContradiction fun hbb => by
        exact hbb (hne.unique hok.minv hb hal ho ha hb' (by simpa using hal') ho' ha')
      rw [hb] at hb'; cases hb'
      have hevs : log ++ [.extCall "free" [.mk 64 x] sp, .extRet none [.free x.toNat]] = log ++ freeEvs x sp := by
        simp only [freeEvs, ite_eq_right hx0]
      rw [hevs]
      have hfb : (((callMem L a m₀ "free" hh fty es [.ptr q]).free b blk).popView).blocks b =
          some { blk with alive := false, died := some m₀.clock } := by
        simp [Mem.free, Mem.update]; rfl
      have hold : ∀ b', b' ≠ b → (((callMem L a m₀ "free" hh fty es [.ptr q]).free b blk).popView).blocks b' =
          m₀.blocks b' := by
        intro b' hne'; simp [Mem.free, Mem.update, hne']; rfl
      have hKt : Kept K m₀ ((callMem L a m₀ "free" hh fty es [.ptr q]).free b blk).popView := by
        refine ⟨fun b'' blk'' hb'' => ?_, fun b'' blk'' hb'' => ?_, Nat.le_refl _⟩
        · by_cases e : b'' = b
          · subst e; rw [hfb] at hb''; cases hb''
            exact .inr ⟨blk, hb, rfl, fun _ => rfl⟩
          · exact .inr ⟨blk'', by rw [← hold _ e]; exact hb'', rfl, fun _ => rfl⟩
        · by_cases e : b'' = b
          · subst e; exact ⟨_, hfb⟩
          · exact ⟨blk'', by rw [hold _ e]; exact hb''⟩
      have hHS : HeapSame m₀ ((callMem L a m₀ "free" hh fty es [.ptr q]).free b blk).popView := by
        intro b' blk' hb' ha' ho'
        by_cases e : b' = b
        · subst e; rw [hfb] at hb'; cases hb'; simp at ha'
        · rw [hold _ e] at hb'; exact ⟨blk', hb', ha', ho', rfl, .inr rfl⟩
      have hnh : NoHeapAt ((callMem L a m₀ "free" hh fty es [.ptr q]).free b blk).popView x.toNat := by
        intro b' blk' hb' ha' ho' hx'
        by_cases e : b' = b
        · subst e; rw [hfb] at hb'; cases hb'; simp at ha'
        · rw [hold _ e] at hb'
          exact e (hne.unique hok.minv hb' ha' ho' hx' hb hal ho ha)
      exact h sp hh _ _ (reads_settleCall hfp) hx (.inr ⟨hx0, blk, hb, hfb, hold, rfl⟩)
        (memOK_popView (hok₁.free hb hal)) hKt (hIr _ sp _ rfl hnh (hIK _ _ log m₀ _ rfl rfl hKt hI hHS.ok))
end

end VerifiedCC.Logic.VCG
