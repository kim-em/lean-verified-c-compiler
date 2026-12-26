/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachStore

/-!
# The heap mode's effects, and stores of pointers into shared blocks

* A frame at the heap mode keeps a live block of the environment's heap
  allocated past its entry memory's `next`, the ambiguity counter bumped,
  through a scope's close and the return (`FrB.bumpAmb`, `FrB.pop`,
  `FrB.ret`'s `KeepsH`).
* `StoreOK` for a pointer's bytes: a null pointer's, a pointer to a shared
  block with an address, an ambiguous pointer's whose two candidates are
  both (`StoreOK.encode_ptr`), and the memory sound after the store
  (`MemOK.setMem_store`).
* A block with an object slot (`Lay.obj`): entered, its declaration
  `struct S s;` under either initialisation, a member written and read
  back, a heap cell unchanged throughout.
-/

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

namespace VerifiedCC.Logic.VCG.Examples

/-- A live heap block past the entry memory's `next` and a bumped
ambiguity counter survive a scope's close and the return, at the heap
mode: the block alive, the counter exactly one past the memory's. -/
example {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {c n : Nat} {τ : List Slot}
    (hF : FrB true L m₀ A (⟨c, n, τ⟩ :: S) M) {b : BlockId} (hh : HeapBlock M b) (hal : M.isAlive b)
    {k : Cont} (hk : k.scopes = scopes S) :
    KeepsH m₀ ((M.bumpAmb.freeAll (List.range' c n)).freeAll k.scopes) ∧
      ((M.bumpAmb.freeAll (List.range' c n)).freeAll k.scopes).isAlive b ∧
      ((M.bumpAmb.freeAll (List.range' c n)).freeAll k.scopes).ambNext = M.ambNext + 1 := by
  obtain ⟨hkp, -⟩ := hF.bumpAmb.pop.ret hk
  refine ⟨KeepsB.true_iff.mp hkp, ?_, ?_⟩
  rotate_left
  · rw [(keptOut_freeAll _ _).ambNext, (keptOut_freeAll _ _).ambNext]; rfl
  have hS : b ∉ k.scopes := by
    rw [hk]; intro hm
    simp only [scopes, List.mem_flatten, List.mem_map] at hm
    obtain ⟨_, ⟨s, hs, rfl⟩, hb⟩ := hm
    exact hF.heap_notScope hh (c := s.c) (n := s.k)
      (by simp only [bounds, List.mem_reverse, List.mem_map]; exact ⟨s, List.mem_cons_of_mem _ hs, rfl⟩) hb
  have hR : b ∉ List.range' c n := hF.heap_notScope hh (by simp [bounds_cons])
  obtain ⟨blk, hb, ha⟩ := hal
  exact ⟨blk, by rw [freeAll_blocks_notMem _ _ hS, freeAll_blocks_notMem _ _ hR]; exact hb, ha⟩

section storeOK
variable {M : Mem} {b : BlockId} {c : Chunk} {bs : List AByte}

/-- A null pointer's bytes may go into a shared block: they name no block. -/
example (h : Mem.encode c (.ptr (.addr 0)) = some bs) : StoreOK M b bs :=
  StoreOK.encode_ptr h fun _ hp => by rcases hp with ⟨_, _, e⟩ | ⟨_, _, _, _, e, _⟩ <;> cases e

/-- A pointer to a shared block with an address may. -/
example {b₁ : BlockId} {o : Nat} {sb : PtrSub} {blk : Block} (h : Mem.encode c (.ptr (.blk b₁ o sb)) = some bs)
    (hb : M.blocks b₁ = some blk) (hsh : blk.shared = true) (had : blk.addr.isSome = true) : StoreOK M b bs :=
  StoreOK.encode_ptr h fun b₀ hp => by
    rcases hp with ⟨_, _, e⟩ | ⟨_, _, _, _, e, _⟩ <;> cases e
    exact ⟨blk, hb, hsh, had⟩

/-- An ambiguous pointer may when both of its candidates are shared and
have an address. -/
example {b₁ b₂ : BlockId} {i : Nat} {sb : PtrSub} {blk₁ blk₂ : Block}
    (h : Mem.encode c (.ptr (.amb b₁ b₂ i sb)) = some bs) (hb₁ : M.blocks b₁ = some blk₁) (hs₁ : blk₁.shared = true)
    (ha₁ : blk₁.addr.isSome = true) (hb₂ : M.blocks b₂ = some blk₂) (hs₂ : blk₂.shared = true)
    (ha₂ : blk₂.addr.isSome = true) : StoreOK M b bs :=
  StoreOK.encode_ptr h fun b₀ hp => by
    rcases hp with ⟨_, _, e⟩ | ⟨_, _, _, _, e, h₀⟩
    · cases e
    · cases e
      rcases h₀ with rfl | rfl
      · exact ⟨blk₁, hb₁, hs₁, ha₁⟩
      · exact ⟨blk₂, hb₂, hs₂, ha₂⟩

/-- ... and the memory stays sound after the store. -/
example {b₁ : BlockId} {o : Nat} {sb : PtrSub} {blk : Block} (hok : MemOK M)
    (h : Mem.encode c (.ptr (.blk b₁ o sb)) = some bs) (hb : M.blocks b₁ = some blk) (hsh : blk.shared = true)
    (had : blk.addr.isSome = true) (off : Nat) : MemOK (VerifiedCC.Logic.setMem M b off bs) :=
  hok.setMem_store (StoreOK.encode_ptr h fun b₀ hp => by
    rcases hp with ⟨_, _, e⟩ | ⟨_, _, _, _, e, _⟩ <;> cases e
    exact ⟨blk, hb, hsh, had⟩) off (AmbJoin.encode_blk h)

end storeOK

section objBlock
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- `{ struct S s; s.f = 7; ... }` at the heap mode: the block entered
with an object slot, the declaration under either initialisation, the
member written and read back, and a heap cell (`*p == 5`) kept
throughout. The member's place and slot are premises over the object's
cell (`ha`, `hs`). -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) {n al : Nat}
    (hd : DeclsOK L A ["s"] [.obj n al]) (hnew : ∀ s ∈ flat S, s.x ∉ ["s"]) (hK : ∀ b, K b → b < m₀.next)
    {b : BlockId} (hh : HeapBlock M b) (h5 : cellValAt M b 0 4 true 4 = some 5)
    {lv : LocalVar} (hlv : (bindFrom A ["s"] M.next).localVar "s" = some lv) (hcomp : holdsComp lv.type.ty = true)
    (hn : objSize L.target (L.comps (bindFrom A ["s"] M.next).unit) (L.enums (bindFrom A ["s"] M.next).unit)
      lv.type.ty = some n)
    {lhs rhs : Ast.Expr} {off : Nat} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (ha : ∀ M₂, CellAt M₂ M.next n al →
      AsgL ⟨L, bindFrom A ["s"] M.next⟩ M₂ lhs rhs M.next off (.int 4 true) 4 (.int 7)
        ((bytesOfInt 4 7).map AByte.int))
    (hs : ∀ M₂, CellAt M₂ M.next n al → SlotAt M₂ M.next off 4 4)
    (hI : I (.stmt (.block #["s"] #[.init "s" #[], .expr (.mk (.assign lhs rhs) ty cat loc)]) k A stk M, log))
    (hk : ∀ M₃, cellValAt M₃ M.next off 4 true 4 = some 7 → cellValAt M₃ b 0 4 true 4 = some 5 →
      I (.stmt .null (.seq [] (.endBlock (List.range' M.next 1) k)) (bindFrom A ["s"] M.next) stk M₃, log) →
      Reach (openLTS L E) I W Q
        (.stmt .null (.seq [] (.endBlock (List.range' M.next 1) k)) (bindFrom A ["s"] M.next) stk M₃, log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.block #["s"] #[.init "s" #[], .expr (.mk (.assign lhs rhs) ty cat loc)]) k A stk M, log) := by
  have hbM : b < M.next := hF.heap_lt hh
  refine reach_vcg_block (xs := #["s"]) hIK hF hd (by simp) hnew hK hI fun M₁ hF₁ hko₁ hI₁ => ?_
  have h5₁ : cellValAt M₁ b 0 4 true 4 = some 5 := by rw [hko₁.cellValAt hbM List.not_mem_nil]; exact h5
  have hl₁ : look (⟨M.next, ["s"].length, newSlots ["s"] [.obj n al] M.next⟩ :: S) "s" =
      some ⟨"s", M.next, .obj n al, .undef⟩ := by simp [look, lookL, flat, newSlots]
  refine reach_nullSeq hIK hI₁ fun hI₂ => ?_
  refine reach_vcg_initNoneObj hIK hF₁ hl₁ rfl hlv hcomp hn hK hI₂ fun z _ hF₂ hI₃ => ?_
  refine reach_nullSeq hIK hI₃ fun hI₄ => ?_
  have hl₂ : look (upd (⟨M.next, ["s"].length, newSlots ["s"] [.obj n al] M.next⟩ :: S) "s" .undef) "s" =
      some ⟨"s", M.next, .obj n al, .undef⟩ := by simp [look, lookL, flat, newSlots, upd, updL]
  have hc₂ : CellAt (VerifiedCC.Logic.setMem M₁ M.next 0 (List.replicate n z)) M.next n al := by
    have := (hF₂.base.slots _ (lookL_mem hl₂).1).val; exact this.objCell
  refine reach_vcg_assignObj hIK hF₂ hl₂ rfl (ha _ hc₂) hK hI₄ fun _ _ hI₅ => hk _ ?_ ?_ hI₅
  · rw [cellValAt_setMem_self (hs _ hc₂).readAt]; rfl
  · have hne : b ≠ M.next := Nat.ne_of_lt hbM
    rw [cellValAt_eqB (setMem_blocks_ne hne), cellValAt_eqB (setMem_blocks_ne hne)]; exact h5₁

end objBlock

/-! ### A function's entry knows its memory

`reach_vcg_entryH`'s `AtMem` gives the continuation the entry memory
itself, so the caller's ambiguity counter and external-call record
(`stepRest_pushArgs`), which the frame does not track. -/

/-- At the entry, the counter is the caller's, here `8`. -/
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {log : List Event} {u : Nat} {m : Mem}
    {ps : List Param} {vs : List Val} {xs : List String} {A₀ A : Act} {s : Stmt} {k : Cont} {stk : List Frame}
    (hok : MemOK m) (hn : ps.map (·.var.name) = xs) (hA : A = bindFrom A₀ xs m.next) (hnd : xs.Nodup)
    {ls : List Lay} (hp : ParamsOK L A ps vs ls) (h8 : m.ambNext = 8) (hv : AmbJoin m (ValsAmb vs))
    (hI : I (.stmt s k A stk (pushArgs (L.declTy u) m ps vs), log))
    (hk : ∀ M', M'.ambNext = 8 → M'.extCalls = m.extCalls →
      FrB true L m A [⟨m.next, vs.length, namedSlots xs vs ls m.next⟩] M' →
      I (.stmt s k A stk M', log) → Reach (openLTS L E) I W Q (.stmt s k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt s k A stk (pushArgs (L.declTy u) m ps vs), log) :=
  reach_vcg_entryH hok hn hA hnd hp hI fun M' hat hF hI' => by
    have hr := stepRest_pushArgs (L.declTy u) m ps vs
    rw [← hat.eq] at hr
    exact hk M' ((congrArg Mem.ambNext hr : (stepRest M').ambNext = (stepRest m).ambNext).trans h8)
      (congrArg Mem.extCalls hr : (stepRest M').extCalls = (stepRest m).extCalls) hF hI'

/-- `c_rule` with a rule whose instance argument is fixed only once the
rule is applied (`Inhabited α`, `α` from the goal). -/
theorem cRuleInst {α : Type} [Inhabited α] (_ : True) : Nonempty α := ⟨default⟩

example : Nonempty Nat := by c_rule cRuleInst True.intro

end VerifiedCC.Logic.VCG.Examples
