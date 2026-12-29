/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachStore
import TrackerTheorems.VCG.HeapIte
import TrackerTheorems.VCG.Examples.PtrEq

/-!
# The store layers' interfaces, consumed

Uses of what the store layers' rules give their continuations, beyond the
frame: the fields `KeptOut` keeps besides the blocks, the entry memory
`AtMem` names, the paired choice update of a heap condition; the else
branch of a pointer test; and `StoreOK` refusing a shared destination for
an ambiguous pointer with a private candidate, and a partial overwrite
completing a pointer in an existing shared cell.
-/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- `i = 1;` keeps the counter and the call record (`KeptOut.rest`), here
`8` and `r`. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) {s : Slot} (hl : look S "i" = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {t : QualType} {l : SrcPos} (hlo : LayOK L A t (.int n sg al))
    {rhs : Ast.Expr} (hv : VerifiedCC.Logic.pureVal ⟨L, A⟩ M rhs = some 1) {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} (hK : ∀ b, K b → b < m₀.next) (h8 : M.ambNext = 8)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.local "i")) t .lvalue l) rhs) ty cat loc)) k A stk M, log))
    (hk : ∀ M', M'.ambNext = 8 → M'.extCalls = M.extCalls → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var (.local "i")) t .lvalue l) rhs) ty cat loc)) k A stk M, log) :=
  reach_vcg_assign hIK hF hl hlay hlo hv rfl hK hI fun M' _ hko hI' => hk M' (hko.ambNext.trans h8) hko.extCalls hI'

/-- A function's entry (the ordinary one) knows the caller's counter. -/
example {u : Nat} {m : Mem} {ps : List Param} {vs : List Val} {xs : List String} {A₀ : Act} {s : Stmt}
    (hok : MemOK m) (hn : ps.map (·.var.name) = xs) (hA : A = bindFrom A₀ xs m.next) (hnd : xs.Nodup)
    {ls : List Lay} (hp : ParamsOK L A ps vs ls) (h8 : m.ambNext = 8) (hv : AmbJoin m (ValsAmb vs))
    (hI : I (.stmt s k A stk (pushArgs (L.declTy u) m ps vs), log))
    (hk : ∀ M', M'.ambNext = 8 → Fr L m A [⟨m.next, vs.length, namedSlots xs vs ls m.next⟩] M' →
      I (.stmt s k A stk M', log) → Reach (openLTS L E) I W Q (.stmt s k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt s k A stk (pushArgs (L.declTy u) m ps vs), log) :=
  reach_vcg_entry hok hn hA hnd hp hI fun M' hat hF hI' => by
    have hr := stepRest_pushArgs (L.declTy u) m ps vs
    rw [← hat.eq] at hr
    exact hk M' ((congrArg Mem.ambNext hr : (stepRest M').ambNext = (stepRest m).ambNext).trans h8) hF hI'

/-- A heap condition's branch knows the entry memory's counter, through
the paired choice update. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) {cnd : Ast.Expr} {t f : Stmt} {E' : List HCell}
    (hE : HCells M E') (hf : HFrag cnd) {x : Int} (hv : pureVal ⟨L, A⟩ (hview M E') cnd = some x)
    (h8 : m₀.ambNext = 8) (hI : I (.stmt (.ite cnd t f) k A stk M, log))
    (h : ∀ m₀' M' : Mem, m₀'.ambNext = 8 → m₀'.extCalls = m₀.extCalls → M'.ambNext = M.ambNext →
      I (.stmt (if x ≠ 0 then t else f) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (if x ≠ 0 then t else f) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite cnd t f) k A stk M, log) :=
  reach_vcg_iteTo hIK hF hE hf hv hI fun m₀' M' _ _ _ _ _ hq _ _ hI' => by
    obtain ⟨g, rfl, rfl, -⟩ := hq
    exact h _ _ h8 rfl rfl hI'

/-- A heap condition's branch keeps a choice the entry memory recorded,
through the exported table. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) {cnd : Ast.Expr} {t f : Stmt} {E' : List HCell}
    (hE : HCells M E') (hf : HFrag cnd) {x : Int} (hv : pureVal ⟨L, A⟩ (hview M E') cnd = some x)
    (h3 : m₀.ambChoice 3 = some true) (hI : I (.stmt (.ite cnd t f) k A stk M, log))
    (h : ∀ M' : Mem, M'.ambChoice 3 = some true →
      I (.stmt (if x ≠ 0 then t else f) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (if x ≠ 0 then t else f) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite cnd t f) k A stk M, log) :=
  reach_vcg_iteTo hIK hF hE hf hv hI fun _ M' _ _ _ _ _ hq _ _ hI' => by
    obtain ⟨g, rfl, -, hg⟩ := hq
    exact h _ (hg 3 true h3) hI'

/-- The pointer test `if (p != NULL) ..` with `p` null takes the else
branch, which keeps a heap cell's value. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) {b : BlockId} (h7 : cellValAt M b 0 4 true 4 = some 7)
    {s : Slot} (hl : look S "p" = some s) (hlay : s.lay = .ptr) (hv : s.v = .ptr (.addr 0))
    (hlo : LayOK L A PtrEqEx.ipT .ptr) {t e : Stmt} (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (PtrEqEx.cmpE .ne (PtrEqEx.rd "p") (PtrEqEx.nullE PtrEqEx.ipT)) t e) k A stk M, log))
    (he : ∀ M', cellValAt M' b 0 4 true 4 = some 7 → I (.stmt e k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt e k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.ite (PtrEqEx.cmpE .ne (PtrEqEx.rd "p") (PtrEqEx.nullE PtrEqEx.ipT)) t e) k A stk M, log) := by
  have hc : condVal ⟨L, A⟩ M (PtrEqEx.cmpE .ne (PtrEqEx.rd "p") (PtrEqEx.nullE PtrEqEx.ipT)) = some 0 := by
    rw [show condVal ⟨L, A⟩ M (PtrEqEx.cmpE .ne (PtrEqEx.rd "p") (PtrEqEx.nullE PtrEqEx.ipT)) = some _ by c_val]
    rfl
  exact reach_vcg_iteC hIK hF hc hK hI (fun _ _ _ _ _ _ _ => by contradiction)
    (fun _ M' _ ho _ _ hI' => by obtain ⟨cs, rfl, -⟩ := ho; exact he _ (by rw [cellValAt_eqB rfl]; exact h7) hI')

end

section storeOK
variable {M : Mem} {b : BlockId}

/-- A shared destination refuses an ambiguous pointer's fragment whose
second candidate is private. -/
example {blk blk₂ : Block} {b₁ b₂ : BlockId} {i : Nat} {sb : PtrSub} (hb : M.blocks b = some blk)
    (hsh : blk.shared = true) (hb₂ : M.blocks b₂ = some blk₂) (hs₂ : blk₂.shared = false) :
    ¬ StoreOK M b [.frag (.amb b₁ b₂ i sb) 0] := by
  rintro (hns | hsb)
  · simp [hns blk hb] at hsh
  · obtain ⟨blk', h', hs', -⟩ := hsb _ (List.mem_singleton_self _) _ _ rfl b₂ (.inr ⟨_, _, _, _, rfl, .inr rfl⟩)
    rw [hb₂] at h'; cases h'; simp [hs₂] at hs'

/-- **A partial overwrite completing a pointer in a shared block**: an
existing shared, readable eight-byte cell holds fragments 0–3 of a pointer
and `.undef` at 4, so it reads no pointer; writing fragments 4–7 keeps the
memory sound (the referent shared with an address) and the cell then reads
the pointer. -/
example (hok : MemOK M) {b₁ : BlockId} {o : Nat} {psb : PtrSub} {blk₁ : Block} (hb₁ : M.blocks b₁ = some blk₁)
    (hs₁ : blk₁.shared = true) (ha₁ : blk₁.addr.isSome = true) {blk : Block} {al : Nat}
    (hb : M.blocks b = some blk) (_hsh : blk.shared = true) (hrd : ReadOK blk 0 8 al)
    (hpre : ∀ j, j < 4 → blk.contents j = .frag (.blk b₁ o psb) j) (h4 : blk.contents 4 = .undef) :
    ptrCellAt M b 0 al = none ∧
      MemOK (VerifiedCC.Logic.setMem M b 4 ((List.range' 4 4).map fun j => .frag (.blk b₁ o psb) j)) ∧
      ptrCellAt (VerifiedCC.Logic.setMem M b 4 ((List.range' 4 4).map fun j => .frag (.blk b₁ o psb) j)) b 0 al =
        some (.blk b₁ o psb) := by
  refine ⟨?_, hok.setMem_store (.inr fun x hx p k e b₀ hp => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    cases e
    rcases hp with ⟨_, _, e⟩ | ⟨_, _, _, _, e, _⟩ <;> cases e
    exact ⟨blk₁, hb₁, hs₁, ha₁⟩) 4
    (AmbJoin.none fun _ _ _ ⟨_, _, hm⟩ => by obtain ⟨j, -, e⟩ := List.mem_map.mp hm; cases e), ?_⟩
  · simp [ptrCellAt, hb, hrd, Mem.wholePtr, Mem.getBytes, List.range_succ, hpre 0 (by omega), h4]
  · have hrd' : ReadOK (Mem.setBytes blk 4 ((List.range' 4 4).map fun j => .frag (.blk b₁ o psb) j)) 0 8 al := by
      simpa [ReadOK, BlkAligned, Block.isObject, Mem.setBytes, blockVolFree] using hrd
    have hg : Mem.getBytes (Mem.setBytes blk 4 ((List.range' 4 4).map fun j => .frag (.blk b₁ o psb) j)) 0 8 =
        (List.range 8).map fun i => (.frag (.blk b₁ o psb) i : AByte) := by
      simp [Mem.getBytes, Mem.setBytes, List.range_succ, List.range', hpre 0 (by omega),
        hpre 1 (by omega), hpre 2 (by omega), hpre 3 (by omega)]
    simp only [ptrCellAt, setMem_blocks_self hb, hrd', ite_true, hg]
    simp [Mem.wholePtr, List.range_succ]

end storeOK

end VerifiedCC.Logic.VCG.Examples
