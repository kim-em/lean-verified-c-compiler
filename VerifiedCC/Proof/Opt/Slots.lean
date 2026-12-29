/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.Slots
import VerifiedCC.Proof.Linearise.Goto
import VerifiedCC.Proof.Linearise.LA

/-!
# A slot discipline gives fresh allocations

docs/design/OPT.md, section 2.2. `freshAllocs_of_slotDisc`: if every unit
of a link has a slot discipline (`Opt.SlotDisc`), then in every state the
linked program reaches, from any startup memory and in any environment,
an `alloc` names distinct slots none of whose current binding is in the
activation's live list (`Bridge.FreshAllocs'`: `a.instances ss = []`).
It takes `Cfg.Ok` too: an `alloc` names static slots only, which are not
the function's dynamic slots. The dynamic allocations' freshness is in
`Proof/Opt/SlotsDyn.lean`.
An older instance of a slot rebound by a second parameter of the same
slot could stay live; `Cfg.FuncOk.paramsNodup` (of every function, by `Cfg.Ok`) excludes that case from
`Pre`, and the theorem does not need it. The proof is an invariant of the linked
program's own executions (`Disc`), with no reference to a source
program, so it holds of the output of a pass that removes undefined
behaviour (whose later states may have no reachable source state to
inherit freshness from).

The invariant (`ActDisc`), for each activation, running or suspended,
whose block continues with `body` and `term`: for some annotation `A`
checked of its function, and some set `D` from which the rest of the
block respects `A`, every static slot outside `D` has its current
binding absent from the live list (a `dynAlloc` or an `alloca` leaves
`D` unchanged); the function is `FuncOk`, and the rest of the block
allocates no dynamic slot by `alloc`; the
live list has no duplicates, and its instances and the slots' current
instances are below the memory's next block identifier, which
allocation takes. So `alloc ss` with `ss` outside `D` finds none of
`ss` live; `alloc ss` adds the slots `ss` to `D` and their new
instances, which are new blocks, to the live list; `free ss` removes
the slots' instances from the live list (and `ss` from `D`); a jump to a label
enters a set its annotation includes, and a call or a call in starts
at the entry, whose set includes the parameter slots, the only slots
`BindParams` gives an instance.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Sem VerifiedCC.Compile.Opt
open VerifiedCC.C (Mem Event EnvSpec BlockId Val)
open VerifiedCC.Bridge (frameAct)
open VerifiedCC.Bridge.LiveOwner (OwnK)

/-! ## Facts about allocation -/

/-- `AllocSlots`: the blocks it takes are distinct and at or above the
memory's `next`, so distinct from the identifiers the activation
invariant tracks (the slots' current instances and the live list, which
it bounds below `next`). Absence from the memory's block table is not
claimed here, and the invariant does not give it; the other slots keep
their instances. -/
theorem allocSlots_fresh {f : Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ss : List SlotId}
    {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId} (h : Cfg.AllocSlots f u σ m ss σ' m' bs) :
    (∀ b ∈ bs, m.next ≤ b) ∧ bs.Nodup ∧ ∀ x, x ∉ ss → σ' x = σ x := by
  induction h with
  | nil => exact ⟨fun _ h => (by cases h), List.nodup_nil, fun _ _ => rfl⟩
  | @cons σ m s ss d σ₁ m₁ bs _ _ hrest ih =>
    obtain ⟨hge, hnd, hsl⟩ := ih
    refine ⟨fun b hb => ?_, ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ _) (hge b hb)
    · exact List.nodup_cons.2 ⟨fun hm => Nat.not_succ_le_self _ (hge _ hm), hnd⟩
    · simp only [List.mem_cons, not_or] at hx
      rw [hsl x hx.2, Bridge.WaitStep.setSlot_ne hx.1]

/-- `BindParams`: as `allocSlots_fresh`, for the parameter slots. -/
theorem bindParams_fresh {f : Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ps : List (SlotId × Sty)}
    {vs : List Val} {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId}
    (h : Cfg.BindParams f u σ m ps vs σ' m' bs) :
    (∀ b ∈ bs, m.next ≤ b) ∧ bs.Nodup ∧ ∀ x, x ∉ ps.map (·.1) → σ' x = σ x := by
  induction h with
  | nil => exact ⟨fun _ h => (by cases h), List.nodup_nil, fun _ _ => rfl⟩
  | @cons σ m s t ps v vs d m₂ σ₁ m₁ bs _ _ hS _ ih =>
    obtain ⟨hge, hnd, hsl⟩ := ih
    have hn := (OwnK.initialise hS).next
    refine ⟨fun b hb => ?_, ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans hn (hge b hb))
    · exact List.nodup_cons.2 ⟨fun hm => Nat.not_succ_le_self _ (Nat.le_trans hn (hge _ hm)), hnd⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hx
      rw [hsl x hx.2, Bridge.WaitStep.setSlot_ne hx.1]

theorem allocSlots_bound {f : Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ss : List SlotId}
    {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId} (h : Cfg.AllocSlots f u σ m ss σ' m' bs) :
    (∀ x b, σ x = some b → b < m.next) → ∀ x b, σ' x = some b → b < m'.next := by
  induction h with
  | nil => exact id
  | @cons σ m s ss d σ₁ m₁ bs _ _ _ ih =>
    intro h1
    apply ih
    intro x b hx
    unfold Cfg.setSlot at hx
    split at hx
    · cases hx; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h1 x b hx)

/-! ## The invariant -/

/-- **The slot discipline's invariant of an activation** whose block
continues with `body` and `term`, below block identifier `n`. `A` is the
checked annotation, of block entries; `D` is the set at this point
inside the block (`A` at the entry, transferred through the instructions
already run), from which the rest of the block respects `A`. -/
def ActDisc (n : Nat) (a : Act) (body : List Inst) (term : Term) : Prop :=
  (∃ A, funcOk a.fn A = true ∧ ∃ D, tailOk A D body term = true ∧
      ∀ s, s ∉ D → s ∉ a.fn.dynIds → a.instances [s] = []) ∧
    (∀ x b, a.slots x = some b → b < n) ∧ (∀ b ∈ a.live, b < n) ∧ a.live.Nodup ∧
    FuncOk a.fn ∧ ∀ i ∈ body, ∀ s ∈ i.allocSlots, s ∉ a.fn.dynIds

def FrameDisc (n : Nat) : Frame → Prop
  | .internal _ body term a => ActDisc n a body term
  | .pending _ _ _ _ _ body term a => ActDisc n a body term

/-- **The invariant**: every activation, running or suspended. -/
def Disc : State → Prop
  | .run body term a stk m => ActDisc m.next a body term ∧ ∀ fr ∈ stk, FrameDisc m.next fr
  | .wait stk m => ∀ fr ∈ stk, FrameDisc m.next fr
  | _ => True

theorem ActDisc.mono {n n' : Nat} {a : Act} {body term} (h : ActDisc n a body term) (hn : n ≤ n') :
    ActDisc n' a body term :=
  ⟨h.1, fun x b hx => Nat.lt_of_lt_of_le (h.2.1 x b hx) hn, fun b hb => Nat.lt_of_lt_of_le (h.2.2.1 b hb) hn,
    h.2.2.2⟩

theorem FrameDisc.mono {n n' : Nat} {fr : Frame} (h : FrameDisc n fr) (hn : n ≤ n') : FrameDisc n' fr := by
  cases fr <;> exact ActDisc.mono h hn

theorem stk_mono {stk : List Frame} {n n' : Nat} (h : ∀ fr ∈ stk, FrameDisc n fr) (hn : n ≤ n') :
    ∀ fr ∈ stk, FrameDisc n' fr := fun fr hf => (h fr hf).mono hn

theorem stk_recordEv {stk : List Frame} {n : Nat} (h : ∀ fr ∈ stk, FrameDisc n fr) (ev : Event) :
    ∀ fr ∈ Cfg.recordEv stk ev, FrameDisc n fr := by
  match stk, h with
  | [], h => exact h
  | .internal .. :: _, h =>
    intro fr hf
    simp only [Cfg.recordEv, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact h _ (List.mem_cons_self ..)
    · exact stk_recordEv (fun f hf => h f (List.mem_cons_of_mem _ hf)) ev fr hf
  | .pending .. :: _, h =>
    intro fr hf
    simp only [Cfg.recordEv, List.mem_cons] at hf
    rcases hf with rfl | hf
    · have := h _ (List.mem_cons_self ..); exact this
    · exact h fr (List.mem_cons_of_mem _ hf)

/-- The invariant depends on an activation's function, slots and live
list only. -/
theorem ActDisc.congr {n : Nat} {a a' : Act} {body term} (h : ActDisc n a body term) (hf : a'.fn = a.fn)
    (hs : a'.slots = a.slots) (hl : a'.live = a.live) : ActDisc n a' body term := by
  obtain ⟨⟨A, hA, D, hD, hi⟩, h2, h3, h4, h5, h6⟩ := h
  refine ⟨⟨A, hf ▸ hA, D, hD, fun s hs' hd => ?_⟩, hs ▸ h2, hl ▸ h3, hl ▸ h4, hf ▸ h5, hf ▸ h6⟩
  simp only [Act.instances, hs, hl]; exact hi s hs' (hf ▸ hd)

theorem ActDisc.setDst {n : Nat} {a : Act} {body term} (h : ActDisc n a body term) (dst : Option ATemp) (v : Val) :
    ActDisc n (a.setDst dst v) body term := by
  apply h.congr <;> cases dst <;> rfl

/-- The block's own instruction other than `alloc` and `free` keeps the
set. -/
theorem ActDisc.op {n : Nat} {a : Act} {i : Instr} {body term} (h : ActDisc n a (.op i :: body) term) :
    ActDisc n a body term := by
  obtain ⟨⟨A, hA, D, hD, hi⟩, h2, h3, h4, h5, h6⟩ := h
  exact ⟨⟨A, hA, D, by simpa [tailOk] using hD, hi⟩, h2, h3, h4, h5, fun i hi s hs => h6 i (List.mem_cons_of_mem _ hi) s hs⟩

theorem funcOk_block {f : Func} {A : Label → List SlotId} (h : funcOk f A = true) {l : Label} {blk : Block}
    (hb : f.block l = some blk) : tailOk A (A l) blk.body blk.term = true := by
  simp only [funcOk, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 _ (Bridge.CallStep.lookup_mem' hb)

theorem funcOk_params {f : Func} {A : Label → List SlotId} (h : funcOk f A = true) :
    ∀ x ∈ f.params.map (·.1), x ∈ A f.entry := by
  simp only [funcOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact h.1 p hp

/-- A call returning in memory and the end of a full expression keep the
invariant's annotation and set. -/
theorem ActDisc.mem {n : Nat} {a : Act} {i : Inst} (hi : i.isMem = true) {body term} (h : ActDisc n a (i :: body) term) :
    ActDisc n a body term := by
  obtain ⟨⟨A, hA, D, hD, hi'⟩, h2, h3, h4, h5, h6⟩ := h
  refine ⟨⟨A, hA, D, ?_, hi'⟩, h2, h3, h4, h5, fun i hi s hs => h6 i (List.mem_cons_of_mem _ hi) s hs⟩
  cases i <;> simp_all [tailOk, Inst.isMem]

/-- A jump along an edge of the terminator to a block of the function. -/
theorem ActDisc.take {n : Nat} {a : Act} {term : Term} {e : Edge} (h : ActDisc n a [] term) (he : e ∈ term.edges)
    {blk : Block} (hb : a.fn.block e.target = some blk) (a' : Act) (hf : a'.fn = a.fn) (hs : a'.slots = a.slots)
    (hl : a'.live = a.live) : ActDisc n a' blk.body blk.term := by
  obtain ⟨⟨A, hA, D, hD, hi⟩, h2, h3, h4, h5, -⟩ := h
  have hsub : ∀ s ∈ D, s ∈ A e.target := by
    simp only [tailOk, List.all_eq_true, decide_eq_true_eq] at hD
    exact hD e he
  refine ⟨⟨A, hf ▸ hA, A e.target, ?_, fun s hs' hd => ?_⟩, hs ▸ h2, hl ▸ h3, hl ▸ h4, hf ▸ h5, ?_⟩
  · exact funcOk_block hA hb
  · simp only [Act.instances, hs, hl]
    exact hi s (fun hd => hs' (hsub s hd)) (hf ▸ hd)
  · rw [hf]; exact h5.allocs _ _ (Bridge.CallStep.lookup_mem' hb)

/-- A fresh activation of a function with a slot discipline, its
parameters bound, at its entry block. -/
theorem start_disc {fn : Func} (hfn : FuncDisc fn) (hfo : FuncOk fn) {u₀ : Nat} {m : Mem} {vs : List Val} {σ : SlotId → Option BlockId}
    {m' : Mem} {bs : List BlockId} (hbp : Cfg.BindParams fn u₀ (fun _ => none) m fn.params vs σ m' bs)
    {T : LeanCFrontend.Target} {u₁ : Nat} {tys : List LeanCFrontend.Ast.CType} {vs' : List Val} {vf : Option C.VaFrame}
    {bs' : List BlockId} {m'' : Mem} (hva : VaEntry T u₁ fn.va tys vs' m' bs vf bs' m'')
    {eb : Block} (heb : fn.block fn.entry = some eb) (u : Nat) (vs₀ : List Val) :
    ActDisc m''.next { Act.start u fn σ bs' vs₀ with va := vf } eb.body eb.term := by
  obtain ⟨A, hA⟩ := hfn
  obtain ⟨-, -, hsl⟩ := bindParams_fresh hbp
  obtain ⟨hk, hf⟩ := Compile.Linearise.bindParams_fresh hbp
  obtain ⟨hk', hf'⟩ := Compile.Linearise.vaEntry_fresh hva hk.next hf
  have hok := Compile.Linearise.start_ok hbp u fn vs₀
  refine ⟨⟨A, hA, A fn.entry, funcOk_block hA heb, fun s hs _ => ?_⟩,
    fun x b hx => Nat.lt_of_lt_of_le (hok.1 x b hx) hk'.next, fun b hb => (hf'.2 b hb).2.1, hf'.1, hfo,
    hfo.allocs _ _ (Bridge.CallStep.lookup_mem' heb)⟩
  have : σ s = none := by
    rw [hsl s fun hp => hs (funcOk_params hA s hp)]
  simp [Act.instances, Act.start, this]

/-! ## Preservation -/

variable {gs : List Cfg.Unit} {E : EnvSpec}

theorem funcIn_disc (hg : ∀ g ∈ gs, SlotDisc g) {u : Nat} {sym : String} {fn : Func}
    (h : Cfg.funcIn gs u sym = some fn) : FuncDisc fn := by
  unfold Cfg.funcIn at h
  split at h
  · rename_i g hgu
    exact hg g (List.mem_of_getElem? hgu) fn (List.mem_of_find?_eq_some h)
  · cases h

theorem callInTarget_disc (hg : ∀ g ∈ gs, SlotDisc g) {m : Mem} {fa u : Nat} {fn : Func}
    (h : Cfg.CallInTarget gs m fa u fn) : FuncDisc fn := by
  obtain ⟨_, _, _, _, _, _, _, _, hf, -⟩ := h
  exact funcIn_disc hg hf

theorem funcIn_ok (hok : ∀ g ∈ gs, Cfg.Ok g) {u : Nat} {sym : String} {fn : Func}
    (h : Cfg.funcIn gs u sym = some fn) : FuncOk fn := by
  unfold Cfg.funcIn at h
  split at h
  · rename_i g hgu
    exact hok g (List.mem_of_getElem? hgu) fn (List.mem_of_find?_eq_some h)
  · cases h

theorem callInTarget_ok (hok : ∀ g ∈ gs, Cfg.Ok g) {m : Mem} {fa u : Nat} {fn : Func}
    (h : Cfg.CallInTarget gs m fa u fn) : FuncOk fn := by
  obtain ⟨_, _, _, _, _, _, _, _, hf, -⟩ := h
  exact funcIn_ok hok hf

/-- A declared dynamic slot is one of the function's dynamic slots. -/
theorem mem_dynIds_of_dynDecl {f : Func} {s : SlotId} {d : DynDecl} (h : f.dynDecl s = some d) : s ∈ f.dynIds := by
  have hm := List.mem_of_find?_eq_some h
  have he := List.find?_some h
  simp only [beq_iff_eq] at he
  exact List.mem_map.2 ⟨d, hm, he⟩

/-- A new block (at the memory's `next`) leaves the slots outside the
set unbound or dead: the activation's identifiers are below `next`. -/
theorem instances_push {a : Act} {n : Nat} {b : BlockId} (h2 : ∀ x c, a.slots x = some c → c < n) (hb : n ≤ b)
    {x : SlotId} (hx : a.instances [x] = []) (L : List BlockId) (hL : ∀ c ∈ L, c ∈ b :: a.live) :
    (([x].filterMap a.slots).filter (· ∈ L)) = [] := by
  simp only [Act.instances, List.filterMap_cons, List.filterMap_nil] at hx ⊢
  cases hσ : a.slots x with
  | none => rfl
  | some c =>
    rw [hσ] at hx
    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq] at hx ⊢
    split at hx
    · cases hx
    · rename_i hnl
      have hcb : c ≠ b := fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (e ▸ h2 x c hσ) hb)
      simp only [ite_eq_right_iff, List.cons_ne_nil, imp_false]
      intro hc
      rcases List.mem_cons.1 (hL c hc) with e | e
      · exact hcb e
      · exact hnl e

open VerifiedCC.Bridge in
/-- **The invariant is kept by every step.** -/
theorem disc_step (hok : ∀ g ∈ gs, Cfg.Ok g) (hg : ∀ g ∈ gs, SlotDisc g) {s s' : Cfg.State × List Event} {l : Option Event}
    (hs : (Cfg.lts gs E).step s l s') (h : Disc s.1) : Disc s'.1 := by
  obtain ⟨s, lg⟩ := s
  obtain ⟨s', lg'⟩ := s'
  obtain ⟨hs, -⟩ := hs
  dsimp only at hs h ⊢
  cases hs with
  | op _ _ hx =>
    have hn := (OwnK.instr hx).next
    exact ⟨(h.1.op.congr rfl rfl rfl).mono hn, stk_mono h.2 hn⟩
  | opUB => trivial
  | vaArgPlacedUB => trivial
  | vol _ _ hx =>
    have hn := (OwnK.vinstr hx).next
    exact ⟨(h.1.op.congr rfl rfl rfl).mono hn, stk_recordEv (stk_mono h.2 hn) _⟩
  | atomVol _ _ hx =>
    have hn := (OwnK.avinstr hx).next
    exact ⟨(h.1.op.congr rfl rfl rfl).mono hn, stk_recordEv (stk_mono h.2 hn) _⟩
  | volUB => trivial
  | call hc =>
    cases hc with
    | internal _ _ _ _ _ _ hf _ _ hbp hva heb =>
      have hn := Nat.le_trans (VerifiedCC.Bridge.LiveOwner.bindParams hbp).1.next
        (VerifiedCC.Bridge.LiveOwner.vaEntry hva (VerifiedCC.Bridge.LiveOwner.bindParams hbp).2).1.next
      refine ⟨start_disc (funcIn_disc hg hf) (funcIn_ok hok hf) hbp hva heb _ _, ?_⟩
      intro fr hf'
      rcases List.mem_cons.1 hf' with rfl | hf'
      · exact h.1.op.mono hn
      · exact (h.2 fr hf').mono hn
    | placeRefused => trivial
    | _ =>
      rename_i hta _ hec hrs
      have hn := ((OwnK.toAbiList hta).trans (OwnK.ofGrow
        ((Bridge.exposeClosure_grow hec).trans (Bridge.revealShared_grow hrs)))).next
      intro fr hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact h.1.op.mono hn
      · exact (h.2 fr hf).mono hn
  | callUB => trivial
  | @callMem dst f sig n al args body term a stk m l s hc =>
    have hres : ∀ bt, ActDisc m.next (a.withRes dst bt) body term := fun _ => (h.1.mem rfl).congr rfl rfl rfl
    cases hc with
    | internal _ _ _ _ _ _ hf hva _ _ hal _ hbp heb =>
      have hn := Nat.le_trans (OwnK.alloc_eq hal).next (VerifiedCC.Bridge.LiveOwner.bindParams hbp).1.next
      refine ⟨start_disc (funcIn_disc hg hf) (funcIn_ok hok hf) hbp
        (VaEntry.ofNone (T := LeanCFrontend.Target.x86_64_linux) (u := 0) (tys := []) (vs := []) hva) heb _ _, ?_⟩
      intro fr hf'
      rcases List.mem_cons.1 hf' with rfl | hf'
      · exact (hres _).mono hn
      · exact (h.2 fr hf').mono hn
    | @external _ _ _ _ _ _ _ _ _ _ _ _ _ blkT _ _ _ _ _ _ _ _ hta _ hec hrs hal hrv hbt =>
      have hn := ((((((OwnK.toAbiList hta).trans (OwnK.ofGrow ((Bridge.exposeClosure_grow hec).trans
        (Bridge.revealShared_grow hrs)))).trans (OwnK.alloc_eq hal)).trans
        (OwnK.ofGrow (Bridge.reveal_grow hrv))).trans
        (OwnK.update (blk' := { blkT with shared := true }) hbt rfl)).trans (OwnK.ofGrow (Bridge.Grow.pushView _))).next
      intro fr hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact (hres _).mono hn
      · exact (h.2 fr hf).mono hn
    | placeRefused => trivial
    | placeMemRefused => trivial
  | callMemUB => trivial
  | @endFull body term a stk m =>
    have hn := (OwnK.freeAll m a.tmps).next
    exact ⟨((h.1.mem rfl).congr rfl rfl rfl).mono hn, stk_mono h.2 hn⟩
  | @alloc ss body term a stk m σ m' bs hal =>
    have hk := VerifiedCC.Bridge.LiveOwner.allocSlots hal
    have hn := hk.1.next
    obtain ⟨hge, hnd, hsl⟩ := allocSlots_fresh hal
    obtain ⟨⟨A, hA, D, hD, hi⟩, h2, h3, h4, h5, h6⟩ := h.1
    simp only [tailOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hD
    obtain ⟨⟨-, -⟩, hD⟩ := hD
    refine ⟨⟨⟨A, hA, ss ++ D, hD, fun x hx hxd => ?_⟩, allocSlots_bound hal h2, ?_, ?_, h5,
      fun i hi s hs => h6 i (List.mem_cons_of_mem _ hi) s hs⟩, stk_mono h.2 hn⟩
    · simp only [List.mem_append, not_or] at hx
      have hx' := hi x hx.2 hxd
      simp only [Act.instances, List.filterMap_cons, List.filterMap_nil] at hx' ⊢
      rw [hsl x hx.1]
      cases hσ : a.slots x with
      | none => rfl
      | some b =>
        rw [hσ] at hx'
        have hb : b < m.next := h2 x b hσ
        simp only [List.filter_cons, List.filter_nil] at hx' ⊢
        split at hx'
        · cases hx'
        · rename_i hnl
          have : b ∉ bs := fun hm => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hb (hge b hm))
          simp_all
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact (hk.2 b hb).1
      · exact Nat.lt_of_lt_of_le (h3 b hb) hn
    · refine List.nodup_append.2 ⟨hnd, h4, fun x hx y hy hxy => ?_⟩
      subst hxy
      exact absurd (hge x hx) (Nat.not_le.2 (h3 x hy))
  | allocUB => trivial
  | @free ss body term a stk m =>
    have hn := (OwnK.freeAll m (a.instances ss)).next
    obtain ⟨⟨A, hA, D, hD, hi⟩, h2, h3, h4, h5, h6⟩ := h.1
    have hlive : Cfg.eraseEach a.live (a.instances ss) = a.live.filter (· ∉ a.instances ss) :=
      Compile.Linearise.eraseEach_nodup _ h4
    refine ⟨⟨⟨A, hA, D.filter (· ∉ ss), by simpa [tailOk] using hD, fun x hx hxd => ?_⟩, ?_, ?_, ?_, h5,
      fun i hi s hs => h6 i (List.mem_cons_of_mem _ hi) s hs⟩, stk_mono h.2 hn⟩
    · cases hσ : a.slots x with
      | none => simp [Act.instances, hσ]
      | some b =>
        have hb : b ∉ Cfg.eraseEach a.live (a.instances ss) := by
          rw [hlive]
          intro hm
          obtain ⟨hbl, hbi⟩ := List.mem_filter.1 hm
          simp only [decide_eq_true_eq] at hbi
          by_cases hD' : x ∈ D
          · have hss : x ∈ ss := Classical.byContradiction fun hss =>
              hx (List.mem_filter.2 ⟨hD', by simp [hss]⟩)
            apply hbi
            simp only [Act.instances, List.mem_filter, List.mem_filterMap, decide_eq_true_eq]
            exact ⟨⟨x, hss, hσ⟩, hbl⟩
          · have hx' := hi x hD' hxd
            simp [Act.instances, hσ, hbl] at hx'
        generalize Cfg.eraseEach a.live (a.instances ss) = L at hb ⊢
        simp [Act.instances, hσ, hb]
    · exact fun x b hx => Nat.lt_of_lt_of_le (h2 x b hx) hn
    · intro b hb
      have hb' : b ∈ a.live.filter (· ∉ a.instances ss) := hlive ▸ hb
      exact Nat.lt_of_lt_of_le (h3 b (List.mem_filter.1 hb').1) hn
    · show (Cfg.eraseEach a.live (a.instances ss)).Nodup
      rw [hlive]; exact h4.filter _
  -- A dynamic allocation takes the memory's `next`, which no slot of the
  -- activation names; a `dynAlloc`'s slot is dynamic, outside the claim.
  | @dynAlloc s n dims body term a stk m sz d ds t _ hdd _ _ _ =>
    obtain ⟨⟨A, hA, D, hD, hi⟩, h2, h3, h4, h5, h6⟩ := h.1
    have hn : m.next ≤ (allocDyn m sz (.object true)).1.next := Nat.le_succ _
    have hb : (allocDyn m sz (.object true) (a.fn.tables.declTy a.unit t)).2 = m.next := rfl
    have hsd := mem_dynIds_of_dynDecl hdd
    refine ⟨⟨⟨A, hA, D, by simpa [tailOk] using hD, fun x hx hxd => ?_⟩, fun x b hx => ?_, fun b hb' => ?_, ?_, h5,
      fun i hi s hs => h6 i (List.mem_cons_of_mem _ hi) s hs⟩, stk_mono h.2 hn⟩
    · have hxs : x ≠ s := fun e => hxd (e ▸ hsd)
      show ([x].filterMap (Cfg.setSlot a.slots s _)).filter _ = []
      simp only [List.filterMap_cons, List.filterMap_nil, Cfg.setSlot, hxs, if_false]
      exact instances_push h2 (Nat.le_of_eq hb.symm) (hi x hx hxd) _ fun c hc => hc
    · change Cfg.setSlot a.slots s _ x = some b at hx
      unfold Cfg.setSlot at hx
      split at hx
      · cases hx; rw [hb]; exact Nat.lt_succ_self _
      · exact Nat.lt_of_lt_of_le (h2 x b hx) hn
    · rcases List.mem_cons.1 hb' with rfl | hb'
      · rw [hb]; exact Nat.lt_succ_self _
      · exact Nat.lt_of_lt_of_le (h3 b hb') hn
    · exact List.nodup_cons.2 ⟨fun hm => Nat.lt_irrefl _ (hb ▸ h3 _ hm), h4⟩
  | @alloca x n body term a stk m sz _ _ =>
    obtain ⟨⟨A, hA, D, hD, hi⟩, h2, h3, h4, h5, h6⟩ := h.1
    have hn : m.next ≤ (allocDyn m sz (.object true)).1.next := Nat.le_succ _
    have hb : (allocDyn m sz (.object true)).2 = m.next := rfl
    refine ⟨⟨⟨A, hA, D, by simpa [tailOk] using hD, fun y hy hyd => ?_⟩, fun y b hy => Nat.lt_of_lt_of_le (h2 y b hy) hn,
      fun b hb' => ?_, ?_, h5, fun i hi s hs => h6 i (List.mem_cons_of_mem _ hi) s hs⟩, stk_mono h.2 hn⟩
    · exact instances_push h2 (Nat.le_of_eq hb.symm) (hi y hy hyd) _ fun c hc => by
        rcases List.mem_append.1 hc with hc | hc
        · exact List.mem_cons_of_mem _ hc
        · rw [List.mem_singleton.1 hc]; exact List.mem_cons_self ..
    · rcases List.mem_append.1 hb' with hb' | hb'
      · exact Nat.lt_of_lt_of_le (h3 b hb') hn
      · rw [List.mem_singleton.1 hb', hb]; exact Nat.lt_succ_self _
    · refine List.nodup_append.2 ⟨h4, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun b hb' c hc e => ?_⟩
      rw [List.mem_singleton.1 hc, hb] at e
      exact Nat.lt_irrefl _ (e ▸ h3 b hb')
  | dynAllocUB | allocaUB => trivial
  | jump ht =>
    obtain ⟨hb, vs, -, -, rfl⟩ := ht
    exact ⟨h.1.take (List.mem_singleton_self _) hb _ rfl rfl rfl, h.2⟩
  | @branch w s' c t f a stk m v b blk a' _ _ ht =>
    obtain ⟨hb, vs, -, -, rfl⟩ := ht
    have he : (if b then t else f) ∈ (Term.branch c t f).edges := by
      cases b <;> simp [Term.edges]
    exact ⟨h.1.take he hb _ rfl rfl rfl, h.2⟩
  | branchUB => trivial
  | edgeUB => trivial
  | branchEdgeUB => trivial
  | @retInternal r first a dst body term a' stk m v =>
    have hn := (OwnK.freeAll m (a.retAll first)).next
    have hfr := h.2 _ (List.mem_cons_self ..)
    exact ⟨(ActDisc.setDst hfr dst v).mono hn, stk_mono (fun fr hf => h.2 fr (List.mem_cons_of_mem _ hf)) hn⟩
  | retIndetUB => trivial
  | retOut _ _ hta hec hrs =>
    have hn := (((OwnK.retPrep hta).trans (OwnK.freeAll _ _)).trans (OwnK.ofGrow
      ((Bridge.exposeClosure_grow hec).trans (Bridge.revealShared_grow hrs)))).next
    exact stk_recordEv (stk_mono h.2 hn) _
  | retOutUB => trivial
  | retOutRefused => trivial
  | retUB => trivial
  | trap => trivial
  | extRet hops hor =>
    have hn := ((OwnK.envOps hops).trans (OwnK.ofAbiRet hor)).next
    have hfr := h _ (List.mem_cons_self ..)
    exact ⟨(ActDisc.setDst hfr _ _).mono hn, stk_mono (fun fr hf => h fr (List.mem_cons_of_mem _ hf)) hn⟩
  | callIn _ hct hops hoa hbp heb =>
    have hn := (((OwnK.envOps hops).trans (OwnK.ofAbiList hoa)).trans (VerifiedCC.Bridge.LiveOwner.bindParams hbp).1).next
    exact ⟨start_disc (callInTarget_disc hg hct) (callInTarget_ok hok hct) hbp
      (VaEntry.ofNone (T := LeanCFrontend.Target.x86_64_linux) (u := 0) (tys := []) (vs := []) hct.va) heb _ _,
      stk_recordEv (stk_mono h hn) _⟩
  | callInUB => trivial
  | exit => trivial
  | abort => trivial
  | envIdle => exact h
  | envStep hops =>
    have hn := (OwnK.envOps hops).next
    intro fr hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact (h _ (List.mem_cons_self ..)).mono hn
    · exact (h fr (List.mem_cons_of_mem _ hf)).mono hn
  | envBad _ => trivial

theorem disc_star (hok : ∀ g ∈ gs, Cfg.Ok g) (hg : ∀ g ∈ gs, SlotDisc g) {s s' : Cfg.State × List Event}
    {tr : List Event} (hs : Star (Cfg.lts gs E) s tr s') (h : Disc s.1) : Disc s'.1 := by
  induction hs with
  | refl => exact h
  | step h₁ _ ih => exact ih (disc_step hok hg h₁ h)

/-- **A slot discipline of every unit gives fresh allocations**
(docs/design/OPT.md, section 2.2): in every execution of the linked
units, from any startup memory, in any environment, an `alloc` names
distinct slots, none whose current binding is in the activation's live
list. The slots of an `alloc` are static (`Cfg.FuncOk.allocs`). -/
theorem freshAllocs_of_slotDisc (hok : ∀ g ∈ gs, Cfg.Ok g) (hg : ∀ g ∈ gs, SlotDisc g) (E : EnvSpec) (m₀ : Mem) :
    Bridge.FreshAllocs' gs E m₀ := by
  intro tr ss body term a stk m lg h
  have hd : Disc (Cfg.State.run (.alloc ss :: body) term a stk m) :=
    disc_star (s := (.wait [] m₀, [])) hok hg h (by simp [Disc])
  obtain ⟨⟨⟨A, -, D, hD, hi⟩, -, -, -, -, h6⟩, -⟩ := hd
  simp only [tailOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hD
  obtain ⟨⟨hnd, hout⟩, -⟩ := hD
  exact ⟨hnd, fun x hx => hi x (by simpa using hout x hx) (h6 _ List.mem_cons_self x (by simpa [Inst.allocSlots] using hx))⟩

end VerifiedCC.Proof.Opt
