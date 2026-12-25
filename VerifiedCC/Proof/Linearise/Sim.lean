/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Linearise.Catchup
import VerifiedCC.Proof.Linearise.LA

/-!
# Linearisation: the simulation relation and its steps

`Rel us i c s`: the `Cfg` state `c` of the linearised units and the `Lc`
state `s` have the same memory, and
* running: the `Cfg` activation is the `Lc` one (`cact`: same unit,
  linearised function, slot instances and temporaries), its live list
  holds the instances of the dynamic slots on the stack the discipline
  gives (`Lc.Stmt.dyn`) and, in order, the instances of the open scopes
  of the `Lc` continuation (`LR`), its code implements the `Lc`
  statement and continuation (`SI`), and is the rest of a block of the
  function (`Suffix`);
* the frames of the two call stacks correspond (`FrameR`) in the same
  way;
* or both wait for the environment with corresponding stacks, or both
  have halted or seen the environment break its contract;
* or a jump (`goto`, `switch`) is in progress: `Lc` is at the jump,
  and the code has allocated some of the scopes it enters (`Rel.enter`),
  or failed some tests of a compare chain (`Rel.chain`).

The index bounds the `Cfg` steps that `Lc` does not match: 1 at a bare
jump that the code adds in front of an `if`'s arm or after an `exit`
(`KI.jump`), which leads to code that is not a bare jump; and at a jump
statement, the tests of its compare chain and the allocations of the
scopes it enters, which `Lc` does in one step. A `dynExit`'s `Lc` step
and its jump's are matched by the code's merged `free` (or return).

Owner: lane B.
-/

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR VerifiedCC.C VerifiedCC.Sem

/-- The code `t` is the rest of a block of `F`. -/
def Suffix (F : Cfg.Func) (t : Tail) : Prop :=
  ∃ l blk pre, F.block l = some blk ∧ blk.body = pre ++ t.1 ∧ blk.term = t.2

theorem Suffix.tail {F : Cfg.Func} {i : Cfg.Inst} {body : List Cfg.Inst} {term : Cfg.Term}
    (h : Suffix F (i :: body, term)) : Suffix F (body, term) := by
  obtain ⟨l, blk, pre, h1, h2, h3⟩ := h
  exact ⟨l, blk, pre ++ [i], h1, by simp [h2], h3⟩

theorem Suffix.blk {F : Cfg.Func} {l : Label} {blk : Cfg.Block} (h : F.block l = some blk) :
    Suffix F (blk.body, blk.term) := ⟨l, blk, [], h, rfl, rfl⟩

/-! ### Live lists -/

/-- The live list `L` of the code's activation, with the stack `Δ` of
dynamic slots: it holds the instances `D` of `Δ` (distinct), and without
them it is the instances `ks` of the open scopes, in order. -/
def LR (F : Cfg.Func) (σ : Slots) (Δ : List SlotId) (L ks : List BlockId) : Prop :=
  ∃ D : List BlockId, Δ.map σ = D.map some ∧ D.Nodup ∧ (∀ b ∈ D, b ∈ L) ∧ L.filter (· ∉ D) = ks ∧ Δ.Nodup ∧
    ∀ y ∈ Δ, y ∈ F.dyns.map (·.id)

section live
variable {F : Cfg.Func} {σ : Slots} {Δ : List SlotId} {L ks : List BlockId}

theorem LR.dyn (h : LR F σ Δ L ks) : ∀ y ∈ Δ, y ∈ F.dyns.map (·.id) := by
  obtain ⟨D, -, -, -, -, -, h6⟩ := h; exact h6

theorem LR.sub (h : LR F σ Δ L ks) : ∀ b ∈ ks, b ∈ L := by
  obtain ⟨D, -, -, -, h4, -⟩ := h
  intro b hb; rw [← h4] at hb; exact (List.mem_filter.1 hb).1

theorem LR.nodup (h : LR F σ Δ L ks) (hn : L.Nodup) : ks.Nodup := by
  obtain ⟨D, -, -, -, h4, -⟩ := h
  rw [← h4]; exact hn.filter _

theorem LR.mem (h : LR F σ Δ L ks) : ∀ b ∈ L, (∃ y ∈ Δ, σ y = some b) ∨ b ∈ ks := by
  obtain ⟨D, h1, -, -, h4, -⟩ := h
  intro b hb
  by_cases hD : b ∈ D
  · have : some b ∈ Δ.map σ := by rw [h1]; exact List.mem_map_of_mem hD
    obtain ⟨y, hy, he⟩ := List.mem_map.1 this
    exact .inl ⟨y, hy, he⟩
  · exact .inr (h4 ▸ List.mem_filter.2 ⟨hb, by simpa using hD⟩)

theorem LR.nil : LR F σ [] L L :=
  ⟨[], rfl, List.nodup_nil, (fun _ h => by cases h), List.filter_eq_self.2 (fun _ _ => by simp), List.nodup_nil,
    (fun _ h => by cases h)⟩

theorem LR.of_nil (h : LR F σ [] L ks) : L = ks := by
  obtain ⟨D, h1, -, -, h4, -⟩ := h
  have : D = [] := by cases D <;> simp_all
  subst this
  rw [← h4]; exact (List.filter_eq_self.2 fun _ _ => by simp).symm

theorem LR.congr {σ' : Slots} (h : LR F σ Δ L ks) (he : ∀ y ∈ Δ, σ' y = σ y) : LR F σ' Δ L ks := by
  obtain ⟨D, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨D, (List.map_congr_left he).trans h1, h2, h3, h4, h5, h6⟩

theorem LR.ks_not_dyn (h : LR F σ Δ L ks) : ∀ b ∈ ks, ∀ y ∈ Δ, σ y ≠ some b := by
  obtain ⟨D, h1, -, -, h4, -⟩ := h
  intro b hb y hy hyb
  rw [← h4] at hb
  have : some b ∈ D.map some := by rw [← h1, ← hyb]; exact List.mem_map_of_mem hy
  exact (by simpa using (List.mem_filter.1 hb).2 : b ∉ D) (by simpa using this)

theorem eraseEach_cons_append : ∀ (l a b : List BlockId), Cfg.eraseEach l (a ++ b) = Cfg.eraseEach (Cfg.eraseEach l a) b
  | _, [], _ => rfl
  | l, x :: a, b => eraseEach_cons_append (l.erase x) a b

/-- Freeing instances of open scopes. -/
theorem LR.free {X : List BlockId} (h : LR F σ Δ L ks) (hn : L.Nodup) (hX : ∀ b ∈ X, b ∈ ks) :
    LR F σ Δ (Cfg.eraseEach L X) (ks.filter (· ∉ X)) := by
  have hks := h.ks_not_dyn
  obtain ⟨D, h1, h2, h3, h4, h5, h6⟩ := h
  rw [eraseEach_nodup _ hn]
  refine ⟨D, h1, h2, fun b hb => List.mem_filter.2 ⟨h3 b hb, ?_⟩, ?_, h5, h6⟩
  · have : b ∉ X := fun hx => by
      have hbk := hX b hx
      have : some b ∈ Δ.map σ := by rw [h1]; exact List.mem_map_of_mem hb
      obtain ⟨y, hy, he⟩ := List.mem_map.1 this
      exact hks b hbk y hy he
    simpa using this
  · rw [← h4, List.filter_filter, List.filter_filter]
    exact List.filter_congr fun b _ => by simp [Bool.and_comm]

/-- New instances of a scope's slots, in front. -/
theorem LR.alloc {σ' : Slots} {bs : List BlockId} (h : LR F σ Δ L ks) (hf : ∀ b ∈ bs, b ∉ L)
    (he : ∀ y ∈ Δ, σ' y = σ y) : LR F σ' Δ (bs ++ L) (bs ++ ks) := by
  obtain ⟨D, h1, h2, h3, h4, h5, h6⟩ := (h.congr he)
  refine ⟨D, h1, h2, fun b hb => List.mem_append_right _ (h3 b hb), ?_, h5, h6⟩
  rw [List.filter_append, h4]
  congr 1
  exact List.filter_eq_self.2 fun b hb => by simpa using fun hd => hf b hb (h3 b hd)

/-- A new instance of a dynamic slot, in front. -/
theorem LR.push {s : SlotId} {b : BlockId} (h : LR F σ Δ L ks) (hs : s ∉ Δ) (hsd : s ∈ F.dyns.map (·.id))
    (hb : b ∉ L) : LR F (σ.bind s b) (s :: Δ) (b :: L) ks := by
  obtain ⟨D, h1, h2, h3, h4, h5, h6⟩ := h
  have he : ∀ y ∈ Δ, σ.bind s b y = σ y := fun y hy => by
    have : y ≠ s := fun e => hs (e ▸ hy)
    simp [Slots.bind, this]
  refine ⟨b :: D, ?_, List.nodup_cons.2 ⟨fun hd => hb (h3 b hd), h2⟩, ?_, ?_, List.nodup_cons.2 ⟨hs, h5⟩, ?_⟩
  · simp only [List.map_cons, Slots.bind, ite_true, List.cons.injEq, true_and]
    rw [← h1]; exact List.map_congr_left he
  · intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (h3 c hc)
  · rw [← h4, List.filter_cons]
    simp only [List.mem_cons, true_or, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    exact List.filter_congr fun c hc => by
      have : c ≠ b := fun e => hb (e ▸ hc)
      simp [this]
  · intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hsd
    · exact h6 y hy

theorem mapM_of_map {σ : Slots} : ∀ {ss : List SlotId} {bs : List BlockId}, ss.map σ = bs.map some → ss.mapM σ = some bs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: ss, b :: bs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp [List.mapM_cons, h.1, mapM_of_map h.2]

/-- The top segment `ss` of the stack, and its instances `D₁`, popped. -/
theorem LR.pop {ss Δ' : List SlotId} (h : LR F σ (ss ++ Δ') L ks) (hn : L.Nodup) :
    ∃ D₁, ss.mapM σ = some D₁ ∧ ss.map σ = D₁.map some ∧ (∀ b ∈ D₁, b ∈ L) ∧ (∀ b ∈ D₁, b ∉ ks) ∧
      LR F σ Δ' (Cfg.eraseEach L D₁) ks := by
  have hks := h.ks_not_dyn
  obtain ⟨D, h1, h2, h3, h4, h5, h6⟩ := h
  rw [List.map_append] at h1
  obtain ⟨D₁, D₂, rfl, e1, e2⟩ := List.map_eq_append_iff.1 h1.symm
  obtain ⟨hn1, hn2, hd12⟩ := List.nodup_append.1 h2
  refine ⟨D₁, mapM_of_map e1.symm, e1.symm, fun b hb => h3 b (List.mem_append_left _ hb), fun b hb hbk => ?_, ?_⟩
  · have : some b ∈ ss.map σ := by rw [← e1]; exact List.mem_map_of_mem hb
    obtain ⟨y, hy, he⟩ := List.mem_map.1 this
    exact hks b hbk y (List.mem_append_left _ hy) he
  rw [eraseEach_nodup _ hn]
  refine ⟨D₂, e2.symm, hn2, fun b hb => List.mem_filter.2 ⟨h3 b (List.mem_append_right _ hb), ?_⟩, ?_,
    (List.nodup_append.1 h5).2.1, fun y hy => h6 y (List.mem_append_right _ hy)⟩
  · simpa using fun h' => hd12 b h' b hb rfl
  · rw [← h4, List.filter_filter]
    exact List.filter_congr fun b _ => by simp [Bool.and_comm]

/-- The live list of an `alloca`: its block at the end. -/
theorem LR.alloca {b : BlockId} (h : LR F σ [] L ks) : LR F σ [] (L ++ [b]) (ks ++ [b]) := by
  rw [h.of_nil]; exact LR.nil

end live

theorem filter_append_not {bs r : List BlockId} (h : (bs ++ r).Nodup) : (bs ++ r).filter (· ∉ bs) = r := by
  rw [List.filter_append, List.filter_eq_nil_iff.2 (fun b hb => by simp [hb]), List.nil_append]
  exact List.filter_eq_self.2 fun b hb => by
    simpa using fun h' => (List.nodup_append.1 h).2.2 b h' b hb rfl

/-- The live instances of slots whose instances are live. -/
theorem instances_filterMap {a : Cfg.Act} {ss : List SlotId} {bs : List BlockId} (h : ss.filterMap a.slots = bs)
    (hl : ∀ b ∈ bs, b ∈ a.live) : a.instances ss = bs := by
  simp only [Cfg.Act.instances, h]
  exact List.filter_eq_self.2 fun b hb => by simp [hl b hb]

theorem mem_of_dynDecl {ds : List DynDecl} {s : SlotId} {d : DynDecl} (h : dynDecl ds s = some d) :
    s ∈ ds.map (·.id) := by
  unfold dynDecl at h
  have h1 := List.find?_some h
  exact List.mem_map.2 ⟨d, List.mem_of_find?_eq_some h, by simpa using h1⟩

theorem bindParams_none {decls dt m ps vs σ m' bs} (h : IR.BindParams decls dt (fun _ => none) m ps vs σ m' bs)
    {y : SlotId} {b : BlockId} (hy : σ y = some b) : y ∈ ps.map (·.1) := by
  refine Classical.byContradiction fun hn => ?_
  rw [bindParams_other h y hn] at hy; cases hy

theorem LA.act {t₁ : List Cfg.Inst} {t₂ : Cfg.Term} {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem}
    (h : LA (.run t₁ t₂ a stk m)) : a.live.Nodup ∧ ∀ b ∈ a.live, b < m.next ∧ ULive m b :=
  ⟨h.1.sublist (List.sublist_append_left _ _), fun b hb => h.2 b (List.mem_append_left _ hb)⟩

/-! ### Continuations -/

variable {B : Lc.Stmt}

theorem base_sub : ∀ (k : Lc.Cont), ∀ b ∈ k.base.scopes, b ∈ k.scopes
  | .stop, b, h => by simp [Lc.Cont.base, Lc.Cont.scopes] at h
  | .seq _ k, b, h | .block k, b, h | .loop _ k, b, h => base_sub k b h
  | .scope bs k, b, h => by
    simp only [Lc.Cont.base] at h
    cases hkb : k.base with
    | stop =>
      simp only [hkb, Lc.Cont.scopes, List.append_nil] at h
      exact List.mem_append_left _ h
    | _ =>
      simp only [hkb] at h
      exact List.mem_append_right _ (base_sub k b (by rw [hkb]; exact h))

/-- Every instance of the open scopes is the instance of a slot of an
enclosing scope or of a parameter, or an `alloca` block. -/
theorem KI.owner {F σ T Δ env k kt} (h : KI B F σ T Δ env k kt) (hax : AX F σ k) (hinj : SlotsInj σ) :
    ∀ b ∈ k.scopes, ∀ x, σ x = some b → x ∈ scopeSlots env ++ F.params.map (·.1) := by
  obtain ⟨bs, xs, A, hbase, -, hkA, hA⟩ := h.shape
  intro b hb x hx
  rw [hkA] at hb
  rcases List.mem_append.1 hb with hb | hb
  · obtain ⟨y, hy, hyb⟩ := of_inK hA b hb
    rw [hinj x y b hx hyb]; exact hy
  · exact List.mem_append_right _ (hax x b hx (by rw [hbase]; simp [Lc.Cont.scopes, hb]))

theorem KI.ne_stop {F σ T Δ env k kt} (h : KI B F σ T Δ env k kt) : k ≠ .stop := by
  induction h with
  | jump _ _ _ ih => exact ih
  | _ => simp

/-- An `alloca` block at the end of the outermost scope. -/
theorem KI.addBase {F σ T Δ env k kt} (h : KI B F σ T Δ env k kt) (b : BlockId) :
    KI B F σ T Δ env (k.addBase b) kt := by
  induction h with
  | @top bs xs hm =>
    show KI B F σ [] [] [] (.scope (bs ++ xs ++ [b]) .stop) _
    rw [List.append_assoc]; exact .top hm
  | seq _ hs hd hb ih => exact .seq ih hs hd hb
  | block _ hr ih => exact .block ih hr
  | loop _ hr hs hd hb hh ih => exact .loop ih hr hs hd hb hh
  | @scope T Δ env k kt ss bs hk hm hn hd hy ih =>
    have : (Lc.Cont.scope bs k).addBase b = .scope bs (k.addBase b) := by
      cases k with
      | stop => exact absurd rfl hk.ne_stop
      | _ => rfl
    rw [this]; exact .scope ih hm hn hd hy
  | jump _ hb hj ih => exact .jump ih hb hj

theorem KI.addBase_scopes {F σ T Δ env k kt} (h : KI B F σ T Δ env k kt) (b : BlockId) :
    ∀ {ys : List BlockId}, k.base = .scope ys .stop →
      (k.addBase b).scopes = k.scopes ++ [b] ∧ (k.addBase b).base = .scope (ys ++ [b]) .stop := by
  induction h with
  | @top bs xs hm =>
    intro ys hys
    simp only [Lc.Cont.base, Lc.Cont.scope.injEq, and_true] at hys; subst hys
    simp [Lc.Cont.addBase, Lc.Cont.scopes, Lc.Cont.base]
  | seq _ _ _ _ ih | block _ _ ih | loop _ _ _ _ _ _ ih | jump _ _ _ ih => exact ih
  | @scope T Δ env k kt ss bs hk hm hn hd hy ih =>
    intro ys hys
    obtain ⟨ys', xs', hb0, -⟩ := hk.base
    rw [base_scope hb0] at hys
    obtain ⟨h1, h2⟩ := ih hys
    have : (Lc.Cont.scope bs k).addBase b = .scope bs (k.addBase b) := by
      cases k with
      | stop => exact absurd rfl hk.ne_stop
      | _ => rfl
    rw [this]
    refine ⟨by simp [Lc.Cont.scopes, h1], ?_⟩
    rw [base_scope h2, h2]

/-! ### The relation -/

/-- Corresponding frames of the call stacks. -/
inductive FrameR : Cfg.Frame → Lc.Frame → Prop
  | internal {dst body term a k env T Δ L} : a.fn.check = true → a.fn.DynScoped →
      KI a.fn.body (lineariseFunc a.fn) a.slots T Δ env k (body, term) →
      LR (lineariseFunc a.fn) a.slots Δ L k.scopes → AX (lineariseFunc a.fn) a.slots k →
      Suffix (lineariseFunc a.fn) (body, term) → a.tmps = [] → FrameR (.internal dst body term (cact a L)) (.internal dst k a)
  | pending {f args hist rt dst body term a k env T Δ L} : a.fn.check = true → a.fn.DynScoped →
      KI a.fn.body (lineariseFunc a.fn) a.slots T Δ env k (body, term) →
      LR (lineariseFunc a.fn) a.slots Δ L k.scopes → AX (lineariseFunc a.fn) a.slots k →
      Suffix (lineariseFunc a.fn) (body, term) → a.tmps = [] →
      FrameR (.pending f args hist rt dst body term (cact a L)) (.pending f args hist rt dst k a)

/-- Corresponding call stacks. -/
inductive StackR : List Cfg.Frame → List Lc.Frame → Prop
  | nil : StackR [] []
  | cons {f f' stk stk'} : FrameR f f' → StackR stk stk' → StackR (f :: stk) (f' :: stk')

/-- The number of tests of a `switch`'s compare chain. -/
def testCount (body : Lc.Stmt) : Nat :=
  match body.caseCands with
  | [] => 1
  | cs => cs.length

/-- The simulation's index of a jump statement (`goto`, `switch`): its
code may take that many steps (the tests of the compare chain, then the
allocations of the scopes it enters) with no `Lc` step. -/
def sidx : Lc.Stmt → Nat
  | .goto _ path => path.length + 1
  | .switch _ body => testCount body + body.scopeCount + 2
  | _ => 0

/-- A jump (`goto`, `switch`) of `Lc` at `s`, in `k`, enters the frames
`fs` on top of `K` and continues at `t` (`Lc.Step.gotoS`, `switchV`). -/
def JumpStep (us : List Lc.Unit) (a : Lc.Act) (s : Lc.Stmt) (k : Lc.Cont) (fs : List Lc.PathFrame) (K : Lc.Cont)
    (t : Lc.Stmt) : Prop :=
  (∃ l path fs₀, s = .goto l path ∧ Lc.seek (.label l) a.fn.body = some (fs₀, t) ∧
    Lc.keptPart a k.scopes fs₀ k.base = (K, fs) ∧ ∀ b ∈ k.scopes, b ∈ K.scopes) ∨
  (∃ (w : Bits) (sg : Bool) (e : Expr (.int w sg)) (body : Lc.Stmt) (n : Int), s = .switch e body ∧
    e.eval (a.ctx us) a.temps = some (.int n) ∧ Lc.selectCase n body = some (fs, t) ∧ K = .block k)

/-- **The simulation relation.** -/
inductive Rel (us : List Lc.Unit) : Nat → Cfg.State → Lc.State → Prop
  | run {t s k a stk stk' m env T Δ L} : a.fn.check = true → a.fn.DynScoped →
      SI a.fn.body (lineariseFunc a.fn) a.slots T Δ env s k t → LR (lineariseFunc a.fn) a.slots Δ L k.scopes →
      AX (lineariseFunc a.fn) a.slots k → Suffix (lineariseFunc a.fn) t → StackR stk stk' → a.tmps = [] →
      Rel us (jidx t + sidx s) (.run t.1 t.2 (cact a L) stk m) (.stmt s k a stk' m)
  | wait {stk stk' m} : StackR stk stk' → Rel us 0 (.wait stk m) (.wait stk' m)
  | halted : Rel us 0 .halted .halted
  | trapped : Rel us 0 .trapped .trapped
  | refused : Rel us 0 .refused .refused
  | envWrong : Rel us 0 .envWrong .envWrong
  /-- Undefined behaviour reached by a labelled step (a call in whose
  parameters cannot be placed). -/
  | wrong : Rel us 0 .wrong .wrong
  /-- A jump in progress: `Lc` is at the jump, which enters `fs` on top
  of `K`, with the stack `Δt`; the code has allocated the scopes `done`
  of `fs` (the new instances `σ₁`, the memory `m₁`, the live instances
  `L` in front of the rest `LK`, `K`'s and those of `Δt`) and still
  allocates `rs`, none of whose slots has an instance among them, then
  jumps to the target's label. -/
  | enter {s k a stk stk' m fs K t l} {done rs : List (List SlotId)} {σ₁ : Slots} {m₁ : Mem} {L LK : List BlockId}
      {Δt : List SlotId} : a.fn.check = true → a.fn.DynScoped → JumpStep us a s k fs K t →
      t.labelId = some l → Lc.PathFrame.scopes fs = done ++ rs →
      Allocs a.fn.slots (a.fn.tables.declTy a.unit) a.slots m done σ₁ m₁ L →
      (∀ a' m' k', Lc.Enter a m fs K a' m' k' →
        ∃ env' T', SI a.fn.body (lineariseFunc a.fn) a'.slots T' Δt env' t k' ([], goto l)) →
      Suffix (lineariseFunc a.fn) (allocs rs, goto l) → StackR stk stk' →
      LR (lineariseFunc a.fn) σ₁ Δt LK K.scopes → AX (lineariseFunc a.fn) σ₁ K → (∃ ys, K.base = .scope ys .stop) →
      rs.flatten.Nodup → (∀ x ∈ rs.flatten, ∀ b, σ₁ x = some b → b ∉ L ++ LK) →
      (∀ x ∈ rs.flatten, x ∉ (lineariseFunc a.fn).dyns.map (·.id)) → a.tmps = [] →
      Rel us (rs.length + 1) (.run (allocs rs) (goto l) (cact { a with slots := σ₁ } (L ++ LK)) stk m₁)
        (.stmt s k a stk' m)
  /-- A `switch`'s compare chain in progress: the tests `pre` of the
  `case` labels before `cs` have failed. -/
  | chain {w sg} {e : Expr (.int w sg)} {body k a stk stk' m env kt st pre cs T Δ L} : a.fn.check = true →
      a.fn.DynScoped → KI a.fn.body (lineariseFunc a.fn) a.slots T Δ env k kt →
      StmtOK a.fn.body (lineariseFunc a.fn) env (.switch e body) →
      (Lc.Stmt.switch e body).dyn (labs a.fn.body) T Δ = some Δ →
      LR (lineariseFunc a.fn) a.slots Δ L k.scopes → AX (lineariseFunc a.fn) a.slots k →
      Built (lineariseFunc a.fn) (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2 →
      Built (lineariseFunc a.fn) (chain (cs.map (caseEntry e)) (switchFallback body (mat kt st).1)
        (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2).2 →
      Suffix (lineariseFunc a.fn) (chain (cs.map (caseEntry e)) (switchFallback body (mat kt st).1)
        (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2).1 →
      StackR stk stk' → body.caseCands = pre ++ cs → cs ≠ [] →
      (∀ n, e.eval (a.ctx us) a.temps = some (.int n) → ∀ p ∈ pre, (Lc.JumpTo.case n).hits p.2 = false) →
      a.tmps = [] → Rel us (cs.length + body.scopeCount + 2)
        (.run (chain (cs.map (caseEntry e)) (switchFallback body (mat kt st).1)
          (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2).1.1
          (chain (cs.map (caseEntry e)) (switchFallback body (mat kt st).1)
          (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2).1.2
          (cact a L) stk m) (.stmt (.switch e body) k a stk' m)

variable {us : List Lc.Unit} {E : EnvSpec}

/-- What a `Cfg` step from a related state needs (`BSim.step`). -/
def Goal (us : List Lc.Unit) (E : EnvSpec) (i : Nat) (s : Lc.State) (lg : List Event) (l : Option Event)
    (c : Cfg.State) : Prop :=
  (SilentBad (Lc.lts us E) (s, lg) ∧ (c = .wrong ∨ c = .envWrong)) ∨
    ∃ i' s', Rel us i' c s' ∧ (Plus (Lc.lts us E) (s, lg) l.toList (s', lg ++ l.toList) ∨
      (Star (Lc.lts us E) (s, lg) l.toList (s', lg ++ l.toList) ∧ i' < i))

theorem Goal.pre {i i' : Nat} {s s₁ : Lc.State} {lg l c} (h : Lc.Step us E lg s none s₁)
    (g : Goal us E i' s₁ lg l c) : Goal us E i s lg l c := by
  rcases g with ⟨⟨s', h1, h2⟩, hc⟩ | ⟨j, s', hr, h' | ⟨h', -⟩⟩
  · exact .inl ⟨⟨s', Star.step (l := none) (lcSilent h) h1, h2⟩, hc⟩
  · exact .inr ⟨j, s', hr, .inl (plus_cons (lcSilent h) h'.star)⟩
  · exact .inr ⟨j, s', hr, .inl (plus_cons (lcSilent h) h')⟩

theorem Goal.pre_star {i : Nat} {s s₁ : Lc.State} {lg l c} (h : Star (Lc.lts us E) (s, lg) [] (s₁, lg))
    (g : Goal us E i s₁ lg l c) : Goal us E i s lg l c := by
  rcases g with ⟨⟨s', h1, h2⟩, hc⟩ | ⟨j, s', hr, h' | ⟨h', hj⟩⟩
  · exact .inl ⟨⟨s', by simpa using h.trans h1, h2⟩, hc⟩
  · exact .inr ⟨j, s', hr, .inl (by simpa using h.trans_plus h')⟩
  · exact .inr ⟨j, s', hr, .inr ⟨by simpa using h.trans h', hj⟩⟩

theorem Goal.bad {i : Nat} {s : Lc.State} {lg l} (h : Lc.Step us E lg s none .wrong) : Goal us E i s lg l .wrong :=
  .inl ⟨⟨_, Star.single (l := none) (lcSilent h), .inl trivial⟩, .inl rfl⟩

theorem Goal.mono {i i' : Nat} {s : Lc.State} {lg l c} (hi : i ≤ i') (g : Goal us E i s lg l c) :
    Goal us E i' s lg l c := by
  rcases g with h | ⟨j, s', hr, h' | ⟨h', hj⟩⟩
  · exact .inl h
  · exact .inr ⟨j, s', hr, .inl h'⟩
  · exact .inr ⟨j, s', hr, .inr ⟨h', Nat.lt_of_lt_of_le hj hi⟩⟩

theorem Goal.step {i i' : Nat} {s s' : Lc.State} {lg l c} (hr : Rel us i' c s') (h : Lc.Step us E lg s l s') :
    Goal us E i s lg l c := .inr ⟨i', s', hr, .inl (plus_one (lcStep h))⟩

/-! ### Stacks -/

theorem recordEv_rel {ev : Event} {stk stk'} (h : StackR stk stk') :
    StackR (Cfg.recordEv stk ev) (Lc.recordEv stk' ev) := by
  induction h with
  | nil => exact .nil
  | cons hf hs ih => cases hf with
    | internal h1 h2 h3 h4 h5 h6 h7 => exact .cons (.internal h1 h2 h3 h4 h5 h6 h7) ih
    | pending h1 h2 h3 h4 h5 h6 h7 => exact .cons (.pending h1 h2 h3 h4 h5 h6 h7) hs

theorem contractOK_iff {lg : List Event} {V : C.Mem} {ev : Event} {stk stk'} (h : StackR stk stk') :
    (Cfg.ContractOK E lg V stk ev ↔ Lc.ContractOK E lg V stk' ev) := by
  cases h with
  | nil => exact Iff.rfl
  | cons hf hs => cases hf <;> exact Iff.rfl

theorem notInternal {stk stk'} (h : StackR stk stk')
    (hn : ∀ dst body term a stk₀, stk ≠ .internal dst body term a :: stk₀) :
    ∀ dst k a stk₀, stk' ≠ .internal dst k a :: stk₀ := by
  rintro dst k a stk₀ rfl
  cases h with
  | cons hf _ => cases hf; exact hn _ _ _ _ _ rfl

theorem notPending {stk stk'} (h : StackR stk stk')
    (hn : ∀ f args hist rt dst body term a stk₀, stk ≠ .pending f args hist rt dst body term a :: stk₀) :
    ∀ f args hist rt dst k a stk₀, stk' ≠ .pending f args hist rt dst k a :: stk₀ := by
  rintro f args hist rt dst k a stk₀ rfl
  cases h with
  | cons hf _ => cases hf; exact hn _ _ _ _ _ _ _ _ _ rfl

theorem Lc.Act.setDst_fn (a : Lc.Act) (d : Option ATemp) (v : Val) : (a.setDst d v).fn = a.fn := by
  cases d <;> rfl

theorem Lc.Act.setDst_slots (a : Lc.Act) (d : Option ATemp) (v : Val) : (a.setDst d v).slots = a.slots := by
  cases d <;> rfl

theorem cact_setDst (a : Lc.Act) (live : List BlockId) (d : Option ATemp) (v : Val) :
    (cact a live).setDst d v = cact (a.setDst d v) live := by
  cases d <;> rfl

/-- Resuming a frame. -/
theorem rel_resume {dst body term a k env T Δ L} {stk : List Cfg.Frame} {stk₀ : List Lc.Frame} {m : Mem} {v : Val}
    (h1 : a.fn.check = true) (hds : a.fn.DynScoped)
    (h2 : KI a.fn.body (lineariseFunc a.fn) a.slots T Δ env k (body, term))
    (hLR : LR (lineariseFunc a.fn) a.slots Δ L k.scopes) (hax : AX (lineariseFunc a.fn) a.slots k)
    (h3 : Suffix (lineariseFunc a.fn) (body, term)) (hs : StackR stk stk₀) (htm : a.tmps = []) :
    Rel us (jidx (body, term)) (.run body term ((cact a L).setDst dst v) stk m)
      (.stmt .skip k (a.setDst dst v) stk₀ m) := by
  rw [cact_setDst]
  have hfn := Lc.Act.setDst_fn a dst v
  have hsl := Lc.Act.setDst_slots a dst v
  have h := Rel.run (us := us) (t := (body, term)) (s := .skip) (k := k) (a := a.setDst dst v) (m := m) (env := env)
    (T := T) (Δ := Δ) (L := L) (by rw [hfn]; exact h1) (by rw [hfn]; exact hds)
    (by rw [hfn, hsl]; exact SI.skip h2) (by rw [hfn, hsl]; exact hLR) (by rw [hfn, hsl]; exact hax)
    (by rw [hfn]; exact h3) hs (by cases dst <;> exact htm)
  exact h

theorem notPending' {stk stk'} (h : StackR stk stk')
    (hn : ∀ f args hist rt dst k a stk₀, stk' ≠ .pending f args hist rt dst k a :: stk₀) :
    ∀ f args hist rt dst body term a stk₀, stk ≠ .pending f args hist rt dst body term a :: stk₀ := by
  rintro f args hist rt dst body term a stk₀ rfl
  cases h with
  | cons hf _ => cases hf; exact hn _ _ _ _ _ _ _ _ rfl

theorem retShape {stk stk'} (hs : StackR stk stk') {r : Option AbiVal} :
    Cfg.RetShape stk r ↔ Lc.RetShape stk' r := by
  match r with
  | some (.unread ..) => cases hs <;> exact Iff.rfl
  | none | some (.mk ..) | some (.sse ..) | some (.agg ..) =>
    cases hs with
    | nil => exact Iff.rfl
    | cons hf _ => cases hf <;> exact Iff.rfl

theorem callInShape {m : Mem} {fa : Nat} {args : List AbiVal} :
    Cfg.CallInShape (us.map linearise) m fa args ↔ Lc.CallInShape us m fa args := by
  unfold Cfg.CallInShape Lc.CallInShape
  constructor
  · rintro (hn | ⟨u, fn, h1, h2⟩)
    · exact .inl fun ⟨u, lf, h'⟩ => hn ⟨u, _, callInTarget_iff.2 ⟨lf, rfl, h'⟩⟩
    · obtain ⟨lf, rfl, h1'⟩ := callInTarget_iff.1 h1
      exact .inr ⟨u, lf, h1', h2⟩
  · rintro (hn | ⟨u, lf, h1, h2⟩)
    · exact .inl fun ⟨u, fn, h'⟩ => by obtain ⟨lf, -, h''⟩ := callInTarget_iff.1 h'; exact hn ⟨u, lf, h''⟩
    · exact .inr ⟨u, _, callInTarget_iff.2 ⟨lf, rfl, h1⟩, h2⟩

theorem envViolation {lg stk stk' m ev} (hs : StackR stk stk')
    (h : Cfg.EnvViolation (us.map linearise) E lg stk m ev) : Lc.EnvViolation us E lg stk' m ev := by
  cases ev with
  | extRet r ops =>
    obtain ⟨hsh, h⟩ := h
    refine ⟨(retShape hs).1 hsh, ?_⟩
    rcases h with h | ⟨m₁, hm, h | h | ⟨f, args, hist, rt, dst, body, term, a, stk₀, rfl, h2⟩ | h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, .inl (notPending hs h)⟩
    · exact .inr ⟨m₁, hm, .inr (.inl fun h' => h ((contractOK_iff hs).2 h'))⟩
    · cases hs with
      | cons hf hs' =>
        cases hf with
        | pending => exact .inr ⟨m₁, hm, .inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl, h2⟩))⟩
    · exact .inr ⟨m₁, hm, .inr (.inr (.inr h))⟩
  | callIn f args ops =>
    rcases h with ⟨hsh, h⟩ | ⟨m₁, hm, hsh, h | h | ⟨u, fn, h1, h3⟩ | h⟩
    · exact .inl ⟨callInShape.1 hsh, h⟩
    · exact .inr ⟨m₁, hm, callInShape.1 hsh, .inl fun h' => h ((contractOK_iff hs).2 h')⟩
    · exact .inr ⟨m₁, hm, callInShape.1 hsh, .inr (.inl fun ⟨u, lf, h'⟩ => h ⟨u, _, callInTarget_iff.2 ⟨lf, rfl, h'⟩⟩)⟩
    · obtain ⟨lf, rfl, h1'⟩ := callInTarget_iff.1 h1
      exact .inr ⟨m₁, hm, callInShape.1 hsh, .inr (.inr (.inl ⟨u, lf, h1', h3⟩))⟩
    · exact .inr ⟨m₁, hm, callInShape.1 hsh, .inr (.inr (.inr h))⟩
  | exit s ops =>
    rcases h with h | ⟨m₁, hm, h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, fun h' => h ((contractOK_iff hs).2 h')⟩
  | abort ops =>
    rcases h with h | ⟨m₁, hm, h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, fun h' => h ((contractOK_iff hs).2 h')⟩
  | envStep ops =>
    rcases h with h | ⟨m₁, hm, h | h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, .inl (notPending hs h)⟩
    · exact .inr ⟨m₁, hm, .inr fun h' => h ((contractOK_iff hs).2 h')⟩
  | extCall => exact h.elim
  | retOut => exact h.elim
  | vol => exact h.elim
  | volRMW => exact h.elim
  | asm => exact h.elim
  | asmRet => exact h.elim
  | asmStep => exact h.elim
  | callInUncovered => exact h.elim
  | forbidden => exact h.elim

theorem envViolation' {lg stk stk' m ev} (hs : StackR stk stk')
    (h : Lc.EnvViolation us E lg stk' m ev) : Cfg.EnvViolation (us.map linearise) E lg stk m ev := by
  cases ev with
  | extRet r ops =>
    obtain ⟨hsh, h⟩ := h
    refine ⟨(retShape hs).2 hsh, ?_⟩
    rcases h with h | ⟨m₁, hm, h | h | ⟨f, args, hist, rt, dst, k, a, stk₀, rfl, h2⟩ | h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, .inl (notPending' hs h)⟩
    · exact .inr ⟨m₁, hm, .inr (.inl fun h' => h ((contractOK_iff hs).1 h'))⟩
    · cases hs with
      | cons hf hs' =>
        cases hf with
        | pending => exact .inr ⟨m₁, hm, .inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, rfl, h2⟩))⟩
    · exact .inr ⟨m₁, hm, .inr (.inr (.inr h))⟩
  | callIn f args ops =>
    rcases h with ⟨hsh, h⟩ | ⟨m₁, hm, hsh, h | h | ⟨u, lf, h1, h3⟩ | h⟩
    · exact .inl ⟨callInShape.2 hsh, h⟩
    · exact .inr ⟨m₁, hm, callInShape.2 hsh, .inl fun h' => h ((contractOK_iff hs).1 h')⟩
    · exact .inr ⟨m₁, hm, callInShape.2 hsh, .inr (.inl fun ⟨u, fn, h'⟩ => by
        obtain ⟨lf, -, h''⟩ := callInTarget_iff.1 h'; exact h ⟨u, lf, h''⟩)⟩
    · exact .inr ⟨m₁, hm, callInShape.2 hsh, .inr (.inr (.inl ⟨u, _, callInTarget_iff.2 ⟨lf, rfl, h1⟩, h3⟩))⟩
    · exact .inr ⟨m₁, hm, callInShape.2 hsh, .inr (.inr (.inr h))⟩
  | exit s ops =>
    rcases h with h | ⟨m₁, hm, h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, fun h' => h ((contractOK_iff hs).1 h')⟩
  | abort ops =>
    rcases h with h | ⟨m₁, hm, h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, fun h' => h ((contractOK_iff hs).1 h')⟩
  | envStep ops =>
    rcases h with h | ⟨m₁, hm, h | h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, .inl (notPending' hs h)⟩
    · exact .inr ⟨m₁, hm, .inr fun h' => h ((contractOK_iff hs).1 h')⟩
  | extCall => exact h.elim
  | retOut => exact h.elim
  | vol => exact h.elim
  | volRMW => exact h.elim
  | asm => exact h.elim
  | asmRet => exact h.elim
  | asmStep => exact h.elim
  | callInUncovered => exact h.elim
  | forbidden => exact h.elim

/-! ### Calls -/

/-- The `Cfg` call of a linearised activation is the `Lc` call. -/
theorem callStep_cfg (hok : ∀ U ∈ us, OkD U) {a : Lc.Act} {k : Lc.Cont} {dst f sig args body term env T Δ L}
    {stk : List Cfg.Frame} {stk' : List Lc.Frame} {m lg l c}
    (hck : a.fn.check = true) (hds : a.fn.DynScoped)
    (hk : KI a.fn.body (lineariseFunc a.fn) a.slots T Δ env k (body, term))
    (hLR : LR (lineariseFunc a.fn) a.slots Δ L k.scopes) (hax : AX (lineariseFunc a.fn) a.slots k)
    (hsuf : Suffix (lineariseFunc a.fn) (body, term)) (hs : StackR stk stk') (htm : a.tmps = [])
    (h : Cfg.CallStep instrSem (us.map linearise) lg (cact a L) dst f sig args body term stk m l c) :
    ∃ i s', Rel us i c s' ∧ Lc.CallStep us lg a k stk' m (.call dst f sig args) l s' := by
  cases h with
  | @internal p vs b blk u sym fn σ m' bs eb va bva m'' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hva h11 =>
    rw [ctx_cact] at h1 h2
    rw [funcIn_linearise, Option.map_eq_some_iff] at h7
    obtain ⟨lf, h7, rfl⟩ := h7
    have hlf := check_of_funcIn (fun U hU => (hok U hU).1) h7
    have hdl := dynScoped_of_funcIn hok h7
    obtain ⟨hl, -, hentry, hbuilt⟩ := lineariseFunc_spec hlf
    rw [hentry] at h11; cases h11
    have hbp := bindParams_iff.1 h10
    obtain ⟨xs, rfl⟩ := hva.blocks
    have htop := KI.top (B := lf.body) (F := lineariseFunc lf) (σ := σ) (xs := xs)
      (bindParams_slots hbp (params_nodup hlf))
    have hr := Rel.run (us := us) (t := (go lf.body [] ([], .ret none []) ⟨firstLabel lf.body, []⟩).1) (s := lf.body)
      (k := .scope (bs ++ xs) .stop) (a := { Lc.Act.start u lf vs with slots := σ, va }) (L := bs ++ xs)
      (stk := .internal dst body term (cact a L) :: stk)
      (stk' := .internal dst k a :: stk') (m := m'') (env := []) hlf hdl
      ⟨_, _, [], htop, stmtOK_body hlf, hbuilt, rfl, hdl.1⟩ (by simpa [Lc.Cont.scopes] using (LR.nil : LR _ σ [] (bs ++ xs) (bs ++ xs)))
      (fun y b hy _ => bindParams_none hbp hy)
      (Suffix.blk hentry) (.cons (.internal hck hds hk hLR hax hsuf htm) hs) rfl
    have hc : cact { Lc.Act.start u lf vs with slots := σ, va } (bs ++ xs) =
        { Cfg.Act.start u (lineariseFunc lf) σ (bs ++ xs) vs with va } := by
      simp [cact, Cfg.Act.start, Lc.Act.start]
    rw [hc] at hr
    exact ⟨_, _, hr, .internal h1 h2 ⟨_, blk, rfl, h3, h4, h5, h6⟩ h7 h8 h9 hbp hva⟩
  | @external p vs b blk sym m₁ abis m₂ _ _ h1 h2 h3 h4 h5 h6 hx h8 h9 h10 h11 =>
    rw [ctx_cact] at h1 h2
    rw [decls_linearise] at hx
    exact ⟨_, _, .wait (.cons (.pending hck hds hk hLR hax hsuf htm) hs), .external h1 h2 ⟨p, blk, rfl, h3, h4, h5, h6⟩ hx h8 h9 h10 h11⟩
  | @placeRefused p vs b blk sym _ _ _ _ h1 h2 h3 h4 h5 h6 hx hsa h8 h9 h10 h11 =>
    rw [ctx_cact] at h1 h2
    rw [decls_linearise] at hx
    exact ⟨_, _, .refused, .placeRefused h1 h2 ⟨p, blk, rfl, h3, h4, h5, h6⟩ hx hsa h8 h9 h10 h11⟩

/-- The `Lc` call of an activation is a `Cfg` call of its linearisation. -/
theorem callStep_lc (hok : ∀ U ∈ us, Lc.Ok U) {a : Lc.Act} {k : Lc.Cont} {dst f sig args body term L}
    {stk : List Cfg.Frame} {stk' : List Lc.Frame} {m lg l s'}
    (h : Lc.CallStep us lg a k stk' m (.call dst f sig args) l s') :
    ∃ c, Cfg.CallStep instrSem (us.map linearise) lg (cact a L) dst f sig args body term stk m l c := by
  cases h with
  | internal h1 h2 h3 h4 h5 h6 h7 hva =>
    obtain ⟨p, blk, rfl, h3a, h3b, h3c, h3d⟩ := h3
    obtain ⟨-, -, hentry, -⟩ := lineariseFunc_spec (check_of_funcIn hok h4)
    rw [← ctx_cact us a L] at h1 h2
    exact ⟨_, .internal h1 h2 h3a h3b h3c h3d (by rw [funcIn_linearise, h4]; rfl) h5 h6 (bindParams_iff.2 h7) hva
      hentry⟩
  | external h1 h2 h3 hx h5 h6 h7 h8 =>
    obtain ⟨p, blk, rfl, h3a, h3b, h3c, h3d⟩ := h3
    rw [← ctx_cact us a L] at h1 h2
    exact ⟨_, .external h1 h2 h3a h3b h3c h3d (by rw [decls_linearise]; exact hx) h5 h6 h7 h8⟩
  | placeRefused h1 h2 h3 hx hsa h5 h6 h7 h8 =>
    obtain ⟨p, blk, rfl, h3a, h3b, h3c, h3d⟩ := h3
    rw [← ctx_cact us a L] at h1 h2
    exact ⟨_, .placeRefused h1 h2 h3a h3b h3c h3d (by rw [decls_linearise]; exact hx) hsa h5 h6 h7 h8⟩

theorem not_toAbi_undef {m t m' x} : ¬ Cfg.ToAbi m t .undef m' x := by
  intro h; cases h

/-- What a return needs of the `Lc` state `X`: for the value the `Cfg`
code returns, `X` reaches silently the return of that value, with
memories that agree once the activation's instances are freed (by the
code, the blocks `fr`). -/
def RetOK (us : List Lc.Unit) (E : EnvSpec) (X : Lc.State) (lg : List Event) (a : Lc.Act) (stk' : List Lc.Frame)
    (m : Mem) (fr : List BlockId) (v : Val) : Prop :=
  ∃ kk mm, Star (Lc.lts us E) (X, lg) [] (.ret v kk a stk' mm, lg) ∧ mm.freeAll kk.scopes = m.freeAll fr ∧
    (∀ f m₁ x, Cfg.RetPrep a.fn.resBytes a.fn.sig.ret (m.withAddrs f) v m₁ x →
      ∃ m₁', Cfg.RetPrep a.fn.resBytes a.fn.sig.ret (mm.withAddrs f) v m₁' x ∧ m₁'.freeAll kk.scopes = m₁.freeAll fr) ∧
    (∀ f m₁' x, Cfg.RetPrep a.fn.resBytes a.fn.sig.ret (mm.withAddrs f) v m₁' x →
      ∃ m₁, Cfg.RetPrep a.fn.resBytes a.fn.sig.ret (m.withAddrs f) v m₁ x ∧ m₁'.freeAll kk.scopes = m₁.freeAll fr)

theorem RetOK.pre {X Y : Lc.State} {lg a stk' m fr v} (h : Star (Lc.lts us E) (X, lg) [] (Y, lg))
    (hY : RetOK us E Y lg a stk' m fr v) : RetOK us E X lg a stk' m fr v := by
  obtain ⟨kk, mm, h1, h2⟩ := hY
  exact ⟨kk, mm, by simpa using h.trans h1, h2⟩

theorem SilentBad.pre {X Y : Lc.State} {lg : List Event} (h : Star (Lc.lts us E) (X, lg) [] (Y, lg))
    (hY : SilentBad (Lc.lts us E) (Y, lg)) : SilentBad (Lc.lts us E) (X, lg) := by
  obtain ⟨s', h1, h2⟩ := hY
  exact ⟨s', by simpa using h.trans h1, h2⟩

theorem step_ret {X : Lc.State} {lg : List Event} {a : Lc.Act} {stk : List Cfg.Frame} {stk' : List Lc.Frame}
    {m : Mem} {L : List BlockId} {r : Option AExpr} {first : List SlotId} {i : Nat}
    (hX : ∀ v, Cfg.retVal instrSem (us.map linearise) (cact a L) r = some v →
      RetOK us E X lg a stk' m ((cact a L).retFrees first) v)
    (hXn : Cfg.retVal instrSem (us.map linearise) (cact a L) r = none → SilentBad (Lc.lts us E) (X, lg))
    (hs : StackR stk stk') (htm : a.tmps = []) {l c}
    (h : Cfg.Step instrSem (us.map linearise) E lg (.run [] (.ret r first) (cact a L) stk m) l c) :
    Goal us E i X lg l c := by
  cases h with
  | retInternal hv hni =>
    obtain ⟨kk, mm, hst, hf, -, -⟩ := hX _ hv
    cases hs with
    | cons hf' hs' =>
      cases hf' with
      | internal h1 hds h2 hLR hax h3 htm' =>
        refine Goal.pre_star hst (Goal.step (rel_resume h1 hds h2 hLR hax h3 hs' htm') ?_)
        show Lc.Step us E _ _ none (.stmt .skip _ _ _ (m.freeAll ((cact a L).retFrees first)))
        have e : kk.scopes = kk.scopes ++ a.tmps := by rw [htm, List.append_nil]
        rw [← hf, e]; exact .retInternal hni
  | retIndetUB hv hi =>
    obtain ⟨kk, mm, hst, -, -, -⟩ := hX _ hv
    cases hs with
    | cons hf' hs' =>
      cases hf' with
      | internal => exact Goal.pre_star hst (Goal.bad (.retIndetUB hi))
  | retOut hn hv hT hE hrs hsn =>
    obtain ⟨kk, mm, hst, -, hA, -⟩ := hX _ hv
    obtain ⟨m₁', hT', hf⟩ := hA (fun _ => none) _ _ (by rwa [C.Mem.withAddrs_none])
    rw [C.Mem.withAddrs_none] at hT'
    refine Goal.pre_star hst (Goal.step (.wait (recordEv_rel hs)) ?_)
    exact .retOut (notInternal hs hn) hT' (by rw [htm, List.append_nil, hf]; exact hE) hrs hsn
  | retOutRefused hn hv hT hE hno =>
    obtain ⟨kk, mm, hst, -, hA, hB⟩ := hX _ hv
    obtain ⟨m₁', hT', hf⟩ := hA _ _ _ hT
    refine Goal.pre_star hst (Goal.step .refused ?_)
    refine .retOutRefused (notInternal hs hn) hT' (by rw [htm, List.append_nil, hf]; exact hE) ?_
    rintro ⟨m₁', x, m₃, m₄, hT', hE', hR⟩
    rw [htm, List.append_nil] at hE'
    obtain ⟨m₁, hT, hf⟩ := hB (fun _ => none) _ _ (by rwa [C.Mem.withAddrs_none])
    rw [C.Mem.withAddrs_none] at hT
    exact hno ⟨m₁, x, m₃, m₄, hT, by rw [← hf]; exact hE', hR⟩
  | retOutUB hn hv hno =>
    obtain ⟨kk, mm, hst, -, -, hB⟩ := hX _ hv
    refine Goal.pre_star hst (Goal.bad (.retOutUB (notInternal hs hn) ?_))
    rintro ⟨f, m₁', x, hT'⟩
    obtain ⟨m₁, hT, -⟩ := hB _ _ _ hT'
    exact hno ⟨f, m₁, x, hT⟩
  | retUB hv => exact .inl ⟨hXn hv, .inl rfl⟩

theorem retVal_none (a : Lc.Act) (live : List BlockId) :
    Cfg.retVal instrSem (us.map linearise) (cact a live) none = some .void := rfl

theorem retVal_some (a : Lc.Act) (live : List BlockId) (e : AExpr) :
    Cfg.retVal instrSem (us.map linearise) (cact a live) (some e) = e.2.eval (a.ctx us) a.temps := by
  simp only [Cfg.retVal]; rw [ctx_cact]; rfl

theorem retOK_explicit (a : Lc.Act) (k : Lc.Cont) (stk' : List Lc.Frame) (m : Mem) (r : Option AExpr)
    (lg : List Event) (L : List BlockId) :
    (∀ v, Cfg.retVal instrSem (us.map linearise) (cact a L) r = some v →
      RetOK us E (.stmt (.ret r) k a stk' m) lg a stk' m k.scopes v) ∧
    (Cfg.retVal instrSem (us.map linearise) (cact a L) r = none →
      SilentBad (Lc.lts us E) (.stmt (.ret r) k a stk' m, lg)) := by
  have hT : ∀ v, Lc.Step us E lg (.stmt (.ret r) k a stk' m) none (.ret v k a stk' m) →
      RetOK us E (.stmt (.ret r) k a stk' m) lg a stk' m k.scopes v := fun v h =>
    ⟨k, m, Star.single (l := none) (lcSilent h), rfl, fun _ m₁ x h => ⟨m₁, h, rfl⟩, fun _ m₁ x h => ⟨m₁, h, rfl⟩⟩
  cases r with
  | none =>
    refine ⟨fun v hv => hT v ?_, fun hv => by rw [retVal_none] at hv; cases hv⟩
    rw [retVal_none] at hv; cases hv; exact .retNone
  | some e =>
    refine ⟨fun v hv => hT v (.retSome (by rw [← retVal_some a L]; exact hv)), fun hv => ?_⟩
    exact ⟨_, Star.single (l := none) (lcSilent (.retSomeUB (by rw [← retVal_some a L]; exact hv))), .inl trivial⟩

theorem not_toAbi_void {m t m' x} : ¬ Cfg.ToAbi m t .void m' x := by
  intro h; cases h

/-- Returning no value converts to the same ABI value from any memory,
and leaves the memory alone. -/
theorem toAbiRet_void {m m' : Mem} {rt m₁ x} (h : Cfg.ToAbiRet m rt .void m₁ x) :
    m₁ = m ∧ Cfg.ToAbiRet m' rt .void m' x := by
  cases h with
  | void => exact ⟨rfl, .void⟩
  | val h => exact absurd h not_toAbi_void
  | missing h => exact ⟨rfl, .missing h⟩
  | missingFlt => exact ⟨rfl, .missingFlt⟩

/-- Returning no value prepares the return from any memory, and leaves
the memory alone: the preparation skips the result object, if any, and
exposes nothing (`Cfg.RetExpose.missing`). -/
theorem retPrep_void {m m' : Mem} {rb rt m₁ x} (h : Cfg.RetPrep rb rt m .void m₁ x) :
    m₁ = m ∧ Cfg.RetPrep rb rt m' .void m' x := by
  obtain ⟨m₀, he, ht⟩ := h
  cases he with
  | plain => obtain ⟨rfl, h'⟩ := toAbiRet_void (m' := m') ht; exact ⟨rfl, ⟨m', .plain, h'⟩⟩
  | missing => obtain ⟨rfl, h'⟩ := toAbiRet_void (m' := m') ht; exact ⟨rfl, ⟨m', .missing, h'⟩⟩

theorem retOK_top (a : Lc.Act) (bs : List BlockId) (stk' : List Lc.Frame) (m : Mem) (lg : List Event) (v : Val)
    (L : List BlockId) (hv : Cfg.retVal instrSem (us.map linearise) (cact a L) none = some v) :
    RetOK us E (.stmt .skip (.scope bs .stop) a stk' m) lg a stk' m bs v := by
  rw [retVal_none] at hv; cases hv
  have hs : Star (Lc.lts us E) (.stmt .skip (.scope bs .stop) a stk' m, lg) []
      (.ret .void .stop a stk' (m.freeAll bs), lg) :=
    Star.step (l := none) (lcSilent Lc.Step.skipScope) (Star.single (l := none) (lcSilent Lc.Step.skipStop))
  refine ⟨.stop, m.freeAll bs, hs, rfl, fun f m₁ x h => ?_, fun f m₁ x h => ?_⟩
  · obtain ⟨rfl, h'⟩ := retPrep_void (m' := (m.freeAll bs).withAddrs f) h
    exact ⟨_, h', by simp [Lc.Cont.scopes, C.Mem.freeAll, C.Mem.withAddrs_freeAll]⟩
  · obtain ⟨rfl, h'⟩ := retPrep_void (m' := m.withAddrs f) h
    exact ⟨_, h', by simp [Lc.Cont.scopes, C.Mem.freeAll, C.Mem.withAddrs_freeAll]⟩

/-- **What the code's return frees**, `Lc` frees: at a return of the
code, `Lc` reaches silently the `return` (the stack of dynamic slots
empty), the end of the body, or a `dynExit` of the whole stack around
the `return`, and frees what the code frees (`Cfg.Act.retFrees`). -/
theorem ret_ok {a : Lc.Act} (hck : a.fn.check = true) {s k T Δ env r f L} {stk' : List Lc.Frame} {m : Mem}
    {lg : List Event}
    (hsi : SI a.fn.body (lineariseFunc a.fn) a.slots T Δ env s k ([], .ret r f))
    (hLR : LR (lineariseFunc a.fn) a.slots Δ L k.scopes) (hLA : L.Nodup ∧ ∀ b ∈ L, b < m.next ∧ ULive m b) :
    (∀ v, Cfg.retVal instrSem (us.map linearise) (cact a L) r = some v →
      RetOK us E (.stmt s k a stk' m) lg a stk' m ((cact a L).retFrees f) v) ∧
    (Cfg.retVal instrSem (us.map linearise) (cact a L) r = none → SilentBad (Lc.lts us E) (.stmt s k a stk' m, lg)) := by
  obtain ⟨hl, -, -, -⟩ := lineariseFunc_spec hck
  rcases retnorm (us := us) (E := E) hl a stk' m lg (msize s k + 1) (Nat.lt_succ_self _) hsi with
    ⟨rfl, rfl, ⟨k₂, h1, h2⟩ | ⟨rfl, bs, h1, h2⟩⟩ | ⟨rfl, k₂, h1, h2⟩
  · have hL := hLR.of_nil; subst hL
    have hX := retOK_explicit (us := us) (E := E) a k₂ stk' m r lg k.scopes
    rw [h1] at hX
    exact ⟨fun v hv => RetOK.pre h2 (hX.1 v hv), fun hv => SilentBad.pre h2 (hX.2 hv)⟩
  · have hL := hLR.of_nil; subst hL
    refine ⟨fun v hv => ?_, fun hv => by rw [retVal_none] at hv; cases hv⟩
    have := retOK_top (us := us) (E := E) a bs stk' m lg v _ hv
    exact RetOK.pre h2 (by rw [h1]; exact this)
  · obtain ⟨D, hm, -, hDL, hf, -⟩ := hLR
    have hst : Lc.Step us E lg (.stmt (.dynExit f (.ret r)) k₂ a stk' m) none (.stmt (.ret r) (.scope D k₂) a stk' m) :=
      .dynExit (mapM_of_map hm) fun b hb => (hLA.2 b (hDL b hb)).2.isLiveObject
    have h3 := h2.trans (Star.single (l := none) (lcSilent hst))
    have hX := retOK_explicit (us := us) (E := E) a (.scope D k₂) stk' m r lg L
    have hfr : (cact a L).retFrees f = (Lc.Cont.scope D k₂).scopes := by
      have hi : (cact a L).instances f = D := instances_eq hm hDL
      simp only [Cfg.Act.retFrees, hi, Lc.Cont.scopes, h1]
      show D ++ Cfg.eraseEach L D = D ++ k.scopes
      rw [eraseEach_nodup _ hLA.1]; exact congrArg _ hf
    rw [hfr]
    exact ⟨fun v hv => RetOK.pre h3 (hX.1 v hv), fun hv => SilentBad.pre h3 (hX.2 hv)⟩

/-! ### Jumps -/

/-- A `goto` whose code is a bare jump leaves and enters no scope: `Lc`
jumps to its label's statement, then steps into it. -/
theorem goto_bare {a : Lc.Act} (hck : a.fn.check = true) (hinj : SlotsInj a.slots) (hds : a.fn.DynScoped)
    (stk : List Lc.Frame) (m : Mem) (lg : List Event) {T Δ env k l' path l blk}
    (hax : AX (lineariseFunc a.fn) a.slots k) (hknd : k.scopes.Nodup)
    (hsi : SI a.fn.body (lineariseFunc a.fn) a.slots T Δ env (.goto l' path) k ([], goto l))
    (hblk : (lineariseFunc a.fn).block l = some blk) :
    ∃ s₂ k₂ env₂ T₂, SI a.fn.body (lineariseFunc a.fn) a.slots T₂ Δ env₂ s₂ k₂ (blk.body, blk.term) ∧
      k₂.scopes = k.scopes ∧ k₂.base = k.base ∧
      Plus (Lc.lts us E) (.stmt (.goto l' path) k a stk m, lg) [] (.stmt s₂ k₂ a stk m, lg) := by
  obtain ⟨kt, st, Δo, hk, hs, -, ht, hd⟩ := hsi
  obtain ⟨hΛ, -⟩ := dyn_goto hd
  obtain ⟨hl, -, -, -⟩ := lineariseFunc_spec hck
  obtain ⟨fs₀, t, K, rest, hseek, hkp, -, -, hKb, -, hlab, hrest, -, -, -, hent, -, herase, hiff⟩ :=
    goto_spec hck hinj hds hk hs hax hknd
  have ht' := ht.symm
  simp only [go, Prod.mk.injEq, List.append_eq_nil_iff] at ht'
  obtain ⟨⟨hf, ha⟩, hg⟩ := ht'
  have hll : l' = l := by simpa [goto] using hg
  subst hll
  have hall := hiff.1 (freeOf_nil.1 hf)
  have hrs : Lc.PathFrame.scopes rest = [] := by rw [hrest]; simpa [allocs] using ha
  have hA : Allocs a.fn.slots (a.fn.tables.declTy a.unit) a.slots m (Lc.PathFrame.scopes rest) a.slots m [] := by
    rw [hrs]; exact .nil
  obtain ⟨k', hE, hk'⟩ := allocs_enter (k := K) hA
  obtain ⟨env', T', hsi⟩ := hent _ m _ _ hE
  rw [hΛ] at hsi
  obtain ⟨b, env₂, h1, h2⟩ := label_step (us := us) (E := E) hl hsi hlab hblk
  have hkK : k.scopes = K.scopes := by
    have := herase
    rw [List.filter_eq_nil_iff.2 fun b hb => by simpa using hall b hb] at this
    simpa [Cfg.eraseEach] using this
  obtain ⟨bs, xs, hkb, -⟩ := hk.base
  refine ⟨b, k', env₂, T', h1, by rw [hk', List.nil_append, hkK], by rw [Enter.base hE (hKb.trans hkb), hkb], ?_⟩
  exact plus_cons (lcSilent (.gotoS hseek hkp hall hE)) (Star.single (l := none) (lcSilent (h2 _ stk m lg)))

theorem AX.of_base {F : Cfg.Func} {σ : Slots} {k k' : Lc.Cont} (h : AX F σ k) (he : k'.base = k.base) : AX F σ k' := by
  unfold AX at h ⊢; rw [he]; exact h

/-- A `Cfg` jump: `Lc` catches up. -/
theorem step_jump {a : Lc.Act} (hck : a.fn.check = true) (hinj : SlotsInj a.slots) (hds : a.fn.DynScoped)
    {s k stk stk' m env l lg T Δ L}
    (hsi : SI a.fn.body (lineariseFunc a.fn) a.slots T Δ env s k ([], goto l))
    (hLR : LR (lineariseFunc a.fn) a.slots Δ L k.scopes) (hax : AX (lineariseFunc a.fn) a.slots k)
    (hknd : k.scopes.Nodup) (hstk : StackR stk stk') (htm : a.tmps = []) {lb c}
    (h : Cfg.Step instrSem (us.map linearise) E lg (.run [] (goto l) (cact a L) stk m) lb c) :
    Goal us E 1 (.stmt s k a stk' m) lg lb c := by
  obtain ⟨hl, -, -, -⟩ := lineariseFunc_spec hck
  cases h with
  | @jump _ _ _ _ blk _ htake =>
    obtain ⟨hblk, vs, hev, -, rfl⟩ := htake
    simp only [Cfg.evalList, List.mapM_nil, Option.pure_def, Option.some.injEq] at hev
    subst hev
    obtain ⟨s₂, k₂, env₂, T₂, h1, h2, h2', h3⟩ := catchup (us := us) (E := E) hl a stk' m lg
      (fun hax hknd hsi hblk => goto_bare hck hinj hds stk' m lg hax hknd hsi hblk) (msize s k + 1)
      (Nat.lt_succ_self _) hax hknd hsi hblk
    have hc : (cact a L).enter blk [] = cact a L := by simp [Cfg.Act.enter, Cfg.Temps.setAll, cact]
    rw [hc]
    have hr := Rel.run (us := us) (t := (blk.body, blk.term)) (stk := stk) (m := m) hck hds h1
      (by rw [h2]; exact hLR) (hax.of_base h2') (Suffix.blk hblk) hstk htm
    rcases h3 with h3 | ⟨hj, rfl, rfl, rfl⟩
    · exact .inr ⟨_, _, hr, .inl (by simpa using h3)⟩
    · exact .inr ⟨_, _, hr, .inr ⟨by simp only [Option.toList, List.append_nil]; exact .refl _,
        by rw [hj]; exact Nat.zero_lt_one⟩⟩
  | edgeUB hev => simp [Cfg.evalList] at hev

/-- Arriving at a block that a label runs. -/
theorem arrive {F : Cfg.Func} (hl : Labels F) {a : Lc.Act} {stk' m s k T Δ env t₀ l blk} (lg : List Event)
    (hgo : ∀ {T Δ env k l' path l blk}, AX F a.slots k → k.scopes.Nodup →
      SI B F a.slots T Δ env (.goto l' path) k ([], goto l) → F.block l = some blk →
      ∃ s₂ k₂ env₂ T₂, SI B F a.slots T₂ Δ env₂ s₂ k₂ (blk.body, blk.term) ∧ k₂.scopes = k.scopes ∧
        k₂.base = k.base ∧ Plus (Lc.lts us E) (.stmt (.goto l' path) k a stk' m, lg) [] (.stmt s₂ k₂ a stk' m, lg))
    (hax : AX F a.slots k) (hknd : k.scopes.Nodup)
    (hsi : SI B F a.slots T Δ env s k t₀) (hr : Runs F l t₀) (hblk : F.block l = some blk) :
    ∃ s₂ k₂ env₂ T₂, SI B F a.slots T₂ Δ env₂ s₂ k₂ (blk.body, blk.term) ∧ k₂.scopes = k.scopes ∧
      k₂.base = k.base ∧ Star (Lc.lts us E) (.stmt s k a stk' m, lg) [] (.stmt s₂ k₂ a stk' m, lg) := by
  rcases hr with rfl | ⟨hb, -⟩
  · obtain ⟨s₂, k₂, env₂, T₂, h1, h2, h2', h3⟩ := catchup (us := us) (E := E) hl a stk' m lg hgo (msize s k + 1)
      (Nat.lt_succ_self _) hax hknd hsi hblk
    rcases h3 with h3 | ⟨-, rfl, rfl, -⟩
    · exact ⟨s₂, k₂, env₂, T₂, h1, h2, h2', h3.star⟩
    · exact ⟨_, _, env₂, T₂, h1, h2, h2', .refl _⟩
  · rw [hb] at hblk; cases hblk
    exact ⟨s, k, env, T, hsi, rfl, rfl, .refl _⟩

theorem lookup_mem {β : Type} : ∀ {xs : List (Label × β)} {l : Label} {b : β}, xs.lookup l = some b → (l, b) ∈ xs
  | [], _, _, h => by simp [List.lookup] at h
  | (k, v) :: xs, l, b, h => by
    by_cases hk : l = k
    · subst hk; simp [List.lookup] at h; subst h; exact List.mem_cons_self ..
    · have hb' : (l == k) = false := by simpa using hk
      simp only [List.lookup, hb'] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

theorem mem_scopes_of {fs : List Lc.PathFrame} {ss : List SlotId} (h : Lc.PathFrame.scope ss ∈ fs) :
    ss ∈ Lc.PathFrame.scopes fs := by
  induction fs with
  | nil => cases h
  | cons f fs ih =>
    rcases List.mem_cons.1 h with rfl | h'
    · simp [Lc.PathFrame.scopes]
    · cases f <;> simp [Lc.PathFrame.scopes, ih h']

/-- The end of a jump: `Lc` enters the frames and steps into the
target's statement, which its label's block implements. -/
theorem enter_arrive {a : Lc.Act} (hck : a.fn.check = true) (hds : a.fn.DynScoped)
    {s k fs K t l σ₁ m m₁ L LK Δt stk stk' lg blk}
    (hj : JumpStep us a s k fs K t) (hl : t.labelId = some l)
    (hA : Allocs a.fn.slots (a.fn.tables.declTy a.unit) a.slots m (Lc.PathFrame.scopes fs) σ₁ m₁ L)
    (hent : ∀ a' m' k', Lc.Enter a m fs K a' m' k' →
      ∃ env' T', SI a.fn.body (lineariseFunc a.fn) a'.slots T' Δt env' t k' ([], goto l))
    (hLR : LR (lineariseFunc a.fn) σ₁ Δt LK K.scopes) (hax : AX (lineariseFunc a.fn) σ₁ K)
    (hKb : ∃ ys, K.base = .scope ys .stop) (hnd : (L ++ LK).Nodup)
    (hblk : (lineariseFunc a.fn).block l = some blk) (hstk : StackR stk stk') (htm : a.tmps = []) {i : Nat} :
    Goal us E i (.stmt s k a stk' m) lg none
      (.run blk.body blk.term (cact { a with slots := σ₁ } (L ++ LK)) stk m₁) := by
  obtain ⟨hlb, -, -, -⟩ := lineariseFunc_spec hck
  obtain ⟨k', hE, hk'⟩ := allocs_enter (k := K) hA
  obtain ⟨env', T', hsi⟩ := hent _ _ _ hE
  obtain ⟨b, env₂, h1, h2⟩ := label_step (us := us) (E := E) hlb hsi hl hblk
  have hstep : Lc.Step us E lg (.stmt s k a stk' m) none (.stmt t k' { a with slots := σ₁ } stk' m₁) := by
    rcases hj with ⟨l', path, fs₀, rfl, hseek, hkp, hall⟩ | ⟨w, sg, e, body, n, rfl, hev, hsel, rfl⟩
    · exact .gotoS hseek hkp hall hE
    · exact .switchV hev hsel hE
  have hLR' : LR (lineariseFunc a.fn) σ₁ Δt (L ++ LK) k'.scopes := by
    rw [hk']
    obtain ⟨D, e1, e2, e3, e4, e5, e6⟩ := hLR
    refine ⟨D, e1, e2, fun b hb => List.mem_append_right _ (e3 b hb), ?_, e5, e6⟩
    rw [List.filter_append, e4]
    congr 1
    exact List.filter_eq_self.2 fun b hb => by
      simpa using fun hd => (List.nodup_append.1 hnd).2.2 b hb b (e3 b hd) rfl
  obtain ⟨ys, hys⟩ := hKb
  have hax' : AX (lineariseFunc a.fn) σ₁ k' := hax.of_base (by rw [Enter.base hE hys, hys])
  have hr := Rel.run (us := us) (a := { a with slots := σ₁ }) (k := k') (t := (blk.body, blk.term)) (stk := stk)
    (m := m₁) hck hds h1 hLR' hax' (Suffix.blk hblk) hstk htm
  exact .inr ⟨_, _, hr, .inl (by
    simpa using plus_cons (lcSilent hstep) (Star.single (l := none) (lcSilent (h2 _ stk' m₁ lg))))⟩

/-- **A step of a jump in progress** (`Rel.enter`): an allocation of a
scope it enters, or the jump to the target's label. -/
theorem step_enter {s k a stk stk' m fs K t l} {done rs : List (List SlotId)} {σ₁ : Slots} {m₁ : Mem}
    {L LK : List BlockId} {Δt : List SlotId} (hck : a.fn.check = true) (hds : a.fn.DynScoped)
    (hj : JumpStep us a s k fs K t) (hl : t.labelId = some l) (hfs : Lc.PathFrame.scopes fs = done ++ rs)
    (hA : Allocs a.fn.slots (a.fn.tables.declTy a.unit) a.slots m done σ₁ m₁ L)
    (hent : ∀ a' m' k', Lc.Enter a m fs K a' m' k' →
      ∃ env' T', SI a.fn.body (lineariseFunc a.fn) a'.slots T' Δt env' t k' ([], goto l))
    (hsuf : Suffix (lineariseFunc a.fn) (allocs rs, goto l)) (hstk : StackR stk stk')
    (hLR : LR (lineariseFunc a.fn) σ₁ Δt LK K.scopes) (hax : AX (lineariseFunc a.fn) σ₁ K)
    (hKb : ∃ ys, K.base = .scope ys .stop) (hnd : rs.flatten.Nodup)
    (hfr : ∀ x ∈ rs.flatten, ∀ b, σ₁ x = some b → b ∉ L ++ LK)
    (hdy : ∀ x ∈ rs.flatten, x ∉ (lineariseFunc a.fn).dyns.map (·.id)) (htm : a.tmps = [])
    (hla : LA (.run (allocs rs) (goto l) (cact { a with slots := σ₁ } (L ++ LK)) stk m₁))
    (hsv : ActOK m₁.next (cact { a with slots := σ₁ } (L ++ LK)))
    {lg lb c}
    (h : Cfg.Step instrSem (us.map linearise) E lg
      (.run (allocs rs) (goto l) (cact { a with slots := σ₁ } (L ++ LK)) stk m₁) lb c) :
    Goal us E (rs.length + 1) (.stmt s k a stk' m) lg lb c := by
  have hLA := LA.act hla
  cases rs with
  | nil =>
    cases h with
    | @jump _ _ _ _ blk _ htake =>
      obtain ⟨hblk, vs, hev, -, rfl⟩ := htake
      simp only [Cfg.evalList, List.mapM_nil, Option.pure_def, Option.some.injEq] at hev
      subst hev
      have hc : (cact { a with slots := σ₁ } (L ++ LK)).enter blk [] =
          cact { a with slots := σ₁ } (L ++ LK) := by
        simp [Cfg.Act.enter, Cfg.Temps.setAll, cact]
      rw [hc]
      rw [List.append_nil] at hfs
      exact enter_arrive hck hds hj hl (hfs ▸ hA) hent hLR hax hKb hLA.1 hblk hstk htm
    | edgeUB hev => simp [Cfg.evalList] at hev
  | cons r rs =>
    have hnd' := hnd; simp only [List.flatten_cons] at hnd'
    obtain ⟨hrn, hrsn, hrd⟩ := List.nodup_append.1 hnd'
    cases h with
    | @alloc _ _ _ _ _ _ σ₂ m₂ bs hA' =>
      have hA'' := allocSlots_iff.1 hA'
      obtain ⟨hm, ho⟩ := allocSlots_slots hA'' hrn
      obtain ⟨-, hfresh⟩ := allocSlots_fresh hA'
      have hbsn : ∀ b ∈ bs, m₁.next ≤ b := fun b hb => (hfresh.2 b hb).1
      have hinr : ∀ y b, σ₂ y = some b → y ∈ r → b ∈ bs := fun y b hy hyr => by
        have : σ₂ y ∈ bs.map some := hm ▸ List.mem_map_of_mem hyr
        rw [hy] at this; simpa using this
      have hLR' : LR (lineariseFunc a.fn) σ₂ Δt LK K.scopes :=
        hLR.congr fun y hy => ho y fun hyr => hdy y (by simp [hyr]) (hLR.dyn y hy)
      have hax' : AX (lineariseFunc a.fn) σ₂ K := by
        intro y b hy hb
        by_cases hyr : y ∈ r
        · have h1 := hbsn b (hinr y b hy hyr)
          have h2 := (hLA.2 b (List.mem_append_right _ (hLR.sub b (base_sub K b hb)))).1
          exact absurd (Nat.lt_of_lt_of_le h2 h1) (Nat.lt_irrefl _)
        · rw [ho y hyr] at hy; exact hax y b hy hb
      have hfr' : ∀ x ∈ rs.flatten, ∀ b, σ₂ x = some b → b ∉ (bs ++ L) ++ LK := by
        intro x hx b hb hbin
        have hxr : x ∉ r := fun h' => hrd x h' x hx rfl
        rw [ho x hxr] at hb
        rw [List.append_assoc] at hbin
        rcases List.mem_append.1 hbin with h' | h'
        · exact absurd (Nat.lt_of_lt_of_le (hsv.1 x b hb) (hbsn b h')) (Nat.lt_irrefl _)
        · exact hfr x (by simp only [List.flatten_cons]; exact List.mem_append_right _ hx) b hb h'
      have hr := Rel.enter (us := us) (done := done ++ [r]) (rs := rs) (L := bs ++ L) hck hds hj hl
        (by rw [hfs]; simp) (hA.snoc hA'') hent hsuf.tail hstk hLR' hax' hKb hrsn hfr'
        (fun x hx => hdy x (by simp only [List.flatten_cons]; exact List.mem_append_right _ hx)) htm
      show Goal us E _ _ lg none (.run (allocs rs) (goto l) (cact { a with slots := σ₂ } (bs ++ (L ++ LK))) stk m₂)
      rw [← List.append_assoc]
      exact .inr ⟨_, _, hr, .inr ⟨by simpa using Star.refl _, by simp⟩⟩
    | allocUB hd hno =>
      refine Goal.bad ?_
      have hps : Lc.PathSized a fs := by
        intro ss hss x hx
        have hm := mem_scopes_of hss
        rw [hfs] at hm
        rcases List.mem_append.1 hm with hm | hm
        · exact Allocs.declared hA ss hm x hx
        · rcases List.mem_cons.1 hm with rfl | hm
          · exact hd x hx
          · obtain ⟨lb, blk, pre, hb, hbody, -⟩ := hsuf
            obtain ⟨-, hF, -, -⟩ := lineariseFunc_spec hck
            have := hF.alloc_static (lookup_mem hb) (ss := ss) (by rw [hbody]; simp [allocs, hm]) hx
            exact slotDecl_of_mem this
      have hnoE : ¬ ∃ a' m' k', Lc.Enter a m fs K a' m' k' := by
        rintro ⟨a', m', k', hE⟩
        obtain ⟨L', hA2, -, -⟩ := enter_allocs hE
        rw [hfs] at hA2
        obtain ⟨σa, ma, La, Lb, h1, h2, -⟩ := Allocs.split hA2
        obtain ⟨rfl, rfl, rfl⟩ := allocs_det hA h1
        cases h2 with
        | cons ha _ => exact hno ⟨_, _, _, allocSlots_iff.2 ha⟩
      rcases hj with ⟨l', path, fs₀, rfl, hseek, hkp, hall⟩ | ⟨w, sg, e, body, n, rfl, hev, hsel, rfl⟩
      · exact .gotoUB hseek hkp hall hps hnoE
      · exact .switchEnterUB hev hsel hps hnoE

/-- The statement a `switch` selects is a `case` or `default` label. -/
theorem selectCase_not_label {n : Int} {body : Lc.Stmt} {fs : List Lc.PathFrame} {t : Lc.Stmt}
    (h : Lc.selectCase n body = some (fs, t)) : ∀ l b, t ≠ .label l b := by
  rintro l b rfl
  unfold Lc.selectCase at h
  cases h1 : Lc.seek (.case n) body with
  | some p =>
    rw [h1] at h
    simp only [Option.orElse_some, Option.some.injEq] at h
    subst h
    have := (Lc.mem_of_seek h1).2; simp [Lc.JumpTo.hits] at this
  | none =>
    rw [h1] at h
    simp only [Option.orElse_none] at h
    have := (Lc.mem_of_seek h).2; simp [Lc.JumpTo.hits] at this

/-- A `switch` that goes to the labelled statement `t` of its body,
whose entry code is `enterTail` of its path: the block the code reaches
is the jump in progress, or `t`'s block, which `Lc` reaches. -/
theorem case_target_goal {a : Lc.Act} (hck : a.fn.check = true) (hinj : SlotsInj a.slots) (hds : a.fn.DynScoped)
    {w sg} {e : Expr (.int w sg)} {body : Lc.Stmt}
    {k env kt st stk stk' m n fs t lb blk lg i T Δ L}
    (hk : KI a.fn.body (lineariseFunc a.fn) a.slots T Δ env k kt)
    (hs : StmtOK a.fn.body (lineariseFunc a.fn) env (.switch e body))
    (hd : (Lc.Stmt.switch e body).dyn (labs a.fn.body) T Δ = some Δ)
    (hLR : LR (lineariseFunc a.fn) a.slots Δ L k.scopes) (hax : AX (lineariseFunc a.fn) a.slots k) (hLn : L.Nodup)
    (hbb : Built (lineariseFunc a.fn) (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2)
    (hev : e.eval (a.ctx us) a.temps = some (.int n)) (hsel : Lc.selectCase n body = some (fs, t))
    (hm : (fs, t) ∈ body.cands false)
    (hr : Runs (lineariseFunc a.fn) lb (enterTail (Lc.PathFrame.scopes fs) (t.labelId.getD 0)))
    (hblk : (lineariseFunc a.fn).block lb = some blk) (hstk : StackR stk stk') (htm : a.tmps = []) (hi : body.scopeCount + 1 < i) :
    Goal us E i (.stmt (.switch e body) k a stk' m) lg none (.run blk.body blk.term (cact a L) stk m) := by
  obtain ⟨l, hlab, hfnd, hout, hdyn, hent⟩ := switch_enter hck hk hs hd hbb hm hsel
  have hj : JumpStep us a (.switch e body) k fs (.block k) t := .inr ⟨w, sg, e, body, n, rfl, hev, hsel, rfl⟩
  obtain ⟨ys, xs, hkb, -⟩ := hk.base
  have hKb : ∃ ys, (Lc.Cont.block k).base = .scope ys .stop := ⟨_, hkb⟩
  rw [hlab] at hr
  simp only [Option.getD] at hr
  rcases hr with h | ⟨hb, -⟩
  · simp only [enterTail, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hl : l = lb := by simpa [goto] using h2
    subst hl
    have hsc : Lc.PathFrame.scopes fs = [] := by simpa [allocs] using h1
    have hA : Allocs a.fn.slots (a.fn.tables.declTy a.unit) a.slots m (Lc.PathFrame.scopes fs) a.slots m [] := by
      rw [hsc]; exact .nil
    exact enter_arrive (us := us) (E := E) (LK := L) hck hds hj hlab hA (fun a' m' k' hE => hent a' m m' k' hE)
      hLR hax hKb hLn hblk hstk htm
  · rw [hb] at hblk; cases hblk
    have hfr : ∀ x ∈ (Lc.PathFrame.scopes fs).flatten, ∀ b, a.slots x = some b → b ∉ [] ++ L := by
      intro x hx b hb hbL
      rcases hLR.mem b hbL with ⟨y, hy, hyb⟩ | hbk
      · rw [hinj x y b hb hyb] at hx; exact hdyn y hx (hLR.dyn y hy)
      · exact hout x hx (hk.owner hax hinj b hbk x hb)
    have hr := Rel.enter (us := us) (done := []) (rs := Lc.PathFrame.scopes fs) (L := []) (LK := L) (σ₁ := a.slots)
      hck hds hj hlab rfl .nil (fun a' m' k' hE => hent a' m m' k' hE) (Suffix.blk hb) hstk hLR hax hKb hfnd hfr hdyn htm
    refine .inr ⟨_, _, hr, .inr ⟨by simpa using Star.refl _, ?_⟩⟩
    have := Lc.mem_cands_scopeCount hm
    dsimp only at this
    omega

/-- A `switch` whose `case` labels do not match `n`: its `default`
label, or after the `switch`. -/
theorem fallback_goal {a : Lc.Act} (hck : a.fn.check = true) (hinj : SlotsInj a.slots) (hds : a.fn.DynScoped)
    {w sg} {e : Expr (.int w sg)} {body : Lc.Stmt} {k env kt st stk stk' m n lb blk lg i T Δ L}
    (hk : KI a.fn.body (lineariseFunc a.fn) a.slots T Δ env k kt)
    (hs : StmtOK a.fn.body (lineariseFunc a.fn) env (.switch e body))
    (hd : (Lc.Stmt.switch e body).dyn (labs a.fn.body) T Δ = some Δ)
    (hLR : LR (lineariseFunc a.fn) a.slots Δ L k.scopes) (hax : AX (lineariseFunc a.fn) a.slots k) (hLn : L.Nodup)
    (hbb : Built (lineariseFunc a.fn) (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2)
    (hev : e.eval (a.ctx us) a.temps = some (.int n)) (hnone : Lc.seek (.case n) body = none)
    (hr : Runs (lineariseFunc a.fn) lb (switchFallback body (mat kt st).1))
    (hblk : (lineariseFunc a.fn).block lb = some blk) (hstk : StackR stk stk') (htm : a.tmps = []) (hi : body.scopeCount + 1 < i) :
    Goal us E i (.stmt (.switch e body) k a stk' m) lg none (.run blk.body blk.term (cact a L) stk m) := by
  obtain ⟨hl, -, -, -⟩ := lineariseFunc_spec hck
  unfold switchFallback at hr
  split at hr
  · rename_i fs t hd'
    have hsel : Lc.selectCase n body = some (fs, t) := by simp [Lc.selectCase, hnone, hd']
    exact case_target_goal hck hinj hds hk hs hd hLR hax hLn hbb hev hsel (Lc.mem_of_seek hd').1 hr hblk hstk htm hi
  · rename_i hd'
    have hsel : Lc.selectCase n body = none := by simp [Lc.selectCase, hnone, hd']
    rcases hr with h | ⟨-, hj⟩
    · have hl' := goto_inj h
      subst hl'
      obtain ⟨s₂, k₂, env₂, T₂, h1, h2, h2', h3⟩ := arrive (us := us) (E := E) hl lg
        (fun hax hknd hsi hblk => goto_bare hck hinj hds stk' m lg hax hknd hsi hblk) hax (hLR.nodup hLn)
        (SI.skip hk) (mat_runs hl hbb.go) hblk
      exact .inr ⟨_, _, Rel.run hck hds h1 (by rw [h2]; exact hLR) (hax.of_base h2') (Suffix.blk hblk) hstk htm,
        .inl (by simpa using plus_cons (lcSilent (.switchSkip hev hsel)) h3)⟩
    · simp [jidx, goto] at hj

/-- **A step of a compare chain** (`Rel.chain`). -/
theorem step_chain {a : Lc.Act} (hck : a.fn.check = true) (hinj : SlotsInj a.slots) (hds : a.fn.DynScoped)
    {w sg} {e : Expr (.int w sg)}
    {body : Lc.Stmt} {k env kt st stk stk' m pre T Δ L} {cs : List (List Lc.PathFrame × Lc.Stmt)}
    (hk : KI a.fn.body (lineariseFunc a.fn) a.slots T Δ env k kt)
    (hs : StmtOK a.fn.body (lineariseFunc a.fn) env (.switch e body))
    (hd : (Lc.Stmt.switch e body).dyn (labs a.fn.body) T Δ = some Δ)
    (hLR : LR (lineariseFunc a.fn) a.slots Δ L k.scopes) (hax : AX (lineariseFunc a.fn) a.slots k) (hLn : L.Nodup)
    (hbb : Built (lineariseFunc a.fn) (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2)
    (hbc : Built (lineariseFunc a.fn) (chain (cs.map (caseEntry e)) (switchFallback body (mat kt st).1)
      (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2).2)
    (hstk : StackR stk stk') (htm : a.tmps = []) (hcc : body.caseCands = pre ++ cs) (hne : cs ≠ [])
    (hpre : ∀ n, e.eval (a.ctx us) a.temps = some (.int n) → ∀ p ∈ pre, (Lc.JumpTo.case n).hits p.2 = false)
    {lg lb c}
    (h : Cfg.Step instrSem (us.map linearise) E lg
      (.run (chain (cs.map (caseEntry e)) (switchFallback body (mat kt st).1)
          (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2).1.1
        (chain (cs.map (caseEntry e)) (switchFallback body (mat kt st).1)
          (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2).1.2
        (cact a L) stk m) lb c) :
    Goal us E (cs.length + body.scopeCount + 2) (.stmt (.switch e body) k a stk' m) lg lb c := by
  obtain ⟨hl, -, -, -⟩ := lineariseFunc_spec hck
  cases cs with
  | nil => exact absurd rfl hne
  | cons p cs' =>
    obtain ⟨fs, t⟩ := p
    have hpc := Lc.mem_caseCands (show (fs, t) ∈ body.caseCands by rw [hcc]; simp)
    have hfits : Lc.caseFits w sg t.caseRange.1 = true ∧ Lc.caseFits w sg t.caseRange.2 = true := by
      have hc := hs.check
      simp only [Lc.Stmt.check, Bool.and_eq_true, List.all_eq_true] at hc
      exact hc.2 (fs, t) (by rw [hcc]; simp)
    generalize hfb : switchFallback body (mat kt st).1 = fb at hbc h
    generalize hst₀ : (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2 = st₀ at hbc h
    generalize hr : chain (cs'.map (caseEntry e)) fb st₀ = r
    have hcode : chain ((fs, t) :: cs' |>.map (caseEntry e)) fb st₀ =
        (([], .branch (caseTest e t.caseRange.1 t.caseRange.2)
          ⟨(mat (enterTail (Lc.PathFrame.scopes fs) (t.labelId.getD 0)) (mat r.1 r.2).2).1, []⟩
          ⟨(mat r.1 r.2).1, []⟩),
          (mat (enterTail (Lc.PathFrame.scopes fs) (t.labelId.getD 0)) (mat r.1 r.2).2).2) := by
      rw [← hr]; rfl
    rw [hcode] at h hbc
    cases h with
    | @branch _ _ _ _ _ _ _ _ v bb blk a'' hv htr htake =>
      rw [ctx_cact] at hv
      obtain ⟨n, hn⟩ := caseTest_some hv
      replace hn : e.eval (a.ctx us) a.temps = some (.int n) := hn
      have hv' : (caseTest e t.caseRange.1 t.caseRange.2).eval (a.ctx us) a.temps = some v := hv
      rw [caseTest_eval hn hfits.1 hfits.2] at hv'
      cases hv'
      have hhit := Lc.hits_case_iff (n := n) hpc.2
      obtain ⟨hblk, vs, hev, -, rfl⟩ := htake
      have hvs : vs = [] := by cases bb <;> simp [Cfg.evalList] at hev <;> exact hev
      subst hvs
      have hc : (cact a L).enter blk [] = cact a L := by simp [Cfg.Act.enter, Cfg.Temps.setAll, cact]
      rw [hc]
      cases hb : (decide (t.caseRange.1 ≤ n) && decide (n ≤ t.caseRange.2))
      · rw [hb] at htr
        simp [C.truth] at htr
        subst htr
        simp only [Bool.false_eq_true, ite_false] at hblk
        have hphit : (Lc.JumpTo.case n).hits t = false := by rw [hhit, hb]
        have hrun : Runs (lineariseFunc a.fn) (mat r.1 r.2).1 r.1 := mat_runs hl hbc.mat
        cases cs' with
        | nil =>
          simp only [List.map_nil, chain] at hr
          subst hr
          have hnone : Lc.seek (.case n) body = none := by
            rw [Lc.seek_case, hcc]
            refine Lc.find?_eq_none_of _ fun y hy => ?_
            rcases List.mem_append.1 hy with hy | hy
            · exact hpre n hn y hy
            · simp at hy; subst hy; exact hphit
          subst hfb hst₀
          exact fallback_goal hck hinj hds hk hs hd hLR hax hLn hbb hn hnone hrun hblk hstk htm (by simp; omega)
        | cons p' cs'' =>
          obtain ⟨c', tl, fl, hsh⟩ := chain_shape (p' :: cs'' |>.map (caseEntry e)) fb st₀ (by simp)
          rw [hr] at hsh
          rcases hrun with h' | ⟨hbk, -⟩
          · rw [hsh] at h'; cases h'
          · have hblk' : (lineariseFunc a.fn).block (mat r.1 r.2).1 = some blk := hblk
            rw [hbk] at hblk'; cases hblk'
            subst hfb hst₀ hr
            have hrel := Rel.chain (us := us) (m := m) (pre := pre ++ [(fs, t)]) (cs := p' :: cs'') hck hds hk hs hd hLR hax hbb
              hbc.mat.mat (Suffix.blk hbk) hstk (by rw [hcc]; simp) (by simp) (fun n' hn' q hq => by
                rcases List.mem_append.1 hq with hq | hq
                · exact hpre n' hn' q hq
                · simp at hq; subst hq
                  rw [hn] at hn'; cases hn'; exact hphit) htm
            exact .inr ⟨_, _, hrel, .inr ⟨by simpa using Star.refl _, by simp⟩⟩
      · rw [hb] at htr
        simp [C.truth] at htr
        subst htr
        simp only [ite_true] at hblk
        have hsome : Lc.seek (.case n) body = some (fs, t) := by
          rw [Lc.seek_case, hcc]
          exact Lc.find?_eq_some_of pre cs' (hpre n hn) (by rw [hhit, hb])
        have hsel : Lc.selectCase n body = some (fs, t) := by simp [Lc.selectCase, hsome]
        subst hfb hst₀
        exact case_target_goal hck hinj hds hk hs hd hLR hax hLn hbb hn hsel hpc.1 (mat_runs hl hbc) hblk hstk htm (by simp; omega)
    | branchUB hno =>
      exact Goal.bad (.switchUB fun n hn => by
        have := hno _ (by rw [ctx_cact]; exact caseTest_eval hn hfits.1 hfits.2)
        simp [C.truth] at this)
    | branchEdgeUB hv htr hev => cases ‹Bool› <;> simp [Cfg.evalList] at hev

/-! ### Running code -/

/-- The code of a `dynExit` around a jump: one `free` of the dynamic
slots and the jump's, then the jump's code. -/
theorem dynExitTail_freeOf (ss F : List SlotId) {is : List Cfg.Inst} {t : Cfg.Term}
    (hi : ∀ xs rest, is ≠ .free xs :: rest) (ht : ∀ v f, ¬ (is = [] ∧ t = .ret v f)) :
    dynExitTail ss (freeOf F ++ is, t) = (.free (ss ++ F) :: is, t) := by
  cases F with
  | nil =>
    simp only [freeOf, List.nil_append, List.append_nil]
    unfold dynExitTail
    split
    · rename_i v first heq; simp only [Prod.mk.injEq] at heq; exact absurd ⟨heq.1, heq.2⟩ (ht v first)
    · rename_i xs rest t' heq; simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (hi xs rest)
    · rename_i heq; simp only [Prod.mk.injEq] at heq; rw [heq.1, heq.2]
  | cons y ys => simp [freeOf, dynExitTail]

theorem allocs_not_free (rs : List (List SlotId)) : ∀ xs rest, allocs rs ≠ .free xs :: rest := by
  intro xs rest h; cases rs <;> simp [allocs] at h

/-- The live list after a `free` of the instances `D₁ ++ X`. -/
theorem lr_exit {F σ Δ' L ks} {D₁ X : List BlockId} (hn : L.Nodup) (hLR : LR F σ Δ' (Cfg.eraseEach L D₁) ks)
    (hX : ∀ b ∈ X, b ∈ ks) : LR F σ Δ' (Cfg.eraseEach L (D₁ ++ X)) (ks.filter (· ∉ X)) := by
  rw [eraseEach_cons_append]
  refine hLR.free ?_ hX
  rw [eraseEach_nodup _ hn]; exact hn.filter _

/-- **A `Cfg` step of running code is matched.** -/
theorem step_run (hok : ∀ U ∈ us, OkD U) : ∀ (n : Nat) {s : Lc.Stmt} {k : Lc.Cont} {a : Lc.Act}
    {stk : List Cfg.Frame} {stk' : List Lc.Frame} {m : Mem} {env : List Ctl} {T : List (List SlotId)}
    {Δ : List SlotId} {L : List BlockId} {t : Tail},
    msize s k < n → a.fn.check = true → a.fn.DynScoped → ActOK m.next (cact a L) →
    LA (.run t.1 t.2 (cact a L) stk m) →
    SI a.fn.body (lineariseFunc a.fn) a.slots T Δ env s k t → LR (lineariseFunc a.fn) a.slots Δ L k.scopes →
    AX (lineariseFunc a.fn) a.slots k → Suffix (lineariseFunc a.fn) t → StackR stk stk' → a.tmps = [] → ∀ {lg l c},
    Cfg.Step instrSem (us.map linearise) E lg (.run t.1 t.2 (cact a L) stk m) l c →
    Goal us E (jidx t + sidx s) (.stmt s k a stk' m) lg l c
  | 0, _, _, _, _, _, _, _, _, _, _, _, hn, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, s, k, a, stk, stk', m, env, T, Δ, L, t, hn, hck, hds, hsv, hla, ⟨kt, st, Δo, hk, hs, hb, ht, hd⟩, hLR, hax,
      hsuf, hstk, htm, lg, l, c, hstep => by
    obtain ⟨hl, -, -, -⟩ := lineariseFunc_spec hck
    have hinj : SlotsInj a.slots := hsv.2
    have hbnd : ∀ x b, a.slots x = some b → b < m.next := hsv.1
    have hLA := LA.act hla
    have hknd := hLR.nodup hLA.1
    subst ht
    -- Code that returns (a `return`, a `dynExit` around one, the end of the body).
    by_cases hret : ∃ r f, (go s env kt st).1 = ([], .ret r f)
    · obtain ⟨r, f, hrf⟩ := hret
      have hsi : SI a.fn.body (lineariseFunc a.fn) a.slots T Δ env s k ([], .ret r f) :=
        ⟨kt, st, Δo, hk, hs, hb, hrf.symm, hd⟩
      rw [hrf] at hstep
      have hX := ret_ok (us := us) (E := E) (stk' := stk') (lg := lg) hck hsi hLR hLA
      exact step_ret hX.1 hX.2 hstk htm hstep
    cases s with
    | skip =>
      simp only [Lc.Stmt.dyn, Option.some.injEq] at hd; subst hd
      cases hk with
      | top => exact absurd ⟨_, _, rfl⟩ hret
      | seq hk' hs' hd' hb' =>
        exact Goal.pre .skipSeq (step_run hok n (by simp only [msize, csize, csize.ssize] at hn ⊢; omega) hck hds hsv
          hla ⟨_, _, _, hk', hs', hb', rfl, hd'⟩ hLR hax hsuf hstk htm hstep)
      | block hk' hr => exact step_jump hck hinj hds (SI.skip (.block hk' hr)) hLR hax hknd hstk htm hstep
      | loop hk' hr hs' hd' hb' hh =>
        exact step_jump hck hinj hds (SI.skip (.loop hk' hr hs' hd' hb' hh)) hLR hax hknd hstk htm hstep
      | jump hk' hb' hj => exact step_jump hck hinj hds (SI.skip (.jump hk' hb' hj)) hLR hax hknd hstk htm hstep
      | @scope T Δ env₀ k₀ kt₀ ss bs hk' hm _ _ _ =>
        cases hstep with
        | free =>
          have hi : (cact a L).instances ss = bs :=
            instances_eq hm fun b hb => hLR.sub b (List.mem_append_left _ hb)
          simp only [hi]
          have hLR' := hLR.free hLA.1 (X := bs) fun b hb => List.mem_append_left _ hb
          rw [show (Lc.Cont.scope bs k₀).scopes = bs ++ k₀.scopes from rfl, filter_append_not hknd] at hLR'
          obtain ⟨ys, xs, hb0, -⟩ := hk'.base
          exact Goal.step (Rel.run (t := kt₀) (L := Cfg.eraseEach L bs) hck hds (SI.skip hk') hLR'
            (hax.of_base (base_scope hb0).symm) hsuf.tail hstk htm) .skipScope
    | seq s₁ s₂ =>
      have ⟨hs₁, hs₂⟩ := hs.seq
      obtain ⟨Δ₁, hd₁, hd₂⟩ := dyn_seq hd
      have hb₁ : Built (lineariseFunc a.fn) (go s₁ env (go s₂ env kt st).1 (go s₂ env kt st).2).2 := hb
      exact Goal.pre .seq (step_run hok n (by simp only [msize, csize, csize.ssize] at hn ⊢; omega) hck hds hsv hla
        ⟨_, _, _, .seq hk hs₂ hd₂ hb₁.go, hs₁, hb, rfl, hd₁⟩ hLR hax hsuf hstk htm hstep)
    | block body =>
      obtain ⟨hdb, rfl⟩ := dyn_block hd
      have hb₁ : Built (lineariseFunc a.fn)
          (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2 := hb
      exact Goal.pre .block (step_run hok n (by simp only [msize, csize, csize.ssize] at hn ⊢; omega) hck hds hsv hla
        ⟨_, _, _, .block hk (mat_runs hl hb₁.go), hs.block _, hb, rfl, hdb⟩ hLR hax hsuf hstk htm hstep)
    | loop body => exact step_jump hck hinj hds ⟨kt, st, Δo, hk, hs, hb, rfl, hd⟩ hLR hax hknd hstk htm hstep
    | instr i =>
      simp only [Lc.Stmt.dyn, Option.some.injEq] at hd; subst hd
      cases hstep with
      | @op _ _ _ _ _ _ ρ' m' hc _ hx =>
        rw [ctx_cact] at hx
        exact Goal.step (Rel.run (a := { a with temps := ρ' }) (t := kt) (L := L) hck hds (SI.skip hk) hLR hax
          hsuf.tail hstk htm) (.instr hx)
      | opUB hc hv hno hna hnf =>
        refine Goal.bad (.instrUB hc hv (fun ⟨ρ', m', h⟩ => hno ⟨ρ', m', ?_⟩)
          (fun ⟨ev, ρ', m', h⟩ => hna ⟨ev, ρ', m', h.atomVolEv, ?_⟩) fun h => hnf ?_)
        · show InstrStep _ _ _ _ _ _; rw [ctx_cact]; exact h
        · show AtomVolInstrStep _ _ _ _ _ _ _; rw [ctx_cact]; exact h
        · change Cfg.ExposeFails (instrSem.eval _ _) _ _; rw [ctx_cact]; exact h
      | vaArgPlacedUB hva hrm hno =>
        refine Goal.bad (.vaArgPlacedUB hva hrm fun ⟨ρ', m', h⟩ => hno ⟨ρ', m', ?_⟩)
        show InstrStep _ _ _ _ _ _; rw [ctx_cact]; exact h
      | exposeRefused hf =>
        change Cfg.ExposeFails (instrSem.eval _ _) _ _ at hf; rw [ctx_cact] at hf
        exact Goal.step .refused (.exposeRefused hf)
      | @vol _ _ _ _ _ _ ev ρ' m' _ _ hx =>
        rw [ctx_cact] at hx
        exact Goal.step (Rel.run (a := { a with temps := ρ' }) (t := kt) (L := L) hck hds (SI.skip hk) hLR hax
          hsuf.tail (recordEv_rel hstk) htm) (.vol hx)
      | @atomVol _ _ _ _ _ _ ev ρ' m' _ _ hx =>
        rw [ctx_cact] at hx
        exact Goal.step (Rel.run (a := { a with temps := ρ' }) (t := kt) (L := L) hck hds (SI.skip hk) hLR hax
          hsuf.tail (recordEv_rel hstk) htm) (.atomVol hx)
      | volUB hv hno =>
        refine Goal.bad (.volUB hv fun ⟨ev, ρ', m', h⟩ => hno ⟨ev, ρ', m', h.volEv, ?_⟩)
        show VolInstrStep _ _ _ _ _ _ _; rw [ctx_cact]; exact h
      | call hcs =>
        obtain ⟨i', s', hr, hlc⟩ := callStep_cfg hok hck hds hk hLR hax hsuf.tail hstk htm hcs
        exact Goal.step hr (.call hlc)
      | callUB hno =>
        exact Goal.bad (.callUB rfl fun ⟨l', s', h⟩ => hno (by
          obtain ⟨c', hc'⟩ := callStep_lc (stk := stk) (body := kt.1) (term := kt.2) (L := L) (fun U hU => (hok U hU).1) h
          exact ⟨l', c', hc'⟩))
    | ite c sa sb =>
      have hsab := hs.ite
      obtain ⟨hda, hdb, rfl⟩ := dyn_ite hd
      have hbtb : Built (lineariseFunc a.fn) (go sb env ([], goto (mat kt st).1)
          (mat (go sa env ([], goto (mat kt st).1) (mat kt st).2).1 (go sa env ([], goto (mat kt st).1) (mat kt st).2).2).2).2 :=
        Built.mat hb
      have hbla := hbtb.go
      have hbta := hbla.mat
      have hbl0 := hbta.go
      have hk0 := hk.of_runs (mat_runs hl hbl0)
      have hra := mat_runs hl hbla
      have hrb := mat_runs hl hb
      cases hstep with
      | @branch _ _ _ _ _ _ _ _ v bb blk a'' hv htr htake =>
        rw [ctx_cact] at hv
        obtain ⟨hblk, vs, hev, -, rfl⟩ := htake
        have hvs : vs = [] := by cases bb <;> simp [Cfg.evalList] at hev <;> exact hev
        subst hvs
        have hc : (cact a L).enter blk [] = cact a L := by simp [Cfg.Act.enter, Cfg.Temps.setAll, cact]
        rw [hc]
        have hlc : Lc.Step us E lg (.stmt (.ite c sa sb) k a stk' m) none (.stmt (if bb then sa else sb) k a stk' m) :=
          .ite hv htr
        cases bb with
        | true =>
          obtain ⟨s₂, k₂, env₂, T₂, h1, h2, h2', h3⟩ := arrive (us := us) (E := E) (stk' := stk') (m := m) hl lg
            (fun hax hknd hsi hblk => goto_bare hck hinj hds stk' m lg hax hknd hsi hblk) hax hknd
            ⟨_, _, _, hk0, hsab.1, hbta, rfl, hda⟩ hra hblk
          exact .inr ⟨_, _, Rel.run hck hds h1 (by rw [h2]; exact hLR) (hax.of_base h2') (Suffix.blk hblk) hstk htm,
            .inl (by simpa using plus_cons (lcSilent hlc) h3)⟩
        | false =>
          obtain ⟨s₂, k₂, env₂, T₂, h1, h2, h2', h3⟩ := arrive (us := us) (E := E) (stk' := stk') (m := m) hl lg
            (fun hax hknd hsi hblk => goto_bare hck hinj hds stk' m lg hax hknd hsi hblk) hax hknd
            ⟨_, _, _, hk0, hsab.2, hbtb, rfl, hdb⟩ hrb hblk
          exact .inr ⟨_, _, Rel.run hck hds h1 (by rw [h2]; exact hLR) (hax.of_base h2') (Suffix.blk hblk) hstk htm,
            .inl (by simpa using plus_cons (lcSilent hlc) h3)⟩
      | branchUB hno =>
        exact Goal.bad (.iteUB fun v h => hno v (by rw [ctx_cact]; exact h))
      | branchEdgeUB hv htr hev => cases ‹Bool› <;> simp [Cfg.evalList] at hev
    | exit n' =>
      obtain ⟨hT, hΔo⟩ := dyn_exit hd
      subst Δo
      obtain ⟨SS, X, k', env', kt', l', T', Δ', h1, h2, h3, h4, h5, h6, h7⟩ := exit_spec hk hs.exit []
      rw [hT] at h6; cases h6
      have ht : (go (.exit n') env kt st).1 = (freeOf SS, goto l') := by show exitTail env n' [] = _; simpa using h2
      have hsc := Lc.Cont.scopes_exitOut h1
      by_cases hSS : SS = []
      · subst hSS
        have ht' : (go (.exit n') env kt st).1 = ([], goto l') := ht
        have hsi : SI a.fn.body (lineariseFunc a.fn) a.slots T Δ env (.exit n') k ([], goto l') :=
          ⟨kt, st, Δ, hk, hs, hb, ht'.symm, hd⟩
        rw [ht'] at hstep ⊢
        exact step_jump hck hinj hds hsi hLR hax hknd hstk htm hstep
      · rw [freeOf_cons hSS] at ht
        rw [ht] at hstep hsuf ⊢
        cases hstep with
        | free =>
          have hXk : ∀ b ∈ X, b ∈ k.scopes := fun b hb => by rw [hsc]; exact List.mem_append_left _ hb
          have hi : (cact a L).instances SS = X := instances_eq h3 fun b hb => hLR.sub b (hXk b hb)
          simp only [hi]
          have hLR' := hLR.free hLA.1 hXk
          rw [hsc, filter_append_not (hsc ▸ hknd)] at hLR'
          exact Goal.step (Rel.run (t := ([], goto l')) (L := Cfg.eraseEach L X) hck hds (SI.skip (h4.of_runs h5))
            hLR' (hax.of_base h7) hsuf.tail hstk htm) (.exit h1)
    | scope ss body =>
      obtain ⟨hnd, hdisj, hsb⟩ := hs.scope
      obtain ⟨hdb, hΔo⟩ := dyn_scope hd
      subst Δo
      have hnd' : ∀ x ∈ ss, x ∉ (lineariseFunc a.fn).dyns.map (·.id) := fun x hx =>
        hs.nodyn x (by simp [Lc.Stmt.binders, hx])
      cases hstep with
      | @alloc _ _ _ _ _ _ σ' m' bs hA =>
        have hA' := allocSlots_iff.1 hA
        obtain ⟨hm, hout⟩ := allocSlots_slots hA' hnd
        obtain ⟨-, hfresh⟩ := allocSlots_fresh hA
        have hk' := KI.scope (hk.slots (fun x hx => hout x fun h => hdisj x h hx)
          (fun x hx => hout x fun h => hs.par x (by simp [Lc.Stmt.binders, h]) hx)) hm hnd (fun x hx hx' => by
            rcases List.mem_append.1 hx' with h | h
            · exact hdisj x hx h
            · exact hs.par x (by simp [Lc.Stmt.binders, hx]) h) hnd'
        have hfL : ∀ b ∈ bs, b ∉ L := fun b hb hbL =>
          Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hLA.2 b hbL).1 (hfresh.2 b hb).1)
        have hLR' : LR (lineariseFunc a.fn) σ' Δ (bs ++ L) (Lc.Cont.scope bs k).scopes :=
          hLR.alloc hfL fun y hy => hout y fun h => hnd' y h (hLR.dyn y hy)
        obtain ⟨ys, xs, hb0, -⟩ := hk.base
        have hax' : AX (lineariseFunc a.fn) σ' (.scope bs k) := by
          intro y b hy hbb
          rw [base_scope hb0] at hbb
          by_cases hys : y ∈ ss
          · have : σ' y ∈ bs.map some := hm ▸ List.mem_map_of_mem hys
            rw [hy] at this
            exact absurd (hLR.sub b (base_sub k b hbb)) (hfL b (by simpa using this))
          · rw [hout y hys] at hy; exact hax y b hy hbb
        exact Goal.step (Rel.run (a := { a with slots := σ' }) (k := .scope bs k) (L := bs ++ L) hck hds
          ⟨_, st, _, hk', hsb, hb, rfl, hdb⟩ hLR' hax' hsuf.tail hstk htm) (.scope hA')
      | allocUB hd hno =>
        exact Goal.bad (.scopeUB hd fun ⟨σ', m', bs, h⟩ => hno ⟨σ', m', bs, allocSlots_iff.2 h⟩)
    | ret r => exact absurd ⟨_, _, rfl⟩ hret
    | callMem | endFull => exact absurd hs.check (by simp [Lc.Stmt.check])
    | trap =>
      have ht : (go .trap env kt st).1 = ([], .trap) := rfl
      rw [ht] at hstep
      cases hstep
      exact Goal.step .trapped .trap
    | dynAlloc s' n' dims' =>
      obtain ⟨hsΔ, rfl⟩ := dyn_dynAlloc hd
      cases hstep with
      | @dynAlloc _ _ _ _ _ _ _ _ sz d ds t h1 h2 h3 h4 h5 =>
        rw [ctx_cact] at h1 h3
        have hsd : s' ∈ (lineariseFunc a.fn).dyns.map (·.id) := mem_of_dynDecl h2
        have hnL : (allocDyn m sz (.object true) (a.fn.tables.declTy a.unit t)).2 ∉ L := fun h' => Nat.lt_irrefl _ (hLA.2 _ h').1
        have hLR' := hLR.push hsΔ hsd hnL
        have hne : ∀ x, x ≠ s' → a.slots.bind s' (allocDyn m sz (.object true) (a.fn.tables.declTy a.unit t)).2 x = a.slots x :=
          fun x hx => by simp [Slots.bind, hx]
        have hk' := hk.slots (σ' := a.slots.bind s' (allocDyn m sz (.object true) (a.fn.tables.declTy a.unit t)).2)
          (fun x hx => hne x fun e => hk.nodyn x hx (e ▸ hsd))
          (fun x hx => hne x fun e => params_not_dyn hck x hx (e ▸ hsd))
        have hax' : AX (lineariseFunc a.fn) (a.slots.bind s' (allocDyn m sz (.object true) (a.fn.tables.declTy a.unit t)).2) k := by
          intro y b hy hbb
          by_cases hys : y = s'
          · subst hys
            simp only [Slots.bind, ite_true, Option.some.injEq] at hy
            exact absurd (hLR.sub b (base_sub k b hbb)) (hy ▸ hnL)
          · rw [hne y hys] at hy; exact hax y b hy hbb
        exact Goal.step (Rel.run (a := { a with slots := a.slots.bind s' (allocDyn m sz (.object true) (a.fn.tables.declTy a.unit t)).2 })
          (t := kt) (L := (allocDyn m sz (.object true) (a.fn.tables.declTy a.unit t)).2 :: L) hck hds (SI.skip hk') hLR' hax' hsuf.tail hstk htm)
          (.dynAlloc h1 h2 h3 h4 h5)
      | dynAllocUB hd' hno =>
        exact Goal.bad (.dynAllocUB hd' fun ⟨sz, ds, t, h1, h2, h3, h4⟩ =>
          hno ⟨sz, ds, t, by rw [ctx_cact]; exact h1, by rw [ctx_cact]; exact h2, h3, h4⟩)
    | dynFree ss =>
      obtain ⟨⟨u, rfl⟩, rfl⟩ := dyn_dynFree hd
      rw [List.drop_left] at hk
      cases hstep with
      | free =>
        obtain ⟨D₁, hmM, hmap, hDL, -, hLR'⟩ := hLR.pop hLA.1
        have hi : (cact a L).instances ss = D₁ := instances_eq hmap hDL
        simp only [hi]
        exact Goal.step (Rel.run (t := kt) (L := Cfg.eraseEach L D₁) hck hds (SI.skip hk) hLR' hax hsuf.tail hstk htm)
          (.dynFree hmM)
    | alloca x n' =>
      obtain ⟨rfl, rfl⟩ := dyn_alloca hd
      have hL := hLR.of_nil; subst hL
      obtain ⟨ys, xs, hkb, -⟩ := hk.base
      cases hstep with
      | @alloca _ _ _ _ _ _ _ sz h1 h2 =>
        rw [ctx_cact] at h1
        obtain ⟨hsc', hb'⟩ := hk.addBase_scopes (allocDyn m sz (.object true)).2 hkb
        have hLR' : LR (lineariseFunc a.fn) a.slots [] (k.scopes ++ [(allocDyn m sz (.object true)).2])
            (k.addBase (allocDyn m sz (.object true)).2).scopes := by rw [hsc']; exact LR.nil
        have hax' : AX (lineariseFunc a.fn) a.slots (k.addBase (allocDyn m sz (.object true)).2) := by
          intro y b hy hbb
          rw [hb'] at hbb
          simp only [Lc.Cont.scopes, List.append_nil, List.mem_append, List.mem_singleton] at hbb
          rcases hbb with hbb | rfl
          · exact hax y b hy (by rw [hkb]; simpa [Lc.Cont.scopes] using hbb)
          · exact absurd (hbnd y _ hy) (Nat.lt_irrefl _)
        exact Goal.step (Rel.run (a := { a with temps := a.temps.set ⟨_, x⟩ (.ptr (.blk (allocDyn m sz (.object true)).2 0 .whole)) })
          (k := k.addBase (allocDyn m sz (.object true)).2) (t := kt)
          (L := k.scopes ++ [(allocDyn m sz (.object true)).2]) hck hds
          (SI.skip (hk.addBase _)) hLR' hax' hsuf.tail hstk htm) (.alloca h1 h2)
      | allocaUB hno =>
        exact Goal.bad (.allocaUB fun ⟨sz, h1, h2⟩ => hno ⟨sz, by rw [ctx_cact]; exact h1, h2⟩)
    | dynExit ss j =>
      obtain ⟨⟨u, hu⟩, hjs, hΔo⟩ := dyn_dynExit hd
      subst Δo
      subst hu
      rw [List.drop_left] at hjs
      obtain ⟨hsj, hjmp⟩ := hs.dynExit
      have hdynΔ := hLR.dyn
      obtain ⟨D₁, hmM, hmap, hDL, hDk, hLRu⟩ := hLR.pop hLA.1
      have hs1 : Lc.Step us E lg (.stmt (.dynExit ss j) k a stk' m) none (.stmt j (.scope D₁ k) a stk' m) :=
        .dynExit hmM fun b hb => (hLA.2 b (hDL b hb)).2.isLiveObject
      cases j with
      | ret r => exact absurd ⟨r, ss ++ [], rfl⟩ hret
      | exit n' =>
        obtain ⟨SS, X, k', env', kt', l', T', Δ', h1, h2, h3, h4, h5, h6, h7⟩ := exit_spec hk hsj.exit []
        simp only [Lc.Stmt.jumpStack] at hjs
        rw [hjs] at h6; cases h6
        have hsc := Lc.Cont.scopes_exitOut h1
        have ht : (go (.dynExit ss (.exit n')) env kt st).1 = (.free (ss ++ SS) :: [], goto l') := by
          show dynExitTail ss (exitTail env n' []) = _
          rw [show exitTail env n' [] = (freeOf SS ++ [], goto l') by simpa using h2]
          exact dynExitTail_freeOf ss SS (fun _ _ h => by cases h) (fun _ _ h => by simp [goto] at h)
        rw [ht] at hstep hsuf ⊢
        cases hstep with
        | free =>
          have hXk : ∀ b ∈ X, b ∈ k.scopes := fun b hb => by rw [hsc]; exact List.mem_append_left _ hb
          have hi : (cact a L).instances (ss ++ SS) = D₁ ++ X :=
            instances_eq (by show (ss ++ SS).map a.slots = _; rw [List.map_append, hmap, h3, List.map_append])
              fun b hb => by
              rcases List.mem_append.1 hb with hb | hb
              · exact hDL b hb
              · exact hLR.sub b (hXk b hb)
          simp only [hi]
          have hLR' := lr_exit hLA.1 hLRu hXk
          rw [hsc, filter_append_not (hsc ▸ hknd)] at hLR'
          have hex : (Lc.Cont.scope D₁ k).exitOut n' = some (D₁ ++ X, k') := by simp [Lc.Cont.exitOut, h1]
          have hr := Rel.run (us := us) (t := ([], goto l')) (L := Cfg.eraseEach L (D₁ ++ X)) (stk := stk)
            (m := m.freeAll (D₁ ++ X)) hck hds (SI.skip (h4.of_runs h5)) hLR' (hax.of_base h7) hsuf.tail hstk htm
          exact .inr ⟨_, _, hr, .inl (by
            simpa using plus_cons (lcSilent hs1) (Star.single (l := none) (lcSilent (.exit hex))))⟩
      | goto l' path =>
        simp only [Lc.Stmt.jumpStack, Option.some.injEq] at hjs
        obtain ⟨fs₀, t, K, rest, hseek, hkp, hkp', hkpE, hKb, hKk, hlab, hrest, hrnd, hrK, hrdyn, hent, hinst,
          herase, hiff⟩ := goto_spec hck hinj hds hk hsj hax hknd
        have ht : (go (.dynExit ss (.goto l' path)) env kt st).1 =
            (.free (ss ++ (scopeSlots env).filter (· ∉ Lc.keptSlots (scopeSlots env) path)) ::
              allocs (Lc.PathFrame.scopes rest), goto l') := by
          show dynExitTail ss (go (.goto l' path) env kt st).1 = _
          rw [hrest]
          exact dynExitTail_freeOf ss _ (allocs_not_free _) (fun _ _ h => by simp [goto] at h)
        rw [ht] at hstep hsuf
        generalize hXk : k.scopes.filter (· ∉ K.scopes) = Xk at hinst herase
        have hXks : ∀ b ∈ Xk, b ∈ k.scopes := fun b hb => by rw [← hXk] at hb; exact (List.mem_filter.1 hb).1
        cases hstep with
        | free =>
          have hi : (cact a L).instances (ss ++ (scopeSlots env).filter (· ∉ Lc.keptSlots (scopeSlots env) path)) =
              D₁ ++ Xk :=
            instances_filterMap (by show List.filterMap a.slots _ = _; rw [List.filterMap_append, filterMap_of_map hmap, hinst])
              fun b hb => by
              rcases List.mem_append.1 hb with hb | hb
              · exact hDL b hb
              · exact hLR.sub b (hXks b hb)
          simp only [hi]
          have hLRK : LR (lineariseFunc a.fn) a.slots u (Cfg.eraseEach L (D₁ ++ Xk)) K.scopes := by
            have := lr_exit hLA.1 hLRu hXks
            rwa [← eraseEach_nodup _ hknd, herase] at this
          have hD₁dyn : ∀ b ∈ D₁, ∀ x, a.slots x = some b → x ∈ (lineariseFunc a.fn).dyns.map (·.id) := by
            intro b hb x hx
            have : some b ∈ ss.map a.slots := by rw [hmap]; exact List.mem_map_of_mem hb
            obtain ⟨y, hy, hyb⟩ := List.mem_map.1 this
            rw [hinj x y b hx hyb]; exact hdynΔ y (List.mem_append_left _ hy)
          obtain ⟨ys, xs, hkb, -⟩ := hk.base
          have hkpD : Lc.keptPart a (Lc.Cont.scope D₁ k).scopes fs₀ (Lc.Cont.scope D₁ k).base = (K, rest) := by
            rw [base_scope hkb]; exact hkpE D₁ hD₁dyn
          have hfree : (Lc.Cont.scope D₁ k).scopes.filter (· ∉ K.scopes) = D₁ ++ Xk := by
            show (D₁ ++ k.scopes).filter _ = _
            rw [List.filter_append, hXk]
            congr 1
            exact List.filter_eq_self.2 fun b hb => by simpa using fun h' => hDk b hb (hKk b h')
          have hKb' : ∃ ys, K.base = .scope ys .stop := ⟨_, hKb.trans hkb⟩
          have hfr : ∀ x ∈ (Lc.PathFrame.scopes rest).flatten, ∀ b, a.slots x = some b →
              b ∉ [] ++ Cfg.eraseEach L (D₁ ++ Xk) := by
            intro x hx b hb hbL
            rcases hLRK.mem b hbL with ⟨y, hy, hyb⟩ | hbK
            · rw [hinj x y b hb hyb] at hx; exact hrdyn y hx (hLRK.dyn y hy)
            · exact hrK x hx b hb hbK
          have hentu : ∀ a' m₀ m' k', Lc.Enter a m₀ rest K a' m' k' →
              ∃ env' T', SI a.fn.body (lineariseFunc a.fn) a'.slots T' u env' t k' ([], goto l') :=
            fun a' m₀ m' k' hE => by
              obtain ⟨env', T', h⟩ := hent a' m₀ m' k' hE
              exact ⟨env', T', hjs ▸ h⟩
          by_cases hleave : ∃ b ∈ (Lc.Cont.scope D₁ k).scopes, b ∉ K.scopes
          · have hs2 : Lc.Step us E lg (.stmt (.goto l' path) (.scope D₁ k) a stk' m) none
                (.stmt (.goto l' path) K a stk' (m.freeAll (D₁ ++ Xk))) := by
              rw [← hfree]; exact .gotoLeave hseek hkpD hleave
            have hr := Rel.enter (us := us) (done := []) (L := []) (LK := Cfg.eraseEach L (D₁ ++ Xk))
              (σ₁ := a.slots) (rs := Lc.PathFrame.scopes rest) (m := m.freeAll (D₁ ++ Xk)) hck hds
              (.inl ⟨l', path, fs₀, rfl, hseek, hkp', fun b hb => hb⟩) hlab rfl .nil
              (fun a' m' k' hE => hentu a' _ m' k' hE) hsuf.tail hstk hLRK (hax.of_base hKb) hKb' hrnd hfr hrdyn htm
            exact .inr ⟨_, _, hr, .inl (by
              simpa using plus_cons (lcSilent hs1) (Star.single (l := none) (lcSilent hs2)))⟩
          · have hall : ∀ b ∈ (Lc.Cont.scope D₁ k).scopes, b ∈ K.scopes := fun b hb =>
              Classical.byContradiction fun h' => hleave ⟨b, hb, h'⟩
            have hnil : D₁ ++ Xk = [] := by
              rw [← hfree]; exact List.filter_eq_nil_iff.2 fun b hb => by simpa using hall b hb
            rw [hnil]
            have hLRK' := hLRK; rw [hnil] at hLRK' hfr
            have hr := Rel.enter (us := us) (done := []) (L := []) (LK := Cfg.eraseEach L [])
              (σ₁ := a.slots) (rs := Lc.PathFrame.scopes rest) (m := m) (k := .scope D₁ k) hck hds
              (.inl ⟨l', path, fs₀, rfl, hseek, hkpD, hall⟩) hlab rfl .nil
              (fun a' m' k' hE => hentu a' _ m' k' hE) hsuf.tail hstk hLRK' (hax.of_base hKb) hKb' hrnd hfr hrdyn htm
            exact .inr ⟨_, _, hr, .inl (by simpa using plus_one (l := none) (lcSilent hs1))⟩
      | _ => simp [Lc.Stmt.isJump] at hjmp
    | label l' b =>
      have ht : (go (.label l' b) env kt st).1 = ([], goto l') := rfl
      rw [ht] at hstep
      exact Goal.mono (Nat.le_refl _) (step_jump hck hinj hds ⟨kt, st, Δo, hk, hs, hb, ht.symm, hd⟩ hLR hax hknd hstk htm hstep)
    | case l' lo hi b =>
      have ht : (go (.case l' lo hi b) env kt st).1 = ([], goto l') := rfl
      rw [ht] at hstep
      exact Goal.mono (Nat.le_refl _) (step_jump hck hinj hds ⟨kt, st, Δo, hk, hs, hb, ht.symm, hd⟩ hLR hax hknd hstk htm hstep)
    | dflt l' b =>
      have ht : (go (.dflt l' b) env kt st).1 = ([], goto l') := rfl
      rw [ht] at hstep
      exact Goal.mono (Nat.le_refl _) (step_jump hck hinj hds ⟨kt, st, Δo, hk, hs, hb, ht.symm, hd⟩ hLR hax hknd hstk htm hstep)
    | goto l' path =>
      obtain ⟨hΛ, hΔo⟩ := dyn_goto hd
      subst Δo
      obtain ⟨fs₀, t, K, rest, hseek, hkp, hkp', -, hKb, hKk, hlab, hrest, hrnd, hrK, hrdyn, hent, hinst, herase, hiff⟩ :=
        goto_spec hck hinj hds hk hs hax hknd
      have hcode : (go (.goto l' path) env kt st).1 =
          (freeOf ((scopeSlots env).filter (· ∉ Lc.keptSlots (scopeSlots env) path)) ++
            allocs (Lc.PathFrame.scopes rest), goto l') := by rw [hrest]; rfl
      have hbound : (Lc.PathFrame.scopes rest).length + 1 ≤
          jidx (go (.goto l' path) env kt st).1 + sidx (.goto l' path) := by
        rw [hrest, List.length_drop]; simp only [sidx]; omega
      obtain ⟨ys, xs, hkb, -⟩ := hk.base
      have hKb' : ∃ ys, K.base = .scope ys .stop := ⟨_, hKb.trans hkb⟩
      have hentu : ∀ a' m₀ m' k', Lc.Enter a m₀ rest K a' m' k' →
          ∃ env' T', SI a.fn.body (lineariseFunc a.fn) a'.slots T' Δ env' t k' ([], goto l') :=
        fun a' m₀ m' k' hE => by
          obtain ⟨env', T', h⟩ := hent a' m₀ m' k' hE
          exact ⟨env', T', hΛ ▸ h⟩
      rw [hcode] at hstep hsuf hla
      generalize hXk : k.scopes.filter (· ∉ K.scopes) = Xk at hinst herase
      have hXks : ∀ b ∈ Xk, b ∈ k.scopes := fun b hb => by rw [← hXk] at hb; exact (List.mem_filter.1 hb).1
      have hLRK : LR (lineariseFunc a.fn) a.slots Δ (Cfg.eraseEach L Xk) K.scopes := by
        have := hLR.free hLA.1 hXks
        rwa [← eraseEach_nodup _ hknd, herase] at this
      have hfr : ∀ x ∈ (Lc.PathFrame.scopes rest).flatten, ∀ b, a.slots x = some b →
          b ∉ [] ++ Cfg.eraseEach L Xk := by
        intro x hx b hb hbL
        rcases hLRK.mem b hbL with ⟨y, hy, hyb⟩ | hbK
        · rw [hinj x y b hb hyb] at hx; exact hrdyn y hx (hLRK.dyn y hy)
        · exact hrK x hx b hb hbK
      by_cases hF : (scopeSlots env).filter (· ∉ Lc.keptSlots (scopeSlots env) path) = []
      · have hall := hiff.1 hF
        have hX0 : Xk = [] := by
          rw [← hXk]; exact List.filter_eq_nil_iff.2 fun b hb => by simpa using hall b hb
        rw [hX0] at hLRK hfr
        rw [hF] at hstep hsuf hla
        exact Goal.mono hbound (step_enter (us := us) (E := E) (done := []) (L := []) (σ₁ := a.slots) hck hds
          (.inl ⟨l', path, fs₀, rfl, hseek, hkp, hall⟩) hlab rfl .nil (fun a' m' k' hE => hentu a' m m' k' hE)
          hsuf hstk hLRK (hax.of_base hKb) hKb' hrnd hfr hrdyn htm hla hsv hstep)
      · rw [freeOf_cons hF] at hstep hsuf
        cases hstep with
        | free =>
          have hi : (cact a L).instances ((scopeSlots env).filter (· ∉ Lc.keptSlots (scopeSlots env) path)) = Xk :=
            instances_filterMap hinst fun b hb => hLR.sub b (hXks b hb)
          simp only [hi]
          have hleave : ∃ b ∈ k.scopes, b ∉ K.scopes := Classical.byContradiction fun hn =>
            hF (hiff.2 fun b hb => Classical.byContradiction fun hb' => hn ⟨b, hb, hb'⟩)
          have hr := Rel.enter (us := us) (done := []) (L := []) (LK := Cfg.eraseEach L Xk) (σ₁ := a.slots)
            (rs := Lc.PathFrame.scopes rest) (m := m.freeAll Xk) hck hds
            (.inl ⟨l', path, fs₀, rfl, hseek, hkp', fun b hb => hb⟩) hlab rfl .nil
            (fun a' m' k' hE => hentu a' _ m' k' hE) hsuf.tail hstk hLRK (hax.of_base hKb) hKb' hrnd hfr hrdyn htm
          refine Goal.step hr ?_
          rw [← hXk]; exact .gotoLeave hseek hkp hleave
    | switch e body =>
      obtain ⟨-, -, rfl⟩ := dyn_switch hd
      have hbb : Built (lineariseFunc a.fn)
          (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2 := Built.chain hb
      cases hcc : body.caseCands with
      | nil =>
        have hcode : go (.switch e body) env kt st = chain [(.cmp .eq e e, switchFallback body (mat kt st).1)]
            (switchFallback body (mat kt st).1)
            (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2 := by
          simp only [go, switchTests, hcc]
        have hbound : body.scopeCount + 1 < jidx (go (.switch e body) env kt st).1 + sidx (.switch e body) := by
          simp only [sidx]; omega
        rw [hcode] at hstep hb
        generalize hfb : switchFallback body (mat kt st).1 = fb at hstep hb
        generalize hst₀ : (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2 = st₀
          at hstep hb
        have hc2 : chain [(Expr.cmp .eq e e, fb)] fb st₀ = (([], .branch (.cmp .eq e e)
            ⟨(mat fb (mat fb st₀).2).1, []⟩ ⟨(mat fb st₀).1, []⟩), (mat fb (mat fb st₀).2).2) := rfl
        rw [hc2] at hstep hb
        cases hstep with
        | @branch _ _ _ _ _ _ _ _ v bb blk a'' hv htr htake =>
          rw [ctx_cact] at hv
          obtain ⟨n', hn'⟩ := cmpSelf_some hv
          obtain ⟨hblk, vs, hev, -, rfl⟩ := htake
          have hvs : vs = [] := by cases bb <;> simp [Cfg.evalList] at hev <;> exact hev
          subst hvs
          have hc : (cact a L).enter blk [] = cact a L := by
            simp [Cfg.Act.enter, Cfg.Temps.setAll, cact]
          rw [hc]
          have hnone : Lc.seek (.case n') body = none := by rw [Lc.seek_case, hcc]; rfl
          replace hn' : e.eval (a.ctx us) a.temps = some (.int n') := hn'
          cases bb
          · simp only [Bool.false_eq_true, ite_false] at hblk
            have hrun := mat_runs hl hb.mat
            subst hfb hst₀
            exact fallback_goal hck hinj hds hk hs hd hLR hax hLA.1 hbb hn' hnone hrun hblk hstk htm hbound
          · simp only [ite_true] at hblk
            have hrun := mat_runs hl hb
            subst hfb hst₀
            exact fallback_goal hck hinj hds hk hs hd hLR hax hLA.1 hbb hn' hnone hrun hblk hstk htm hbound
        | branchUB hno =>
          exact Goal.bad (.switchUB fun n hn => by
            have := hno _ (by rw [ctx_cact]; exact cmpSelf_eval hn)
            simp [C.truth] at this)
        | branchEdgeUB hv htr hev => cases ‹Bool› <;> simp [Cfg.evalList] at hev
      | cons c cs =>
        have hcode : go (.switch e body) env kt st = chain ((c :: cs).map (caseEntry e))
            (switchFallback body (mat kt st).1)
            (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2 := by
          simp only [go, switchTests, hcc]
        have hbound : (c :: cs).length + body.scopeCount + 2 ≤
            jidx (go (.switch e body) env kt st).1 + sidx (.switch e body) := by
          simp only [sidx, testCount, hcc]; omega
        rw [hcode] at hstep hb
        exact Goal.mono hbound (step_chain (pre := []) hck hinj hds hk hs hd hLR hax hLA.1 hbb hb hstk htm
          (by rw [hcc]; rfl) (by simp) (by simp) hstep)

end VerifiedCC.Compile.Linearise
