/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.CallLemmas

/-!
# The memory bridge: lemmas for terminators

Lemmas for the simulation of jumps, branches and returns
(`Bridge/StepTerm.lean`): evaluating edge arguments and assigning block
parameters on both sides, the frees of a returning activation and what
they leave in the flat frame, values returned to the environment, and the
stack relation under memory changes that leave the suspended activations'
slot instances alone.

Owner: lane C.
-/

namespace VerifiedCC.Bridge.TermStep

open C IR Flat IR.Cfg Sem
open VerifiedCC.Bridge

/-! ### Steps -/

theorem plus_one {σ ε : Type} {L : LTS σ ε} {s s' : σ} {l : Option ε} (h : L.step s l s') : Plus L s l.toList s' := by
  have := Plus.step (tr := []) h (.refl s'); simpa using this

theorem silentBad_one {σ ε : Type} {L : LTS σ ε} {s s' : σ} (h : L.step s none s') (hb : L.ub s') : SilentBad L s :=
  ⟨s', Star.single (l := none) h, .inl hb⟩

/-! ### Functions of the units -/

theorem mem_funcsOf {gs : List Cfg.Unit} {u : Nat} {fn : Func} (h : (u, fn) ∈ funcsOf gs) :
    ∃ g ∈ gs, fn ∈ g.funcs := by
  simp only [funcsOf, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨⟨g, u'⟩, hg, fn', hfn, rfl, rfl⟩ := h
  rw [List.mem_zipIdx_iff_getElem?] at hg
  exact ⟨g, List.mem_of_getElem? hg, hfn⟩

theorem funcOk_of {gs : List Cfg.Unit} (hok : ProgOk gs) {u : Nat} {fn : Func} (h : (u, fn) ∈ funcsOf gs) :
    FuncOk fn := by
  obtain ⟨g, hg, hfn⟩ := mem_funcsOf h
  exact hok.ok g hg fn hfn

theorem lookup_mem {β : Type} : ∀ {xs : List (Label × β)} {l : Label} {b : β}, xs.lookup l = some b → (l, b) ∈ xs
  | [], _, _, h => by simp [List.lookup] at h
  | (k, v) :: xs, l, b, h => by
    by_cases hk : l = k
    · subst hk; simp [List.lookup] at h; subst h; exact List.mem_cons_self ..
    · have hb' : (l == k) = false := by simpa using hk
      simp only [List.lookup, hb'] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

/-! ### Arguments -/

/-- Source and flat values of a list of argument expressions. -/
inductive ArgsRel (ta : TA) (m : Mem) : List AExpr → List Val → List FVal → Prop
  | nil : ArgsRel ta m [] [] []
  | cons {t e es v vs x xs} : TRel ta m t v x → ArgsRel ta m es vs xs →
      ArgsRel ta m (⟨t, e⟩ :: es) (v :: vs) (⟨t, x⟩ :: xs)

theorem ArgsRel.ext {ta ta' : TA} {m m' : Mem} (h : MemExt ta ta' m m') {es vs xs} (hr : ArgsRel ta m es vs xs) :
    ArgsRel ta' m' es vs xs := by
  induction hr with
  | nil => exact .nil
  | cons ht _ ih => exact .cons (ht.ext h) ih

theorem ArgsRel.types {ta : TA} {m : Mem} {es vs xs} (hr : ArgsRel ta m es vs xs) :
    xs.map (·.1) = es.map (·.1) := by
  induction hr with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem ArgsRel.length {ta : TA} {m : Mem} {es vs xs} (hr : ArgsRel ta m es vs xs) : vs.length = xs.length := by
  induction hr with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Whenever the source evaluates a list of expressions, the flat machine
does, to related values. -/
theorem evalList_rel {ta : TA} {m : Mem} {X : Cfg.Ctx} {ρ : Cfg.Temps} {sym : SymRef → Option Nat}
    {slot : SlotId → Option Nat} {env : FTemps} (hsym : AddrRel ta m X.sym sym) (hslot : AddrRel ta m X.slot slot)
    (hρ : TempsRel ta m ρ env) :
    ∀ (es : List AExpr) {vs : List Val}, evalList instrSem X ρ es = some vs →
      ∃ xs, Expr.fevalList sym slot env es = some xs ∧ ArgsRel ta m es vs xs
  | [], vs, h => by
    simp [evalList] at h; subst h; exact ⟨[], rfl, .nil⟩
  | ⟨t, e⟩ :: es, vs, h => by
    simp only [evalList, List.mapM_cons, Option.bind_eq_bind] at h
    cases he : instrSem.eval X ρ e with
    | none => rw [he] at h; simp at h
    | some v =>
      rw [he] at h
      cases hes : es.mapM (fun e => instrSem.eval X ρ e.2) with
      | none => rw [hes] at h; simp at h
      | some vs' =>
        rw [hes] at h; simp at h; subst h
        obtain ⟨x, hx, hr⟩ := eval_rel hsym hslot hρ e he
        obtain ⟨xs, hxs, hrs⟩ := evalList_rel hsym hslot hρ es hes
        exact ⟨⟨t, x⟩ :: xs, by simp [Expr.fevalList, hx, hxs], .cons hr hrs⟩

/-! ### Block parameters -/

theorem setAll_rel {ta : TA} {m : Mem} :
    ∀ (ps : List ATemp) {es vs xs} {ρ : Cfg.Temps} {env env' : FTemps}, ArgsRel ta m es vs xs →
      TempsRel ta m ρ env → env.setAll ps xs = some env' →
      ps.length = vs.length ∧ TempsRel ta m (ρ.setAll (ps.zip vs)) env'
  | [], _, _, _, _, _, _, hr, hρ, h => by
    cases hr with
    | nil => simp [FTemps.setAll] at h; subst h; exact ⟨rfl, hρ⟩
    | cons => simp [FTemps.setAll] at h
  | ⟨t, x⟩ :: ps, _, _, _, ρ, env, env', hr, hρ, h => by
    cases hr with
    | nil => simp [FTemps.setAll] at h
    | @cons t' e es v vs y ys hv hr' =>
      simp only [FTemps.setAll] at h
      split at h
      · rename_i heq
        subst heq
        obtain ⟨hl, hρ'⟩ := setAll_rel ps hr' (hρ.set x hv) h
        exact ⟨by simp [hl], hρ'⟩
      · cases h

theorem setAll_some : ∀ (ps : List ATemp) (xs : List FVal) (env : FTemps),
    ps.map (·.1) = xs.map (·.1) → ∃ env', env.setAll ps xs = some env'
  | [], [], env, _ => ⟨env, rfl⟩
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | ⟨t, x⟩ :: ps, ⟨t', v⟩ :: xs, env, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [FTemps.setAll, ↓reduceDIte]
    exact setAll_some ps xs _ h

/-! ### Freeing the returning activation's slot instances -/

theorem freeAll_not_mem : ∀ (bs : List BlockId) {m : Mem} {b : BlockId}, b ∉ bs →
    (m.freeAll bs).blocks b = m.blocks b
  | [], _, _, _ => rfl
  | b' :: bs, m, b, h => by
    have h1 : b ≠ b' := fun e => h (e ▸ List.mem_cons_self ..)
    have h2 : b ∉ bs := fun e => h (List.mem_cons_of_mem _ e)
    cases hb : m.blocks b' with
    | none => simp only [Mem.freeAll, hb]; exact freeAll_not_mem bs h2
    | some blk => rw [freeAll_cons_some bs hb, freeAll_not_mem bs h2, free_blocks]; simp [h1]

theorem freeAll_mem : ∀ (bs : List BlockId) {m : Mem} {b : BlockId} {blk' : C.Block}, b ∈ bs →
    (m.freeAll bs).blocks b = some blk' → blk'.alive = false ∧ ∃ blk, m.blocks b = some blk ∧ blk'.kind = blk.kind
  | [], _, _, _, h, _ => by simp at h
  | b' :: bs, m, b, blk', h, hb' => by
    cases hb : m.blocks b' with
    | none =>
      simp only [Mem.freeAll, hb] at hb'
      by_cases hin : b ∈ bs
      · exact freeAll_mem bs hin hb'
      · have : b = b' := by simpa [hin] using h
        subst this
        rw [freeAll_not_mem bs hin, hb] at hb'; cases hb'
    | some blk =>
      rw [freeAll_cons_some bs hb] at hb'
      by_cases hin : b ∈ bs
      · obtain ⟨h1, blk₁, h2, h3⟩ := freeAll_mem bs hin hb'
        refine ⟨h1, ?_⟩
        rw [free_blocks] at h2
        by_cases hbb : b = b'
        · subst hbb; simp at h2; exact ⟨blk, hb, by rw [h3, ← h2]⟩
        · simp [hbb] at h2; exact ⟨blk₁, h2, h3⟩
      · have : b = b' := by simpa [hin] using h
        subst this
        rw [freeAll_not_mem bs hin, free_blocks] at hb'
        simp at hb'; subst hb'
        exact ⟨rfl, blk, hb, rfl⟩

theorem freeAll_alive {bs : List BlockId} {m : Mem} {b : BlockId} {blk : C.Block}
    (h : (m.freeAll bs).blocks b = some blk) (hal : blk.alive = true) : b ∉ bs ∧ m.blocks b = some blk := by
  by_cases hin : b ∈ bs
  · have := (freeAll_mem bs hin h).1; rw [hal] at this; cases this
  · exact ⟨hin, by rw [← freeAll_not_mem bs hin]; exact h⟩

theorem freeAll_kind {bs : List BlockId} {m : Mem} {b : BlockId} {blk' : C.Block}
    (h : (m.freeAll bs).blocks b = some blk') :
    ∃ blk, m.blocks b = some blk ∧ blk'.kind = blk.kind ∧ (b ∉ bs → blk' = blk) := by
  by_cases hin : b ∈ bs
  · obtain ⟨-, blk, h1, h2⟩ := freeAll_mem bs hin h
    exact ⟨blk, h1, h2, fun h => absurd hin h⟩
  · rw [freeAll_not_mem bs hin] at h
    exact ⟨blk', h, rfl, fun _ => rfl⟩

/-- Every live block of `m'` is a block of `m`. -/
def AliveIn (m m' : Mem) : Prop := ∀ b blk, m'.blocks b = some blk → blk.alive = true → m.blocks b = some blk

theorem Avoids.sub {ta : TA} {m m' : Mem} {R R' : Nat → Bool} {sel : C.Block → Bool} (h : Avoids ta m R sel)
    (hm : AliveIn m m') (hR : ∀ x, R' x = true → R x = true) : Avoids ta m' R' sel := by
  intro b blk a i hb hal ho hs hta hi
  have := h b blk a i (hm b blk hb hal) hal ho hs hta hi
  cases h' : R' (a + i) with
  | false => rfl
  | true => rw [hR _ h'] at this; cases this

theorem Covered.sub {ta : TA} {m m' : Mem} {O : Nat → Prop} (h : Covered ta m O) (hm : AliveIn m m') :
    Covered ta m' O := fun b blk a hb hal => h b blk a (hm b blk hb hal) hal

theorem VolAt.sub {ta : TA} {m m' : Mem} {V : Nat → Bool} (h : VolAt ta m V) (hm : AliveIn m m') :
    VolAt ta m' V := fun b blk a i hb hal => h b blk a i (hm b blk hb hal) hal

theorem VolCover.sub {ta : TA} {m m' : Mem} {V : Nat → Bool} (h : VolCover ta m V) (hm : AliveIn m m') :
    VolCover ta m' V := fun b blk a j k hb hal => h b blk a j k (hm b blk hb hal) hal

theorem VolCoverStk.sub {FL : FlatLayout} {ta : TA} {m m' : Mem} (h : VolCoverStk FL ta m) (hm : AliveIn m m') :
    VolCoverStk FL ta m' := fun b blk a j k hb hal => h b blk a j k (hm b blk hb hal) hal

theorem StackOwn.keeps {FL : FlatLayout} {ta : TA} {m m' : Mem} {L : List BlockId} {C : List ActiveCall}
    (h : StackOwn FL ta m L C) (hk : Keeps m m') : StackOwn FL ta m' L C := by
  intro b blk' x hb' hal hta
  cases hb : m.blocks b with
  | none => rw [hk.gone b hb] at hb'; cases hb'
  | some blk =>
    obtain ⟨blk₁, h₁, e1, -, e3, -, e5, -⟩ := hk.kept b blk hb
    rw [hb'] at h₁; cases h₁
    rw [e1, e5]; exact h b blk x hb (by rw [← e3]; exact hal) hta

theorem FunInv.keeps {genv : C.Sym → Option BlockId} {gs : List Cfg.Unit} {FL : FlatLayout} {ta : TA}
    {m m' : Mem} (h : FunInv genv gs FL ta m) (hk : Keeps m m') : FunInv genv gs FL ta m' := by
  intro b blk' uo x hb' hkind
  cases hb : m.blocks b with
  | none => rw [hk.gone b hb] at hb'; cases hb'
  | some blk =>
    obtain ⟨blk₁, h₁, -, -, e3, e4, e5, -⟩ := hk.kept b blk hb
    rw [hb'] at h₁; cases h₁
    obtain ⟨h1, h2, h3⟩ := h b blk uo x hb (by rw [← e4]; exact hkind)
    exact ⟨by rw [e3]; exact h1, by rw [e5]; exact h2, h3⟩

/-! ### Where slot instances are -/

theorem slotDecl_mem {fn : Func} {s : SlotId} {d : SlotDecl} (h : fn.slotDecl s = some d) :
    d ∈ fn.slots ∧ d.id = s := by
  unfold Func.slotDecl at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- A live instance of an activation lies in its frame, or is a variadic
activation's overflow area, at its base (`CallStep.live_loc`). -/
theorem live_in {FL : FlatLayout} {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct} {hi : Nat}
    (ha : ActRel FL ta m a fa) (hf : Fits FL fa hi) {b : BlockId} (hb : b ∈ a.live) :
    ∃ x blk, ta b = some x ∧ m.blocks b = some blk ∧ fa.sp ≤ x ∧
      (x + blk.size ≤ fa.base ∨ ∃ vf, a.va = some vf ∧ b = vf.ovf ∧ x = fa.base) := by
  obtain ⟨y, blk, hta, hblk, -⟩ := ha.live_bounds hf hb
  have := hf.lo; have := hf.sp_eq
  rcases CallStep.live_loc ha (by omega) hf.sp_eq hb hblk hta with ⟨h1, h2, -, -⟩ | ⟨vf, hvf, hb', rfl, -⟩
  · exact ⟨y, blk, hta, hblk, h1, .inl (by omega)⟩
  · exact ⟨_, blk, hta, hblk, by omega, .inr ⟨vf, hvf, hb', rfl⟩⟩

theorem stkSp_le_top {FL : FlatLayout} : ∀ {fstk : List FFrame}, Nested FL fstk → stkSp FL fstk ≤ FL.top
  | [], _ => Nat.le_refl _
  | fr :: fstk, hN => by
    obtain ⟨hf, hn⟩ := hN
    have := stkSp_le_top hn
    have := hf.caller; have := hf.hi; have := hf.sp_eq
    show (fframeAct fr).sp ≤ FL.top; omega

theorem stkLive_cons (fr : Cfg.Frame) (stk : List Cfg.Frame) :
    stkLive (fr :: stk) = (frameAct fr).live ++ stkLive stk := by simp [stkLive]

/-- The suspended activations' slot instances lie above the stack pointer
of the innermost one. -/
theorem stk_above {FL : FlatLayout} {ta : TA} {m : Mem} : ∀ {stk : List Cfg.Frame} {fstk : List FFrame},
    StackRel FL ta m stk fstk → Nested FL fstk → ∀ b ∈ stkLive stk, ∃ x, ta b = some x ∧ stkSp FL fstk ≤ x
  | _, _, .nil, _, b, hb => by simp [stkLive] at hb
  | _, _, .internal ha hs, hN, b, hb => by
    obtain ⟨hf, hn⟩ := hN
    rw [stkLive_cons] at hb
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨x, blk, hta, -, h1, -⟩ := live_in ha hf hb
      exact ⟨x, hta, h1⟩
    · obtain ⟨x, hta, hx⟩ := stk_above hs hn b hb
      have := hf.caller; have := hf.hi; have := hf.sp_eq
      exact ⟨x, hta, by simp only [stkSp, fframeAct] at *; omega⟩
  | _, _, .pending ha hs, hN, b, hb => by
    obtain ⟨hf, hn⟩ := hN
    rw [stkLive_cons] at hb
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨x, blk, hta, -, h1, -⟩ := live_in ha hf hb
      exact ⟨x, hta, h1⟩
    · obtain ⟨x, hta, hx⟩ := stk_above hs hn b hb
      have := hf.caller; have := hf.hi; have := hf.sp_eq
      exact ⟨x, hta, by simp only [stkSp, fframeAct] at *; omega⟩

theorem live_not_stk {FL : FlatLayout} {ta : TA} {m : Mem} {f : FMem} {a : Cfg.Act} {fa : FAct}
    {stk : List Cfg.Frame} {fstk : List FFrame} (hI : MemInv ta m f) (ha : ActRel FL ta m a fa)
    (hf : Fits FL fa (stkSp FL fstk)) (hs : StackRel FL ta m stk fstk) (hn : Nested FL fstk)
    (hv : VaOutAt m a fa fstk) {b : BlockId}
    (hb : b ∈ a.live) : b ∉ stkLive stk := by
  intro hb'
  obtain ⟨x, blk, hta, hblk, -, h2⟩ := live_in ha hf hb
  have hpos := hI.pos b blk hblk
  rcases h2 with h2 | ⟨vf, hvf, rfl, rfl⟩
  · obtain ⟨y, hta', hy⟩ := stk_above hs hn b hb'
    rw [hta] at hta'; cases hta'
    have := hf.caller; have := hf.hi
    omega
  · -- The overflow area lies in the caller's outgoing area (`VaOutAt`),
    -- below every live instance of the caller and the activations under it.
    cases hs with
    | nil => simp [stkLive] at hb'
    | pending ha' hs' => simp only [VaOutAt] at hv; rw [hv] at hvf; cases hvf
    | @internal dst body term c fc stk' fstk' hc hs' =>
      obtain ⟨blk', hb₁, hfb, -, hle, hle'⟩ := hv vf hvf
      rw [hblk] at hb₁; cases hb₁
      obtain ⟨hfc, hn'⟩ := hn
      replace hfc : Fits FL fc (stkSp FL fstk') := hfc
      have := hfc.lo; have := hfc.sp_eq; have := hfc.caller; have := hfc.hi
      have := frameBase_le fc.sp
      rw [stkLive_cons] at hb'
      rcases List.mem_append.1 hb' with hb' | hb'
      · obtain ⟨y, blk₂, hy, hblk₂, -⟩ := hc.live_bounds hfc hb'
        rw [hta] at hy; cases hy
        rw [hblk] at hblk₂; cases hblk₂
        rcases CallStep.live_loc hc (by omega) hfc.sp_eq hb' hblk hta with ⟨-, -, h3, -⟩ | ⟨-, -, -, h4, -⟩
        · omega
        · omega
      · obtain ⟨y, hy, hy'⟩ := stk_above hs' hn' vf.ovf hb'
        rw [hta] at hy; cases hy
        omega

theorem ActRel.unchanged {FL : FlatLayout} {ta : TA} {m m' : Mem} {a : Cfg.Act} {fa : FAct}
    (h : ActRel FL ta m a fa) (he : MemExt ta ta m m') (hu : ∀ b ∈ a.live, m'.blocks b = m.blocks b)
    (hd : NoRevive m m') :
    ActRel FL ta m' a fa where
  unit := h.unit
  fn := h.fn
  frame := h.frame
  temps := h.temps.ext he
  slots := h.slots.ext he
  live b hb := by
    rcases h.live b hb with ⟨s, d, blk, h1, h2, h3, h4, h5, h6⟩ | hv
    · exact .inl ⟨s, d, blk, h1, h2, by rw [hu b hb]; exact h3, h4, h5, h6⟩
    · exact .inr hv
  liveNodup := h.liveNodup
  slotLive s b hsb := by
    obtain ⟨blk, hb, hl⟩ := h.slotLive s b hsb
    obtain ⟨blk', hb', hr⟩ := hd b blk hb
    exact ⟨blk', hb', fun hal => hl (hr hal)⟩
  va vf hvf := VaAt.preserve (h.va vf hvf) he hu
  slotTy b hl s d blk hs' hd hb := h.slotTy b hl s d blk hs' hd (by rw [← hu b hl]; exact hb)
  vaTy vf hvf b hl hr blk hb := h.vaTy vf hvf b hl hr blk (by rw [← hu b hl]; exact hb)
  tmps := h.tmps

theorem StackRel.unchanged {FL : FlatLayout} {ta : TA} {m m' : Mem} (he : MemExt ta ta m m') (hd : NoRevive m m') :
    ∀ {stk fstk}, StackRel FL ta m stk fstk → (∀ b ∈ stkLive stk, m'.blocks b = m.blocks b) →
      StackRel FL ta m' stk fstk
  | _, _, .nil, _ => .nil
  | _, _, .internal ha hs, hu => by
    refine .internal (ActRel.unchanged ha he (fun b hb => hu b ?_) hd) (StackRel.unchanged he hd hs fun b hb => hu b ?_)
    · rw [stkLive_cons]; exact List.mem_append_left _ hb
    · rw [stkLive_cons]; exact List.mem_append_right _ hb
  | _, _, .pending ha hs, hu => by
    refine .pending (ActRel.unchanged ha he (fun b hb => hu b ?_) hd) (StackRel.unchanged he hd hs fun b hb => hu b ?_)
    · rw [stkLive_cons]; exact List.mem_append_left _ hb
    · rw [stkLive_cons]; exact List.mem_append_right _ hb

/-- **The frees of a return**: the returning activation's slot instances
die, its frame bytes may change, and the rest of the state keeps its
relation, for the reserved bytes of the suspended activations. -/
theorem ret_free {gs : List Cfg.Unit} {FL : FlatLayout} {ta : TA} {m : Mem} {f f' : FMem} {a : Cfg.Act}
    {fa : FAct} {stk : List Cfg.Frame} {fstk : List FFrame} (hI : MemInv ta m f) (hsr : SymRel gs FL ta m)
    (ha : ActRel FL ta m a fa) (hst : StackRel FL ta m stk fstk) (hfi : FrameInv gs FL ta m (accReserved FL fa fstk))
    {C : List ActiveCall} (hown : StackOwn FL ta m (a.live ++ stkLive stk) C) (hfn : FunInv (genvOf gs) gs FL ta m)
    (hC : ∀ x, fa.sp ≤ x → x < fa.base → ∃ c ∈ C, c.Holds x)
    (hf : Fits FL fa (stkSp FL fstk)) (hn : Nested FL fstk) (hv : VaOutAt m a fa fstk)
    (hfm : FrameMem fa.sp fa.base f f') :
    MemInv ta (m.freeAll a.live) f' ∧ SymRel gs FL ta (m.freeAll a.live) ∧
      StackRel FL ta (m.freeAll a.live) stk fstk ∧
      FrameInv gs FL ta (m.freeAll a.live)
        (fun x => stackReserved fstk x && !(inHeap fa.heap x && inWindows FL.top (pendSps fstk) x)) ∧
      StackOwn FL ta (m.freeAll a.live) (stkLive stk) C ∧ FunInv (genvOf gs) gs FL ta (m.freeAll a.live) ∧
      MemExt ta ta m (m.freeAll a.live) := by
  have hal : ∀ b ∈ a.live, m.isAlive b := fun b hb => by
    obtain ⟨blk, h3, h4, -⟩ := ha.live_obj hb; exact ⟨blk, h3, h4⟩
  obtain ⟨hI', hext⟩ := hI.freeAll a.live hal ha.liveNodup
  have hsub : AliveIn m (m.freeAll a.live) := fun b blk h h' => (freeAll_alive h h').2
  have hunch : ∀ b ∈ stkLive stk, (m.freeAll a.live).blocks b = m.blocks b := fun b hb =>
    freeAll_not_mem _ (fun h => live_not_stk hI ha hf hst hn hv h hb)
  refine ⟨hI'.fmem ?_, hsr.ext hext, StackRel.unchanged hext (NoRevive.freeAll _ _) hst hunch,
    ⟨Avoids.sub hfi.reserved hsub ?_, Avoids.sub hfi.readOnly hsub (fun _ h => h), Covered.sub hfi.covered hsub,
      VolAt.sub hfi.vol hsub, VolCoverStk.sub hfi.cover hsub⟩,
    ?_, ?_, hext⟩
  · intro b blk x i hb hal' _ hta hi
    obtain ⟨hnot, hb₀⟩ := freeAll_alive hb hal'
    apply (hfm (x + i)).2
    have hlo := hf.lo; have := hf.sp_eq; have := hf.caller; have := hf.hi; have htop := stkSp_le_top hn
    rcases hown b blk x hb₀ hal' hta with ho' | hin | ⟨-, -, -, hnh⟩
    · unfold OutStack at ho'; omega
    · rcases List.mem_append.1 hin with h | h
      · exact absurd h hnot
      · obtain ⟨y, hy, hle⟩ := stk_above hst hn b h
        rw [hta] at hy; cases hy
        omega
    · rintro ⟨h1, h2⟩
      obtain ⟨c, hc, hh⟩ := hC _ h1 h2
      exact hnh i hi c hc hh
  · intro x h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [accReserved, runReserved, h.1, Bool.or_true, h.2, Bool.not_false, Bool.and_self]
  · intro b blk x hb hal' hta
    obtain ⟨hnot, hb₀⟩ := freeAll_alive hb hal'
    rcases hown b blk x hb₀ hal' hta with h | h | h
    · exact .inl h
    · rcases List.mem_append.1 h with h | h
      · exact absurd h hnot
      · exact .inr (.inl h)
    · exact .inr (.inr h)
  · intro b blk uo x hb hk
    obtain ⟨blk₀, hb₀, hk', hsame⟩ := freeAll_kind hb
    by_cases hin : b ∈ a.live
    · obtain ⟨blk₁, h3, -, h5⟩ := ha.live_obj hin
      rw [hb₀] at h3; cases h3
      rw [hk] at hk'; unfold Block.isObject at h5; rw [← hk'] at h5; simp at h5
    · obtain rfl := hsame hin
      exact hfn b blk uo x hb₀ hk

/-! ### Wait states -/

theorem stkLive_recordEv (stk : List Cfg.Frame) (ev : Event) : stkLive (Cfg.recordEv stk ev) = stkLive stk := by
  induction stk with
  | nil => rfl
  | cons fr stk ih => cases fr <;> simp [Cfg.recordEv, stkLive_cons, frameAct, ih]

theorem StackRel.recordEv {FL : FlatLayout} {ta : TA} {m : Mem} {stk : List Cfg.Frame} {fstk : List FFrame}
    (h : StackRel FL ta m stk fstk) (ev : Event) : StackRel FL ta m (Cfg.recordEv stk ev) fstk := by
  induction h with
  | nil => exact .nil
  | internal ha _ ih => exact .internal ha ih
  | pending ha hs => exact .pending ha hs

theorem StkCode.recordEv {gs : List Cfg.Unit} {stk : List Cfg.Frame} (h : StkCode gs stk) (ev : Event) :
    StkCode gs (Cfg.recordEv stk ev) := by
  induction stk with
  | nil => exact h
  | cons fr stk ih =>
    cases fr with
    | internal => exact ⟨h.1, ih h.2⟩
    | pending => exact h

theorem StackMapped.frameMem {FL : FlatLayout} {f f' : FMem} {lo hi : Nat} (h : StackMapped FL f)
    (hfm : FrameMem lo hi f f') : StackMapped FL f' := by
  intro x h1 h2
  by_cases hx : lo ≤ x ∧ x < hi
  · rw [(hfm x).1 hx]; exact h x h1 h2
  · rw [(hfm x).2 hx]; exact h x h1 h2

end VerifiedCC.Bridge.TermStep
