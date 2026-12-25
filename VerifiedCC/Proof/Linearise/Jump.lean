/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Linearise.Corresp
import VerifiedCC.Proof.Lc.Seek
import VerifiedCC.Proof.Lc.Jump

/-!
# Linearisation: where a jump lands

The static facts the simulation of `goto` and `switch` needs.

* `BuildK σ fs k k'`: `k'` is the continuation of the frames `fs` on top
  of `k`, each scope with the instances `σ` gives its slots; what both
  `Lc.keptPart` (the scopes kept) and `Lc.Enter` (those entered) build.
* `cands_si`: at a labelled statement of `s`, with the continuation that
  its frames build, the code that `go` compiled for it implements it
  (`KI`, `StmtOK`, `Built`): so a jump to its label runs it.
* `Allocs`: the `Cfg` allocations of the scopes a jump enters, one
  `alloc` each, do what `Lc.Enter` does.

Owner: lane B.
-/

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR VerifiedCC.C VerifiedCC.Sem

variable {B : Lc.Stmt}

/-! ### Continuations built from frames -/

/-- `k'` is the frames `fs` on top of `k`, with the instances `σ`. -/
inductive BuildK (σ : Slots) : List Lc.PathFrame → Lc.Cont → Lc.Cont → Prop
  | nil {k} : BuildK σ [] k k
  | seq {b fs k k'} : BuildK σ fs (.seq b k) k' → BuildK σ (.seq b :: fs) k k'
  | block {fs k k'} : BuildK σ fs (.block k) k' → BuildK σ (.block :: fs) k k'
  | loop {b fs k k'} : BuildK σ fs (.loop b k) k' → BuildK σ (.loop b :: fs) k k'
  | scope {ss bs fs k k'} : ss.map σ = bs.map some → BuildK σ fs (.scope bs k) k' →
      BuildK σ (.scope ss :: fs) k k'

/-- The slots of the scopes among the frames, innermost first. -/
def frameSlots (fs : List Lc.PathFrame) : List SlotId := (Lc.PathFrame.scopes fs).reverse.flatten

theorem frameSlots_cons_scope (ss : List SlotId) (fs : List Lc.PathFrame) :
    frameSlots (.scope ss :: fs) = frameSlots fs ++ ss := by
  simp [frameSlots, Lc.PathFrame.scopes]

theorem frameSlots_cons_seq (b : Lc.Stmt) (fs : List Lc.PathFrame) : frameSlots (.seq b :: fs) = frameSlots fs := rfl
theorem frameSlots_cons_block (fs : List Lc.PathFrame) : frameSlots (.block :: fs) = frameSlots fs := rfl
theorem frameSlots_cons_loop (b : Lc.Stmt) (fs : List Lc.PathFrame) : frameSlots (.loop b :: fs) = frameSlots fs := rfl

theorem scopes_append : ∀ (fs gs : List Lc.PathFrame),
    Lc.PathFrame.scopes (fs ++ gs) = Lc.PathFrame.scopes fs ++ Lc.PathFrame.scopes gs
  | [], _ => rfl
  | .scope ss :: fs, gs => by simp [Lc.PathFrame.scopes, scopes_append fs gs]
  | .seq _ :: fs, gs | .block :: fs, gs | .loop _ :: fs, gs => by
    simp only [List.cons_append, Lc.PathFrame.scopes]; exact scopes_append fs gs

theorem BuildK.scopes {σ fs k k'} (h : BuildK σ fs k k') :
    k'.scopes.map some = (frameSlots fs).map σ ++ k.scopes.map some := by
  induction h with
  | nil => simp [frameSlots, Lc.PathFrame.scopes]
  | seq _ ih | block _ ih | loop _ ih => simpa [frameSlots, Lc.PathFrame.scopes, Lc.Cont.scopes] using ih
  | @scope ss bs fs k k' hm _ ih =>
    rw [ih, frameSlots_cons_scope]
    simp [Lc.Cont.scopes, hm]

theorem BuildK.append {σ pre rest k k₁ k'} (h₁ : BuildK σ pre k k₁) (h₂ : BuildK σ rest k₁ k') :
    BuildK σ (pre ++ rest) k k' := by
  induction h₁ with
  | nil => exact h₂
  | seq _ ih => exact .seq (ih h₂)
  | block _ ih => exact .block (ih h₂)
  | loop _ ih => exact .loop (ih h₂)
  | scope hm _ ih => exact .scope hm (ih h₂)

theorem BuildK.congr {σ σ' fs k k'} (h : BuildK σ fs k k') (he : ∀ x ∈ frameSlots fs, σ' x = σ x) :
    BuildK σ' fs k k' := by
  induction h with
  | nil => exact .nil
  | seq _ ih => exact .seq (ih he)
  | block _ ih => exact .block (ih he)
  | loop _ ih => exact .loop (ih he)
  | @scope ss bs fs k k' hm _ ih =>
    refine .scope ?_ (ih fun x hx => he x (by rw [frameSlots_cons_scope]; exact List.mem_append_left _ hx))
    rw [← hm]; exact List.map_congr_left fun x hx => he x (by rw [frameSlots_cons_scope]; exact List.mem_append_right _ hx)

/-- The frames on top of the function body's end keep it as the base. -/
theorem BuildK.base {σ fs k k'} (h : BuildK σ fs k k') {bs : List BlockId} (hk : k.base = .scope bs .stop) :
    k'.base = .scope bs .stop := by
  induction h with
  | nil => exact hk
  | seq _ ih | block _ ih | loop _ ih => exact ih hk
  | @scope ss bs' fs k k' _ _ ih =>
    apply ih
    simp only [Lc.Cont.base, hk]

/-! ### What `keptPart` keeps -/

theorem keptOf_map {a : Lc.Act} {keep : List BlockId} :
    ∀ {ss : List SlotId} {bs : List BlockId}, Lc.keptOf a keep ss = some bs →
      ss.map a.slots = bs.map some ∧ ∀ b ∈ bs, b ∈ keep
  | [], bs, h => by simp [Lc.keptOf] at h; subst h; simp
  | s :: ss, bs, h => by
    simp only [Lc.keptOf, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs', hbs, rfl⟩ := h
    have ih := keptOf_map (a := a) (keep := keep) (ss := ss) (bs := bs') hbs
    revert hb
    cases hs : a.slots s with
    | none => simp
    | some b₀ =>
      by_cases hk : b₀ ∈ keep
      · simp only [hk, ite_true, Option.some.injEq]
        rintro rfl
        exact ⟨by simp [hs, ih.1], by simp only [List.mem_cons]; rintro x (rfl | hx); exact hk; exact ih.2 x hx⟩
      · simp [hk]

/-- `keptPart` builds the kept frames, and stops at a scope it does not
keep. -/
theorem keptPart_build (a : Lc.Act) (keep : List BlockId) :
    ∀ {fs : List Lc.PathFrame} {k k₁ : Lc.Cont} {rest : List Lc.PathFrame},
      Lc.keptPart a keep fs k = (k₁, rest) →
      ∃ pre, fs = pre ++ rest ∧ BuildK a.slots pre k k₁ ∧ (∀ b ∈ k₁.scopes, b ∈ keep ∨ b ∈ k.scopes) ∧
        (rest = [] ∨ ∃ ss fs', rest = .scope ss :: fs' ∧ Lc.keptOf a keep ss = none)
  | [], k, k₁, rest, h => by
    simp only [Lc.keptPart, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, .nil, fun b hb => .inr hb, .inl rfl⟩
  | .seq b :: fs, k, k₁, rest, h => by
    simp only [Lc.keptPart] at h
    obtain ⟨pre, h1, h2, h3, h4⟩ := keptPart_build a keep h
    exact ⟨_ :: pre, by rw [h1]; rfl, .seq h2, fun b hb => (h3 b hb).imp id (by simp [Lc.Cont.scopes]), h4⟩
  | .block :: fs, k, k₁, rest, h => by
    simp only [Lc.keptPart] at h
    obtain ⟨pre, h1, h2, h3, h4⟩ := keptPart_build a keep h
    exact ⟨_ :: pre, by rw [h1]; rfl, .block h2, fun b hb => (h3 b hb).imp id (by simp [Lc.Cont.scopes]), h4⟩
  | .loop b :: fs, k, k₁, rest, h => by
    simp only [Lc.keptPart] at h
    obtain ⟨pre, h1, h2, h3, h4⟩ := keptPart_build a keep h
    exact ⟨_ :: pre, by rw [h1]; rfl, .loop h2, fun b hb => (h3 b hb).imp id (by simp [Lc.Cont.scopes]), h4⟩
  | .scope ss :: fs, k, k₁, rest, h => by
    simp only [Lc.keptPart] at h
    split at h
    · rename_i bs hbs
      obtain ⟨pre, h1, h2, h3, h4⟩ := keptPart_build a keep h
      have hm := keptOf_map hbs
      refine ⟨_ :: pre, by rw [h1]; rfl, .scope hm.1 h2, fun b hb => ?_, h4⟩
      rcases h3 b hb with h | h
      · exact .inl h
      · simp only [Lc.Cont.scopes, List.mem_append] at h
        rcases h with h | h
        · exact .inl (hm.2 b h)
        · exact .inr h
    · rename_i hn
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, .nil, fun b hb => .inr hb, .inr ⟨ss, fs, rfl, hn⟩⟩

/-! ### What `Enter` enters -/

/-- The `Cfg` allocations of the scopes `sss`, one `alloc` each, in
order: the new instances `σ'`, and the instances `L` put on the live list
(each `alloc` in front of the previous ones). -/
inductive Allocs (decls : List SlotDecl) (dt : LeanCFrontend.Ast.QualType → C.DeclTy) : Slots → Mem → List (List SlotId) → Slots → Mem → List BlockId → Prop
  | nil {σ m} : Allocs decls dt σ m [] σ m []
  | cons {σ m ss sss σ₁ m₁ bs σ' m' L} : IR.AllocSlots decls dt σ m ss σ₁ m₁ bs → Allocs decls dt σ₁ m₁ sss σ' m' L →
      Allocs decls dt σ m (ss :: sss) σ' m' (L ++ bs)

theorem allocSlots_det {decls dt σ m ss σ₁ m₁ bs σ₂ m₂ bs'} (h₁ : IR.AllocSlots decls dt σ m ss σ₁ m₁ bs)
    (h₂ : IR.AllocSlots decls dt σ m ss σ₂ m₂ bs') : σ₂ = σ₁ ∧ m₂ = m₁ ∧ bs' = bs := by
  induction h₁ generalizing σ₂ m₂ bs' with
  | nil => cases h₂; exact ⟨rfl, rfl, rfl⟩
  | cons hd _ _ ih =>
    cases h₂ with
    | cons hd' _ h₂' =>
      rw [hd] at hd'; cases hd'
      obtain ⟨rfl, rfl, rfl⟩ := ih h₂'
      exact ⟨rfl, rfl, rfl⟩

theorem allocs_det {decls dt σ m sss σ₁ m₁ L σ₂ m₂ L'} (h₁ : Allocs decls dt σ m sss σ₁ m₁ L)
    (h₂ : Allocs decls dt σ m sss σ₂ m₂ L') : σ₂ = σ₁ ∧ m₂ = m₁ ∧ L' = L := by
  induction h₁ generalizing σ₂ m₂ L' with
  | nil => cases h₂; exact ⟨rfl, rfl, rfl⟩
  | cons ha _ ih =>
    cases h₂ with
    | cons ha' h₂' =>
      obtain ⟨rfl, rfl, rfl⟩ := allocSlots_det ha ha'
      obtain ⟨rfl, rfl, rfl⟩ := ih h₂'
      exact ⟨rfl, rfl, rfl⟩

theorem Allocs.append {decls dt σ m sss σ₁ m₁ L₁ tss σ' m' L₂} (h₁ : Allocs decls dt σ m sss σ₁ m₁ L₁)
    (h₂ : Allocs decls dt σ₁ m₁ tss σ' m' L₂) : Allocs decls dt σ m (sss ++ tss) σ' m' (L₂ ++ L₁) := by
  induction h₁ generalizing L₂ with
  | nil => simpa using h₂
  | cons ha _ ih => simpa [List.append_assoc] using Allocs.cons ha (ih h₂)

theorem Allocs.snoc {decls dt σ m sss σ₁ m₁ L₁ ss σ' m' bs} (h₁ : Allocs decls dt σ m sss σ₁ m₁ L₁)
    (h₂ : IR.AllocSlots decls dt σ₁ m₁ ss σ' m' bs) : Allocs decls dt σ m (sss ++ [ss]) σ' m' (bs ++ L₁) := by
  simpa using h₁.append (.cons h₂ .nil)

/-- `Enter` allocates the scopes of the frames in order. -/
theorem enter_allocs {a m fs k a' m' k'} (h : Lc.Enter a m fs k a' m' k') :
    ∃ L, Allocs a.fn.slots (a.fn.tables.declTy a.unit) a.slots m (Lc.PathFrame.scopes fs) a'.slots m' L ∧ k'.scopes = L ++ k.scopes ∧
      a' = { a with slots := a'.slots } := by
  induction h with
  | nil => exact ⟨[], .nil, rfl, rfl⟩
  | seq _ ih | block _ ih | loop _ ih =>
    obtain ⟨L, h1, h2, h3⟩ := ih
    exact ⟨L, h1, by simpa [Lc.Cont.scopes] using h2, h3⟩
  | @scope a m ss fs k σ₁ m₁ bs a' m' k' hA _ ih =>
    obtain ⟨L, h1, h2, h3⟩ := ih
    refine ⟨L ++ bs, .cons hA h1, by simp [h2, Lc.Cont.scopes], ?_⟩
    rw [h3]

theorem allocs_enter : ∀ {a : Lc.Act} {m fs k σ' m' L},
    Allocs a.fn.slots (a.fn.tables.declTy a.unit) a.slots m (Lc.PathFrame.scopes fs) σ' m' L →
    ∃ k', Lc.Enter a m fs k { a with slots := σ' } m' k' ∧ k'.scopes = L ++ k.scopes
  | _, _, [], _, _, _, _, h => by cases h; exact ⟨_, .nil, rfl⟩
  | a, m, .seq b :: fs, k, σ', m', L, h => by
    obtain ⟨k', h1, h2⟩ := allocs_enter (fs := fs) (k := .seq b k) h
    exact ⟨k', .seq h1, by simpa [Lc.Cont.scopes] using h2⟩
  | a, m, .block :: fs, k, σ', m', L, h => by
    obtain ⟨k', h1, h2⟩ := allocs_enter (fs := fs) (k := .block k) h
    exact ⟨k', .block h1, by simpa [Lc.Cont.scopes] using h2⟩
  | a, m, .loop b :: fs, k, σ', m', L, h => by
    obtain ⟨k', h1, h2⟩ := allocs_enter (fs := fs) (k := .loop b k) h
    exact ⟨k', .loop h1, by simpa [Lc.Cont.scopes] using h2⟩
  | a, m, .scope ss :: fs, k, σ', m', L, h => by
    cases h with
    | @cons _ _ _ _ σ₁ m₁ bs _ _ L' hA h' =>
      obtain ⟨k', h1, h2⟩ := allocs_enter (a := { a with slots := σ₁ }) (fs := fs) (k := .scope bs k) h'
      exact ⟨k', .scope hA h1, by simp [h2, Lc.Cont.scopes]⟩

/-- The instances `Enter` gives the scopes it enters are those of the
continuation it builds. -/
theorem enter_build {a m fs k a' m' k'} (h : Lc.Enter a m fs k a' m' k') (hn : (frameSlots fs).Nodup) :
    BuildK a'.slots fs k k' ∧ ∀ x ∉ frameSlots fs, a'.slots x = a.slots x := by
  induction h with
  | nil => exact ⟨.nil, fun _ _ => rfl⟩
  | seq _ ih => obtain ⟨h1, h2⟩ := ih hn; exact ⟨.seq h1, h2⟩
  | block _ ih => obtain ⟨h1, h2⟩ := ih hn; exact ⟨.block h1, h2⟩
  | loop _ ih => obtain ⟨h1, h2⟩ := ih hn; exact ⟨.loop h1, h2⟩
  | @scope a m ss fs k σ₁ m₁ bs a' m' k' hA _ ih =>
    rw [frameSlots_cons_scope] at hn
    obtain ⟨hn₁, hn₂, hd⟩ := List.nodup_append.1 hn
    obtain ⟨h1, h2⟩ := ih hn₁
    obtain ⟨hm, ho⟩ := allocSlots_slots hA hn₂
    refine ⟨.scope ?_ h1, fun x hx => ?_⟩
    · rw [← hm]; exact List.map_congr_left fun x hx => h2 x fun h => hd x h x hx rfl
    · rw [frameSlots_cons_scope] at hx
      rw [h2 x fun h => hx (List.mem_append_left _ h)]
      exact ho x fun h => hx (List.mem_append_right _ h)

/-! ### The code at a labelled statement -/

theorem Built.emit {F : Cfg.Func} {l : Label} {t : Tail} {st : St} (h : Built F (emit l t st)) : Built F st :=
  h.of_prefix rfl

theorem Built.chain {F : Cfg.Func} {cs fb st} (h : Built F (chain cs fb st).2) : Built F st :=
  have ⟨_, he⟩ := chain_prefix cs fb st; h.of_prefix he

/-- **At a labelled statement of `s`**, with the continuation its frames
build on `s`'s, the code compiled for it implements it, run with the
stack the discipline gives its position. -/
theorem cands_si {F : Cfg.Func} {σ : Slots} (hl : Labels F) {sw : Bool} : ∀ (s : Lc.Stmt) {T : List (List SlotId)}
    {Δ Δo : List SlotId} {env : List Ctl} {k : Lc.Cont} {kt : Tail} {st : St} {fs : List Lc.PathFrame} {t : Lc.Stmt}
    {k' : Lc.Cont},
    KI B F σ T Δo env k kt → StmtOK B F env s → s.dyn (labs B) T Δ = some Δo → Built F (go s env kt st).2 →
    (fs, t) ∈ s.cands sw → BuildK σ fs k k' →
    ∃ T' Δt Δt' env' kt' st', KI B F σ T' Δt' env' k' kt' ∧ StmtOK B F env' t ∧ Built F (go t env' kt' st').2 ∧
      t.dyn (labs B) T' Δt = some Δt'
  | .label l t₀, T, Δ, Δo, env, k, kt, st, fs, t, k', hk, hs, hd, hb, hm, hbk => by
    simp only [Lc.Stmt.cands, List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm; cases hbk; exact ⟨T, Δ, Δo, env, kt, st, hk, hs, hb, hd⟩
    · exact cands_si hl t₀ hk hs.label (dyn_label hd).2 hb.emit hm hbk
  | .case l lo hi t₀, T, Δ, Δo, env, k, kt, st, fs, t, k', hk, hs, hd, hb, hm, hbk => by
    simp only [Lc.Stmt.cands, List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm; cases hbk; exact ⟨T, Δ, Δo, env, kt, st, hk, hs, hb, hd⟩
    · exact cands_si hl t₀ hk hs.case (dyn_case hd).2 hb.emit hm hbk
  | .dflt l t₀, T, Δ, Δo, env, k, kt, st, fs, t, k', hk, hs, hd, hb, hm, hbk => by
    simp only [Lc.Stmt.cands, List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm; cases hbk; exact ⟨T, Δ, Δo, env, kt, st, hk, hs, hb, hd⟩
    · exact cands_si hl t₀ hk hs.dflt (dyn_dflt hd).2 hb.emit hm hbk
  | .seq a b, T, Δ, Δo, env, k, kt, st, fs, t, k', hk, hs, hd, hb, hm, hbk => by
    have ⟨hsa, hsb⟩ := hs.seq
    obtain ⟨Δ₁, hda, hdb⟩ := dyn_seq hd
    have hb₁ : Built F (go a env (go b env kt st).1 (go b env kt st).2).2 := hb
    simp only [Lc.Stmt.cands, List.mem_append, List.mem_map] at hm
    rcases hm with ⟨q, hq, he⟩ | hm
    · cases he; cases hbk with
      | seq hbk => exact cands_si hl a (.seq hk hsb hdb hb₁.go) hsa hda hb₁ hq hbk
    · exact cands_si hl b hk hsb hdb hb₁.go hm hbk
  | .ite c a b, T, Δ, Δo, env, k, kt, st, fs, t, k', hk, hs, hd, hb, hm, hbk => by
    have hsab := hs.ite
    obtain ⟨hda, hdb, rfl⟩ := dyn_ite hd
    have hbtb : Built F (go b env ([], goto (mat kt st).1)
        (mat (go a env ([], goto (mat kt st).1) (mat kt st).2).1 (go a env ([], goto (mat kt st).1) (mat kt st).2).2).2).2 :=
      Built.mat hb
    have hbla := hbtb.go
    have hbta := hbla.mat
    have hk0 := hk.of_runs (mat_runs hl hbta.go)
    simp only [Lc.Stmt.cands, List.mem_append] at hm
    rcases hm with hm | hm
    · exact cands_si hl a hk0 hsab.1 hda hbta hm hbk
    · exact cands_si hl b hk0 hsab.2 hdb hbtb hm hbk
  | .block b, T, Δ, Δo, env, k, kt, st, fs, t, k', hk, hs, hd, hb, hm, hbk => by
    obtain ⟨hdb, rfl⟩ := dyn_block hd
    have hb₁ : Built F (go b (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2 := hb
    simp only [Lc.Stmt.cands, List.mem_map] at hm
    obtain ⟨q, hq, he⟩ := hm
    cases he; cases hbk with
    | block hbk => exact cands_si hl b (.block hk (mat_runs hl hb₁.go)) (hs.block _) hdb hb₁ hq hbk
  | .loop b, T, Δ, Δo, env, k, kt, st, fs, t, k', hk, hs, hd, hb, hm, hbk => by
    obtain ⟨hdb, rfl⟩ := dyn_loop hd
    simp only [Lc.Stmt.cands, List.mem_map] at hm
    obtain ⟨q, hq, he⟩ := hm
    cases he
    cases hbk with
    | loop hbk =>
      simp only [go] at hb
      have hb' : Built F (go b (.target (mat kt st).1 :: env) ([], goto (fresh (mat kt st).2).1)
          (fresh (mat kt st).2).2).2 := hb.of_prefix rfl
      have hh : F.block (fresh (mat kt st).2).1 = some (blkOf (go b (.target (mat kt st).1 :: env)
          ([], goto (fresh (mat kt st).2).1) (fresh (mat kt st).2).2).1) :=
        hl.block (hb _ (by simp [emit, blkOf]))
      exact cands_si hl b (.loop hk (mat_runs hl (hb'.go.of_prefix (new := []) (by simp [fresh])))
        (hs.loop _) hdb hb' hh) (hs.loop _) hdb hb' hq hbk
  | .scope ss b, T, Δ, Δo, env, k, kt, st, fs, t, k', hk, hs, hd, hb, hm, hbk => by
    obtain ⟨hdb, rfl⟩ := dyn_scope hd
    simp only [Lc.Stmt.cands, List.mem_map] at hm
    obtain ⟨q, hq, he⟩ := hm
    cases he
    cases hbk with
    | scope hm' hbk =>
      have hsc := hs.scope
      exact cands_si hl b (.scope hk hm' hsc.1 (fun x hx hx' => by
        rcases List.mem_append.1 hx' with h | h
        · exact hsc.2.1 x hx h
        · exact hs.par x (by simp [Lc.Stmt.binders, hx]) h) fun x hx => hs.nodyn x (by simp [Lc.Stmt.binders, hx]))
        hsc.2.2 hdb hb hq hbk
  | .switch e b, T, Δ, Δo, env, k, kt, st, fs, t, k', hk, hs, hd, hb, hm, hbk => by
    obtain ⟨hdb, -, rfl⟩ := dyn_switch hd
    have hb₁ : Built F (go b (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2 := hb.chain
    simp only [Lc.Stmt.cands] at hm
    split at hm
    · simp only [List.mem_map] at hm
      obtain ⟨q, hq, he⟩ := hm
      cases he
      cases hbk with
      | block hbk => exact cands_si hl b (.block hk (mat_runs hl hb₁.go)) (hs.switch _) hdb hb₁ hq hbk
    · simp at hm
  | .skip, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _ | .instr _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _
  | .exit _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _ | .ret _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _
  | .goto _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _ | .trap, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _
  | .dynAlloc .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _
  | .dynFree _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _
  | .dynExit .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _
  | .alloca .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _
  | .callMem .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _
  | .endFull, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _ => by simp [Lc.Stmt.cands] at hm

/-- The code of a labelled statement is a jump to its label, whose block
runs the code of its statement. -/
theorem label_code {F : Cfg.Func} (hl : Labels F) {t : Lc.Stmt} {l : Nat} (ht : t.labelId = some l)
    {env kt st} (hb : Built F (go t env kt st).2) :
    ∃ t₀ st₀, (go t env kt st).1 = ([], goto l) ∧ F.block l = some (blkOf (go t₀ env kt st₀).1) ∧
      Built F (go t₀ env kt st₀).2 ∧ Lc.Stmt.labelBody t = some t₀ := by
  cases t with
  | label l' t₀ | case l' _ _ t₀ | dflt l' t₀ =>
    simp only [Lc.Stmt.labelId, Option.some.injEq] at ht; subst ht
    exact ⟨t₀, st, rfl, hl.block (hb _ (by simp [go, emit, blkOf])), Built.emit hb, rfl⟩
  | _ => simp [Lc.Stmt.labelId] at ht

/-! ### The compare chain's tests -/

theorem caseFits_const {w : Bits} {s : Bool} {v : Int} (h : Lc.caseFits w s v = true) :
    constVal s (BitVec.ofInt w.n v) = v := by
  simp only [Lc.caseFits, beq_iff_eq] at h; exact h

theorem bitAnd01 (x y : Bool) :
    intArith .bitAnd true 32 (if x then 1 else 0) (if y then 1 else 0) = some (if x && y then 1 else 0) := by
  cases x <;> cases y <;> decide

theorem caseTest_eval {w : Bits} {s : Bool} {e : Expr (.int w s)} {X : Cfg.Ctx} {ρ : Cfg.Temps} {n lo hi : Int}
    (he : e.eval X ρ = some (.int n)) (hlo : Lc.caseFits w s lo = true) (hhi : Lc.caseFits w s hi = true) :
    (caseTest e lo hi).eval X ρ = some (.int (if decide (lo ≤ n) && decide (n ≤ hi) then 1 else 0)) := by
  simp only [caseTest, Expr.eval, he, asInt, caseFits_const hlo, caseFits_const hhi]
  have h1 := bitAnd01 (cmpNum Cmp.ge.op n lo) (cmpNum Cmp.le.op n hi)
  exact (congrArg (Option.map Val.int) h1).trans rfl

theorem caseTest_eval_none {w : Bits} {s : Bool} {e : Expr (.int w s)} {X : Cfg.Ctx} {ρ : Cfg.Temps} {lo hi : Int}
    (he : ∀ n, e.eval X ρ ≠ some (.int n)) : (caseTest e lo hi).eval X ρ = none := by
  have : asInt (e.eval X ρ) = none := by
    cases h : e.eval X ρ with
    | none => rfl
    | some v => cases v <;> simp_all [asInt]
  simp only [caseTest, Expr.eval, this]
  rfl

theorem cmpSelf_eval {w : Bits} {s : Bool} {e : Expr (.int w s)} {X : Cfg.Ctx} {ρ : Cfg.Temps} {n : Int}
    (he : e.eval X ρ = some (.int n)) : (Expr.cmp .eq e e).eval X ρ = some (.int 1) := by
  simp [Expr.eval, he, asInt, Cmp.op, cmpNum]

theorem cmpSelf_eval_none {w : Bits} {s : Bool} {e : Expr (.int w s)} {X : Cfg.Ctx} {ρ : Cfg.Temps}
    (he : ∀ n, e.eval X ρ ≠ some (.int n)) : (Expr.cmp .eq e e).eval X ρ = none := by
  have : asInt (e.eval X ρ) = none := by
    cases h : e.eval X ρ with
    | none => rfl
    | some v => cases v <;> simp_all [asInt]
  simp only [Expr.eval, this]

/-- A test that evaluates evaluates `e` to an integer. -/
theorem caseTest_some {w : Bits} {s : Bool} {e : Expr (.int w s)} {X : Cfg.Ctx} {ρ : Cfg.Temps} {lo hi : Int} {v : Val}
    (h : (caseTest e lo hi).eval X ρ = some v) : ∃ n, e.eval X ρ = some (.int n) :=
  Classical.byContradiction fun hn => by
    rw [caseTest_eval_none (fun n h' => hn ⟨n, h'⟩)] at h; cases h

theorem cmpSelf_some {w : Bits} {s : Bool} {e : Expr (.int w s)} {X : Cfg.Ctx} {ρ : Cfg.Temps} {v : Val}
    (h : (Expr.cmp .eq e e).eval X ρ = some v) : ∃ n, e.eval X ρ = some (.int n) :=
  Classical.byContradiction fun hn => by
    rw [cmpSelf_eval_none (fun n h' => hn ⟨n, h'⟩)] at h; cases h

/-! ### Odds and ends -/

theorem frameSlots_nodup {fs : List Lc.PathFrame} (h : (Lc.PathFrame.scopes fs).flatten.Nodup) :
    (frameSlots fs).Nodup := by
  unfold frameSlots
  generalize Lc.PathFrame.scopes fs = l at h
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatten_cons, List.nodup_append] at h
    simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.nodup_append]
    refine ⟨ih h.2.1, h.1, fun x hx y hy => ?_⟩
    have : x ∈ l.flatten := by simpa using hx
    exact fun e => h.2.2 y hy x this e.symm

theorem mem_frameSlots {fs : List Lc.PathFrame} {x : SlotId} :
    x ∈ frameSlots fs ↔ x ∈ (Lc.PathFrame.scopes fs).flatten := by
  simp [frameSlots]

/-- The instances of the continuation's scopes: the enclosing scopes',
then the parameters', then the `alloca` blocks, those of the outermost
scope after the parameters'. -/
theorem KI.shape {F σ T Δ env k kt} (h : KI B F σ T Δ env k kt) :
    ∃ bs xs A, k.base = .scope (bs ++ xs) .stop ∧ (F.params.map (·.1)).map σ = bs.map some ∧ k.scopes = A ++ xs ∧
      A.map some = (scopeSlots env ++ F.params.map (·.1)).map σ := by
  induction h with
  | @top bs xs hm => exact ⟨bs, xs, bs, rfl, hm, by simp [Lc.Cont.scopes], by simp [scopeSlots, hm]⟩
  | seq _ _ _ _ ih | jump _ _ _ ih => exact ih
  | block _ _ ih | loop _ _ _ _ _ _ ih =>
    obtain ⟨bs, xs, A, h1, h2, h3, h4⟩ := ih
    exact ⟨bs, xs, A, h1, h2, by simpa [Lc.Cont.scopes] using h3, by simpa [scopeSlots] using h4⟩
  | @scope T Δ env k kt ss bs' _ hm _ _ _ ih =>
    obtain ⟨bs, xs, A, h1, h2, h3, h4⟩ := ih
    refine ⟨bs, xs, bs' ++ A, by rw [base_scope h1, h1], h2, by simp [Lc.Cont.scopes, h3], ?_⟩
    simp [scopeSlots, hm, h4]

theorem Allocs.split {decls dt σ m} : ∀ {sss tss : List (List SlotId)} {σ' m' L},
    Allocs decls dt σ m (sss ++ tss) σ' m' L →
    ∃ σ₁ m₁ L₁ L₂, Allocs decls dt σ m sss σ₁ m₁ L₁ ∧ Allocs decls dt σ₁ m₁ tss σ' m' L₂ ∧ L = L₂ ++ L₁
  | [], _, _, _, _, h => ⟨_, _, [], _, .nil, h, by simp⟩
  | ss :: sss, tss, σ', m', L, h => by
    cases h with
    | cons ha h' =>
      obtain ⟨σ₁, m₁, L₁, L₂, h1, h2, rfl⟩ := Allocs.split h'
      exact ⟨σ₁, m₁, _, L₂, .cons ha h1, h2, by simp⟩

theorem allocSlots_declared {decls dt σ m ss σ' m' bs} (h : IR.AllocSlots decls dt σ m ss σ' m' bs) :
    ∀ x ∈ ss, (slotDecl decls x).isSome := by
  induction h with
  | nil => simp
  | cons hd _ _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [hd]; rfl
    · exact ih x hx

theorem Allocs.declared {decls dt σ m sss σ' m' L} (h : Allocs decls dt σ m sss σ' m' L) :
    ∀ ss ∈ sss, ∀ x ∈ ss, (slotDecl decls x).isSome := by
  induction h with
  | nil => simp
  | cons ha _ ih =>
    intro ss hss
    rcases List.mem_cons.1 hss with rfl | hss
    · exact allocSlots_declared ha
    · exact ih ss hss

theorem slotDecl_of_mem {decls : List SlotDecl} {x : SlotId} (h : x ∈ decls.map (·.id)) :
    (slotDecl decls x).isSome := by
  simp only [slotDecl, List.find?_isSome, beq_iff_eq]
  simpa using h

end VerifiedCC.Compile.Linearise
