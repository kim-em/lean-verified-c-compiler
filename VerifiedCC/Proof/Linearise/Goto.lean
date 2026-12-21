/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Linearise.Jump
import VerifiedCC.Proof.Linearise.SV

/-!
# Linearisation: what a `goto` keeps, leaves and enters

`goto_spec`: the scopes the code of a `goto` frees and allocates are, as
instances, the scopes the `Lc` jump leaves and enters (`Lc.keptPart`).
The code decides statically, by the slots of the scopes around the jump
(`Lc.keptScopes`); `Lc` dynamically, by the instances of the scopes the
jump starts in (`Lc.keptOf`). They agree because distinct slots have
distinct instances (`SlotsInj`), and the checks of `Lc.Stmt.gotosOk`
give the order of the kept instances and that the entered slots have no
live instance.

`switch_enter`: the same for the scopes a `switch` enters.

Owner: lane B.
-/

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR VerifiedCC.C VerifiedCC.Sem

variable {B : Lc.Stmt}

/-! ### Lists of instances -/

theorem eraseEach_nodup : ∀ {l : List BlockId} (r : List BlockId), l.Nodup → Cfg.eraseEach l r = l.filter (· ∉ r)
  | l, [], _ => by simp only [Cfg.eraseEach]; exact (List.filter_eq_self.2 fun x _ => by simp).symm
  | l, b :: bs, hn => by
    simp only [Cfg.eraseEach]
    rw [eraseEach_nodup bs (hn.erase b), List.Nodup.erase_eq_filter hn, List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases h1 : x = b <;> by_cases h2 : x ∈ bs <;> simp [h1, h2]

theorem mem_filterMap_inj {σ : Slots} (hinj : SlotsInj σ) {x : SlotId} {b : BlockId} (hx : σ x = some b)
    (zs : List SlotId) : b ∈ zs.filterMap σ ↔ x ∈ zs := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨z, hz, hz'⟩; rw [hinj x z b hx hz']; exact hz
  · intro h; exact ⟨x, h, hx⟩

/-- Filtering instances is filtering their slots. -/
theorem filterMap_filter {σ : Slots} (hinj : SlotsInj σ) (zs : List SlotId) (c : Bool) :
    ∀ {xs : List SlotId}, (∀ x ∈ xs, (σ x).isSome) →
    (xs.filterMap σ).filter (fun b => decide (b ∈ zs.filterMap σ) == c) =
      (xs.filter (fun x => decide (x ∈ zs) == c)).filterMap σ
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h x (List.mem_cons_self ..))
    have ih := filterMap_filter hinj zs c (xs := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hm := mem_filterMap_inj hinj hb zs
    have e1 : decide (b ∈ zs.filterMap σ) = decide (x ∈ zs) := decide_eq_decide.2 hm
    rw [List.filterMap_cons_some hb, List.filter_cons, ih, List.filter_cons, e1]
    by_cases hc : (decide (x ∈ zs) == c) = true
    · simp only [hc, ite_true, List.filterMap_cons_some hb]
    · simp only [hc, Bool.false_eq_true, ite_false]

theorem nodup_filterMap {σ : Slots} (hinj : SlotsInj σ) : ∀ {xs : List SlotId}, xs.Nodup → (xs.filterMap σ).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hn => by
    have ⟨hx, hn'⟩ := List.nodup_cons.1 hn
    cases hb : σ x with
    | none => simp only [List.filterMap_cons, hb]; exact nodup_filterMap hinj hn'
    | some b =>
      simp only [List.filterMap_cons, hb]
      exact List.nodup_cons.2 ⟨fun h => hx ((mem_filterMap_inj hinj hb xs).1 h), nodup_filterMap hinj hn'⟩

theorem isSome_of_map {σ : Slots} {xs : List SlotId} {bs : List BlockId} (h : bs.map some = xs.map σ) :
    ∀ x ∈ xs, (σ x).isSome := by
  intro x hx
  have : σ x ∈ bs.map some := h ▸ List.mem_map_of_mem hx
  obtain ⟨b, -, hb⟩ := List.mem_map.1 this
  rw [← hb]; rfl

theorem takeWhile_append {α : Type} (p : α → Bool) :
    ∀ (xs ys : List α), (∀ x ∈ xs, p x = true) → (ys = [] ∨ ∃ y ys', ys = y :: ys' ∧ p y = false) →
      (xs ++ ys).takeWhile p = xs
  | [], ys, _, h => by
    rcases h with rfl | ⟨y, ys', rfl, hy⟩
    · rfl
    · simp [List.takeWhile, hy]
  | x :: xs, ys, hx, h => by
    simp only [List.cons_append, List.takeWhile, hx x (List.mem_cons_self ..)]
    rw [takeWhile_append p xs ys (fun y hy => hx y (List.mem_cons_of_mem _ hy)) h]

/-! ### Kept instances -/

theorem keptOf_some {a : Lc.Act} {keep : List BlockId} :
    ∀ {ss : List SlotId}, (∀ x ∈ ss, ∃ b, a.slots x = some b ∧ b ∈ keep) → ∃ bs, Lc.keptOf a keep ss = some bs
  | [], _ => ⟨[], rfl⟩
  | s :: ss, h => by
    obtain ⟨b, hb, hk⟩ := h s (List.mem_cons_self ..)
    obtain ⟨bs, hbs⟩ := keptOf_some (a := a) (keep := keep) (ss := ss) fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨b :: bs, ?_⟩
    simp only [Lc.keptOf] at hbs ⊢
    simp [List.mapM_cons, hb, hk, hbs]

theorem keptOf_none {a : Lc.Act} {keep keep' : List BlockId} (hk : ∀ b ∈ keep', b ∈ keep) :
    ∀ {ss : List SlotId}, Lc.keptOf a keep ss = none → Lc.keptOf a keep' ss = none := by
  intro ss h
  cases h' : Lc.keptOf a keep' ss with
  | none => rfl
  | some bs =>
    obtain ⟨hm, hb⟩ := keptOf_map h'
    obtain ⟨bs', hbs'⟩ := keptOf_some (a := a) (keep := keep) (ss := ss) fun x hx => by
      have : a.slots x ∈ bs.map some := hm ▸ List.mem_map_of_mem hx
      obtain ⟨b, hb', he⟩ := List.mem_map.1 this
      exact ⟨b, he.symm, hk b (hb b hb')⟩
    rw [h] at hbs'; cases hbs'

theorem keptOf_some_mono {a : Lc.Act} {keep keep' : List BlockId} {ss : List SlotId} {bs : List BlockId}
    (h : Lc.keptOf a keep ss = some bs) (hk : ∀ b ∈ bs, b ∈ keep') : Lc.keptOf a keep' ss = some bs := by
  obtain ⟨hm, -⟩ := keptOf_map h
  obtain ⟨bs', hbs'⟩ := keptOf_some (a := a) (keep := keep') (ss := ss) fun x hx => by
    have : a.slots x ∈ bs.map some := hm ▸ List.mem_map_of_mem hx
    obtain ⟨b, hb', he⟩ := List.mem_map.1 this
    exact ⟨b, he.symm, hk b hb'⟩
  have := (keptOf_map hbs').1
  rw [hm] at this
  have he : bs = bs' := (List.map_inj_right (fun _ _ h => Option.some.inj h)).1 this
  rw [hbs', he]

theorem BuildK.mem {σ fs k k'} (h : BuildK σ fs k k') : ∀ b ∈ k.scopes, b ∈ k'.scopes := by
  intro b hb
  have := h.scopes
  have : some b ∈ k'.scopes.map some := by rw [this]; exact List.mem_append_right _ (List.mem_map_of_mem hb)
  simpa using this

/-- With fewer instances to keep, but all those it kept, `keptPart` is
the same. -/
theorem keptPart_mono (a : Lc.Act) {keep keep' : List BlockId} (hk : ∀ b ∈ keep', b ∈ keep) :
    ∀ {fs : List Lc.PathFrame} {k k₁ : Lc.Cont} {rest : List Lc.PathFrame},
      Lc.keptPart a keep fs k = (k₁, rest) → (∀ b ∈ k₁.scopes, b ∈ keep') → Lc.keptPart a keep' fs k = (k₁, rest)
  | [], k, k₁, rest, h, _ => by simpa [Lc.keptPart] using h
  | .seq b :: fs, k, k₁, rest, h, h' => by
    simp only [Lc.keptPart] at h ⊢; exact keptPart_mono a hk h h'
  | .block :: fs, k, k₁, rest, h, h' => by
    simp only [Lc.keptPart] at h ⊢; exact keptPart_mono a hk h h'
  | .loop b :: fs, k, k₁, rest, h, h' => by
    simp only [Lc.keptPart] at h ⊢; exact keptPart_mono a hk h h'
  | .scope ss :: fs, k, k₁, rest, h, h' => by
    simp only [Lc.keptPart] at h ⊢
    split at h
    · rename_i bs hbs
      obtain ⟨pre, -, hb, -, -⟩ := keptPart_build a keep h
      have hm := hb.mem
      rw [keptOf_some_mono hbs fun b hb' => h' b (hm b (by simp [Lc.Cont.scopes, hb']))]
      exact keptPart_mono a hk h h'
    · rename_i hn
      rw [keptOf_none hk hn]
      exact h

/-! ### Enclosing scopes -/

/-- The slots of the enclosing scopes and the parameters are distinct. -/
theorem KI.nodup {F σ env k kt} (h : KI B F σ env k kt) (hp : (F.params.map (·.1)).Nodup) :
    (scopeSlots env ++ F.params.map (·.1)).Nodup := by
  induction h with
  | top => simpa [scopeSlots] using hp
  | seq _ _ _ ih | jump _ _ _ ih => exact ih
  | block _ _ ih | loop _ _ _ _ _ ih => simpa [scopeSlots] using ih
  | @scope env k kt ss bs _ _ hn hd ih =>
    simp only [scopeSlots, List.append_assoc]
    exact List.nodup_append.2 ⟨hn, ih, fun x hx y hy he => hd x hx (he ▸ hy)⟩

/-- `Enter` changes only the slot instances. -/
theorem enter_eq {a m fs k a' m' k'} (h : Lc.Enter a m fs k a' m' k') : a' = { a with slots := a'.slots } := by
  induction h with
  | nil => rfl
  | seq _ ih | block _ ih | loop _ ih => exact ih
  | scope _ _ ih => rw [ih]

/-! ### `goto` -/

theorem decide_not_eq {p : Prop} [Decidable p] : decide (¬ p) = (decide p == false) := by
  by_cases h : p <;> simp [h]

theorem labelId_of_hits {l : Nat} {t : Lc.Stmt} (h : (Lc.JumpTo.label l).hits t = true) : t.labelId = some l := by
  cases t <;> simp [Lc.JumpTo.hits] at h
  subst h; rfl

theorem inK_of_map {σ : Slots} {ks : List BlockId} {xs : List SlotId} (h : ks.map some = xs.map σ) :
    ∀ y ∈ xs, ∀ b, σ y = some b → b ∈ ks := by
  intro y hy b hb
  have : some b ∈ ks.map some := by rw [h, ← hb]; exact List.mem_map_of_mem hy
  simpa using this

theorem of_inK {σ : Slots} {ks : List BlockId} {xs : List SlotId} (h : ks.map some = xs.map σ) :
    ∀ b ∈ ks, ∃ y ∈ xs, σ y = some b := by
  intro b hb
  have : some b ∈ xs.map σ := by rw [← h]; exact List.mem_map_of_mem hb
  simpa using this

theorem filter_not_mem_append {S P Q : List SlotId} (hSP : ∀ x ∈ S, x ∉ P) :
    (S ++ P).filter (fun x => decide (x ∈ Q ++ P) == false) = S.filter (fun x => decide (x ∈ Q) == false) := by
  have hP : P.filter (fun x => decide (x ∈ Q ++ P) == false) = [] :=
    List.filter_eq_nil_iff.2 fun x hx => by simp [hx]
  rw [List.filter_append, hP, List.append_nil]
  exact List.filter_congr fun x hx => by simp [hSP x hx]

theorem filter_mem_append {S P Q : List SlotId} (hSP : ∀ x ∈ S, x ∉ P) :
    (S ++ P).filter (fun x => decide (x ∈ Q ++ P) == true) = S.filter (fun x => decide (x ∈ Q)) ++ P := by
  have hP : P.filter (fun x => decide (x ∈ Q ++ P) == true) = P :=
    List.filter_eq_self.2 fun x hx => by simp [hx]
  rw [List.filter_append, hP]
  congr 1
  exact List.filter_congr fun x hx => by simp [hSP x hx]

/-- **What a `goto` does**, statically and dynamically: its target `t`
(the label's statement) and path `fs₀`; the continuation `K` of the
scopes it keeps and the frames `rest` it enters (`Lc.keptPart`), whose
scopes are those its code allocates; the instances its code frees are
those `Lc` frees, and the code of `t` implements it after the jump. -/
theorem goto_spec {a : Lc.Act} (hck : a.fn.check = true) (hinj : SlotsInj a.slots) {env : List Ctl}
    {k : Lc.Cont} {kt : Tail} {l : Nat} {path : List (List SlotId)}
    (hk : KI a.fn.body (lineariseFunc a.fn) a.slots env k kt)
    (hs : StmtOK a.fn.body (lineariseFunc a.fn) env (.goto l path)) :
    ∃ fs₀ t K rest, Lc.seek (.label l) a.fn.body = some (fs₀, t) ∧
      Lc.keptPart a k.scopes fs₀ k.base = (K, rest) ∧ Lc.keptPart a K.scopes fs₀ K.base = (K, rest) ∧
      t.labelId = some l ∧
      Lc.PathFrame.scopes rest = path.drop (Lc.keptScopes (scopeSlots env) path).length ∧
      (Lc.PathFrame.scopes rest).flatten.Nodup ∧
      K.scopes.map some =
        (Lc.keptSlots (scopeSlots env) path ++ (lineariseFunc a.fn).params.map (·.1)).map a.slots ∧
      (∀ x ∈ (Lc.PathFrame.scopes rest).flatten,
        x ∉ Lc.keptSlots (scopeSlots env) path ++ (lineariseFunc a.fn).params.map (·.1)) ∧
      (∀ a' m m' k', Lc.Enter a m rest K a' m' k' →
        ∃ env', SI a.fn.body (lineariseFunc a.fn) a'.slots env' t k' ([], goto l)) ∧
      (cact a k.scopes).instances ((scopeSlots env).filter (· ∉ Lc.keptSlots (scopeSlots env) path)) =
        k.scopes.filter (· ∉ K.scopes) ∧
      Cfg.eraseEach k.scopes (k.scopes.filter (· ∉ K.scopes)) = K.scopes ∧
      ((scopeSlots env).filter (· ∉ Lc.keptSlots (scopeSlots env) path) = [] ↔ ∀ b ∈ k.scopes, b ∈ K.scopes) := by
  classical
  have hg := hs.gotos
  simp only [Lc.Stmt.gotosOk] at hg
  split at hg
  case h_2 => cases hg
  rename_i fs₀ t hseek
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨hpath, hord⟩, hin⟩ := hg
  generalize hSdef : scopeSlots env = S at hord hin ⊢
  generalize hPdef : (lineariseFunc a.fn).params.map (·.1) = P
  obtain ⟨hl, -, -, hbuilt⟩ := lineariseFunc_spec hck
  have hB := body_binders hck
  have hmem := Lc.mem_of_seek hseek
  have hsub := Lc.mem_cands_binders hmem.1
  have hfnd : (Lc.PathFrame.scopes fs₀).flatten.Nodup :=
    (hB.1.sublist hsub).sublist (List.sublist_append_left _ _)
  have hfP : ∀ x ∈ (Lc.PathFrame.scopes fs₀).flatten, x ∉ P := fun x hx => by
    rw [← hPdef]; exact hB.2 x (hsub.subset (List.mem_append_left _ hx))
  have hsc := hk.scopes_eq
  rw [hSdef, hPdef] at hsc
  obtain ⟨bs, hbase, hbs⟩ := hk.base
  rw [hPdef] at hbs
  have hnd := hk.nodup (params_nodup hck)
  rw [hSdef, hPdef] at hnd
  have hSP : ∀ x ∈ S, x ∉ P := fun x hx hx' => (List.nodup_append.1 hnd).2.2 x hx x hx' rfl
  have hdef := isSome_of_map hsc
  have hks : k.scopes = (S ++ P).filterMap a.slots := (filterMap_of_map hsc.symm).symm
  have hinK := inK_of_map hsc
  generalize hkp : Lc.keptPart a k.scopes fs₀ k.base = p
  obtain ⟨K, rest⟩ := p
  obtain ⟨pre, hfs, hbk, hKs, hfirst⟩ := keptPart_build a k.scopes hkp
  have hKk : ∀ b ∈ K.scopes, b ∈ k.scopes := by
    intro b hb
    rcases hKs b hb with h | h
    · exact h
    · rw [hbase] at h
      simp only [Lc.Cont.scopes, List.append_nil] at h
      obtain ⟨y, hy, hyb⟩ := of_inK hbs.symm b h
      exact hinK y (List.mem_append_right _ hy) b hyb
  have hK : K.scopes.map some = (frameSlots pre ++ P).map a.slots := by
    rw [hbk.scopes, List.map_append, hbase, hbs]; simp [Lc.Cont.scopes]
  have hpreF : ∀ x ∈ frameSlots pre, x ∈ (Lc.PathFrame.scopes fs₀).flatten := fun x hx => by
    rw [hfs, scopes_append, List.flatten_append]; exact List.mem_append_left _ (mem_frameSlots.1 hx)
  have hrestF : ∀ x ∈ (Lc.PathFrame.scopes rest).flatten, x ∈ (Lc.PathFrame.scopes fs₀).flatten := fun x hx => by
    rw [hfs, scopes_append, List.flatten_append]; exact List.mem_append_right _ hx
  have hpreS : ∀ x ∈ frameSlots pre, x ∈ S := by
    intro x hx
    obtain ⟨b, hbx⟩ := Option.isSome_iff_exists.1 (isSome_of_map hK x (List.mem_append_left _ hx))
    have hbK := inK_of_map hK x (List.mem_append_left _ hx) b hbx
    obtain ⟨y, hy, hyb⟩ := of_inK hsc b (hKk b hbK)
    have hxy := hinj x y b hbx hyb; subst hxy
    rcases List.mem_append.1 hy with h | h
    · exact h
    · exact absurd h (hfP x (hpreF x hx))
  have hpath' : path = Lc.PathFrame.scopes pre ++ Lc.PathFrame.scopes rest := by
    rw [← hpath, hfs, scopes_append]
  have hkeptS : Lc.keptScopes S path = Lc.PathFrame.scopes pre := by
    unfold Lc.keptScopes; rw [hpath']
    apply takeWhile_append
    · intro ss hss
      simp only [List.all_eq_true, decide_eq_true_eq]
      intro x hx; exact hpreS x (mem_frameSlots.2 (List.mem_flatten.2 ⟨ss, hss, hx⟩))
    · rcases hfirst with rfl | ⟨ss, fs', rfl, hno⟩
      · exact .inl rfl
      · refine .inr ⟨ss, Lc.PathFrame.scopes fs', rfl, ?_⟩
        cases hall : ss.all (· ∈ S)
        · rfl
        · simp only [List.all_eq_true, decide_eq_true_eq] at hall
          obtain ⟨bs', hbs'⟩ := keptOf_some (a := a) (keep := k.scopes) (ss := ss) fun x hx => by
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hdef x (List.mem_append_left _ (hall x hx)))
            exact ⟨b, hb, hinK x (List.mem_append_left _ (hall x hx)) b hb⟩
          rw [hno] at hbs'; cases hbs'
  have hkept : Lc.keptSlots S path = frameSlots pre := by simp only [Lc.keptSlots, hkeptS, frameSlots]
  rw [hkept] at hord ⊢
  have hrest : Lc.PathFrame.scopes rest = path.drop (Lc.keptScopes S path).length := by
    rw [hkeptS, hpath', List.drop_left]
  have hfnd' := hfnd
  rw [hfs, scopes_append, List.flatten_append] at hfnd'
  have hdisj : ∀ x ∈ frameSlots pre, x ∉ (Lc.PathFrame.scopes rest).flatten := fun x hx hx' =>
    (List.nodup_append.1 hfnd').2.2 x (mem_frameSlots.1 hx) x hx' rfl
  have hKbase : K.base = k.base := by rw [hbk.base (by rw [hbase]; rfl), hbase]
  have hKs' : K.scopes = (frameSlots pre ++ P).filterMap a.slots := (filterMap_of_map hK.symm).symm
  have hnot : k.scopes.filter (· ∉ K.scopes) = (S.filter (· ∉ frameSlots pre)).filterMap a.slots := by
    have e := filterMap_filter hinj (frameSlots pre ++ P) false hdef
    rw [filter_not_mem_append hSP] at e
    rw [hks, hKs']
    refine Eq.trans (List.filter_congr fun b _ => decide_not_eq) (e.trans ?_)
    congr 1
  have hknd : k.scopes.Nodup := hks ▸ nodup_filterMap hinj hnd
  refine ⟨fs₀, t, K, rest, hseek, hkp, ?_, labelId_of_hits hmem.2, by rw [hrest, hkeptS], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hKbase]
    exact keptPart_mono a hKk hkp fun b hb => hb
  · exact (List.nodup_append.1 hfnd').2.1
  · exact hK
  · intro x hx hx'
    rcases List.mem_append.1 hx' with h | h
    · exact hin x (by rw [← hrest]; exact hx) (hpreS x h)
    · exact hfP x (hrestF x hx) h
  · intro a' m m' k' hE
    obtain ⟨hbk', hout⟩ := enter_build hE (frameSlots_nodup (List.nodup_append.1 hfnd').2.1)
    have hbkpre : BuildK a'.slots pre k.base K := hbk.congr fun x hx => hout x fun h => hdisj x hx (mem_frameSlots.1 h)
    have hall := hbkpre.append hbk'
    rw [← hfs, hbase] at hall
    have htop : KI a.fn.body (lineariseFunc a.fn) a'.slots [] (.scope bs .stop) ([], .ret none []) := by
      refine .top ?_ hk.static
      rw [hPdef, ← hbs]
      exact List.map_congr_left fun x hx => hout x fun h => hfP x (hrestF x (mem_frameSlots.1 h)) hx
    obtain ⟨env', kt', st', hk', hs', hb'⟩ := cands_si hl a.fn.body htop (stmtOK_body hck hk.static) hbuilt hmem.1 hall
    obtain ⟨t₀, st₀, hcode, -⟩ := label_code hl (labelId_of_hits hmem.2) hb'
    exact ⟨env', kt', st', hk', hs', hb', hcode.symm⟩
  · rw [hnot]
    simp only [Cfg.Act.instances, cact]
    refine List.filter_eq_self.2 fun b hb => ?_
    obtain ⟨y, hy, hyb⟩ := List.mem_filterMap.1 hb
    exact decide_eq_true (hinK y (List.mem_append_left _ (List.mem_filter.1 hy).1) b hyb)
  · rw [eraseEach_nodup _ hknd]
    have e := filterMap_filter hinj (frameSlots pre ++ P) true hdef
    rw [filter_mem_append hSP, hord] at e
    rw [hKs', ← e, ← hks, ← hKs']
    refine List.filter_congr fun b hb => ?_
    simp [List.mem_filter, hb]
  · constructor
    · intro h b hb
      refine Classical.byContradiction fun hn => ?_
      have : b ∈ k.scopes.filter (· ∉ K.scopes) := List.mem_filter.2 ⟨hb, by simpa using hn⟩
      rw [hnot, h] at this; simp at this
    · intro h
      apply List.eq_nil_iff_forall_not_mem.2
      intro x hx
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hdef x (List.mem_append_left _ (List.mem_filter.1 hx).1))
      have h1 : b ∈ (S.filter (· ∉ frameSlots pre)).filterMap a.slots := List.mem_filterMap.2 ⟨x, hx, hb⟩
      rw [← hnot] at h1
      exact (List.mem_filter.1 h1).2 |> fun h2 => by simp at h2; exact h2 (h b (List.mem_filter.1 h1).1)

/-! ### `switch` -/

/-- **What a `switch` enters**: at a labelled statement `t` of its body,
through the frames `fs`, whose slots are bound once and are not those of
an enclosing scope or a parameter; after `Lc` enters them, the code of
`t` implements it. -/
theorem switch_enter {a : Lc.Act} (hck : a.fn.check = true) {env : List Ctl} {k : Lc.Cont} {kt : Tail} {st : St}
    {w : Bits} {sg : Bool} {e : Expr (.int w sg)} {body : Lc.Stmt} {fs : List Lc.PathFrame} {t : Lc.Stmt}
    (hk : KI a.fn.body (lineariseFunc a.fn) a.slots env k kt)
    (hs : StmtOK a.fn.body (lineariseFunc a.fn) env (.switch e body))
    (hb : Built (lineariseFunc a.fn) (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2)
    (hm : (fs, t) ∈ body.cands false) :
    ∃ l, t.labelId = some l ∧ (Lc.PathFrame.scopes fs).flatten.Nodup ∧
      (∀ x ∈ (Lc.PathFrame.scopes fs).flatten, x ∉ scopeSlots env ++ (lineariseFunc a.fn).params.map (·.1)) ∧
      (∀ a' m m' k', Lc.Enter a m fs (.block k) a' m' k' →
        ∃ env', SI a.fn.body (lineariseFunc a.fn) a'.slots env' t k' ([], goto l)) := by
  obtain ⟨hl, -, -, -⟩ := lineariseFunc_spec hck
  obtain ⟨l, hlab, -⟩ := Lc.mem_cands_label hm
  have hsub := Lc.mem_cands_binders hm
  have hbnd : body.binders.Nodup := hs.nodup
  have hfnd : (Lc.PathFrame.scopes fs).flatten.Nodup := (hbnd.sublist hsub).sublist (List.sublist_append_left _ _)
  have hout : ∀ x ∈ (Lc.PathFrame.scopes fs).flatten, x ∉ scopeSlots env ++ (lineariseFunc a.fn).params.map (·.1) := by
    intro x hx hx'
    have hxb : x ∈ (Lc.Stmt.switch e body).binders := hsub.subset (List.mem_append_left _ hx)
    rcases List.mem_append.1 hx' with h | h
    · exact hs.disj x hxb h
    · exact hs.par x hxb h
  refine ⟨l, hlab, hfnd, hout, fun a' m m' k' hE => ?_⟩
  obtain ⟨hbk, ho⟩ := enter_build hE (frameSlots_nodup hfnd)
  have hk' : KI a.fn.body (lineariseFunc a.fn) a'.slots env k kt :=
    hk.slots (fun x hx => ho x fun h => hout x (mem_frameSlots.1 h) (List.mem_append_left _ hx))
      (fun x hx => ho x fun h => hout x (mem_frameSlots.1 h) (List.mem_append_right _ hx))
  obtain ⟨env', kt', st', hk'', hs', hb'⟩ :=
    cands_si hl body (.block hk' (mat_runs hl hb.go)) (hs.switch _) hb hm hbk
  obtain ⟨t₀, st₀, hcode, -⟩ := label_code hl hlab hb'
  exact ⟨env', kt', st', hk'', hs', hb', hcode.symm⟩

/-! ### The shape of the code of a jump -/

theorem chain_shape : ∀ (cs : List (Expr .cint × Tail)) (fb : Tail) (st : St), cs ≠ [] →
    ∃ (c : Expr .cint) (tl fl : Cfg.Edge), (chain cs fb st).1 = ([], .branch c tl fl)
  | [], _, _, h => absurd rfl h
  | (c, tt) :: cs, fb, st, _ => ⟨c, _, _, rfl⟩

theorem switchTests_ne {w : Bits} {s : Bool} (e : Expr (.int w s)) (body : Lc.Stmt) (fb : Tail) :
    switchTests e body fb ≠ [] := by
  unfold switchTests
  split
  · simp
  · rename_i cs hcs; simpa using hcs

theorem switch_shape {w : Bits} {s : Bool} (e : Expr (.int w s)) (body : Lc.Stmt) (env : List Ctl) (kt : Tail)
    (st : St) : ∃ (c : Expr .cint) (tl fl : Cfg.Edge), (go (.switch e body) env kt st).1 = ([], .branch c tl fl) :=
  chain_shape _ _ _ (switchTests_ne _ _ _)

theorem goto_shape (l : Nat) (path : List (List SlotId)) (env : List Ctl) (kt : Tail) (st : St) :
    (go (.goto l path) env kt st).1.2 = goto l := rfl

end VerifiedCC.Compile.Linearise
