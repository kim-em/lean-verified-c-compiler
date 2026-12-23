/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.LinkExec

/-!
# Link monotonicity for the call-in bridge (#913)

`CImplementsFrom.link`: a function whose body the bridge proves
(`BodyOK`, `cImplements_of_exec`) in a link `L` whose units make no
call (`Linked.NoCalls`, premise (B)) keeps its specification in every
extension `L'` of `L` (`Extends`: `L`'s units first, the same target and
profile, the same names and string literals at `L`'s units, and no new
`_Noreturn` on a function `L` defines), relative to the invariant that
also bounds the units named by the variadic slots (`NB`): a slot an
added unit's variadic call left is read with that unit's tables, which
`L` does not have.
-/

namespace VerifiedCC.Logic.Link

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic.NoCall VerifiedCC.Logic.CallIn

variable {E : EnvSpec} {L L' : Linked}

/-! ### The tables of the extension -/

theorem mem_funDecls {s : Sym} {u : Nat} {d : FunctionDecl} :
    (u, d) ∈ L.funDecls s ↔ ∃ P, L.units[u]? = some P ∧ d ∈ P.functions.toList ∧ symOf u d.symbol d.linkage = s := by
  unfold Linked.funDecls Linked.unitsOf
  constructor
  · intro h
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq] at h
    obtain ⟨⟨u₀, P⟩, hP, d', ⟨hd, hs⟩, rfl, rfl⟩ := h
    refine ⟨P, ?_, hd, hs⟩
    split at hP
    · split at hP
      · simp only [List.mem_singleton, Prod.mk.injEq] at hP
        obtain ⟨rfl, rfl⟩ := hP; assumption
      · simp at hP
    · simp only [List.mem_map, Prod.mk.injEq] at hP
      obtain ⟨⟨P', u'⟩, hm, rfl, rfl⟩ := hP
      exact List.mk_mem_zipIdx_iff_getElem?.1 hm
  · rintro ⟨P, hP, hd, hs⟩
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
    refine ⟨(u, P), ?_, d, ⟨hd, hs⟩, rfl, rfl⟩
    split
    · rename_i u₀ hu₀
      have : u₀ = u := by
        rw [← hs] at hu₀; unfold symOf at hu₀; split at hu₀ <;> simp_all
      subst this
      simp [hP]
    · simp only [List.mem_map, Prod.mk.injEq]
      exact ⟨(P, u), List.mk_mem_zipIdx_iff_getElem?.2 hP, rfl, rfl⟩

theorem mem_funDefs {s : Sym} {u : Nat} {d : FunctionDecl} {b : FunctionBody} :
    (u, d, b) ∈ L.funDefs s ↔ (u, d) ∈ L.funDecls s ∧ d.body = some b := by
  unfold Linked.funDefs
  simp only [List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u', d'⟩, hm, b', hb, rfl, rfl, rfl⟩; exact ⟨hm, hb⟩
  · rintro ⟨hm, hb⟩; exact ⟨(u, d), hm, b, hb, rfl, rfl, rfl⟩

theorem Extends.funDecls_sub (hx : Extends E L L') {s : Sym} {u : Nat} {d : FunctionDecl}
    (h : (u, d) ∈ L.funDecls s) : (u, d) ∈ L'.funDecls s := by
  obtain ⟨P, hP, hd, hs⟩ := mem_funDecls.1 h
  have hu : u < L.units.length := (List.getElem?_eq_some_iff.1 hP).1
  exact mem_funDecls.2 ⟨P, (hx.units_lt hu).trans hP, hd, hs⟩

theorem Extends.funDefs_sub (hx : Extends E L L') {s : Sym} {u : Nat} {d : FunctionDecl} {b : FunctionBody}
    (h : (u, d, b) ∈ L.funDefs s) : (u, d, b) ∈ L'.funDefs s := by
  obtain ⟨h₁, h₂⟩ := mem_funDefs.1 h
  exact mem_funDefs.2 ⟨hx.funDecls_sub h₁, h₂⟩

/-- A unit `L` defines a function of is one of `L`'s. -/
theorem funDefIn_lt {u : Nat} {f : String} {db} (h : L.funDefIn u f = some db) : u < L.units.length := by
  unfold Linked.funDefIn at h
  cases hu : L.units[u]? with
  | none => rw [hu] at h; cases h
  | some P => exact (List.getElem?_eq_some_iff.1 hu).1

theorem Extends.funDefIn (hx : Extends E L L') {u : Nat} (hu : u < L.units.length) (f : String) :
    L'.funDefIn u f = L.funDefIn u f := by
  unfold Linked.funDefIn; rw [hx.units_lt hu]

theorem Extends.callInTarget (hx : Extends E L L') {m : Mem} {fa u : Nat} {d : FunctionDecl} {b : FunctionBody} :
    CallInTarget L m fa u d b → CallInTarget L' m fa u d b := by
  rintro ⟨bk, blk, f, h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨bk, blk, f, h1, h2, h3, h4, h5, (hx.funDefIn (funDefIn_lt h6) f).trans h6, h7⟩

theorem Extends.callInTarget_back (hx : Extends E L L') {m : Mem} {fa u : Nat} {d : FunctionDecl} {b : FunctionBody}
    (hu : u < L.units.length) : CallInTarget L' m fa u d b → CallInTarget L m fa u d b := by
  rintro ⟨bk, blk, f, h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨bk, blk, f, h1, h2, h3, h4, h5, (hx.funDefIn hu f).symm.trans h6, h7⟩

theorem Extends.targetIn (hx : Extends E L L') {m : Mem} {ops : List EnvOp} {fa u : Nat} {d : FunctionDecl}
    {b : FunctionBody} (hu : u < L.units.length) (h : TargetIn L' E m ops fa u d b) : TargetIn L E m ops fa u d b :=
  fun m₁ hm => ⟨hx.callInTarget_back hu (h m₁ hm).1, fun _ _ _ ht => (h m₁ hm).2 _ _ _ (hx.callInTarget ht)⟩

theorem Extends.contractOK (hx : Extends E L L') {log : List Event} {m : Mem} {stk : List Frame} {ev : Event} :
    ContractOK L' E log m stk ev ↔ ContractOK L E log m stk ev := by
  match stk with
  | [] => exact Iff.rfl
  | f :: _ => cases f <;> simp only [ContractOK, hx.profile]

/-- The arguments of a call in, read in two links that agree on the
callee's unit. -/
theorem inArgs_agree {L L' : Linked} {m : Mem} {u : Nat} {d : FunctionDecl} {body : FunctionBody} {args : List AbiVal}
    {m₂ : Mem} {vs : List Val} {dest : Option Ptr} (ht : L'.target = L.target) (hc : L'.comps u = L.comps u)
    (he : L'.enums u = L.enums u) (h : InArgs L m u d body args m₂ vs dest) : InArgs L' m u d body args m₂ vs dest := by
  cases h with
  | scalar hr h => exact .scalar (by rw [ht, hc]; exact hr) (by rw [ht, hc, he]; exact h)
  | mem hr ha hn hal hres hb hw hv h =>
    exact .mem (by rw [ht, hc]; exact hr) (by rw [ht, hc, he]; exact ha) (by rw [ht, hc, he]; exact hn)
      (by rw [ht, hc, he]; exact hal) hres hb hw hv (by rw [ht, hc, he]; exact h)

theorem Extends.callAdmits (hx : Extends E L L') {m : Mem} {fa : Nat} {args : List AbiVal} {ops : List EnvOp}
    (h : CallAdmits L' E m fa args ops) : CallAdmits L E m fa args ops := by
  intro u d body m₁ m₂ vs dest ht hcov hops hd
  obtain ⟨_, _, _, _, _, _, _, _, h6, _⟩ := id ht
  have hu := funDefIn_lt h6
  have hA := hx.agreeAt hu
  obtain ⟨m₂', rs, a', m₃, bs, hr, hb⟩ := h u d body m₁ m₂ vs dest (hx.callInTarget ht)
    (by rw [hA.target, hA.comps, hA.enums]; exact hcov) hops (inArgs_agree hA.target hA.comps hA.enums hd)
  exact ⟨m₂', rs, a', m₃, bs, bindRes_agree (a := Act.startIn u d body dest) hA.symm hr,
    bindParams_agree (a := Act.startIn u d body dest) hA.symm hb⟩

/-- The definition of `sym` is `L'`'s only one, if it has one. -/
theorem Extends.funDefs_eq (hx : Extends E L L') {sym : Sym} {u : Nat} {d : FunctionDecl} {b : FunctionBody}
    (hdefs : L.funDefs sym = [(u, d, b)]) {x} (h' : L'.funDefs sym = [x]) : x = (u, d, b) := by
  have hm := hx.funDefs_sub (s := sym) (u := u) (d := d) (b := b) (by rw [hdefs]; exact List.mem_singleton_self _)
  rw [h'] at hm; exact (List.mem_singleton.1 hm).symm

/-- Whether the function of a definition `L` has is `_Noreturn` is the
same in `L'` (b-nr). -/
theorem Extends.noreturn_iff (hx : Extends E L L') {sym : Sym} {u : Nat} {d : FunctionDecl} {b : FunctionBody}
    (hdefs : L.funDefs sym = [(u, d, b)]) : L'.NoreturnFn d ↔ L.NoreturnFn d := by
  unfold Linked.NoreturnFn
  constructor
  · rintro (h | ⟨hl, h⟩)
    · exact .inl h
    · refine .inr ⟨hl, ?_⟩
      apply hx.noreturn d.symbol _ h
      have hm : (u, d, b) ∈ L.funDefs sym := by rw [hdefs]; exact List.mem_singleton_self _
      obtain ⟨⟨_, _, _, hs⟩, _⟩ := (mem_funDefs.1 hm).imp_left mem_funDecls.1
      rw [show sym = ⟨none, d.symbol⟩ by rw [← hs]; simp [symOf, hl]] at hm
      exact List.ne_nil_of_mem hm
  · rintro (h | ⟨hl, d', hd, hn⟩)
    · exact .inl h
    · exact .inr ⟨hl, d', hx.funDecls_sub hd, hn⟩

/-! ### The start of the body -/

theorem bindParams_body {a m ps vs a' m' bs} (h : BindParams L a m ps vs a' m' bs) : a'.body = a.body := by
  induction h with
  | nil => rfl
  | _ => simp_all [Act.bind]

theorem stkNC_of_callerStack {stk : List Frame} (h : CallerStack stk) : stkNC stk = true := by
  match stk, h with
  | [], _ => rfl
  | .pending .. :: _, _ => rfl
  | .asm .. :: _, _ => rfl

theorem nb_freeAll_closure {B : Nat} {m m₃ : Mem} {bs : List BlockId} {roots : List Val} (h : NB B m)
    (hc : (m.freeAll bs).ExposeClosure roots m₃) : NB B m₃ :=
  NB.of_eq h ((Mem.ExposeClosure.va hc).trans (VaSlots.freeAll_va m bs))

/-! ### The bridge -/

/-- **`BodyOK` in `L` gives `BodyOKWith NB NB` in `L'`.** -/
theorem Extends.bodyOK (hx : Extends E L L') (hnc : L.NoCalls) {spec : CallSpec} {sym : Sym} {u : Nat}
    {d : FunctionDecl} {body : FunctionBody} {n : Nat} (hdefs : L.funDefs sym = [(u, d, body)])
    (hB : BodyOK L E spec u d body n) :
    BodyOKWith (NB L.units.length) (NB L.units.length) L' E spec u d body n := by
  intro stk m log fa args ops lo top m₁ m₂ vs a' m₃ bs hs hw hw₁ hc hN hinv hta hops hcon ht hp had hd hb
  have hm : (u, d, body) ∈ L.funDefs sym := by rw [hdefs]; exact List.mem_singleton_self _
  obtain ⟨⟨P, hP, hdP, -⟩, hbody⟩ := (mem_funDefs.1 hm).imp_left mem_funDecls.1
  have hu : u < L.units.length := (List.getElem?_eq_some_iff.1 hP).1
  have hA := hx.agreeAt hu
  rw [hA.target, hA.comps, hA.enums] at hd
  have hb' := bindParams_agree (a := Act.start u d body) hA.symm hb
  have hE := hB stk m log fa args ops lo top m₁ m₂ vs a' m₃ bs hs hw hw₁ hc (fun m₁' h => (hinv m₁' h).1)
    (hx.targetIn hu hta) hops (hx.contractOK.1 hcon) (hx.callInTarget_back hu ht) hp (hx.callAdmits had) hd hb'
  obtain ⟨hfn, hun, -⟩ := bindParams_act hb'
  have hg : Good L L' L.units.length (.stmt body.body (.endBlock bs .stop) a' (recordEv stk (.callIn fa args ops lo top)) m₃) := by
    refine ⟨?_, ?_, callerStack_recordEv hs _, ?_⟩
    · rw [hun]; exact hx.ctxAgree hu
    · rw [hfn]; exact hx.noreturn_iff hdefs
    · exact NB.of_eq hN ((BindParams.va hb').trans (OfAbiList.va hd))
  have hnc' : stNC (.stmt body.body (.endBlock bs .stop) a' (recordEv stk (.callIn fa args ops lo top)) m₃) = true := by
    have h1 := hnc P (List.mem_of_getElem? hP) d hdP body hbody
    have h2 := bindParams_body hb'
    simp only [stNC, kNC, actNC, h2, Act.start, h1, stkNC_of_callerStack (callerStack_recordEv hs _),
      Bool.and_self]
  refine (exec_agree hE hg hnc').mono ?_
  rintro st ⟨hq, hgs, -⟩
  obtain ⟨x, k, a₁, m', rfl, hfn', hw', hx', hP'⟩ := hq
  refine ⟨x, k, a₁, m', rfl, hfn', hw', hx', fun m₃' m₄ h hr =>
    ⟨hP' m₃' m₄ h hr, (nb_freeAll_closure hgs.2.2.2 h).of_eq hr.va⟩⟩

/-- **Link monotonicity of the call-in bridge** (#913): a function whose
body the bridge proves in `L` (`BodyOK`, as `cImplements_of_exec` asks)
implements its specification in every extension `L'` of `L`, when the
units of `L` make no call (B; the units `L'` adds may call anything),
relative to the baseline invariant and the
bound on the units the variadic slots name (`NB`). -/
theorem _root_.VerifiedCC.C.CImplementsFrom.link (hx : Extends E L L') (hnc : L.NoCalls) {spec : CallSpec}
    {sym : Sym} {u : Nat} {d : FunctionDecl} {body : FunctionBody} {n : Nat} (hdefs : L.funDefs sym = [(u, d, body)])
    (hvol : hasVolParam body = false) (hf : RetFacts L (Act.start u d body) n) (hB : BodyOK L E spec u d body n) :
    CImplementsFrom L' E (fun m => m.EnvClosed ∧ NB L.units.length m) sym spec := by
  by_cases hdefs' : L'.funDefs sym = [(u, d, body)]
  · have hf' : RetFacts L' (Act.start u d body) n := by
      obtain ⟨hd, hnr, rk, hret, hsz⟩ := hf
      exact ⟨hd, fun h => hnr ((hx.noreturn_iff hdefs).1 h), rk, hret, by rw [hx.target]; exact hsz⟩
    exact cImplementsFrom_of_exec hdefs' hvol hf' (hx.bodyOK hnc hdefs hB) fun m h => NB.of_eq h rfl
  · intro stk m log fa args ops lo top _ _ _ hsa
    obtain ⟨u₀, d₀, b₀, h₀, -⟩ := hsa
    exact absurd (h₀.trans (by rw [hx.funDefs_eq hdefs h₀])) hdefs'

end VerifiedCC.Logic.Link

namespace VerifiedCC.Logic.Link

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic.CallIn

/-- `CImplementsFrom.link` for a body that returns in the memory it starts
in (`BodyRetOK`, as `cImplements_of_exec_ret` asks). -/
theorem _root_.VerifiedCC.C.CImplementsFrom.link_ret {E : EnvSpec} {L L' : Linked} (hx : Extends E L L')
    (hnc : L.NoCalls) {spec : CallSpec} {sym : Sym} {u : Nat} {d : FunctionDecl} {body : FunctionBody} {n : Nat}
    (hdefs : L.funDefs sym = [(u, d, body)]) (hvol : hasVolParam body = false) (hf : RetFacts L (Act.start u d body) n)
    (hB : BodyRetOK L E spec u d body n) :
    CImplementsFrom L' E (fun m => m.EnvClosed ∧ NB L.units.length m) sym spec :=
  CImplementsFrom.link hx hnc hdefs hvol hf hB.bodyOK

end VerifiedCC.Logic.Link
