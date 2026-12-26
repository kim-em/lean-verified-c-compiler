/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic
import VerifiedCCSpec.C.Libc
import VerifiedCCSpec.C.CallSpec
import VerifiedCC.Proof.CStep.RetMem

/-!
# Waiting for `putchar`

The steps of the waiting state of a pending call to `putchar`, under its
contract (`Libc.putchar`): the environment idles, breaks its contract,
or returns as the contract allows.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- `putchar`'s allowed returns for the argument `c`: the result `r` and
the operations `ops`. -/
def PutcharRet (c r : BitVec 32) (ops : List EnvOp) : Prop :=
  (r = (c.truncate 8).zeroExtend 32 ∧ ops = [.output 1 (c.truncate 8)]) ∨
    (r = Libc.eof ∧ (ops = [] ∨ ops = [.output 1 (c.truncate 8)]))

theorem PutcharRet.envOps {c r : BitVec 32} {ops : List EnvOp} (h : PutcharRet c r ops) {A : Nat → Prop}
    {m m₁ : Mem} (ho : m.EnvOps A ops m₁) : m₁ = m := by
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl | rfl⟩
  · cases ho with | output h => cases h; rfl
  · cases ho; rfl
  · cases ho with | output h => cases h; rfl

theorem PutcharRet.envOps_exists {c r : BitVec 32} {ops : List EnvOp} (h : PutcharRet c r ops) {A : Nat → Prop}
    (m : Mem) : m.EnvOps A ops m := by
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl | rfl⟩
  · exact .output .nil
  · exact .nil
  · exact .output .nil

theorem PutcharRet.not_placeFail {c r : BitVec 32} {ops : List EnvOp} (h : PutcharRet c r ops) {A : Nat → Prop}
    {m : Mem} : ¬ m.EnvPlaceFail A ops := by
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl | rfl⟩ <;> intro hf <;> (repeat cases hf; rename_i hf) <;> cases hf

/-- A response with its layout witness erased (`Event.erase`) is a
return exactly when the response is: a return has no witness. -/
theorem erase_eq_extRet {ev : Event} {v : Option AbiVal} {ops : List EnvOp} :
    ev.erase = .extRet v ops ↔ ev = .extRet v ops := by
  cases ev <;> simp

/-- **The steps of a pending `putchar` call** (module documentation). -/
theorem step_putcharWait {L : Linked} {E : EnvSpec} {log : List Event} {cv : BitVec 32} {hist : List Event}
    {rt : QualType} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}
    (hE : E.contract "putchar" = Libc.putchar) (hod : a.outDest = none)
    (hnr : ¬ ∃ d ∈ L.funDecls ⟨none, "putchar"⟩, d.2.noreturn = true)
    {l : Option Event} {s : State}
    (hs : Step L E log (.wait (.pending "putchar" [.mk 32 cv] hist rt e c k a :: stk) m) l s) :
    (l = none ∧ s = .wait (.pending "putchar" [.mk 32 cv] hist rt e c k a :: stk) m) ∨
      (∃ ev, l = some ev ∧ s = .envWrong) ∨
      ∃ r ops m₂ v fp e', l = some (.extRet (some (.mk 32 r)) ops) ∧ PutcharRet cv r ops ∧
        OfAbiRet L (L.comps a.unit) (L.enums a.unit) m rt.ty.nonAtomic (some (.mk 32 r)) m₂ v ∧
        PlugRet e (.hole fp) (.val v fp.settleCall) e' ∧ s = .expr e' c k a stk m₂.popView := by
  cases hs with
  | envIdle => exact .inl ⟨rfl, rfl⟩
  | envBad => exact .inr (.inl ⟨_, rfl, rfl⟩)
  | extRet hal hops hof hp =>
    simp only [hE, Libc.putchar] at hal
    obtain ⟨c', hc', r, ops, he, hr⟩ := hal
    simp only [List.cons.injEq, AbiVal.mk.injEq, and_true] at hc'
    obtain ⟨-, rfl⟩ := hc'
    cases he
    have := PutcharRet.envOps hr hops; subst this
    have ha : { a with outDest := none } = a := by cases a; cases hod; rfl
    unfold ExtRetVal at hof
    split at hof
    · obtain ⟨-, _, _, _, _, _, _, hp', -⟩ := hof
      rw [hod] at hp'; cases hp'
    · exact .inr (.inr ⟨_, _, _, _, _, _, rfl, hr, hof, hp, by rw [ha, hod]; rfl⟩)
  | callIn hok => simp [ContractOK, hE, Libc.putchar] at hok
  | callInVol hok => simp [ContractOK, hE, Libc.putchar] at hok
  | callInUB hok => simp [ContractOK, hE, Libc.putchar] at hok
  | exit hok => simp [ContractOK, hE, Libc.putchar] at hok
  | abort hok => simp [ContractOK, hE, Libc.putchar] at hok
  | envStep hal => simp [hE, Libc.putchar] at hal
  | envPlaceUB hro hok _ hpf =>
    simp only [ContractOK, hE, Libc.putchar] at hok
    obtain ⟨c', hc', r, ops, he, hr⟩ := hok
    rw [erase_eq_extRet] at he; subst he
    simp only [List.cons.injEq, AbiVal.mk.injEq, and_true] at hc'
    obtain ⟨-, rfl⟩ := hc'
    simp only [envRespOps, Option.some.injEq] at hro; subst hro
    exact absurd hpf (PutcharRet.not_placeFail hr)
  | asmBad => exact .inr (.inl ⟨_, rfl, rfl⟩)
  | extRetNoreturnUB _ _ _ hd => exact absurd hd hnr

/-! ### The call -/

/-- Integer arguments share nothing: in a memory where everything the
environment reaches is shared, the closure is the memory itself. -/
theorem exposeClosure_ints {m m₂ : Mem} {vs : List Val} (hvs : ∀ v ∈ vs, ∃ x, v = .int x)
    (hcl : m.EnvClosed) (h : m.ExposeClosure vs m₂) : m₂ = m := by
  have hr : ∀ b, m.Reachable vs b → m.Reachable [] b := by
    rintro b ⟨ha, hx | ⟨v, hv, hvr⟩ | hw⟩
    · exact ⟨ha, .inl hx⟩
    · obtain ⟨x, rfl⟩ := hvs v hv; cases hvr
    · exact ⟨ha, .inr (.inr hw)⟩
  cases h with
  | done => rfl
  | step hs _ =>
    obtain ⟨hreach, hb, hsh, -⟩ := hs
    rw [hcl _ _ (hr _ hreach) hb] at hsh; cases hsh

/-- Integer arguments as ABI values: the memory is unchanged. -/
theorem toAbiList_ints {T : Target} {cs : Array Composite} {es : Array EnumInfo} {m m' : Mem}
    {tvs : List (CType × Val)} {abis : List AbiVal}
    (hi : ∀ tv ∈ tvs, (∃ ik, tv.1 = .int ik) ∧ ∃ x, tv.2 = .int x) (h : ToAbiList T cs es m tvs m' abis) :
    m' = m := by
  induction h with
  | nil => rfl
  | cons ha _ ih =>
    rename_i t v _ _ _ _
    obtain ⟨⟨ik, ht⟩, x, hv⟩ := hi (t, v) (by simp)
    simp only at ht hv; subst ht; subst hv
    cases ha
    exact ih fun tv h => hi tv (by simp [h])

/-- The callee of every ready call in `r` is a function of the
environment, called with integer arguments of integer types. -/
def CallsExternal (m : Mem) (r : RExpr) : Prop :=
  ∀ fn args fty gen ty kids x e' p vs fps b blk, Plug r (.op (.call fn args fty gen) ty kids) x e' →
    valsOf kids = some (.ptr p :: vs, fps) → (∃ s, m.norm p = .blk b 0 s) → m.blocks b = some blk →
    (∃ sym, blk.kind = .function none sym) ∧ (∀ v ∈ vs, ∃ x, v = .int x) ∧
      (∀ tv ∈ (args.toList.map (·.ty.ty)).zip vs, (∃ ik, tv.1 = .int ik) ∧ ∃ x, tv.2 = .int x) ∧
      ∀ c, fty.ret.ty ≠ .composite c

/-- **A call to the environment** (`CallStep.external`) with integer
arguments: its event, and the environment has control, the memory
changed only by the resolution of the shared bytes' dead fragments
(`Mem.RevealShared`) and the record of the call; or, where no
resolution exists, the placement refusal (`CallStep.placeRefused`). -/
theorem callStep_external {L : Linked} {E : EnvSpec} {log : List Event} {r : RExpr} {c : ExprCont} {k : Cont}
    {a : Act} {stk : List Frame} {m : Mem} {l : Option Event} {s : State}
    (hx : CallsExternal m r) (hcl : m.EnvClosed) (hs : CallStep L E log r c k a stk m l s) :
    (l = none ∧ s = .refused) ∨ ∃ fn args fty gen ty kids e' p vs fps sym abis sp h m₃,
      Plug r (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e' ∧
      valsOf kids = some (.ptr p :: vs, fps) ∧
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m ((args.toList.map (·.ty.ty)).zip vs) m abis ∧
      m.RevealShared m₃ ∧
      l = some (.extCall sym abis sp) ∧ s = .wait (.pending sym abis [] fty.ret e' c k a :: stk) (m₃.recordExt sym h ⟨a.unit, fty, args.toList.map (·.ty.ty), vs⟩).pushView := by
  cases hs with
  | internal hp hv _ hn hb _ hk =>
    obtain ⟨⟨sym, hk'⟩, -⟩ := hx _ _ _ _ _ _ _ _ _ _ _ _ _ hp hv ⟨_, hn⟩ hb
    rw [hk] at hk'; cases hk'
  | internalVol hp hv _ hn hb _ hk =>
    obtain ⟨⟨sym, hk'⟩, -⟩ := hx _ _ _ _ _ _ _ _ _ _ _ _ _ hp hv ⟨_, hn⟩ hb
    rw [hk] at hk'; cases hk'
  | internalVa hp hv _ hn hb _ hk | internalMem hp hv _ hn hb _ hk | internalMemVol hp hv _ hn hb _ hk =>
    obtain ⟨⟨sym, hk'⟩, -⟩ := hx _ _ _ _ _ _ _ _ _ _ _ _ _ hp hv ⟨_, hn⟩ hb
    rw [hk] at hk'; cases hk'
  | externalMem hp hv _ hn hb _ _ _ _ _ _ _ _ _ _ hr | placeMemRefused hp hv _ hn hb _ _ _ _ _ _ _ _ _ _ hr =>
    obtain ⟨-, -, -, hnc⟩ := hx _ _ _ _ _ _ _ _ _ _ _ _ _ hp hv ⟨_, hn⟩ hb
    rw [retInMem_of_notComp hnc] at hr; cases hr
  | external hp hv _ hn hb _ _ _ _ _ _ hta _ hcl' hrs =>
    obtain ⟨-, hvs, hints, -⟩ := hx _ _ _ _ _ _ _ _ _ _ _ _ _ hp hv ⟨_, hn⟩ hb
    have e₁ := toAbiList_ints hints hta; subst e₁
    have e₂ := exposeClosure_ints hvs hcl hcl'; subst e₂
    exact .inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp, hv, hta, hrs, rfl, rfl⟩
  | placeRefused => exact .inl ⟨rfl, rfl⟩

/-- `putchar`'s result as an `int`: the memory unchanged, the value the
result's bits as a signed integer. -/
theorem ofAbiRet_int {L : Linked} {cs : Array Composite} {es : Array EnumInfo} {m m₂ : Mem} {r : BitVec 32}
    {v : Val} (hsg : L.target.isSigned .int = true)
    (h : OfAbiRet L cs es m (.int .int) (some (.mk 32 r)) m₂ v) : m₂ = m ∧ v = .int r.toInt := by
  cases h with
  | val h =>
    generalize ha : AbiVal.mk 32 r = av at h
    cases h with
    | int _ _ hs =>
      injection ha with hn hr
      rename_i n w _ _
      have hn' : n = 4 := by omega
      subst hn'
      cases hr
      simp [hsg]

end VerifiedCC.Logic
