/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Putchar
import VerifiedCCSpec.C.Libc.Stdio

/-!
# Waiting in an output call

The steps of the waiting state of a pending call whose contract admits
only the responses of an output call (`printf`, `puts`, `fputs`:
`Libc.OutResp`, an `envStep` or an `extRet`): the environment idles,
breaks its contract, makes a partial response (`envStep`), the call
staying pending with the response in its history, or returns
(`step_outWait`).

A response's operations are outputs and reads (`Libc.OutOps`) of the
addresses `R` the contract admits. A read of a pointer fragment reveals
and exposes the pointer's block, which may change the memory or have no
placement (`Step.envPlaceUB`). The read-specific placement premise of
docs/design/TRACKER-THEOREMS.md section 10.2 is `NoFragsAt`: no shared
byte at an address of `R` is a fragment. With it, in a closed memory
(`Mem.EnvClosed`), the operations leave the memory as it was
(`envOps_outOps`), and no response reaches the placement fallback
(`not_placeFail_outOps`). `Mem.EnvClosed` at the yield is not enough
on its own (section 10.2): a fragment of a revealed pointer read as an
integer exposes the pointer's block.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- **No shared byte at an address `R` admits is a pointer fragment**
in `m` (module documentation). -/
def NoFragsAt (m : Mem) (R : Nat → Prop) : Prop :=
  ∀ a b blk base, R a → m.SharedAt a b blk base → ∀ p i, blk.contents (a - base) ≠ .frag p i

theorem NoFragsAt.mono {m : Mem} {R R' : Nat → Prop} (h : NoFragsAt m R) (hR : ∀ x, R' x → R x) :
    NoFragsAt m R' :=
  fun a b blk base ha => h a b blk base (hR a ha)

/-- In a closed memory, sharing what the environment reaches already
changes nothing. -/
theorem exposeClosure_nil_eq {m m' : Mem} (hcl : m.EnvClosed) (h : m.ExposeClosure [] m') : m' = m :=
  exposeClosure_ints (vs := []) (by simp) hcl h

/-- Exposing the fragments of a byte that is no fragment changes nothing. -/
theorem exposeFrags_single_eq {m m₁ : Mem} {x : AByte} (hx : ∀ p i, x ≠ .frag p i) (h : m.ExposeFrags [x] m₁) :
    m₁ = m := by
  cases h with
  | fragLive => exact absurd rfl (hx _ _)
  | fragDead => exact absurd rfl (hx _ _)
  | other _ h => cases h; rfl

/-- A read at an address with no fragment, in a closed memory, leaves it
as it was. -/
theorem readOK_eq {m m' : Mem} {R : Nat → Prop} {a : Nat} {v : BitVec 8} (hcl : m.EnvClosed)
    (hnf : NoFragsAt m R) (ha : R a) (h : m.ReadOK a v m') : m' = m := by
  obtain ⟨b, blk, base, m₁, hsh, hf, -, hc⟩ := h
  have := exposeFrags_single_eq (hnf a b blk base ha hsh) hf; subst this
  exact exposeClosure_nil_eq hcl hc

/-- **An output call's operations leave the memory as it was**, where
no byte they may read is a fragment. -/
theorem envOps_outOps {A R : Nat → Prop} {m m' : Mem} {ops : List EnvOp} (hcl : m.EnvClosed)
    (hnf : NoFragsAt m R) (hops : Libc.OutOps R ops) (h : m.EnvOps A ops m') : m' = m := by
  induction ops generalizing m with
  | nil => cases h; rfl
  | cons op ops ih =>
    have hops' : Libc.OutOps R ops := fun o ho => hops o (List.mem_cons_of_mem _ ho)
    rcases hops op List.mem_cons_self with ⟨v, rfl⟩ | ⟨a, v, rfl, ha⟩
    · cases h with | output h => exact ih hcl hnf hops' h
    · cases h with
      | read hr h =>
        have := readOK_eq hcl hnf ha hr; subst this
        exact ih hcl hnf hops' h

/-- **An output call's operations have a placement**, where no byte
they may read is a fragment: they never reach `Step.envPlaceUB`. -/
theorem not_placeFail_outOps {A R : Nat → Prop} {m : Mem} {ops : List EnvOp} (hcl : m.EnvClosed)
    (hnf : NoFragsAt m R) (hops : Libc.OutOps R ops) : ¬ m.EnvPlaceFail A ops := by
  intro hf
  induction ops generalizing m with
  | nil => cases hf
  | cons op ops ih =>
    have hops' : Libc.OutOps R ops := fun o ho => hops o (List.mem_cons_of_mem _ ho)
    rcases hops op List.mem_cons_self with ⟨v, rfl⟩ | ⟨a, v, rfl, ha⟩
    · cases hf with | output hf => exact ih hcl hnf hops' hf
    · cases hf with
      | readExpose hsh _ _ hne => exact hne ⟨_, .other (hnf _ _ _ _ ha hsh) .nil⟩
      | readClosure hsh hf' _ hne =>
        have := exposeFrags_single_eq (hnf _ _ _ _ ha hsh) hf'; subst this
        exact hne ⟨_, .done hcl⟩
      | read hr hf =>
        have := readOK_eq hcl hnf ha hr; subst this
        exact ih hcl hnf hops' hf

/-- A response of an output call: a partial one (`envStep`) or the
return (`extRet`). -/
def IsResp : Event → Prop
  | .envStep _ => True
  | .extRet _ _ => True
  | _ => False

/-- `Libc.OutResp` admits only the responses of an output call. -/
theorem OutResp.isResp {R : Nat → Prop} {ok bad : BitVec 32 → Prop} {text : List (BitVec 8)} {hist : List Event}
    {ev : Event} (h : Libc.OutResp R ok bad text hist ev) : IsResp ev := by
  cases ev <;> simp_all [Libc.OutResp, IsResp]

theorem envRespOps_erase (ev : Event) : envRespOps ev.erase = envRespOps ev := by
  cases ev <;> rfl

/-- **The steps of a pending output call** (module documentation), its
contract admitting only `IsResp` responses (`hshape`), whose operations
are `Libc.OutOps R` (`hreads`), in a closed memory with no fragment at
`R` (`NoFragsAt`), and with no `_Noreturn` declaration of the function
linked (`hnr`, `Step.extRetNoreturnUB`, C17 6.7.4p8). -/
theorem step_outWait {L : Linked} {E : EnvSpec} {log : List Event} {f : String} {args : List AbiVal}
    {hist : List Event} {rt : QualType} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} {R : Nat → Prop}
    (hshape : ∀ std hl args' hist' V₀ V ev, (E.contract f).allowed std hl args' hist' V₀ V ev → IsResp ev)
    (hreads : ∀ ev ops, (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView log)) args
      (Event.eraseLog hist) m.lastView m.sharedView ev → envRespOps ev = some ops → Libc.OutOps R ops)
    (hnr : ¬ ∃ d ∈ L.funDecls ⟨none, f⟩, d.2.noreturn = true)
    (hcl : m.EnvClosed) (hnf : NoFragsAt m R)
    {l : Option Event} {s : State} (hs : Step L E log (.wait (.pending f args hist rt e c k a :: stk) m) l s) :
    (l = none ∧ s = .wait (.pending f args hist rt e c k a :: stk) m) ∨
      (∃ ev, l = some ev ∧ s = .envWrong) ∨
      (∃ ops, l = some (.envStep ops) ∧
        (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView log)) args
          (Event.eraseLog hist) m.lastView m.sharedView (.envStep ops) ∧
        s = .wait (.pending f args (hist ++ [.envStep ops]) rt e c k a :: stk) m) ∨
      ∃ r ops m₂ v fp e', l = some (.extRet r ops) ∧
        (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView log)) args
          (Event.eraseLog hist) m.lastView m.sharedView (.extRet r ops) ∧
        OfAbiRet L (L.comps a.unit) (L.enums a.unit) m rt.ty.nonAtomic r m₂ v ∧
        PlugRet e (.hole fp) (.val v fp.settleCall) e' ∧ s = .expr e' c k a stk m₂.popView := by
  cases hs with
  | envIdle => exact .inl ⟨rfl, rfl⟩
  | envBad => exact .inr (.inl ⟨_, rfl, rfl⟩)
  | asmBad => exact .inr (.inl ⟨_, rfl, rfl⟩)
  | extRet hal hops hof hp =>
    have := envOps_outOps hcl hnf (hreads _ _ hal rfl) hops; subst this
    exact .inr (.inr (.inr ⟨_, _, _, _, _, _, rfl, hal, hof, hp, rfl⟩))
  | envStep hal hops =>
    have := envOps_outOps hcl hnf (hreads _ _ hal rfl) hops; subst this
    exact .inr (.inr (.inl ⟨_, rfl, hal, rfl⟩))
  | callIn hok => simp only [ContractOK] at hok; exact absurd (hshape _ _ _ _ _ _ _ hok) (by simp [IsResp])
  | callInVol hok => simp only [ContractOK] at hok; exact absurd (hshape _ _ _ _ _ _ _ hok) (by simp [IsResp])
  | callInUB hok => simp only [ContractOK] at hok; exact absurd (hshape _ _ _ _ _ _ _ hok) (by simp [IsResp])
  | exit hok => simp only [ContractOK] at hok; exact absurd (hshape _ _ _ _ _ _ _ hok) (by simp [IsResp])
  | abort hok => simp only [ContractOK] at hok; exact absurd (hshape _ _ _ _ _ _ _ hok) (by simp [IsResp])
  | envPlaceUB hro hok _ hpf =>
    simp only [ContractOK] at hok
    rw [← envRespOps_erase] at hro
    exact absurd hpf (not_placeFail_outOps hcl hnf (hreads _ _ hok hro))
  | extRetNoreturnUB _ _ _ hd => exact absurd hd hnr

/-! ### The stdio contracts' responses -/

theorem printf_isResp {so : Option Nat} {std hl args hist V₀ V} {ev : Event}
    (h : (Libc.printf so).allowed std hl args hist V₀ V ev) : IsResp ev := by
  obtain ⟨_, _, -, _, _, _, _, -, -, -, -, h⟩ := h
  exact OutResp.isResp h

theorem puts_isResp {so : Option Nat} {std hl args hist V₀ V} {ev : Event}
    (h : (Libc.puts so).allowed std hl args hist V₀ V ev) : IsResp ev := by
  obtain ⟨_, -, _, -, h⟩ := h
  exact OutResp.isResp h

theorem fputs_isResp {so : Nat} {std hl args hist V₀ V} {ev : Event}
    (h : (Libc.fputs so).allowed std hl args hist V₀ V ev) : IsResp ev := by
  obtain ⟨_, _, -, -, _, -, h⟩ := h
  exact OutResp.isResp h

end VerifiedCC.Logic
