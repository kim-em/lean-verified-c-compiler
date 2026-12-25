/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Statements
import TrackerTheorems.Env
import TrackerTheorems.Run
import VerifiedCC.Proof.CallSpec.TopLevel

/-!
# From the derivations' environment to the world's

The programs' derivations are proved in `Common.env A` (`TrackerTheorems/Env.lean`),
whose contracts and image area are those of the world `{}`'s environment
`envOf {} S syms A` (`envOf_eq`): the two differ only in the top-level
caller. The C semantics reads the top-level caller only while nothing is
pending (`VerifiedCC.Proof.CallSpec.step_tl_of_ne`), so a derivation
whose waiting states are never at the top level is one in either
(`Reach.tl`). And an external call the semantics can make (`ExtCallAt`)
is a step labelled with its function's name (`ExtCallAt.step`).
-/

namespace TrackerTheorems.Top

open VerifiedCC VerifiedCC.C VerifiedCC.Sem TrackerTheorems.Run TrackerTheorems.Common
  VerifiedCC.Proof.CallSpec

theorem ofName?_name_eq {f : String} {fn : LibFn} (h : LibFn.ofName? f = some fn) : fn.name = f := by
  have := List.find?_some h
  simpa using this

/-- The world `{}`'s contracts are `env`'s. -/
theorem envOf_contract (S : Linked) (syms : String → Nat) (A : Nat → Prop) (f : String) :
    (envOf {} S syms A).contract f = (env A).contract f := by
  simp only [envOf, env]
  by_cases hf : f = "putchar"
  · subst hf; rfl
  · simp only [hf, ↓reduceIte]
    cases h : LibFn.ofName? f with
    | none => rfl
    | some fn =>
      have hn := ofName?_name_eq h
      have hne : fn ≠ .putchar := fun e => hf (by rw [← hn, e]; rfl)
      simp only [Option.bind_some, LibFn.contract?]
      split
      · rename_i hm
        simp only [List.mem_singleton] at hm
        exact absurd hm hne
      · rfl

/-- The world `{}`'s top-level caller for the link `S`, entering at
`fm`: `hostedTopAt fm`, with no allocation in the call in when `S` may
expose a block (`Exposes`, `Libc.noEntryAlloc`). -/
def hostedW (S : Linked) (fm : Nat) : List Event → SharedView → SharedView → Event → Prop :=
  if Exposes S = true then Libc.noEntryAlloc (Libc.hostedTopAt fm) else Libc.hostedTopAt fm

theorem hostedW_callIn {S : Linked} {fm : Nat} {log : List Event} {V₀ V : SharedView} {fa : Nat}
    {args : List AbiVal} {ops : List EnvOp} {lo top : Nat} :
    hostedW S fm log V₀ V (.callIn fa args ops lo top) ↔
      Libc.hostedTopAt fm log V₀ V (.callIn fa args ops lo top) ∧ (Exposes S = true → Libc.NoAllocs ops) := by
  unfold hostedW
  by_cases h : Exposes S = true
  · simp [h, Libc.noEntryAlloc]
  · simp [h]

theorem hostedW_exit {S : Linked} {fm : Nat} {log : List Event} {V₀ V : SharedView} {s : BitVec 32}
    {ops : List EnvOp} : hostedW S fm log V₀ V (.exit s ops) ↔ Libc.hostedTopAt fm log V₀ V (.exit s ops) := by
  unfold hostedW; split <;> rfl

theorem hostedW_abort {S : Linked} {fm : Nat} {log : List Event} {V₀ V : SharedView} {ops : List EnvOp} :
    hostedW S fm log V₀ V (.abort ops) ↔ Libc.hostedTopAt fm log V₀ V (.abort ops) := by
  unfold hostedW; split <;> rfl

/-- `hostedW` admits only what `hostedTopAt` admits. -/
theorem hostedW_imp {S : Linked} {fm : Nat} {log : List Event} {V₀ V : SharedView} {ev : Event}
    (h : hostedW S fm log V₀ V ev) : Libc.hostedTopAt fm log V₀ V ev := by
  unfold hostedW at h
  split at h
  · cases ev <;> first | exact h.1 | exact h
  · exact h

/-- **The world `{}`'s environment is `env A` with the address-fixed
top-level caller** (`hostedW`). -/
theorem envOf_eq (S : Linked) (syms : String → Nat) (A : Nat → Prop) :
    envOf {} S syms A = envWith (env A).contract (env A).asm A (hostedW S (syms "main")) := by
  have : (envOf {} S syms A).contract = (env A).contract := funext (envOf_contract S syms A)
  rw [← this]; rfl

theorem env_eq (A : Nat → Prop) : env A = envWith (env A).contract (env A).asm A Libc.hostedTop := rfl

section
variable {L : Linked} {c : String → Contract} {a : LeanCFrontend.Ast.AsmInfo → AsmContract} {i : Nat → Prop}
  {t₁ t₂ : List Event → SharedView → SharedView → Event → Prop}

/-- **A derivation whose waiting states are not at the top level is one
for every top-level caller.** -/
theorem Reach.tl {I W Q : State × List Event → Prop} (hW : ∀ s, W s → ∀ m, s.1 ≠ .wait [] m)
    {s : State × List Event} (h : Reach (openLTS L (envWith c a i t₁)) I W Q s) :
    Reach (openLTS L (envWith c a i t₂)) I W Q s := by
  induction h with
  | done hq => exact .done hq
  | @wait s hw hi hu _ ih =>
    exact .wait hw hi hu fun l s' hs hn he =>
      ih l s' ⟨step_tl_of_ne (fun m hm => hW s hw m hm) hs.1, hs.2⟩ hn he
  | @step s hi hu hf he ht hfl hex _ ih =>
    have hne : ∀ m, s.1 ≠ .wait [] m := fun m hm => hf (by
      rcases s with ⟨s, lg⟩; simp only at hm; subst hm; simp [openLTS])
    obtain ⟨l, s', hs⟩ := hex
    exact .step hi hu hf he ht hfl ⟨l, s', step_tl_of_ne hne hs.1, hs.2⟩ fun l s' hs =>
      ih l s' ⟨step_tl_of_ne hne hs.1, hs.2⟩

end

/-- **An external call is a step**, labelled with the function's name
(with any layout witness: `0`). -/
theorem ExtCallAt.step {L : Linked} {E : EnvSpec} {c : State × List Event} {cs : CallSite}
    (h : ExtCallAt L E c cs) :
    ∃ abis stk m, (openLTS L E).step c (some (.extCall cs.sym abis 0)) (.wait stk m, c.2 ++ [.extCall cs.sym abis 0]) := by
  cases h with
  | mk hconf hrmw hp hv hnc hn hb hal hk hx hna hva hpre hta hlen hxc hrs hrm =>
    exact ⟨_, _, _, .call hconf (.external hp hv hnc hn hb hal hk hx hna hva hpre hta hlen hxc hrs hrm (sp := 0)) hrmw, rfl⟩
  | mem hconf hrmw hp hv hnc hn hb hal hk hx hna hva hpre hta hlen hxc hrs hrm hsz hal' hta' hto hxc' =>
    exact ⟨_, _, _, .call hconf (.externalMem hp hv hnc hn hb hal hk hx hna hva hpre hta hlen hxc hrs hrm hsz hal' hta'
      hto hxc' (sp := 0)) hrmw, rfl⟩

/-- **Every external call is an `ExtCallAt`**: a step of the open
semantics from an expression state, labelled with an external call of
`sym`, with its result in registers or in memory, is from a state that
makes a call of `sym` (`CallsOK` judges it). -/
theorem ExtCallAt.of_step {L : Linked} {E : EnvSpec} {e : RExpr} {ec : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} {log : List Event} {c' : State × List Event} {sym : String}
    {abis : List AbiVal} {sp : Nat} (h : (openLTS L E).step (.expr e ec k a stk m, log) (some (.extCall sym abis sp)) c') :
    ∃ cs, ExtCallAt L E (.expr e ec k a stk m, log) cs ∧ cs.sym = sym := by
  rcases c' with ⟨s', log'⟩
  obtain ⟨hs, -⟩ := h
  cases hs with
  | call hconf hcs hrmw =>
    cases hcs with
    | external hp hv hnc hn hb hal hk hx hna hva hpre hta hlen hxc hrs hrm =>
      exact ⟨_, .mk hconf hrmw hp hv hnc hn hb hal hk hx hna hva hpre hta hlen hxc hrs hrm, rfl⟩
    | externalMem hp hv hnc hn hb hal hk hx hna hva hpre hta hlen hxc hrs hrm hsz hal' hta' hto hxc' =>
      exact ⟨_, .mem hconf hrmw hp hv hnc hn hb hal hk hx hna hva hpre hta hlen hxc hrs hrm hsz hal' hta' hto hxc', rfl⟩
  | vol _ _ hv => cases hv
  | atomicVol _ _ hv => cases hv <;> cases ‹HitEv _ _ _ _ _ _ _›

end TrackerTheorems.Top
