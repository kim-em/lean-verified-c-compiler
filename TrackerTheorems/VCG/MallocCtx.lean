/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallLibc
import TrackerTheorems.VCG.CallExtCtx

/-!
# `malloc(n)` inside an expression

* `malloc_ret`: what a return of `malloc` that its contract allows gives,
  from the data of the return (`reach_extG`'s and `reach_extCtx`'s
  continuations): the two events (`mallocEvs`), the result (`MallocRet`),
  the placement (`MallocPlaced`), and the memory sound (`MemOK`) and
  keeping the protected blocks (`Kept`). It is `reach_mallocG`'s
  analysis of the return, stated on its own.
* `reach_mallocCtx`: `reach_mallocG` for a call of `malloc` at a position
  of an expression (`reach_extCtx`): after each successful return, the
  expression the return plugs.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType}
  {bg : BlockId} {vs : List Val} {c : ExprCont} {kk : Cont} {stk : List Frame}

/-- **`malloc(n)` inside an expression** (`reach_mallocG` over
`reach_extCtx`): `P` is the family of the expression's forms before the
call, as `reach_extCtx` asks. Every execution makes the call; after each
successful return it goes on with the expression `e''` the return plugs,
the memory and the value `MallocRet`'s, the trace extended by
`mallocEvs`. The premises on `m₀` and on `I` are `reach_mallocG`'s. -/
theorem reach_mallocCtx {m₀ : Mem} {n : BitVec 64} {t : QualType} (P : RExpr → Prop) (μ' : RExpr → Nat)
    (hc : NotAsm c) (hE : E.contract "malloc" = Libc.malloc) (hk : ExtOK L E a "malloc" fty bg es vs m₀)
    (hrt : fty.ret.ty.nonAtomic = .pointer t) (hrf : ∀ g, t.ty ≠ .function g)
    (hab : ∀ abis, ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m₀ ((argTys es).zip vs) m₀ abis →
      abis = [.mk 64 n])
    (hok : MemOK m₀) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs) (hfa : m₀.choiceOf m₀.ambNext = none)
    (hz : NoEmptyExposed m₀)
    (hK : ∀ b, K b → b < m₀.next) (hKb : ∀ b blk, K b → m₀.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    (hnd : ∀ r, P r → r.done = none)
    (hsh : ∀ r, P r → PreOK L E log r a m₀ ∧ (∀ r₀ x r', Plug r r₀ x r' → InertOrCall L a m₀ r₀) ∧
      (∀ r₀ x r', PlugRet r r₀ x r' → InertOrCall L a m₀ r₀) ∧ ¬ ExprConflict r ∧ r.rmwOpen = false)
    (hpos : ∀ r, P r → ReadyAt f es fty gen ty bg vs r)
    (hprog : ∀ r, P r → (∃ r₀ x r', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ m₀ x m₀) ∨
      ∃ fpf kas y e', Reads fpf ∧ ArgVals kas vs ∧ Plug r (readyG f es fty gen ty bg fpf kas) y e')
    (hred : ∀ r, P r → ∀ r₀ x r' m', Plug r r₀ x r' → Inert L a m₀ r₀ → Red ⟨L, a⟩ r₀ m₀ x m' →
      m' = m₀ ∧ P r' ∧ μ' r' < μ' r)
    (hret : ∀ r fpf kas fp e', P r → Plug r (readyG f es fty gen ty bg fpf kas) (.hole fp) e' →
      ∀ v, ∃ e'', PlugRet e' (.hole fp) (.val v fp.settleCall) e'')
    (hIK : IKeep I K) {r₀ : RExpr} (hP₀ : P r₀) (hI : I (.expr r₀ c kk a stk m₀, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "malloc" [.mk 64 n] sp]))
    (hIr : ∀ s sp hh p, MallocAddr n p →
      (n ≠ 0 → MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp])) (callMem L a m₀ "malloc" hh fty es vs)
        n.toNat p.toNat) →
      I (s, log) → I (s, log ++ mallocEvs n p sp))
    (hW : ∀ c', MallocW c' → W c')
    (h : ∀ r e' e'' sp hh p v M fp, P r →
      (∃ fpf kas fp₀, Plug r (readyG f es fty gen ty bg fpf kas) (.hole fp₀) e' ∧ Reads fp₀) →
      PlugRet e' (.hole fp) (.val v fp.settleCall) e'' →
      (∃ t knr, ExtCallOK L E m₀ a.unit "malloc" fty (argTys es) vs hh t knr) →
      MallocRet m₀ hh ⟨a.unit, fty, argTys es, vs⟩ n p v M →
      (n ≠ 0 → MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp])) (callMem L a m₀ "malloc" hh fty es vs)
        n.toNat p.toNat) →
      MemOK M → (∀ q, v = .ptr q → AmbJoin M (BytesAmb (ptrFrags q))) → Kept K m₀ M →
      I (.expr e'' c kk a stk M, log ++ mallocEvs n p sp) →
      Reach (openLTS L E) I W Q (.expr e'' c kk a stk M, log ++ mallocEvs n p sp)) :
    Reach (openLTS L E) I W Q (.expr r₀ c kk a stk m₀, log) := by
  refine reach_extCtx (C := Libc.malloc) P μ' hc hE malloc_retOnly (fun _ => malloc_retPlaces.at _) hk
    trivial hnd hsh hpos hprog hred hret hIK hP₀ hI ?_ (fun _ abis hta => ⟨⟨n, hab abis hta⟩, t, hrt, hrf⟩) hW ?_
  · intro r e' hh abis sp hr hI' hta
    obtain rfl := hab abis hta
    exact hIc _ sp (hIK _ _ log m₀ _ rfl rfl (Kept.of_blocks rfl (Nat.le_refl _)) hI')
  · intro r e' e'' hh abis sp rr ops m₁ m₂ v fp hr hpl hta hx hal hops hof hpr hIw
    obtain ⟨rfl, p, hevs, hma, hmr, hpl', hok₂, hjn, hKt⟩ :=
      malloc_ret (K := K) (log := log) hrt hrf hab hok hv hfa hz hK hKb hta hal hops hof
    rw [hevs]
    exact h r e' e'' sp hh p v _ fp hr hpl hpr hx hmr hpl' hok₂ hjn hKt
      (hIK _ _ (log ++ mallocEvs n p sp) m₀ _ rfl rfl hKt (hIr _ sp hh p hma hpl' hI)
        (heapOK_malloc hmr fun hn => mallocLive_mallocEvs log sp hn))
end

end VerifiedCC.Logic.VCG
