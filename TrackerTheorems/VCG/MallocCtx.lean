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
* `reach_mallocCtxM`: `reach_mallocG` for a call of `malloc` at a
  position of an expression (`reach_extCtxM`), the memory possibly moving
  before the call: after each successful return, the expression the
  return plugs.
* `reach_mallocCtx`: its instance with the memory fixed.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType}
  {bg : BlockId} {vs : List Val} {c : ExprCont} {kk : Cont} {stk : List Frame}

/-- **`malloc(n)` inside an expression, the memory moving before the
call** (`reach_mallocG` over `reach_extCtxM`): `P` is the family of the
memories and expressions before the call; a step may change the memory
within it. Every execution makes the call in some member's memory `M`;
after each successful return it goes on with the expression `e''` the
return plugs, the memory and the value `MallocRet`'s from `M`, the trace
extended by `mallocEvs`. The premises on the call's memory and on `I`
are `reach_mallocG`'s, for every member. -/
theorem reach_mallocCtxM {n : BitVec 64} {t : QualType} (P : Mem → RExpr → Prop) (μ' : RExpr → Nat)
    (hc : NotAsm c) (hE : E.contract "malloc" = Libc.malloc)
    (hk : ∀ M r, P M r → ExtOK L E a "malloc" fty bg es vs M)
    (hrt : fty.ret.ty.nonAtomic = .pointer t) (hrf : ∀ g, t.ty ≠ .function g)
    (hab : ∀ M r, P M r → ∀ abis, ToAbiList L.target (L.comps a.unit) (L.enums a.unit) M ((argTys es).zip vs) M abis →
      abis = [.mk 64 n])
    (hok : ∀ M r, P M r → MemOK M) (hv : ∀ M r, P M r → argVals ⟨L, a⟩ M es.toList = some vs)
    (hfa : ∀ M r, P M r → M.choiceOf M.ambNext = none) (hz : ∀ M r, P M r → NoEmptyExposed M)
    (hK : ∀ M r, P M r → ∀ b, K b → b < M.next)
    (hKb : ∀ M r, P M r → ∀ b blk, K b → M.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    (hnd : ∀ M r, P M r → r.done = none)
    (hsh : ∀ M r, P M r → PreOK L E log r a M ∧ (∀ r₀ x r', Plug r r₀ x r' → InertOrCall L a M r₀) ∧
      (∀ r₀ x r', PlugRet r r₀ x r' → InertOrCall L a M r₀) ∧ ¬ ExprConflict r ∧ r.rmwOpen = false)
    (hpos : ∀ M r, P M r → ReadyAt f es fty gen ty bg vs r)
    (hprog : ∀ M r, P M r → (∃ r₀ x r' m', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ M x m') ∨
      ∃ fpf kas y e', Reads fpf ∧ ArgVals kas vs ∧ Plug r (readyG f es fty gen ty bg fpf kas) y e')
    (hred : ∀ M r, P M r → ∀ r₀ x r' m', Plug r r₀ x r' → Inert L a M r₀ → Red ⟨L, a⟩ r₀ M x m' →
      P m' r' ∧ μ' r' < μ' r)
    (hret : ∀ M r fpf kas fp e', P M r → Plug r (readyG f es fty gen ty bg fpf kas) (.hole fp) e' →
      ∀ v, ∃ e'', PlugRet e' (.hole fp) (.val v fp.settleCall) e'')
    (hIK : IKeep I K) (hI : ∀ M r, P M r → I (.expr r c kk a stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "malloc" [.mk 64 n] sp]))
    (hIr : ∀ M r s sp hh p, P M r → MallocAddr n p →
      (n ≠ 0 → MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp])) (callMem L a M "malloc" hh fty es vs)
        n.toNat p.toNat) →
      I (s, log) → I (s, log ++ mallocEvs n p sp))
    (hW : ∀ c', MallocW c' → W c')
    (h : ∀ M r e' e'' sp hh p v M' fp, P M r →
      (∃ fpf kas fp₀, Plug r (readyG f es fty gen ty bg fpf kas) (.hole fp₀) e' ∧ Reads fp₀) →
      PlugRet e' (.hole fp) (.val v fp.settleCall) e'' →
      (∃ t knr, ExtCallOK L E M a.unit "malloc" fty (argTys es) vs hh t knr) →
      MallocRet M hh ⟨a.unit, fty, argTys es, vs⟩ n p v M' →
      (n ≠ 0 → MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp])) (callMem L a M "malloc" hh fty es vs)
        n.toNat p.toNat) →
      MemOK M' → (∀ q, v = .ptr q → AmbJoin M' (BytesAmb (ptrFrags q))) → Kept K M M' →
      I (.expr e'' c kk a stk M', log ++ mallocEvs n p sp) →
      Reach (openLTS L E) I W Q (.expr e'' c kk a stk M', log ++ mallocEvs n p sp)) :
    ∀ M r, P M r → Reach (openLTS L E) I W Q (.expr r c kk a stk M, log) := by
  refine reach_extCtxM (C := Libc.malloc) P μ' hc hE malloc_retOnly (fun _ _ _ _ => malloc_retPlaces.at _) hk
    (fun _ _ _ => trivial) hnd hsh hpos hprog hred hret hI ?_
    (fun M r _ abis hr hta => ⟨⟨n, hab M r hr abis hta⟩, t, hrt, hrf⟩) hW ?_
  · intro M r e' hh abis sp hr hI' hta
    obtain rfl := hab M r hr abis hta
    exact hIc _ sp (hIK _ _ log M _ rfl rfl (Kept.of_blocks rfl (Nat.le_refl _)) hI')
  · intro M r e' e'' hh abis sp rr ops m₁ m₂ v fp hr hpl hta hx hal hops hof hpr hIw
    obtain ⟨rfl, p, hevs, hma, hmr, hpl', hok₂, hjn, hKt⟩ :=
      malloc_ret (K := K) (log := log) hrt hrf (hab M r hr) (hok M r hr) (hv M r hr) (hfa M r hr) (hz M r hr)
        (hK M r hr) (hKb M r hr) hta hal hops hof
    rw [hevs]
    exact h M r e' e'' sp hh p v _ fp hr hpl hpr hx hmr hpl' hok₂ hjn hKt
      (hIr M r _ sp hh p hr hma hpl' (hIK _ _ log M _ rfl rfl hKt (hI M r hr)))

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
    Reach (openLTS L E) I W Q (.expr r₀ c kk a stk m₀, log) :=
  reach_mallocCtxM (fun M k => M = m₀ ∧ P k) μ' hc hE (fun M r ⟨hM, _⟩ => hM ▸ hk) hrt hrf
    (fun M r ⟨hM, _⟩ => hM ▸ hab) (fun M r ⟨hM, _⟩ => hM ▸ hok) (fun M r ⟨hM, _⟩ => hM ▸ hv)
    (fun M r ⟨hM, _⟩ => hM ▸ hfa) (fun M r ⟨hM, _⟩ => hM ▸ hz) (fun M r ⟨hM, _⟩ => hM ▸ hK)
    (fun M r ⟨hM, _⟩ => hM ▸ hKb) (fun M r ⟨_, h'⟩ => hnd r h') (fun M r ⟨hM, h'⟩ => hM ▸ hsh r h')
    (fun M r ⟨_, h'⟩ => hpos r h')
    (fun M r ⟨hM, h'⟩ => by
      subst hM
      rcases hprog r h' with ⟨r₀, x, r', hp, hb, hr⟩ | hc'
      · exact .inl ⟨r₀, x, r', _, hp, hb, hr⟩
      · exact .inr hc')
    (fun M r ⟨hM, h'⟩ r₀ x r' m' hp hin hr => by
      subst hM
      obtain ⟨rfl, h'', hlt⟩ := hred r h' r₀ x r' m' hp hin hr
      exact ⟨⟨rfl, h''⟩, hlt⟩)
    (fun M r fpf kas fp e' ⟨_, h'⟩ => hret r fpf kas fp e' h') hIK (fun M r ⟨hM, _⟩ => hM ▸ hIK.same rfl rfl hI)
    hIc (fun M r s sp hh p ⟨hM, _⟩ => hM ▸ hIr s sp hh p) hW
    (fun M r e' e'' sp hh p v M' fp ⟨hM, hr⟩ => hM ▸ h r e' e'' sp hh p v M' fp hr) m₀ r₀ ⟨rfl, hP₀⟩
end

end VerifiedCC.Logic.VCG
