/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.StdioResp
import TrackerTheorems.Logic.CallV

/-!
# Waiting in a call of `printf`, `puts` or `fputs`

The waits of the stdio output calls, from the state the call leaves
(`reach_readyV`, `reach_readyN`) to the call's value, an `int`, for
every sequence of partial responses and every return the semantics
takes (`reach_printfWait` for a format of literal bytes,
`reach_putsWait`, `reach_fputsWait`); idling for ever and a breach are
covered by the derivation. The continuation gets the call's responses
as one output call of its text (`Libc.OutResp`), which
`Common.seg_of_outResp` turns into a one-call segment, after
`printf_ok` reads `printf`'s count as non-negative, given the bound the
caller takes from `PrintfOK`. While it waits the memory `M` is
the one the call handed over, its definition bound and its view pushed
(`Mem.bindExt`, `Mem.pushView`: neither changes what the environment
reaches); the call resumes in `M.popView`.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C VerifiedCC.Sem TrackerTheorems.Run LeanCFrontend LeanCFrontend.Ast

theorem envClosed_handoff {m : Mem} {sym : String} {h : Nat} {t : FunType} {knr : Bool} (hcl : m.EnvClosed) :
    ((m.bindExt sym h t knr).pushView).EnvClosed := hcl

theorem readsSettled_handoff {m : Mem} {sym : String} {h : Nat} {t : FunType} {knr : Bool} {R : Nat → Prop}
    (hnf : ReadsSettled m R) : ReadsSettled ((m.bindExt sym h t knr).pushView) R := hnf

@[simp] theorem lastView_handoff (m : Mem) (sym : String) (h : Nat) (t : FunType) (knr : Bool) :
    ((m.bindExt sym h t knr).pushView).lastView = m.sharedView := rfl

/-- A return an output call's contract allows is of a 32-bit value. -/
theorem OutResp.ret {R : Nat → Prop} {ok bad : BitVec 32 → Prop} {text : List (BitVec 8)} {hist : List Event}
    {r : Option AbiVal} {ops : List EnvOp} (h : Libc.OutResp R ok bad text hist (.extRet r ops)) :
    ∃ x : BitVec 32, r = some (.mk 32 x) := by
  unfold Libc.OutResp at h
  split at h
  · rename_i h'; cases h'
  · rename_i h'; cases h'; exact ⟨_, rfl⟩
  · exact h.elim

section
variable {L : Linked} {E : EnvSpec} {P : List Event → Prop} {W Q : State × List Event → Prop} {rt : QualType}
  {fp : Footprint} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {M : Mem} {log₀ : List Event}

/-- The waits of an output call whose responses are those of one text,
its result an `int`. -/
theorem reach_outIntWait {f : String} {args : List AbiVal} {R : Nat → Prop} {ok bad : BitVec 32 → Prop}
    {text : List (BitVec 8)}
    (hshape : ∀ std hl args' hist' V₀ V ev, (E.contract f).allowed std hl args' hist' V₀ V ev → IsResp ev)
    (hresp : ∀ hl hist ev, (E.contract f).allowed (L.profile a.unit).std hl args (Event.eraseLog hist) M.lastView
      M.sharedView ev → Libc.OutResp R ok bad text hist ev)
    (hnr : ¬ ∃ d ∈ L.funDecls ⟨none, f⟩, d.2.noreturn = true)
    (hsg : L.target.isSigned .int = true) (hrt : rt.ty.nonAtomic = .int .int)
    (hcl : M.EnvClosed) (hnf : ReadsSettled M R)
    (hW : ∀ steps : List (List EnvOp), P (log₀ ++ steps.map .envStep) →
      W (.wait (.pending f args (steps.map .envStep) rt (.hole fp) c k a :: stk) M, log₀ ++ steps.map .envStep))
    (hP : ∀ (steps : List (List EnvOp)) ops, P (log₀ ++ steps.map .envStep) →
      Libc.OutResp R ok bad text (steps.map .envStep) (.envStep ops) → P (log₀ ++ steps.map .envStep ++ [.envStep ops]))
    (hk : ∀ (steps : List (List EnvOp)) (x : BitVec 32) ops, P (log₀ ++ steps.map .envStep) →
      Libc.OutResp R ok bad text (steps.map .envStep) (.extRet (some (.mk 32 x)) ops) →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.expr (.val (.int x.toInt) fp.settleCall) c k a stk M.popView,
          log₀ ++ steps.map .envStep ++ [.extRet (some (.mk 32 x)) ops]))
    (hP₀ : P log₀) (hod : a.outDest = none := by rfl) :
    Reach (openLTS L E) (fun c => P c.2) W Q (.wait (.pending f args [] rt (.hole fp) c k a :: stk) M, log₀) := by
  refine reach_outResp hshape hresp hnr hcl hnf hW hP (fun steps r ops m₂ v fp' e' hl hr hof hp => ?_) hP₀ hod
  obtain ⟨x, rfl⟩ := OutResp.ret hr
  obtain ⟨he', rfl⟩ := plugRet_hole hp
  cases he'
  rw [hrt] at hof
  obtain ⟨rfl, rfl⟩ := ofAbiRet_int hsg hof
  exact hk steps x ops hl hr

/-- **Waiting in `printf` of a format of literal bytes** `f` (ASCII, no
`%`) at the address `fa`, with no other argument. -/
theorem reach_printfWait {so : Option Nat} {fa : BitVec 64} {f : List (BitVec 8)}
    (hE : E.contract "printf" = Libc.printf so) (hnr : ¬ ∃ d ∈ L.funDecls ⟨none, "printf"⟩, d.2.noreturn = true)
    (hsg : L.target.isSigned .int = true) (hrt : rt.ty.nonAtomic = .int .int)
    (huniq : ∀ f', Libc.BytesAt M.lastView fa.toNat f' → f' = f) (hlit : ∀ x ∈ f, Libc.Fmt.LitByte x)
    (hcl : M.EnvClosed) (hnf : ReadsSettled M fun x => Libc.StrRange fa.toNat f x ∨ Libc.StdoutReads so x)
    (hW : ∀ steps : List (List EnvOp), P (log₀ ++ steps.map .envStep) →
      W (.wait (.pending "printf" [.mk 64 fa] (steps.map .envStep) rt (.hole fp) c k a :: stk) M,
        log₀ ++ steps.map .envStep))
    (hP : ∀ (steps : List (List EnvOp)) ops, P (log₀ ++ steps.map .envStep) →
      Libc.OutResp (fun x => Libc.StrRange fa.toNat f x ∨ Libc.StdoutReads so x) (· = BitVec.ofNat 32 f.length)
        (·.msb = true) f (steps.map .envStep) (.envStep ops) → P (log₀ ++ steps.map .envStep ++ [.envStep ops]))
    (hk : ∀ (steps : List (List EnvOp)) (x : BitVec 32) ops, P (log₀ ++ steps.map .envStep) →
      Libc.OutResp (fun x => Libc.StrRange fa.toNat f x ∨ Libc.StdoutReads so x) (· = BitVec.ofNat 32 f.length)
        (·.msb = true) f (steps.map .envStep) (.extRet (some (.mk 32 x)) ops) →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.expr (.val (.int x.toInt) fp.settleCall) c k a stk M.popView,
          log₀ ++ steps.map .envStep ++ [.extRet (some (.mk 32 x)) ops]))
    (hP₀ : P log₀) (hod : a.outDest = none := by rfl) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.wait (.pending "printf" [.mk 64 fa] [] rt (.hole fp) c k a :: stk) M, log₀) :=
  reach_outIntWait (fun _ _ _ _ _ _ _ h => printf_isResp (hE ▸ h))
    (fun _ _ _ h => OutResp.eraseLog.1 (printf_lits_resp huniq hlit (hE ▸ h)))
    hnr hsg hrt hcl hnf hW hP hk hP₀ hod

/-- **Waiting in `puts`** of the string `s` at `sa`. -/
theorem reach_putsWait {so : Option Nat} {sa : BitVec 64} {s : List (BitVec 8)}
    (hE : E.contract "puts" = Libc.puts so) (hnr : ¬ ∃ d ∈ L.funDecls ⟨none, "puts"⟩, d.2.noreturn = true)
    (hsg : L.target.isSigned .int = true) (hrt : rt.ty.nonAtomic = .int .int)
    (huniq : ∀ s', Libc.BytesAt M.lastView sa.toNat s' → s' = s)
    (hcl : M.EnvClosed) (hnf : ReadsSettled M fun x => Libc.StrRange sa.toNat s x ∨ Libc.StdoutReads so x)
    (hW : ∀ steps : List (List EnvOp), P (log₀ ++ steps.map .envStep) →
      W (.wait (.pending "puts" [.mk 64 sa] (steps.map .envStep) rt (.hole fp) c k a :: stk) M,
        log₀ ++ steps.map .envStep))
    (hP : ∀ (steps : List (List EnvOp)) ops, P (log₀ ++ steps.map .envStep) →
      Libc.OutResp (fun x => Libc.StrRange sa.toNat s x ∨ Libc.StdoutReads so x) (·.msb = false) (· = Libc.eof)
        (s ++ [Libc.Fmt.b '\n']) (steps.map .envStep) (.envStep ops) → P (log₀ ++ steps.map .envStep ++ [.envStep ops]))
    (hk : ∀ (steps : List (List EnvOp)) (x : BitVec 32) ops, P (log₀ ++ steps.map .envStep) →
      Libc.OutResp (fun x => Libc.StrRange sa.toNat s x ∨ Libc.StdoutReads so x) (·.msb = false) (· = Libc.eof)
        (s ++ [Libc.Fmt.b '\n']) (steps.map .envStep) (.extRet (some (.mk 32 x)) ops) →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.expr (.val (.int x.toInt) fp.settleCall) c k a stk M.popView,
          log₀ ++ steps.map .envStep ++ [.extRet (some (.mk 32 x)) ops]))
    (hP₀ : P log₀) (hod : a.outDest = none := by rfl) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.wait (.pending "puts" [.mk 64 sa] [] rt (.hole fp) c k a :: stk) M, log₀) :=
  reach_outIntWait (fun _ _ _ _ _ _ _ h => puts_isResp (hE ▸ h))
    (fun _ _ _ h => OutResp.eraseLog.1 (puts_resp huniq (hE ▸ h)))
    hnr hsg hrt hcl hnf hW hP hk hP₀ hod

/-- **Waiting in `fputs`** of the string `s` at `sa` to the stream `fa`
(`stdout`'s value in the handoff view `M.lastView`, `Libc.WordAt`, for
every response the contract allows), with the contract's optional home
unit and type `fty` (`none` for the bare `Libc.fputs so`). -/
theorem reach_fputsWait {so : Nat} {sa fa : BitVec 64} {s : List (BitVec 8)} {fty : Option (Nat × FunType)}
    (hE : E.contract "fputs" = { Libc.fputs so with type := fty })
    (hnr : ¬ ∃ d ∈ L.funDecls ⟨none, "fputs"⟩, d.2.noreturn = true)
    (hsg : L.target.isSigned .int = true) (hrt : rt.ty.nonAtomic = .int .int)
    (huniq : ∀ s', Libc.BytesAt M.lastView sa.toNat s' → s' = s)
    (hcl : M.EnvClosed) (hnf : ReadsSettled M fun x => Libc.StrRange sa.toNat s x ∨ Libc.StdoutRange so x)
    (hW : ∀ steps : List (List EnvOp), P (log₀ ++ steps.map .envStep) →
      W (.wait (.pending "fputs" [.mk 64 sa, .mk 64 fa] (steps.map .envStep) rt (.hole fp) c k a :: stk) M,
        log₀ ++ steps.map .envStep))
    (hP : ∀ (steps : List (List EnvOp)) ops, P (log₀ ++ steps.map .envStep) →
      Libc.OutResp (fun x => Libc.StrRange sa.toNat s x ∨ Libc.StdoutRange so x) (·.msb = false) (· = Libc.eof)
        s (steps.map .envStep) (.envStep ops) → P (log₀ ++ steps.map .envStep ++ [.envStep ops]))
    (hk : ∀ (steps : List (List EnvOp)) (x : BitVec 32) ops, P (log₀ ++ steps.map .envStep) →
      Libc.OutResp (fun x => Libc.StrRange sa.toNat s x ∨ Libc.StdoutRange so x) (·.msb = false) (· = Libc.eof)
        s (steps.map .envStep) (.extRet (some (.mk 32 x)) ops) →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.expr (.val (.int x.toInt) fp.settleCall) c k a stk M.popView,
          log₀ ++ steps.map .envStep ++ [.extRet (some (.mk 32 x)) ops]))
    (hP₀ : P log₀) (hod : a.outDest = none := by rfl) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.wait (.pending "fputs" [.mk 64 sa, .mk 64 fa] [] rt (.hole fp) c k a :: stk) M, log₀) :=
  reach_outIntWait
    (fun std hl args hist V₀ V ev h => fputs_isResp (so := so) (std := std) (hl := hl) (args := args) (hist := hist)
      (V₀ := V₀) (V := V) (by rw [hE] at h; exact h))
    (fun hl hist ev h => OutResp.eraseLog.1 (fputs_resp (std := (L.profile a.unit).std) (hl := hl)
      (V := M.sharedView) huniq (by rw [hE] at h; exact h)).2)
    hnr hsg hrt hcl hnf hW hP hk hP₀ hod

end

end VerifiedCC.Logic
