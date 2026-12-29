/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbSeg
import TrackerTheorems.VCG.AmbCall
import TrackerTheorems.Logic.Open

/-!
# Entering the view at a segment

`seg_simR`: a real state of a body, at a statement of the fragment, cut
from its continuation (`ContCut`), has its cut state simulated by the
view of a class list `Kc` (`viewAt`), as `entry_simR_of_memOK` has it at
a leaf's entry: the cut state's invariants are the real state's
(`sInvAt_cut`: the cut continuation frees the same blocks,
`ContCut.scopes`, and is typed alike, `ContCut.goodK`; `jInv_cut`, which
also needs `NE` of the cut state), and the classes
of `Kc` are held whole by cells, with no recorded lower choice
(`choiceOf j ≠ some false`), of candidates a `HeapPair`.

`reach_seg`: so a derivation of that view, of the fragment, with `W`
false everywhere and ending at live states, is one of the real state, ending
where it does or where the segment is done (`CutNull`) at a state of the
view's invariant: there the real state is at `.null` with the real
continuation `kR` past the segment, or with `.seq [] kR`
(`cutNull_real`). An empty sequence in the cut state has two sources.
Exhausting the prefix of an interior `seqCut` leaves `.seq [] (eraseK
kR)` in the cut state and bare `kR` in the real one. A `.seq []` frame
the two share above the cut leaves `.seq [] kR` in the real state. From
that shape the silent step `nullSeqEnd` drops the empty list. The real
state goes on
in real mode (`Reach.bind`). A view derivation whose invariant excludes the
segment's end (`Exec.reach_avoid`) ends at its `Q` only.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Proof.Progress LeanCFrontend LeanCFrontend.Ast
open TrackerTheorems.Run

variable {kR : Cont}

/-! ### The cut state's invariants -/

theorem eraseK_scopes : ∀ k : Cont, (eraseK k).scopes = k.scopes
  | .stop => rfl
  | .endBlock _ k | .stmtExpr _ _ _ _ _ k => by simp [eraseK, Cont.scopes, eraseK_scopes k]
  | .seq _ k | .loopWhile _ _ k | .loopDo _ _ k | .loopFor _ _ _ _ k | .initRest _ _ _ k | .initSlots _ _ _ k
  | .endSwitch k => by simp [eraseK, Cont.scopes, eraseK_scopes k]

/-- **The cut continuation has the real one's ordered block list.** -/
theorem ContCut.scopes {kv k : Cont} (h : ContCut kR kv k) : kv.scopes = k.scopes := by
  induction h with
  | cut => exact eraseK_scopes kR
  | seqCut pre post k hk => subst hk; simp [Cont.scopes, eraseK_scopes, eraseK]
  | _ => simp_all [Cont.scopes]

theorem ContCut.of_stop {kv : Cont} (h : ContCut kR kv .stop) : kv = .stop := by
  generalize e : Cont.stop = k at h
  cases h <;> first | (subst e; rfl) | cases e

theorem goodK_eraseK {F : Flags} {P : Program} {a : Act} :
    ∀ {B : List String} {k : Cont}, GoodKAt F P a B k → GoodKAt F P a B (eraseK k)
  | _, .stop, h => h
  | _, .seq _ k, h | _, .loopWhile _ _ k, h | _, .loopDo _ _ k, h | _, .loopFor _ _ _ _ k, h => goodK_eraseK (k := k) h.2
  | _, .initRest _ _ _ k, h | _, .initSlots _ _ _ k, h => goodK_eraseK (k := k) h.2.2
  | _, .endSwitch k, h => goodK_eraseK (k := k) h
  | _, .endBlock bs k, h => by
    obtain ⟨xs, B', rfl, hx, h⟩ := h
    refine ⟨xs, B', rfl, hx, ?_⟩
    rcases h with ⟨rfl, h⟩ | h
    · exact .inl ⟨rfl, h⟩
    · exact .inr (goodK_eraseK h)
  | B, .stmtExpr bs _ _ _ _ k, h => by
    obtain ⟨rfl, -, -, -, -, h⟩ := h
    exact ⟨[], B, rfl, by simp, .inr (goodK_eraseK h)⟩

/-- **The cut continuation is typed as the real one is.** -/
theorem ContCut.goodK {F : Flags} {P : Program} {a : Act} {kv k : Cont} (h : ContCut kR kv k) :
    ∀ {B : List String}, GoodKAt F P a B k → GoodKAt F P a B kv := by
  induction h with
  | cut => exact goodK_eraseK
  | seqCut pre post k hk =>
    intro B hg
    subst hk
    exact ⟨fun s hs => hg.1 s (List.mem_append_left _ hs),
      goodK_eraseK (k := .seq post k) ⟨fun s hs => hg.1 s (List.mem_append_right _ hs), hg.2⟩⟩
  | seq rest _ ih => exact fun hg => ⟨hg.1, ih hg.2⟩
  | endBlock bs hc ih =>
    intro B hg
    obtain ⟨xs, B', rfl, hx, hg⟩ := hg
    refine ⟨xs, B', rfl, hx, ?_⟩
    rcases hg with ⟨rfl, hg⟩ | hg
    · exact .inl ⟨hc.of_stop, hg⟩
    · exact .inr (ih hg)
  | loopWhile _ _ _ ih | loopDo _ _ _ ih | loopFor _ _ _ _ _ ih => exact fun hg => ⟨hg.1, ih hg.2⟩
  | initRest _ _ _ _ ih => exact fun hg => ⟨hg.1, hg.2.1, ih hg.2.2⟩

/-- **`SInvAt` of the cut state.** -/
theorem sInvAt_cut {F : Flags} {L : Linked} {st : Stmt} {k kv : Cont} {a : Act} {stk : List Frame} {m : Mem}
    (hc : ContCut kR kv k) (h : SInvAt F L (.stmt st k a stk m)) : SInvAt F L (.stmt st kv a stk m) := by
  obtain ⟨hm, ha, P, B, hu, hs, hk⟩ := h
  refine ⟨by rw [hc.scopes]; exact hm, ha, P, B, hu, hs, ?_⟩
  rcases hk with hk | ⟨rfl, rfl⟩
  · exact .inl (hc.goodK hk)
  · exact .inr ⟨hc.of_stop, rfl⟩

theorem inBrk_eq : ∀ k : Cont, k.inBrk = brOf k
  | .stop => rfl
  | .seq _ k | .initRest _ _ _ k | .initSlots _ _ _ k => by simp only [Cont.inBrk, brOf, Cont.breakOut]; exact inBrk_eq k
  | .endBlock _ k | .stmtExpr _ _ _ _ _ k => by
    simp only [Cont.inBrk, brOf, Cont.breakOut, Option.isSome_map]; exact inBrk_eq k
  | .loopWhile .. | .loopDo .. | .loopFor .. | .endSwitch _ => rfl

theorem inLoop_eq : ∀ k : Cont, k.inLoop = coOf k
  | .stop => rfl
  | .seq _ k | .initRest _ _ _ k | .initSlots _ _ _ k | .endSwitch k => by
    simp only [Cont.inLoop, coOf, Cont.continueAt]; exact inLoop_eq k
  | .endBlock _ k | .stmtExpr _ _ _ _ _ k => by
    simp only [Cont.inLoop, coOf, Cont.continueAt, Option.isSome_map]; exact inLoop_eq k
  | .loopWhile .. | .loopDo .. | .loopFor .. => rfl

mutual
theorem stmtNE_jumps {br co : Bool} : ∀ {s : Stmt}, stmtNE br co s = true → VerifiedCC.Frontend.Typed.jumps br co s = true
  | .break, h | .continue, h => by simpa [stmtNE, VerifiedCC.Frontend.Typed.jumps] using h
  | .block _ body, h => by simp only [stmtNE, VerifiedCC.Frontend.Typed.jumps] at h ⊢; exact stmtNEArr_jumps h
  | .ite _ t e, h => by
    simp only [stmtNE, VerifiedCC.Frontend.Typed.jumps, Bool.and_eq_true] at h ⊢; exact ⟨stmtNE_jumps h.1, stmtNE_jumps h.2⟩
  | .while _ b, h | .doWhile b _, h | .for _ _ b _, h => by
    simp only [stmtNE, VerifiedCC.Frontend.Typed.jumps] at h ⊢; exact stmtNE_jumps h
  | .ret _, h | .goto _, h | .switch .., h | .case .., h | .default _, h | .label .., h => by simp [stmtNE] at h
  | .null, _ | .expr _, _ | .init .., _ | .pragma _, _ | .vlaBound .., _ | .vlaAlloc .., _ | .vlaFree _, _
  | .vlaExit .., _ | .vmDecl _, _ | .vmStatic .., _ | .asm .., _ | .computedGoto _, _ => by
    simp [VerifiedCC.Frontend.Typed.jumps]

theorem stmtNEArr_jumps {br co : Bool} : ∀ {ss : Array Stmt}, stmtNEArr br co ss = true → VerifiedCC.Frontend.Typed.jumpsArr br co ss = true
  | ⟨ss⟩, h => by simp only [stmtNEArr, VerifiedCC.Frontend.Typed.jumpsArr] at h ⊢; exact stmtNEList_jumps h

theorem stmtNEList_jumps {br co : Bool} : ∀ {ss : List Stmt}, stmtNEList br co ss = true →
    VerifiedCC.Frontend.Typed.jumpsList br co ss = true
  | [], _ => rfl
  | s :: ss, h => by
    simp only [stmtNEList, VerifiedCC.Frontend.Typed.jumpsList, Bool.and_eq_true] at h ⊢; exact ⟨stmtNE_jumps h.1, stmtNEList_jumps h.2⟩
end

theorem stmtNEList_mem {br co : Bool} : ∀ {ss : List Stmt}, stmtNEList br co ss = true → ∀ s ∈ ss, stmtNE br co s = true
  | [], _, _, h => by cases h
  | s :: ss, h, t, ht => by
    simp only [stmtNEList, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact stmtNEList_mem h.2 t ht

theorem contNE_jk : ∀ {k : Cont}, ContNE k = true → JK k
  | .stop, _ => trivial
  | .seq rest k, h => by
    simp only [ContNE, Bool.and_eq_true] at h
    exact ⟨fun s hs => by rw [inBrk_eq, inLoop_eq]; exact stmtNE_jumps (stmtNEList_mem h.1 s hs), contNE_jk h.2⟩
  | .endBlock _ k, h | .initRest _ _ _ k, h => contNE_jk (k := k) h
  | .loopWhile _ _ k, h | .loopDo _ _ k, h | .loopFor _ _ _ _ k, h => by
    simp only [ContNE, Bool.and_eq_true] at h; exact ⟨stmtNE_jumps h.1, contNE_jk h.2⟩
  | .initSlots .., h | .endSwitch _, h | .stmtExpr .., h => by simp [ContNE] at h

/-- **`JInv` of the cut state**, from `NE` and the real state's frames. -/
theorem jInv_cut {st : Stmt} {k kv : Cont} {a : Act} {stk : List Frame} {m : Mem}
    (h : JInv (.stmt st k a stk m)) (hne : NE (.stmt st kv a stk m)) : JInv (.stmt st kv a stk m) :=
  ⟨by rw [inBrk_eq, inLoop_eq]; exact stmtNE_jumps hne.1, contNE_jk hne.2, h.2.2⟩

/-- **`PInv` of the cut state.** -/
theorem pInv_cut {F : Flags} {L : Linked} {st : Stmt} {k kv : Cont} {a : Act} {stk : List Frame} {m : Mem}
    (h : PInv F L (.stmt st k a stk m)) (hne : NE (.stmt st kv a stk m)) : PInv F L (.stmt st kv a stk m) :=
  ⟨jInv_cut h.1 hne, h.2.1, h.2.2⟩

/-! ### The view at a segment -/

/-- **`SimR` at a segment** (module documentation): the cut state of a
real statement state, of the fragment, against its view. -/
theorem seg_simR {F : Flags} {L : Linked} {Kc : List Nat} {st : Stmt} {k kv : Cont} {a : Act}
    {stk : List Frame} {m : Mem} {log : List Event}
    (hc : ContCut kR kv k) (hS : SInvAt F L (.stmt st k a stk m)) (hP : PInv F L (.stmt st k a stk m))
    (hne : NE (.stmt st kv a stk m)) (hsf : sfragOK st = true) (hk : ContOK kv = true)
    (hty : ContTy (TyOK L a.unit) kv) (hact : ActTy L a)
    (hel : NoEmptyLive m) (hok : VerifiedCC.Logic.MemOK m)
    (hcells : ∀ i ∈ Kc, ∃ b off al b₁ b₂ j sb, ptrCellAt m b off al = some (.amb b₁ b₂ j sb) ∧
      m.ambRep j = m.ambRep i ∧ m.choiceOf j ≠ some false ∧ HeapPair m b₁ b₂) :
    SimR F L (.stmt st kv a stk m, log) (viewAt Kc (.stmt st kv a stk m, log)) := by
  have hS' := sInvAt_cut hc hS
  have hS'' := hS'
  obtain ⟨⟨hmi, ⟨hnd, hsc⟩, -⟩, -⟩ := hS''
  have hmem : VerifiedCC.Proof.Progress.MemOK L m kv.scopes [] := by
    refine ⟨hmi, ⟨?_, fun x hx => hsc x (List.mem_append_left _ (by simpa [stkScopes] using hx))⟩, by simp⟩
    simpa [stkScopes] using hnd.sublist (List.sublist_append_left _ _)
  have hscope : ScopeOK m kv := by
    intro x hx
    obtain ⟨blk, hx', -, ho⟩ := hsc x (List.mem_append_left _ hx)
    refine ⟨Nat.lt_of_not_le fun hle => ?_, blk, hx', by rw [ho]; simp⟩
    rw [hmi.bounded x hle] at hx'; cases hx'
  have hf : EAmbFresh m := .of_memOK hok
  have hadj : EAdj m := .of_memOK hok
  have hamb : ∀ i ∈ Kc, ∃ b₁ b₂ j, m.ambRep j = m.ambRep i ∧ EAmbAt m b₁ b₂ j ∧ m.choiceOf j ≠ some false ∧
      UpperOK m b₁ b₂ := by
    intro i hi
    obtain ⟨b, off, al, b₁, b₂, j, sb, hc, hr, hch, hup⟩ := hcells i hi
    exact ⟨b₁, b₂, j, hr, eAmbAt_of_ptrCell hc, hch, .of_heapPair hel hup⟩
  refine entry_simR (Kc := Kc) hS' hsf hk hscope hty hact hmem hel hf hadj hok.cons ?_ ?_ ?_ (pInv_cut hP hne)
  · intro i hi
    obtain ⟨b₁, b₂, j, hr, he, -, -⟩ := hamb i hi
    exact ⟨b₁, b₂, j, hr, he⟩
  · intro i hi
    obtain ⟨b₁, b₂, j, hr, -, hch, -⟩ := hamb i hi
    simpa [Mem.choiceOf, hr] using hch
  · intro i hi
    obtain ⟨b₁, b₂, j, hr, he, -, hup⟩ := hamb i hi
    rw [entryPair_rep hr.symm, entryPair_eq hf he]
    obtain ⟨hne₁₂, blk₁, blk₂, x, h₁, h₂, hx₁, hx₂, -⟩ := hadj b₁ b₂ j he
    obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := hup blk₁ blk₂ h₁ h₂
    exact ⟨hne₁₂, blk₁, blk₂, x, h₁, h₂, hx₁, e₁, hx₂, e₂, e₃, e₄, e₅⟩

section
variable {fl vo va am mem : Bool} {L : Linked} {E : EnvSpec}

/-- **A derivation of a segment's view is one of the real state**
(module documentation). -/
theorem reach_seg (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L) (hvv : va = true → vo = false ∧ am = false)
    {I W Q : State × List Event → Prop} (hW : ∀ c, ¬ W c) (hQ : ∀ c, Q c → LiveSt c.1)
    {Kc : List Nat} {st : Stmt} {k kv : Cont} {a : Act} {stk : List Frame} {m : Mem} {log : List Event}
    (hc : ContCut kR kv k) (hsim : SimR ⟨fl, vo, va, am, mem⟩ L (.stmt st kv a stk m, log) (viewAt Kc (.stmt st kv a stk m, log)))
    (hne : NE (.stmt st kv a stk m))
    (h : Reach (openLTS L E) I W Q (viewAt Kc (.stmt st kv a stk m, log))) :
    Reach (openLTS L E) (Lift (TruncR kR) (Lift (SimR ⟨fl, vo, va, am, mem⟩ L) I))
      (Lift (TruncR kR) (Lift (SimR ⟨fl, vo, va, am, mem⟩ L) W))
      (Lift (TruncR kR) fun c => Lift (SimR ⟨fl, vo, va, am, mem⟩ L) Q c ∨
        (CutNull kR c ∧ Lift (SimR ⟨fl, vo, va, am, mem⟩ L) I c)) (.stmt st k a stk m, log) := by
  have hv := reach_of_view hU hvv hW hQ h _ hsim
  refine reach_of_cut (fun c ⟨_, _, hw⟩ => hW _ hw) (fun c ⟨_, ⟨_, _, hf, _⟩, _⟩ => hf) ?_ hv _ ⟨rfl, .stmt hc⟩ hne
  intro c ⟨cv, hr, hq⟩ hu
  have hu' := simR_ub (E := E) hr hu
  have e := hQ cv hq
  obtain ⟨c₁, t⟩ := cv
  simp only [openLTS] at hu' e
  split at hu' <;> simp_all [LiveSt]

end

/-! ### Where the segment is done -/

theorem ContCut.erase_or_lt {kv k : Cont} (h : ContCut kR kv k) :
    kv = eraseK kR ∨ SizeOf.sizeOf (eraseK kR) < SizeOf.sizeOf kv := by
  induction h with
  | cut => exact .inl rfl
  | seqCut => exact .inr (by simp <;> omega)
  | _ => rename_i ih; rcases ih with rfl | ih <;> exact .inr (by simp <;> omega)

theorem ContCut.real_of_erase {k : Cont} (h : ContCut kR (eraseK kR) k) : k = kR := by
  generalize e : eraseK kR = kv at h
  cases h with
  | cut => rfl
  | seqCut => exact absurd e (by intro e'; have := congrArg SizeOf.sizeOf e'; simp at this <;> omega)
  | _ =>
    rename_i hc
    rcases hc.erase_or_lt with rfl | hlt <;> exact absurd e (by intro e'; have := congrArg SizeOf.sizeOf e'; simp at this <;> omega)

/-- **The real state where the segment is done**: at `.null`, with the
real continuation `kR` past the segment, or with `.seq [] kR`. An
interior `seqCut` whose prefix is exhausted gives bare `kR`; a `.seq []`
frame the real and cut states share above the cut gives `.seq [] kR`. -/
theorem cutNull_real {c : State × List Event} (h : Lift (TruncR kR) (CutNull kR) c) :
    ∃ a stk m, c.1 = .stmt .null kR a stk m ∨ c.1 = .stmt .null (.seq [] kR) a stk m := by
  obtain ⟨cv, ⟨-, hr⟩, kv, a, stk, m, e, he⟩ := h
  obtain ⟨c₁, t⟩ := c; obtain ⟨cv₁, tv⟩ := cv
  simp only at hr e ⊢
  subst e
  cases hr with
  | stmt hc =>
    refine ⟨a, stk, m, ?_⟩
    rcases he with rfl | rfl
    · exact .inl (by rw [hc.real_of_erase])
    · generalize e : Cont.seq [] (eraseK kR) = kv at hc
      cases hc with
      | seqCut pre post k₀ hk =>
        simp only [Cont.seq.injEq] at e; obtain ⟨rfl, -⟩ := e
        exact .inl (by rw [hk]; rfl)
      | seq rest hc' =>
        simp only [Cont.seq.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        exact .inr (by rw [hc'.real_of_erase])
      | cut =>
        exfalso
        have := congrArg SizeOf.sizeOf e; simp at this <;> omega
      | _ => cases e
  | same h₁ _ => exact (h₁ _ _ _ _ _ rfl).elim

/-! ### A view derivation that stops at the segment's end -/

/-- **`Exec.reach`, avoiding `N`**: a derivation from an execution to `R`
whose invariant also excludes the states of `N`, given that an execution
to `R` from a state of `N` is already at `R` (`hN`). With `N` the view's
states at the segment's end, `reach_seg` then ends at the view's `Q`
only. -/
theorem Exec.reach_avoid {L : Linked} {E : EnvSpec} {P : List Event → Prop} {W Q : State × List Event → Prop}
    {R N : State → Prop} {log : List Event} {s : State} (h : Exec L E log R s)
    (hN : ∀ t, N t → Exec L E log R t → R t) (hP : P log)
    (hk : ∀ t, R t → Reach (openLTS L E) (fun c => P c.2 ∧ ¬ N c.1) W Q (t, log)) :
    Reach (openLTS L E) (fun c => P c.2 ∧ ¬ N c.1) W Q (s, log) := by
  induction h with
  | done hr => exact hk _ hr
  | @step s hp hl hn ih =>
    by_cases hs : N s
    · exact hk _ (hN s hs (.step hp hl hn))
    obtain ⟨s', hs'⟩ := hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := silent_node hs' log
    refine .step ⟨hP, hs⟩ h1 h2 h3 h4 h5 ⟨none, (s', log), hs', by simp⟩ fun l c hs => ?_
    obtain ⟨hs, hc⟩ := hs
    have := hl _ _ hs; subst this
    rcases c with ⟨t, lg⟩
    simp only [Option.toList_none, List.append_nil] at hc; subst hc
    exact ih t hs

/-- A state with no step has no execution to a postcondition it fails. -/
theorem Exec.stuck {L : Linked} {E : EnvSpec} {log : List Event} {R : State → Prop} {s : State}
    (h : Exec L E log R s) (hr : ¬ R s) (hs : ∀ l s', ¬ Step L E log s l s') : False := by
  cases h with
  | done h => exact hr h
  | step hp _ _ => obtain ⟨s', h⟩ := hp; exact hs _ _ h

/-- **A return to no caller frame has no execution to a statement
state**: its silent steps are to undefined behaviour, a refusal, or the
environment's violation, which have none. -/
theorem Exec.ret_top {L : Linked} {E : EnvSpec} {log : List Event} {R : State → Prop} {v : Val} {k : Cont}
    {a : Act} {m : Mem} (h : Exec L E log R (.ret v k a [] m))
    (hR : ∀ x, R x → ∃ st k a stk m, x = .stmt st k a stk m) : False := by
  have hnr : ∀ x, (∀ st k a stk m, x ≠ .stmt st k a stk m) → ¬ R x := fun x hx hr => by
    obtain ⟨_, _, _, _, _, e⟩ := hR x hr; exact hx _ _ _ _ _ e
  cases h with
  | done hr => exact hnr _ (fun _ _ _ _ _ e => by cases e) hr
  | step hp hl hn =>
    obtain ⟨s', hs⟩ := hp
    have he := hn s' hs
    cases hs <;> first
      | exact Exec.stuck he (hnr _ fun _ _ _ _ _ e => by cases e) fun _ _ h => by cases h
      | exact absurd (hl _ _ ‹_›) (by simp)
      | simp_all

end VerifiedCC.Logic.VCG
