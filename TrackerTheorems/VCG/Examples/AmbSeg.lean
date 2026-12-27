/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbSegEntry
import TrackerTheorems.VCG.Examples.AmbToy
import TrackerTheorems.VCG.Examples.AmbStatics
import VerifiedCCSpec.C.Libc.Alloc

/-!
# A segment in the view: regressions

For `VCG/AmbSeg.lean` and `VCG/AmbSegEntry.lean`:
* **Lifted past calls.** The unit `segP` defines
  `int f(int *p) { *p = 1; g(); malloc(8); return 0; }` and
  `void g(void) {}`, and declares `void *malloc(size_t)`. The store
  `*p = 1` (`AmbToy.sStore`) runs with the real continuation `kR`, the
  rest of `f`'s body. It holds a call of the defined `g` and a call of
  the declared `malloc` at its prototype (`Libc.mallocTy`). `seg_real`
  stops before the calls and is generic in the environment, so no libc
  binding or contract of `malloc` is used. `kR` is not of the fragment
  (`kR_out`, `calls_out`), but its cut (`eraseK kR`) is. The segment
  leaves only the way it ends (`seg_ne`). The unit is typed
  (`seg_typed`, `seg_unitsAt`), and `kR` and the store have the checks
  `SInvAt` asks of them at `f`'s activation (`seg_goodK`, `seg_goodS`).
  A derivation of the view of the cut state is one of the real state
  (`seg_real`). It ends at `.null` with all of `kR` still pending and
  `1` at `*p` in the real memory. No call has run there.
* **A cut inside a list.** The second unit `seg2P` stores twice,
  `*p = 1; *p = 2;`, before the calls. From the first store the cut
  (`ContCut.seqCut`) keeps the second store and drops the calls
  (`cut2`). The lifted derivation ends with `kR` pending (bare, or as
  `.seq [] kR`) and `2`
  at `*p` (`seg2_real`).
* **Re-entry.** At re-entry, the view's classes are chosen afresh
  (`hcells_of_cells`). The fixture memories record the choices as
  inputs: `AmbStaticsEx.M1up` records the upper choice and
  `AmbStaticsEx.M3` the lower one. The examples check `seg_simR`'s cell
  premise `hcells` on them. `M1up`'s class satisfies it, and no class
  list holding `M3`'s class does.
-/

namespace VerifiedCC.Logic.VCG.Examples.AmbSegEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Proof.Progress
open LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run
open VerifiedCC.Logic.VCG.Examples.AmbToy

/-- `void`. -/
abbrev tV : QualType := .mk .void {} none

/-- `unsigned long`, `size_t` on x86-64 Linux under its LP64 ABI
(as `Libc.mallocTy`). -/
abbrev tUL : QualType := .mk (.int .ulong) {} none

/-- `g`'s type, `void (void)`. -/
def gTy : FunType := .mk tV [] false true

/-- A function designator `s` of type `fty`, decayed to a pointer: the
callee a call to a declared function has (`Typed.callee`). -/
def fnRef (s : String) (fty : FunType) : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global s none)) (.mk (.function fty) {} none) .lvalue l0) false false [])
    (.mk (.pointer (.mk (.function fty) {} none)) {} none) .rvalue l0

/-- `g();`: an internal call. -/
def sCall : Stmt := .expr (.mk (.call (fnRef "g" gTy) #[] gTy false) tV .rvalue l0)

/-- `malloc(8);`: a call of the declared function `malloc`, at its
prototype (`Libc.mallocTy`). -/
def sMalloc : Stmt :=
  .expr (.mk (.call (fnRef "malloc" Libc.mallocTy) #[.mk (.intConst 8) tUL .rvalue l0] Libc.mallocTy false)
    (.mk (.pointer tV) {} none) .rvalue l0)

/-- `f`'s body, `{ *p = 1; g(); malloc(8); return 0; }`. -/
def segB : FunctionBody := { toyB with body := .block #[] #[sStore, sCall, sMalloc, sRet] }

/-- `f`'s declaration. -/
def segD : FunctionDecl := { toyD with body := some segB }

/-- `void g(void) {}`. -/
def gD : FunctionDecl :=
  { (default : FunctionDecl) with
    name := "g"
    symbol := "g"
    type := gTy
    linkage := Linkage.external
    definition := FunctionDef.external
    body := some { params := #[], locals := #[], body := .block #[] #[] } }

/-- `void *malloc(size_t);`, declared. -/
def mallocD : FunctionDecl :=
  { (default : FunctionDecl) with
    name := "malloc"
    symbol := "malloc"
    type := Libc.mallocTy
    linkage := Linkage.external
    definition := FunctionDef.none
    body := none }

/-- The unit: `f`, `g`, and the declaration of `malloc`. -/
def segP : Program := { (default : Program) with target := "x86_64-linux", functions := #[segD, gD, mallocD] }

/-- **The unit is typed** at every flag combination (`Typed.checkAt`). -/
theorem seg_typed (fl va vo am mem : Bool) : VerifiedCC.Frontend.Typed.checkAt fl segP va vo am false mem = true := by
  cases fl <;> cases va <;> cases vo <;> cases am <;> cases mem <;> decide +kernel

/-- **`UnitsAt` of a link of the one unit `segP`**, at every flag
combination: `seg_real`'s unit premises can hold together. -/
theorem seg_unitsAt {F : Flags} {L : Linked} (hT : L.target = Target.x86_64_linux) (hL : L.units = [segP]) :
    UnitsAt F L where
  target := hT
  typed P hP := by
    rw [hL, List.mem_singleton] at hP; subst hP
    obtain ⟨fl, vo, va, am, mem⟩ := F
    have hb : (segP.functions.toList.all fun d => d.body.all fun b => bodyVaOk segP b) = true := by decide +kernel
    simp only [hb, seg_typed, Bool.or_true, Bool.and_self]
  scope P hP := by
    rw [hL, List.mem_singleton] at hP; subst hP; decide +kernel
  incoming P hP d hd b hb p hp := by
    rw [hL, List.mem_singleton] at hP; subst hP
    simp only [segP, List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp only [segD, gD, mallocD, Option.some.injEq, reduceCtorEq] at hb <;>
      subst hb <;> simp only [segB, toyB, List.mem_singleton, List.not_mem_nil] at hp
    subst hp
    exact ⟨by decide +kernel, fun _ => by decide +kernel⟩
  memRes P hP d hd b _ hr := by
    rw [hL, List.mem_singleton] at hP; subst hP
    simp only [segP, List.mem_cons, List.mem_nil_iff, or_false] at hd
    rw [hT] at hr
    rcases hd with rfl | rfl | rfl <;> exact absurd hr (by decide +kernel)
  incomingTy P hP d hd b hb p hp := by
    rw [hL, List.mem_singleton] at hP; subst hP
    simp only [segP, List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp only [segD, gD, mallocD, Option.some.injEq, reduceCtorEq] at hb <;>
      subst hb <;> simp only [segB, toyB, List.mem_singleton, List.not_mem_nil] at hp
    subst hp
    rfl

/-- `f`'s activation, `p` bound to block `pb`. -/
abbrev segA (u : Nat) (pb : BlockId) : Act := bindFrom (Act.start u segD segB) (paramNames segB) pb

/-- The cut continuation: the body's blocks. -/
abbrev kE (bs : List BlockId) : Cont := .endBlock [] (.endBlock bs .stop)

/-- The real continuation past the store: the rest of `f`'s body, then
its end. -/
abbrev kR (bs : List BlockId) : Cont := .seq [sCall, sMalloc, sRet] (kE bs)

/-- The real continuation is not of the fragment: neither call is. -/
theorem kR_out (bs : List BlockId) : ContOK (kR bs) = false := by
  have : sfragOK sCall = false := by decide
  simp [ContOK, sfragList, this]

theorem calls_out : sfragOK sCall = false ∧ sfragOK sMalloc = false := by decide

/-- `f` is not a leaf: `actTy_leaf` does not apply, `actTy_of` does. -/
theorem seg_not_leaf : LeafOK segP "f" = false := by decide

theorem seg_actTy {L : Linked} {u pb : Nat} (hT : L.target = Target.x86_64_linux)
    (hu : L.units[u]? = some segP) : ActTy L (segA u pb) := by
  apply actTy_of
  have hu' : (segA u pb).unit = u := rfl
  have hb : (segA u pb).body = segB := rfl
  simp only [hT, Linked.comps, Linked.enums, hu', hu, hb]
  decide

/-- The store has the checks `SInvAt` asks of the current statement at
`f`'s activation (`GoodSAt`). -/
theorem seg_goodS (F : Flags) (u pb : Nat) : GoodSAt F segP (segA u pb) ["p"] sStore := by
  obtain ⟨fl, vo, va, am, mem⟩ := F
  have hb : (segA u pb).body = segB := rfl
  have hf : (segA u pb).fn = segD := rfl
  simp only [GoodSAt, ctxOf, hb, hf]
  cases fl <;> cases vo <;> cases va <;> cases am <;> cases mem <;> decide +kernel

theorem ref_pS (L : Linked) (u pb : Nat) : refBlock ⟨L, segA u pb⟩ (.local "p") = some pb := rfl
theorem decl_pS (L : Linked) (u pb : Nat) : declVol ⟨L, segA u pb⟩ (.local "p") = false := rfl

/-- **The real continuation's checks hold** (`GoodKAt`, the continuation
part of `SInvAt`) at `f`'s activation, its body's blocks `[pb]`: the
calls are typed, of declared functions the unit uses. -/
theorem seg_goodK (F : Flags) (u pb : Nat) : GoodKAt F segP (segA u pb) ["p"] (kR [pb]) := by
  obtain ⟨fl, vo, va, am, mem⟩ := F
  refine ⟨?_, [], ["p"], rfl, by simp, .inr ⟨["p"], [], rfl, ?_, .inl ⟨rfl, rfl, rfl, ?_⟩⟩⟩
  · have hb : (segA u pb).body = segB := rfl
    have hf : (segA u pb).fn = segD := rfl
    intro s hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    simp only [GoodSAt, ctxOf, hb, hf]
    rcases hs with rfl | rfl | rfl <;>
      cases fl <;> cases vo <;> cases va <;> cases am <;> cases mem <;> decide +kernel
  · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨pb, by simp, rfl⟩
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb; exact .inl ⟨"p", by simp, rfl⟩

/-- Its cut is: the body's blocks alone. -/
theorem kR_cut (bs : List BlockId) : eraseK (kR bs) = .endBlock [] (.endBlock bs .stop) := rfl

theorem cut_ok (bs : List BlockId) : ContOK (eraseK (kR bs)) = true := rfl

theorem cut_ty {L : Linked} {u : Nat} (bs : List BlockId) : ContTy (TyOK L u) (eraseK (kR bs)) := trivial

theorem frag_store : sfragOK sStore = true := by decide

/-- The segment leaves only the way it ends. -/
theorem seg_ne {a : Act} {stk : List Frame} {m : Mem} (bs : List BlockId) :
    NE (.stmt sStore (eraseK (kR bs)) a stk m) := by
  refine ⟨?_, ?_⟩
  · simp [kR_cut, brOf, coOf, Cont.breakOut, Cont.continueAt, stmtNE, sStore]
  · simp [kR_cut, ContNE]

/-- The view's postcondition: at the segment's end (`CutEnd`) in
activation `a`, `v` at block `b`. -/
def AtEnd (bs : List BlockId) (a : Act) (b : Nat) (v : Int) (t : State) : Prop :=
  ∃ V', (t = .stmt .null (kE bs) a [] V' ∨ t = .stmt .null (.seq [] (kE bs)) a [] V') ∧
    cellValAt V' b 0 4 true 4 = some v

/-- The view's states at the segment's end. -/
def EndSt (bs : List BlockId) (t : State) : Prop :=
  ∃ a V', t = .stmt .null (kE bs) a [] V' ∨ t = .stmt .null (.seq [] (kE bs)) a [] V'

theorem atEnd_stmt {bs : List BlockId} {a₀ : Act} {b : Nat} {v : Int} :
    ∀ x, AtEnd bs a₀ b v x → ∃ st k a stk m, x = .stmt st k a stk m := by
  rintro x ⟨V', (rfl | rfl), -⟩ <;> exact ⟨_, _, _, _, _, rfl⟩

/-- A silent execution reaching `AtEnd` from the segment's end at `kE`
is already there: the steps `nullEnd` from that state lead to the body's
end, which returns to no caller frame, so they reach no `AtEnd` state. -/
theorem end_stays {L : Linked} {E : EnvSpec} {log : List Event} {bs : List BlockId} {a₀ : Act} {b : Nat}
    {v : Int} {a : Act} {V : Mem} (h : Exec L E log (AtEnd bs a₀ b v) (.stmt .null (kE bs) a [] V)) :
    AtEnd bs a₀ b v (.stmt .null (kE bs) a [] V) := by
  cases h with
  | done h => exact h
  | step _ _ hn =>
    exfalso
    have h₁ := hn _ .nullEnd
    cases h₁ with
    | done h =>
      obtain ⟨_, (e | e), -⟩ := h <;> cases e
    | step _ _ hn₁ =>
      have h₂ := hn₁ _ .nullEnd
      cases h₂ with
      | done h => obtain ⟨_, (e | e), -⟩ := h <;> cases e
      | step _ _ hn₂ => exact Exec.ret_top (hn₂ _ .nullStop) atEnd_stmt

/-- An execution to `AtEnd` from a state of `EndSt` is at `AtEnd`. -/
theorem endSt_done {L : Linked} {E : EnvSpec} {log : List Event} {bs : List BlockId} {a₀ : Act} {b : Nat}
    {v : Int} : ∀ t, EndSt bs t → Exec L E log (AtEnd bs a₀ b v) t → AtEnd bs a₀ b v t := by
  rintro t ⟨a, V, rfl | rfl⟩ h
  · exact end_stays h
  · cases h with
    | done h => exact h
    | step _ _ hn =>
      obtain ⟨V', (e | e), hc⟩ := end_stays (hn _ .nullSeqEnd)
      · cases e; exact ⟨_, .inr rfl, hc⟩
      · cases e

/-- The store, in the view of the cut state, to the segment's end. The
derivation's invariant excludes the states at the segment's end
(`EndSt`), so it takes none of their steps (`nullEnd`, `nullSeqEnd`). -/
theorem view_seg {L : Linked} {E : EnvSpec} {log : List Event} {u pb b : Nat} {bs : List BlockId} {V : Mem}
    (hT : L.target = Target.x86_64_linux)
    (hp : ptrCellAt V pb 0 8 = some (.blk b 0 .whole)) (hs : SlotAt V b 0 4 4) :
    Reach (openLTS L E) (fun c => True ∧ ¬ EndSt bs c.1) (fun _ => False) (fun c => AtEnd bs (segA u pb) b 1 c.1)
      (.stmt sStore (kE bs) (segA u pb) [] V, log) := by
  have ha : AsgL ⟨L, segA u pb⟩ V lhs one b 0 (.int 4 true) 4 (.int 1) ((bytesOfInt 4 1).map AByte.int) := by
    refine ⟨?_, ?_, ?_, hs, rfl, .inl ⟨4, true, 1, rfl, rfl, rfl, ?_⟩⟩
    · simp only [lhs, pRd, locVal, ptrVal, readPtr, hT, acc_tP, ref_pS, decl_pS, ptr_tP, hp]; rfl
    · simp [volFree, namedObj, ptrObj, lhs, pRd]
    · show accessOf _ _ tI = _
      rw [hT, acc_tI]
    · simp [pureVal, one]
  exact Exec.reach_avoid (P := fun _ => True) (N := EndSt bs)
    (exec_assignLStmt ha (.done ⟨_, .inl rfl, cellValAt_setMem_self hs.readAt 1⟩)) endSt_done trivial
    fun _ ht => .done ht

/-- **The store, lifted past the calls** (module documentation). From
the real state at the store with `kR` next, there is a derivation that
ends at `.null` with all of `kR` still pending, and with `1` at `*p` in
the real memory. No call has run at that point. `p`'s cell holds an
ambiguity of a class of `Kc`, so the view reads it as the literal
pointer to its upper candidate `b₂`.

`seg_goodK`, `seg_goodS` and `seg_unitsAt` show that the continuation,
statement and unit parts of the premises can hold for `segP`. No
concrete memory and stack are built for the rest of `SInvAt` and
`PInv` (`AmbToy` names them as premises too), so `hS` and `hP` stay
named. -/
theorem seg_real {fl vo va am mem : Bool} {L : Linked} {E : EnvSpec} {u pb b₁ b₂ j : Nat} {bs : List BlockId}
    {stk : List Frame} {M : Mem} {log : List Event} {Kc : List Nat}
    (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L) (hvv : va = true → vo = false ∧ am = false)
    (hT : L.target = Target.x86_64_linux) (hu : L.units[u]? = some segP)
    (hS : SInvAt ⟨fl, vo, va, am, mem⟩ L (.stmt sStore (kR bs) (segA u pb) stk M))
    (hP : PInv ⟨fl, vo, va, am, mem⟩ L (.stmt sStore (kR bs) (segA u pb) stk M))
    (hel : NoEmptyLive M) (hok : VerifiedCC.Logic.MemOK M)
    (hcells : ∀ i ∈ Kc, ∃ b off al c₁ c₂ j' sb, ptrCellAt M b off al = some (.amb c₁ c₂ j' sb) ∧
      M.ambRep j' = M.ambRep i ∧ M.choiceOf j' ≠ some false ∧ HeapPair M c₁ c₂)
    (hp : ptrCellAt M pb 0 8 = some (.amb b₁ b₂ j .whole)) (hin : inKc Kc M j = true) (hs : SlotAt M b₂ 0 4 4) :
    Reach (openLTS L E) (fun _ => True) (fun _ => False)
      (fun c => ∃ a stk' M', (c.1 = .stmt .null (kR bs) a stk' M' ∨ c.1 = .stmt .null (.seq [] (kR bs)) a stk' M') ∧
        cellValAt M' b₂ 0 4 true 4 = some 1)
      (.stmt sStore (kR bs) (segA u pb) stk M, log) := by
  have hsim := seg_simR (log := log) (Kc := Kc) (ContCut.cut (kR := kR bs)) hS hP (seg_ne bs) frag_store (cut_ok bs)
    (cut_ty bs) (seg_actTy hT hu) hel hok hcells
  have hpv : ptrCellAt (viewMem Kc M) pb 0 8 = some (.blk b₂ 0 .whole) := by
    rw [ptrCellAt_viewMem, hp]; simp [litPtr, hin]
  have hv := view_seg (E := E) (log := log) (u := u) (bs := bs) hT hpv (slot_view hs)
  have h := reach_seg hU hvv (fun _ h => h)
    (fun c ⟨V', e, _⟩ => by rcases e with e | e <;> rw [e] <;> trivial) ContCut.cut hsim (seg_ne bs) hv
  refine (h.weaken (fun _ _ => trivial) fun _ ⟨_, _, ⟨_, _, hw⟩⟩ => hw).bind fun c hq => .done ?_
  rcases hq with ⟨cv, hr, ⟨cw, hsw, V', e, hval⟩ | ⟨⟨kv, a, stk', m, e, hk⟩, cw, hsw, -, hn⟩⟩
  · obtain ⟨K, ⟨-, hst⟩, -⟩ := hsw
    obtain ⟨ht, hr'⟩ := hr
    obtain ⟨c₁, t⟩ := c; obtain ⟨cv₁, tv⟩ := cv; obtain ⟨cw₁, tw⟩ := cw
    simp only at e hst hr' ⊢
    rcases e with rfl | rfl
    · cases hst with
      | stmt hm =>
        cases hr' with
        | stmt hc => exact ⟨_, _, _, .inl (by rw [hc.real_of_erase]), hm.cellValAt_of_view hval⟩
        | same h₁ _ => exact (h₁ _ _ _ _ _ rfl).elim
    · cases hst with
      | stmt hm =>
        obtain ⟨a', stk'', M'', hc⟩ := cutNull_real (kR := kR bs) (c := (c₁, t))
          ⟨(_, tv), ⟨ht, hr'⟩, _, _, _, _, rfl, .inr rfl⟩
        refine ⟨a', stk'', M'', hc, ?_⟩
        cases hr' with
        | stmt _ => rcases hc with hc | hc <;> cases hc <;> exact hm.cellValAt_of_view hval
        | same h₁ _ => exact (h₁ _ _ _ _ _ rfl).elim
  · -- a state at the segment's end that the derivation stepped from: none
    exfalso
    obtain ⟨K, ⟨-, hst⟩, -, -, -, hvw⟩ := hsw
    obtain ⟨cv₁, tv⟩ := cv; obtain ⟨cw₁, tw⟩ := cw
    simp only at e hst hvw hn
    subst e
    cases hst with
    | stmt _ =>
      simp only [ViewOK] at hvw; subst hvw
      rcases hk with rfl | rfl
      · exact hn ⟨_, _, .inl rfl⟩
      · exact hn ⟨_, _, .inr rfl⟩

/-! ### A cut inside a compound statement's list (`seqCut`) -/

/-- `2`. -/
def two : Ast.Expr := .mk (.intConst 2) tI .rvalue l0

/-- `*p = 2;`. -/
def sStore2 : Stmt := .expr (.mk (.assign lhs two) tI .rvalue l0)

/-- `f`'s body in the second unit, `{ *p = 1; *p = 2; g(); malloc(8); return 0; }`. -/
def seg2B : FunctionBody := { toyB with body := .block #[] #[sStore, sStore2, sCall, sMalloc, sRet] }

/-- `f`'s declaration in the second unit. -/
def seg2D : FunctionDecl := { toyD with body := some seg2B }

/-- The second unit: `f` with two stores, `g`, and the declaration of `malloc`. -/
def seg2P : Program := { segP with functions := #[seg2D, gD, mallocD] }

/-- `f`'s activation in the second unit, `p` bound to block `pb`. -/
abbrev seg2A (u pb : Nat) : Act := bindFrom (Act.start u seg2D seg2B) (paramNames seg2B) pb

/-- The statements of `kR` (`kR bs = .seq post (kE bs)`). -/
abbrev post : List Stmt := [sCall, sMalloc, sRet]

/-- The real continuation at the first store: the rest of the list, the
second store and then `post`. -/
abbrev k2 (bs : List BlockId) : Cont := .seq ([sStore2] ++ post) (kE bs)

/-- The cut keeps the second store (`pre`) and drops `post`. -/
theorem cut2 (bs : List BlockId) : ContCut (kR bs) (.seq [sStore2] (eraseK (kR bs))) (k2 bs) :=
  .seqCut [sStore2] post (kE bs) rfl

theorem cut2_ok (bs : List BlockId) : ContOK (.seq [sStore2] (eraseK (kR bs))) = true := by
  have : sfragOK sStore2 = true := by decide
  simp [kR_cut, ContOK, sfragList, this]

theorem seg2_ne {a : Act} {stk : List Frame} {m : Mem} (bs : List BlockId) :
    NE (.stmt sStore (.seq [sStore2] (eraseK (kR bs))) a stk m) := by
  refine ⟨?_, ?_⟩
  · simp [kR_cut, brOf, coOf, Cont.breakOut, Cont.continueAt, stmtNE, sStore]
  · simp [kR_cut, ContNE, stmtNEList, stmtNE, sStore2]

theorem seg2_typed (fl va vo am mem : Bool) : VerifiedCC.Frontend.Typed.checkAt fl seg2P va vo am false mem = true := by
  cases fl <;> cases va <;> cases vo <;> cases am <;> cases mem <;> decide +kernel

theorem seg2_actTy {L : Linked} {u pb : Nat} (hT : L.target = Target.x86_64_linux)
    (hu : L.units[u]? = some seg2P) : ActTy L (seg2A u pb) := by
  apply actTy_of
  have hu' : (seg2A u pb).unit = u := rfl
  have hb : (seg2A u pb).body = seg2B := rfl
  simp only [hT, Linked.comps, Linked.enums, hu', hu, hb]
  decide

/-- The real continuation at the first store has the checks `SInvAt`
asks of it (`GoodKAt`), as `seg_goodK`. -/
theorem seg2_goodK (F : Flags) (u pb : Nat) : GoodKAt F seg2P (seg2A u pb) ["p"] (k2 [pb]) := by
  obtain ⟨fl, vo, va, am, mem⟩ := F
  refine ⟨?_, [], ["p"], rfl, by simp, .inr ⟨["p"], [], rfl, ?_, .inl ⟨rfl, rfl, rfl, ?_⟩⟩⟩
  · have hb : (seg2A u pb).body = seg2B := rfl
    have hf : (seg2A u pb).fn = seg2D := rfl
    intro s hs
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hs
    simp only [GoodSAt, ctxOf, hb, hf]
    rcases hs with rfl | rfl | rfl | rfl <;>
      cases fl <;> cases vo <;> cases va <;> cases am <;> cases mem <;> decide +kernel
  · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨pb, by simp, rfl⟩
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb; exact .inl ⟨"p", by simp, rfl⟩

theorem ref_p2 (L : Linked) (u pb : Nat) : refBlock ⟨L, seg2A u pb⟩ (.local "p") = some pb := rfl
theorem decl_p2 (L : Linked) (u pb : Nat) : declVol ⟨L, seg2A u pb⟩ (.local "p") = false := rfl

theorem asg2 {L : Linked} {u pb b : Nat} {V : Mem} {e : Ast.Expr} {v : Int}
    (hT : L.target = Target.x86_64_linux)
    (hp : ptrCellAt V pb 0 8 = some (.blk b 0 .whole)) (hs : SlotAt V b 0 4 4)
    (he : ∀ m, pureVal ⟨L, seg2A u pb⟩ m e = some v) :
    AsgL ⟨L, seg2A u pb⟩ V lhs e b 0 (.int 4 true) 4 (.int v) ((bytesOfInt 4 v).map AByte.int) := by
  refine ⟨?_, ?_, ?_, hs, rfl, .inl ⟨4, true, v, rfl, rfl, rfl, ?_⟩⟩
  · simp only [lhs, pRd, locVal, ptrVal, readPtr, hT, acc_tP, ref_p2, decl_p2, ptr_tP, hp]; rfl
  · simp [volFree, namedObj, ptrObj, lhs, pRd]
  · show accessOf _ _ tI = _
    rw [hT, acc_tI]
  · exact he _

/-- Both stores, in the view of the cut state, to the segment's end. -/
theorem view_seg2 {L : Linked} {E : EnvSpec} {log : List Event} {u pb b : Nat} {bs : List BlockId} {V : Mem}
    (hT : L.target = Target.x86_64_linux) (hpb : pb ≠ b)
    (hp : ptrCellAt V pb 0 8 = some (.blk b 0 .whole)) (hs : SlotAt V b 0 4 4) :
    Reach (openLTS L E) (fun c => True ∧ ¬ EndSt bs c.1) (fun _ => False) (fun c => AtEnd bs (seg2A u pb) b 2 c.1)
      (.stmt sStore (.seq [sStore2] (kE bs)) (seg2A u pb) [] V, log) := by
  have ha₁ := asg2 (u := u) hT hp hs (e := one) (v := 1) (fun _ => by simp [pureVal, one])
  have hp₁ : ptrCellAt (setMem V b 0 ((bytesOfInt 4 1).map AByte.int)) pb 0 8 = some (.blk b 0 .whole) := by
    rw [ptrCellAt_setMem_ne hpb]; exact hp
  have hs₁ := slotAt_setMem (b := b) (off := 0) (bs := (bytesOfInt 4 1).map AByte.int) hs
  have ha₂ := asg2 (u := u) hT hp₁ hs₁ (e := two) (v := 2) (fun _ => by simp [pureVal, two])
  exact Exec.reach_avoid (P := fun _ => True) (N := EndSt bs)
    (exec_assignLStmt ha₁ (exec_nullSeq (exec_assignLStmt ha₂
      (.done ⟨_, .inr rfl, cellValAt_setMem_self hs₁.readAt 2⟩)))) endSt_done trivial
    fun _ ht => .done ht

/-- **Both stores, lifted past the calls, from a cut inside the list**
(`ContCut.seqCut`, `pre = [*p = 2]`, `post` the calls and the `return`).
From the real state at the first store, there is a derivation that ends
at `.null` with exactly `kR = .seq post (kE bs)` pending (or `.seq []`
around it), with `2` at `*p` in the real memory: the second store, kept
by the cut, has run. Premises as `seg_real`'s, and `p`'s own block is not
`b₂`. -/
theorem seg2_real {fl vo va am mem : Bool} {L : Linked} {E : EnvSpec} {u pb b₁ b₂ j : Nat} {bs : List BlockId}
    {stk : List Frame} {M : Mem} {log : List Event} {Kc : List Nat}
    (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L) (hvv : va = true → vo = false ∧ am = false)
    (hT : L.target = Target.x86_64_linux) (hu : L.units[u]? = some seg2P)
    (hS : SInvAt ⟨fl, vo, va, am, mem⟩ L (.stmt sStore (k2 bs) (seg2A u pb) stk M))
    (hP : PInv ⟨fl, vo, va, am, mem⟩ L (.stmt sStore (k2 bs) (seg2A u pb) stk M))
    (hel : NoEmptyLive M) (hok : VerifiedCC.Logic.MemOK M)
    (hcells : ∀ i ∈ Kc, ∃ b off al c₁ c₂ j' sb, ptrCellAt M b off al = some (.amb c₁ c₂ j' sb) ∧
      M.ambRep j' = M.ambRep i ∧ M.choiceOf j' ≠ some false ∧ HeapPair M c₁ c₂)
    (hpb : pb ≠ b₂) (hp : ptrCellAt M pb 0 8 = some (.amb b₁ b₂ j .whole)) (hin : inKc Kc M j = true)
    (hs : SlotAt M b₂ 0 4 4) :
    Reach (openLTS L E) (fun _ => True) (fun _ => False)
      (fun c => ∃ a stk' M', (c.1 = .stmt .null (kR bs) a stk' M' ∨ c.1 = .stmt .null (.seq [] (kR bs)) a stk' M') ∧
        cellValAt M' b₂ 0 4 true 4 = some 2)
      (.stmt sStore (k2 bs) (seg2A u pb) stk M, log) := by
  have hsim := seg_simR (log := log) (Kc := Kc) (cut2 bs) hS hP (seg2_ne bs) frag_store (cut2_ok bs)
    trivial (seg2_actTy hT hu) hel hok hcells
  have hpv : ptrCellAt (viewMem Kc M) pb 0 8 = some (.blk b₂ 0 .whole) := by
    rw [ptrCellAt_viewMem, hp]; simp [litPtr, hin]
  have hv := view_seg2 (E := E) (log := log) (u := u) (bs := bs) hT hpb hpv (slot_view hs)
  have h := reach_seg hU hvv (fun _ h => h)
    (fun c ⟨V', e, _⟩ => by rcases e with e | e <;> rw [e] <;> trivial) (cut2 bs) hsim (seg2_ne bs) hv
  refine (h.weaken (fun _ _ => trivial) fun _ ⟨_, _, ⟨_, _, hw⟩⟩ => hw).bind fun c hq => .done ?_
  rcases hq with ⟨cv, hr, ⟨cw, hsw, V', e, hval⟩ | ⟨⟨kv, a, stk', m, e, hk⟩, cw, hsw, -, hn⟩⟩
  · obtain ⟨K, ⟨-, hst⟩, -⟩ := hsw
    obtain ⟨ht, hr'⟩ := hr
    obtain ⟨c₁, t⟩ := c; obtain ⟨cv₁, tv⟩ := cv; obtain ⟨cw₁, tw⟩ := cw
    simp only at e hst hr' ⊢
    rcases e with rfl | rfl
    · cases hst with
      | stmt hm =>
        cases hr' with
        | stmt hc => exact ⟨_, _, _, .inl (by rw [hc.real_of_erase]), hm.cellValAt_of_view hval⟩
        | same h₁ _ => exact (h₁ _ _ _ _ _ rfl).elim
    · cases hst with
      | stmt hm =>
        obtain ⟨a', stk'', M'', hc⟩ := cutNull_real (kR := kR bs) (c := (c₁, t))
          ⟨(_, tv), ⟨ht, hr'⟩, _, _, _, _, rfl, .inr rfl⟩
        refine ⟨a', stk'', M'', hc, ?_⟩
        cases hr' with
        | stmt _ => rcases hc with hc | hc <;> cases hc <;> exact hm.cellValAt_of_view hval
        | same h₁ _ => exact (h₁ _ _ _ _ _ rfl).elim
  · -- a state at the segment's end that the derivation stepped from: none
    exfalso
    obtain ⟨K, ⟨-, hst⟩, -, -, -, hvw⟩ := hsw
    obtain ⟨cv₁, tv⟩ := cv; obtain ⟨cw₁, tw⟩ := cw
    simp only at e hst hvw hn
    subst e
    cases hst with
    | stmt _ =>
      simp only [ViewOK] at hvw; subst hvw
      rcases hk with rfl | rfl
      · exact hn ⟨_, _, .inl rfl⟩
      · exact hn ⟨_, _, .inr rfl⟩

/-! ### Re-entry -/

open VerifiedCC.Logic.VCG.Examples.AmbStaticsEx in
/-- A fixture memory recording the upper choice for its ambiguity
(`M1up`): the class satisfies `seg_simR`'s cell premise `hcells`. -/
example : ∀ i ∈ cellsKc M1up [(0, 0)], ∃ b off al b₁ b₂ j sb, ptrCellAt M1up b off al = some (.amb b₁ b₂ j sb) ∧
    M1up.ambRep j = M1up.ambRep i ∧ M1up.choiceOf j ≠ some false ∧ HeapPair M1up b₁ b₂ := by
  refine hcells_of_cells fun b o hm => ⟨2, ?_, by simp [Mem.blockSize, M1up, M1, heapBlk], ?_⟩
  · simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨_, up_cell0, .inl (by simp [Mem.norm, Mem.choiceOf, M1up, M1])⟩
  · intro b₁ j s hc
    simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    rw [up_cell0] at hc; cases hc
    intro blk₁ blk₂ h₁ h₂
    simp only [M1up, M1] at h₁ h₂
    simp at h₁ h₂
    subst h₁ h₂
    simp [lowBlk, heapBlk]

open VerifiedCC.Logic.VCG.Examples.AmbStaticsEx in
/-- A fixture memory recording the lower choice for its ambiguity (`M3`):
no class list holding its class satisfies `seg_simR`'s cell premise
`hcells`. -/
example : ¬ ∀ i ∈ [0], ∃ b off al b₁ b₂ j sb, ptrCellAt M3 b off al = some (.amb b₁ b₂ j sb) ∧
    M3.ambRep j = M3.ambRep i ∧ M3.choiceOf j ≠ some false ∧ HeapPair M3 b₁ b₂ := by
  intro h
  obtain ⟨-, -, -, -, -, j, -, -, hr, hch, -⟩ := h 0 (by simp)
  simp only [M3, M1, id] at hr
  subst hr
  exact hch (by simp [Mem.choiceOf, M3, M1])

end VerifiedCC.Logic.VCG.Examples.AmbSegEx
