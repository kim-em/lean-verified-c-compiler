/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallAsg
import TrackerTheorems.VCG.CallFrame
import VerifiedCCLogic.AssignLv
import VerifiedCCLogic.SubVals

/-!
# `lhs = f(e₁, …, eₙ)` for a place `lhs`

`CallAsg`'s rules for a left operand that is any integer lvalue `locVal`
locates (`p->f`, `*p`, `a.f`, …), not only a variable: `AsgPlace` says
`lhs` is a non-volatile integer lvalue whose location is the writable
slot at offset `off` of block `b` (as `AsgL`, `VerifiedCCLogic/AssignLv.lean`,
without the right operand). The assignment stores `z`'s `n` bytes there
(`setMem M b off (asgBytes n z)`, as `exec_assignL`).

The operands are unsequenced (C17 6.5.16p3): `lhs` may be partly or
wholly evaluated before the call, in the call's memory `m₀`, and the
rest of its evaluation and the store happen in the memory `M` the callee
returns in. A variable's partial evaluation reads nothing, so it is one
in every memory (`asgVar_pe_mem`); a place's reads memory (`p`'s value
for `p->f`), so the rules ask that every subexpression of `lhs` has the
same values in `M` as in `m₀` (`hagR : … → AllSub (ValsAgree ⟨L, a⟩ M m₀) lhs`),
and `PE.agree` carries the partial evaluation across.

* `reach_asgEnterL`, `reach_asgFinishL`: the halves (`reach_asgEnter`,
  `reach_asgFinish`);
* `reach_asgCallGL`, `reach_asgCallGLStmt`: the rules (`reach_asgCallG`,
  `reach_asgCallGStmt`);
* `va_member`, `allSub_member`: the values of a member designator agree,
  for `hagR`.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- The bytes of the integer `z` stored in `n` bytes. -/
abbrev asgBytes (n : Nat) (z : Int) : List AByte := (bytesOfInt n z).map VerifiedCC.C.AByte.int

/-- **The left operand of `lhs = …`, a place**: a non-volatile integer
lvalue (`intTy`, `volFree`) accessed with chunk `.int n s` at alignment
`al`, whose location is the writable slot at offset `off` of block `b`
(`AsgL` without the right operand). -/
structure AsgPlace (X : Ctx) (m : Mem) (lhs : Ast.Expr) (b : BlockId) (off n : Nat) (s : Bool) (al : Nat) : Prop where
  loc : locVal X m lhs = some (.blk b off .whole)
  ity : intTy lhs.ty = true
  vol : volFree X lhs = true
  acc : accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some (.int n s, al)
  slot : SlotAt m b off n al

section
variable {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {b : BlockId} {off n : Nat} {s : Bool} {al : Nat} {v : Int}

/-- The assignment of `v` itself (`AsgL`, its right operand the constant
`v`): the pending store's lemmas apply. -/
theorem AsgPlace.asgL (h : AsgPlace X m lhs b off n s al) (v : Int) :
    AsgL X m lhs (constE v) b off (.int n s) al (.int v) (asgBytes n v) :=
  asgL_int h.loc h.vol h.ity h.acc h.slot (by simp [pureVal])

theorem AsgPlace.of_blocks {m' : Mem} (h : AsgPlace X m lhs b off n s al) (hl : locVal X m' lhs = locVal X m lhs)
    (hb : m'.blocks b = m.blocks b) : AsgPlace X m' lhs b off n s al :=
  ⟨hl.trans h.loc, h.ity, h.vol, h.acc, by obtain ⟨blk, hb', hok⟩ := h.slot; exact ⟨blk, hb.trans hb', hok⟩⟩

theorem AsgPlace.lhs_done (h : AsgPlace X m lhs b off n s al) {kl : RExpr} (hk : PE X m lhs kl)
    (hd : kl.done.isSome) : ∃ fp, Reads fp ∧ kl = .loc (.blk b off .whole) fp := by
  obtain ⟨q, fp, hq, hf, rfl⟩ := hk.done_loc hd (by simp [h.loc])
  rw [h.loc] at hq; cases hq; exact ⟨fp, hf, rfl⟩

theorem AsgPlace.red_val (h : AsgPlace X m lhs b off n s al) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : RhsV v kr) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m (.val v' fp') m') :
    v' = .int v ∧ m' = setMem m b off (asgBytes n v) ∧
      fp'.getLast? = some (asgLTouch m lhs b off (.int n s)) ∧ Reads fp'.dropLast := by
  obtain ⟨ik, htk, -, htv⟩ := intTy_ty h.ity
  have ha := h.acc
  cases hred
  all_goals first
    | (simp_all [Ast.Expr.ty]; done)
    | (cases hl; done)
    | skip
  have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) _ = some _›
  have hst := ‹m.Store _ _ _ _ _ _ _›
  rw [ha] at hacc
  simp only [Option.some.injEq, Prod.mk.injEq] at hacc
  obtain ⟨rfl, rfl⟩ := hacc
  obtain ⟨f₁, hf₁, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
  cases hkl
  obtain ⟨hkr, hf₂⟩ := hr.2 _ rfl
  cases hkr
  obtain ⟨rfl, rfl, rfl⟩ := store_slot_inv (c := .int n s) (by simpa [Chunk.size] using h.slot) (encode_int n s v) hst
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [asgLTouch]
  · simpa using reads_append hf₁ hf₂

/-- **The steps of the node**: the store, made or deferred. -/
theorem AsgPlace.red_node (h : AsgPlace X m lhs b off n s al) {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : RhsV v kr) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m r' m') :
    (∃ fp, r' = .val (.int v) fp ∧ m' = setMem m b off (asgBytes n v)) ∨
      (∃ fp, r' = .pend (asgLPend b off (asgBytes n v)) (.val (.int v) fp) ∧ m' = m) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := h.red_val hl hr hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl', -⟩ := h.red_val hl hr hin
      rw [hl'] at hlast
      cases hlast
      obtain ⟨blk, hb, -⟩ := h.slot
      have hlen : (asgBytes n v).length = n := by simp [asgBytes, bytesOfInt]
      simp only [asgLTouch, Chunk.size] at hb₁ hb₂ ⊢
      rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
      rw [setMem_blocks_self hb] at hb₂
      have hbe := Option.some.inj hb₂; subst hbe
      refine .inr ⟨fp₀, ?_, ?_⟩
      · have := getBytes_setBytes_at blk off (asgBytes n v)
        rw [hlen] at this
        simp [asgLPend, this, rmwNode]
      · exact setMem_revert hb hlen
    | @pendLift _ _ _ i _ _ _ _ hk =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact absurd hl PE.not_pend
      | 1, hk => simp at hk; exact (hr.1 _ _ hk).elim
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .op _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- The node with its operands done has a step, in any memory where the
slot is one. -/
theorem AsgPlace.red_exists (h : AsgPlace X m lhs b off n s al) {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : RhsV v kr) (hdl : kl.done.isSome) (hdr : kr.done.isSome) {m₁ : Mem}
    (hs : SlotAt m₁ b off n al) : ∃ r' m', Red X (.op (.assign lhs rhs) ty [kl, kr]) m₁ r' m' := by
  obtain ⟨ik, -, -, htv⟩ := intTy_ty h.ity
  obtain ⟨f₁, hf₁, rfl⟩ := h.lhs_done hl hdl
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hdr
  obtain ⟨rfl, hf₂⟩ := hr.2 f hf
  exact ⟨_, _, .assign htv h.acc (noConflict_reads (by simp [hf₁, hf₂]))
    (store_slot (c := .int n s) (by simpa [Chunk.size] using hs) (encode_int n s v))
    (not_writeClash_reads (reads_append hf₁ hf₂) _)⟩

/-- **The node is not undefined.** -/
theorem AsgPlace.not_redUB (h : AsgPlace X m lhs b off n s al) {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : RhsV v kr) : ¬ RedUB X (.op (.assign lhs rhs) ty [kl, kr]) m := by
  obtain ⟨ik, htk, -, htv⟩ := intTy_ty h.ity
  intro hu
  cases hu with
  | placed hrm hs hn =>
    exact hn (h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp)) (slotAt_revealMore hrm h.slot))
  | picked _ hrc =>
    obtain ⟨_, _, _, _, hrt, -⟩ := hrc
    simp [readTarget] at hrt
  | volObj hacc htv' hen hva hres hb₁ hvt hs =>
    obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨f₁', -, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
    cases hkl
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    exact not_volTouch (by simpa using namedObj_volFree h.vol) (h.slot.nonvol hb₁) hvt
  | volCplxStore hvol => simp [htv] at hvol
  | nullptrAccess hn =>
    cases kl <;> cases kr <;> simp only [NullptrRedex] at hn <;> simp_all
  | bitField _ hbf => cases hbf; cases hl
  | volBitField hba =>
    cases kl <;> cases kr <;> first | (simp [bfAccessed] at hba; done) | (cases hl <;> simp_all [bfAccessed])
  | volAgg hacc _ _ htc =>
    obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    simp_all
  | earlyRead hl' => simp [compoundLhs] at hl'
  | earlyVolObj hl' => simp [compoundLhs] at hl'
  | volVa hva => simp [vaAccessed] at hva
end

section
variable {L : Linked} {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {b : BlockId} {off n : Nat} {s : Bool} {al : Nat}
  {v : Int}

theorem AsgPlace.inert_node (h : AsgPlace ⟨L, a⟩ m lhs b off n s al) {ty : QualType} {kl kr : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) (hr : RhsV v kr) : Inert L a m (.op (.assign lhs rhs) ty [kl, kr]) := by
  obtain ⟨ik, htk, -, htv⟩ := intTy_ty h.ity
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by
      intro _ _ _ _ hv
      cases hv with
      | store hvol => simp [htv] at hvol
    notVolRedex := by cases kl <;> cases kr <;> simp [VolRedex, htv]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn, htk] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := h.not_redUB hl hr
    slice := fun hs => h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp)) h.slot }
end

/-! ### The values of a member designator -/

section
variable {X : Ctx} {m' m : Mem}

/-- A member designator of a structure or union whose designator agrees,
at a location in a block that is the same in both memories. -/
theorem va_member {e : Ast.Expr} {c : CompositeId} {i : Nat} {t : QualType} {l : SrcPos} {b : BlockId}
    {off : Nat} (he : ValsAgree X m' m e) (hv : locVal X m e = some (.blk b off .whole))
    (hb : m'.blocks b = m.blocks b) : ValsAgree X m' m (.mk (.member e c i) t .lvalue l) := by
  refine ⟨by simp [pureVal], by simp [ptrVal], ?_⟩
  have ha : ∀ k, addPtr m' (.blk b off .whole) k = addPtr m (.blk b off .whole) k := fun k => by
    simp only [addPtr, hb]
  simp only [locVal, he.2.2, hv, memberPtr, ha]

theorem allSub_member {P : Ast.Expr → Prop} {e : Ast.Expr} {c : CompositeId} {i : Nat} {t : QualType}
    {cat : ValueCat} {l : SrcPos} (h : P (.mk (.member e c i) t cat l)) (he : AllSub P e) :
    AllSub P (.mk (.member e c i) t cat l) :=
  allSub_node h fun _ hk => by cases hk; exact he
end

/-! ### The halves -/

section
variable (X : Ctx) (m : Mem) (lhs f : Ast.Expr) (es : Array Ast.Expr) (fty : FunType) (gen : Bool) (tyg : QualType)
  (catg : ValueCat) (lg : SrcPos) (ty : QualType) (b : BlockId) (off n : Nat) (z : Int)

/-- **The assignment to a place after the return of `z`**: the node with
the value, or the pending store (`AsgPost`). -/
inductive AsgPostL : RExpr → Prop
  | node {kl fp} : PE X m lhs kl → Reads fp →
      AsgPostL (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, .val (.int z) fp])
  | pend {fp} : AsgPostL (.pend (asgLPend b off (asgBytes n z)) (.val (.int z) fp))
end

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {u : Nat} {sym : String}
  {d : FunctionDecl} {b : FunctionBody} {fty : FunType} {bg : BlockId} {es : Array Ast.Expr} {vs : List Val}
  {lhs f : Ast.Expr} {gen : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {ty : QualType} {cat : ValueCat}
  {loc : SrcPos} {bx : BlockId} {off n : Nat} {sg : Bool} {al : Nat} {c : ExprCont} {kk : Cont} {stk : List Frame}
  {m₀ : Mem}

/-- **The assignment to a place enters the callee** (`reach_asgEnter`):
`lhs` partly evaluated in `m₀`. -/
theorem reach_asgEnterL {I W : State × List Event → Prop} {K : BlockId → Prop} (hc : NotAsm c)
    (hk : CallOK L a u sym d b fty bg es vs m₀)
    (hlv : AsgPlace ⟨L, a⟩ m₀ lhs bx off n sg al) (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f))
    (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs) (hIK : IKeep I K)
    (hI : I (.expr (.src (asgGE lhs f es fty gen tyg catg lg ty cat loc)) c kk a stk m₀, log)) :
    Reach (openLTS L E) I W (fun c' => ∃ kl fp, PE ⟨L, a⟩ m₀ lhs kl ∧ Reads fp ∧
        c' = (entryState L u d b m₀ vs (.internal (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty
          [kl, .hole fp]) c kk a :: stk), log))
      (.expr (.src (asgGE lhs f es fty gen tyg catg lg ty cat loc)) c kk a stk m₀, log) := by
  have hgood : Good ⟨L, a⟩ m₀ lhs := good_of_locVal hlv.loc
  refine reach_calls (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M k => M = m₀ ∧ AsgPre ⟨L, a⟩ M lhs f es fty gen tyg catg lg bg ty cat loc k) μa hc ?_ ?_ ?_ ?_ ?_ ?_ m₀ _
    ⟨rfl, .src⟩
  · rintro M k ⟨rfl, -⟩
    exact hIK.same rfl rfl hI
  · rintro M k ⟨rfl, h⟩ hd
    cases h <;> simp [RExpr.done] at hd
  · rintro M k ⟨rfl, h⟩ hd
    cases h with
    | src =>
      have hrd : Redexes L a M (.src (asgGE lhs f es fty gen tyg catg lg ty cat loc)) := .src (by intros; simp)
      refine ⟨preOK_none (fun _ _ _ _ _ _ _ _ hp => by cases (plug_src hp).1), hrd.plug, hrd.plugRet,
        not_exprConflict_src, ?_⟩
      intro fn args fty' gen' ty' kids y e' hp
      cases (plug_src hp).1
    | @node kl kr hpe hop =>
      have hrd : Redexes L a M (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, kr]) :=
        .op (.inl (hlv.inert_node hpe (hop.rhsV 0))) (fun k hk' => by
          simp at hk'; rcases hk' with rfl | rfl
          · exact .pe hpe
          · exact hop.redexes)
      refine ⟨preOK_of_pos hk.fn (asg_pos hpe hop hv), hrd.plug, hrd.plugRet,
        not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe.reads hop.reads), ?_⟩
      intro fn args fty' gen' ty' kids y e' hp hkd' _
      rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
      · cases he
      · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
      · obtain ⟨-, fpf, kas, hrf, hav, rfl⟩ := hop.call_pos hv hp₁ hkd'
        obtain ⟨s, hs'⟩ := hk.callee.callStep hk.fit hk.agree hk.ok hk.fn hk.pass hrf
          (.kid (i := 1) (n := .assign lhs (callGE f es fty gen tyg catg lg)) (ty := ty) (kids := [kl, _]) rfl
            (Plug.here (r' := .hole []))) hav
        exact ⟨none, s, hs'⟩
  · rintro M k ⟨rfl, h⟩ hd
    cases h with
    | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
    | @node kl kr hpe hop =>
      have hnc : ¬ ExprConflict (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, kr]) :=
        not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe.reads hop.reads)
      cases hdl : kl.done with
      | none =>
        obtain ⟨r₀, y, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hpe hdl
        exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
      | some _ =>
        rcases hop.progress hv with ⟨r₀, y, r', hp, hb, hred⟩ | ⟨fpf, kas, hrf, hav, rfl⟩
        · exact step_of_red hnc hb (.kid (i := 1) rfl hp) hred
        · obtain ⟨s, hs'⟩ := hk.callee.callStep hk.fit hk.agree hk.ok hk.fn hk.pass hrf
            (.kid (i := 1) (n := .assign lhs (callGE f es fty gen tyg catg lg)) (ty := ty) (kids := [kl, _]) rfl
              (Plug.here (r' := .hole []))) hav
          have hro := hop.rmwOpen
          simp only [RExpr.rmwOpen, heldRead, rmwOpenList, Bool.false_or] at hro
          exact ⟨s, .call hnc hs' (by simp [RExpr.rmwOpen, heldRead, rmwOpenList, hpe.rmwOpen, hro])⟩
  · rintro M k ⟨rfl, h⟩ hd r₀ y r' m' hp hin hred
    cases h with
    | src =>
      obtain ⟨rfl, rfl⟩ := plug_src hp
      cases hred with
      | unfold hk' =>
        simp [kidsOf] at hk'; subst hk'
        exact ⟨⟨rfl, .node (.src hgood) .src⟩, by simp [μa, μ, μl, esz]⟩
      | vmUnfold hk' => simp [vmKids] at hk'
    | @node kl kr hpe hop =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
      · have := red_assign_rdone (fun _ _ h => PE.not_pend (h ▸ hpe)) (hop.rhsV 0).1 hred
        simp [hop.done] at this
      · obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red hpe hp' hred
        exact ⟨⟨rfl, .node hpe' hop⟩, by simp only [μa, μl]; omega⟩
      · obtain ⟨rfl, hc', hlt⟩ := hop.step hfs hv hp' hin hred
        exact ⟨⟨rfl, .node hpe hc'⟩, by simp only [μa, μl] at hlt ⊢; omega⟩
  · rintro M k ⟨rfl, h⟩ hd l' s hcs'
    cases h with
    | src =>
      exfalso
      obtain ⟨fn, args, fty', gen', ty', kids, y, e', hp, -, -⟩ := callStep_plug hcs'
      cases (plug_src hp).1
    | @node kl kr hpe hop =>
      have hpos : ∀ fn args fty' gen' ty' kids y e', Plug (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, kr])
          (.op (.call fn args fty' gen') ty' kids) y e' → (∀ kd ∈ kids, kd.done.isSome) →
          ∃ fn' gen'' ty'' fpf kas, Reads fpf ∧ ArgVals kas vs ∧ RExpr.op (.call fn args fty' gen') ty' kids =
            .op (.call fn' es fty gen'') ty'' (.val (.ptr (.blk bg 0 .whole)) fpf :: kas) := by
        intro fn args fty' gen' ty' kids y e' hp hkd'
        rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
        · cases he
        · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
        · obtain ⟨-, fpf, kas, hrf, hav, rfl⟩ := hop.call_pos hv hp₁ hkd'
          rcases readyG_plug hav hp₁ with ⟨he, -⟩ | ⟨_, _, he⟩
          · exact ⟨_, _, _, fpf, kas, hrf, hav, he⟩
          · cases he
      obtain ⟨rfl, fn, gen', ty', fpf, kas, f', e', hrf, hav, hp, hfr, rfl⟩ := hk.callee.enter hk.fit hk.fn hpos hcs'
      refine ⟨rfl, .done (.inl ⟨kl, f', hpe, hfr, ?_⟩)⟩
      rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, rfl⟩
      · cases he
      · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
      · obtain ⟨-, fpf', kas', -, hav', rfl⟩ := hop.call_pos hv hp₁ (fun kd hkd => by
          simp at hkd; rcases hkd with rfl | hkd
          · simp [RExpr.done]
          · exact hav.done kd hkd)
        rcases readyG_plug hav' hp₁ with ⟨-, rfl⟩ | ⟨_, _, he⟩
        · rfl
        · cases he

/-- **The assignment to a place stores the value returned** (`reach_asgFinish`):
from the memory `M` of the return, in which `lhs` is the slot at `off` of
`bx`, not protected, every execution writes `z`'s bytes there, the
assignment's value `z`. -/
theorem reach_asgFinishL {I W : State × List Event → Prop} {K : BlockId → Prop} {z : Int} {M : Mem}
    (hc : NotAsm c) (hlv : AsgPlace ⟨L, a⟩ M lhs bx off n sg al) {kl : RExpr}
    {fp : Footprint} (hpe : PE ⟨L, a⟩ M lhs kl) (hfp : Reads fp) (hIK : IKeep I K) (hk : ¬ K bx)
    (hI : I (.expr (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, .val (.int z) fp]) c kk a stk M, log)) :
    Reach (openLTS L E) I W (fun c' => ∃ fp, c' = (.expr (.val (.int z) fp) c kk a stk (setMem M bx off (asgBytes n z)), log))
      (.expr (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, .val (.int z) fp]) c kk a stk M, log) := by
  have hrv : ∀ fp, Reads fp → RhsV z (.val (.int z) fp) := fun fp hf =>
    ⟨fun _ _ h => (by cases h), fun f' hf' => by simp [RExpr.done] at hf'; subst hf'; exact ⟨rfl, hf⟩⟩
  refine reach_calls (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M' k => (M' = M ∧ AsgPostL ⟨L, a⟩ M lhs f es fty gen tyg catg lg ty bx off n z k) ∨
      (M' = setMem M bx off (asgBytes n z) ∧ ∃ fp, k = .val (.int z) fp)) μa hc ?_ ?_ ?_ ?_ ?_ ?_ M _
    (.inl ⟨rfl, .node hpe hfp⟩)
  · rintro M' k (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact hIK.same rfl rfl hI
    · exact hIK _ _ log M _ rfl rfl (Kept.setMem hk _ _) hI
  · rintro M' k (⟨rfl, h⟩ | ⟨rfl, fp', rfl⟩) hd
    · cases h <;> simp [RExpr.done] at hd
    · exact .done ⟨_, rfl⟩
  · rintro M' k (⟨rfl, h⟩ | ⟨rfl, fp', rfl⟩) hd
    · cases h with
      | @node kl fp' hpe' hfp' =>
        have hrd : Redexes L a M' (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, .val (.int z) fp']) :=
          .op (.inl (hlv.inert_node hpe' (hrv fp' hfp'))) (fun k hk' => by
            simp at hk'; rcases hk' with rfl | rfl
            · exact .pe hpe'
            · exact .val)
        refine ⟨preOK_none (fun _ _ _ _ _ _ _ _ hp => asgVal_noCall hpe' hp), hrd.plug, hrd.plugRet,
          not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe'.reads hfp'), ?_⟩
        intro fn args fty' gen' ty' kids y e' hp
        rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
        · cases he
        · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe'; cases he₀
        · cases (plug_val hp₁).1
      | @pend fp' =>
        have hpi : Inert L a M' (.pend (asgLPend bx off (asgBytes n z)) (.val (.int z) fp')) := (hlv.asgL z).inert_pend
        refine ⟨preOK_none (fun _ _ _ _ _ _ _ _ hp => by cases hp with | pend hp' => cases (plug_val hp').1),
          fun r₀ y r' hp => ?_, fun r₀ y r' hp => ?_, not_exprConflict_pend, ?_⟩
        · cases hp with
          | here => exact .inl hpi
          | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact .inl inert_val
        · cases hp with
          | here => exact .inl hpi
          | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact .inl inert_val
        · intro fn args fty' gen' ty' kids y e' hp
          cases hp with
          | pend hp' => cases (plug_val hp').1
    · simp [RExpr.done] at hd
  · rintro M' k (⟨rfl, h⟩ | ⟨rfl, fp', rfl⟩) hd
    · cases h with
      | @node kl fp' hpe' hfp' =>
        have hnc : ¬ ExprConflict (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, .val (.int z) fp']) :=
          not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe'.reads hfp')
        cases hdl : kl.done with
        | none =>
          obtain ⟨r₀, y, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hpe' hdl
          exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
        | some _ =>
          obtain ⟨r', m'', hred⟩ := hlv.red_exists (ty := ty) hpe' (hrv fp' hfp') (by simp [hdl]) (by simp [RExpr.done])
            hlv.slot
          exact step_of_red hnc rfl .here hred
      | pend =>
        obtain ⟨blk, hb, hok, -⟩ := hlv.slot
        exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [asgLPend] using hb) hok.2.1)
    · simp [RExpr.done] at hd
  · rintro M' k (⟨rfl, h⟩ | ⟨rfl, fp', rfl⟩) hd r₀ y r' m' hp hin hred
    · cases h with
      | @node kl fp' hpe' hfp' =>
        rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
        · rcases hlv.red_node hpe' (hrv fp' hfp') hred with ⟨fp'', rfl, rfl⟩ | ⟨fp'', rfl, rfl⟩
          · exact ⟨.inr ⟨rfl, _, rfl⟩, by simp [μa, μ, μl]⟩
          · exact ⟨.inl ⟨rfl, .pend⟩, by simp [μa, μl]⟩
        · obtain ⟨rfl, hpe'', hlt⟩ := pe_plug_red hpe' hp' hred
          exact ⟨.inl ⟨rfl, .node hpe'' hfp'⟩, by simp only [μa, μl]; omega⟩
        · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
      | pend =>
        cases hp with
        | here =>
          obtain ⟨rfl, rfl⟩ := (hlv.asgL z).red_pend hred
          exact ⟨.inr ⟨rfl, _, rfl⟩, by simp [μa, μ]⟩
        | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
    · simp [RExpr.done] at hd
  · rintro M' k (⟨rfl, h⟩ | ⟨rfl, fp', rfl⟩) hd l' s hcs'
    · exfalso
      obtain ⟨fn, args, fty', gen', ty', kids, y, e', hp, -, -⟩ := callStep_plug hcs'
      cases h with
      | @node kl fp' hpe' hfp' =>
        rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
        · cases he
        · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe'; cases he₀
        · cases (plug_val hp₁).1
      | pend =>
        cases hp with
        | pend hp' => cases (plug_val hp').1
    · simp [RExpr.done] at hd

/-! ### The rules -/

/-- **`lhs = f(…)` for a place `lhs`, `f` with an open specification
returning integers** (module documentation): as `reach_asgCallG`, `lhs`
the slot at `off` of `bx` in the call's memory and in every memory the
callee may return in (`hlvR`), with the same values of each of its
subexpressions there (`hagR`), so that its partial evaluation before the
call is one after it (`PE.agree`); the continuation is at the return
memory with `z`'s bytes written at the slot. -/
theorem reach_asgCallGL {I W Q : State × List Event → Prop} {K : BlockId → Prop}
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hc : NotAsm c) (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk) (hk : CallOK L a u sym d b fty bg es vs m₀)
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next) (hkx : ¬ K bx)
    (hI : I (.expr (.src (asgGE lhs f es fty gen tyg catg lg ty cat loc)) c kk a stk m₀, log))
    (hpre : Pre log vs m₀) (hint : ∀ w log' M, Post log vs m₀ w log' M → ∃ z : Int, w = .int z)
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (hlv : AsgPlace ⟨L, a⟩ m₀ lhs bx off n sg al)
    (hlvR : ∀ w log' M, Post log vs m₀ w log' M → AsgPlace ⟨L, a⟩ M lhs bx off n sg al)
    (hagR : ∀ w log' M, Post log vs m₀ w log' M → AllSub (ValsAgree ⟨L, a⟩ M m₀) lhs)
    (h : ∀ (z : Int) log' M fp, Post log vs m₀ (.int z) log' M → MemOK M →
      I (.expr (.val (.int z) fp) c kk a stk (setMem M bx off (asgBytes n z)), log') →
      Reach (openLTS L E) I W Q (.expr (.val (.int z) fp) c kk a stk (setMem M bx off (asgBytes n z)), log')) :
    Reach (openLTS L E) I W Q (.expr (.src (asgGE lhs f es fty gen tyg catg lg ty cat loc)) c kk a stk m₀, log) := by
  refine (reach_asgEnterL (log := log) (ty := ty) (cat := cat) (loc := loc) (tyg := tyg) (catg := catg)
    (lg := lg) (gen := gen) hc hk hlv hfs hv hIK hI).bind ?_
  rintro _ ⟨kl, fp, hpe, hfp, rfl⟩
  refine hS log Q m₀ _ vs hstk (hIK _ _ log m₀ _ rfl rfl (Kept.pushArgs hk.fit hk.ok.fresh hK) hI) hk.ok hpre
    fun k' m₂ a' w log' hI' hfn hu hok₂ hpo => ?_
  obtain ⟨z, rfl⟩ := hint _ _ _ hpo
  refine reach_retInternal (by rw [hfn, hu]; exact hk.callee.retMem) ((ScalarVal.int z).passable _)
    (by rw [hfn]; exact hk.callee.noreturn) ⟨fp, _, .kid (i := 1) rfl .here⟩ hI' fun fp' e' hpr => ?_
  rw [plugRet_asgHole hpe hpr]
  refine (reach_asgFinishL hc (hlvR _ _ _ hpo) (hpe.agree (hagR _ _ _ hpo)) (reads_settleCall hfp) hIK hkx
    (hIK _ _ log' m₂ _ rfl rfl (Kept.freeAll m₂ _) hI')).bind ?_
  rintro _ ⟨fp'', rfl⟩
  exact h z log' _ fp'' hpo hok₂
    (hIK _ _ log' m₂ _ rfl rfl ((Kept.freeAll m₂ _).trans (Kept.setMem hkx _ _)) hI'
      ((HeapSame.freeAll _ _).trans (HeapSame.setMem _ _ _ _)).ok)

/-- **`lhs = f(…);` for a place `lhs`**, `f` with an open specification,
under its invariant `I` (`reach_asgCallGStmt`). -/
theorem reach_asgCallGLStmt {I W Q : State × List Event → Prop} {K : BlockId → Prop}
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk) (hk : CallOK L a u sym d b fty bg es vs m₀)
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next) (hkx : ¬ K bx)
    (hI : I (.stmt (.expr (asgGE lhs f es fty gen tyg catg lg ty cat loc)) kk a stk m₀, log))
    (hpre : Pre log vs m₀) (hint : ∀ w log' M, Post log vs m₀ w log' M → ∃ z : Int, w = .int z)
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (hlv : AsgPlace ⟨L, a⟩ m₀ lhs bx off n sg al)
    (hlvR : ∀ w log' M, Post log vs m₀ w log' M → AsgPlace ⟨L, a⟩ M lhs bx off n sg al)
    (hagR : ∀ w log' M, Post log vs m₀ w log' M → AllSub (ValsAgree ⟨L, a⟩ M m₀) lhs)
    (h : ∀ (z : Int) log' M, Post log vs m₀ (.int z) log' M → MemOK M →
      I (.stmt .null kk a stk (setMem M bx off (asgBytes n z)), log') →
      Reach (openLTS L E) I W Q (.stmt .null kk a stk (setMem M bx off (asgBytes n z)), log')) :
    Reach (openLTS L E) I W Q (.stmt (.expr (asgGE lhs f es fty gen tyg catg lg ty cat loc)) kk a stk m₀, log) :=
  Only.reachK only_exprS hI <| reach_asgCallGL notAsm_discard hS hstk hk hIK hK hkx (hIK.same rfl rfl hI) hpre hint
    hfs hv hlv hlvR hagR fun z log' M _ hpo hok hI' =>
      Only.reachK only_discardV hI' (h z log' M hpo hok (hIK.same rfl rfl hI'))
end

/-! ### Over the frame -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {u : Nat} {sym : String}
  {d : FunctionDecl} {b : FunctionBody} {fty : FunType} {bg : BlockId} {es : Array Ast.Expr} {vs : List Val}
  {lhs f : Ast.Expr} {gen : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {ty : QualType} {cat : ValueCat}
  {loc : SrcPos} {bx : BlockId} {off n : Nat} {sg : Bool} {al : Nat} {k : Cont} {stk : List Frame}
  {I W Q : State × List Event → Prop} {K : BlockId → Prop} {Pre : List Event → List Val → Mem → Prop}
  {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- A call keeps an unshared block below its memory's `next` unshared. -/
theorem _root_.VerifiedCC.Logic.KeepsOn.unshared {m M' : Mem} {bs : List BlockId} {cs : List PlaceCon} (hC : KeepsOn m M' bs cs)
    {b' : BlockId} (hb : b' < m.next) (hsh : ∀ blk, m.blocks b' = some blk → blk.shared = false) :
    ∀ blk, M'.blocks b' = some blk → blk.shared = false := by
  intro blk e
  by_cases hm : b' ∈ bs
  · have hs := hC.shape b' hm hb
    cases hM : m.blocks b' with
    | none => rw [hM] at hs; simp only [BlkShape] at hs; rw [hs] at e; cases e
    | some o =>
      rw [hM] at hs
      obtain ⟨-, -, h, -⟩ := hs.life e
      rw [h]; exact hsh o hM
  · rw [hC.old b' hb hm] at e; exact hsh blk e

/-- **`lhs = f(…)` over the frame, `lhs` a place in an unshared block below
the entry memory's `next`** (`reach_asgCallGL`, in any `NotAsm c`): the
callee's postcondition gives `KeepsOn M M' bs cs` (`hPK`); the
continuation gets the frame over the overlay with the written blocks
forgotten and `z`'s bytes written at the place on both sides
(`FrB.setMem_lt`). -/
theorem reach_vcg_asgCallGL (hF : FrB true L m₀ A S M) {c : ExprCont} (hc : NotAsm c)
    (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk) (hk : CallOK L A u sym d b fty bg es vs M)
    (hIK : IKeep I K) (hK : ∀ b', K b' → b' < m₀.next) (hbx : bx < m₀.next)
    (hsh : ∀ blk, M.blocks bx = some blk → blk.shared = false) (hkx : ¬ K bx)
    (hI : I (.expr (.src (asgGE lhs f es fty gen tyg catg lg ty cat loc)) c k A stk M, log))
    (hpre : Pre log vs M) (hint : ∀ w log' M', Post log vs M w log' M' → ∃ z : Int, w = .int z)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (hlv : AsgPlace ⟨L, A⟩ M lhs bx off n sg al)
    (hlvR : ∀ w log' M', Post log vs M w log' M' → AsgPlace ⟨L, A⟩ M' lhs bx off n sg al)
    (hagR : ∀ w log' M', Post log vs M w log' M' → AllSub (ValsAgree ⟨L, A⟩ M' M) lhs)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log vs M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (h : ∀ (z : Int) log' M' cs fp, Post log vs M (.int z) log' M' → KeepsOn M M' bs cs →
      FrB true L (setMem (overlay m₀ M' bs cs) bx off (asgBytes n z)) A (forget S bs)
        (setMem M' bx off (asgBytes n z)) →
      I (.expr (.val (.int z) fp) c k A stk (setMem M' bx off (asgBytes n z)), log') →
      Reach (openLTS L E) I W Q (.expr (.val (.int z) fp) c k A stk (setMem M' bx off (asgBytes n z)), log')) :
    Reach (openLTS L E) I W Q (.expr (.src (asgGE lhs f es fty gen tyg catg lg ty cat loc)) c k A stk M, log) :=
  reach_asgCallGL hc hS hstk hk hIK (fun b' hb => Nat.lt_of_lt_of_le (hK b' hb) hF.base.chain.next_le) hkx hI
    hpre hint hfs hv hlv hlvR hagR fun z log' M' fp hpo hok hI' => by
      obtain ⟨cs, hC⟩ := hPK _ log' M' hpo
      have hb' : bx < M.next := Nat.lt_of_lt_of_le hbx hF.base.chain.next_le
      exact h z log' M' cs fp hpo hC ((hF.overwrite hC hok).setMem_lt hbx (hC.unshared hb' hsh) off _) hI'

/-- **`lhs = f(…);` over the frame, `lhs` a place** (`reach_asgCallGLStmt`):
the statement form of `reach_vcg_asgCallGL`. -/
theorem reach_vcg_asgCallGLStmt (hF : FrB true L m₀ A S M)
    (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk) (hk : CallOK L A u sym d b fty bg es vs M)
    (hIK : IKeep I K) (hK : ∀ b', K b' → b' < m₀.next) (hbx : bx < m₀.next)
    (hsh : ∀ blk, M.blocks bx = some blk → blk.shared = false) (hkx : ¬ K bx)
    (hI : I (.stmt (.expr (asgGE lhs f es fty gen tyg catg lg ty cat loc)) k A stk M, log))
    (hpre : Pre log vs M) (hint : ∀ w log' M', Post log vs M w log' M' → ∃ z : Int, w = .int z)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (hlv : AsgPlace ⟨L, A⟩ M lhs bx off n sg al)
    (hlvR : ∀ w log' M', Post log vs M w log' M' → AsgPlace ⟨L, A⟩ M' lhs bx off n sg al)
    (hagR : ∀ w log' M', Post log vs M w log' M' → AllSub (ValsAgree ⟨L, A⟩ M' M) lhs)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log vs M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (h : ∀ (z : Int) log' M' cs, Post log vs M (.int z) log' M' → KeepsOn M M' bs cs →
      FrB true L (setMem (overlay m₀ M' bs cs) bx off (asgBytes n z)) A (forget S bs)
        (setMem M' bx off (asgBytes n z)) →
      I (.stmt .null k A stk (setMem M' bx off (asgBytes n z)), log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (setMem M' bx off (asgBytes n z)), log')) :
    Reach (openLTS L E) I W Q (.stmt (.expr (asgGE lhs f es fty gen tyg catg lg ty cat loc)) k A stk M, log) :=
  reach_asgCallGLStmt hS hstk hk hIK (fun b' hb => Nat.lt_of_lt_of_le (hK b' hb) hF.base.chain.next_le) hkx hI
    hpre hint hfs hv hlv hlvR hagR fun z log' M' hpo hok hI' => by
      obtain ⟨cs, hC⟩ := hPK _ log' M' hpo
      have hb' : bx < M.next := Nat.lt_of_lt_of_le hbx hF.base.chain.next_le
      exact h z log' M' cs hpo hC ((hF.overwrite hC hok).setMem_lt hbx (hC.unshared hb' hsh) off _) hI'

end

end VerifiedCC.Logic.VCG
