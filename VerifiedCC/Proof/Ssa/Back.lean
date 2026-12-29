/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Ssa.Ident

/-!
# Every step of the constructed units is matched

docs/design/SSA.md, section 3.3. `step_back`: a step of the constructed
units from related states is a step of the originals with the same
label to related states, or, at an added entry, its jump, which the
originals match by no step (the index decreases). Also here: inversions
of the rewriting (`RunAt.op_inv` and the like) and edges in both
directions (`RunAt.take_back`, `RunAt.take_fwd`).
-/

namespace VerifiedCC.Proof.Ssa

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Ssa
open VerifiedCC.Compile (ssa)

variable {En : Nat → Func → Bool} {gs gs' : List Cfg.Unit} {E : C.EnvSpec} {log : List C.Event}

namespace RunAt

variable {a' a : Act} {body' : List Inst} {term' : Term} {body : List Inst} {term : Term} {l : Label} {b : Block}
  {done : List Inst}

/-! ### Inversions -/

theorem op_inv {i' : Instr} {rest' : List Inst} (h : RunAt a' (.op i' :: rest') term' a body term l b done) :
    ∃ i rest, body = .op i :: rest ∧
      i' = renI (uRen (cf a.fn).N (σAt a.fn l done))
        (uRen (cf a.fn).N (updEnv (σAt a.fn l done) ((cf a.fn).baseOf l + done.length) (.op i))) i ∧
      rest' = rwBody (cf a.fn).N (σAt a.fn l (done ++ [Inst.op i])) ((cf a.fn).baseOf l + (done ++ [Inst.op i]).length)
        rest := by
  have hc := h.cbody
  cases body with
  | nil => cases hc
  | cons j rest =>
    cases j with
    | op i =>
      simp only [rwBody, rwInst, List.cons.injEq, Inst.op.injEq] at hc
      refine ⟨i, rest, rfl, hc.1.trans (dRen_eq _ _ _ i), ?_⟩
      rw [hc.2, RunAt.σAt_snoc]; simp [Nat.add_assoc]
    | alloc _ => cases hc
    | free _ => cases hc
    | dynAlloc => cases hc
    | alloca => cases hc
    | callMem _ _ _ _ _ _ | endFull => cases hc

theorem alloc_inv {ss : List SlotId} {rest' : List Inst} (h : RunAt a' (.alloc ss :: rest') term' a body term l b done) :
    ∃ rest, body = .alloc ss :: rest ∧
      rest' = rwBody (cf a.fn).N (σAt a.fn l (done ++ [Inst.alloc ss]))
        ((cf a.fn).baseOf l + (done ++ [Inst.alloc ss]).length) rest := by
  have hc := h.cbody
  cases body with
  | nil => cases hc
  | cons j rest =>
    cases j with
    | op i => cases hc
    | alloc _ =>
      simp only [rwBody, rwInst, List.cons.injEq, Inst.alloc.injEq] at hc
      obtain ⟨rfl, hc⟩ := hc
      refine ⟨rest, rfl, ?_⟩
      rw [hc, RunAt.σAt_snoc]; simp [Nat.add_assoc]
    | free _ => cases hc
    | dynAlloc => cases hc
    | alloca => cases hc
    | callMem _ _ _ _ _ _ | endFull => cases hc

theorem free_inv {ss : List SlotId} {rest' : List Inst} (h : RunAt a' (.free ss :: rest') term' a body term l b done) :
    ∃ rest, body = .free ss :: rest ∧
      rest' = rwBody (cf a.fn).N (σAt a.fn l (done ++ [Inst.free ss]))
        ((cf a.fn).baseOf l + (done ++ [Inst.free ss]).length) rest := by
  have hc := h.cbody
  cases body with
  | nil => cases hc
  | cons j rest =>
    cases j with
    | op i => cases hc
    | alloc _ => cases hc
    | free _ =>
      simp only [rwBody, rwInst, List.cons.injEq, Inst.free.injEq] at hc
      obtain ⟨rfl, hc⟩ := hc
      refine ⟨rest, rfl, ?_⟩
      rw [hc, RunAt.σAt_snoc]; simp [Nat.add_assoc]
    | dynAlloc => cases hc
    | alloca => cases hc
    | callMem _ _ _ _ _ _ | endFull => cases hc

theorem dynAlloc_inv {s : SlotId} {n' : Expr .size} {dims' : List (Expr .size)} {rest' : List Inst}
    (h : RunAt a' (.dynAlloc s n' dims' :: rest') term' a body term l b done) :
    ∃ n dims rest, body = .dynAlloc s n dims :: rest ∧ n' = renE (uRen (cf a.fn).N (σAt a.fn l done)) n ∧
      dims' = dims.map (renE (uRen (cf a.fn).N (σAt a.fn l done))) ∧
      rest' = rwBody (cf a.fn).N (σAt a.fn l (done ++ [Inst.dynAlloc s n dims]))
        ((cf a.fn).baseOf l + (done ++ [Inst.dynAlloc s n dims]).length) rest := by
  have hc := h.cbody
  cases body with
  | nil => cases hc
  | cons j rest =>
    cases j with
    | dynAlloc s₀ n dims =>
      simp only [rwBody, rwInst, List.cons.injEq, Inst.dynAlloc.injEq] at hc
      obtain ⟨⟨rfl, rfl, rfl⟩, hc⟩ := hc
      refine ⟨n, dims, rest, rfl, rfl, rfl, ?_⟩
      rw [hc, RunAt.σAt_snoc]; simp [Nat.add_assoc]
    | op _ | alloc _ | free _ | alloca | callMem _ _ _ _ _ _ | endFull => cases hc

theorem alloca_inv {x' : Temp .ptr} {n' : Expr .size} {rest' : List Inst}
    (h : RunAt a' (.alloca x' n' :: rest') term' a body term l b done) :
    ∃ x n rest, body = .alloca x n :: rest ∧ x' = renT (dRen (cf a.fn).N ((cf a.fn).baseOf l + done.length)) x ∧
      n' = renE (uRen (cf a.fn).N (σAt a.fn l done)) n ∧
      rest' = rwBody (cf a.fn).N (σAt a.fn l (done ++ [Inst.alloca x n]))
        ((cf a.fn).baseOf l + (done ++ [Inst.alloca x n]).length) rest := by
  have hc := h.cbody
  cases body with
  | nil => cases hc
  | cons j rest =>
    cases j with
    | alloca x n =>
      simp only [rwBody, rwInst, List.cons.injEq, Inst.alloca.injEq] at hc
      obtain ⟨⟨rfl, rfl⟩, hc⟩ := hc
      refine ⟨x, n, rest, rfl, rfl, rfl, ?_⟩
      rw [hc, RunAt.σAt_snoc]; simp [Nat.add_assoc]
    | op _ | alloc _ | free _ | dynAlloc | callMem _ _ _ _ _ _ | endFull => cases hc

theorem callMem_inv {x' : Temp .ptr} {g' : Callee} {sig : Sig} {n al : Nat} {args' : List AExpr}
    {rest' : List Inst} (h : RunAt a' (.callMem x' g' sig n al args' :: rest') term' a body term l b done) :
    ∃ x g args rest, body = .callMem x g sig n al args :: rest ∧
      x' = renT (dRen (cf a.fn).N ((cf a.fn).baseOf l + done.length)) x ∧
      g' = renCallee (uRen (cf a.fn).N (σAt a.fn l done)) g ∧
      args' = args.map (renA (uRen (cf a.fn).N (σAt a.fn l done))) ∧
      rest' = rwBody (cf a.fn).N (σAt a.fn l (done ++ [Inst.callMem x g sig n al args]))
        ((cf a.fn).baseOf l + (done ++ [Inst.callMem x g sig n al args]).length) rest := by
  have hc := h.cbody
  cases body with
  | nil => cases hc
  | cons j rest =>
    cases j with
    | callMem x g sig₀ n₀ al₀ args =>
      simp only [rwBody, rwInst, List.cons.injEq, Inst.callMem.injEq] at hc
      obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hc⟩ := hc
      refine ⟨x, g, args, rest, rfl, rfl, rfl, rfl, ?_⟩
      rw [hc, RunAt.σAt_snoc]; simp [Nat.add_assoc]
    | op _ | alloc _ | free _ | dynAlloc | alloca | endFull => cases hc

theorem endFull_inv {rest' : List Inst} (h : RunAt a' (.endFull :: rest') term' a body term l b done) :
    ∃ rest, body = .endFull :: rest ∧
      rest' = rwBody (cf a.fn).N (σAt a.fn l (done ++ [Inst.endFull]))
        ((cf a.fn).baseOf l + (done ++ [Inst.endFull]).length) rest := by
  have hc := h.cbody
  cases body with
  | nil => cases hc
  | cons j rest =>
    cases j with
    | endFull =>
      simp only [rwBody, rwInst, List.cons.injEq, true_and] at hc
      refine ⟨rest, rfl, ?_⟩
      rw [hc, RunAt.σAt_snoc]; simp [Nat.add_assoc]
    | op _ | alloc _ | free _ | dynAlloc | alloca | callMem _ _ _ _ _ _ => cases hc

theorem nil_inv (h : RunAt a' [] term' a body term l b done) : body = [] := by
  have hc := h.cbody
  cases body with
  | nil => rfl
  | cons j rest => cases hc

theorem jump_inv {e' : Edge} (h : RunAt a' body' (.jump e') a body term l b done) :
    ∃ e, term = .jump e ∧ e' = rwEdge (cf a.fn).N (cf a.fn).phiOf (σAt a.fn l b.body) e := by
  have hc := h.cterm
  cases term with
  | jump e => cases hc; exact ⟨e, rfl, rfl⟩
  | branch => cases hc
  | ret => cases hc
  | trap => cases hc

theorem branch_inv {w : Bits} {s : Bool} {c' : Expr (.int w s)} {t' f' : Edge}
    (h : RunAt a' body' (.branch c' t' f') a body term l b done) :
    ∃ (c : Expr (.int w s)) (t f : Edge), term = .branch c t f ∧ c' = renE (uRen (cf a.fn).N (σAt a.fn l b.body)) c ∧
      t' = rwEdge (cf a.fn).N (cf a.fn).phiOf (σAt a.fn l b.body) t ∧
      f' = rwEdge (cf a.fn).N (cf a.fn).phiOf (σAt a.fn l b.body) f := by
  have hc := h.cterm
  cases term with
  | jump e => cases hc
  | branch c t f => cases hc; exact ⟨c, t, f, rfl, rfl, rfl, rfl⟩
  | ret => cases hc
  | trap => cases hc

theorem ret_inv {r' : Option AExpr} {f' : List SlotId} (h : RunAt a' body' (.ret r' f') a body term l b done) :
    ∃ r, term = .ret r f' ∧ r' = r.map (renA (uRen (cf a.fn).N (σAt a.fn l b.body))) := by
  have hc := h.cterm
  cases term with
  | jump e => cases hc
  | branch => cases hc
  | ret r f => cases hc; exact ⟨r, rfl, rfl⟩
  | trap => cases hc

theorem trap_inv (h : RunAt a' body' Term.trap a body term l b done) : term = .trap := by
  have hc := h.cterm
  cases term with
  | trap => rfl
  | _ => cases hc

/-! ### Slot instructions -/

/-- After an instruction that defines nothing, with the same slot state on
both sides. -/
theorem skip {i : Inst} {rest : List Inst} (hi : i.defs = []) (h : RunAt a' body' term' a (i :: rest) term l b done)
    {a₁' a₁ : Act} (hs : Same a₁' a₁) (hfn : a₁.fn = a.fn) (ht' : a₁'.temps = a'.temps) (ht : a₁.temps = a.temps) :
    RunAt a₁'
      (rwBody (cf a.fn).N (σAt a.fn l (done ++ [i])) ((cf a.fn).baseOf l + (done ++ [i]).length) rest) term'
      a₁ rest term l b (done ++ [i]) := by
  rw [← hfn]
  refine ⟨hs, hfn ▸ h.blk, by rw [h.ebody]; simp, h.eterm, rfl, hfn ▸ h.cterm, ?_⟩
  intro x hx
  have hnd : x ∉ i.defs := by simp [hi]
  rw [ht', ht, RunAt.σAt_snoc, get_updEnv_ne hnd]
  rw [hfn] at hx ⊢
  exact h.temps x (mem_liveBefore_cons.mpr (.inr ⟨hx, hnd⟩))

theorem instances_eq (h : RunAt a' body' term' a body term l b done) (ss : List SlotId) :
    a'.instances ss = a.instances ss := by
  simp [Act.instances, h.same.slots, h.same.live]

theorem retFrees_eq (h : RunAt a' body' term' a body term l b done) (ss : List SlotId) :
    a'.retFrees ss = a.retFrees ss := by
  simp only [Act.retFrees, h.instances_eq, h.same.live]

theorem retAll_eq (h : RunAt a' body' term' a body term l b done) (ss : List SlotId) :
    a'.retAll ss = a.retAll ss := by
  simp only [Act.retAll, h.retFrees_eq, h.same.tmps]

/-! ### Edges -/

theorem take_back (hr : resolve gs' = resolve gs) (hG : Good) (h : RunAt a' [] term' a [] term l b done) {e : Edge} (he : e ∈ term.edges)
    {blk' : Block} {a₁' : Act}
    (hT : Take instrSem gs' a' (rwEdge (cf a.fn).N (cf a.fn).phiOf (σAt a.fn l b.body) e) blk' a₁') :
    ∃ blk a₁, Take instrSem gs a e blk a₁ ∧ RunRel a₁' blk'.body blk'.term a₁ blk.body blk.term := by
  obtain ⟨hblk, vs', hvs, hlen, rfl⟩ := hT
  change a'.fn.block e.target = some blk' at hblk
  rw [h.same.fn, func_block h.same.ok] at hblk
  cases hcb : (pre a.fn).block e.target with
  | none => rw [hcb] at hblk; cases hblk
  | some cb =>
    rw [hcb] at hblk; cases hblk
    obtain ⟨cb₀, hcb₀⟩ := pre_edge h.same.ok h.blk (h.eterm ▸ he)
    have := pre_block hcb₀
    rw [hcb] at this; cases this
    rw [h.args_eq hr he] at hvs
    cases hv : evalList instrSem (a.ctx gs) a.temps e.args with
    | none => rw [hv] at hvs; cases hvs
    | some vs =>
      rw [hv] at hvs; cases hvs
      have hl : cb.params.length = vs.length := by
        simp only [rwBlock, List.length_map, List.length_append, RunAt.phiVals, cf] at hlen ⊢; omega
      exact ⟨cb, _, ⟨hcb₀, vs, hv, hl, rfl⟩, _, _, _, h.enter hG he hcb hl⟩

theorem take_fwd (hr : resolve gs' = resolve gs) (h : RunAt a' [] term' a [] term l b done) {e : Edge} (he : e ∈ term.edges)
    {blk : Block} {a₁ : Act} (hT : Take instrSem gs a e blk a₁) :
    ∃ blk' a₁', Take instrSem gs' a' (rwEdge (cf a.fn).N (cf a.fn).phiOf (σAt a.fn l b.body) e) blk' a₁' := by
  obtain ⟨hblk, vs, hvs, hlen, rfl⟩ := hT
  refine ⟨rwBlock (cf a.fn) e.target blk, _, ?_,
    vs ++ RunAt.phiVals a' (cf a.fn).N ((cf a.fn).phiOf e.target) (σAt a.fn l b.body), ?_, ?_, rfl⟩
  · change a'.fn.block e.target = _
    rw [h.same.fn, func_block h.same.ok, pre_block hblk]; rfl
  · rw [h.args_eq hr he, hvs]; rfl
  · simp [rwBlock, RunAt.phiVals, hlen]

theorem args_none (hr : resolve gs' = resolve gs) (h : RunAt a' [] term' a [] term l b done) {e : Edge} (he : e ∈ term.edges) :
    evalList instrSem (a'.ctx gs') a'.temps
      (rwEdge (cf a.fn).N (cf a.fn).phiOf (σAt a.fn l b.body) e).args = none ↔
      evalList instrSem (a.ctx gs) a.temps e.args = none := by
  rw [h.args_eq hr he]
  cases evalList instrSem (a.ctx gs) a.temps e.args <;> simp

end RunAt

theorem renI_call_inv {u d : ATemp → Nat} {i : Instr} {dst' : Option ATemp} {g' : Callee} {sig : Sig}
    {args' : List AExpr} (h : renI u d i = .call dst' g' sig args') :
    ∃ dst g args, i = .call dst g sig args ∧ dst' = dst.map (fun x => ⟨x.1, ⟨d x⟩⟩) ∧ g' = renCallee u g ∧
      args' = args.map (renA u) := by
  cases i <;> simp only [renI, reduceCtorEq] at h
  case call dst g sig₀ args =>
    simp only [Instr.call.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    subst h3
    exact ⟨dst, g, args, rfl, h1.symm, h2.symm, h4.symm⟩

theorem rwEdge_ite (N : Nat) (phi : Label → List ATemp) (σ : Env) (bb : Bool) (t f : Edge) :
    (if bb = true then rwEdge N phi σ t else rwEdge N phi σ f) = rwEdge N phi σ (if bb = true then t else f) := by
  cases bb <;> rfl

theorem ite_mem_edges {w : Bits} {s : Bool} (c : Expr (.int w s)) (bb : Bool) (t f : Edge) :
    (if bb = true then t else f) ∈ (Term.branch c t f).edges := by
  cases bb <;> simp [Term.edges]

/-! ### The simulation's steps -/

/-- **Every step of the constructed units is matched** by a step of the
originals with the same label, or is an added entry's jump. -/
theorem step_back (hK : Mix En gs gs') (hG : Good) (hall : AllOk En gs) {k : Nat} {t s : State} {lb : Option C.Event} {t' : State}
    (hr : SR k t s) (ht : Step instrSem gs' E log t lb t') :
    (∃ s' j, Step instrSem gs E log s lb s' ∧ SR j t' s') ∨ (k = 1 ∧ lb = none ∧ SR 0 t' s) := by
  cases hr with
  | run hrr hs =>
    obtain ⟨l, b, done, h⟩ := hrr
    cases ht with
    | op hcall hvol hx =>
      obtain ⟨i, rest, rfl, rfl, rfl⟩ := h.op_inv
      change InstrStep _ _ _ _ _ _ at hx
      rw [h.same.ctx hK.resolve] at hx
      obtain ⟨ρs', hs', hw⟩ := step_ren h.uses hx
      exact .inl ⟨_, 0, .op (by rwa [isCall_renI] at hcall) (by rwa [isVol_renI] at hvol) hs', .run ⟨_, _, _, h.op_next hG hw⟩ hs⟩
    | opUB hcall hvol hno hna =>
      obtain ⟨i, rest, rfl, rfl, rfl⟩ := h.op_inv
      refine .inl ⟨_, 0, .opUB (by rwa [isCall_renI] at hcall) (by rwa [isVol_renI] at hvol) ?_ ?_, .wrong⟩
      · rintro ⟨ρs', m', hx⟩
        exact hno ⟨_, m', by change InstrStep _ _ _ _ _ _; rw [h.same.ctx hK.resolve]; exact (step_ren' h.uses hx).choose_spec.1⟩
      · rintro ⟨ev, ρs', m', -, hx⟩
        exact hna ⟨ev, _, m', (avstep_ren' h.uses hx).choose_spec.1.atomVolEv, by
          change AtomVolInstrStep _ _ _ _ _ _ _; rw [h.same.ctx hK.resolve]; exact (avstep_ren' h.uses hx).choose_spec.1⟩
    | vaArgPlacedUB hva hrm hno =>
      obtain ⟨i, rest, rfl, rfl, rfl⟩ := h.op_inv
      refine .inl ⟨_, 0, .vaArgPlacedUB (by rwa [isVaArg_renI] at hva) hrm ?_, .wrong⟩
      rintro ⟨ρs', m', hx⟩
      exact hno ⟨_, m', by change InstrStep _ _ _ _ _ _; rw [h.same.ctx hK.resolve]; exact (step_ren' h.uses hx).choose_spec.1⟩
    | vol hvol _ hx =>
      obtain ⟨i, rest, rfl, rfl, rfl⟩ := h.op_inv
      change VolInstrStep _ _ _ _ _ _ _ at hx
      rw [h.same.ctx hK.resolve] at hx
      obtain ⟨ρs', hs', hw⟩ := vstep_ren h.uses hx
      exact .inl ⟨_, 0, .vol (by rwa [isVol_renI] at hvol) hs'.volEv hs', .run ⟨_, _, _, h.op_next hG hw⟩ (recordEv_rel hs _)⟩
    | atomVol hat _ hx =>
      obtain ⟨i, rest, rfl, rfl, rfl⟩ := h.op_inv
      change AtomVolInstrStep _ _ _ _ _ _ _ at hx
      rw [h.same.ctx hK.resolve] at hx
      obtain ⟨ρs', hs', hw⟩ := avstep_ren h.uses hx
      exact .inl ⟨_, 0, .atomVol hs'.isAtomic hs'.atomVolEv hs', .run ⟨_, _, _, h.op_next hG hw⟩ (recordEv_rel hs _)⟩
    | volUB hvol hno =>
      obtain ⟨i, rest, rfl, rfl, rfl⟩ := h.op_inv
      refine .inl ⟨_, 0, .volUB (by rwa [isVol_renI] at hvol) ?_, .wrong⟩
      rintro ⟨ev, ρs', m', -, hx⟩
      exact hno ⟨ev, _, m', (vstep_ren' h.uses hx).choose_spec.1.volEv, by
        change VolInstrStep _ _ _ _ _ _ _; rw [h.same.ctx hK.resolve]; exact (vstep_ren' h.uses hx).choose_spec.1⟩
    | call hc =>
      obtain ⟨i, rest, rfl, hi, rfl⟩ := h.op_inv
      obtain ⟨dst, g, args, rfl, rfl, rfl, rfl⟩ := renI_call_inv hi.symm
      obtain ⟨s', hcs, j, hj⟩ := callStep_back hK hG hall hs h hc
      exact .inl ⟨_, j, .call hcs, hj⟩
    | callUB hno =>
      obtain ⟨i, rest, rfl, hi, rfl⟩ := h.op_inv
      obtain ⟨dst, g, args, rfl, rfl, rfl, rfl⟩ := renI_call_inv hi.symm
      refine .inl ⟨_, 0, .callUB ?_, .wrong⟩
      rintro ⟨lb', s, hcs⟩
      exact hno ⟨_, _, (callStep_fwd hK hall h hcs _ _).choose_spec⟩
    | callMem hc =>
      obtain ⟨x, g, args, rest, rfl, rfl, rfl, rfl, rfl⟩ := h.callMem_inv
      obtain ⟨s', hcs, j, hj⟩ := callMemStep_back hK hG hall hs h hc
      exact .inl ⟨_, j, .callMem hcs, hj⟩
    | callMemUB hno =>
      obtain ⟨x, g, args, rest, rfl, rfl, rfl, rfl, rfl⟩ := h.callMem_inv
      refine .inl ⟨_, 0, .callMemUB ?_, .wrong⟩
      rintro ⟨lb', s, hcs⟩
      exact hno ⟨_, _, (callMemStep_fwd hK hall h hcs _ _).choose_spec⟩
    | endFull =>
      obtain ⟨rest, rfl, rfl⟩ := h.endFull_inv
      refine .inl ⟨_, 0, .endFull, ?_⟩
      rw [h.same.tmps]
      exact .run ⟨_, _, _, h.endFull_next⟩ hs
    | alloc ha =>
      obtain ⟨rest, rfl, rfl⟩ := h.alloc_inv
      rw [h.same.fn, h.same.slots, h.same.unit] at ha
      have ha' := allocSlots_congr (func_slotDecl _) ha
      refine .inl ⟨_, 0, .alloc ha', .run ⟨_, _, _, h.skip rfl ?_ rfl rfl rfl⟩ hs⟩
      exact ⟨h.same.unit, rfl, by simp only; rw [h.same.live], h.same.fn, h.same.ok, h.same.va, h.same.tmps⟩
    | allocUB hsome hno =>
      obtain ⟨rest, rfl, rfl⟩ := h.alloc_inv
      refine .inl ⟨_, 0, .allocUB (fun s hs' => by have := hsome s hs'; rwa [h.same.fn] at this) ?_, .wrong⟩
      rintro ⟨σ, m', bs, ha⟩
      exact hno ⟨σ, m', bs, by rw [h.same.fn, h.same.slots, h.same.unit]; exact allocSlots_congr (func_slotDecl _).symm ha⟩
    | free =>
      obtain ⟨rest, rfl, rfl⟩ := h.free_inv
      refine .inl ⟨_, 0, .free, ?_⟩
      rw [h.instances_eq]
      refine .run ⟨_, _, _, h.skip rfl ?_ rfl rfl rfl⟩ hs
      exact ⟨h.same.unit, h.same.slots, by simp only; rw [h.same.live], h.same.fn, h.same.ok, h.same.va, h.same.tmps⟩
    | dynAlloc h1 h2 h3 h4 h5 =>
      obtain ⟨n, dims, rest, rfl, rfl, rfl, rfl⟩ := h.dynAlloc_inv
      rw [h.eval_inst hK.resolve (fun y hy => List.mem_append_left _ hy)] at h1
      rw [evalDims_map (fun e he => h.eval_inst hK.resolve (fun y hy => List.mem_append_right _
        (List.mem_flatMap.2 ⟨e, he, hy⟩)))] at h3
      rw [h.same.fn] at h2
      have hT := h.same.tables
      rw [hT, h.same.unit] at h5 ⊢
      rw [hT] at h4
      refine .inl ⟨_, 0, .dynAlloc h1 h2 h3 h4 h5, .run ⟨_, _, _, h.skip rfl ?_ rfl rfl rfl⟩ hs⟩
      exact ⟨rfl, by simp only; rw [h.same.slots], by simp only; rw [h.same.live], h.same.fn, h.same.ok, h.same.va, h.same.tmps⟩
    | dynAllocUB h1 h2 =>
      obtain ⟨n, dims, rest, rfl, rfl, rfl, rfl⟩ := h.dynAlloc_inv
      rw [h.same.fn] at h1
      refine .inl ⟨_, 0, .dynAllocUB h1 ?_, .wrong⟩
      rintro ⟨sz, ds, t, he, hd, ht, hpl⟩
      have hT := h.same.tables
      refine h2 ⟨sz, ds, t, ?_, ?_, by rw [hT]; exact ht, by rw [hT, h.same.unit]; exact hpl⟩
      · rw [h.eval_inst hK.resolve (fun y hy => List.mem_append_left _ hy)]; exact he
      · rw [evalDims_map (fun e he => h.eval_inst hK.resolve (fun y hy => List.mem_append_right _
          (List.mem_flatMap.2 ⟨e, he, hy⟩)))]; exact hd
    | alloca h1 h2 =>
      obtain ⟨x, n, rest, rfl, rfl, rfl, rfl⟩ := h.alloca_inv
      rw [h.eval_inst hK.resolve (fun y hy => hy)] at h1
      exact .inl ⟨_, 0, .alloca h1 h2, .run ⟨_, _, _, h.alloca_next hG (by rw [h.same.live])⟩ hs⟩
    | allocaUB h1 =>
      obtain ⟨x, n, rest, rfl, rfl, rfl, rfl⟩ := h.alloca_inv
      refine .inl ⟨_, 0, .allocaUB ?_, .wrong⟩
      rintro ⟨sz, he, hpl⟩
      exact h1 ⟨sz, by rw [h.eval_inst hK.resolve (fun y hy => hy)]; exact he, hpl⟩
    | jump hT =>
      have := h.nil_inv; subst this
      obtain ⟨e, rfl, rfl⟩ := h.jump_inv
      obtain ⟨blk, a₁, hT', hr'⟩ := h.take_back hK.resolve hG (by simp [Term.edges]) hT
      exact .inl ⟨_, 0, .jump hT', .run hr' hs⟩
    | branch hc htr hT =>
      have := h.nil_inv; subst this
      obtain ⟨c, t, f, rfl, rfl, rfl, rfl⟩ := h.branch_inv
      rw [h.cond_eq hK.resolve] at hc
      rw [rwEdge_ite] at hT
      obtain ⟨blk, a₁, hT', hr'⟩ := h.take_back hK.resolve hG (ite_mem_edges _ _ _ _) hT
      exact .inl ⟨_, 0, .branch hc htr hT', .run hr' hs⟩
    | branchUB hno =>
      have := h.nil_inv; subst this
      obtain ⟨c, t, f, rfl, rfl, rfl, rfl⟩ := h.branch_inv
      exact .inl ⟨_, 0, .branchUB (fun v hv => hno v (by rw [h.cond_eq hK.resolve]; exact hv)), .wrong⟩
    | edgeUB hn =>
      have := h.nil_inv; subst this
      obtain ⟨e, rfl, rfl⟩ := h.jump_inv
      exact .inl ⟨_, 0, .edgeUB ((h.args_none hK.resolve (by simp [Term.edges])).mp hn), .wrong⟩
    | branchEdgeUB hc htr hn =>
      have := h.nil_inv; subst this
      obtain ⟨c, t, f, rfl, rfl, rfl, rfl⟩ := h.branch_inv
      rw [h.cond_eq hK.resolve] at hc
      rw [rwEdge_ite] at hn
      exact .inl ⟨_, 0, .branchEdgeUB hc htr ((h.args_none hK.resolve (ite_mem_edges _ _ _ _)).mp hn), .wrong⟩
    | retInternal hv hind =>
      have := h.nil_inv; subst this
      obtain ⟨r, rfl, rfl⟩ := h.ret_inv
      cases hs with
      | cons hf hs' =>
        cases hf with
        | internal hsu =>
          obtain ⟨_, _, _, hsu⟩ := hsu
          rw [h.retVal_eq hK.resolve] at hv
          refine .inl ⟨_, 0, .retInternal hv hind, ?_⟩
          rw [h.retAll_eq]
          exact .run ⟨_, _, _, hsu.resume hG _⟩ hs'
        | internalId =>
          rw [h.retVal_eq hK.resolve] at hv
          refine .inl ⟨_, 0, .retInternal hv hind, ?_⟩
          rw [h.retAll_eq]
          exact .runId hs'
    | retIndetUB hv hind =>
      have := h.nil_inv; subst this
      obtain ⟨r, rfl, rfl⟩ := h.ret_inv
      cases hs with
      | cons hf hs' =>
        cases hf with
        | internal _ | internalId =>
          rw [h.retVal_eq hK.resolve] at hv
          exact .inl ⟨_, 0, .retIndetUB hv hind, .wrong⟩
    | retOut hni hv hab hex hrs hsn =>
      have := h.nil_inv; subst this
      obtain ⟨r, rfl, rfl⟩ := h.ret_inv
      rw [h.retVal_eq hK.resolve] at hv
      rw [h.same.fn] at hab
      rw [h.retAll_eq] at hex
      exact .inl ⟨_, 0, .retOut ((notInternal_rel hs).mp hni) hv hab hex hrs hsn, .wait (recordEv_rel hs _)⟩
    | retOutRefused hni hv hab hex hno =>
      have := h.nil_inv; subst this
      obtain ⟨r, rfl, rfl⟩ := h.ret_inv
      rw [h.retVal_eq hK.resolve] at hv
      rw [h.same.fn] at hab hno
      rw [h.retAll_eq] at hex hno
      exact .inl ⟨_, 0, .retOutRefused ((notInternal_rel hs).mp hni) hv hab hex hno, .refused⟩
    | retOutUB hni hv hno =>
      have := h.nil_inv; subst this
      obtain ⟨r, rfl, rfl⟩ := h.ret_inv
      rw [h.retVal_eq hK.resolve] at hv
      exact .inl ⟨_, 0, .retOutUB ((notInternal_rel hs).mp hni) hv
        (fun ⟨m₁, x, hab⟩ => hno ⟨m₁, x, by rw [h.same.fn]; exact hab⟩), .wrong⟩
    | retUB hv =>
      have := h.nil_inv; subst this
      obtain ⟨r, rfl, rfl⟩ := h.ret_inv
      rw [h.retVal_eq hK.resolve] at hv
      exact .inl ⟨_, 0, .retUB hv, .wrong⟩
    | trap =>
      have := h.nil_inv; subst this
      have := h.trap_inv; subst this
      exact .inl ⟨_, 0, .trap, .trapped⟩
  | start hst hs =>
    obtain ⟨rfl, _, _, _, rfl, hrr⟩ := hst.step hG ht
    exact .inr ⟨rfl, rfl, .run hrr hs⟩
  | runId hs => exact .inl (step_backId hK hG hall hs ht)
  | wait hs =>
    cases ht with
    | extRet hops hof hbr =>
      cases hs with
      | cons hf hs' =>
        cases hf with
        | pending hsu =>
          obtain ⟨_, _, _, hsu⟩ := hsu
          exact .inl ⟨_, 0, .extRet hops hof hbr, .run ⟨_, _, _, hsu.resume hG _⟩ hs'⟩
        | pendingId => exact .inl ⟨_, 0, .extRet hops hof hbr, .runId hs'⟩
    | @callIn _ _ _ _ _ _ _ u _ _ _ _ _ _ _ _ hc ht hops hof hbp heb' hbr =>
      obtain ⟨fn, ht', rfl⟩ := (callInTarget_mix hK).mp ht
      rw [contractOK_rel hs] at hc
      cases hE : En u fn with
      | false =>
        simp only [hE, swF_false] at hof hbp heb' ⊢
        exact .inl ⟨_, 0, .callIn hc ht' hops hof hbp heb' hbr, .runId (recordEv_rel hs _)⟩
      | true =>
        simp only [hE, swF_true] at hof hbp heb' ⊢
        have hok : ok fn = true := by
          obtain ⟨_, _, _, _, _, _, _, _, hfi, -⟩ := ht'
          exact hall _ _ _ hfi hE
        obtain ⟨eb, heb⟩ := entry_of_ok hok
        obtain ⟨j, hj⟩ := sr_start hG hok heb heb' _ _ _ _ (recordEv_rel hs _) _
        exact .inl ⟨_, j, .callIn hc ht' hops hof (bindParams_congr (func_slotDecl fn) hbp) heb hbr, hj⟩
    | @callInUB _ _ _ _ _ _ _ u _ _ _ _ hc ht hops hof hno hbr =>
      obtain ⟨fn, ht', rfl⟩ := (callInTarget_mix hK).mp ht
      rw [contractOK_rel hs] at hc
      cases hE : En u fn with
      | false =>
        simp only [hE, swF_false] at hof hno
        exact .inl ⟨_, 0, .callInUB hc ht' hops hof hno hbr, .wrong⟩
      | true =>
        simp only [hE, swF_true] at hof hno
        exact .inl ⟨_, 0, .callInUB hc ht' hops hof
          (fun ⟨σ, m₃, bs, hb⟩ => hno ⟨σ, m₃, bs, bindParams_congr (func_slotDecl fn).symm hb⟩) hbr, .wrong⟩
    | exit hc hops => exact .inl ⟨_, 0, .exit ((contractOK_rel hs _).mp hc) hops, .halted⟩
    | abort hc hops => exact .inl ⟨_, 0, .abort ((contractOK_rel hs _).mp hc) hops, .halted⟩
    | envIdle =>
      cases hs with
      | cons hf hs' =>
        cases hf with
        | pending hsu => exact .inl ⟨_, 0, .envIdle, .wait (.cons (.pending hsu) hs')⟩
        | pendingId => exact .inl ⟨_, 0, .envIdle, .wait (.cons .pendingId hs')⟩
    | envStep hops =>
      cases hs with
      | cons hf hs' =>
        cases hf with
        | pending hsu => exact .inl ⟨_, 0, .envStep hops, .wait (.cons (.pending hsu) hs')⟩
        | pendingId => exact .inl ⟨_, 0, .envStep hops, .wait (.cons .pendingId hs')⟩
    | envBad hv => exact .inl ⟨_, 0, .envBad ((envViolation_rel hK hs _ _).mp hv), .envWrong⟩
  | wrong => cases ht
  | envWrong => cases ht
  | halted => cases ht
  | trapped => cases ht
  | refused => cases ht

end VerifiedCC.Proof.Ssa
