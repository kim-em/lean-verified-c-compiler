/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Ssa.Rel

/-!
# The steps of construction's simulation, point by point

docs/design/SSA.md, section 3.3. What a related point gives each step:
the operands of an instruction agree (`RunAt.uses`), and after it the
relation holds one instruction further (`RunAt.op_next`); a call
suspends related activations (`RunAt.susp`), and a result resumes them
(`SuspAt.resume`); a return value, a condition and an edge's arguments
evaluate alike (`RunAt.retVal`, `RunAt.cond`, `RunAt.args`), and an edge
enters related activations at the start of its target (`RunAt.enter`,
by C3 and C4); a fresh activation starts related (`start_rel`).
-/

namespace VerifiedCC.Proof.Ssa

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Ssa
open VerifiedCC.Compile (ssa)

/-- What the simulation assumes of every function it meets: its
certificate is consistent (proved by `consistent`). -/
def Good : Prop := ∀ f, ok f = true → Consistent (pre f) (cf f)


/-! ### Bounds -/

theorem mem_vars_of_body {b : Block} {i : Inst} {x : ATemp} (hi : i ∈ b.body) (hx : x ∈ i.uses ∨ x ∈ i.defs) :
    x ∈ b.vars := by
  simp only [Block.vars, List.mem_append, List.mem_flatMap]
  exact .inl (.inr ⟨i, hi, hx⟩)

theorem mem_vars_of_term {b : Block} {x : ATemp} (hx : x ∈ b.term.uses) : x ∈ b.vars := by
  simp only [Block.vars, List.mem_append]; exact .inr hx

theorem mem_vars_of_param {b : Block} {x : ATemp} (hx : x ∈ b.params) : x ∈ b.vars := by
  simp only [Block.vars, List.mem_append]; exact .inl (.inl hx)

/-- The temporaries live at a point of a block of `f`, and those the
rest of its body defines, are temporaries of `f`. -/
theorem live_vars {f : Func} {l : Label} {b : Block} {done body : List Inst} {term : Term}
    (hb : f.block l = some b) (he : b.body = done ++ body) (ht : b.term = term) :
    ∀ x ∈ liveBefore f (liveIn f) body term, x ∈ f.vars := by
  apply liveBefore_sub (liveIn_sub f)
  · intro v hv; exact block_vars_sub hb v (mem_vars_of_term (by rw [ht]; exact hv))
  · intro i hi v hv
    exact block_vars_sub hb v (mem_vars_of_body (by rw [he]; exact List.mem_append_right _ hi) (.inl hv))

theorem def_vars {f : Func} {l : Label} {b : Block} {done body : List Inst}
    (hb : f.block l = some b) (he : b.body = done ++ body) :
    ∀ i ∈ body, ∀ x ∈ i.defs, x ∈ f.vars := fun i hi x hx =>
  block_vars_sub hb x (mem_vars_of_body (by rw [he]; exact List.mem_append_right _ hi) (.inr hx))

/-! ### Instructions -/

namespace RunAt

variable {a' a : Act} {body' : List Inst} {term' : Term} {body : List Inst} {term : Term}
  {l : Label} {b : Block} {done : List Inst}

theorem bound (hG : Good) (h : RunAt a' body' term' a body term l b done) :
    ∀ x ∈ liveBefore (pre a.fn) (liveIn (pre a.fn)) body term, x.2.idx < (cf a.fn).N := fun x hx =>
  (hG a.fn h.same.ok).bound x (live_vars h.blk h.ebody h.eterm x hx)

theorem uses {i : Inst} {rest : List Inst} (h : RunAt a' body' term' a (i :: rest) term l b done) :
    ∀ x ∈ i.uses, a'.temps (rmap (uRen (cf a.fn).N (σAt a.fn l done)) x) = a.temps x := fun x hx =>
  h.temps x (mem_liveBefore_cons.mpr (.inl hx))

theorem σAt_snoc (f : Func) (l : Label) (done : List Inst) (i : Inst) :
    σAt f l (done ++ [i]) = updEnv (σAt f l done) ((cf f).baseOf l + done.length) i := by
  simp only [σAt, envAfter_append, envAfter_single]

/-- **After an instruction**, the relation holds one instruction
further, given equal values written to the two destinations. -/
theorem op_next (hG : Good) {i : Instr} {rest : List Inst} {ρ' ρs' : Temps}
    (h : RunAt a' body' term' a (.op i :: rest) term l b done)
    (hw : WRel (uRen (cf a.fn).N (updEnv (σAt a.fn l done) ((cf a.fn).baseOf l + done.length) (.op i))) i
      a'.temps ρ' a.temps ρs') :
    RunAt { a' with temps := ρ' } (rwBody (cf a.fn).N (σAt a.fn l (done ++ [Inst.op i]))
      ((cf a.fn).baseOf l + (done ++ [Inst.op i]).length) rest) term' { a with temps := ρs' } rest term l b
      (done ++ [Inst.op i]) := by
  refine ⟨⟨h.same.unit, h.same.slots, h.same.live, h.same.fn, h.same.ok, h.same.va, h.same.tmps⟩, h.blk,
    by rw [h.ebody, List.append_assoc]; rfl, h.eterm, rfl, h.cterm, ?_⟩
  intro x hx
  simp only
  rw [σAt_snoc]
  have hbx : x.2.idx < (cf a.fn).N :=
    (hG a.fn h.same.ok).bound x (live_vars (done := done ++ [Inst.op i]) h.blk (by rw [h.ebody]; simp) h.eterm x hx)
  unfold WRel at hw
  split at hw
  · next y hy =>
    obtain ⟨v, rfl, rfl⟩ := hw
    have hby : y.2.idx < (cf a.fn).N :=
      (hG a.fn h.same.ok).bound y (def_vars h.blk h.ebody _ List.mem_cons_self y (by simp [Inst.defs, hy]))
    by_cases hxy : x = y
    · subst hxy; simp only [rmap_uRen, set_eq]
    · have hnd : x ∉ (Inst.op i).defs := by simp [Inst.defs, hy, hxy]
      rw [get_updEnv_ne hnd, set_ne hxy, rmap_uRen, set_ne (verT_ne hbx hby hxy)]
      exact h.temps x (mem_liveBefore_cons.mpr (.inr ⟨hx, hnd⟩))
  · next hy =>
    obtain ⟨rfl, rfl⟩ := hw
    have hnd : x ∉ (Inst.op i).defs := by simp [Inst.defs, hy]
    rw [get_updEnv_ne hnd]
    exact h.temps x (mem_liveBefore_cons.mpr (.inr ⟨hx, hnd⟩))

/-- **After an `alloca`**, the relation holds one instruction further,
given equal values written to the two destinations and equal live
lists. -/
theorem alloca_next (hG : Good) {x : Temp .ptr} {n : Expr .size} {rest : List Inst} {v : C.Val}
    {L' L : List C.BlockId} (h : RunAt a' body' term' a (.alloca x n :: rest) term l b done) (hL : L' = L) :
    RunAt { a' with temps := a'.temps.set ⟨.ptr, renT (dRen (cf a.fn).N ((cf a.fn).baseOf l + done.length)) x⟩ v, live := L' }
      (rwBody (cf a.fn).N (σAt a.fn l (done ++ [Inst.alloca x n])) ((cf a.fn).baseOf l + (done ++ [Inst.alloca x n]).length)
        rest) term'
      { a with temps := a.temps.set ⟨.ptr, x⟩ v, live := L } rest term l b (done ++ [Inst.alloca x n]) := by
  refine ⟨⟨h.same.unit, h.same.slots, hL, h.same.fn, h.same.ok, h.same.va, h.same.tmps⟩, h.blk,
    by rw [h.ebody, List.append_assoc]; rfl, h.eterm, rfl, h.cterm, ?_⟩
  intro y hy
  simp only
  rw [σAt_snoc]
  have hby : y.2.idx < (cf a.fn).N :=
    (hG a.fn h.same.ok).bound y (live_vars (done := done ++ [Inst.alloca x n]) h.blk (by rw [h.ebody]; simp) h.eterm y hy)
  have hbx : (⟨.ptr, x⟩ : ATemp).2.idx < (cf a.fn).N :=
    (hG a.fn h.same.ok).bound _ (def_vars h.blk h.ebody _ List.mem_cons_self _ (by simp [Inst.defs]))
  have hd : (⟨.ptr, renT (dRen (cf a.fn).N ((cf a.fn).baseOf l + done.length)) x⟩ : ATemp) =
      verT (cf a.fn).N ⟨.ptr, x⟩
        ((updEnv (σAt a.fn l done) ((cf a.fn).baseOf l + done.length) (.alloca x n)).get ⟨.ptr, x⟩) := by
    simp only [renT, dRen, verT, updEnv, get_insert_self]
  rw [hd]
  by_cases hxy : y = ⟨.ptr, x⟩
  · subst hxy; simp only [set_eq]
  · have hnd : y ∉ (Inst.alloca x n).defs := by simp [Inst.defs, hxy]
    rw [get_updEnv_ne hnd, set_ne hxy, set_ne (verT_ne hby hbx hxy)]
    exact h.temps y (mem_liveBefore_cons.mpr (.inr ⟨hy, hnd⟩))

/-- **After a call returning in memory**, the relation holds one
instruction further: both destinations receive the result object's
address, and both activations add it to their result objects. -/
theorem callMem_next (hG : Good) {x : Temp .ptr} {g : Callee} {sig : Sig} {n al : Nat} {args : List AExpr}
    {rest : List Inst} (bt : C.BlockId)
    (h : RunAt a' body' term' a (.callMem x g sig n al args :: rest) term l b done) :
    RunAt (a'.withRes (renT (dRen (cf a.fn).N ((cf a.fn).baseOf l + done.length)) x) bt)
      (rwBody (cf a.fn).N (σAt a.fn l (done ++ [Inst.callMem x g sig n al args]))
        ((cf a.fn).baseOf l + (done ++ [Inst.callMem x g sig n al args]).length) rest) term'
      (a.withRes x bt) rest term l b (done ++ [Inst.callMem x g sig n al args]) := by
  refine ⟨⟨h.same.unit, h.same.slots, h.same.live, h.same.fn, h.same.ok, h.same.va,
    by simp only [Act.withRes]; rw [h.same.tmps]⟩, h.blk,
    by rw [h.ebody, List.append_assoc]; rfl, h.eterm, rfl, h.cterm, ?_⟩
  intro y hy
  simp only [Act.withRes]
  rw [σAt_snoc]
  have hby : y.2.idx < (cf a.fn).N :=
    (hG a.fn h.same.ok).bound y (live_vars (done := done ++ [Inst.callMem x g sig n al args]) h.blk
      (by rw [h.ebody]; simp) h.eterm y hy)
  have hbx : (⟨.ptr, x⟩ : ATemp).2.idx < (cf a.fn).N :=
    (hG a.fn h.same.ok).bound _ (def_vars h.blk h.ebody _ List.mem_cons_self _ (by simp [Inst.defs]))
  have hd : (⟨.ptr, renT (dRen (cf a.fn).N ((cf a.fn).baseOf l + done.length)) x⟩ : ATemp) =
      verT (cf a.fn).N ⟨.ptr, x⟩
        ((updEnv (σAt a.fn l done) ((cf a.fn).baseOf l + done.length) (.callMem x g sig n al args)).get ⟨.ptr, x⟩) := by
    simp only [renT, dRen, verT, updEnv, get_insert_self]
  rw [hd]
  by_cases hxy : y = ⟨.ptr, x⟩
  · subst hxy; simp only [set_eq]
  · have hnd : y ∉ (Inst.callMem x g sig n al args).defs := by simp [Inst.defs, hxy]
    rw [get_updEnv_ne hnd, set_ne hxy, set_ne (verT_ne hby hbx hxy)]
    exact h.temps y (mem_liveBefore_cons.mpr (.inr ⟨hy, hnd⟩))

/-- **After the end of a full expression**, the relation holds one
instruction further, both activations' result objects freed. -/
theorem endFull_next {rest : List Inst} (h : RunAt a' body' term' a (.endFull :: rest) term l b done) :
    RunAt { a' with tmps := [] } (rwBody (cf a.fn).N (σAt a.fn l (done ++ [Inst.endFull]))
      ((cf a.fn).baseOf l + (done ++ [Inst.endFull]).length) rest) term'
      { a with tmps := [] } rest term l b (done ++ [Inst.endFull]) := by
  refine ⟨⟨h.same.unit, h.same.slots, h.same.live, h.same.fn, h.same.ok, h.same.va, rfl⟩, h.blk,
    by rw [h.ebody, List.append_assoc]; rfl, h.eterm, rfl, h.cterm, ?_⟩
  intro x hx
  simp only
  rw [σAt_snoc]
  have hnd : x ∉ (Inst.endFull).defs := by simp [Inst.defs]
  rw [get_updEnv_ne hnd]
  exact h.temps x (mem_liveBefore_cons.mpr (.inr ⟨hx, hnd⟩))

/-- Running activations, as suspended ones of a call with no destination. -/
theorem toSusp (h : RunAt a' body' term' a body term l b done) :
    SuspAt a' none body' term' a none body term l b done :=
  ⟨h.same, h.blk, h.ebody, h.eterm, (fun _ e => by cases e), rfl, h.cbody, h.cterm, fun x hx _ => h.temps x hx⟩

/-- **A call suspends related activations.** -/
theorem susp {dst : Option ATemp} {g : Callee} {sig : Sig} {args : List AExpr} {rest : List Inst}
    (h : RunAt a' body' term' a (.op (.call dst g sig args) :: rest) term l b done) :
    SuspAt a' (dst.map fun x => ⟨x.1, ⟨uRen (cf a.fn).N
        (updEnv (σAt a.fn l done) ((cf a.fn).baseOf l + done.length) (.op (.call dst g sig args))) x⟩⟩)
      (rwBody (cf a.fn).N (σAt a.fn l (done ++ [Inst.op (.call dst g sig args)]))
        ((cf a.fn).baseOf l + (done ++ [Inst.op (.call dst g sig args)]).length) rest) term'
      a dst rest term l b (done ++ [Inst.op (.call dst g sig args)]) := by
  refine ⟨h.same, h.blk, by rw [h.ebody]; simp, h.eterm, ?_, ?_, rfl, h.cterm, ?_⟩
  · intro x hx
    exact block_vars_sub h.blk x (mem_vars_of_body (i := .op (.call dst g sig args)) (by rw [h.ebody]; simp)
      (.inr (by simp [Inst.defs, instrDef, hx])))
  · rw [σAt_snoc]; rfl
  · intro x hx hd
    have hnd : x ∉ (Inst.op (.call dst g sig args)).defs := by
      simp only [Inst.defs, instrDef]; cases dst <;> simp_all [eq_comm]
    rw [σAt_snoc, get_updEnv_ne hnd]
    exact h.temps x (mem_liveBefore_cons.mpr (.inr ⟨hx, hnd⟩))

end RunAt

/-- **A result resumes suspended activations**, written to both
destinations. -/
theorem SuspAt.resume (hG : Good) {a' a : Act} {dst' dst : Option ATemp} {body' body : List Inst}
    {term' term : Term} {l : Label} {b : Block} {done : List Inst}
    (h : SuspAt a' dst' body' term' a dst body term l b done) (v : C.Val) :
    RunAt (a'.setDst dst' v) body' term' (a.setDst dst v) body term l b done := by
  have hs : ∀ (a : Act) (d : Option ATemp), (a.setDst d v).fn = a.fn ∧ (a.setDst d v).unit = a.unit ∧
      (a.setDst d v).slots = a.slots ∧ (a.setDst d v).live = a.live ∧ (a.setDst d v).va = a.va ∧
      (a.setDst d v).tmps = a.tmps := by
    intro a d; cases d <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨f1, u1, s1, l1, v1, t1⟩ := hs a' dst'
  obtain ⟨f2, u2, s2, l2, v2, t2⟩ := hs a dst
  refine ⟨⟨by rw [u1, u2, h.same.unit], by rw [s1, s2, h.same.slots], by rw [l1, l2, h.same.live],
    by rw [f1, f2, h.same.fn], by rw [f2]; exact h.same.ok, by rw [v1, v2, h.same.va], by rw [t1, t2, h.same.tmps]⟩,
    f2 ▸ h.blk, h.ebody, h.eterm,
    by rw [f2]; exact h.cbody, by rw [f2]; exact h.cterm, ?_⟩
  intro x hx
  rw [f2] at hx ⊢
  have hbx : x.2.idx < (cf a.fn).N :=
    (hG a.fn h.same.ok).bound x (live_vars h.blk h.ebody h.eterm x hx)
  cases dst with
  | none =>
    rw [h.edst]
    exact h.temps x hx (by simp)
  | some y =>
    rw [h.edst]
    simp only [Option.map_some, Act.setDst]
    by_cases hxy : x = y
    · subst hxy; rw [set_eq, set_eq]
    · have hby : y.2.idx < (cf a.fn).N := (hG a.fn h.same.ok).bound y (h.dvar y rfl)
      rw [set_ne (verT_ne hbx hby hxy), set_ne hxy]
      exact h.temps x hx (by simpa [eq_comm] using hxy)

/-! ### Terminators -/

theorem okFunc {f : Func} (h : ok f = true) : FuncOk f := by
  simp only [ok, Bool.and_eq_true] at h
  exact (checkFunc_iff f).mp h.1.1

theorem lookup_append_cases {bs cs : List (Label × Block)} {l : Label} {b : Block}
    (h : (bs ++ cs).lookup l = some b) : bs.lookup l = some b ∨ (bs.lookup l = none ∧ cs.lookup l = some b) := by
  cases hb : bs.lookup l with
  | some b' => rw [lookup_append_some hb] at h; exact .inl h
  | none => rw [lookup_append_none hb] at h; exact .inr ⟨rfl, h⟩

/-- Every edge of `pre f` goes to a block of `f`. -/
theorem pre_edge {f : Func} (hok : ok f = true) {l : Label} {b : Block} (hb : (pre f).block l = some b)
    {e : Edge} (he : e ∈ b.term.edges) : ∃ cb, f.block e.target = some cb := by
  have hf := okFunc hok
  have old : f.block l = some b → ∃ cb, f.block e.target = some cb := fun h => by
    obtain ⟨cb, h1, _⟩ := hf.edges l b (Func.block_mem h) e he
    exact ⟨cb, h1⟩
  unfold pre at hb
  split at hb
  · rcases lookup_append_cases hb with h | ⟨_, h⟩
    · exact old h
    · simp only [List.lookup_cons, List.lookup_nil] at h
      split at h
      · cases h
        simp only [Term.edges, List.mem_singleton] at he
        subst he
        obtain ⟨eb, h1, _⟩ := hf.entry
        exact ⟨eb, h1⟩
      · cases h
  · exact old hb

theorem Same.ctx {gs gs' : List Cfg.Unit} {a' a : Act} (hr : resolve gs' = resolve gs) (h : Same a' a) :
    a'.ctx gs' = a.ctx gs := by
  simp [Act.ctx, hr, h.unit, h.slots, h.va]

namespace RunAt

/-- An operand of the next instruction, renamed, has the original's value. -/
theorem eval_inst {gs gs' : List Cfg.Unit} (hr : resolve gs' = resolve gs) {a' a : Act} {body' : List Inst} {term' : Term}
    {term : Term} {l : Label} {b : Block} {done : List Inst} {i : Inst} {rest : List Inst}
    (h : RunAt a' body' term' a (i :: rest) term l b done) {t : Sty} {e : Expr t}
    (he : ∀ y ∈ exprVars e, y ∈ i.uses) :
    instrSem.eval (a'.ctx gs') a'.temps (renE (uRen (cf a.fn).N (σAt a.fn l done)) e) =
      instrSem.eval (a.ctx gs) a.temps e := by
  rw [h.same.ctx hr]; exact eval_ren fun y hy => h.uses y (he y hy)

variable {gs gs' : List Cfg.Unit} {a' a : Act} {term' term : Term} {l : Label} {b : Block} {done : List Inst}

theorem done_eq (h : RunAt a' [] term' a [] term l b done) : done = b.body := by
  rw [h.ebody, List.append_nil]

theorem term_uses (h : RunAt a' [] term' a [] term l b done) :
    ∀ x ∈ term.uses, a'.temps (rmap (uRen (cf a.fn).N (σAt a.fn l b.body)) x) = a.temps x := fun x hx => by
  have := h.temps x (by rw [liveBefore_nil]; exact mem_liveOut.mpr (.inl hx))
  rw [h.done_eq] at this; exact this

theorem retVal_eq (hr : resolve gs' = resolve gs) {r : Option AExpr} {f : List SlotId} (h : RunAt a' [] term' a [] (.ret r f) l b done) :
    retVal instrSem gs' a' (r.map (renA (uRen (cf a.fn).N (σAt a.fn l b.body)))) =
      retVal instrSem gs a r := by
  cases r with
  | none => rfl
  | some e =>
    simp only [retVal, Option.map_some, instrSem, renA, h.same.ctx hr]
    exact eval_ren fun x hx => h.term_uses x (by simp [Term.uses, hx])

theorem cond_eq (hr : resolve gs' = resolve gs) {w : Bits} {s : Bool} {c : Expr (.int w s)} {t f : Edge}
    (h : RunAt a' [] term' a [] (.branch c t f) l b done) :
    instrSem.eval (a'.ctx gs') a'.temps (renE (uRen (cf a.fn).N (σAt a.fn l b.body)) c) =
      instrSem.eval (a.ctx gs) a.temps c := by
  simp only [instrSem, h.same.ctx hr]
  exact eval_ren fun x hx => h.term_uses x (by simp [Term.uses, hx])

theorem edge_uses {e : Edge} (he : e ∈ term.edges) {x : ATemp} (hx : x ∈ e.uses) : x ∈ term.uses := by
  cases term with
  | jump e' => simp only [Term.edges, List.mem_singleton] at he; subst he; exact hx
  | branch c t f =>
    simp only [Term.edges, List.mem_cons, List.not_mem_nil, or_false] at he
    simp only [Term.uses, List.mem_append]
    rcases he with rfl | rfl
    · exact .inl (.inr hx)
    · exact .inr hx
  | ret _ => simp [Term.edges] at he
  | trap => simp [Term.edges] at he

/-- The values a new parameter receives. -/
abbrev phiVals (a' : Act) (N : Nat) (phi : List ATemp) (σ : Env) : List C.Val :=
  phi.map fun x => a'.temps (verT N x (σ.get x))

theorem evalList_phi (X : Ctx) (ρ : Temps) (N : Nat) (σ : Env) :
    ∀ phi : List ATemp, evalList instrSem X ρ (phi.map fun x => ⟨x.1, .temp ⟨ver N x (σ.get x)⟩⟩) =
      some (phi.map fun x => ρ (verT N x (σ.get x)))
  | [] => rfl
  | x :: phi => by
    have := evalList_phi X ρ N σ phi
    simp only [evalList, List.map_cons, List.mapM_cons] at this ⊢
    rw [this]; rfl

theorem args_eq (hr : resolve gs' = resolve gs) {e : Edge} (h : RunAt a' [] term' a [] term l b done) (he : e ∈ term.edges) :
    evalList instrSem (a'.ctx gs') a'.temps (rwEdge (cf a.fn).N (cf a.fn).phiOf (σAt a.fn l b.body) e).args =
      (evalList instrSem (a.ctx gs) a.temps e.args).map
        (· ++ phiVals a' (cf a.fn).N ((cf a.fn).phiOf e.target) (σAt a.fn l b.body)) := by
  have h1 : evalList instrSem (a'.ctx gs') a'.temps (e.args.map (renA (uRen (cf a.fn).N (σAt a.fn l b.body)))) =
      evalList instrSem (a.ctx gs) a.temps e.args := by
    rw [h.same.ctx hr]
    exact evalList_ren fun x hx => h.term_uses x (edge_uses he hx)
  have h2 := evalList_phi (a'.ctx gs') a'.temps (cf a.fn).N (σAt a.fn l b.body) ((cf a.fn).phiOf e.target)
  simp only [rwEdge, evalList, List.mapM_append] at h1 h2 ⊢
  rw [h1, h2]
  cases List.mapM (fun e => instrSem.eval (a.ctx gs) a.temps e.snd) e.args <;> rfl

end RunAt

/-! ### Entering a block -/

theorem exists_mem_zip {α β : Type} {x : α} : ∀ {P : List α} {vs : List β}, x ∈ P → P.length = vs.length →
    ∃ v, (x, v) ∈ P.zip vs
  | [], _, h, _ => by cases h
  | y :: P, [], _, hl => by simp at hl
  | y :: P, v :: vs, h, hl => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨v, by simp⟩
    · obtain ⟨w, hw⟩ := exists_mem_zip h (by simpa using hl)
      exact ⟨w, List.mem_cons_of_mem _ hw⟩

theorem zip_self_map {α β : Type} (g : α → β) : ∀ l : List α, l.zip (l.map g) = l.map fun x => (x, g x)
  | [] => rfl
  | x :: l => by simp [zip_self_map g l]

theorem nodup_map_on {α β : Type} {g : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) → l.Nodup → (l.map g).Nodup
  | [], _, _ => List.nodup_nil
  | x :: l, hi, hn => by
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on (fun a ha b hb => hi a (List.mem_cons_of_mem _ ha) b
      (List.mem_cons_of_mem _ hb)) hn.2⟩
    obtain ⟨y, hy, hgy⟩ := List.mem_map.mp hm
    have := hi x List.mem_cons_self y (List.mem_cons_of_mem _ hy) hgy.symm
    subst this; exact hn.1 hy

theorem RunAt.enter (hG : Good) {a' a : Act} {term' term : Term} {l : Label} {b : Block}
    {done : List Inst} (h : RunAt a' [] term' a [] term l b done) {e : Edge} (he : e ∈ term.edges) {cb : Block}
    (hcb : (pre a.fn).block e.target = some cb) {vs : List C.Val} (hlen : cb.params.length = vs.length) :
    RunAt (a'.enter (rwBlock (cf a.fn) e.target cb)
        (vs ++ RunAt.phiVals a' (cf a.fn).N ((cf a.fn).phiOf e.target) (σAt a.fn l b.body)))
      (rwBlock (cf a.fn) e.target cb).body (rwBlock (cf a.fn) e.target cb).term
      (a.enter cb vs) cb.body cb.term e.target cb [] := by
  have hc := hG a.fn h.same.ok
  refine ⟨⟨h.same.unit, h.same.slots, h.same.live, h.same.fn, h.same.ok, h.same.va, h.same.tmps⟩, hcb, rfl, rfl, rfl, rfl, ?_⟩
  intro x hx
  simp only [Act.enter]
  have hxin := liveIn_fix hcb x hx
  have hbx : x.2.idx < (cf a.fn).N := hc.bound x (liveIn_sub _ _ x hxin)
  -- the parameters, original and new
  let g : ATemp → ATemp := fun y => verT (cf a.fn).N y (((cf a.fn).env e.target).get y)
  let hv : ATemp → C.Val := fun y => a'.temps (verT (cf a.fn).N y ((σAt a.fn l b.body).get y))
  have hPb : ∀ y ∈ cb.params ++ (cf a.fn).phiOf e.target, y.2.idx < (cf a.fn).N := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hc.bound y (block_vars_sub hcb y (mem_vars_of_param hy))
    · exact hc.phiBound _ y hy
  have hginj : ∀ y ∈ cb.params ++ (cf a.fn).phiOf e.target, g x = g y → x = y := fun y hy e =>
    (verT_inj hbx (hPb y hy) e).1
  have hnd := hc.nodup _ _ hcb
  have hkeys : (((cb.params ++ (cf a.fn).phiOf e.target).map g).zip
      (vs ++ RunAt.phiVals a' (cf a.fn).N ((cf a.fn).phiOf e.target) (σAt a.fn l b.body))).map (·.1) =
      (cb.params ++ (cf a.fn).phiOf e.target).map g := by
    apply List.map_fst_zip; simp [hlen]
  have hknd : ((cb.params ++ (cf a.fn).phiOf e.target).map g).Nodup := by
    refine nodup_map_on ?_ hnd
    intro y hy z hz hyz
    exact (verT_inj (hPb y hy) (hPb z hz) hyz).1
  have hpairs : ((cb.params ++ (cf a.fn).phiOf e.target).map g).zip
      (vs ++ RunAt.phiVals a' (cf a.fn).N ((cf a.fn).phiOf e.target) (σAt a.fn l b.body)) =
      (cb.params.zip vs).map (fun p => (g p.1, p.2)) ++ ((cf a.fn).phiOf e.target).map fun y => (g y, hv y) := by
    rw [List.map_append, List.zip_append (by simp [hlen])]
    congr 1
    · rw [List.zip_map_left]; rfl
    · rw [List.zip_map_left, zip_self_map]; simp [hv, Function.comp_def]
  have hskeys : (cb.params.zip vs).map (·.1) = cb.params := List.map_fst_zip (by omega)
  have hsnd : (cb.params.zip vs |>.map (·.1)).Nodup := by rw [hskeys]; exact (List.nodup_append.mp hnd).1
  -- the end of the source block
  have hend : ∀ y ∈ liveIn (pre a.fn) e.target, y ∉ cb.params →
      a'.temps (verT (cf a.fn).N y ((σAt a.fn l b.body).get y)) = a.temps y := by
    intro y hy hyp
    have := h.temps y (by
      rw [liveBefore_nil]
      refine mem_liveOut.mpr (.inr (List.mem_flatMap.mpr ⟨e, he, List.mem_filter.mpr ⟨hy, ?_⟩⟩))
      simp [Func.paramsOf_def, hcb, hyp])
    rw [h.done_eq] at this; exact this
  change a'.temps.setAll (((cb.params ++ (cf a.fn).phiOf e.target).map g).zip _) (g x) = _
  rw [hpairs]
  by_cases hxp : x ∈ cb.params
  · obtain ⟨v, hv'⟩ := exists_mem_zip hxp hlen
    rw [setAll_mem hsnd hv', setAll_mem (by rw [← hpairs, hkeys]; exact hknd)
      (List.mem_append_left _ (List.mem_map.mpr ⟨(x, v), hv', rfl⟩))]
  · rw [setAll_not_mem (ρ := a.temps) (ps := cb.params.zip vs) (by rw [hskeys]; exact hxp)]
    by_cases hxf : x ∈ (cf a.fn).phiOf e.target
    · rw [setAll_mem (by rw [← hpairs, hkeys]; exact hknd)
        (List.mem_append_right _ (List.mem_map.mpr ⟨x, hxf, rfl⟩))]
      exact hend x hxin hxp
    · rw [setAll_not_mem]
      · have hk := hc.edge l b h.blk e (h.eterm ▸ he) cb hcb x hxin hxp hxf
        show a'.temps (verT _ x _) = _
        rw [hk]; exact hend x hxin hxp
      · rw [← hpairs, hkeys]
        intro hm
        obtain ⟨y, hy, hgy⟩ := List.mem_map.mp hm
        have := hginj y hy hgy.symm
        subst this
        rcases List.mem_append.mp hy with h1 | h1
        · exact hxp h1
        · exact hxf h1

/-! ### Fresh activations -/

/-- Version 0 of a temporary is the temporary itself. -/
@[simp] theorem verT_zero (N : Nat) (x : ATemp) : verT N x 0 = x := by
  obtain ⟨t, ⟨i⟩⟩ := x; simp [verT, ver]

/-- At the entry block, with equal temporaries on both sides (the
premise; at a real activation both are `Temps.start` of the arguments,
every temporary indeterminate but the temp entry parameter): the entry
reads every temporary at version 0 (`Consistent.eenv`). -/
theorem entry_run (hG : Good) {fn : Func} {eb : Block} (hok : ok fn = true) (heb : fn.block fn.entry = some eb)
    (hpe : (pre fn).entry = fn.entry) {a' a : Act} (hs : Same a' a) (hfn : a.fn = fn) (ht : a'.temps = a.temps) :
    RunAt a' (rwBlock (cf fn) fn.entry eb).body (rwBlock (cf fn) fn.entry eb).term a eb.body eb.term fn.entry eb [] := by
  subst hfn
  refine ⟨hs, pre_block heb, rfl, rfl, rfl, rfl, fun x _ => ?_⟩
  obtain ⟨eb₀, h₀, hp₀⟩ := (okFunc hok).entry
  rw [heb] at h₀; cases h₀
  have hpb : (pre a.fn).block (pre a.fn).entry = some eb := by rw [hpe]; exact pre_block heb
  have h0 := (hG a.fn hok).eenv eb hpb x (by rw [hp₀]; exact List.not_mem_nil)
  rw [hpe] at h0
  show a'.temps (verT _ x (((cf a.fn).env a.fn.entry).get x)) = _
  rw [h0, verT_zero, ht]

theorem start_rel (hG : Good) {fn : Func} (hok : ok fn = true) {eb : Block} (heb : fn.block fn.entry = some eb) {eb' : Block}
    (heb' : (func fn).block (func fn).entry = some eb') {a' a : Act} (hs : Same a' a) (hfn : a.fn = fn)
    (ht : a'.temps = a.temps) :
    RunRel a' eb'.body eb'.term a eb.body eb.term ∨ StartAt a' eb'.body eb'.term a eb.body eb.term := by
  rw [func_entry hok, func_block hok] at heb'
  rcases pre_entry heb with he | ⟨hne, hpb, _⟩
  · rw [he, pre_block heb] at heb'
    cases heb'
    exact .inl ⟨_, _, _, entry_run hG hok heb he hs hfn ht⟩
  · rw [hpb] at heb'
    cases heb'
    subst hfn
    exact .inr ⟨hs, ht, hne, hpb, ⟨eb, heb, rfl, rfl⟩, rfl, rfl⟩

namespace StartAt

variable {gs' : List Cfg.Unit} {E : C.EnvSpec} {log : List C.Event} {a' a : Act} {body' : List Inst} {term' : Term}
  {body : List Inst} {term : Term}

theorem term_eq (h : StartAt a' body' term' a body term) :
    term' = .jump (rwEdge (cf a.fn).N (cf a.fn).phiOf ((cf a.fn).env (pre a.fn).entry) ⟨a.fn.entry, []⟩) := by
  rw [h.cterm]; rfl

theorem entry_block (h : StartAt a' body' term' a body term) :
    ∃ eb, a.fn.block a.fn.entry = some eb ∧ eb.body = body ∧ eb.term = term ∧
      a'.fn.block a.fn.entry = some (rwBlock (cf a.fn) a.fn.entry eb) ∧ eb.params = [] := by
  obtain ⟨eb, heb, h1, h2⟩ := h.src
  obtain ⟨eb₀, h3, h4⟩ := (okFunc h.same.ok).entry
  rw [heb] at h3; cases h3
  exact ⟨eb, heb, h1, h2, by rw [h.same.fn, func_block h.same.ok, pre_block heb]; rfl, h4⟩

theorem args_eval :
    evalList instrSem (a'.ctx gs') a'.temps
      (rwEdge (cf a.fn).N (cf a.fn).phiOf ((cf a.fn).env (pre a.fn).entry) ⟨a.fn.entry, []⟩).args =
      some (RunAt.phiVals a' (cf a.fn).N ((cf a.fn).phiOf a.fn.entry) ((cf a.fn).env (pre a.fn).entry)) := by
  simp only [rwEdge, List.map_nil, List.nil_append]
  exact RunAt.evalList_phi _ _ _ _ _

/-- The output at the added entry block's jump and the input at its entry
are related at the added block (`RunAt`): the added block reads every
temporary at version 0 (`Consistent.eenv`). -/
theorem runAt (hG : Good) (h : StartAt a' body' term' a body term) :
    RunAt a' [] (rwBlock (cf a.fn) (pre a.fn).entry (entryBlock a.fn)).term a [] (entryBlock a.fn).term
      (pre a.fn).entry (entryBlock a.fn) [] := by
  refine ⟨h.same, h.pblk, rfl, rfl, rfl, rfl, fun x _ => ?_⟩
  have h0 := (hG a.fn h.same.ok).eenv _ h.pblk x (by simp [entryBlock])
  show a'.temps (verT _ x (((cf a.fn).env (pre a.fn).entry).get x)) = _
  rw [h0, verT_zero, h.temps]

/-- **The added entry's jump**: the output's one step from a fresh
activation, matched by no step of the input. -/
theorem step (hG : Good) {stk' : List Frame} {m : C.Mem} {l : Option C.Event} {t' : State}
    (h : StartAt a' body' term' a body term)
    (hs : Step instrSem gs' E log (.run body' term' a' stk' m) l t') :
    l = none ∧ ∃ a'' body'' term'', t' = .run body'' term'' a'' stk' m ∧ RunRel a'' body'' term'' a body term := by
  obtain ⟨eb, heb, hb, ht, heb', hp⟩ := h.entry_block
  rw [h.cbody, h.term_eq] at hs
  cases hs with
  | jump hT =>
    obtain ⟨hblk, vs, hvs, _, rfl⟩ := hT
    change a'.fn.block a.fn.entry = _ at hblk
    rw [heb'] at hblk; cases hblk
    rw [args_eval] at hvs; cases hvs
    refine ⟨rfl, _, _, _, rfl, a.fn.entry, eb, [], ?_⟩
    rw [← hb, ← ht]
    have he := (h.runAt hG).enter hG (e := ⟨a.fn.entry, []⟩) (by simp [entryBlock, Term.edges])
      (pre_block heb) (vs := []) (by simp [hp])
    have ha : a.enter eb [] = a := by simp [Act.enter, hp, Temps.setAll]
    rw [ha] at he
    exact he
  | edgeUB hn => rw [args_eval] at hn; cases hn

theorem progress {stk' : List Frame} {m : C.Mem} (h : StartAt a' body' term' a body term) :
    ∃ t', Step instrSem gs' E log (.run body' term' a' stk' m) none t' := by
  obtain ⟨eb, _, _, _, heb', hp⟩ := h.entry_block
  rw [h.cbody, h.term_eq]
  exact ⟨_, .jump ⟨heb', _, args_eval, by simp [rwBlock, hp], rfl⟩⟩

end StartAt

end VerifiedCC.Proof.Ssa
