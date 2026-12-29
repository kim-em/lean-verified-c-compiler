/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapAssign
import TrackerTheorems.VCG.CallNest

/-!
# A call whose arguments read through the heap pointer cells

`f(e₁, …, eₙ)` with each `eᵢ` of the heap fragment (`HFrag`), its value
read in the view `hview M E` of the memory `M` the call starts in: a
load through a slot holding a pointer of a cell of `E`, possibly an
unresolved ambiguity (canonio's `putbyte((unsigned long)((unsigned)lab[i] >> (8 * k)))`).
The real run of the arguments may commit classes of `E` to their upper
blocks, and `HInv M E` bounds what it changes; each
argument is related to its view twin (`RRel`), so an argument whose view
value is an integer has that value in the real run too (`VRel.int`).

* `FnG.name`: a designator that is a function's name has the same forms
  in every memory.
* `CGH`: the call as it is evaluated, its arguments related to the view's.
* `CallRun.heap`: the call's run (`CallRun`, VCG/CallNest.lean) with
  `Rel := HInv M E`, for integer arguments. The engine (`reach_nestG`,
  `reach_callRunG`, `OpReach.nest`) takes it as it takes `CallRun.pure`.
* `CallOK.setChoice`: `CallOK`, for integer arguments, carries over to
  every memory `M'` with `HInv M E M'`.
* Over the frame: `reach_vcg_nestGH`, `OpReach.vcg_nestH`, whose frame
  moves with the choices (`FrB.heapInv`).

## Limits

The arguments' view values are integers (`hint`): a pointer argument's
real value is the view's only up to `LeafRel`, and which representation
it has (the ambiguity, or the upper block) depends on the order of the
argument's commits, so it is no fixed `vs`. The designator is a
function's name (`FnName`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### A function's name, in any memory -/

/-- The designator is the decay of a function's name. -/
def FnName (f : Ast.Expr) : Prop :=
  ∃ r t lv cst fe rp pT cat l, f = .mk (.conv .functionDecay (.mk (.var r) t .lvalue lv) cst fe rp) pT cat l

section
variable {X : Ctx} {m m' : Mem}

theorem PE.var_mem {r : VarRef} {t : QualType} {lv : SrcPos} {k : RExpr} (h : PE X m (.mk (.var r) t .lvalue lv) k) :
    PE X m' (.mk (.var r) t .lvalue lv) k := by
  cases h with
  | src hg =>
    refine .src ?_
    rcases hg with hg | hg | hg | hg | hg | hg
    · exact .inl (by simp [pureVal] at hg)
    · exact .inr (.inl hg)
    · exact .inr (.inr (.inl (by simp [ptrVal] at hg)))
    · obtain ⟨_, _, _, _, he, _⟩ := hg; cases he
    · obtain ⟨_, _, _, _, _, he, _⟩ := hg; cases he
    · obtain ⟨_, _, _, he, _⟩ := hg; cases he
  | val hv => simp [pureVal] at hv
  | loc hb => exact .loc hb
  | ptr hv => simp [ptrVal] at hv

/-- **A function's name designates the same block in every memory**, with
the same forms. -/
theorem FnG.name {bg : BlockId} {f : Ast.Expr} {k : RExpr} (hn : FnName f) (h : FnG X m bg f k) :
    FnG X m' bg f k := by
  obtain ⟨r, t, lv, cst, fe, rp, pT, cat, l, rfl⟩ := hn
  cases h with
  | dsrc hv hl hs => exact .dsrc hv (by simpa [locVal] using hl) hs.var_mem
  | dop hv hl hk => exact .dop hv (by simpa [locVal] using hl) hk.var_mem
  | val hf => exact .val hf
  | ptr hpv hk =>
    have e : ptrVal X m' (.mk (.conv .functionDecay (.mk (.var r) t .lvalue lv) cst fe rp) pT cat l) =
        ptrVal X m (.mk (.conv .functionDecay (.mk (.var r) t .lvalue lv) cst fe rp) pT cat l) := by
      simp [ptrVal]
    refine .ptr (e ▸ hpv) ?_
    cases hk with
    | src hg =>
      refine .src ?_
      rcases hg with hg | hg | hg | hg | hg | hg
      · exact .inl (by simp [pureVal, intConvKind] at hg)
      · obtain ⟨_, _, _, he, _⟩ := hg; cases he
      · exact .inr (.inr (.inl (e ▸ hg)))
      · obtain ⟨_, _, _, _, he, _⟩ := hg; cases he
      · obtain ⟨_, _, _, _, _, he, _⟩ := hg; cases he
      · obtain ⟨_, _, _, he, _⟩ := hg; cases he
    | val hv => simp [pureVal, intConvKind] at hv
    | ptr hv hf => exact .ptr (e ▸ hv) hf
    | conv hk => simp [intConvKind] at hk
end

/-! ### Related trees: the measure and the open read-modify-writes -/

section
variable {E : List HCell}

mutual
theorem RRel.μ_eq : ∀ {r r' : RExpr}, RRel E r r' → μ r = μ r'
  | _, _, .src _ => rfl
  | _, _, .val _ => rfl
  | _, _, .ptr _ => rfl
  | _, _, .loc _ => rfl
  | _, _, .op (n := n) _ h => by cases n <;> simp only [μ, RRels.μl_eq h]

theorem RRels.μl_eq : ∀ {ks ks' : List RExpr}, RRels E ks ks' → μl ks = μl ks'
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [μl, RRel.μ_eq h, RRels.μl_eq hs]
end

theorem heldRead_hnode {n : ExprNode} {ty : QualType} (hn : HNode n ty) (ks : List RExpr) : heldRead n ks = false := by
  obtain ⟨_, _, hf⟩ := hn
  cases hf <;> (unfold heldRead; split <;> simp [compoundLhs])

mutual
theorem RRel.rmwOpen : ∀ {r r' : RExpr}, RRel E r r' → r.rmwOpen = false
  | _, _, .src _ => rfl
  | _, _, .val _ => rfl
  | _, _, .ptr _ => rfl
  | _, _, .loc _ => rfl
  | _, _, .op hn h => by simp only [RExpr.rmwOpen, heldRead_hnode hn, RRels.rmwOpen h, Bool.or_false]

theorem RRels.rmwOpen : ∀ {ks ks' : List RExpr}, RRels E ks ks' → rmwOpenList ks = false
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [rmwOpenList, RRel.rmwOpen h, RRels.rmwOpen hs, Bool.or_false]
end

/-- The source arguments, related to themselves. -/
theorem RRels.src : ∀ {es : List Ast.Expr}, (∀ e ∈ es, HFrag e) → RRels E (es.map .src) (es.map .src)
  | [], _ => .nil
  | e :: es, h => .cons (.src (h e (by simp))) (RRels.src fun e' he' => h e' (by simp [he']))

end

/-! ### The call as it is evaluated -/

section
variable (L : Linked) (a : Act) (M : Mem) (E : List HCell) (f : Ast.Expr) (es : Array Ast.Expr) (fty : FunType)
  (gen : Bool) (ty : QualType) (cat : ValueCat) (l : SrcPos) (bg : BlockId)

/-- **The call `f(e₁, …, eₙ)` as it is evaluated in a real memory `M'` of
the run from `M`**, its arguments related to their view twins, partly
evaluated in the view `hview M E`. -/
inductive CGH : Mem → RExpr → Prop
  | src {M'} : HInv M E M' → CGH M' (.src (callGE f es fty gen ty cat l))
  | op {M' kf kas kasv} : HInv M E M' → FnG ⟨L, a⟩ M bg f kf → RRels E kas kasv →
      PEs ⟨L, a⟩ (hview M E) es.toList kasv → CGH M' (.op (.call f es fty gen) ty (kf :: kas))
end

section
variable {L : Linked} {a : Act} {M M' : Mem} {E : List HCell} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType}
  {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {bg : BlockId} {vs : List Val}

theorem CGH.hInv {k : RExpr} (h : CGH L a M E f es fty gen ty cat l bg M' k) : HInv M E M' := by
  cases h with
  | src h => exact h
  | op h => exact h

/-- Arguments related to view twins of integer value, all done, are those
values. Not all done, one has a step. -/
theorem RRels.progress (hE : HCells M E) (hI : HInv M E M') {es : List Ast.Expr} {kas kasv : List RExpr}
    {vs : List Val} (hrs : RRels E kas kasv) (hes : PEs ⟨L, a⟩ (hview M E) es kasv)
    (hv : argVals ⟨L, a⟩ (hview M E) es = some vs) (hint : ∀ v ∈ vs, ∃ z : Int, v = .int z) :
    (∃ (i : Nat) (k r₀ x k' : RExpr) (M'' : Mem), kas[i]? = some k ∧ k.done = none ∧ Plug k r₀ x k' ∧
      r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ M' x M'') ∨ ArgVals kas vs := by
  induction hes generalizing kas vs with
  | nil => cases hrs; simp [argVals] at hv; subst hv; exact .inr .nil
  | @cons e es kv ksv he hes ih =>
    cases hrs with
    | @cons k _ ks _ hr hrs =>
    simp only [argVals] at hv
    split at hv
    · rename_i v vs' hev hes'
      cases hv
      cases hdk : k.done with
      | none =>
        obtain ⟨r₀, x, k', M'', hp, hb, hred⟩ := hr.exists_red hE hI he hdk
        exact .inl ⟨0, k, r₀, x, k', M'', rfl, hdk, hp, hb, hred⟩
      | some fp₀ =>
        obtain ⟨fp, hfp, rfl⟩ := he.done_argVal (by rw [← hr.done_eq, hdk]; rfl) hev
        obtain ⟨z, rfl⟩ := hint v (by simp)
        cases hr
        rcases ih hrs hes' (fun v hv => hint v (by simp [hv])) with
          ⟨i, k₁, r₀, x, k', M'', hi, hd, hp, hb, hred⟩ | hav
        · exact .inl ⟨i + 1, k₁, r₀, x, k', M'', by simpa using hi, hd, hp, hb, hred⟩
        · exact .inr (.cons hfp hav)
    · cases hv

theorem RRels.reads {es : List Ast.Expr} {kas kasv : List RExpr} (hr : RRels E kas kasv)
    (hp : PEs ⟨L, a⟩ (hview M E) es kasv) : Reads (touchedList kas) := by
  rw [hr.touched_eq]; exact hp.reads

variable (hE : HCells M E) (hn : FnName f) (hfs : FnG ⟨L, a⟩ M bg f (.src f))
  (hf : ∀ e ∈ es.toList, HFrag e) (hv : argVals ⟨L, a⟩ (hview M E) es.toList = some vs)
  (hint : ∀ v ∈ vs, ∃ z : Int, v = .int z)
include hE hn hfs hf hv hint

omit hint in
theorem CGH.step {M'' : Mem} {k r₀ x k' : RExpr} (h : CGH L a M E f es fty gen ty cat l bg M' k)
    (hp : Plug k r₀ x k') (hi : Inert L a M' r₀) (hr : Red ⟨L, a⟩ r₀ M' x M'') :
    CGH L a M E f es fty gen ty cat l bg M'' k' ∧ μ k' < μ k := by
  cases h with
  | src hI =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_call_src hr
    refine ⟨.op hI hfs (RRels.src hf) (PEs.src hv), ?_⟩
    simp only [List.map_cons, μ, μl, esz]
    rw [μl_src hv]; omega
  | @op kf kas kasv hI hfg hrs hes =>
    rcases plug_op hp with ⟨rfl, rfl⟩ | ⟨i, k₁, k₁', hk, hp₁, rfl⟩
    · exact absurd rfl (hi.notCall _ _ _ _ _ _)
    · cases i with
      | zero =>
        simp at hk; subst hk
        obtain ⟨rfl, hf', hlt⟩ := (hfg.name (m' := M') hn).step hp₁ hr
        exact ⟨.op hI (hf'.name hn) hrs hes, by simp only [List.set_cons_zero, μ, μl]; omega⟩
      | succ i =>
        simp at hk
        obtain ⟨kv, hkv, hrel⟩ := hrs.get hk
        obtain ⟨e, he, hpe⟩ := hes.get hkv
        obtain ⟨rv', hpe', hrel', hW, hI'⟩ := hrel.step hE hI hpe hp₁ hr
        refine ⟨.op hI' hfg (hrs.set i hrel') (hes.set he hpe'), ?_⟩
        have hlt : μ k₁' < μ k₁ := by
          rw [hrel'.μ_eq, hrel.μ_eq, hpe'.μ_eq, hpe.μ_eq]; exact hW
        have := μl_set hk hlt
        simp only [List.set_cons_succ, μ, μl]; omega

omit hfs hf in
theorem CGH.progress {k : RExpr} (h : CGH L a M E f es fty gen ty cat l bg M' k) :
    (∃ r₀ x k' M'', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ M' x M'') ∨
      ∃ fpf kas, Reads fpf ∧ ArgVals kas vs ∧ k = readyG f es fty gen ty bg fpf kas := by
  cases h with
  | src => exact .inl ⟨_, _, _, _, .here, rfl, .unfold rfl⟩
  | @op kf kas kasv hI hfg hrs hes =>
    cases hdf : kf.done with
    | none =>
      obtain ⟨r₀, x, k', hp, hb, hr⟩ := (hfg.name (m' := M') hn).progress hdf
      exact .inl ⟨r₀, x, _, _, .kid (i := 0) rfl hp, hb, hr⟩
    | some ff =>
      obtain ⟨rfl, hrf⟩ := hfg.done hdf
      rcases RRels.progress hE hI hrs hes hv hint with ⟨i, k₁, r₀, x, k', M'', hi, -, hp, hb, hr⟩ | hav
      · exact .inl ⟨r₀, x, _, M'', .kid (i := i + 1) (by simpa using hi) hp, hb, hr⟩
      · exact .inr ⟨ff, kas, hrf, hav, rfl⟩

omit hfs hf in
theorem CGH.call_pos {k x k' : RExpr} {fn args fty' gen' ty' kids}
    (h : CGH L a M E f es fty gen ty cat l bg M' k)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) x k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    k' = x ∧ ∃ fpf kas, Reads fpf ∧ ArgVals kas vs ∧ k = readyG f es fty gen ty bg fpf kas := by
  cases h with
  | src => cases (plug_src hp).1
  | @op kf kas kasv hI hfg hrs hes =>
    rcases plug_op hp with ⟨he, rfl⟩ | ⟨i, k₁, k₁', hk, hp₁, -⟩
    · cases he
      have hdf := hd kf (by simp)
      obtain ⟨ff, hff⟩ := Option.isSome_iff_exists.mp hdf
      obtain ⟨rfl, hrf⟩ := hfg.done hff
      refine ⟨rfl, ff, kas, hrf, ?_, rfl⟩
      rcases RRels.progress hE hI hrs hes hv hint with ⟨i, k₁, -, -, -, -, hi, hdk, -⟩ | hav
      · have := hd k₁ (by simp [List.mem_of_getElem? hi])
        simp [hdk] at this
      · exact hav
    · cases i with
      | zero => simp at hk; subst hk; exact ((hfg.name (m' := M') hn).not_plug_call hp₁).elim
      | succ i =>
        simp at hk
        obtain ⟨kv, hkv, hrel⟩ := hrs.get hk
        obtain ⟨e, -, hpe⟩ := hes.get hkv
        exact absurd rfl ((hrel.inert_at hE hI hpe hp₁).notCall _ _ _ _ _ _)

end

/-! ### The run -/

section
variable {L : Linked} {a : Act} {M : Mem} {E : List HCell} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType}
  {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {bg : BlockId} {vs : List Val}

/-- **The call's run with arguments read through the heap pointer cells**
(module documentation): a `CallRun` whose relation `Rel` is `HInv M E`,
an invariant every memory of the run from `M` satisfies. -/
def CallRun.heap (hE : HCells M E) (hn : FnName f) (hfs : FnG ⟨L, a⟩ M bg f (.src f))
    (hf : ∀ e ∈ es.toList, HFrag e) (hv : argVals ⟨L, a⟩ (hview M E) es.toList = some vs)
    (hint : ∀ v ∈ vs, ∃ z : Int, v = .int z) :
    CallRun L a M f es fty gen ty cat l bg vs where
  R M' k := CGH L a M E f es fty gen ty cat l bg M' k
  Rel M' := HInv M E M'
  init := .src (.refl M E)
  rel _ _ h := h.hInv
  rel_blocks _ h := h.blocks
  rel_next _ h := Nat.le_of_eq h.next.symm
  rel_memOK _ h hr := by obtain ⟨g, rfl⟩ := hr.eq; exact h.setChoice g
  done _ _ h := by cases h <;> rfl
  redexes M' k h := by
    cases h with
    | src => exact .src (by intros; simp)
    | @op kf kas kasv hI hfg hrs hes =>
      have hfg' := hfg.name (m' := M') hn
      refine .op (.inr ⟨_, _, _, _, _, _, rfl, fun i st r' => ?_⟩) (fun k hk => ?_)
      · cases i with
        | zero => simpa using hfg'.not_pend
        | succ i =>
          simp only [List.getElem?_cons_succ]
          intro hk
          obtain ⟨_, -, hrel⟩ := hrs.get hk
          exact hrel.not_pend rfl
      · simp at hk; rcases hk with rfl | hk
        · exact hfg'.redexes
        · obtain ⟨i, hi⟩ := List.getElem?_of_mem hk
          obtain ⟨kv, hkv, hrel⟩ := hrs.get hi
          obtain ⟨e, -, hpe⟩ := hes.get hkv
          exact ⟨fun _ _ _ hp => .inl (hrel.inert_at hE hI hpe hp),
            fun _ _ _ hp => .inl (hrel.inert_ret hE hI hpe hp)⟩
  reads _ _ h := by
    cases h with
    | src => exact reads_nil
    | op _ hfg hrs hes => simpa [RExpr.touched, touchedList] using reads_append hfg.reads (hrs.reads hes)
  rmwOpen _ _ h := by
    cases h with
    | src => rfl
    | op _ hfg hrs _ => simp [RExpr.rmwOpen, heldRead_call, rmwOpenList, hfg.rmwOpen, hrs.rmwOpen]
  not_plugRet_hole M' k y k' fp h hp := by
    cases h with
    | src => cases (plugRet_src hp).1
    | @op kf kas kasv hI hfg hrs hes =>
      rcases plugRet_op hp with ⟨he, -⟩ | ⟨i, k₁, k₁', hk, hp₁, -⟩
      · cases he
      · cases i with
        | zero => simp at hk; subst hk; exact hfg.not_plugRet_hole hp₁
        | succ i =>
          simp at hk
          obtain ⟨_, -, hrel⟩ := hrs.get hk
          obtain ⟨_, h₀⟩ := hrel.plugRet hp₁
          cases h₀
  step _ _ _ _ _ _ h hp hi hr := h.step hE hn hfs hf hv hp hi hr
  progress _ _ h := h.progress hE hn hv hint
  call_pos _ _ _ _ _ _ _ _ _ _ h hp hd := h.call_pos hE hn hv hint hp hd

end

/-! ### `CallOK` across `HInv` -/

section
variable {L : Linked} {a : Act} {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {fty : FunType}
  {bg : BlockId} {es : Array Ast.Expr} {vs : List Val} {M M' : Mem} {E : List HCell}

/-- **`CallOK` carries over across `HInv`**, for integer arguments: a
memory `M'` with `HInv M E M'` differs from `M` in its choices only, and
nothing `CallOK` asks of integer arguments reads them. -/
theorem CallOK.setChoice (hk : CallOK L a u sym d b fty bg es vs M) (hI : HInv M E M')
    (hint : ∀ v ∈ vs, ∃ z : Int, v = .int z) : CallOK L a u sym d b fty bg es vs M' where
  callee := hk.callee
  fit := hk.fit
  agree := hk.agree
  ok := by obtain ⟨g, rfl⟩ := hI.eq; exact hk.ok.setChoice g
  fn := by unfold FnBlock; rw [hI.blocks]; exact hk.fn
  pass v hv := by obtain ⟨z, rfl⟩ := hint v hv; exact hk.pass _ hv

/-- **The frame in every real memory of the run**, its entry memory
moved with the choices (`FrB.heapInv`). -/
theorem FrB.heapRel {heap : Bool} {m₀ : Mem} {S : List Scope} (hF : FrB heap L m₀ a S M) :
    ∀ M₁, HInv M E M₁ → ∃ m₁, FrB heap L m₁ a S M₁ ∧ m₁.next = m₀.next := fun _ hI => by
  obtain ⟨m₁, hF', -, hn, -⟩ := hF.heapInv hI
  exact ⟨m₁, hF', hn⟩
end

/-! ### Over the frame -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {a : Act}
  {m₀ : Mem} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool}
  {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {vs : List Val}
  {Pre : List Event → List Val → Mem → Prop}
  {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
  {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody}

/-- **`reach_vcg_nestG` with the frame's entry memory moving with the
run** (`reach_vcg_nestG` asks one entry memory for every memory of the
call's run; under `HInv` the entry memory's choices move with the
memory's, `FrB.heapRel`). -/
theorem reach_vcg_nestGH {m₀' : Mem} {S : List Scope} {e : Ast.Expr} {wr : Wrap} {c : ExprCont} {kk : Cont}
    {stk : List Frame} {log : List Event}
    (hc : NotAsm c) (hw : wr.PendFree) (hO : OneCall (callGE f es fty gen tyg catg lg) e)
    (hsib : NestSibs ⟨L, a⟩ m₀ (callGE f es fty gen tyg catg lg) e) (ha : AsgFree e = true)
    (R : CallRun L a m₀ f es fty gen tyg catg lg bg vs)
    (hF : ∀ M₁, R.Rel M₁ → ∃ m₁, FrB true L m₁ a S M₁ ∧ m₁.next = m₀'.next)
    (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk)
    (hk : ∀ M₁, R.Rel M₁ → CallOK L a u sym d b fty bg es vs M₁)
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀'.next)
    (hI : I (.expr (wr.plug (.src e)) c kk a stk m₀, log))
    (hpre : ∀ M₁, R.Rel M₁ → Pre log vs M₁)
    (hsc : ∀ M₁ w log' M, R.Rel M₁ → Post log vs M₁ w log' M → ScalarVal w)
    (hst₀ : ∀ M₁, R.Rel M₁ → NestStable ⟨L, a⟩ m₀ M₁ (callGE f es fty gen tyg catg lg) e)
    (hstab : ∀ M₁ w log' M, R.Rel M₁ → Post log vs M₁ w log' M →
      NestStable ⟨L, a⟩ m₀ M (callGE f es fty gen tyg catg lg) e)
    (hdef : ∀ M₁ w log' M, R.Rel M₁ → Post log vs M₁ w log' M →
      ∃ v M', NestVal ⟨L, a⟩ m₀ M (callGE f es fty gen tyg catg lg) e w v M')
    (bs : List BlockId) (hPK : ∀ M₁ w log' M, R.Rel M₁ → Post log vs M₁ w log' M → ∃ cs, KeepsOn M₁ M bs cs)
    (h : ∀ M₁ m₁ w log' M v fp cs, R.Rel M₁ → FrB true L m₁ a S M₁ → m₁.next = m₀'.next →
      Post log vs M₁ w log' M → KeepsOn M₁ M bs cs →
      FrB true L (overlay m₁ M bs cs) a (forget S bs) M → Reads fp →
      NestVal ⟨L, a⟩ m₀ M (callGE f es fty gen tyg catg lg) e w v M →
      I (.expr (wr.settleCall.plug (.val v fp)) c kk a stk M, log') →
      Reach (openLTS L E) I W Q (.expr (wr.settleCall.plug (.val v fp)) c kk a stk M, log')) :
    Reach (openLTS L E) I W Q (.expr (wr.plug (.src e)) c kk a stk m₀, log) :=
  reach_nestG hc hw hO hsib ha R hS hstk hk hIK
    (fun M₁ hrel b hb => by
      obtain ⟨m₁, hF₁, hn⟩ := hF M₁ hrel
      exact Nat.lt_of_lt_of_le (hn ▸ hK b hb) hF₁.base.chain.next_le) hI hpre hsc hst₀ hstab hdef
    fun M₁ w log' M v M' fp hrel hpo hok hfp hv hI' => by
      cases hv.mem
      obtain ⟨m₁, hF₁, hn⟩ := hF M₁ hrel
      obtain ⟨cs, hC⟩ := hPK M₁ w log' M hrel hpo
      exact h M₁ m₁ w log' M v fp cs hrel hF₁ hn hpo hC (hF₁.overwrite hC hok) hfp hv hI'

/-- **`OpReach.vcg_nest` with the frame's entry memory moving with the
run** (`reach_vcg_nestGH`). -/
theorem OpReach.vcg_nestH (hIK : IKeep I K) {m₀' : Mem} {S : List Scope} {e : Ast.Expr} {log₀ : List Event}
    (hO : OneCall (callGE f es fty gen tyg catg lg) e)
    (hsib : NestSibs ⟨L, a⟩ m₀ (callGE f es fty gen tyg catg lg) e) (ha : AsgFree e = true)
    (R : CallRun L a m₀ f es fty gen tyg catg lg bg vs)
    (hF : ∀ M₁, R.Rel M₁ → ∃ m₁, FrB true L m₁ a S M₁ ∧ m₁.next = m₀'.next)
    (hS : OpenSpec L E I W u d b Pre Post)
    (hk : ∀ M₁, R.Rel M₁ → CallOK L a u sym d b fty bg es vs M₁)
    (hK : ∀ b, K b → b < m₀'.next)
    (hpre : ∀ M₁, R.Rel M₁ → Pre log₀ vs M₁)
    (hsc : ∀ M₁ w log' M, R.Rel M₁ → Post log₀ vs M₁ w log' M → ScalarVal w)
    (hst₀ : ∀ M₁, R.Rel M₁ → NestStable ⟨L, a⟩ m₀ M₁ (callGE f es fty gen tyg catg lg) e)
    (hstab : ∀ M₁ w log' M, R.Rel M₁ → Post log₀ vs M₁ w log' M →
      NestStable ⟨L, a⟩ m₀ M (callGE f es fty gen tyg catg lg) e)
    (hdef : ∀ M₁ w log' M, R.Rel M₁ → Post log₀ vs M₁ w log' M →
      ∃ v M', NestVal ⟨L, a⟩ m₀ M (callGE f es fty gen tyg catg lg) e w v M')
    (hint : ∀ M₁ w log' M v M', R.Rel M₁ → Post log₀ vs M₁ w log' M →
      NestVal ⟨L, a⟩ m₀ M (callGE f es fty gen tyg catg lg) e w v M' → ∃ z : Int, v = .int z)
    (bs : List BlockId) (hPK : ∀ M₁ w log' M, R.Rel M₁ → Post log₀ vs M₁ w log' M → ∃ cs, KeepsOn M₁ M bs cs) :
    OpReach L E I W Q a e (fun M log => M = m₀ ∧ log = log₀) fun z ps M' log' => ps = [] ∧
      ∃ M₁ m₁ w cs, R.Rel M₁ ∧ FrB true L m₁ a S M₁ ∧ m₁.next = m₀'.next ∧ Post log₀ vs M₁ w log' M' ∧
        KeepsOn M₁ M' bs cs ∧ FrB true L (overlay m₁ M' bs cs) a (forget S bs) M' ∧
        NestVal ⟨L, a⟩ m₀ M' (callGE f es fty gen tyg catg lg) e w (.int z) M' := by
  intro w c k stk M log hc hstk hw ⟨hM, hl⟩ hI hcont
  subst hM hl
  refine reach_vcg_nestGH hc hw hO hsib ha R hF hS hstk hk hIK hK hI hpre hsc hst₀ hstab hdef bs hPK
    fun M₁ m₁ w' log' M v fp cs hrel hF₁ hn hpo hC hF' hfp hv hI' => ?_
  obtain ⟨z, rfl⟩ := hint _ _ _ _ _ _ hrel hpo hv
  exact hcont _ [] _ (.inr rfl) (.nil _) z fp M log' ⟨rfl, M₁, m₁, w', cs, hrel, hF₁, hn, hpo, hC, hF', hv⟩ hI'

/-- **`f(…);` over the frame with a `CallRun`** (`reach_callRunG` with no
wrapper), the frame's entry memory moving with the run as in
`reach_vcg_nestGH`. -/
theorem reach_vcg_callRunStmt {m₀' : Mem} {S : List Scope} {k : Cont} {stk : List Frame} {log : List Event}
    (R : CallRun L a m₀ f es fty gen tyg catg lg bg vs)
    (hF : ∀ M₁, R.Rel M₁ → ∃ m₁, FrB true L m₁ a S M₁ ∧ m₁.next = m₀'.next)
    (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk)
    (hk : ∀ M₁, R.Rel M₁ → CallOK L a u sym d b fty bg es vs M₁)
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀'.next)
    (hI : I (.stmt (.expr (callGE f es fty gen tyg catg lg)) k a stk m₀, log))
    (hpre : ∀ M₁, R.Rel M₁ → Pre log vs M₁)
    (hsc : ∀ M₁ w log' M, R.Rel M₁ → Post log vs M₁ w log' M → ScalarVal w)
    (bs : List BlockId) (hPK : ∀ M₁ w log' M, R.Rel M₁ → Post log vs M₁ w log' M → ∃ cs, KeepsOn M₁ M bs cs)
    (h : ∀ M₁ m₁ w log' M cs, R.Rel M₁ → FrB true L m₁ a S M₁ → m₁.next = m₀'.next →
      Post log vs M₁ w log' M → KeepsOn M₁ M bs cs → FrB true L (overlay m₁ M bs cs) a (forget S bs) M →
      I (.stmt .null k a stk M, log') → Reach (openLTS L E) I W Q (.stmt .null k a stk M, log')) :
    Reach (openLTS L E) I W Q (.stmt (.expr (callGE f es fty gen tyg catg lg)) k a stk m₀, log) :=
  Only.reachK only_exprS hI <| reach_callRunG (wr := []) notAsm_discard .nil R hS hstk hk hIK
    (fun M₁ hrel b hb => by
      obtain ⟨m₁, hF₁, hn⟩ := hF M₁ hrel
      exact Nat.lt_of_lt_of_le (hn ▸ hK b hb) hF₁.base.chain.next_le) (hIK.same rfl rfl hI) hpre hsc
    fun M₁ w log' M _ hrel hpo hok _ hI' => by
      obtain ⟨m₁, hF₁, hn⟩ := hF M₁ hrel
      obtain ⟨cs, hC⟩ := hPK M₁ w log' M hrel hpo
      exact Only.reachK only_discardV hI'
        (h M₁ m₁ w log' M cs hrel hF₁ hn hpo hC (hF₁.overwrite hC hok) (hIK.same rfl rfl hI'))
end

end VerifiedCC.Logic.VCG
