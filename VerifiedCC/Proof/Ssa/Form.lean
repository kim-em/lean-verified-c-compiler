/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.Ssa
import VerifiedCC.Proof.Ssa.Preserve

/-!
# Construction's output is in SSA form

docs/design/SSA.md, 3.3: `Ssa.construct_ssa`. For a well-formed unit
with distinct block parameters whose floating temporaries are already
in SSA form (`FloatSsa`: floats are not renamed, section 3.4), every
function `ssa` outputs satisfies `Cfg.Ssa`.

* **One definition** comes from the version scheme: a version's
  temporary and number determine each other below the modulus
  (`verT_inj`); a parameter's version is odd and no two blocks give one
  temporary's parameters one version (`CertOk.pver`, `CertOk.puniq`), a
  definition's is even and positions are distinct across the function
  (`bases`). A floating temporary keeps version 0, and its definitions
  are the input's.
* **Dominance** is by induction on a path from the entry, with C4
  (`Consistent.edge`) and liveness: the version a temporary live at the
  start of a block has there is defined by that block's parameter or at
  a block earlier on the path (`envSite`). On a path that reaches the
  use's block only at its end, that block is the use's own or another
  on every path. The entry gives version 0 to every temporary other than
  its parameters (`CertOk.eenv`); version 0 of a non-floating temporary
  is defined only at the entry, by the temp entry parameter (`def_zero`;
  a floating temporary's sites all keep version 0, `defAt_flt`). No step reasons
  about the removal of trivial parameters: the certificate's conditions
  hold of the final certificate (`cf_ok`).
-/

namespace VerifiedCC.Proof.Ssa

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile VerifiedCC.Compile.Ssa

/-! ### What renaming reads and writes -/

theorem exprVars_renE (r : ATemp → Nat) : ∀ {t : Sty} (e : Expr t), exprVars (renE r e) = (exprVars e).map (rmap r)
  | _, .temp _ => rfl
  | _, .const _ | _, .sym _ | _, .slot _ | _, .null | _, .fconst _ => rfl
  | _, .bin _ a b | _, .shift _ a b | _, .cmp _ a b | _, .fcmp _ a b => by
      simp only [renE, exprVars, exprVars_renE r a, exprVars_renE r b, List.map_append]
  | _, .un _ a | _, .lnot a | _, .conv a | _, .fneg a | _, .ftruth a | _, .itof a | _, .ftoi a => by
      simp only [renE, exprVars, exprVars_renE r a]

theorem flatMap_renA (r : ATemp → Nat) (args : List AExpr) :
    (args.map (renA r)).flatMap (fun a => exprVars a.2) = (args.flatMap fun a => exprVars a.2).map (rmap r) := by
  induction args with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.flatMap_cons, renA, exprVars_renE, ih, List.map_append]

theorem instrUses_renI (u d : ATemp → Nat) (i : IR.Instr) : instrUses (renI u d i) = (instrUses i).map (rmap u) := by
  cases i with
  | call dst fc sig args =>
      cases fc <;> simp only [renI, renCallee, instrUses, calleeVars, exprVars_renE, flatMap_renA,
        List.map_append, List.nil_append]
  | _ => simp only [renI, instrUses, exprVars_renE, List.map_append, List.map_nil]

theorem instrDef_renI (u d : ATemp → Nat) (i : IR.Instr) : instrDef (renI u d i) = (instrDef i).map (rmap d) := by
  cases i with
  | call dst fc sig args => cases dst <;> rfl
  | _ => rfl

theorem uses_rwInst (N : Nat) (σ : Env) (n : Nat) (i : Inst) :
    (rwInst N σ n i).uses = i.uses.map fun y => verT N y (σ.get y) := by
  cases i with
  | op i => simp only [rwInst, Inst.uses, instrUses_renI]; rfl
  | alloc _ | free _ => rfl
  | dynAlloc _ e dims =>
    simp only [rwInst, Inst.uses, exprVars_renE, List.flatMap_map, List.map_append, List.map_flatMap]; rfl
  | alloca _ e => simp only [rwInst, Inst.uses, exprVars_renE]; rfl
  | callMem _ fc _ _ _ args =>
    cases fc <;> simp only [rwInst, renCallee, Inst.uses, calleeVars, exprVars_renE, flatMap_renA,
      List.map_append, List.nil_append] <;> rfl
  | endFull => rfl

theorem defs_rwInst (N : Nat) (σ : Env) (n : Nat) (i : Inst) :
    (rwInst N σ n i).defs = i.defs.map fun y => verT N y (if y.1.isFlt then 0 else defK n) := by
  cases i with
  | op i =>
    simp only [rwInst, Inst.defs, instrDef_renI]
    cases instrDef i with
    | none => rfl
    | some y => simp [rmap, dRen, verT]
  | alloc _ | free _ | dynAlloc _ _ _ | endFull => rfl
  | alloca x e => rfl
  | callMem x _ _ _ _ _ => rfl

/-- The environment before position `i` of a body. -/
abbrev envAt (σ : Env) (n : Nat) (is : List Inst) (i : Nat) : Env := envAfter σ n (is.take i)

theorem getElem?_rwBody (N : Nat) : ∀ (σ : Env) (n : Nat) (is : List Inst) (i : Nat),
    (rwBody N σ n is)[i]? = (is[i]?).map (rwInst N (envAt σ n is i) (n + i))
  | _, _, [], _ => rfl
  | σ, n, j :: is, 0 => by simp [rwBody, envAt, envAfter]
  | σ, n, j :: is, i + 1 => by
    simp only [rwBody, List.getElem?_cons_succ, getElem?_rwBody N _ _ is i, envAt, List.take_succ_cons,
      envAfter]
    congr 2; omega

theorem length_rwBody (N : Nat) : ∀ (σ : Env) (n : Nat) (is : List Inst), (rwBody N σ n is).length = is.length
  | _, _, [] => rfl
  | σ, n, _ :: is => by simp [rwBody, length_rwBody N _ _ is]

theorem mem_uses_rwEdge {N : Nat} {phi : IR.Label → List ATemp} {σ : Env} {e : Edge} {v : ATemp} :
    v ∈ (rwEdge N phi σ e).uses ↔
      (∃ y ∈ e.uses, v = verT N y (σ.get y)) ∨ ∃ y ∈ phi e.target, v = verT N y (σ.get y) := by
  have hphi : ∀ xs : List ATemp, (xs.map fun x => (⟨x.1, .temp ⟨ver N x (σ.get x)⟩⟩ : AExpr)).flatMap
      (fun a => exprVars a.2) = xs.map fun y => verT N y (σ.get y) := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.flatMap_cons, ih]; rfl
  simp only [rwEdge, Edge.uses, List.flatMap_append, List.mem_append, flatMap_renA, hphi]
  simp only [List.mem_map]
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact .inl ⟨y, hy, rfl⟩
    · exact .inr ⟨y, hy, rfl⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact .inl ⟨y, hy, rfl⟩
    · exact .inr ⟨y, hy, rfl⟩

/-- What a rewritten terminator reads: a version of what the original
reads, or of a new parameter's temporary at an edge's target, each at
its version in `σ`. -/
theorem mem_uses_rwTerm {N : Nat} {phi : IR.Label → List ATemp} {σ : Env} {t : Term} {v : ATemp}
    (h : v ∈ (rwTerm N phi σ t).uses) :
    ∃ y, v = verT N y (σ.get y) ∧ (y ∈ t.uses ∨ ∃ e ∈ t.edges, y ∈ phi e.target) := by
  have hE : ∀ e, v ∈ (rwEdge N phi σ e).uses → ∃ y, v = verT N y (σ.get y) ∧ (y ∈ e.uses ∨ y ∈ phi e.target) :=
    fun e he => by
      rcases mem_uses_rwEdge.mp he with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact ⟨y, rfl, .inl hy⟩
      · exact ⟨y, rfl, .inr hy⟩
  cases t with
  | jump e =>
    obtain ⟨y, rfl, hy | hy⟩ := hE e h
    · exact ⟨y, rfl, .inl hy⟩
    · exact ⟨y, rfl, .inr ⟨e, List.mem_singleton_self _, hy⟩⟩
  | branch c tt ff =>
    simp only [rwTerm, Term.uses, List.mem_append, exprVars_renE] at h
    rcases h with (h | h) | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact ⟨y, rfl, .inl (by simp [Term.uses, hy])⟩
    · obtain ⟨y, rfl, hy | hy⟩ := hE tt h
      · exact ⟨y, rfl, .inl (by simp [Term.uses, hy])⟩
      · exact ⟨y, rfl, .inr ⟨tt, by simp [Term.edges], hy⟩⟩
    · obtain ⟨y, rfl, hy | hy⟩ := hE ff h
      · exact ⟨y, rfl, .inl (by simp [Term.uses, hy])⟩
      · exact ⟨y, rfl, .inr ⟨ff, by simp [Term.edges], hy⟩⟩
  | ret r =>
    cases r with
    | none => simp [rwTerm, Term.uses] at h
    | some a =>
      simp only [rwTerm, Term.uses, Option.map_some, Option.getD_some, renA, exprVars_renE] at h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact ⟨y, rfl, .inl (by simpa [Term.uses] using hy)⟩
  | trap => simp [rwTerm, Term.uses] at h

/-! ### Versions along a body -/

theorem get_updEnv_mem {σ : Env} {n : Nat} {i : Inst} {y : ATemp} (h : y ∈ i.defs) (hf : y.1.isFlt = false) :
    (updEnv σ n i).get y = defK n := by
  cases i with
  | op i =>
    simp only [Inst.defs] at h
    cases hd : instrDef i with
    | none => rw [hd] at h; cases h
    | some x =>
      rw [hd] at h
      have : y = x := by simpa using h
      subst this
      simp only [updEnv, hd]
      rw [get_insert_self, hf]; rfl
  | alloc _ | free _ | dynAlloc _ _ _ | endFull => cases h
  | alloca x e =>
    simp only [Inst.defs, List.mem_singleton] at h
    subst h
    simp only [updEnv]
    rw [get_insert_self, hf]; rfl
  | callMem x _ _ _ _ _ =>
    simp only [Inst.defs, List.mem_singleton] at h
    subst h
    simp only [updEnv]
    rw [get_insert_self, hf]; rfl

/-- **The version a body leaves** for a non-floating temporary: the one
it started with, if the body does not define it, or its definition's at
some position. -/
theorem envAfter_cases {y : ATemp} (hf : y.1.isFlt = false) : ∀ (σ : Env) (n : Nat) (is : List Inst),
    ((envAfter σ n is).get y = σ.get y ∧ ∀ ins ∈ is, y ∉ ins.defs) ∨
    ∃ j ins, is[j]? = some ins ∧ y ∈ ins.defs ∧ (envAfter σ n is).get y = defK (n + j)
  | σ, n, [] => .inl ⟨rfl, by simp⟩
  | σ, n, i :: is => by
    simp only [envAfter]
    rcases envAfter_cases hf (updEnv σ n i) (n + 1) is with ⟨h1, h2⟩ | ⟨j, ins, hj, hy, h⟩
    · by_cases hi : y ∈ i.defs
      · exact .inr ⟨0, i, rfl, hi, by rw [h1, get_updEnv_mem hi hf]; rfl⟩
      · refine .inl ⟨by rw [h1, get_updEnv_ne hi], ?_⟩
        intro ins hins
        rcases List.mem_cons.mp hins with rfl | hins
        · exact hi
        · exact h2 ins hins
    · exact .inr ⟨j + 1, ins, hj, hy, by rw [h]; congr 1; omega⟩

/-- A use at position `i` of a body, or a temporary live after it, not
defined before `i`, is live at the body's start. -/
theorem live_at {f : Func} {L : IR.Label → List ATemp} {t : Term} {y : ATemp} : ∀ (is : List Inst) (i : Nat),
    (∀ ins ∈ is.take i, y ∉ ins.defs) →
    ((∃ ins, is[i]? = some ins ∧ y ∈ ins.uses) ∨ (i = is.length ∧ y ∈ liveOut f L t)) →
    y ∈ liveBefore f L is t
  | [], i, _, h => by
    rcases h with ⟨ins, hi, _⟩ | ⟨_, h⟩
    · simp at hi
    · exact h
  | ins :: is, 0, _, h => by
    rcases h with ⟨ins', hi, hu⟩ | ⟨hi, _⟩
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact mem_liveBefore_cons.mpr (.inl hu)
    · simp at hi
  | ins :: is, i + 1, hd, h => by
    refine mem_liveBefore_cons.mpr (.inr ⟨live_at is i (fun j hj => hd j (by simp [hj])) ?_, ?_⟩)
    · rcases h with ⟨ins', hi, hu⟩ | ⟨hi, h⟩
      · exact .inl ⟨ins', by simpa using hi, hu⟩
      · exact .inr ⟨by simpa using hi, h⟩
    · exact hd ins (by simp)

/-! ### Body positions -/

/-- The step of `bases`. -/
abbrev bstep (p : Std.HashMap IR.Label Nat × Nat) (lb : IR.Label × Block) : Std.HashMap IR.Label Nat × Nat :=
  (p.1.insert lb.1 p.2, p.2 + lb.2.body.length)

theorem bases_eq (bs : List (IR.Label × Block)) : bases bs = (bs.foldl bstep ({}, 0)).1 := rfl

theorem fold_bstep_snd : ∀ (bs : List (IR.Label × Block)) (p : Std.HashMap IR.Label Nat × Nat),
    (bs.foldl bstep p).2 = p.2 + (bs.map (·.2.body.length)).sum
  | [], _ => by simp
  | lb :: bs, p => by
    rw [List.foldl_cons, fold_bstep_snd bs]
    simp only [List.map_cons, List.sum_cons]; omega

theorem fold_bstep_out : ∀ (bs : List (IR.Label × Block)) (p : Std.HashMap IR.Label Nat × Nat) {l : IR.Label},
    l ∉ bs.map (·.1) → (bs.foldl bstep p).1.getD l 0 = p.1.getD l 0
  | [], _, _, _ => rfl
  | lb :: bs, p, l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, fold_bstep_out bs _ h.2]
    simp only [Std.HashMap.getD_insert]
    have : (lb.1 == l) = false := by simpa using Ne.symm h.1
    simp [this]

theorem fold_bstep_in : ∀ (bs : List (IR.Label × Block)) (p : Std.HashMap IR.Label Nat × Nat) {l : IR.Label}
    {b : Block}, (bs.map (·.1)).Nodup → (l, b) ∈ bs →
    p.2 ≤ (bs.foldl bstep p).1.getD l 0 ∧ (bs.foldl bstep p).1.getD l 0 + b.body.length ≤ (bs.foldl bstep p).2
  | [], _, _, _, _, h => by cases h
  | lb :: bs, p, l, b, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with e | h
    · subst e
      rw [fold_bstep_out bs _ hn.1, fold_bstep_snd]
      simp only [Std.HashMap.getD_insert_self]
      omega
    · have := fold_bstep_in bs (bstep p lb) hn.2 h
      simp only [bstep] at this ⊢
      omega

/-- **Distinct blocks' body positions are distinct.** -/
theorem fold_bstep_disj : ∀ (bs : List (IR.Label × Block)) (p : Std.HashMap IR.Label Nat × Nat) {l l' : IR.Label}
    {b b' : Block} {i i' : Nat}, (bs.map (·.1)).Nodup → (l, b) ∈ bs → (l', b') ∈ bs → i < b.body.length →
    i' < b'.body.length → (bs.foldl bstep p).1.getD l 0 + i = (bs.foldl bstep p).1.getD l' 0 + i' → l = l'
  | [], _, _, _, _, _, _, _, _, h, _, _, _, _ => by cases h
  | lb :: bs, p, l, l', b, b', i, i', hn, h, h', hi, hi', he => by
    have hn' := hn
    simp only [List.map_cons, List.nodup_cons] at hn'
    rw [List.foldl_cons] at he
    have hnot : ∀ {m c}, (m, c) ∈ bs → m ≠ lb.1 := fun hm e => hn'.1 (e ▸ List.mem_map.mpr ⟨_, hm, rfl⟩)
    have hlb : (bs.foldl bstep (bstep p lb)).1.getD lb.1 0 = p.2 := by
      rw [fold_bstep_out bs _ hn'.1]; simp
    rcases List.mem_cons.mp h with e | h2 <;> rcases List.mem_cons.mp h' with e' | h2'
    · rw [← e] at e'; exact (Prod.mk.inj e').1.symm
    · subst e
      have := fold_bstep_in bs (bstep p (l, b)) hn'.2 h2'
      simp only [bstep] at this hlb he
      omega
    · subst e'
      have := fold_bstep_in bs (bstep p (l', b')) hn'.2 h2
      simp only [bstep] at this hlb he
      omega
    · exact fold_bstep_disj bs _ hn'.2 h2 h2' hi hi' he

/-! ### Paths -/

theorem path_head {f : Func} {l₀ : IR.Label} : ∀ {ls : List IR.Label} {l : IR.Label}, Path f l₀ ls l → ls = l :: ls.tail
  | _, _, .refl => rfl
  | _, _, .step _ _ => rfl

theorem path_mem {f : Func} {l₀ : IR.Label} {ls : List IR.Label} {l : IR.Label} (h : Path f l₀ ls l) : l ∈ ls := by
  rw [path_head h]; exact List.mem_cons_self

/-- A path reaches each label it passes earlier by a shorter path. -/
theorem path_cut {f : Func} {l₀ : IR.Label} : ∀ {ls : List IR.Label} {l : IR.Label}, Path f l₀ ls l →
    ∀ {m}, m ∈ ls.tail → ∃ ls', Path f l₀ ls' m ∧ ls'.length < ls.length
  | _, _, .refl, _, h => by simp at h
  | _, _, .step (ls := ls) (l := p) hp _, m, h => by
    simp only [List.tail_cons] at h
    rw [path_head hp] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨ls, hp, by simp⟩
    · obtain ⟨ls', h1, h2⟩ := path_cut hp h
      exact ⟨ls', h1, by simp; omega⟩

/-- **A path that reaches its end only at the end.** -/
theorem path_simple {f : Func} {l₀ l : IR.Label} (ls : List IR.Label) (h : Path f l₀ ls l) :
    ∃ ls', Path f l₀ ls' l ∧ l ∉ ls'.tail := by
  by_cases hl : l ∈ ls.tail
  · obtain ⟨ls', h1, _⟩ := path_cut h hl
    exact path_simple ls' h1
  · exact ⟨ls, h, hl⟩
termination_by ls.length
decreasing_by assumption

/-! ### The output's graph and sites -/

section Output

variable {f : Func} (h : ok f = true)
include h

theorem succ_func {l l' : IR.Label} : Succ (func f) l l' ↔ Succ (pre f) l l' := by
  simp only [Succ, func_block h, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, e, he, rfl⟩
    simp only [rwBlock, edges_rwTerm, List.mem_map] at he
    obtain ⟨e, he, rfl⟩ := he
    exact ⟨b, hb, e, he, rfl⟩
  · rintro ⟨b, hb, e, he, rfl⟩
    exact ⟨_, ⟨b, hb, rfl⟩, rwEdge _ _ _ e, by simp only [rwBlock, edges_rwTerm]; exact List.mem_map_of_mem he,
      rfl⟩

theorem path_func {l₀ l : IR.Label} {ls : List IR.Label} : Path (func f) l₀ ls l ↔ Path (pre f) l₀ ls l := by
  constructor
  · intro hp
    induction hp with
    | refl => exact .refl
    | step _ hs ih => exact .step ih ((succ_func h).mp hs)
  · intro hp
    induction hp with
    | refl => exact .refl
    | step _ hs ih => exact .step ih ((succ_func h).mpr hs)

theorem reachable_func {l : IR.Label} : Reachable (func f) l ↔ Reachable (pre f) l := by
  simp only [Reachable, func_entry h, path_func h]

theorem dominates_func {d l : IR.Label} : Dominates (func f) d l ↔ Dominates (pre f) d l := by
  simp only [Dominates, func_entry h, path_func h]

omit h in
theorem pre_resParam (f : Func) : (pre f).resParam = f.resParam := by unfold pre; split <;> rfl

omit h in
@[simp] theorem func_resParam (f : Func) : (func f).resParam = f.resParam := rfl

/-- A parameter site of the output: a version of an original or new
parameter, at its version in the block's environment; or the temp entry
parameter, unrenamed (version 0), at the entry. -/
theorem defAt_none {x : ATemp} {l : IR.Label} :
    DefAt (func f) x l none ↔ ∃ b, (pre f).block l = some b ∧
      ((∃ y ∈ b.params ++ (cf f).phiOf l, x = verT (cf f).N y (((cf f).env l).get y)) ∨
        (l = (pre f).entry ∧ (pre f).resParam = some x)) := by
  have hr : (func f).resParam = (pre f).resParam := (pre_resParam f).symm
  simp only [DefAt, func_block h, func_entry h, hr, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, hx | hx⟩
    · simp only [rwBlock, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨b, hb, .inl ⟨y, hy, rfl⟩⟩
    · exact ⟨b, hb, .inr hx⟩
  · rintro ⟨b, hb, ⟨y, hy, rfl⟩ | hx⟩
    · exact ⟨_, ⟨b, hb, rfl⟩, .inl (by simp only [rwBlock]; exact List.mem_map_of_mem hy)⟩
    · exact ⟨_, ⟨b, hb, rfl⟩, .inr hx⟩

/-- An instruction site of the output: the version its position gives
(version 0 for a floating temporary). -/
theorem defAt_some {x : ATemp} {l : IR.Label} {i : Nat} :
    DefAt (func f) x l (some i) ↔ ∃ b, (pre f).block l = some b ∧ ∃ ins, b.body[i]? = some ins ∧
      ∃ y ∈ ins.defs, x = verT (cf f).N y (if y.1.isFlt then 0 else defK ((cf f).baseOf l + i)) := by
  simp only [DefAt, func_block h, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, ins', hi, hx⟩
    simp only [rwBlock, getElem?_rwBody, Option.map_eq_some_iff] at hi
    obtain ⟨ins, hi, rfl⟩ := hi
    rw [defs_rwInst, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨b, hb, ins, hi, y, hy, rfl⟩
  · rintro ⟨b, hb, ins, hi, y, hy, rfl⟩
    refine ⟨_, ⟨b, hb, rfl⟩, _, by simp only [rwBlock, getElem?_rwBody, hi]; rfl, ?_⟩
    rw [defs_rwInst]; exact List.mem_map_of_mem hy

/-- A use in the output: a version of a use of the input, or of a new
parameter's temporary at an edge's target, at its version where it is
read. -/
theorem useAt_func {x : ATemp} {l : IR.Label} {i : Nat} (hu : UseAt (func f) x l i) :
    ∃ b, (pre f).block l = some b ∧ ∃ y,
      x = verT (cf f).N y ((envAt ((cf f).env l) ((cf f).baseOf l) b.body i).get y) ∧
      ((∃ ins, b.body[i]? = some ins ∧ y ∈ ins.uses) ∨
        (i = b.body.length ∧ (y ∈ b.term.uses ∨ ∃ e ∈ b.term.edges, y ∈ (cf f).phiOf e.target))) := by
  obtain ⟨_, hb', hu⟩ := hu
  rw [func_block h, Option.map_eq_some_iff] at hb'
  obtain ⟨b, hb, rfl⟩ := hb'
  refine ⟨b, hb, ?_⟩
  rcases hu with ⟨ins', hi, hx⟩ | ⟨hi, hx⟩
  · simp only [rwBlock, getElem?_rwBody, Option.map_eq_some_iff] at hi
    obtain ⟨ins, hi, rfl⟩ := hi
    rw [uses_rwInst, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, rfl, .inl ⟨ins, hi, hy⟩⟩
  · simp only [rwBlock, length_rwBody] at hi hx
    obtain ⟨y, rfl, hy⟩ := mem_uses_rwTerm hx
    refine ⟨y, ?_, .inr ⟨hi, hy⟩⟩
    subst hi
    simp [envAt]

/-! ### Bounds -/

theorem bound_res {y : ATemp} (hy : (pre f).resParam = some y) : y.2.idx < (cf f).N := by
  rw [(cf_ok h).modN]; exact lt_modulus_res hy

theorem bound_vars {l : IR.Label} {b : Block} (hb : (pre f).block l = some b) {y : ATemp} (hy : y ∈ b.vars) :
    y.2.idx < (cf f).N :=
  (good f h).bound y (List.mem_flatMap.mpr ⟨(l, b), Func.block_mem hb, hy⟩)

theorem bound_param {l : IR.Label} {b : Block} (hb : (pre f).block l = some b) {y : ATemp}
    (hy : y ∈ b.params ++ (cf f).phiOf l) : y.2.idx < (cf f).N := by
  rcases List.mem_append.mp hy with hy | hy
  · exact bound_vars h hb (by simp [Block.vars, hy])
  · exact (good f h).phiBound l y hy

theorem bound_def {l : IR.Label} {b : Block} (hb : (pre f).block l = some b) {i : Nat} {ins : Inst}
    (hi : b.body[i]? = some ins) {y : ATemp} (hy : y ∈ ins.defs) : y.2.idx < (cf f).N :=
  bound_vars h hb (by
    simp only [Block.vars, List.mem_append, List.mem_flatMap]
    exact .inl (.inr ⟨ins, List.mem_of_getElem? hi, .inr hy⟩))

theorem bound_use {l : IR.Label} {b : Block} (hb : (pre f).block l = some b) {i : Nat} {y : ATemp}
    (hy : (∃ ins, b.body[i]? = some ins ∧ y ∈ ins.uses) ∨
      (i = b.body.length ∧ (y ∈ b.term.uses ∨ ∃ e ∈ b.term.edges, y ∈ (cf f).phiOf e.target))) :
    y.2.idx < (cf f).N := by
  rcases hy with ⟨ins, hi, hy⟩ | ⟨_, hy | ⟨e, _, hy⟩⟩
  · exact bound_vars h hb (by
      simp only [Block.vars, List.mem_append, List.mem_flatMap]
      exact .inl (.inr ⟨ins, List.mem_of_getElem? hi, .inl hy⟩))
  · exact bound_vars h hb (by simp [Block.vars, hy])
  · exact (good f h).phiBound _ y hy

end Output

/-! ### Floating temporaries -/

/-- **The floating temporaries of `f` are in SSA form**: each has at most
one definition site, and if it has one, the site dominates the
temporary's uses in blocks reachable from the entry (the conditions of
`Cfg.Ssa` for floating temporaries only). -/
structure FloatSsaF (f : Func) : Prop where
  oneDef : ∀ x l pos l' pos', x.1.isFlt = true → DefAt f x l pos → DefAt f x l' pos' → l = l' ∧ pos = pos'
  dom : ∀ x l i l' pos, x.1.isFlt = true → Reachable f l → UseAt f x l i → DefAt f x l' pos →
    (l' = l ∧ Before pos i) ∨ (l' ≠ l ∧ Dominates f l' l)

/-- The floating temporaries of every function of `g` are in SSA form. -/
def FloatSsa (g : Cfg.Unit) : Prop := ∀ f ∈ g.funcs, FloatSsaF f

/-! ### One definition -/

section OneDef

variable {f : Func} (h : ok f = true)
include h

/-- A definition site of the output: a version `k` of a temporary `y` of
the input, with `k` from the site. -/
theorem defAt_ver {x : ATemp} {l : IR.Label} {pos : Option Nat} (hd : DefAt (func f) x l pos) :
    ∃ b, (pre f).block l = some b ∧ ∃ y k, x = verT (cf f).N y k ∧ y.2.idx < (cf f).N ∧
      ((pos = none ∧ y ∈ b.params ++ (cf f).phiOf l ∧ k = ((cf f).env l).get y) ∨
        (pos = none ∧ l = (pre f).entry ∧ (pre f).resParam = some y ∧ k = 0) ∨
        ∃ i ins, pos = some i ∧ b.body[i]? = some ins ∧ y ∈ ins.defs ∧
          k = if y.1.isFlt then 0 else defK ((cf f).baseOf l + i)) := by
  cases pos with
  | none =>
    obtain ⟨b, hb, ⟨y, hy, rfl⟩ | ⟨hl, hr⟩⟩ := (defAt_none h).mp hd
    · exact ⟨b, hb, y, _, rfl, bound_param h hb hy, .inl ⟨rfl, hy, rfl⟩⟩
    · exact ⟨b, hb, x, 0, by simp [verT, ver], bound_res h hr, .inr (.inl ⟨rfl, hl, hr, rfl⟩)⟩
  | some i =>
    obtain ⟨b, hb, ins, hi, y, hy, rfl⟩ := (defAt_some h).mp hd
    exact ⟨b, hb, y, _, rfl, bound_def h hb hi hy, .inr (.inr ⟨i, ins, rfl, hi, hy, rfl⟩)⟩

/-- A floating temporary's sites in the output are its sites in the input. -/
theorem defAt_flt {x : ATemp} {l : IR.Label} {pos : Option Nat} (hd : DefAt (func f) x l pos)
    (hx : x.1.isFlt = true) :
    ∃ y, x = verT (cf f).N y 0 ∧ y.2.idx < (cf f).N ∧ y.1 = x.1 ∧ DefAt (pre f) y l pos := by
  obtain ⟨b, hb, y, k, rfl, hyN, hs⟩ := defAt_ver h hd
  have hy : y.1.isFlt = true := hx
  rcases hs with ⟨rfl, hm, rfl⟩ | ⟨rfl, rfl, hr, rfl⟩ | ⟨i, ins, rfl, hi, hm, rfl⟩
  · have hk : ((cf f).env l).get y = 0 := by simp [Env.get, hy]
    refine ⟨y, by rw [hk], hyN, rfl, b, hb, .inl ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact hm
    · have := phi_noflt h l y hm; rw [hy] at this; cases this
  · exact ⟨y, rfl, hyN, rfl, b, hb, .inr ⟨rfl, hr⟩⟩
  · exact ⟨y, by simp [hy], hyN, rfl, b, hb, ins, hi, hm⟩

theorem useAt_flt {x : ATemp} {l : IR.Label} {i : Nat} (hu : UseAt (func f) x l i) (hx : x.1.isFlt = true) :
    ∃ y, x = verT (cf f).N y 0 ∧ y.2.idx < (cf f).N ∧ UseAt (pre f) y l i := by
  obtain ⟨b, hb, y, rfl, hs⟩ := useAt_func h hu
  have hy : y.1.isFlt = true := hx
  have hk : (envAt ((cf f).env l) ((cf f).baseOf l) b.body i).get y = 0 := by simp [Env.get, hy]
  refine ⟨y, by rw [hk], bound_use h hb hs, b, hb, ?_⟩
  rcases hs with hs | ⟨hi, hs | ⟨e, _, hs⟩⟩
  · exact .inl hs
  · exact .inr ⟨hi, hs⟩
  · have := phi_noflt h _ y hs; rw [hy] at this; cases this

theorem baseOf_cf (l : IR.Label) : (cf f).baseOf l = (bases (pre f).blocks).getD l 0 := by
  simp only [Cert.baseOf, (cf_ok h).base]

/-- **One definition site per non-floating temporary.** -/
theorem oneDef_nf {x : ATemp} {l l' : IR.Label} {pos pos' : Option Nat}
    (hd : DefAt (func f) x l pos) (hd' : DefAt (func f) x l' pos') (hx : x.1.isFlt = false) : l = l' ∧ pos = pos' := by
  have hc := cf_ok h
  obtain ⟨b, hb, y, k, rfl, hyN, hs⟩ := defAt_ver h hd
  obtain ⟨b', hb', y', k', he, hyN', hs'⟩ := defAt_ver h hd'
  obtain ⟨rfl, rfl⟩ := verT_inj hyN hyN' he
  have hy : y.1.isFlt = false := hx
  rcases hs with ⟨rfl, hm, rfl⟩ | ⟨rfl, hl, -, rfl⟩ | ⟨i, ins, rfl, hi, hm, rfl⟩ <;>
    rcases hs' with ⟨rfl, hm', hk⟩ | ⟨rfl, hl', -, hk⟩ | ⟨i', ins', rfl, hi', hm', hk⟩
  · exact ⟨hc.puniq l b l' b' hb hb' y hm hm' hy hk, rfl⟩
  · have := hc.pver l b hb y hm hy
    rw [hk] at this; exfalso; omega
  · have := hc.pver l b hb y hm hy
    rw [hk] at this; simp only [hy, Bool.false_eq_true, ↓reduceIte, defK] at this; omega
  · have := hc.pver l' b' hb' y hm' hy
    rw [← hk] at this; exfalso; omega
  · exact ⟨hl.trans hl'.symm, rfl⟩
  · simp only [hy, Bool.false_eq_true, ↓reduceIte, defK] at hk; omega
  · have := hc.pver l' b' hb' y hm' hy
    rw [← hk] at this; simp only [hy, Bool.false_eq_true, ↓reduceIte, defK] at this; omega
  · simp only [hy, Bool.false_eq_true, ↓reduceIte, defK] at hk; omega
  · simp only [hy, Bool.false_eq_true, ↓reduceIte, defK, baseOf_cf h] at hk
    have hl := (pre_ok (okFunc h)).labels
    have hlt : i < b.body.length := (List.getElem?_eq_some_iff.mp hi).1
    have hlt' : i' < b'.body.length := (List.getElem?_eq_some_iff.mp hi').1
    have e : l = l' := fold_bstep_disj _ _ hl (Func.block_mem hb) (Func.block_mem hb') hlt hlt'
      (by rw [← bases_eq]; omega)
    subst e
    exact ⟨rfl, by congr 1; omega⟩

/-- Version 0 of a non-floating temporary is defined only at the entry,
by the temp entry parameter. -/
theorem def_zero {y : ATemp} (hy : y.1.isFlt = false) (hyN : y.2.idx < (cf f).N) {l' : IR.Label}
    {pos : Option Nat} (hd : DefAt (func f) (verT (cf f).N y 0) l' pos) : l' = (pre f).entry ∧ pos = none := by
  obtain ⟨b', hb', y', k, he, hyN', hs⟩ := defAt_ver h hd
  obtain ⟨rfl, rfl⟩ := verT_inj hyN hyN' he
  rcases hs with ⟨_, hm, hk⟩ | ⟨hp, hl, _, _⟩ | ⟨i, ins, _, _, _, hk⟩
  · have := (cf_ok h).pver l' b' hb' y hm hy
    rw [← hk] at this; exfalso; omega
  · exact ⟨hl, hp⟩
  · simp only [hy, Bool.false_eq_true, ↓reduceIte, defK] at hk; omega

/-- **One definition site per temporary.** -/
theorem oneDef_func (hfl : FloatSsaF (pre f)) {x : ATemp} {l l' : IR.Label} {pos pos' : Option Nat}
    (hd : DefAt (func f) x l pos) (hd' : DefAt (func f) x l' pos') : l = l' ∧ pos = pos' := by
  cases hx : x.1.isFlt with
  | false => exact oneDef_nf h hd hd' hx
  | true =>
    obtain ⟨y, rfl, hyN, hy1, hy⟩ := defAt_flt h hd hx
    obtain ⟨y', he, hyN', _, hy'⟩ := defAt_flt h hd' hx
    obtain ⟨rfl, -⟩ := verT_inj hyN hyN' he
    exact hfl.oneDef y l pos l' pos' (by rw [hy1]; exact hx) hy hy'

end OneDef

/-! ### Dominance -/

section Dom

variable {f : Func} (h : ok f = true)
include h

/-- A new parameter's temporary is live at its block and is not one of
the block's parameters. -/
theorem phi_live {l : IR.Label} {y : ATemp} (hy : y ∈ (cf f).phiOf l) :
    ∃ cb, (pre f).block l = some cb ∧ y ∈ liveIn (pre f) l ∧ y ∉ cb.params := by
  have hc := cf_ok h
  cases hb : (pre f).block l with
  | none => rw [hc.nophi l hb] at hy; cases hy
  | some cb =>
    obtain ⟨hnd, hph⟩ := hc.params l cb hb
    exact ⟨cb, rfl, (hph y hy).1, fun hp => (List.nodup_append.mp hnd).2.2 _ hp _ hy rfl⟩

omit h in
/-- Live along an edge: live at the target and not one of its parameters. -/
theorem liveOut_edge {L : IR.Label → List ATemp} {t : Term} {e : Edge} (he : e ∈ t.edges) {cb : Block}
    (hcb : (pre f).block e.target = some cb) {y : ATemp} (hy : y ∈ L e.target) (hyp : y ∉ cb.params) :
    y ∈ liveOut (pre f) L t :=
  mem_liveOut.mpr (.inr (List.mem_flatMap.mpr ⟨e, he, List.mem_filter.mpr ⟨hy, by
    simp only [Func.paramsOf_def, hcb, Option.map_some, Option.getD_some]; simpa using hyp⟩⟩))

theorem bound_live {l : IR.Label} {y : ATemp} (hy : y ∈ liveIn (pre f) l) : y.2.idx < (cf f).N :=
  (good f h).bound y (liveIn_sub _ l y hy)

/-- **Where a block's starting version is defined**: for a non-floating
temporary live at the start of `l`, reached by the path `ls`, if the
version `l`'s environment gives it has a definition site, that site is
`l`'s parameter (or, at the entry, the temp entry parameter) or lies at
a block earlier on the path. (It may have none: version 0 is defined
only by the temp entry parameter.) -/
theorem envSite : ∀ {ls : List IR.Label} {l : IR.Label}, Path (pre f) (pre f).entry ls l →
    ∀ {y : ATemp}, y ∈ liveIn (pre f) l → y.1.isFlt = false → ∀ {l' : IR.Label} {pos : Option Nat},
      DefAt (func f) (verT (cf f).N y (((cf f).env l).get y)) l' pos → (l' = l ∧ pos = none) ∨ l' ∈ ls.tail := by
  have hc := cf_ok h
  have hP := pre_ok (okFunc h)
  intro ls l hp
  induction hp with
  | refl =>
    intro y hy hyf l' pos hd
    obtain ⟨eb, heb, hebp⟩ := hP.entry
    have h0 := hc.eenv eb heb y (by rw [hebp]; exact List.not_mem_nil)
    rw [h0] at hd
    exact .inl (def_zero h hyf (bound_live h hy) hd)
  | @step ls p l hp hs ih =>
    intro y hy hyf l' pos hd
    obtain ⟨pb, hpb, e, he, rfl⟩ := hs
    obtain ⟨cb, hcb, _⟩ := hP.edges p pb (Func.block_mem hpb) e he
    by_cases hm : y ∈ cb.params ++ (cf f).phiOf e.target
    · exact .inl (oneDef_nf h hd ((defAt_none h).mpr ⟨cb, hcb, .inl ⟨y, hm, rfl⟩⟩) hyf)
    · simp only [List.mem_append, not_or] at hm
      have h4 := (good f h).edge p pb hpb e he cb hcb y hy hm.1 hm.2
      rw [h4] at hd
      simp only [List.tail_cons]
      rcases envAfter_cases hyf ((cf f).env p) ((cf f).baseOf p) pb.body with ⟨hk, hnd⟩ | ⟨j, ins, hj, hyd, hk⟩
      · rw [hk] at hd
        have hlp : y ∈ liveIn (pre f) p := liveIn_fix hpb y (live_at pb.body pb.body.length
          (by rw [List.take_of_length_le (Nat.le_refl _)]; exact hnd) (.inr ⟨rfl, liveOut_edge he hcb hy hm.1⟩))
        rcases ih hlp hyf hd with ⟨rfl, _⟩ | ht
        · exact .inr (path_mem hp)
        · exact .inr (List.mem_of_mem_tail ht)
      · rw [hk] at hd
        have hd' : DefAt (func f) (verT (cf f).N y (defK ((cf f).baseOf p + j))) p (some j) :=
          (defAt_some h).mpr ⟨pb, hpb, ins, hj, y, hyd, by simp [hyf]⟩
        obtain ⟨rfl, -⟩ := oneDef_nf h hd hd' hyf
        exact .inr (path_mem hp)

/-- **A definition of a non-floating temporary dominates every reachable
use**, whatever the input's floating temporaries do. -/
theorem dom_nf {x : ATemp} {l : IR.Label} {i : Nat} {l' : IR.Label}
    {pos : Option Nat} (hx : x.1.isFlt = false) (hr : Reachable (func f) l) (hu : UseAt (func f) x l i)
    (hd : DefAt (func f) x l' pos) :
    (l' = l ∧ Before pos i) ∨ (l' ≠ l ∧ Dominates (func f) l' l) := by
  rw [reachable_func h] at hr
  rw [dominates_func h]
  · obtain ⟨b, hb, y, rfl, hs⟩ := useAt_func h hu
    have hyf : y.1.isFlt = false := hx
    rcases envAfter_cases hyf ((cf f).env l) ((cf f).baseOf l) (b.body.take i) with ⟨hk, hnd⟩ | ⟨j, ins, hj, hyd, hk⟩
    · rw [envAt, hk] at hd
      have hlive : y ∈ liveIn (pre f) l := by
        refine liveIn_fix hb y (live_at b.body i hnd ?_)
        rcases hs with hs | ⟨hi, hs | ⟨e, he, hs⟩⟩
        · exact .inl hs
        · exact .inr ⟨hi, mem_liveOut.mpr (.inl hs)⟩
        · obtain ⟨cb, hcb, hl, hp⟩ := phi_live h hs
          exact .inr ⟨hi, liveOut_edge he hcb hl hp⟩
      obtain ⟨ls, hp⟩ := hr
      obtain ⟨ls', hp', hnt⟩ := path_simple ls hp
      rcases envSite h hp' hlive hyf hd with ⟨rfl, rfl⟩ | ht
      · exact .inl ⟨rfl, trivial⟩
      · have hne : l' ≠ l := fun e => hnt (e ▸ ht)
        refine .inr ⟨hne, fun ls'' hp'' => ?_⟩
        rcases envSite h hp'' hlive hyf hd with ⟨e, _⟩ | ht''
        · exact absurd e hne
        · exact List.mem_of_mem_tail ht''
    · rw [List.getElem?_take] at hj
      split at hj
      · rename_i hji
        rw [envAt, hk] at hd
        have hd' : DefAt (func f) (verT (cf f).N y (defK ((cf f).baseOf l + j))) l (some j) :=
          (defAt_some h).mpr ⟨b, hb, ins, hj, y, hyd, by simp [hyf]⟩
        obtain ⟨rfl, rfl⟩ := oneDef_nf h hd hd' hyf
        exact .inl ⟨rfl, hji⟩
      · cases hj


/-- **A definition dominates every reachable use.** -/
theorem dom_func (hfl : FloatSsaF (pre f)) {x : ATemp} {l : IR.Label} {i : Nat} {l' : IR.Label}
    {pos : Option Nat} (hr : Reachable (func f) l) (hu : UseAt (func f) x l i) (hd : DefAt (func f) x l' pos) :
    (l' = l ∧ Before pos i) ∨ (l' ≠ l ∧ Dominates (func f) l' l) := by
  cases hx : x.1.isFlt with
  | false => exact dom_nf h hx hr hu hd
  | true =>
    rw [reachable_func h] at hr
    rw [dominates_func h]
    obtain ⟨y, rfl, hyN, hu'⟩ := useAt_flt h hu hx
    obtain ⟨y', he, hyN', hy1, hd'⟩ := defAt_flt h hd hx
    obtain ⟨rfl, -⟩ := verT_inj hyN hyN' he
    exact hfl.dom y l i l' pos (by rw [hy1]; exact hx) hr hu' hd'

end Dom

/-! ### The added entry -/

section AddEntry

variable {f : Func}

theorem block_addEntry_ne {l : IR.Label} (hl : l ≠ maxLabel f + 1) : (addEntry f).block l = f.block l := by
  simp only [addEntry, Func.block]
  cases hb : f.blocks.lookup l with
  | some b => exact lookup_append_some hb
  | none =>
    rw [lookup_append_none hb]
    have : (l == maxLabel f + 1) = false := by simpa using hl
    simp [List.lookup, this]

theorem block_addEntry_new : (addEntry f).block (maxLabel f + 1) = some (entryBlock f) := by
  simp only [addEntry, Func.block]
  rw [lookup_append_none (block_fresh f)]; simp [entryBlock]

/-- A site of the added entry's function: a site of `f` other than
`f`'s entry's parameter site, or the temp entry parameter's, which moves
from `f`'s entry (whose block has no parameters) to the added one. -/
theorem defAt_addEntry (hf : FuncOk f) {y : ATemp} {l : IR.Label} {pos : Option Nat}
    (hd : DefAt (addEntry f) y l pos) :
    (l ≠ maxLabel f + 1 ∧ (l = f.entry → pos ≠ none) ∧ DefAt f y l pos) ∨
      (l = maxLabel f + 1 ∧ pos = none ∧ DefAt f y f.entry none) := by
  obtain ⟨eb, heb, hebp⟩ := hf.entry
  by_cases hl : l = maxLabel f + 1
  · subst hl
    cases pos with
    | none =>
      obtain ⟨b, hb, hy | ⟨-, hr⟩⟩ := hd
      · rw [block_addEntry_new] at hb; cases hb; simp [entryBlock] at hy
      · exact .inr ⟨rfl, rfl, eb, heb, .inr ⟨rfl, hr⟩⟩
    | some i =>
      obtain ⟨b, hb, ins, hi, _⟩ := hd
      rw [block_addEntry_new] at hb; cases hb; simp [entryBlock] at hi
  · refine .inl ⟨hl, ?_, ?_⟩
    · rintro rfl rfl
      obtain ⟨b, hb, hy | ⟨he, _⟩⟩ := hd
      · rw [block_addEntry_ne hl, heb] at hb; cases hb; rw [hebp] at hy; cases hy
      · exact hl he
    · cases pos with
      | none =>
        obtain ⟨b, hb, hy | ⟨he, _⟩⟩ := hd
        · exact ⟨b, by rwa [block_addEntry_ne hl] at hb, .inl hy⟩
        · exact absurd he hl
      | some i => obtain ⟨b, hb, hy⟩ := hd; exact ⟨b, by rwa [block_addEntry_ne hl] at hb, hy⟩

theorem useAt_addEntry {y : ATemp} {l : IR.Label} {i : Nat} (hu : UseAt (addEntry f) y l i) :
    l ≠ maxLabel f + 1 ∧ UseAt f y l i := by
  obtain ⟨b, hb, hs⟩ := hu
  by_cases hl : l = maxLabel f + 1
  · subst hl
    rw [block_addEntry_new] at hb; cases hb
    rcases hs with ⟨ins, hi, _⟩ | ⟨_, hy⟩
    · simp [entryBlock] at hi
    · simp [entryBlock, Term.uses, Edge.uses] at hy
  · exact ⟨hl, b, by rwa [block_addEntry_ne hl] at hb, hs⟩

theorem path_block (hf : FuncOk f) : ∀ {ls : List IR.Label} {l : IR.Label}, Path f f.entry ls l →
    ∃ b, f.block l = some b
  | _, _, .refl => let ⟨eb, heb, _⟩ := hf.entry; ⟨eb, heb⟩
  | _, _, .step _ ⟨qb, hqb, e, he, het⟩ => by
    obtain ⟨cb, hcb, _⟩ := hf.edges _ qb (Func.block_mem hqb) e he
    exact ⟨cb, het ▸ hcb⟩

/-- A path from the added entry: the entry alone, or a path of `f`
after it. -/
theorem path_addEntry (hf : FuncOk f) : ∀ {ls : List IR.Label} {l : IR.Label},
    Path (addEntry f) (maxLabel f + 1) ls l →
      (l = maxLabel f + 1 ∧ ls = [maxLabel f + 1]) ∨ ∃ ls', Path f f.entry ls' l ∧ ls = ls' ++ [maxLabel f + 1]
  | _, _, .refl => .inl ⟨rfl, rfl⟩
  | _, _, .step hp ⟨qb, hqb, e, he, het⟩ => by
    rcases path_addEntry hf hp with ⟨rfl, rfl⟩ | ⟨ls', hp', rfl⟩
    · rw [block_addEntry_new] at hqb; cases hqb
      simp only [entryBlock, Term.edges, List.mem_singleton] at he
      subst he; subst het
      exact .inr ⟨[f.entry], .refl, rfl⟩
    · rename_i _ q
      obtain ⟨pb, hpb⟩ := path_block hf hp'
      have hne : q ≠ maxLabel f + 1 := fun e => by rw [e, block_fresh] at hpb; cases hpb
      rw [block_addEntry_ne hne] at hqb
      exact .inr ⟨_ :: ls', .step hp' ⟨qb, hqb, e, he, het⟩, rfl⟩

/-- **`Ssa.pre` keeps the floating temporaries in SSA form.** -/
theorem floatSsa_pre (hf : FuncOk f) (hfl : FloatSsaF f) : FloatSsaF (pre f) := by
  unfold pre
  split
  · refine ⟨fun x l pos l' pos' hx hd hd' => ?_, ?_⟩
    · rcases defAt_addEntry hf hd with ⟨-, hn, hf1⟩ | ⟨rfl, rfl, hf1⟩ <;>
        rcases defAt_addEntry hf hd' with ⟨-, hn', hf2⟩ | ⟨rfl, rfl, hf2⟩
      · exact hfl.oneDef x l pos l' pos' hx hf1 hf2
      · obtain ⟨e, ep⟩ := hfl.oneDef x l pos f.entry none hx hf1 hf2; exact absurd ep (hn e)
      · obtain ⟨e, ep⟩ := hfl.oneDef x l' pos' f.entry none hx hf2 hf1; exact absurd ep (hn' e)
      · exact ⟨rfl, rfl⟩
    intro x l i l' pos hx hr hu hd
    obtain ⟨hl, hu⟩ := useAt_addEntry hu
    obtain ⟨ls, hp⟩ := hr
    have hr' : Reachable f l := by
      rcases path_addEntry hf hp with ⟨e, _⟩ | ⟨ls', hp', _⟩
      · exact absurd e hl
      · exact ⟨ls', hp'⟩
    rcases defAt_addEntry hf hd with ⟨-, -, hd⟩ | ⟨rfl, -, -⟩
    · rcases hfl.dom x l i l' pos hx hr' hu hd with h | ⟨hne, hdom⟩
      · exact .inl h
      · refine .inr ⟨hne, fun ls hp => ?_⟩
        rcases path_addEntry hf hp with ⟨e, _⟩ | ⟨ls', hp', rfl⟩
        · exact absurd e hl
        · exact List.mem_append_left _ (hdom ls' hp')
    · refine .inr ⟨fun e => hl e.symm, fun ls hp => ?_⟩
      rcases path_addEntry hf hp with ⟨e, _⟩ | ⟨ls', _, rfl⟩
      · exact absurd e hl
      · exact List.mem_append_right _ (List.mem_singleton_self _)
  · exact hfl

end AddEntry

/-! ### The theorem -/

/-- **A constructed function is in SSA form.** -/
theorem func_ssa {f : Func} (hf : FuncOk f) (hnd : ∀ lb ∈ f.blocks, lb.2.params.Nodup) (hfl : FloatSsaF f) :
    Cfg.Ssa (func f) := by
  have h := ok_of hf hnd
  have hflp := floatSsa_pre hf hfl
  refine ⟨func_ok hf, ?_, fun _ _ _ _ _ hd hd' => oneDef_func h hflp hd hd',
    fun _ _ _ _ _ hr hu hd => dom_func h hflp hr hu hd⟩
  intro l b hb
  rw [func_block h, Option.map_eq_some_iff] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  exact rwBlock_params_nodup h (Func.block_mem hb0)

/-- **A constructed function is in SSA form of its non-floating
temporaries**, with no premise on its floating ones. -/
theorem func_ssaInt {f : Func} (hf : FuncOk f) (hnd : ∀ lb ∈ f.blocks, lb.2.params.Nodup) :
    Cfg.SsaIntF (func f) := by
  have h := ok_of hf hnd
  refine ⟨func_ok hf, ?_, fun _ _ _ _ _ hx hd hd' => oneDef_nf h hd hd' hx,
    fun _ _ _ _ _ hx hr hu hd => dom_nf h hx hr hu hd⟩
  intro l b hb
  rw [func_block h, Option.map_eq_some_iff] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  exact rwBlock_params_nodup h (Func.block_mem hb0)

/-- **SSA construction's output is in SSA form of its non-floating
temporaries** (docs/design/OPT.md, section 2.3; M2): for a well-formed
unit with distinct block parameters, with no premise on the floating
temporaries (`construct_ssa` asks `FloatSsa` for full SSA form). -/
theorem construct_ssaInt {g : Cfg.Unit} (hok : Cfg.Ok g)
    (hnd : ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup) : Cfg.SsaInt (ssa g) := by
  intro F hF
  simp only [ssa, List.mem_map] at hF
  obtain ⟨f, hf, rfl⟩ := hF
  exact func_ssaInt (hok f hf) (hnd f hf)

/-- **SSA construction's output is in SSA form** (docs/design/SSA.md,
3.3): for a well-formed unit with distinct block parameters whose
floating temporaries are in SSA form. -/
theorem construct_ssa {g : Cfg.Unit} (hok : Cfg.Ok g)
    (hnd : ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup) (hfl : FloatSsa g) : Cfg.Unit.Ssa (ssa g) := by
  intro F hF
  simp only [ssa, List.mem_map] at hF
  obtain ⟨f, hf, rfl⟩ := hF
  exact func_ssa (hok f hf) (hnd f hf) (hfl f hf)

end VerifiedCC.Proof.Ssa
