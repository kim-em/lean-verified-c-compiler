/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Ssa.Consistent

/-!
# The relation of construction's simulation

docs/design/SSA.md, section 3.3. An activation of the constructed
function `Ssa.func f` and one of `f` are related (`RunAt`) at a point of
a block `l` of `f₀ = Ssa.pre f` reached after the instructions `pre`,
with `σ` the certificate's environment of `l` replayed over `pre`: the
output's remaining code is the rewriting of the input's from `σ`, and
`ρ' (σ x) = ρ x` for every temporary `x` live at that point. A suspended
activation (`SuspAt`) likewise after its call, for every live temporary
other than the call's destination. At a fresh entry (`StartAt`), the
output runs the added block's jump and the input the entry block, both
with the same temporaries (`Cfg.Temps.start`: every temporary
indeterminate but a temp entry parameter, which is its own version 0,
`Consistent.eenv`).

The construction may be applied to some functions only (`Mix`: every
function the output units' lookup finds, `funcIn`, is `Ssa.func f` where
`En u f` for the input's `f`, and `f` itself elsewhere, as a pass applies
it to the functions it changes). An
activation of a function left as it is runs the same code with the same
temporaries on both sides (`SR.runId`, `FrRel.internalId`,
`FrRel.pendingId`).
-/

namespace VerifiedCC.Proof.Ssa

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Ssa
open VerifiedCC.Compile (ssa)

/-! ### Environments along a body -/

theorem envAfter_append : ∀ (σ : Env) (n : Nat) (xs ys : List Inst),
    envAfter σ n (xs ++ ys) = envAfter (envAfter σ n xs) (n + xs.length) ys
  | _, _, [], _ => rfl
  | σ, n, i :: xs, ys => by
    simp only [List.cons_append, envAfter, List.length_cons]
    rw [envAfter_append]; congr 1; omega

theorem envAfter_single (σ : Env) (n : Nat) (i : Inst) : envAfter σ n [i] = updEnv σ n i := rfl

theorem get_insert_ne {σ : Env} {x y : ATemp} {k : Nat} (h : x ≠ y) : Env.get (σ.insert x k) y = σ.get y := by
  simp only [Env.get]
  split
  · rfl
  · rw [Std.HashMap.getD_insert]; simp [h]

theorem get_insert_self {σ : Env} {x : ATemp} {k : Nat} : Env.get (σ.insert x k) x = if x.1.isFlt then 0 else k := by
  simp only [Env.get]; split <;> simp

theorem get_updEnv_ne {σ : Env} {n : Nat} {i : Inst} {y : ATemp} (h : y ∉ i.defs) :
    (updEnv σ n i).get y = σ.get y := by
  cases i with
  | op i =>
    simp only [Inst.defs] at h
    simp only [updEnv]
    split
    · next x hx => rw [hx] at h; exact get_insert_ne (fun e => h (by subst e; simp))
    · rfl
  | alloc _ => rfl
  | free _ => rfl
  | dynAlloc => rfl
  | alloca x e =>
    simp only [Inst.defs] at h
    exact get_insert_ne (fun e => h (by subst e; simp))
  | callMem x _ _ _ _ _ =>
    simp only [Inst.defs] at h
    exact get_insert_ne (fun e => h (by subst e; simp))
  | endFull => rfl

/-! ### The units -/

/-- A function constructed if `p`, else left as it is. -/
def swF (p : Bool) (f : Func) : Func := if p then func f else f

@[simp] theorem swF_true (f : Func) : swF true f = func f := rfl
@[simp] theorem swF_false (f : Func) : swF false f = f := rfl
@[simp] theorem swF_va (p : Bool) (f : Func) : (swF p f).va = f.va := by cases p <;> rfl
theorem swF_slotDecl (p : Bool) (f : Func) : (swF p f).slotDecl = f.slotDecl := by cases p <;> rfl
@[simp] theorem swF_tables (p : Bool) (f : Func) : (swF p f).tables = f.tables := by cases p <;> rfl
@[simp] theorem swF_paramTys (p : Bool) (f : Func) : (swF p f).paramTys = f.paramTys := by cases p <;> rfl
@[simp] theorem swF_abiParams (p : Bool) (f : Func) : (swF p f).abiParams = f.abiParams := by cases p <;> rfl

/-- **Output units constructed where `En` says**: the same symbols and
declarations, and each function found in a unit `u` is `Ssa.func f`
where `En u f`, and `f` itself elsewhere. -/
structure Mix (En : Nat → Func → Bool) (gs gs' : List Cfg.Unit) : Prop where
  syms : syms gs' = syms gs
  decls : gs'.map (·.decls) = gs.map (·.decls)
  funcIn : ∀ u sym, funcIn gs' u sym = (funcIn gs u sym).map fun fn => swF (En u fn) fn

theorem Mix.resolve {En : Nat → Func → Bool} {gs gs' : List Cfg.Unit} (h : Mix En gs gs') :
    Cfg.resolve gs' = Cfg.resolve gs := by
  funext u r; simp only [Cfg.resolve, h.syms]

theorem syms_ssa (gs : List Cfg.Unit) : syms (gs.map ssa) = syms gs := by
  simp only [syms, List.zipIdx_map, List.flatMap_map]
  rfl

theorem resolve_ssa (gs : List Cfg.Unit) : resolve (gs.map ssa) = resolve gs := by
  funext u r; simp only [resolve, syms_ssa]

theorem decls_ssa (gs : List Cfg.Unit) : (gs.map ssa).map (·.decls) = gs.map (·.decls) := by
  simp [ssa, Function.comp_def]

theorem funcIn_ssa (gs : List Cfg.Unit) (u : Nat) (sym : String) :
    funcIn (gs.map ssa) u sym = (funcIn gs u sym).map func := by
  simp only [funcIn, List.getElem?_map]
  cases gs[u]? with
  | none => rfl
  | some U => simp [ssa, List.find?_map, Function.comp_def, func]

/-- Construction of every function is a `Mix`. -/
theorem mix_ssa (gs : List Cfg.Unit) : Mix (fun _ _ => true) gs (gs.map ssa) :=
  ⟨syms_ssa gs, decls_ssa gs, fun u sym => by rw [funcIn_ssa]; rfl⟩

/-! ### The relation -/

/-- The certificate of `f`'s construction. -/
abbrev cf (f : Func) : Cert := cert (pre f)

/-- The environment at block `l` of `pre f` after the instructions `done`. -/
abbrev σAt (f : Func) (l : Label) (done : List Inst) : Env :=
  envAfter ((cf f).env l) ((cf f).baseOf l) done

/-- Activations of `Ssa.func f` and of `f`: equal but for temporaries and code. -/
structure Same (a' a : Act) : Prop where
  unit : a'.unit = a.unit
  slots : a'.slots = a.slots
  live : a'.live = a.live
  fn : a'.fn = func a.fn
  ok : ok a.fn = true
  va : a'.va = a.va
  /-- The result objects (`Act.tmps`), which a return frees. -/
  tmps : a'.tmps = a.tmps

/-- Related activations interpret types with the same tables. -/
theorem Same.tables {a' a : Act} (h : Same a' a) : a'.fn.tables = a.fn.tables := by rw [h.fn]; rfl

/-- Running activations at a point of block `l` of `pre a.fn`, after the
instructions `done`. -/
structure RunAt (a' : Act) (body' : List Inst) (term' : Term) (a : Act) (body : List Inst) (term : Term)
    (l : Label) (b : Block) (done : List Inst) : Prop where
  same : Same a' a
  blk : (pre a.fn).block l = some b
  ebody : b.body = done ++ body
  eterm : b.term = term
  cbody : body' = rwBody (cf a.fn).N (σAt a.fn l done) ((cf a.fn).baseOf l + done.length) body
  cterm : term' = rwTerm (cf a.fn).N (cf a.fn).phiOf (σAt a.fn l b.body) term
  temps : ∀ x ∈ liveBefore (pre a.fn) (liveIn (pre a.fn)) body term,
    a'.temps (verT (cf a.fn).N x ((σAt a.fn l done).get x)) = a.temps x

def RunRel (a' : Act) (body' : List Inst) (term' : Term) (a : Act) (body : List Inst) (term : Term) : Prop :=
  ∃ l b done, RunAt a' body' term' a body term l b done

/-- Suspended activations, after a call (the last of `done`) with
destination `dst`. -/
structure SuspAt (a' : Act) (dst' : Option ATemp) (body' : List Inst) (term' : Term) (a : Act)
    (dst : Option ATemp) (body : List Inst) (term : Term) (l : Label) (b : Block) (done : List Inst) : Prop where
  same : Same a' a
  blk : (pre a.fn).block l = some b
  ebody : b.body = done ++ body
  eterm : b.term = term
  dvar : ∀ x, dst = some x → x ∈ (pre a.fn).vars
  edst : dst' = dst.map fun x => verT (cf a.fn).N x ((σAt a.fn l done).get x)
  cbody : body' = rwBody (cf a.fn).N (σAt a.fn l done) ((cf a.fn).baseOf l + done.length) body
  cterm : term' = rwTerm (cf a.fn).N (cf a.fn).phiOf (σAt a.fn l b.body) term
  temps : ∀ x ∈ liveBefore (pre a.fn) (liveIn (pre a.fn)) body term, dst ≠ some x →
    a'.temps (verT (cf a.fn).N x ((σAt a.fn l done).get x)) = a.temps x

def SuspRel (a' : Act) (dst' : Option ATemp) (body' : List Inst) (term' : Term) (a : Act)
    (dst : Option ATemp) (body : List Inst) (term : Term) : Prop :=
  ∃ l b done, SuspAt a' dst' body' term' a dst body term l b done

/-- A fresh activation whose function has an added entry: the output at
the added block's jump, the input at its entry block. -/
structure StartAt (a' : Act) (body' : List Inst) (term' : Term) (a : Act) (body : List Inst) (term : Term) :
    Prop where
  same : Same a' a
  temps : a'.temps = a.temps
  ne : (pre a.fn).entry ≠ a.fn.entry
  pblk : (pre a.fn).block (pre a.fn).entry = some (entryBlock a.fn)
  src : ∃ eb, a.fn.block a.fn.entry = some eb ∧ eb.body = body ∧ eb.term = term
  cbody : body' = []
  cterm : term' = (rwBlock (cf a.fn) (pre a.fn).entry (entryBlock a.fn)).term

inductive FrRel : Frame → Frame → Prop
  | internal {a' dst' body' term' a dst body term} : SuspRel a' dst' body' term' a dst body term →
      FrRel (.internal dst' body' term' a') (.internal dst body term a)
  | pending {f args hist rt a' dst' body' term' a dst body term} : SuspRel a' dst' body' term' a dst body term →
      FrRel (.pending f args hist rt dst' body' term' a') (.pending f args hist rt dst body term a)
  /-- A suspended activation of a function left as it is. -/
  | internalId {dst body term a} : FrRel (.internal dst body term a) (.internal dst body term a)
  | pendingId {f args hist rt dst body term a} :
      FrRel (.pending f args hist rt dst body term a) (.pending f args hist rt dst body term a)

inductive StkRel : List Frame → List Frame → Prop
  | nil : StkRel [] []
  | cons {f' f s' s} : FrRel f' f → StkRel s' s → StkRel (f' :: s') (f :: s)

/-- Related states (output, input), the index 1 at an added entry. -/
inductive SR : Nat → State → State → Prop
  | run {a' body' term' stk' a body term stk m} : RunRel a' body' term' a body term → StkRel stk' stk →
      SR 0 (.run body' term' a' stk' m) (.run body term a stk m)
  | start {a' body' term' stk' a body term stk m} : StartAt a' body' term' a body term → StkRel stk' stk →
      SR 1 (.run body' term' a' stk' m) (.run body term a stk m)
  /-- An activation of a function left as it is: the same code and
  temporaries. -/
  | runId {body term a stk' stk m} : StkRel stk' stk → SR 0 (.run body term a stk' m) (.run body term a stk m)
  | wait {stk' stk m} : StkRel stk' stk → SR 0 (.wait stk' m) (.wait stk m)
  | wrong : SR 0 .wrong .wrong
  | envWrong : SR 0 .envWrong .envWrong
  | halted : SR 0 .halted .halted
  | trapped : SR 0 .trapped .trapped
  | refused : SR 0 .refused .refused

/-! ### Stacks -/

theorem recordEv_rel {stk' stk : List Frame} (h : StkRel stk' stk) (ev : C.Event) :
    StkRel (recordEv stk' ev) (recordEv stk ev) := by
  induction h with
  | nil => exact .nil
  | cons hf hs ih =>
    cases hf with
    | internal h => exact .cons (.internal h) ih
    | pending h => exact .cons (.pending h) hs
    | internalId => exact .cons .internalId ih
    | pendingId => exact .cons .pendingId hs

theorem contractOK_rel {E : C.EnvSpec} {log : List C.Event} {V : C.Mem} {stk' stk : List Frame}
    (h : StkRel stk' stk) (ev : C.Event) : ContractOK E log V stk' ev ↔ ContractOK E log V stk ev := by
  cases h with
  | nil => exact Iff.rfl
  | cons hf _ => cases hf <;> exact Iff.rfl

theorem notInternal_rel {stk' stk : List Frame} (h : StkRel stk' stk) :
    (∀ dst body term a stk'', stk' ≠ .internal dst body term a :: stk'') ↔
      (∀ dst body term a stk'', stk ≠ .internal dst body term a :: stk'') := by
  cases h with
  | nil => simp
  | cons hf _ =>
    cases hf with
    | internal _ | internalId => exact ⟨fun h => (h _ _ _ _ _ rfl).elim, fun h => (h _ _ _ _ _ rfl).elim⟩
    | pending _ | pendingId => simp

theorem notPending_rel {stk' stk : List Frame} (h : StkRel stk' stk) :
    (∀ f args hist rt dst body term a stk'', stk' ≠ .pending f args hist rt dst body term a :: stk'') ↔
      (∀ f args hist rt dst body term a stk'', stk ≠ .pending f args hist rt dst body term a :: stk'') := by
  cases h with
  | nil => simp
  | cons hf _ =>
    cases hf with
    | internal _ | internalId => simp
    | pending _ | pendingId => exact ⟨fun h => (h _ _ _ _ _ _ _ _ _ rfl).elim, fun h => (h _ _ _ _ _ _ _ _ _ rfl).elim⟩

theorem pendingRt_rel {stk' stk : List Frame} (h : StkRel stk' stk) (P : Option AbiTy → Prop) :
    (∃ f args hist rt dst body term a stk'', stk' = .pending f args hist rt dst body term a :: stk'' ∧ P rt) ↔
      (∃ f args hist rt dst body term a stk'', stk = .pending f args hist rt dst body term a :: stk'' ∧ P rt) := by
  cases h with
  | nil => simp
  | cons hf _ =>
    cases hf with
    | internal _ | internalId => simp
    | pending _ | pendingId => simp

/-! ### Calls into the units -/

variable {En : Nat → Func → Bool} {gs gs' : List Cfg.Unit} (hK : Mix En gs gs')
include hK

theorem callInTarget_mix {m : C.Mem} {fa u : Nat} {fn' : Func} :
    CallInTarget gs' m fa u fn' ↔ ∃ fn, CallInTarget gs m fa u fn ∧ fn' = swF (En u fn) fn := by
  simp only [CallInTarget, hK.funcIn]
  constructor
  · rintro ⟨b, blk, f, h1, h2, h3, h4, h5, h6, h7⟩
    cases hf : funcIn gs u f with
    | none => rw [hf] at h6; cases h6
    | some fn =>
      rw [hf] at h6; cases h6
      exact ⟨fn, ⟨b, blk, f, h1, h2, h3, h4, h5, hf, by simpa using h7⟩, rfl⟩
  · rintro ⟨fn, ⟨b, blk, f, h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩
    exact ⟨b, blk, f, h1, h2, h3, h4, h5, by rw [h6]; rfl, by simpa using h7⟩

theorem callInTarget_ex {m : C.Mem} {fa : Nat} :
    (∃ u fn, CallInTarget gs' m fa u fn) ↔ ∃ u fn, CallInTarget gs m fa u fn := by
  constructor
  · rintro ⟨u, fn', h⟩
    obtain ⟨fn, h, _⟩ := (callInTarget_mix hK).mp h
    exact ⟨u, fn, h⟩
  · rintro ⟨u, fn, h⟩
    exact ⟨u, _, (callInTarget_mix hK).mpr ⟨fn, h, rfl⟩⟩

omit hK in
theorem retShape_rel {stk' stk : List Frame} (h : StkRel stk' stk) (r : Option C.AbiVal) :
    RetShape stk' r ↔ RetShape stk r := by
  cases h with
  | nil => exact Iff.rfl
  | cons hf _ =>
    cases hf <;> rcases r with _ | ((_ | _) | (_ | _) | _ | _) <;> simp [RetShape]

theorem callInShape_rel {m : C.Mem} {fa : Nat} {args : List C.AbiVal} :
    CallInShape gs' m fa args ↔ CallInShape gs m fa args := by
  unfold CallInShape
  rw [callInTarget_ex hK]
  constructor
  · rintro (h | ⟨u, fn', h1, h2⟩)
    · exact .inl h
    · obtain ⟨fn, h4, rfl⟩ := (callInTarget_mix hK).mp h1
      exact .inr ⟨u, fn, h4, by simpa using h2⟩
  · rintro (h | ⟨u, fn, h1, h2⟩)
    · exact .inl h
    · exact .inr ⟨u, _, (callInTarget_mix hK).mpr ⟨fn, h1, rfl⟩, by simpa using h2⟩

theorem envViolation_rel {E : C.EnvSpec} {log : List C.Event} {stk' stk : List Frame} (h : StkRel stk' stk)
    (m : C.Mem) (ev : C.Event) : EnvViolation gs' E log stk' m ev ↔ EnvViolation gs E log stk m ev := by
  cases ev with
  | extRet r ops =>
    simp only [EnvViolation]
    refine and_congr (retShape_rel h r) (or_congr Iff.rfl (exists_congr fun m₁ => and_congr Iff.rfl ?_))
    exact or_congr (notPending_rel h) (or_congr (not_congr (contractOK_rel h _)) (or_congr (pendingRt_rel h _) Iff.rfl))
  | callIn f args ops =>
    simp only [EnvViolation, callInShape_rel hK, contractOK_rel h, callInTarget_ex hK]
    refine or_congr Iff.rfl (exists_congr fun m₁ => and_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl
      (or_congr Iff.rfl (or_congr ?_ Iff.rfl)))))
    constructor
    · rintro ⟨u, fn', h2, h3⟩
      obtain ⟨fn, h4, rfl⟩ := (callInTarget_mix hK).mp h2
      exact ⟨u, fn, h4, by simpa using h3⟩
    · rintro ⟨u, fn, h2, h3⟩
      exact ⟨u, _, (callInTarget_mix hK).mpr ⟨fn, h2, rfl⟩, by simpa using h3⟩
  | exit s ops => simp only [EnvViolation]; rw [contractOK_rel h]
  | abort ops => simp only [EnvViolation]; rw [contractOK_rel h]
  | envStep ops =>
    simp only [EnvViolation]
    rw [notPending_rel h, contractOK_rel h]
  | _ => simp [EnvViolation]

end VerifiedCC.Proof.Ssa
