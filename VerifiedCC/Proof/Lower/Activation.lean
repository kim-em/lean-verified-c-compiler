/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CatchUp
import VerifiedCC.Proof.Lower.SimAlloc
import VerifiedCC.Proof.CStep.ResDestSteps

/-!
# The match relation, activations

`ActR ps us P a a'`: the `Lc` activation `a'` runs the lowering of the
C activation `a`'s function, of unit `P` (`ps[a.unit]`): the same unit,
the lowered definition (`Lower.func`), the current slot instances the
blocks of the C activation's objects (`SlotR`), and the slot
declarations describing the C function's objects (`SlotsOK`). Of the
temporaries it says only that, when the C activation has a result
object, `resTemp` holds its address (`ActRAt.resVal`); the expression
match (`MR`) says what the others hold.

* `ActR.atomR`: a related activation gives the expression match's
  evaluation context its atoms (`AtomR`): slots are the C locals
  (`SlotR`), symbols resolve to the C semantics' blocks (`resolve_refOfAt`,
  `resolve_strAt`).
* `ActR` survives what the lowered code does to an activation other
  than entering and leaving scopes: setting temporaries (`ActRAt.temps`,
  `ActRAt.setDst`, keeping `resTemp` when there is a result object), and a scope's allocation where the C block's allocation
  binds the same blocks (`ActRAt.alloc`, from `block_step`).
* **Entry** (`bindParams_lc`, `bindParams_c`): binding the parameters
  of a lowered function allocates and stores what the C semantics'
  `BindParams` allocates and initialises, when each parameter is bound as
  the lowering binds it (`ParamOK`: its slot, the type the caller passes
  converting at entry as its declared type, its access chunk and alignment those of the slot)
  and each argument is its own value at entry (`entryVal`, `EntryId`).
  `actR_entry` relates the activations entering a definition and its
  lowering.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

variable {bf : Bool}

/-! ### Activations -/

/-- The lowered activation `a'` runs the lowering of the C activation
`a`'s function, of unit `P` (with `fl`, its lowering with the floats
slice). -/
structure ActRAt (fl : Bool) (ps : List Program) (us : List Lc.Unit) (P : Program) (a : C.Act) (a' : Lc.Act) : Prop where
  prog : ps[a.unit]? = some P
  unit : a'.unit = a.unit
  fn : Lower.func Target.x86_64_linux P.view a.fn a.body fl = .ok a'.fn
  slots : SlotR (funcCtx Target.x86_64_linux P a.body).E.slotOf a'.slots a.locals
  ok : SlotsOK Target.x86_64_linux P.composites P.enums (funcCtx Target.x86_64_linux P a.body).E.slotOf a'.fn.slots a
  /-- The variadic frame is C's (`Lc.Act.va`, `C.Act.va`): what the
  lowered `vaStart` writes is what `Red.vaStart` writes. -/
  va : a'.va = a.va
  /-- The C activation has a result object (`C.Act.resDest`) exactly
  when its function returns its result in memory (`C.retInMem`), so is
  lowered by `funcMem` (`func_eq_mem`); without one, by `funcScalar`
  (`func_eq_scalar`). -/
  res : C.retInMem Target.x86_64_linux P.composites P.enums a.fn.type.ret.ty = a.resDest.isSome
  /-- `resTemp`, the temp entry parameter of `Lower.funcMem`, holds the
  address of the result object, for the whole body. -/
  resVal : ∀ p, a.resDest = some p → a'.temps ⟨.ptr, Lower.resTemp⟩ = .ptr p
  /-- No result object of a `callMem` is pending (`Lc.Act.tmps`): the
match covers no such call yet (Quake Q5 PR C2-low-1b links them to C's
`ExprCont.tmps` and activation base). -/
  tmps : a'.tmps = []

/-- An activation without a result object runs a function whose result
is not returned in memory. -/
theorem ActRAt.scalar_of_none {fl ps us P a a'} (hr : ActRAt fl ps us P a a') (h : a.resDest = none) :
    C.retInMem Target.x86_64_linux P.composites P.enums a.fn.type.ret.ty = false := by
  rw [hr.res, h]; rfl

/-- The lowered function's object tables, in the activation's unit, give
the C semantics' declared types. -/
theorem declTy_of_func {ps : List Program} [Profiles ps] {P : Program} {u : Nat} {d : FunctionDecl}
    {body : FunctionBody} {fl : Bool} {fn : Lc.Func} (hP : ps[u]? = some P)
    (hf : Lower.func Target.x86_64_linux P.view d body fl = .ok fn) (t : QualType) :
    fn.tables.declTy u t = (srcL ps).declTy u t := by
  rw [func_tables hf]
  simp only [ObjTables.declTy, C.Linked.declTy, C.Linked.comps, C.Linked.enums, srcL, hP]

theorem ActRAt.declTy {fl : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {P : Program}
    {a : C.Act} {a' : Lc.Act} (hr : ActRAt fl ps us P a a') (t : QualType) :
    a'.fn.tables.declTy a'.unit t = (srcL ps).declTy a.unit t := by
  rw [hr.unit]; exact declTy_of_func hr.prog hr.fn t

/-- `ActRAt` without the floats slice. -/
abbrev ActR := ActRAt false

/-- **Atoms.** A related activation's evaluation context gives the
lowered slots and symbols the C activation's objects and blocks. -/
theorem ActRAt.atomR {am mem : Bool} {fl vo : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} (h : LowersAt ⟨fl, vo, false, am, mem⟩ (Profiles.retained ps) ps us bf)
    {P : Program} {a : C.Act} {a' : Lc.Act} (hr : ActRAt fl ps us P a a') :
    AtomR (funcCtx Target.x86_64_linux P a.body).E (a'.ctx us) (srcL ps) a where
  T := rfl
  LT := rfl
  enums := by simp [C.Linked.enums, srcL, hr.prog]; rfl
  va := hr.va
  slot := fun x s hx => hr.slots x s hx
  sym := fun g ln hl => by
    show Lc.resolve us a'.unit (refOf g ln) = _
    rw [hr.unit]
    exact resolve_refOfAt (T := Target.x86_64_linux) h hr.prog hl
  str := fun s _ hs => by
    show Lc.resolve us a'.unit ⟨s, true⟩ = _
    rw [hr.unit]
    exact resolve_strAt (T := Target.x86_64_linux) h hr.prog hs
  entry := fun _ _ => rfl

theorem ActR.atomR {ps : List Program} [Profiles ps] {us : List Lc.Unit} (h : LowersAt ⟨false, false, false, false, false⟩ (Profiles.retained ps) ps us bf)
    {P : Program} {a : C.Act} {a' : Lc.Act} (hr : ActR ps us P a a') :
    AtomR (funcCtx Target.x86_64_linux P a.body).E (a'.ctx us) (srcL ps) a :=
  ActRAt.atomR h hr

/-- Setting temporaries keeps the relation, if, in an activation with a
result object, it keeps `resTemp`. -/
theorem ActRAt.temps {fl ps us P a a'} (hr : ActRAt fl ps us P a a') (ρ : Cfg.Temps)
    (hρ : ∀ p, a.resDest = some p → ρ ⟨.ptr, Lower.resTemp⟩ = a'.temps ⟨.ptr, Lower.resTemp⟩) :
    ActRAt fl ps us P a { a' with temps := ρ } :=
  ⟨hr.prog, hr.unit, hr.fn, hr.slots, hr.ok, hr.va, hr.res, fun p h => (hρ p h).trans (hr.resVal p h), hr.tmps⟩

/-- So does storing a call's result, in an activation with a result
object in a destination whose index is not `resTemp`'s. -/
theorem ActRAt.setDst {fl ps us P a a'} (hr : ActRAt fl ps us P a a') (dst : Option ATemp) (v : C.Val)
    (hd : ∀ p, a.resDest = some p → ∀ d ∈ dst, d.2.idx ≠ Lower.resTemp.idx) :
    ActRAt fl ps us P a (a'.setDst dst v) := by
  cases dst with
  | none => exact hr
  | some d =>
    refine hr.temps _ fun p hp => ?_
    have hne : (⟨.ptr, Lower.resTemp⟩ : ATemp) ≠ d := fun e => hd p hp d rfl (by subst e; rfl)
    simp [Cfg.Temps.set, hne]

/-- `SlotsOK` reads only the activation's function body. -/
theorem SlotsOK.congr {es : Array LeanCFrontend.Ast.EnumInfo} {T cs slotOf decls} {a a₁ : C.Act} (h : SlotsOK T cs es slotOf decls a)
    (hb : a₁.body = a.body) : SlotsOK T cs es slotOf decls a₁ := by
  refine ⟨h.1, fun x s lv hx hlv => ?_⟩
  have hlv' : a.localVar x = some lv := by unfold C.Act.localVar at hlv ⊢; rwa [hb] at hlv
  rw [hb]; exact h.2 x s lv hx hlv'

/-- Allocating a block's objects keeps the variadic frame. -/
theorem allocLocals_va {L : C.Linked} {a : C.Act} {m : C.Mem} {xs : List String} {a' : C.Act} {m' : C.Mem}
    {bs : List C.BlockId} (h : C.AllocLocals L a m xs a' m' bs) : a'.va = a.va := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => exact ih

/-- So does entering the blocks on a jump's path. -/
theorem enter_va {L : C.Linked} {a : C.Act} {m : C.Mem} {fs : List C.PathFrame} {k : C.Cont} {a' : C.Act}
    {m' : C.Mem} {k' : C.Cont} (h : C.Enter L a m fs k a' m' k') : a'.va = a.va := by
  induction h with
  | nil => rfl
  | seq _ ih | loopWhile _ ih | loopDo _ ih | loopFor _ ih | endSwitch _ ih => exact ih
  | block ha _ ih => exact ih.trans (allocLocals_va ha)

/-- A scope's allocation, related as `block_step` relates it. -/
theorem ActRAt.alloc {fl ps us P a a'} (hr : ActRAt fl ps us P a a') {a₁ : C.Act} {σ : Slots}
    (hs : SlotR (funcCtx Target.x86_64_linux P a.body).E.slotOf σ a₁.locals) (hfn : a₁.fn = a.fn)
    (hb : a₁.body = a.body) (hu : a₁.unit = a.unit) (hva : a₁.va = a.va) (hrd : a₁.resDest = a.resDest) :
    ActRAt fl ps us P a₁ { a' with slots := σ } where
  prog := hu ▸ hr.prog
  unit := hu ▸ hr.unit
  fn := hfn ▸ hb ▸ hr.fn
  slots := hb ▸ hs
  ok := hb ▸ hr.ok.congr hb
  va := hva ▸ hr.va
  res := hfn ▸ hrd ▸ hr.res
  resVal := fun p h => hr.resVal p (hrd ▸ h)
  tmps := hr.tmps

/-! ### Entering a function -/

/-- The chunk `c` C binds a parameter with writes as the lowered slot's
chunk at `t` does: it, or C's `fnPtr` chunk for a pointer to a function,
lowered to `ptr`. -/
def ParamChunk (c : C.Chunk) (t : Sty) : Prop := c = Cfg.chunkOf t ∨ (c = .fnPtr ∧ t = .ptr)

theorem ParamChunk.init_iff {c : C.Chunk} {t : Sty} (h : ParamChunk c t) {m m' : C.Mem} {al p v b off} :
    m.Initialise c al p v b off m' ↔ m.Initialise (Cfg.chunkOf t) al p v b off m' := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · exact Iff.rfl
  · have he : C.Mem.encode .fnPtr v = C.Mem.encode .ptr v := by cases v <;> rfl
    constructor
    · rintro ⟨hr, hb, hen⟩; exact ⟨hr, hb, he.symm.trans hen⟩
    · rintro ⟨hr, hb, hen⟩; exact ⟨hr, hb, he.trans hen⟩

/-- A parameter bound as the lowering binds it, to slot `st.1` of IR
type `st.2`: the slot of its name, declared with its size and
alignment; the type the caller passes converts at entry as its declared
type does (`C.entryVal`: the same integer type, or both pointers; not
K&R, whose promoted types convert); its
access the slot's chunk at the slot's alignment, or, for a pointer to a
function (fn-ptr F3b-i), C's `fnPtr` chunk, which writes a pointer as the
slot's `ptr` chunk does (`ParamChunk`); an object whose
declared type is the slot's; and, when floating, of
the floating kind the caller passes (not a K&R `float` parameter passed
as a `double`, which C converts at entry, `C.BindParams.consFlt`). It
asks nothing of the flag of the floats slice: a parameter of a floating
type lowers to a floating slot at `true`. -/
def ParamOK (T : Target) (cs : Array Composite) (es : Array EnumInfo) (slotOf : String → Option SlotId) (decls : List SlotDecl) (p : Param)
    (st : SlotId × Sty) : Prop :=
  slotOf p.var.name = some st.1 ∧ (∀ es', C.entryVal T es' p.incoming.ty p.var.type.ty = C.entryVal T es' p.incoming.ty p.incoming.ty) ∧
    (∃ d, slotDecl decls st.1 = some d ∧ C.sizeOf T es p.var.type.ty = some d.size ∧ d.align = p.var.align ∧
      (∃ c, C.accessOf T es p.var.type = some (c, d.align) ∧ ParamChunk c st.2) ∧
      d.type = p.var.type) ∧
    ∀ fk₁ fk₂, p.incoming.ty.nonAtomic = .float fk₁ → p.var.type.ty.nonAtomic = .float fk₂ → fk₁ = fk₂

/-- An argument that is its own value at entry (`C.entryVal`): no
conversion changes it. -/
def EntryId (T : Target) (es : Array EnumInfo) (p : Param) (v : C.Val) : Prop :=
  C.entryVal T es p.incoming.ty p.var.type.ty v = v

theorem store_initialise {m : C.Mem} {c al p v b off m'} (h : m.Store c al p v b off m') :
    m.Initialise c al p v b off m' := by
  cases h with
  | mk hr hb _ he => exact .mk hr hb he

theorem initialise_store {m : C.Mem} {c al p v b off m'} (h : m.Initialise c al p v b off m')
    (hw : ∀ blk, m.blocks b = some blk → blk.WritableBytes off c.size) : m.Store c al p v b off m' := by
  cases h with
  | mk hr hb he => exact .mk hr hb (hw _ hb) he

/-- **Entry, from the lowered binding.** -/
theorem bindParams_lc {L : C.Linked} {slotOf : String → Option SlotId} {decls : List SlotDecl}
    {dt : QualType → C.DeclTy} :
    ∀ {params : List Param} {lps : List (SlotId × Sty)} {vs : List C.Val} {σ σ' : Slots} {a : C.Act}
      {m m' : C.Mem} {bs : List C.BlockId}, (∀ t, dt t = L.declTy a.unit t) →
    Pw (ParamOK L.target (L.comps a.unit) (L.enums a.unit) slotOf decls) params lps → Pw (EntryId L.target (L.enums a.unit)) params vs →
    (∀ x y s, slotOf x = some s → slotOf y = some s → x = y) → SlotR slotOf σ a.locals →
    BindParams decls dt σ m lps vs σ' m' bs →
    ∃ a', C.BindParams L a m params vs a' m' bs ∧ SlotR slotOf σ' a'.locals ∧ a'.fn = a.fn ∧
      a'.body = a.body ∧ a'.unit = a.unit ∧ a'.va = a.va ∧ a'.resDest = a.resDest
  | [], [], [], _, _, a, _, _, _, _, .nil, .nil, _, hr, h => by
    cases h; exact ⟨a, .nil, hr, rfl, rfl, rfl, rfl, rfl⟩
  | p :: params, (s, t) :: lps, v :: vs, σ, σ', a, m, m', bs, hdt, .cons hp hps, .cons hv hvs, hinj, hr, h => by
    obtain ⟨hs, hinc, ⟨d, hd, hsz, hal, ⟨c, hacc, hpc⟩, hty⟩, -⟩ := hp
    cases h with
    | cons hd' hpl hst h =>
      rw [← hpc.init_iff] at hst
      rw [hd] at hd'; cases hd'
      rw [hdt, hty] at hpl hst h
      have hr' := hr.bind hinj hs (m.alloc d.size d.align (L.declTy a.unit p.var.type) (.object true) .unit false).2
      obtain ⟨a', ha, hr'', hfn, hb, hu, hva, hrd⟩ := bindParams_lc (a := a.bind p.var.name (m.alloc d.size d.align (L.declTy a.unit p.var.type) (.object true) .unit false).2)
        hdt hps hvs hinj hr' h
      refine ⟨a', ?_, hr'', hfn, hb, hu, hva, hrd⟩
      have hev : C.entryVal L.target (L.enums a.unit) p.incoming.ty p.var.type.ty v = v := hv
      have := C.BindParams.cons (L := L) (a := a) (m := m) (p := p) (ps := params) (v := v) (vs := vs) hsz hacc
        (by rw [← hal]; exact hpl) (by rw [← hal, hev]; exact hst)
        (by rw [← hal]; exact ha)
      rw [← hal] at this; exact this
  | [], _ :: _, _, _, _, _, _, _, _, _, h, _, _, _, _ => nomatch h
  | _ :: _, [], _, _, _, _, _, _, _, _, h, _, _, _, _ => nomatch h
  | [], [], _ :: _, _, _, _, _, _, _, _, _, h, _, _, _ => nomatch h
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, h, _, _, _ => nomatch h

/-- **Entry, from the C binding** (for a binding the C semantics has,
the lowered one exists: so neither is undefined without the other). -/
theorem bindParams_c {L : C.Linked} {slotOf : String → Option SlotId} {decls : List SlotDecl}
    {dt : QualType → C.DeclTy} {params : List Param} {vs : List C.Val} {a a' : C.Act} {m m' : C.Mem} {bs : List C.BlockId}
    (h : C.BindParams L a m params vs a' m' bs) :
    ∀ {lps : List (SlotId × Sty)} {σ : Slots}, (∀ t, dt t = L.declTy a.unit t) →
      Pw (ParamOK L.target (L.comps a.unit) (L.enums a.unit) slotOf decls) params lps →
      Pw (EntryId L.target (L.enums a.unit)) params vs → ∃ σ', BindParams decls dt σ m lps vs σ' m' bs := by
  induction h with
  | nil => intro lps σ _ hp _; cases hp; exact ⟨σ, .nil⟩
  | @cons a m p ps v vs n c al m₂ a' m' bs hsz hacc hpl hin _ ih =>
    intro lps σ hdt hp hv
    cases hp with
    | @cons _ st _ lps hp hps =>
      cases hv with
      | cons hv hvs =>
        obtain ⟨hs, hinc, ⟨d, hd, hsz', hal, ⟨c', hacc', hpc⟩, hty⟩, -⟩ := hp
        rw [hsz] at hsz'; cases hsz'
        rw [hacc] at hacc'; cases hacc'
        rw [hpc.init_iff] at hin
        have hev : C.entryVal L.target (L.enums a.unit) p.incoming.ty p.var.type.ty v = v := hv
        rw [← hal] at hpl hin ih
        rw [hev] at hin
        rw [← hty] at hpl hin ih
        obtain ⟨σ', h'⟩ := ih (σ := σ.bind st.1 (m.alloc d.size d.align (L.declTy a.unit d.type) (.object true) .unit false).2) hdt hps hvs
        exact ⟨σ', .cons hd (by rw [hdt]; exact hpl) (by rw [hdt]; exact hin) (by rw [hdt]; exact h')⟩
  | consFlt _ _ _ hinc hty hne =>
    intro lps σ _ hp _
    cases hp with
    | cons hp _ => exact (hne (hp.2.2.2 _ _ hinc hty)).elim
  | consAgg hc =>
    intro lps σ _ hp _
    cases hp with
    | cons hp _ =>
      obtain ⟨-, -, ⟨_, _, hsz', _⟩, -⟩ := hp
      rw [hc] at hsz'; simp [C.sizeOf, C.scalarSize] at hsz'

/-- The parameters of a definition bound as its lowering binds them, and
its objects described by the slot declarations: what `actR_entry`
needs of a definition and its lowering. -/
structure EntryOK (T : Target) (P : Program) (d : FunctionDecl) (body : FunctionBody) (fn : Lc.Func) : Prop where
  params : Pw (ParamOK T P.composites P.enums (funcCtx T P body).E.slotOf fn.slots) body.params.toList fn.params
  slots : ∀ a : C.Act, a.body = body → SlotsOK T P.composites P.enums (funcCtx T P body).E.slotOf fn.slots a

theorem slotR_start {slotOf : String → Option SlotId} {u d body} :
    SlotR slotOf (fun _ => none) (C.Act.start u d body).locals := fun _ _ _ => rfl

/-- **Entering a definition** whose result is not returned in memory
(`retInMem … = false`; `funcScalar`). The lowered binding of the
parameters is the C binding, and the activations are related, at the
flag `fl` of the definition's lowering. -/
theorem actR_entry {fl : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {P : Program} {u : Nat}
    {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} (hP : ps[u]? = some P)
    (hf : Lower.func Target.x86_64_linux P.view d body fl = .ok fn) (he : EntryOK Target.x86_64_linux P d body fn)
    (hm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = false) {vs : List C.Val} (hv : Pw (EntryId Target.x86_64_linux ((srcL ps).enums u)) body.params.toList vs) {m m' : C.Mem} {σ' : Slots}
    {bs : List C.BlockId} (h : BindParams fn.slots (fn.tables.declTy u) (fun _ => none) m fn.params vs σ' m' bs) :
    ∃ a', C.BindParams (srcL ps) (C.Act.start u d body) m body.params.toList vs a' m' bs ∧
      ActRAt fl ps us P a' { Lc.Act.start u fn vs with slots := σ' } ∧ a'.body = body := by
  have hinj := (he.slots (C.Act.start u d body) rfl).1
  have hcs : (srcL ps).comps (C.Act.start u d body).unit = P.composites := by simp [C.Linked.comps, C.Act.start, hP]
  have hes : (srcL ps).enums (C.Act.start u d body).unit = P.enums := by simp [C.Linked.enums, C.Act.start, hP]
  obtain ⟨a', hb, hr, hfn, hbd, hu, hva, hrd⟩ :=
    bindParams_lc (L := srcL ps) (a := C.Act.start u d body) (declTy_of_func hP hf) (by rw [hcs, hes]; exact he.params) hv hinj slotR_start h
  refine ⟨a', hb, ⟨by rw [hu]; exact hP, by rw [hu]; rfl, by rw [hfn, hbd]; exact hf, by rw [hbd]; exact hr,
    by rw [hbd]; exact he.slots a' hbd, by rw [hva]; rfl, by rw [hfn, hrd]; exact hm,
    fun p h => (by rw [hrd] at h; cases h), rfl⟩, hbd⟩

/-! ### Entering a definition whose result is returned in memory

`Lower.funcMem` receives the address of the caller's result object, the
first argument, in `resTemp` (its temp entry parameter, `Func.resParam`,
which `Lc.Act.start` sets), and binds its slot parameters from the
arguments after it, as C binds the parameters (`actR_entry_mem`,
`bindParams_mem_c`). -/

/-- What `actR_entry_mem` needs of a definition whose result is returned
in memory and its lowering (`Lower.funcMem`): the parameters bound as
the lowering binds them, the objects described by the slot declarations,
and `resTemp` as the temp entry parameter, with the entry statement
lowered from temporary 1 (`funcMem_body`). -/
structure EntryMemOK (fl : Bool) (P : Program) (body : FunctionBody) (fn : Lc.Func) : Prop where
  params : Pw (ParamOK Target.x86_64_linux P.composites P.enums (funcCtx Target.x86_64_linux P body).E.slotOf fn.slots)
    body.params.toList fn.params
  slots : ∀ a : C.Act, a.body = body →
    SlotsOK Target.x86_64_linux P.composites P.enums (funcCtx Target.x86_64_linux P body).E.slotOf fn.slots a
  res : fn.resParam = some ⟨.ptr, Lower.resTemp⟩ ∧ ∃ n, LowEntryAt fl (funcCtx Target.x86_64_linux P body) body 1 fn.body n

/-- **Entering a definition whose result is returned in memory**
(`retInMem … = true`; `funcMem`), from the lowered binding: the lowered
binding of the parameters, from the arguments after the result object's
address `p`, is C's `BindParams` (`bindParams_lc`) from the activation
with the result object (`Act.startIn … (some p)`), and the activations
are related (`resTemp` holds `p`, `ActRAt.resVal`). -/
theorem actR_entry_mem {fl : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {P : Program} {u : Nat}
    {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} (hP : ps[u]? = some P)
    (hf : Lower.func Target.x86_64_linux P.view d body fl = .ok fn) (he : EntryMemOK fl P body fn)
    (hm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = true) {p : C.Ptr} {vs : List C.Val}
    (hv : Pw (EntryId Target.x86_64_linux ((srcL ps).enums u)) body.params.toList vs) {m m' : C.Mem} {σ' : Slots}
    {bs : List C.BlockId}
    (h : BindParams fn.slots (fn.tables.declTy u) (fun _ => none) m fn.params vs σ' m' bs) :
    ∃ a', C.BindParams (srcL ps) (C.Act.startIn u d body (some p)) m body.params.toList vs a' m' bs ∧
      ActRAt fl ps us P a' { Lc.Act.start u fn (.ptr p :: vs) with slots := σ' } ∧
      a'.body = body ∧ a'.resDest = some p := by
  have hinj := (he.slots (C.Act.start u d body) rfl).1
  have hcs : (srcL ps).comps (C.Act.startIn u d body (some p)).unit = P.composites := by
    simp [C.Linked.comps, C.Act.startIn, C.Act.start, hP]
  have hes : (srcL ps).enums (C.Act.startIn u d body (some p)).unit = P.enums := by
    simp [C.Linked.enums, C.Act.startIn, C.Act.start, hP]
  obtain ⟨a', hb, hr, hfn, hbd, hu, hva, hrd⟩ :=
    bindParams_lc (L := srcL ps) (a := C.Act.startIn u d body (some p)) (declTy_of_func hP hf)
      (by rw [hcs, hes]; exact he.params) hv hinj (fun _ _ _ => rfl) h
  refine ⟨a', hb, ⟨by rw [hu]; exact hP, by rw [hu]; rfl, by rw [hfn, hbd]; exact hf, by rw [hbd]; exact hr,
    by rw [hbd]; exact he.slots a' hbd, by rw [hva]; rfl, by rw [hfn, hrd]; exact hm,
    fun q h => by
      rw [hrd] at h; cases h
      simp [Lc.Act.start, Cfg.Temps.start, he.res.1, Cfg.Temps.setAll, Cfg.Temps.set], rfl⟩, hbd, hrd⟩

/-- **The C binding of a call in with a result object, from `Lc`'s**
direction reversed: for a `BindParams` the C semantics has from the
activation with the result object, the lowered binding of the parameters
exists (so neither is undefined without the other). -/
theorem bindParams_mem_c {fl : Bool} {ps : List Program} [Profiles ps] {P : Program} {u : Nat}
    {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} (hP : ps[u]? = some P)
    (hf : Lower.func Target.x86_64_linux P.view d body fl = .ok fn) (he : EntryMemOK fl P body fn)
    {p : C.Ptr} {vs : List C.Val} (hv : Pw (EntryId Target.x86_64_linux ((srcL ps).enums u)) body.params.toList vs)
    {m m₃ : C.Mem} {bs : List C.BlockId} {a' : C.Act}
    (hb : C.BindParams (srcL ps) (C.Act.startIn u d body (some p)) m body.params.toList vs a' m₃ bs) :
    ∃ σ', BindParams fn.slots (fn.tables.declTy u) (fun _ => none) m fn.params vs σ' m₃ bs := by
  have hcs : (srcL ps).comps (C.Act.startIn u d body (some p)).unit = P.composites := by
    simp [C.Linked.comps, C.Act.startIn, C.Act.start, hP]
  have hes : (srcL ps).enums (C.Act.startIn u d body (some p)).unit = P.enums := by
    simp [C.Linked.enums, C.Act.startIn, C.Act.start, hP]
  exact bindParams_c (σ := fun _ => none) hb (fun t => declTy_of_func hP hf t) (by rw [hcs, hes]; exact he.params) hv

end VerifiedCC.Proof.Lower
