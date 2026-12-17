/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CatchUp
import VerifiedCC.Proof.Lower.SimAlloc

/-!
# The match relation, activations

`ActR ps us P a a'`: the `Lc` activation `a'` runs the lowering of the
C activation `a`'s function, of unit `P` (`ps[a.unit]`): the same unit,
the lowered definition (`Lower.func`), the current slot instances the
blocks of the C activation's objects (`SlotR`), and the slot
declarations describing the C function's objects (`SlotsOK`). The
temporaries are unconstrained here; the expression match (`MR`) says
what they hold.

* `ActR.atomR`: a related activation gives the expression match's
  evaluation context its atoms (`AtomR`): slots are the C locals
  (`SlotR`), symbols resolve to the C semantics' blocks (`resolve_refOf`).
* `ActR` survives what the lowered code does to an activation other
  than entering and leaving scopes: setting temporaries (`ActRAt.temps`,
  `ActRAt.setDst`), and a scope's allocation where the C block's allocation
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

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-! ### Activations -/

/-- The lowered activation `a'` runs the lowering of the C activation
`a`'s function, of unit `P` (with `fl`, its lowering with the floats
slice). -/
structure ActRAt (fl : Bool) (ps : List Program) (us : List Lc.Unit) (P : Program) (a : C.Act) (a' : Lc.Act) : Prop where
  prog : ps[a.unit]? = some P
  unit : a'.unit = a.unit
  fn : Lower.func Target.x86_64_linux P a.fn a.body fl = .ok a'.fn
  slots : SlotR (funcCtx Target.x86_64_linux P a.body).E.slotOf a'.slots a.locals
  ok : SlotsOK Target.x86_64_linux P.composites (funcCtx Target.x86_64_linux P a.body).E.slotOf a'.fn.slots a

/-- `ActRAt` without the floats slice. -/
abbrev ActR := ActRAt false

/-- **Atoms.** A related activation's evaluation context gives the
lowered slots and symbols the C activation's objects and blocks. -/
theorem ActRAt.atomR {fl : Bool} {ps : List Program} {us : List Lc.Unit} (h : ps.mapM (lowerAt fl) = .ok us)
    {P : Program} {a : C.Act} {a' : Lc.Act} (hr : ActRAt fl ps us P a a') :
    AtomR (funcCtx Target.x86_64_linux P a.body).E (a'.ctx us) (srcL ps) a where
  T := rfl
  LT := rfl
  slot := fun x s hx => hr.slots x s hx
  sym := fun g ln hl => by
    show Lc.resolve us a'.unit (refOf g ln) = _
    rw [hr.unit]
    exact resolve_refOfAt (T := Target.x86_64_linux) h hr.prog hl

theorem ActR.atomR {ps : List Program} {us : List Lc.Unit} (h : ps.mapM lower = .ok us) {P : Program}
    {a : C.Act} {a' : Lc.Act} (hr : ActR ps us P a a') :
    AtomR (funcCtx Target.x86_64_linux P a.body).E (a'.ctx us) (srcL ps) a :=
  ActRAt.atomR (fl := false) h hr

/-- Setting temporaries keeps the relation. -/
theorem ActRAt.temps {fl ps us P a a'} (hr : ActRAt fl ps us P a a') (ρ : Cfg.Temps) :
    ActRAt fl ps us P a { a' with temps := ρ } :=
  ⟨hr.prog, hr.unit, hr.fn, hr.slots, hr.ok⟩

theorem ActRAt.setDst {fl ps us P a a'} (hr : ActRAt fl ps us P a a') (dst : Option ATemp) (v : C.Val) :
    ActRAt fl ps us P a (a'.setDst dst v) := by
  cases dst with
  | none => exact hr
  | some d => exact hr.temps _

/-- `SlotsOK` reads only the activation's function body. -/
theorem SlotsOK.congr {T cs slotOf decls} {a a₁ : C.Act} (h : SlotsOK T cs slotOf decls a)
    (hb : a₁.body = a.body) : SlotsOK T cs slotOf decls a₁ := by
  refine ⟨h.1, fun x s lv hx hlv => h.2 x s lv hx ?_⟩
  unfold C.Act.localVar at hlv ⊢; rwa [hb] at hlv

/-- A scope's allocation, related as `block_step` relates it. -/
theorem ActRAt.alloc {fl ps us P a a'} (hr : ActRAt fl ps us P a a') {a₁ : C.Act} {σ : Slots}
    (hs : SlotR (funcCtx Target.x86_64_linux P a.body).E.slotOf σ a₁.locals) (hfn : a₁.fn = a.fn)
    (hb : a₁.body = a.body) (hu : a₁.unit = a.unit) : ActRAt fl ps us P a₁ { a' with slots := σ } where
  prog := hu ▸ hr.prog
  unit := hu ▸ hr.unit
  fn := hfn ▸ hb ▸ hr.fn
  slots := hb ▸ hs
  ok := hb ▸ hr.ok.congr hb

/-! ### Entering a function -/

/-- A parameter bound as the lowering binds it, to slot `st.1` of IR
type `st.2`: the slot of its name, declared with its size and
alignment; the type the caller passes converts at entry as its declared
type does (`C.entryVal`: the same integer type, or both pointers; not
K&R, whose promoted types convert); its
access the slot's chunk at the slot's alignment; an object whose kind
(writable or not, `C.localKind`) and volatile bytes (`C.volRanges`) are
the slot's. -/
def ParamOK (T : Target) (cs : Array Composite) (slotOf : String → Option SlotId) (decls : List SlotDecl) (p : Param)
    (st : SlotId × Sty) : Prop :=
  slotOf p.var.name = some st.1 ∧ C.entryVal T p.incoming.ty p.var.type.ty = C.entryVal T p.incoming.ty p.incoming.ty ∧
    (∃ d, slotDecl decls st.1 = some d ∧ C.sizeOf T p.var.type.ty = some d.size ∧ d.align = p.var.align ∧
      C.accessOf T p.var.type = some (Cfg.chunkOf st.2, d.align) ∧
      C.localKind p.var.type = .object d.writable ∧ C.volRanges T cs d.size p.var.type = d.volatile) ∧
    st.2.isFlt = false

/-- An argument that is its own value at entry (`C.entryVal`): no
conversion changes it. -/
def EntryId (T : Target) (p : Param) (v : C.Val) : Prop := C.entryVal T p.incoming.ty p.var.type.ty v = v

theorem store_initialise {m : C.Mem} {c al p v b off m'} (h : m.Store c al p v b off m') :
    m.Initialise c al p v b off m' := by
  cases h with
  | mk hr hb _ he => exact .mk hr hb he

theorem initialise_store {m : C.Mem} {c al p v b off m'} (h : m.Initialise c al p v b off m')
    (hw : ∀ blk, m.blocks b = some blk → blk.isWritable = true) : m.Store c al p v b off m' := by
  cases h with
  | mk hr hb he => exact .mk hr hb (hw _ hb) he

/-- A parameter whose access is the chunk of a non-floating slot type is
not of a floating type. -/
theorem access_not_flt {T : Target} {q : QualType} {fk : FloatKind} {t : Sty} {al : Nat}
    (hq : q.ty.nonAtomic = .float fk) (ht : t.isFlt = false) (h : C.accessOf T q = some (Cfg.chunkOf t, al)) : False := by
  unfold C.accessOf at h
  cases hty : q.ty with
  | float =>
    rw [hty] at hq h; cases hq
    cases hf : C.fltFmt T fk <;> cases ha : C.alignOf T (.float fk) <;> cases t <;>
      simp_all [C.chunkOf, Cfg.chunkOf, Sty.isFlt]
  | atomic b sz =>
    rw [hty] at hq h; simp only [CType.nonAtomic] at hq; subst hq
    simp only [C.chunkOf] at h
    split at h <;> cases hf : C.fltFmt T fk <;> cases t <;> simp_all [Cfg.chunkOf, Sty.isFlt] <;> split at h <;> simp_all
  | _ => rw [hty] at hq; cases hq

/-- **Entry, from the lowered binding.** -/
theorem bindParams_lc {L : C.Linked} {slotOf : String → Option SlotId} {decls : List SlotDecl} :
    ∀ {params : List Param} {lps : List (SlotId × Sty)} {vs : List C.Val} {σ σ' : Slots} {a : C.Act}
      {m m' : C.Mem} {bs : List Spike.BlockId},
    Pw (ParamOK L.target (L.comps a.unit) slotOf decls) params lps → Pw (EntryId L.target) params vs →
    (∀ x y s, slotOf x = some s → slotOf y = some s → x = y) → SlotR slotOf σ a.locals →
    BindParams decls σ m lps vs σ' m' bs →
    ∃ a', C.BindParams L a m params vs a' m' bs ∧ SlotR slotOf σ' a'.locals ∧ a'.fn = a.fn ∧
      a'.body = a.body ∧ a'.unit = a.unit
  | [], [], [], _, _, a, _, _, _, .nil, .nil, _, hr, h => by
    cases h; exact ⟨a, .nil, hr, rfl, rfl, rfl⟩
  | p :: params, (s, t) :: lps, v :: vs, σ, σ', a, m, m', bs, .cons hp hps, .cons hv hvs, hinj, hr, h => by
    obtain ⟨hs, hinc, ⟨d, hd, hsz, hal, hacc, hk, hvd⟩, -⟩ := hp
    cases h with
    | cons hd' hpl hst h =>
      rw [hd] at hd'; cases hd'
      have hr' := hr.bind hinj hs (m.alloc d.size d.align d.volatile (.object d.writable)).2
      obtain ⟨a', ha, hr'', hfn, hb, hu⟩ := bindParams_lc (a := a.bind p.var.name (m.alloc d.size d.align d.volatile (.object d.writable)).2)
        hps hvs hinj hr' h
      refine ⟨a', ?_, hr'', hfn, hb, hu⟩
      have hev : C.entryVal L.target p.incoming.ty p.var.type.ty v = v := hv
      have := C.BindParams.cons (L := L) (a := a) (m := m) (p := p) (ps := params) (v := v) (vs := vs) hsz hacc
        (by rw [hk, hvd, ← hal]; exact hpl) (by rw [hk, hvd, ← hal, hev]; exact hst)
        (by rw [hk, hvd, ← hal]; exact ha)
      rw [hk, hvd, ← hal] at this; exact this
  | [], _ :: _, _, _, _, _, _, _, _, h, _, _, _, _ => nomatch h
  | _ :: _, [], _, _, _, _, _, _, _, h, _, _, _, _ => nomatch h
  | [], [], _ :: _, _, _, _, _, _, _, _, h, _, _, _ => nomatch h
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, h, _, _, _ => nomatch h

/-- **Entry, from the C binding** (for a binding the C semantics has,
the lowered one exists: so neither is undefined without the other). -/
theorem bindParams_c {L : C.Linked} {slotOf : String → Option SlotId} {decls : List SlotDecl}
    {params : List Param} {vs : List C.Val} {a a' : C.Act} {m m' : C.Mem} {bs : List Spike.BlockId}
    (h : C.BindParams L a m params vs a' m' bs) :
    ∀ {lps : List (SlotId × Sty)} {σ : Slots}, Pw (ParamOK L.target (L.comps a.unit) slotOf decls) params lps →
      Pw (EntryId L.target) params vs → ∃ σ', BindParams decls σ m lps vs σ' m' bs := by
  induction h with
  | nil => intro lps σ hp _; cases hp; exact ⟨σ, .nil⟩
  | @cons a m p ps v vs n c al m₂ a' m' bs hsz hacc hpl hin _ ih =>
    intro lps σ hp hv
    cases hp with
    | @cons _ st _ lps hp hps =>
      cases hv with
      | cons hv hvs =>
        obtain ⟨hs, hinc, ⟨d, hd, hsz', hal, hacc', hk, hvd⟩, -⟩ := hp
        rw [hsz] at hsz'; cases hsz'
        rw [hacc] at hacc'; cases hacc'
        have hev : C.entryVal L.target p.incoming.ty p.var.type.ty v = v := hv
        rw [hk, hvd, ← hal] at hpl hin ⊢
        rw [hev] at hin
        obtain ⟨σ', h'⟩ := ih (σ := σ.bind st.1 (m.alloc d.size d.align d.volatile (.object d.writable)).2) hps hvs
        exact ⟨σ', .cons hd hpl hin h'⟩
  | consFlt _ hacc _ _ hty =>
    intro lps σ hp _
    cases hp with
    | cons hp _ =>
      obtain ⟨-, -, ⟨d, -, -, -, hacc', -⟩, hnf⟩ := hp
      rw [hacc] at hacc'
      cases hacc'
      exact (access_not_flt hty hnf hacc).elim
  | consAgg hc =>
    intro lps σ hp _
    cases hp with
    | cons hp _ =>
      obtain ⟨-, -, ⟨_, _, hsz', _⟩, -⟩ := hp
      rw [hc] at hsz'; simp [C.sizeOf, C.scalarSize] at hsz'

/-- The parameters of a definition bound as its lowering binds them, and
its objects described by the slot declarations: what `actR_entry`
needs of a definition and its lowering. -/
structure EntryOK (T : Target) (P : Program) (d : FunctionDecl) (body : FunctionBody) (fn : Lc.Func) : Prop where
  params : Pw (ParamOK T P.composites (funcCtx T P body).E.slotOf fn.slots) body.params.toList fn.params
  slots : ∀ a : C.Act, a.body = body → SlotsOK T P.composites (funcCtx T P body).E.slotOf fn.slots a

theorem slotR_start {slotOf : String → Option SlotId} {u d body} :
    SlotR slotOf (fun _ => none) (C.Act.start u d body).locals := fun _ _ _ => rfl

/-- **Entering a definition.** The lowered binding of the parameters is
the C binding, and the activations are related. -/
theorem actR_entry {ps : List Program} {us : List Lc.Unit} {P : Program} {u : Nat} {d : FunctionDecl}
    {body : FunctionBody} {fn : Lc.Func} (hP : ps[u]? = some P)
    (hf : Lower.func Target.x86_64_linux P d body = .ok fn) (he : EntryOK Target.x86_64_linux P d body fn)
    {vs : List C.Val} (hv : Pw (EntryId Target.x86_64_linux) body.params.toList vs) {m m' : C.Mem} {σ' : Slots}
    {bs : List Spike.BlockId} (h : BindParams fn.slots (fun _ => none) m fn.params vs σ' m' bs) :
    ∃ a', C.BindParams (srcL ps) (C.Act.start u d body) m body.params.toList vs a' m' bs ∧
      ActR ps us P a' { Lc.Act.start u fn with slots := σ' } ∧ a'.body = body := by
  have hinj := (he.slots (C.Act.start u d body) rfl).1
  have hcs : (srcL ps).comps (C.Act.start u d body).unit = P.composites := by simp [C.Linked.comps, C.Act.start, hP]
  obtain ⟨a', hb, hr, hfn, hbd, hu⟩ :=
    bindParams_lc (L := srcL ps) (a := C.Act.start u d body) (by rw [hcs]; exact he.params) hv hinj slotR_start h
  refine ⟨a', hb, ⟨by rw [hu]; exact hP, by rw [hu]; rfl, by rw [hfn, hbd]; exact hf, by rw [hbd]; exact hr,
    by rw [hbd]; exact he.slots a' hbd⟩, hbd⟩

end VerifiedCC.Proof.Lower
