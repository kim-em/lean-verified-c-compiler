/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Live
import VerifiedCC.Proof.Select.NoAtom

/-!
# The backward simulation of selection: relation and instruction steps

`Select.R`: an `Mx` state is related to a flat state

* at a tile boundary (`Bnd`), or after some of the instructions that the
  next flat step's tile runs before its matching instruction (`stut`:
  every instruction of an instruction's tile but its last, the code of a
  terminator before the terminator): the flat state has not moved yet,
  and the index is the number of `Mx` instructions left in the block;
* inside the selected entry block (`R.entry`), the flat state already at
  the function's `Cfg` entry block;
* at a wait state, with related stacks and the same live allocations of
  the environment;
* any `Mx` state to the flat `wrong` and `envWrong` (after a flat
  environment step that `Mx` permits but the flat semantics does not:
  an allocation over the units' memory).

The simulation's relation is `RS`: `R` to a flat state that agrees with
the flat semantics' own state on every activation's live temporaries
(`SEq`, `Proof/Select/Live.lean`). A new activation is entered with its
ABI argument registers holding the arguments (`ArgsIn`) and its other
registers anything. Once the selected entry block's code has run
(`entry_ok`, at `R.entry`), the registers of the temporaries live at its
entry (`entryTemps`) are zero, or the first argument for a temp entry
parameter (`FTemps.start`), and the others are unconstrained. So its `R`
holds of a flat activation whose temporaries agree with the flat
semantics' (`FTemps.start`) on those live at the entry and are the
registers' actual values elsewhere (`mergeT`, `entry_seq`); a temp entry
parameter that is dead at the entry is among the latter, and the entry
code (`resMov`) still sets its register to the first argument.

`ItemOK` is what the step proof needs of a boundary: the stuttering code
runs, and every step of the instruction that matches the flat step is
matched. It is proved here for the alloc and free instructions and
every instruction but a call, a volatile access or an atomic operation
(`item_instr`); calls, volatile accesses, atomic operations and
terminators are in `Proof/Select/Calls.lean`, `Proof/Select/Vol.lean`,
`Proof/Select/Atom.lean` and `Proof/Select/Terms.lean`, and
`Proof/Select/Correct.lean`'s `itemOK` erases `va_end` and a fence
weaker than `seq_cst`, which have no code.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx
open VerifiedCC.Bridge.Flat (frameBase)

/-- The `Mx` code that runs before the instruction matching the next flat
step: every instruction of the next instruction's tile but its last, or
the code of the terminator, tiled from scratch index `k`, in a function
with variadic offsets `va`. Like the allocation markers, a `va_end` and
a fence weaker than `seq_cst` (`Rules.fenceCode`) have no code and are
skipped. -/
def stut (opt : List Rules.Rule) (cb : Bool) (va : VaOffs) (k : Nat) : List Cfg.Inst → Cfg.Term → List Mx.Instr
  | .alloc _ :: b, t => stut opt cb va k b t
  | .free _ :: b, t => stut opt cb va k b t
  | .dynAlloc .. :: b, t => stut opt cb va k b t
  | .alloca .. :: b, t => stut opt cb va k b t
  | .callMem .. :: b, t | .endFull :: b, t => stut opt cb va k b t
  | .op (.vaEnd _) :: b, t => stut opt cb va k b t
  | .op (.afence .relaxed) :: b, t | .op (.afence .consume) :: b, t | .op (.afence .acquire) :: b, t
  | .op (.afence .release) :: b, t | .op (.afence .acqRel) :: b, t => stut opt cb va k b t
  | .op (.asfence _) :: b, t => stut opt cb va k b t
  | .op i :: _, _ => (selInstr opt va i k).1.dropLast
  | [], t => (selTerm opt cb t k).1

/-- `stut` at an instruction other than `va_end`, a weak fence and a
signal fence (which have no code). -/
theorem stut_op (opt : List Rules.Rule) (cb : Bool) (va : VaOffs) (k : Nat) {i : IR.Instr} (b : List Cfg.Inst) (t : Cfg.Term)
    (hve : ∀ p, i ≠ .vaEnd p) (hf : ∀ o, i = .afence o → o = .seqCst := by intro o h; cases h)
    (hsf : ∀ o, i ≠ .asfence o := by intro o h; cases h) :
    stut opt cb va k (.op i :: b) t = (selInstr opt va i k).1.dropLast := by
  cases i with
  | vaEnd p => exact absurd rfl (hve p)
  | asfence o => exact absurd rfl (hsf o)
  | afence o => cases o <;> first | rfl | exact absurd (hf _ rfl) (by decide)
  | _ => rfl

/-- `stut` at a fence weaker than `seq_cst`: it is skipped. -/
theorem stut_fence (opt : List Rules.Rule) (cb : Bool) (va : VaOffs) (k : Nat) {o : LeanCFrontend.Ast.MemOrder}
    (b : List Cfg.Inst) (t : Cfg.Term) (ho : o ≠ .seqCst) :
    stut opt cb va k (.op (.afence o) :: b) t = stut opt cb va k b t := by
  cases o <;> first | rfl | exact absurd rfl ho

/-- `stut` at a signal fence: it is skipped. -/
theorem stut_asfence (opt : List Rules.Rule) (cb : Bool) (va : VaOffs) (k : Nat) (o : LeanCFrontend.Ast.MemOrder)
    (b : List Cfg.Inst) (t : Cfg.Term) : stut opt cb va k (.op (.asfence o) :: b) t = stut opt cb va k b t := rfl

/-- The code `stut` runs silently has no atomic access (`NoAtom`), so
it supplies `Mx.Step.exec`'s no-hit premise for each of its
instructions whose ordinary evaluation succeeds. -/
theorem stut_noAtom (opt : List Rules.Rule) (cb : Bool) (va : VaOffs) (k : Nat) :
    ∀ (b : List Cfg.Inst) (t : Cfg.Term), NoAtom (stut opt cb va k b t)
  | [], t => selTerm_noAtom cb t k
  | .alloc _ :: b, t | .free _ :: b, t | .dynAlloc .. :: b, t | .alloca .. :: b, t => stut_noAtom opt cb va k b t
  | .callMem .. :: b, t | .endFull :: b, t => stut_noAtom opt cb va k b t
  | .op i :: b, t => by
    by_cases hve : ∃ p, i = .vaEnd p
    · obtain ⟨p, rfl⟩ := hve; exact stut_noAtom opt cb va k b t
    by_cases hf : ∃ o, i = .afence o ∧ o ≠ .seqCst
    · obtain ⟨o, rfl, ho⟩ := hf; rw [stut_fence opt cb va k b t ho]; exact stut_noAtom opt cb va k b t
    by_cases hsf : ∃ o, i = .asfence o
    · obtain ⟨o, rfl⟩ := hsf; rw [stut_asfence]; exact stut_noAtom opt cb va k b t
    rw [stut_op opt cb va k b t (fun p h => hve ⟨p, h⟩)
      (fun o h => Classical.byContradiction fun hn => hf ⟨o, h, hn⟩) (fun o h => hsf ⟨o, h⟩)]
    exact selInstr_dropLast_noAtom i k

section

variable (gs : List Cfg.Unit) (O : Nat → List Rules.Rule × Bool) (opt : List Rules.Rule) (cb : Bool) (FL : FlatLayout)

inductive R : Nat → Mx.State → Cfg.FState → Prop
  | wrong {i : Nat} {t : Mx.State} : R i t .wrong
  | envWrong {i : Nat} {t : Mx.State} : R i t .envWrong
  | fault : R 0 .fault .fault
  | halted : R 0 .halted .halted
  | trapped : R 0 .trapped .trapped
  | wait {stk : List Mx.Frame} {fstk : List Cfg.FFrame} {m : Mx.FMem} {sp : Nat} {h h' : Flat.Heap} :
      StkRel gs FL stk fstk → StkInv FL stk → Cfg.NotInternal fstk → Nested (Mx.envTop stk sp) stk →
      sp ≤ FL.top → Mapped FL m → h = h' → R 0 (.wait stk m sp h) (.wait fstk m sp h')
  | run {opt : List Rules.Rule} {cb : Bool} {k : Nat} {a : Act} {code : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem}
      {fa : Cfg.FAct} {body : List Cfg.Inst} {fterm : Cfg.Term} {fstk : List Cfg.FFrame} {done rest : List Mx.Instr}
      {ρ : Regs} {m' : Mx.FMem} :
      Bnd gs opt cb FL k a code term stk m fa body fterm fstk → code = done ++ rest → done <+: stut opt cb fa.fn.va k body fterm →
      execs (selUnits O gs) FL (rsv FL a stk) a m done = .ok (ρ, m') →
      R rest.length (.run { a with regs := ρ } rest term stk m') (.run fa body fterm fstk m)
  | entry {opt : List Rules.Rule} {cb : Bool} {k : Nat} {a : Act} {rest : List Mx.Instr} {stk : List Mx.Frame} {m : Mx.FMem} {ρ' : Regs}
      {m' : Mx.FMem} {fa : Cfg.FAct} {blk : Cfg.Block} {fstk : List Cfg.FFrame} :
      execs (selUnits O gs) FL (rsv FL a stk) a m rest = .ok (ρ', m') →
      a.fn = selFunc opt cb fa.fn → fa.fn.block fa.fn.entry = some blk → blk.params = [] →
      (selFunc opt cb fa.fn).block fa.fn.entry = some (selBlock opt cb fa.fn.va blk k).1 →
      Bnd gs opt cb FL k { a with regs := ρ' } (selBlock opt cb fa.fn.va blk k).1.body (selBlock opt cb fa.fn.va blk k).1.term stk m' fa blk.body
        blk.term fstk → NoAtom rest →
      R (rest.length + 1 + (selBlock opt cb fa.fn.va blk k).1.body.length) (.run a rest (.jmp ⟨fa.fn.entry, []⟩) stk m)
        (.run fa blk.body blk.term fstk m')

/-- `R` up to flat states that agree on the live temporaries: the
relation of the simulation. -/
def RS (i : Nat) (t : Mx.State) (s : Cfg.FState) : Prop := ∃ s', SEq s' s ∧ R gs O FL i t s'

/-- What the step proof needs of a boundary. -/
def ItemOK (k : Nat) (a : Act) (code : List Mx.Instr) (term : Mx.Term) (stk : List Mx.Frame) (m : Mx.FMem)
    (fa : Cfg.FAct) (body : List Cfg.Inst) (fterm : Cfg.Term) (fstk : List Cfg.FFrame) : Prop :=
  SilentBad (Cfg.flatLTS gs FL) (.run fa body fterm fstk m) ∨
  ∃ ρs ms C, code = stut opt cb fa.fn.va k body fterm ++ C ∧
    execs (selUnits O gs) FL (rsv FL a stk) a m (stut opt cb fa.fn.va k body fterm) = .ok (ρs, ms) ∧
    (∃ l t', Step (selUnits O gs) FL (.windows FL) (.run { a with regs := ρs } C term stk ms) l t') ∧
    ∀ l t', Step (selUnits O gs) FL (.windows FL) (.run { a with regs := ρs } C term stk ms) l t' →
      ∃ i s', Plus (Cfg.flatLTS gs FL) (.run fa body fterm fstk m) l.toList s' ∧ RS gs O FL i t' s'

end

theorem Plus.single' {σ ε : Type} {L : LTS σ ε} {a b : σ} {l : Option ε} (h : L.step a l b) : Plus L a l.toList b := by
  simpa using Plus.step h (Star.refl b)

theorem R.rs {gs : List Cfg.Unit} {O : Nat → List Rules.Rule × Bool} {FL : FlatLayout} {i : Nat} {t : Mx.State}
    {s : Cfg.FState} (h : R gs O FL i t s) : RS gs O FL i t s := ⟨s, .refl s, h⟩

theorem silentBad_wrong {gs : List Cfg.Unit} {FL : FlatLayout} {s : Cfg.FState}
    (h : (Cfg.flatLTS gs FL).step s none .wrong) : SilentBad (Cfg.flatLTS gs FL) s :=
  ⟨.wrong, by simpa using Star.single h, .inl trivial⟩

theorem R.bnd {gs : List Cfg.Unit} {O : Nat → List Rules.Rule × Bool} {opt : List Rules.Rule} {cb : Bool} {FL : FlatLayout} {a : Act} {code : List Mx.Instr} {term : Mx.Term}
    {stk : List Mx.Frame} {m : Mx.FMem} {fa : Cfg.FAct} {body : List Cfg.Inst} {fterm : Cfg.Term}
    {fstk : List Cfg.FFrame} {k : Nat} (h : Bnd gs opt cb FL k a code term stk m fa body fterm fstk) :
    R gs O FL code.length (.run a code term stk m) (.run fa body fterm fstk m) :=
  R.run (done := []) (rest := code) (ρ := a.regs) h rfl (List.nil_prefix) rfl

theorem execs_append_inv {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool} :
    ∀ {a : Act} {m : Mx.FMem} {l₁ l₂ : List Mx.Instr} {ρ : Regs} {m' : Mx.FMem},
      execs P FL R a m (l₁ ++ l₂) = .ok (ρ, m') →
      ∃ ρ₁ m₁, execs P FL R a m l₁ = .ok (ρ₁, m₁) ∧ execs P FL R { a with regs := ρ₁ } m₁ l₂ = .ok (ρ, m')
  | a, m, [], l₂, ρ, m', h => ⟨a.regs, m, rfl, h⟩
  | a, m, i :: l₁, l₂, ρ, m', h => by
      simp only [List.cons_append, execs] at h ⊢
      split at h
      · exact execs_append_inv h
      · cases h
      · cases h

theorem execs_single_inv {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool} {a : Act} {m : Mx.FMem}
    {i : Mx.Instr} {ρ : Regs} {m' : Mx.FMem} (h : execs P FL R a m [i] = .ok (ρ, m')) :
    exec P FL R a m i = .ok (ρ, m') := by
  simp only [execs] at h
  split at h
  · rename_i ρ₀ m₀ he
    have : (ρ₀, m₀) = (ρ, m') := by simpa [execs] using h
    rw [he, this]
  · cases h
  · cases h

theorem execs_cons_inv {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool} {a : Act} {m : Mx.FMem}
    {i : Mx.Instr} {is : List Mx.Instr} {ρ : Regs} {m' : Mx.FMem} (h : execs P FL R a m (i :: is) = .ok (ρ, m')) :
    ∃ ρ₁ m₁, exec P FL R a m i = .ok (ρ₁, m₁) ∧ execs P FL R { a with regs := ρ₁ } m₁ is = .ok (ρ, m') := by
  obtain ⟨ρ₁, m₁, h1, h2⟩ := execs_append_inv (l₁ := [i]) (l₂ := is) h
  exact ⟨ρ₁, m₁, execs_single_inv h1, h2⟩

/-- An instruction other than a call that runs has exactly one step. -/
theorem step_exec_det {P : List Mx.Unit} {FL : FlatLayout} {a : Act} {i : Mx.Instr} {is : List Mx.Instr}
    {t : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem} {ρ : Regs} {m' : Mx.FMem} {l : Option C.Event} {t' : Mx.State}
    (he : exec P FL (rsv FL a stk) a m i = .ok (ρ, m')) (hn : atomHit FL a stk i = false)
    (hs : Step P FL (.windows FL) (.run a (i :: is) t stk m) l t') :
    l = none ∧ t' = .run { a with regs := ρ } is t stk m' := by
  cases hs with
  | exec h =>
      have : exec P FL (rsv FL a stk) a m i = _ := h
      rw [he] at this; cases this; exact ⟨rfl, rfl⟩
  | execWrong _ h =>
      have : exec P FL (rsv FL a stk) a m i = _ := h
      rw [he] at this; cases this
  | atomVol hh _ | atomVolWrong hh _ => rw [hn] at hh; cases hh
  | vol h | volWrong h =>
      rcases exec_or_vexec_stuck P FL (rsv FL a stk) (vrsv FL a stk) (rsv FL a stk) a m i with h' | h'
      · rw [he] at h'; cases h'
      · have : vexec P FL (vrsv FL a stk) (rsv FL a stk) a m i = _ := h
        rw [h'] at this; cases this
  | dynFault h0 _ _ | dynWrong h0 _ => cases i <;> simp [Instr.dynSizeReg] at h0 <;> simp [exec] at he
  | _ => simp [exec] at he

/-! ### Facts about functions and blocks -/

theorem ARel.update {gs : List Cfg.Unit} {opt : List Rules.Rule} {cb : Bool} {FL : FlatLayout} {fa : Cfg.FAct} {a : Act} (h : ARel gs opt cb FL fa a)
    {temps : FTemps} {ρ : Regs} (hρ : RegsOn (selTemps fa.fn) (ofFTemps temps) ρ) :
    ARel gs opt cb FL { fa with temps } { a with regs := ρ } :=
  ⟨⟨h.on.unit, h.on.base, h.on.frame, hρ, h.on.slots⟩, h.fn, h.mem, h.fl, h.top, h.lo, h.heap, h.spFloor, h.vaOut, h.mspStatic⟩

theorem ARel.updateH {gs : List Cfg.Unit} {opt : List Rules.Rule} {cb : Bool} {FL : FlatLayout} {fa : Cfg.FAct} {a : Act} (h : ARel gs opt cb FL fa a)
    {temps : FTemps} {ρ : Regs} (hρ : RegsOn (selTemps fa.fn) (ofFTemps temps) ρ) {hm hf : Flat.Heap}
    (hh : hm = hf) : ARel gs opt cb FL { fa with temps, heap := hf } { a with regs := ρ, heap := hm } :=
  ⟨⟨h.on.unit, h.on.base, h.on.frame, hρ, h.on.slots⟩, h.fn, h.mem, h.fl, h.top, h.lo, hh, h.spFloor, h.vaOut, h.mspStatic⟩

/-- The activations at a call with an overflow area of `n` bytes. -/
theorem ARel.withVa {gs : List Cfg.Unit} {opt : List Rules.Rule} {cb : Bool} {FL : FlatLayout} {fa : Cfg.FAct} {a : Act} (h : ARel gs opt cb FL fa a) (n : Nat) :
    ARel gs opt cb FL { fa with vaOut := n } { a with vaOut := n } :=
  ⟨⟨h.on.unit, h.on.base, h.on.frame, h.on.regs, h.on.slots⟩, h.fn, h.mem, h.fl, h.top, h.lo, h.heap, h.spFloor, rfl, h.mspStatic⟩

theorem ARel.withRegs {gs : List Cfg.Unit} {opt : List Rules.Rule} {cb : Bool} {FL : FlatLayout} {fa : Cfg.FAct} {a : Act} (h : ARel gs opt cb FL fa a)
    {ρ : Regs} (hρ : RegsOn (selTemps fa.fn) (ofFTemps fa.temps) ρ) : ARel gs opt cb FL fa { a with regs := ρ } :=
  h.update hρ

theorem BodyOf.tail {fn : Cfg.Func} {i : Cfg.Inst} {b : List Cfg.Inst} {t : Cfg.Term} (h : BodyOf fn (i :: b) t) :
    BodyOf fn b t := by
  obtain ⟨l, blk, pre, hm, hb, ht⟩ := h
  exact ⟨l, blk, pre ++ [i], hm, by simp [hb], ht⟩

theorem BodyOf.head {fn : Cfg.Func} {i : Cfg.Inst} {b : List Cfg.Inst} {t : Cfg.Term} (h : BodyOf fn (i :: b) t) :
    ∃ l blk, (l, blk) ∈ fn.blocks ∧ i ∈ blk.body := by
  obtain ⟨l, blk, pre, hm, hb, -⟩ := h
  exact ⟨l, blk, hm, by simp [hb]⟩

theorem BodyOf.term_mem {fn : Cfg.Func} {b : List Cfg.Inst} {t : Cfg.Term} (h : BodyOf fn b t) :
    ∃ l blk, (l, blk) ∈ fn.blocks ∧ blk.term = t := by
  obtain ⟨l, blk, pre, hm, -, ht⟩ := h
  exact ⟨l, blk, hm, ht⟩

theorem Bnd.tail {gs : List Cfg.Unit} {opt : List Rules.Rule} {cb : Bool} {FL : FlatLayout} {a : Act} {code : List Mx.Instr} {term : Mx.Term}
    {stk : List Mx.Frame} {m : Mx.FMem} {fa : Cfg.FAct} {x : Cfg.Inst} {b : List Cfg.Inst} {fterm : Cfg.Term}
    {fstk : List Cfg.FFrame} {k : Nat} (h : Bnd gs opt cb FL k a code term stk m fa (x :: b) fterm fstk)
    (hx : selInst opt fa.fn.va x k = ([], k)) : Bnd gs opt cb FL k a code term stk m fa b fterm fstk :=
  { h with code := by rw [h.code]; simp [selRest, selBody_cons, hx],
           term := by rw [h.term]; simp [selEnd, selBody_cons, hx], body := h.body.tail }

theorem legal_of {f : Cfg.Func} {i : IR.Instr} (h : scaleOkB f i = true) (ha : i.isAtomic = false) : Rules.Legal i := by
  cases i <;> simp_all [scaleOkB, Rules.Legal, Rules.ScaleLegal, IR.Instr.isAtomic]

section Item

variable {gs : List Cfg.Unit} {O : Nat → List Rules.Rule × Bool} {opt : List Rules.Rule} {cb : Bool} {FL : FlatLayout}

theorem fn_facts (hgs : ∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g) {u : Nat} {fn : Cfg.Func} (h : (u, fn) ∈ funcsOf gs) :
    Cfg.FuncOk fn ∧ FuncExtra fn := by
  obtain ⟨g, hg, hf⟩ := funcsOf_mem h
  exact ⟨(hgs g hg).1 fn hf, (hgs g hg).2.funcs fn hf⟩

theorem itemOK_lift {a : Act} {code : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem}
    {fa : Cfg.FAct} {x : Cfg.Inst} {b : List Cfg.Inst} {fterm : Cfg.Term} {fstk : List Cfg.FFrame}
    {k : Nat} (hstut : stut opt cb fa.fn.va k (x :: b) fterm = stut opt cb fa.fn.va k b fterm)
    (hstep : (Cfg.flatLTS gs FL).step (.run fa (x :: b) fterm fstk m) none (.run fa b fterm fstk m))
    (h : ItemOK gs O opt cb FL k a code term stk m fa b fterm fstk) :
    ItemOK gs O opt cb FL k a code term stk m fa (x :: b) fterm fstk := by
  rcases h with ⟨s', hs, hbad⟩ | ⟨ρs, ms, C, hc, he, hp, hm⟩
  · exact .inl ⟨s', by simpa using Star.step hstep hs, hbad⟩
  · refine .inr ⟨ρs, ms, C, hstut ▸ hc, hstut ▸ he, hp, fun l t' hs => ?_⟩
    obtain ⟨i, s', hpl, hr⟩ := hm l t' hs
    exact ⟨i, s', by simpa using Plus.step hstep hpl.star, hr⟩

/-- An instruction other than a call, a volatile access (`hv`; a
volatile access is `item_vol`'s, in `Proof/Select/Vol.lean`), an atomic
operation (`ha`; `item_atom`'s or `item_alock`'s, in
`Proof/Select/Atom.lean`) or a
`va_end` (`hve`; it has no code, and `itemOK` steps over it). -/
theorem item_instr (hgs : ∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g) {a : Act} {code : List Mx.Instr} {term : Mx.Term}
    {stk : List Mx.Frame} {m : Mx.FMem} {fa : Cfg.FAct} {i : IR.Instr} {b : List Cfg.Inst} {fterm : Cfg.Term}
    {fstk : List Cfg.FFrame} {k : Nat} (hB : Bnd gs opt cb FL k a code term stk m fa (.op i :: b) fterm fstk)
    (hi : ∀ dst f sig args, i ≠ .call dst f sig args) (hv : Cfg.isVol i = false) (ha : i.isAtomic = false)
    (hve : ∀ p, i ≠ .vaEnd p) :
    ItemOK gs O opt cb FL k a code term stk m fa (.op i :: b) fterm fstk := by
  obtain ⟨l, blk, hlb, hib⟩ := hB.body.head
  have hx := (fn_facts hgs hB.act.mem).2.insts _ hlb _ hib
  simp only [instExtra, Bool.and_eq_true] at hx
  cases hfi : fa.instr FL (Cfg.instrReserved FL fa fstk i) (fun x => !Cfg.writableB gs FL fa.heap x) m i with
  | none =>
    have hh : fa.atomHit FL fstk i = false := by
      cases i <;> simp_all [Cfg.FAct.atomHit, IR.Instr.isAtomic]
    exact .inl (silentBad_wrong (Cfg.FStep.instrWrong hi hv hh hfi))
  | some r =>
  obtain ⟨temps, m'⟩ := r
  have hS : ∀ p ∈ i.temps, p ∈ selTemps fa.fn := fun p hp =>
    mem_selTemps_inst hlb hib hp (by cases i <;> simp_all [wonlyAt, IR.Instr.isAtomic])
  have hfi' : fa.instr FL (rsv FL a stk) (fun x => !writable (selUnits O gs) FL a.heap x) m i = some (temps, m') := by
    rw [writable_selUnits, hB.act.heap]; exact Cfg.FAct.instr_mono (rsv_le hB.act hB.srel i) hfi
  obtain ⟨ρ', he, hρ⟩ := selInstr_on hB.act.on i hS (legal_of hx.1 ha) hfi' k
  have hvs : ∀ p, i = .vaStart p → fa.fn.va.isSome = true := by
    rintro p rfl
    cases hva : fa.fn.va with
    | none => simp [Cfg.FAct.instr, hva] at hfi
    | some _ => rfl
  have hne := selInstr_ne_nil opt fa.fn.va i (isDyn_of_scaleOkB hx.1) ha hvs hve k
  have hsplit := List.dropLast_concat_getLast hne
  rw [← hsplit] at he
  obtain ⟨ρs, ms, he₁, he₂⟩ := execs_append_inv he
  have hlast := execs_single_inv he₂
  have hna : atomHit FL { a with regs := ρs } stk ((selInstr opt fa.fn.va i k).1.getLast hne) = false :=
    (selInstr_noAtom i ha k).atomHit (List.getLast_mem hne)
  refine .inr ⟨ρs, ms, (selInstr opt fa.fn.va i k).1.getLast hne :: selRest opt cb fa.fn.va (selInstr opt fa.fn.va i k).2 b fterm, ?_, stut_op opt cb fa.fn.va k b fterm hve (by intro o h; subst h; cases ha) (by intro o h; subst h; cases ha) ▸ he₁, ?_, ?_⟩
  · rw [hB.code]
    simp only [stut_op opt cb fa.fn.va k b fterm hve (by intro o h; subst h; cases ha) (by intro o h; subst h; cases ha), selRest, selBody_cons, selInst]
    conv => lhs; rw [← hsplit]
    simp
  · exact ⟨none, _, Step.exec hlast hna⟩
  · intro l' t' hs
    obtain ⟨rfl, rfl⟩ := step_exec_det hlast hna hs
    exact ⟨_, _, Plus.single' (Cfg.FStep.instr hfi), R.bnd (a := { a with regs := ρ' })
      (k := (selInstr opt fa.fn.va i k).2)
      { code := rfl, term := by rw [hB.term]; rfl, act := hB.act.update hρ, body := hB.body.tail, srel := hB.srel,
        sinv := hB.sinv, ainv := hB.ainv, out := hB.out, mem := hB.mem.dom (instr_dom hfi) } |>.rs⟩

end Item

end VerifiedCC.Backend.X64.Select
