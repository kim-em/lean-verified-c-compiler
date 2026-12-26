/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Refs
import VerifiedCC.IR.Cfg.Check

/-!
# Selection keeps slots and signatures, and produces well-formed `Mx`

docs/design/COMPILER-ARCH.md, *Instruction selection*:

All of it holds for selection with any optional rules (`selectWith opt cb`),
the slots of the selected code coming from each rule's `RefsOk`
(`Proof/Select/Refs.lean`).

* `Select.slots`: selection keeps every function's name, signature and
  slots (and the unit's globals and declarations);
* `Select.ok`: selection produces a unit satisfying `Mx.Unit.Ok`, from
  `Select.Shape`, what selection relies on, stated over `Cfg`'s syntax
  only;
* `Shape.of_ok`: lane B's `Cfg.Ok` (`IR/Cfg/Check.lean`) and
  `ShapeExtra` give `Shape`; `ShapeExtra` has facts `Cfg.Ok` does not
  state (see
  `ShapeExtra` and `FuncExtra` for the fields: among them distinct block
  parameters, declared slot references, distinct function names in the
  unit, and each function's `FuncExtra`).
  `Select.ok_of_cfgOk` combines the two.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR

/-! ### The slots and edges of `Cfg` syntax -/

def instSlots : Cfg.Inst → List SlotId
  | .op i => instrSlots i
  | .alloc _ | .free _ => []
  | .dynAlloc _ n dims => exprSlots n ++ dims.flatMap exprSlots
  | .alloca _ n => exprSlots n

def termSlots : Cfg.Term → List SlotId
  | .jump e => argsSlots e.args
  | .branch c t f => exprSlots c ++ argsSlots t.args ++ argsSlots f.args
  | .ret none _ => []
  | .ret (some ⟨_, e⟩) _ => exprSlots e
  | .trap => []

def blockSlots (b : Cfg.Block) : List SlotId := b.body.flatMap instSlots ++ termSlots b.term

def termEdges : Cfg.Term → List Cfg.Edge
  | .jump e => [e]
  | .branch _ t f => [t, f]
  | .ret _ _ | .trap => []

/-- The block with label `l` of a `Cfg` function. -/
def lookup (f : Cfg.Func) (l : IR.Label) : Option Cfg.Block := (f.blocks.find? (·.1 == l)).map (·.2)

/-- The function-level facts `Select.ok` uses, about labels, edges,
block parameters, the signature and slots, from `Cfg.Ok` and
`ShapeExtra` (`Shape.of_ok`); selection's correctness takes
`ShapeExtra` itself (`Select.correct`). -/
structure FuncShape (f : Cfg.Func) : Prop where
  labels : (f.blocks.map (·.1)).Nodup
  entry : ∃ b, lookup f f.entry = some b ∧ b.params = []
  edges : ∀ lb ∈ f.blocks, ∀ e ∈ termEdges lb.2.term, ∃ b, lookup f e.target = some b ∧ b.params.length = e.args.length
  blockParams : ∀ lb ∈ f.blocks, lb.2.params.Nodup
  sig : f.paramTys = f.sig.params
  slots : (f.slots.map (·.id)).Nodup
  paramSlots : ∀ p ∈ f.params, p.1 ∈ f.slots.map (·.id)
  slotRefs : ∀ lb ∈ f.blocks, ∀ s ∈ blockSlots lb.2, s ∈ f.slots.map (·.id)

structure Shape (g : Cfg.Unit) : Prop where
  funcs : ∀ f ∈ g.funcs, FuncShape f
  names : (g.funcs.map (·.name)).Nodup

/-! ### Registers -/

theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α} (hf : ∀ a b, f a = f b → a = b) (h : l.Nodup) :
    (l.map f).Nodup :=
  h.map f fun a b hab he => hab (hf a b he)

/-! ### Selected syntax -/

section
variable {opt : List Rules.Rule} {cb : Bool} {vf : Cfg.Func}

theorem selArgs_length (T : Rules.ETiler) (es : List AExpr) (k : Nat) : (selArgs T es k).2.1.length = es.length := by
  induction es generalizing k with
  | nil => rfl
  | cons e es ih => obtain ⟨t, e⟩ := e; simp [selArgs, ih]

/-- The slots named by code. -/
def SlotsIn (is : List Mx.Instr) (S : List SlotId) : Prop := ∀ s ∈ is.flatMap Mx.Instr.slots, s ∈ S

theorem SlotsIn.append {is is' : List Mx.Instr} {S : List SlotId} (h : SlotsIn is S) (h' : SlotsIn is' S) :
    SlotsIn (is ++ is') S := by
  intro s hs; simp only [List.flatMap_append, List.mem_append] at hs; exact hs.elim (h s) (h' s)

theorem SlotsIn.mono {is : List Mx.Instr} {S S' : List SlotId} (h : SlotsIn is S) (h' : ∀ s ∈ S, s ∈ S') :
    SlotsIn is S' := fun s hs => h' s (h s hs)

theorem SlotsIn.nil {S : List SlotId} : SlotsIn [] S := by intro s hs; simp at hs

theorem SlotsIn.single {i : Mx.Instr} {S : List SlotId} (h : ∀ s ∈ i.slots, s ∈ S) : SlotsIn [i] S := by
  intro s hs; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hs; exact h s hs

theorem CodeIn.slotsIn {is : List Mx.Instr} {S : List SlotId} (h : CodeIn (· ∈ S) (fun _ => True) is) :
    SlotsIn is S := by
  intro s hs
  obtain ⟨i, hi, hs⟩ := List.mem_flatMap.1 hs
  exact (h i hi).2.1 s hs

/-- Only the slots: an expression whose slots are in `S`. -/
theorem exprIn_slots {t : Sty} {e : Expr t} {S : List SlotId} (h : ∀ s ∈ exprSlots e, s ∈ S) :
    ExprIn (· ∈ S) (fun _ => True) e := ⟨h, fun _ _ => trivial⟩

theorem argsSlots_mem : ∀ {es : List AExpr} {a : AExpr}, a ∈ es → ∀ s ∈ exprSlots a.2, s ∈ argsSlots es
  | ⟨_, _⟩ :: es, a, ha, s, hs => by
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [argsSlots, hs]
    · simp [argsSlots, argsSlots_mem ha s hs]

theorem selArgs_slots (es : List AExpr) (k : Nat) : SlotsIn (selArgs (ET opt) es k).1 (argsSlots es) :=
  CodeIn.slotsIn (selArgs_in opt es k fun _ ha => exprIn_slots (argsSlots_mem ha))

theorem toReg_selExpr_slots {t : Sty} (e : Expr t) (k : Nat) :
    SlotsIn (toReg (ET opt t e k)).1 (exprSlots e) :=
  CodeIn.slotsIn (toReg_selExpr_in opt e k (exprIn_slots fun _ h => h))

private theorem sub_l {a b : List SlotId} : ∀ s ∈ a, s ∈ a ++ b := fun _ hs => List.mem_append_left _ hs
private theorem sub_r {a b : List SlotId} : ∀ s ∈ b, s ∈ a ++ b := fun _ hs => List.mem_append_right _ hs

/-- An expression tile's result operand is no memory operand, so it
names no slot. -/
theorem resOK_slots {k : Nat} {o : Mx.Opnd} (h : ResOK k o) : o.slots = [] := by
  cases o <;> simp_all [ResOK, Mx.Opnd.slots]

/-- `va_arg`'s code names only its address's symbols, and calls nothing. -/
theorem vaArgCode_mem {t : Sty} {d : Mx.VReg} {a : Mx.Addr} {k : Nat} {y : Mx.Instr}
    (hy : y ∈ Rules.vaArgCode t d a k) :
    (∀ g ∈ y.refSyms, g ∈ a.refSyms) ∧ (∀ f args r, y ≠ .call f args r) ∧ (∀ f args r, y ≠ .callInd f args r) := by
  have e : ∀ dsp, Mx.Addr.refSyms { a with disp := dsp } = a.refSyms := fun _ => rfl
  simp only [Rules.vaArgCode, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
    refine ⟨fun g hg => ?_, fun _ _ _ => Mx.Instr.noConfusion, fun _ _ _ => Mx.Instr.noConfusion⟩ <;>
    simp_all [Mx.Instr.refSyms, Mx.Opnd.refSyms, Mx.Addr.refSyms]

/-- `va_copy`'s code names only its two addresses' symbols, and calls nothing. -/
theorem vaCopyCode_mem {d a : Mx.Addr} {k : Nat} {y : Mx.Instr} (hy : y ∈ Rules.vaCopyCode d a k) :
    (∀ g ∈ y.refSyms, g ∈ d.refSyms ∨ g ∈ a.refSyms) ∧ (∀ f args r, y ≠ .call f args r) ∧
      (∀ f args r, y ≠ .callInd f args r) := by
  simp only [Rules.vaCopyCode, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨fun g hg => ?_, fun _ _ _ => Mx.Instr.noConfusion, fun _ _ _ => Mx.Instr.noConfusion⟩ <;>
    simp_all [Mx.Instr.refSyms, Mx.Opnd.refSyms, Mx.Addr.refSyms]

/-- An instruction of a bit-field access's code (`Rules.bfLoadCode`,
`bfStoreCode`) for the address `a` and the stored value's operand `o`:
a byte load or store at `a` moved up, or one on registers and
immediates (the value's extension reads `o`). -/
def BfInstr (a : Mx.Addr) (o : Mx.Opnd) (y : Mx.Instr) : Prop :=
  (∃ (r : Mx.VReg) (d : Int), y = .mov .b8 r (.mem { a with disp := d })) ∨
  (∃ (r : Mx.VReg) (d : Int), y = .store .b8 { a with disp := d } (.reg r)) ∨
  (∃ r v, y = .mov .b64 r (.imm v)) ∨
  (∃ op r r' c, y = .shift op .b64 r r' (.imm c)) ∨
  (∃ op r r' r'', y = .alu op .b64 r r' (.reg r'')) ∨
  (∃ op r r' c, y = .alu op .b64 r r' (.imm c)) ∨
  (∃ e w r, y = .movx e w r o)

theorem bfGather_bf {a : Mx.Addr} {o : Mx.Opnd} : ∀ {j k : Nat} {y : Mx.Instr}, y ∈ Rules.bfGather a j k →
    BfInstr a o y
  | 0, _, _, hy => by simp [Rules.bfGather] at hy
  | j + 1, k, y, hy => by
    simp only [Rules.bfGather, List.cons_append, List.nil_append, List.mem_cons] at hy
    rcases hy with rfl | rfl | rfl | hy
    · exact Or.inl ⟨_, _, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))))
    · exact bfGather_bf hy

theorem bfScatter_bf {a : Mx.Addr} {o : Mx.Opnd} {src : Mx.VReg} {k : Nat} : ∀ {n : Nat} {y : Mx.Instr},
    y ∈ Rules.bfScatter a src k n → BfInstr a o y
  | 0, _, hy => by simp [Rules.bfScatter] at hy
  | n + 1, y, hy => by
    simp only [Rules.bfScatter, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with hy | rfl | rfl
    · exact bfScatter_bf hy
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)))
    · exact Or.inr (Or.inl ⟨_, _, rfl⟩)

theorem bfLoadCode_bf {bf : LeanCFrontend.Ast.BitFieldLayout} {d : Mx.VReg} {a : Mx.Addr} {o : Mx.Opnd} {k : Nat}
    {y : Mx.Instr} (hy : y ∈ Rules.bfLoadCode bf d a k) : BfInstr a o y := by
  simp only [Rules.bfLoadCode, Rules.bfReadCode, List.cons_append, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at hy
  rcases hy with rfl | hy | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
  · exact bfGather_bf hy
  all_goals exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)))

theorem bfStoreCode_bf {bf : LeanCFrontend.Ast.BitFieldLayout} {w : Bits} {s : Bool} {o : Mx.Opnd} {a : Mx.Addr}
    {k : Nat} {y : Mx.Instr} (hy : y ∈ Rules.bfStoreCode bf w s o a k) : BfInstr a o y := by
  simp only [Rules.bfStoreCode, Rules.bfReadCode, List.cons_append, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false, or_assoc] at hy
  rcases hy with rfl | hy | rfl | rfl | rfl | rfl | rfl | rfl | hy
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
  · exact bfGather_bf hy
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))))
  · exact bfScatter_bf hy

/-- A bit-field access's code names only its address's and its stored
operand's slots and symbols, and has no call and no dynamic-stack
instruction. -/
theorem BfInstr.facts {a : Mx.Addr} {o : Mx.Opnd} {y : Mx.Instr} (h : BfInstr a o y) :
    (∀ s ∈ y.slots, s ∈ a.slots ∨ s ∈ o.slots) ∧ (∀ g ∈ y.refSyms, g ∈ a.refSyms ∨ g ∈ o.refSyms) ∧
      y.isDyn = false ∧ (∀ f args r, y ≠ .call f args r) ∧ (∀ f args r, y ≠ .callInd f args r) := by
  rcases h with ⟨r, d, rfl⟩ | ⟨r, d, rfl⟩ | ⟨r, v, rfl⟩ | ⟨op, r, r', c, rfl⟩ | ⟨op, r, r', r'', rfl⟩ |
    ⟨op, r, r', c, rfl⟩ | ⟨e, w, r, rfl⟩ <;>
    refine ⟨fun s hs => ?_, fun g hg => ?_, rfl, fun _ _ _ => Mx.Instr.noConfusion,
      fun _ _ _ => Mx.Instr.noConfusion⟩ <;>
    simp_all [Mx.Instr.slots, Mx.Opnd.slots, Mx.Addr.slots, Mx.Instr.refSyms, Mx.Opnd.refSyms, Mx.Addr.refSyms]

theorem selInstr_slots (i : IR.Instr) (k : Nat) : SlotsIn (selInstr opt vf i k).1 (instrSlots i) := by
  cases i with
  | call dst f sig args =>
      cases f with
      | direct f =>
          rw [selInstr_direct]
          exact (selArgs_slots args k).append (.single (by simp [Mx.Instr.slots]))
      | indirect p =>
          rw [selInstr_indirect]
          exact (((toReg_selExpr_slots p k).mono sub_l).append ((selArgs_slots args _).mono sub_r)).append
            (.single (by simp [Mx.Instr.slots]))
  | vload x p al q =>
    rw [selInstr_vload]
    have h := selAddr_in (S := (· ∈ exprSlots p)) (G := fun _ => True) opt p k (exprIn_slots fun _ h => h)
    exact (CodeIn.slotsIn h.1).append (.single (by simpa [Mx.Instr.slots] using h.2.1))
  | vstore p v al =>
    rw [selInstr_vstore]
    have h := selAddr_in (S := (· ∈ exprSlots p)) (G := fun _ => True) opt p k (exprIn_slots fun _ h => h)
    have hv := selExpr_in (S := (· ∈ exprSlots v)) (G := fun _ => True) opt v (selAddr (ET opt) p k).2.2
      (exprIn_slots fun _ h => h)
    refine (((CodeIn.slotsIn h.1).mono sub_l).append ((CodeIn.slotsIn hv).mono sub_r)).append (.single ?_)
    intro s hs
    simp only [Mx.Instr.slots, List.mem_append] at hs
    rcases hs with hs | hs
    · exact sub_l s (h.2.1 s hs)
    · rw [resOK_slots (selExpr_resOK opt v _)] at hs; cases hs
  | aload x p al o kd =>
    rw [selInstr_aload]
    have h := selAddr_in (S := (· ∈ exprSlots p)) (G := fun _ => True) opt p k (exprIn_slots fun _ h => h)
    exact (CodeIn.slotsIn h.1).append (.single (by simpa [Mx.Instr.slots] using h.2.1))
  | astore p v al o =>
    rw [selInstr_astore]
    have h := selAddr_in (S := (· ∈ exprSlots p)) (G := fun _ => True) opt p k (exprIn_slots fun _ h => h)
    refine (((CodeIn.slotsIn h.1).mono sub_l).append ((toReg_selExpr_slots v _).mono sub_r)).append (.single ?_)
    intro s hs
    simp only [Mx.Instr.slots] at hs
    exact sub_l s (h.2.1 s hs)
  | armw op x p v al o kd =>
    rw [selInstr_armw]
    have h := selAddr_in (S := (· ∈ exprSlots p)) (G := fun _ => True) opt p k (exprIn_slots fun _ h => h)
    refine (((CodeIn.slotsIn h.1).mono sub_l).append ((toReg_selExpr_slots v _).mono sub_r)).append (.single ?_)
    intro s hs
    have hs' : s ∈ (selAddr (ET opt) p k).2.1.slots := by
      generalize wonlyB _ _ = wo at hs
      cases op <;> cases wo <;> simpa [Rules.armwInstr, Rules.bitInstr, Mx.Instr.slots] using hs
    exact sub_l s (h.2.1 s hs')
  | afence o =>
    rw [selInstr_afence]
    cases o <;> first | exact .nil | exact .single (by simp [Mx.Instr.slots])
  | asfence o => rw [selInstr_asfence]; exact .nil
  | vaStart p =>
    rw [selInstr_vaStart]
    generalize vf.va = va
    rcases va with _ | ⟨gp, fp, o⟩
    · exact .nil
    have h := selAddr_in (S := (· ∈ exprSlots p)) (G := fun _ => True) opt p k (exprIn_slots fun _ h => h)
    refine (CodeIn.slotsIn h.1).append ?_
    generalize (selAddr (ET opt) p k).2.1 = a at h ⊢
    have e : ∀ d, Mx.Addr.slots { a with disp := d } = a.slots := fun _ => rfl
    intro s hs
    simp only [Rules.vaStartCode, List.flatMap_cons, List.flatMap_nil, Mx.Instr.slots, Mx.Opnd.slots,
      e, List.append_nil, List.mem_append] at hs
    rcases hs with hs | hs | hs | hs | hs | hs <;>
      first | exact h.2.1 s hs | simp [Mx.Addr.slots] at hs
  | vaEnd p => rw [selInstr_vaEnd]; exact .nil
  | vaCopy d e =>
    rw [selInstr_vaCopy]
    have h := selAddr_in (S := (· ∈ exprSlots d)) (G := fun _ => True) opt d k (exprIn_slots fun _ h => h)
    have h' := selAddr_in (S := (· ∈ exprSlots e)) (G := fun _ => True) opt e (selAddr (ET opt) d k).2.2
      (exprIn_slots fun _ h => h)
    refine (((CodeIn.slotsIn h.1).mono sub_l).append ((CodeIn.slotsIn h'.1).mono sub_r)).append ?_
    generalize (selAddr (ET opt) d k).2.1 = a at h ⊢
    generalize (selAddr (ET opt) e (selAddr (ET opt) d k).2.2).2.1 = b at h' ⊢
    have e₁ : ∀ x : Mx.Addr, ∀ dsp, Mx.Addr.slots { x with disp := dsp } = x.slots := fun _ _ => rfl
    intro s hs
    simp only [Rules.vaCopyCode, List.flatMap_cons, List.flatMap_nil, Mx.Instr.slots, Mx.Opnd.slots,
      e₁, List.append_nil, List.mem_append] at hs
    rcases hs with hs | hs | hs | hs | hs | hs <;>
      first | exact sub_l s (h.2.1 s hs) | exact sub_r s (h'.2.1 s hs) | simp [Mx.Addr.slots] at hs
  | vaArg x p fn =>
    rw [selInstr_vaArg]
    have h := selAddr_in (S := (· ∈ exprSlots p)) (G := fun _ => True) opt p k (exprIn_slots fun _ h => h)
    refine (CodeIn.slotsIn h.1).append ?_
    generalize (selAddr (ET opt) p k).2.1 = a at h ⊢
    intro s hs
    simp only [Rules.vaArgCode, List.flatMap_cons, List.flatMap_nil, Mx.Instr.slots, Mx.Opnd.slots,
      List.append_nil, List.mem_append, Mx.Addr.slots, List.not_mem_nil, false_or, or_self] at hs
    exact h.2.1 s hs
  | bfload x p bf sz =>
    rw [selInstr_bfload]
    have h := selAddr_in (S := (· ∈ exprSlots p)) (G := fun _ => True) opt p k (exprIn_slots fun _ h => h)
    refine (CodeIn.slotsIn h.1).append ?_
    intro s hs
    simp only [List.mem_flatMap] at hs
    obtain ⟨y, hy, hs⟩ := hs
    rcases (bfLoadCode_bf (o := .imm 0) hy).facts.1 s hs with hs | hs
    · exact h.2.1 s (by simpa [Mx.Addr.slots] using hs)
    · simp [Mx.Opnd.slots] at hs
  | bfstore p v bf sz ini =>
    rw [selInstr_bfstore]
    have h := selAddr_in (S := (· ∈ exprSlots p)) (G := fun _ => True) opt p k (exprIn_slots fun _ h => h)
    have hv := selExpr_in (S := (· ∈ exprSlots v)) (G := fun _ => True) opt v (selAddr (ET opt) p k).2.2
      (exprIn_slots fun _ h => h)
    refine (((CodeIn.slotsIn h.1).mono sub_l).append ((CodeIn.slotsIn hv).mono sub_r)).append ?_
    intro s hs
    simp only [List.mem_flatMap] at hs
    obtain ⟨y, hy, hs⟩ := hs
    rcases (bfStoreCode_bf hy).facts.1 s hs with hs | hs
    · exact sub_l s (h.2.1 s (by simpa [Mx.Addr.slots] using hs))
    · rw [resOK_slots (selExpr_resOK opt v _)] at hs; cases hs
  | _ =>
    rw [selInstr_tile opt vf (fun _ _ _ _ h => by cases h) rfl rfl rfl rfl]
    exact CodeIn.slotsIn (tileInstr_in opt _ ⟨fun _ h => h, fun _ _ => trivial⟩ k)

theorem selTerm_slots (t : Cfg.Term) (k : Nat) :
    SlotsIn (selTerm opt cb t k).1 (termSlots t) ∧ (selTerm opt cb t k).2.slots = [] := by
  cases t with
  | jump e => rw [selTerm_jump]; exact ⟨selArgs_slots _ _, rfl⟩
  | branch c t f =>
    rcases selTerm_branch_cases opt cb c t f k with h | ⟨w', s', op, a, b, -, hc, h⟩
    · rw [selTerm_branch _ _ _ _ _ _ h]
      refine ⟨?_, by simp [Mx.Term.slots, Mx.Opnd.slots]⟩
      simp only [selEdge, termSlots]
      exact (((toReg_selExpr_slots c k).mono fun s hs => by simp [hs]).append
        ((selArgs_slots _ _).mono fun s hs => by simp [hs])).append ((selArgs_slots _ _).mono fun s hs => by simp [hs])
    · obtain ⟨rfl, rfl, rfl⟩ := condCmp_some hc
      rw [h]
      have hb := selExpr_resOK opt b (toReg (ET opt _ a k)).2.2
      refine ⟨?_, ?_⟩
      · simp only [cmpBranchK, selEdge, termSlots, exprSlots]
        exact ((((toReg_selExpr_slots a k).mono fun s hs => by simp [hs]).append
          ((CodeIn.slotsIn (selExpr_in opt b _ (exprIn_slots fun _ h => h))).mono fun s hs => by simp [hs])).append
          ((selArgs_slots _ _).mono fun s hs => by simp [hs])).append ((selArgs_slots _ _).mono fun s hs => by simp [hs])
      · simp only [cmpBranchK, selEdge, Mx.Term.slots]
        revert hb
        cases (selExpr opt b (toReg (ET opt _ a k)).2.2).2.1 <;> simp [ResOK, Mx.Opnd.slots]
  | ret v =>
      rcases v with _ | ⟨t, e⟩
      · exact ⟨.nil, rfl⟩
      · rw [selTerm_ret]; exact ⟨toReg_selExpr_slots e k, rfl⟩
  | trap => exact ⟨.nil, rfl⟩

theorem selBody_slots : ∀ (is : List Cfg.Inst) (k : Nat), SlotsIn (selBody opt vf is k).1 (is.flatMap instSlots)
  | [], _ => .nil
  | i :: is, k => by
    rw [selBody_cons, List.flatMap_cons]
    refine SlotsIn.append ?_ ((selBody_slots is _).mono sub_r)
    cases i with
    | op i => exact (selInstr_slots i k).mono sub_l
    | alloc _ | free _ | dynAlloc _ _ _ | alloca _ _ => exact .nil

theorem selBlock_slots (b : Cfg.Block) (k : Nat) : ∀ s ∈ (selBlock opt cb vf b k).1.slots, s ∈ blockSlots b := by
  intro s hs
  simp only [selBlock, Mx.Block.slots] at hs
  have ht := selTerm_slots (opt := opt) (cb := cb) b.term (selBody opt vf b.body k).2
  simp only [selTerm] at ht
  rw [ht.2, List.append_nil] at hs
  exact ((selBody_slots b.body k).mono (fun s hs => by simp [blockSlots, hs])).append
    (ht.1.mono fun s hs => by simp [blockSlots, hs]) s hs

theorem selTerm_edges (t : Cfg.Term) (k : Nat) :
    (selTerm opt cb t k).2.edges.map (fun e => (e.target, e.args.length)) =
      (termEdges t).map (fun e => (e.target, e.args.length)) := by
  cases t with
  | jump e => simp [selTerm_jump, selEdge, Mx.Term.edges, termEdges, selArgs_length]
  | branch c t f =>
    rcases selTerm_branch_cases opt cb c t f k with h | ⟨w', s', op, a, b, -, -, h⟩
    · simp [selTerm_branch _ _ _ _ _ _ h, selEdge, Mx.Term.edges, termEdges, selArgs_length]
    · simp [h, cmpBranchK, selEdge, Mx.Term.edges, termEdges, selArgs_length]
  | ret v =>
    rcases v with _ | ⟨t, e⟩
    · rfl
    · rw [selTerm_ret]; rfl
  | trap => rfl

end

/-! ### Labels -/

variable {opt : List Rules.Rule} {cb : Bool} {vf : Cfg.Func}

theorem le_foldl_max (xs : List Nat) (a : Nat) : a ≤ xs.foldl max a ∧ ∀ l ∈ xs, l ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
      obtain ⟨h1, h2⟩ := ih (max a x)
      refine ⟨Nat.le_trans (Nat.le_max_left a x) h1, ?_⟩
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact Nat.le_trans (Nat.le_max_right a l) h1
      · exact h2 l hl

theorem lt_entryLabel {f : Cfg.Func} {l : IR.Label} (h : l ∈ f.blocks.map (·.1)) : l < entryLabel f :=
  Nat.lt_succ_of_le ((le_foldl_max _ 0).2 l h)

/-- A block of `selBlocks`: the block of the same label, selected from
some scratch index. -/
theorem selBlocks_find (l : IR.Label) : ∀ (bs : List (IR.Label × Cfg.Block)) (k : Nat),
    ((selBlocks opt cb vf bs k).find? (·.1 == l)).map (·.2) =
      ((bs.find? (·.1 == l)).map (·.2)).bind fun b => some (selBlock opt cb vf b (blockK opt cb vf bs k l)).1
  | [], _ => rfl
  | (l', b) :: bs, k => by
    by_cases h : l' = l
    · subst h; simp [selBlocks, blockK]
    · have hne : (l' == l) = false := beq_eq_false_iff_ne.mpr h
      simp only [selBlocks, List.find?_cons, hne, blockK]
      exact selBlocks_find l bs _

theorem selFunc_block (f : Cfg.Func) (l : IR.Label) :
    (selFunc opt cb f).block l = if l = entryLabel f then some (entryBlock f) else
      (lookup f l).map fun b => (selBlock opt cb f b (blockK opt cb f f.blocks 0 l)).1 := by
  simp only [Mx.Func.block, selFunc, lookup]
  by_cases h : l = entryLabel f
  · subst h; simp
  · have hne : (entryLabel f == l) = false := beq_eq_false_iff_ne.mpr (fun h' => h h'.symm)
    rw [List.find?_cons]
    simp only [h, ↓reduceIte, hne]
    rw [selBlocks_find]
    cases (f.blocks.find? (·.1 == l)) <;> rfl

theorem lookup_mem {f : Cfg.Func} {l : IR.Label} {b : Cfg.Block} (h : lookup f l = some b) : l ∈ f.blocks.map (·.1) := by
  simp only [lookup, Option.map_eq_some_iff] at h
  obtain ⟨⟨l', b'⟩, hf, rfl⟩ := h
  have := List.find?_some hf
  simp only [beq_iff_eq] at this
  subst this
  exact List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some hf, rfl⟩

theorem selFunc_block_of_lookup {f : Cfg.Func} {l : IR.Label} {b : Cfg.Block} (h : lookup f l = some b) :
    (selFunc opt cb f).block l = some (selBlock opt cb f b (blockK opt cb f f.blocks 0 l)).1 := by
  rw [selFunc_block]; simp [Nat.ne_of_lt (lt_entryLabel (lookup_mem h)), h]

/-! ### `Select.ok` -/

theorem selFunc_ok {f : Cfg.Func} (h : FuncShape f) : (selFunc opt cb f).Ok where
  labels := by
    simp only [selFunc, List.map_cons, selBlocks_labels]
    refine List.nodup_cons.mpr ⟨fun hm => ?_, h.labels⟩
    exact Nat.lt_irrefl _ (lt_entryLabel hm)
  entry := ⟨entryBlock f, by rw [selFunc_block]; simp [selFunc], rfl⟩
  edges := by
    intro lb hlb e he
    simp only [selFunc, List.mem_cons] at hlb
    rcases hlb with rfl | hlb
    · simp only [entryBlock, Mx.Term.edges, List.mem_singleton] at he
      subst he
      obtain ⟨b, hb, hp⟩ := h.entry
      simp [Mx.Func.edgeOk, selFunc_block_of_lookup hb, selBlock, hp]
    · obtain ⟨l, mb⟩ := lb
      obtain ⟨b, k', hb, rfl⟩ := mem_selBlocks opt cb f hlb
      have hm : (e.target, e.args.length) ∈ (termEdges b.term).map (fun e => (e.target, e.args.length)) := by
        rw [← selTerm_edges (k := (selBody opt f b.body k').2)]
        exact List.mem_map.mpr ⟨e, by simpa [selBlock, selTerm] using he, rfl⟩
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hm
      obtain ⟨b', hb', hp⟩ := h.edges _ hb e' he'
      simp only [Prod.mk.injEq] at heq
      simp [Mx.Func.edgeOk, ← heq.1, selFunc_block_of_lookup hb', selBlock, hp, heq.2]
  blockParams := by
    intro lb hlb
    simp only [selFunc, List.mem_cons] at hlb
    rcases hlb with rfl | hlb
    · simp [entryBlock]
    · obtain ⟨l, mb⟩ := lb
      obtain ⟨b, k', hb, rfl⟩ := mem_selBlocks opt cb f hlb
      refine nodup_map_of_inj (fun x y hxy => ?_) (h.blockParams _ hb)
      obtain ⟨t, x⟩ := x; obtain ⟨t', y⟩ := y
      exact tempReg_inj hxy
  params := by
    simp only [selFunc]
    rw [pparams_snd]
    refine nodup_map_of_inj (fun i j hij => ?_) (List.nodup_range' (step := 1))
    have := congrArg Mx.VReg.id hij; simp only [paramReg] at this; omega
  sig := by
    simp only [selFunc, ← h.sig]
    exact pparams_fst _ _
  slots := h.slots
  slotRefs := by
    intro lb hlb s hs
    simp only [selFunc, List.mem_cons] at hlb
    rcases hlb with rfl | hlb
    · simp only [entryBlock, zeroTemps, resMov, paramStores, Mx.Block.slots, Mx.Term.slots, List.append_nil,
        List.flatMap_append, List.mem_append, List.mem_flatMap, List.mem_map] at hs
      rcases hs with (⟨_, ⟨_, _, rfl⟩, hs⟩ | ⟨_, ⟨_, _, rfl⟩, hs⟩) | hs
      · simp [Mx.Instr.slots, Mx.Opnd.slots] at hs
      · simp [Mx.Instr.slots, Mx.Opnd.slots] at hs
      obtain ⟨_, ⟨⟨⟨s', t⟩, i⟩, hi, rfl⟩, hs⟩ := hs
      simp only [Mx.Instr.slots, Mx.Addr.slots, Mx.Opnd.slots, List.append_nil, List.mem_singleton] at hs
      subst hs
      exact h.paramSlots _ (List.fst_mem_of_mem_zipIdx hi)
    · obtain ⟨l, mb⟩ := lb
      obtain ⟨b, k', hb, rfl⟩ := mem_selBlocks opt cb f hlb
      exact h.slotRefs _ hb s (selBlock_slots (opt := opt) b k' s hs)

/-- Selection keeps every function's name, signature and slots, and the
unit's target, globals and declarations. -/
theorem Select.slots (g : Cfg.Unit) :
    (selectWith opt cb g).funcs.map (fun f => (f.name, f.sig, f.slots)) = g.funcs.map (fun f => (f.name, f.sig, f.slots)) ∧
      (selectWith opt cb g).target = g.target ∧ (selectWith opt cb g).globals = g.globals ∧ (selectWith opt cb g).decls = g.decls := by
  simp [selectWith, List.map_map, Function.comp_def, selFunc]

/-- Selection produces well-formed `Mx` (`Mx.Unit.Ok`) from `Shape`. -/
theorem Select.ok {g : Cfg.Unit} (h : Shape g) : (selectWith opt cb g).Ok where
  funcs := by
    intro f hf
    simp only [selectWith, List.mem_map] at hf
    obtain ⟨f, hf, rfl⟩ := hf
    exact selFunc_ok (h.funcs f hf)
  names := by
    simpa [selectWith, List.map_map, Function.comp_def, selFunc] using h.names

/-! ### From `Cfg.Ok` -/

/-- An argument that is a temporary. -/
def isTempArg : AExpr → Bool
  | ⟨_, .temp _⟩ => true
  | _ => false

/-- The scale of a `ptrDiff` is positive and below `2 ^ 63` (element
sizes). Milestone 9's dynamic pointer arithmetic (`ptrAddDyn`,
`ptrDiffDyn`), whose stride is a run-time value, is refused here until
milestone 9's PR 5 selects it (interim). The atomic operations are
selected by their fixed rules (docs/design/ATOMICS.md, PR A4), the signal
fence (`asfence`) dropped; a bitwise read-modify-write (not
`Rules.armwSel`), selected as `alock`, which writes no register, only
where its destination is write-only in `f` (`wonlyB`, PR A4d: such as a
discarded fetch's fresh destination), and refused where its typed
destination is not write-only (read, bound as a block parameter, or
written by an instruction other than a bitwise read-modify-write that
does not read it, `wonlyAt`): a completeness limit. Selection gives
such a one the `cmpxchg` loop `aloop` (PR A7; `Rules.armwInstr`), whose
simulation `item_aloop` covers only an access that hits no volatile
byte: `Mx.aexec` has no `aloop` case, and how the loop's hit matches the
source is ledger 233's (docs/design/ATOMICS.md, A7). A bit-field access's layout is one selection lowers
(`Rules.BfSel`: a guard that BF-3's typing check for an accessed field,
`Typed.bfMemberOk` at `bf := true`, implies; docs/design/BITFIELDS.md,
section 2). -/
def scaleOkB (f : Cfg.Func) : IR.Instr → Bool
  | .ptrDiff _ _ _ scale => decide (0 < scale) && decide (scale < 2 ^ 63)
  | .ptrAddDyn .. | .ptrDiffDyn .. => false
  | .bfload _ _ bf _ | .bfstore _ _ bf _ _ => decide (Rules.BfSel bf)
  | .armw (t := t) op x .. => Rules.armwSel op || wonlyB f (x.idx, t)
  | _ => true

theorem isDyn_of_scaleOkB {f : Cfg.Func} {i : IR.Instr} (h : scaleOkB f i = true) : i.isDyn = false := by
  cases i <;> simp_all [scaleOkB, IR.Instr.isDyn]



/-- What selection's correctness needs of an instruction of `f`: `scaleOkB`
(`ptrDiff`'s scale is in range, and none of the forms it refuses), and a call agrees with its signature (`Instr.sigOk`:
the arguments have the parameter types, the destination the result
type). A volatile access is selected by its fixed rule since volatile
part (c)'s c-1b-ii. Milestone 9's dynamic allocations (`dynAlloc`,
`alloca`) are refused until milestone 9's PR 5 selects them (interim). -/
def instExtra (f : Cfg.Func) : Cfg.Inst → Bool
  | .op i => scaleOkB f i && i.sigOk
  | .alloc _ | .free _ => true
  | .dynAlloc .. | .alloca .. => false

/-- A branch passes only temporaries to its blocks' parameters: both
edges' arguments are computed before the branch, so they must be defined
whichever edge is taken. A return has an empty `first`: the flat
semantics steps only such a return, while selection lowers every return
alike. -/
def termExtra : Cfg.Term → Bool
  | .branch _ t f => t.args.all isTempArg && f.args.all isTempArg
  | .ret _ first => first.isEmpty
  | _ => true

/-- A parameter's slot is declared, and large enough for the parameter's
type (the entry block stores the argument at the type's width). -/
def paramOkB (f : Cfg.Func) (p : SlotId × Sty) : Bool :=
  f.slots.any fun d => d.id == p.1 && decide ((Mx.width p.2).bytes ≤ d.size)

/-- What selection's correctness needs of a function beyond `Cfg.Ok`. -/
structure FuncExtra (f : Cfg.Func) : Prop where
  insts : ∀ lb ∈ f.blocks, ∀ i ∈ lb.2.body, instExtra f i = true
  terms : ∀ lb ∈ f.blocks, termExtra lb.2.term = true
  params : ∀ p ∈ f.params, paramOkB f p = true
  /-- No dynamic slot is declared (milestone 9, interim until PR 5). -/
  dyns : f.dyns = []

/-- What selection needs beyond `Cfg.Ok`: for `Shape` (distinct block
parameters, declared slot references, distinct function names), and for
`Select.correct` (`FuncExtra`). Decided by `ShapeExtra.check`; the
compile pipeline runs the check after linearisation. -/
structure ShapeExtra (g : Cfg.Unit) : Prop where
  blockParams : ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup
  slotRefs : ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, ∀ s ∈ blockSlots lb.2, s ∈ f.slots.map (·.id)
  names : (g.funcs.map (·.name)).Nodup
  funcs : ∀ f ∈ g.funcs, FuncExtra f

/-- Decide `FuncExtra`. -/
def FuncExtra.check (f : Cfg.Func) : Bool :=
  f.blocks.all (fun lb => lb.2.body.all (instExtra f) && termExtra lb.2.term) && f.params.all (paramOkB f) &&
    f.dyns.isEmpty

theorem FuncExtra.check_iff (f : Cfg.Func) : FuncExtra.check f = true ↔ FuncExtra f := by
  simp only [FuncExtra.check, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h4⟩
    exact ⟨fun lb hlb => (h1 lb hlb).1, fun lb hlb => (h1 lb hlb).2, h2, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨fun lb hlb => ⟨h1 lb hlb, h2 lb hlb⟩, h3⟩, h4⟩

/-- Decide `ShapeExtra`. -/
def ShapeExtra.check (g : Cfg.Unit) : Bool :=
  g.funcs.all (fun f => f.blocks.all (fun lb => decide lb.2.params.Nodup &&
      (blockSlots lb.2).all (fun s => decide (s ∈ f.slots.map (·.id)))) && FuncExtra.check f) &&
    decide (g.funcs.map (·.name)).Nodup

theorem ShapeExtra.check_iff (g : Cfg.Unit) : ShapeExtra.check g = true ↔ ShapeExtra g := by
  simp only [ShapeExtra.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, FuncExtra.check_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun f hf lb hlb => ((h1 f hf).1 lb hlb).1, fun f hf lb hlb => ((h1 f hf).1 lb hlb).2, h2,
      fun f hf => (h1 f hf).2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun f hf => ⟨fun lb hlb => ⟨h1 f hf lb hlb, h2 f hf lb hlb⟩, h4 f hf⟩, h3⟩

/-! ### The strict form, for totality and the pass contracts

`ShapeExtraI` is `ShapeExtra` with the per-instruction check `scaleOkI`
in place of `scaleOkB f`: it refuses every bitwise read-modify-write
(`Rules.armwSel`), write-only destination or not, so it does not depend
on the function. Totality (`Main.lin_checks_of_slice`) and the pass
contracts (`Opt.X64Keeps`, `Ssa.ssa_shapeExtra`, `Opt.shapeExtra_prune`)
carry it, and the pipeline's check (`ShapeExtra.check`) accepts what it
gives (`ShapeExtraI.toShapeExtra`). Totality does not yet admit atomic
programs (`Proof/Lower/LinChecks.lean`, `atom_untyped`); when it does,
this strict form is replaced by proofs that the passes keep `wonlyB`. -/

/-- `scaleOkB` for every function: a bitwise read-modify-write refused. -/
def scaleOkI : IR.Instr → Bool
  | .ptrDiff _ _ _ scale => decide (0 < scale) && decide (scale < 2 ^ 63)
  | .ptrAddDyn .. | .ptrDiffDyn .. => false
  | .bfload _ _ bf _ | .bfstore _ _ bf _ _ => decide (Rules.BfSel bf)
  | .armw op .. => Rules.armwSel op
  | _ => true

theorem scaleOkB_of_scaleOkI {f : Cfg.Func} {i : IR.Instr} (h : scaleOkI i = true) : scaleOkB f i = true := by
  cases i <;> simp_all [scaleOkI, scaleOkB]

/-- `instExtra` with `scaleOkI`. -/
def instExtraI : Cfg.Inst → Bool
  | .op i => scaleOkI i && i.sigOk
  | .alloc _ | .free _ => true
  | .dynAlloc .. | .alloca .. => false

theorem instExtra_of_instExtraI {f : Cfg.Func} {i : Cfg.Inst} (h : instExtraI i = true) : instExtra f i = true := by
  cases i with
  | op i =>
    simp only [instExtraI, Bool.and_eq_true] at h
    simp only [instExtra, scaleOkB_of_scaleOkI h.1, h.2, Bool.and_self]
  | _ => simpa [instExtraI, instExtra] using h

/-- `FuncExtra` with `instExtraI`. -/
structure FuncExtraI (f : Cfg.Func) : Prop where
  insts : ∀ lb ∈ f.blocks, ∀ i ∈ lb.2.body, instExtraI i = true
  terms : ∀ lb ∈ f.blocks, termExtra lb.2.term = true
  params : ∀ p ∈ f.params, paramOkB f p = true
  dyns : f.dyns = []

/-- **The strict form of `ShapeExtra`**, used by totality and the pass
contracts (`Opt.X64Keeps`): every function's `FuncExtraI`. To be replaced
by proofs that the passes keep `wonlyB` when totality admits atomic
programs (section comment above). -/
structure ShapeExtraI (g : Cfg.Unit) : Prop where
  blockParams : ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup
  slotRefs : ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, ∀ s ∈ blockSlots lb.2, s ∈ f.slots.map (·.id)
  names : (g.funcs.map (·.name)).Nodup
  funcs : ∀ f ∈ g.funcs, FuncExtraI f

theorem FuncExtraI.toFuncExtra {f : Cfg.Func} (h : FuncExtraI f) : FuncExtra f :=
  ⟨fun lb hlb i hi => instExtra_of_instExtraI (h.insts lb hlb i hi), h.terms, h.params, h.dyns⟩

theorem ShapeExtraI.toShapeExtra {g : Cfg.Unit} (h : ShapeExtraI g) : ShapeExtra g :=
  ⟨h.blockParams, h.slotRefs, h.names, fun f hf => (h.funcs f hf).toFuncExtra⟩

theorem lookup_eq_block (f : Cfg.Func) (l : IR.Label) : lookup f l = f.block l := by
  simp only [lookup, Cfg.Func.block]
  induction f.blocks with
  | nil => rfl
  | cons lb bs ih =>
    obtain ⟨l', b⟩ := lb
    by_cases h : l' = l
    · subst h; simp [List.lookup]
    · have h' : (l == l') = false := beq_false_of_ne (Ne.symm h)
      have h'' : (l' == l) = false := beq_false_of_ne h
      simp only [List.find?_cons, h'', List.lookup, h']
      exact ih

theorem termEdges_eq (t : Cfg.Term) : termEdges t = t.edges := by cases t <;> rfl

theorem Shape.of_ok {g : Cfg.Unit} (h : Cfg.Ok g) (hx : ShapeExtra g) : Shape g where
  funcs f hf :=
    have ok := h f hf
    { labels := ok.labels
      entry := by rw [lookup_eq_block]; exact ok.entry
      edges := by
        intro lb hlb e he
        rw [termEdges_eq] at he
        obtain ⟨b, hb, hp⟩ := ok.edges lb.1 lb.2 hlb e he
        exact ⟨b, by rw [lookup_eq_block]; exact hb, by simpa using congrArg List.length hp⟩
      blockParams := hx.blockParams f hf
      sig := ok.sig
      slots := ok.slotIds
      paramSlots := ok.params
      slotRefs := hx.slotRefs f hf }
  names := hx.names

/-- `Cfg.Ok`, with `ShapeExtra`, gives well-formed `Mx`. -/
theorem Select.ok_of_cfgOk {g : Cfg.Unit} (h : Cfg.Ok g) (hx : ShapeExtra g) : (selectWith opt cb g).Ok :=
  Select.ok (Shape.of_ok h hx)

end VerifiedCC.Backend.X64.Select
