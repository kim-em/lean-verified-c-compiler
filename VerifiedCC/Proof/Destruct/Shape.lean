/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Destruct.Seq
import VerifiedCC.Proof.Alloc.Exec

/-!
# The shape of a destructed function

docs/design/SSA.md, section 4. What `Destruct.func` keeps (name,
signature, slots, parameters, entry), where its blocks are
(`block_dB`, `block_cases`, `block_split`: the original labels give the
destructed blocks, the labels above them the blocks on split edges), that
every block of the output has no parameters, that the scratch colour is
no register of the input (`ne_scratch`), and the unit-level lookups of
`Mx.lts` on destructed units (`findDef_unit`, `symsOf_unit`, ...), which
return the destructed function or the same value.
-/

namespace VerifiedCC.Proof.Destruct

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Destruct

/-! ### Abbreviations, over `Func.block` -/

/-- The destructed block `l`. -/
def dB (f : Func) (l : IR.Label) (b : Block) : Block := dBlock f.block (scratch f) (splitBase f) l b

/-- The destructed terminator of block `l`. -/
def dT (f : Func) (l : IR.Label) (t : Term) : Term := dTerm f.block (splitBase f) l t

/-- The moves at the end of a block. -/
def tailF (f : Func) (t : Term) : List Mx.Instr := tailMoves f.block (scratch f) t

/-- The sequentialised copy of an edge. -/
def seqF (f : Func) (e : Edge) : List (VReg × VReg) := seq (scratch f) (copies (f.paramsOf e.target) e)

/-- The moves of an edge. -/
def emF (f : Func) (e : Edge) : List Mx.Instr := (seqF f e).map fun p => mv p.1 p.2

/-- The block on a split edge. -/
def splitBlk (f : Func) (e : Edge) : Block := { params := [], body := emF f e, term := .jmp ⟨e.target, []⟩ }

/-- The split blocks of `f`. -/
def splitsF (f : Func) : List (IR.Label × Block) := f.blocks.flatMap (splits f.block (scratch f) (splitBase f))

theorem edgeMoves_eq (f : Func) (e : Edge) : edgeMoves f.block (scratch f) e = emF f e := rfl

/-- An edge has no moves exactly when it has no copies left after
coalescing. -/
theorem edgeMoves_isEmpty (blk : IR.Label → Option Block) (t : VReg) (e : Edge) :
    noMoves blk e = (edgeMoves blk t e).isEmpty := by
  unfold noMoves edgeMoves moves
  rw [List.isEmpty_map]
  apply Bool.eq_iff_iff.mpr
  simp only [List.isEmpty_iff, seq_eq_nil]

theorem noMoves_eq (f : Func) (e : Edge) : noMoves f.block e = (emF f e).isEmpty :=
  edgeMoves_isEmpty f.block (scratch f) e

theorem dB_eq (f : Func) (l : IR.Label) (b : Block) :
    dB f l b = { params := [], body := dropSelf b.body ++ tailF f b.term, term := dT f l b.term } := rfl

theorem tailF_jmp (f : Func) (e : Edge) : tailF f (.jmp e) = emF f e := rfl

theorem tailF_ne_jmp (f : Func) {t : Term} (h : ∀ e, t ≠ .jmp e) : tailF f t = [] := by
  cases t with
  | jmp e => exact absurd rfl (h e)
  | _ => rfl

theorem dT_jmp (f : Func) (l : IR.Label) (e : Edge) : dT f l (.jmp e) = .jmp ⟨e.target, []⟩ := rfl

/-- Edge `j` of a branch, destructed. -/
theorem dT_br (f : Func) (l : IR.Label) (w : Bits) (c : Cond) (x : VReg) (y : Opnd) (e₁ e₂ : Edge) :
    dT f l (.br w c x y e₁ e₂) = .br w c x y
      (if (emF f e₁).isEmpty then ⟨e₁.target, []⟩ else ⟨splitLabel (splitBase f) l 0, []⟩)
      (if (emF f e₂).isEmpty then ⟨e₂.target, []⟩ else ⟨splitLabel (splitBase f) l 1, []⟩) := by
  simp only [dT, dTerm, dEdge, edgeMoves_isEmpty f.block (scratch f), edgeMoves_eq]

theorem dT_ret (f : Func) (l : IR.Label) (v : Option (Bits × VReg)) : dT f l (.ret v) = .ret v := rfl
theorem dT_trap (f : Func) (l : IR.Label) : dT f l .trap = .trap := rfl

/-! ### What destruction keeps -/

@[simp] theorem func_name (f : Func) : (func f).name = f.name := rfl
@[simp] theorem func_sig (f : Func) : (func f).sig = f.sig := rfl
@[simp] theorem func_slots (f : Func) : (func f).slots = f.slots := rfl
@[simp] theorem func_params (f : Func) : (func f).params = f.params := rfl
@[simp] theorem func_entry (f : Func) : (func f).entry = f.entry := rfl

theorem func_blocks (f : Func) : (func f).blocks = f.blocks.map (fun lb => (lb.1, dB f lb.1 lb.2)) ++ splitsF f := by
  rw [func_eq]; rfl

@[simp] theorem unit_globals (m : Mx.Unit) : (Destruct.unit m).globals = m.globals := rfl
@[simp] theorem unit_decls (m : Mx.Unit) : (Destruct.unit m).decls = m.decls := rfl
@[simp] theorem unit_target (m : Mx.Unit) : (Destruct.unit m).target = m.target := rfl
@[simp] theorem unit_funcs (m : Mx.Unit) : (Destruct.unit m).funcs = m.funcs.map func := rfl

/-! ### The scratch colour and the new labels -/

theorem le_foldr_max {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ l.foldr max 0
  | [], h => nomatch h
  | y :: l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max h) (Nat.le_max_right _ _)

theorem ne_scratch {f : Func} {v : VReg} (h : v ∈ f.vregs) : v ≠ scratch f := by
  intro he
  have := le_foldr_max (List.mem_map.mpr ⟨v, h, rfl⟩ : v.id ∈ f.vregs.map (·.id))
  rw [he] at this
  simp only [scratch] at this
  omega

theorem lt_splitBase {f : Func} {l : Nat} (h : l ∈ f.blocks.map (·.1)) : l < splitBase f :=
  Nat.lt_succ_of_le (le_foldr_max h)

theorem block_label {f : Func} {l : IR.Label} {b : Block} (h : f.block l = some b) : l ∈ f.blocks.map (·.1) :=
  List.mem_map.mpr ⟨(l, b), Func.block_mem h, rfl⟩

theorem vregs_block {f : Func} {l : IR.Label} {b : Block} (h : f.block l = some b) {v : VReg} (hv : v ∈ b.vregs) :
    v ≠ scratch f :=
  ne_scratch (block_vregs_sub h v hv)

theorem uses_vregs {i : Mx.Instr} {v : VReg} (h : v ∈ i.uses) : v ∈ i.vregs := by
  cases i with
  | callInd g args ret =>
    simp only [Mx.Instr.uses, List.mem_cons] at h
    simp only [Mx.Instr.vregs, List.cons_append, List.mem_cons, List.mem_append]
    rcases h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  | _ => simp_all [Mx.Instr.uses, Mx.Instr.vregs]

theorem term_uses_vregs {t : Term} {v : VReg} (h : v ∈ t.uses) : v ∈ t.vregs := by
  cases t <;> simp_all [Mx.Term.uses, Mx.Term.vregs, Edge.vregs]

theorem body_vregs {b : Block} {i : Mx.Instr} (hi : i ∈ b.body) {v : VReg} (hv : v ∈ i.vregs) : v ∈ b.vregs := by
  unfold Block.vregs
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi, hv⟩))

theorem term_vregs {b : Block} {v : VReg} (hv : v ∈ b.term.vregs) : v ∈ b.vregs := by
  unfold Block.vregs; exact List.mem_append_right _ hv

theorem params_vregs {b : Block} {v : VReg} (hv : v ∈ b.params) : v ∈ b.vregs := by
  unfold Block.vregs; exact List.mem_append_left _ (List.mem_append_left _ hv)

theorem edge_args_vregs {t : Term} {e : Edge} (he : e ∈ t.edges) {v : VReg} (hv : v ∈ e.args) : v ∈ t.vregs := by
  cases t <;> simp_all [Mx.Term.edges, Mx.Term.vregs, Edge.vregs]
  rcases he with rfl | rfl <;> simp [hv]

/-! ### Blocks -/

theorem block_of_mem : ∀ {bl : List (IR.Label × Block)}, (bl.map (·.1)).Nodup → ∀ {lb : IR.Label × Block}, lb ∈ bl →
    (bl.find? (·.1 == lb.1)).map (·.2) = some lb.2
  | [], _, _, h => nomatch h
  | x :: bl, hnd, lb, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have hne : x.1 ≠ lb.1 := fun he =>
        (List.nodup_cons.mp hnd).1 (by show x.1 ∈ _; rw [he]; exact List.mem_map_of_mem (f := (·.1)) h)
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact block_of_mem (List.nodup_cons.mp hnd).2 h

theorem block_eq_of_mem {f : Func} (hok : f.Ok) {l : IR.Label} {b : Block} (h : (l, b) ∈ f.blocks) :
    f.block l = some b :=
  block_of_mem hok.labels h

theorem find_map_dB (f : Func) (l : IR.Label) :
    ((f.blocks.map (fun lb => (lb.1, dB f lb.1 lb.2))).find? (·.1 == l)) =
      (f.blocks.find? (·.1 == l)).map (fun lb => (lb.1, dB f lb.1 lb.2)) := by
  rw [List.find?_map]; rfl

/-- **An original label gives the destructed block.** -/
theorem block_dB {f : Func} {l : IR.Label} {b : Block} (h : f.block l = some b) : (func f).block l = some (dB f l b) := by
  unfold Func.block at h ⊢
  rw [func_blocks, List.find?_append, find_map_dB]
  cases hf : f.blocks.find? (·.1 == l) with
  | none => rw [hf] at h; cases h
  | some lb =>
    rw [hf] at h
    cases h
    have : lb.1 = l := by simpa using List.find?_some hf
    simp [this]

theorem block_cases {f : Func} {l : IR.Label} {b' : Block} (h : (func f).block l = some b') :
    (∃ b, f.block l = some b ∧ b' = dB f l b) ∨ (f.block l = none ∧ (l, b') ∈ splitsF f) := by
  cases hb : f.block l with
  | some b => exact .inl ⟨b, rfl, by rw [block_dB hb] at h; cases h; rfl⟩
  | none =>
    refine .inr ⟨rfl, ?_⟩
    unfold Func.block at h hb
    rw [func_blocks, List.find?_append, find_map_dB] at h
    cases hf : f.blocks.find? (·.1 == l) with
    | some lb => rw [hf] at hb; cases hb
    | none =>
      rw [hf] at h
      simp only [Option.map_none, Option.none_or] at h
      cases hs : (splitsF f).find? (·.1 == l) with
      | none => rw [hs] at h; cases h
      | some lb =>
        rw [hs] at h
        cases h
        have : lb.1 = l := by simpa using List.find?_some hs
        rw [← this]
        exact List.mem_of_find?_eq_some hs

/-- Edge `j` (0 or 1) of a branch. -/
def brEdge (j : Nat) (e₁ e₂ : Edge) : Edge := if j = 0 then e₁ else e₂

theorem mem_splitOf {f : Func} {l j : Nat} {e : Edge} {lb : IR.Label × Block}
    (h : lb ∈ splitOf f.block (scratch f) (splitBase f) l j e) :
    lb = (splitLabel (splitBase f) l j, splitBlk f e) ∧ emF f e ≠ [] := by
  unfold splitOf at h
  split at h
  · simp at h
  · rename_i hne
    simp only [List.mem_singleton] at h
    exact ⟨h, by simpa [noMoves_eq] using hne⟩

theorem mem_splitsF {f : Func} {l' : IR.Label} {b' : Block} (h : (l', b') ∈ splitsF f) :
    ∃ l b w c x y e₁ e₂ j, (l, b) ∈ f.blocks ∧ b.term = .br w c x y e₁ e₂ ∧ j < 2 ∧
      l' = splitLabel (splitBase f) l j ∧ b' = splitBlk f (brEdge j e₁ e₂) ∧ emF f (brEdge j e₁ e₂) ≠ [] := by
  obtain ⟨⟨l, b⟩, hlb, hm⟩ := List.mem_flatMap.mp h
  unfold splits at hm
  revert hm
  cases ht : b.term with
  | br w c x y e₁ e₂ =>
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨he, hne⟩ := mem_splitOf hm
      cases he
      exact ⟨l, b, w, c, x, y, e₁, e₂, 0, hlb, ht, by omega, rfl, rfl, hne⟩
    · obtain ⟨he, hne⟩ := mem_splitOf hm
      cases he
      exact ⟨l, b, w, c, x, y, e₁, e₂, 1, hlb, ht, by omega, rfl, rfl, hne⟩
  | _ => intro hm; simp at hm

theorem splitLabel_ge (f : Func) (l j : Nat) : splitBase f ≤ splitLabel (splitBase f) l j := by
  unfold splitLabel; omega

/-- **A split label gives the block on that edge.** -/
theorem block_split {f : Func} (hok : f.Ok) {l : IR.Label} {b : Block} {w : Bits} {c : Cond} {x : VReg} {y : Opnd}
    {e₁ e₂ : Edge} {j : Nat} (hb : f.block l = some b) (ht : b.term = .br w c x y e₁ e₂) (hj : j < 2) {b' : Block}
    (h : (func f).block (splitLabel (splitBase f) l j) = some b') : b' = splitBlk f (brEdge j e₁ e₂) := by
  rcases block_cases h with ⟨b0, hb0, _⟩ | ⟨_, hm⟩
  · have := lt_splitBase (block_label hb0)
    have := splitLabel_ge f l j
    omega
  · obtain ⟨l0, b0, w0, c0, x0, y0, e₁', e₂', j0, hlb, ht0, hj0, hlab, rfl, _⟩ := mem_splitsF hm
    have hlab' : (splitBase f + 2 * l + j : Nat) = splitBase f + 2 * l0 + j0 := hlab
    have hl : @Eq Nat l0 l := by omega
    have hjj : j0 = j := by omega
    subst hl hjj
    have := block_eq_of_mem hok hlb
    rw [hb] at this
    cases this
    rw [ht] at ht0
    cases ht0
    rfl

theorem block_split_some {f : Func} {l : IR.Label} {b : Block} {w : Bits} {c : Cond} {x : VReg} {y : Opnd}
    {e₁ e₂ : Edge} {j : Nat} (hb : f.block l = some b) (ht : b.term = .br w c x y e₁ e₂) (hj : j < 2)
    (hne : emF f (brEdge j e₁ e₂) ≠ []) : ∃ b', (func f).block (splitLabel (splitBase f) l j) = some b' := by
  have hmem : (splitLabel (splitBase f) l j, splitBlk f (brEdge j e₁ e₂)) ∈ splitsF f := by
    refine List.mem_flatMap.mpr ⟨(l, b), Func.block_mem hb, ?_⟩
    unfold splits
    simp only [ht]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · refine List.mem_append_left _ ?_
      have hne0 : emF f e₁ ≠ [] := by simpa [brEdge] using hne
      simp [splitOf, hne0, splitBlk, edgeMoves_eq, brEdge, noMoves_eq]
    · refine List.mem_append_right _ ?_
      have hne0 : emF f e₂ ≠ [] := by simpa [brEdge] using hne
      simp [splitOf, hne0, splitBlk, edgeMoves_eq, brEdge, noMoves_eq]
  unfold Func.block
  rw [func_blocks, List.find?_append, find_map_dB]
  have hnone : f.blocks.find? (·.1 == splitLabel (splitBase f) l j) = none := by
    refine List.find?_eq_none.mpr fun lb hlb he => ?_
    have h1 := lt_splitBase (List.mem_map.mpr ⟨lb, hlb, rfl⟩ : lb.1 ∈ f.blocks.map (·.1))
    have h2 := splitLabel_ge f l j
    have : @Eq Nat lb.1 (splitLabel (splitBase f) l j) := by simpa using he
    omega
  rw [hnone]
  simp only [Option.map_none, Option.none_or]
  cases hs : (splitsF f).find? (·.1 == splitLabel (splitBase f) l j) with
  | some lb => exact ⟨lb.2, rfl⟩
  | none => exact absurd (List.find?_eq_none.mp hs _ hmem) (by simp)

/-- Every block of a destructed function has no parameters. -/
theorem params_nil {f : Func} {lb : IR.Label × Block} (h : lb ∈ (func f).blocks) : lb.2.params = [] := by
  rw [func_blocks] at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨lb0, _, rfl⟩ := List.mem_map.mp h; rfl
  · obtain ⟨l, b, _, _, _, _, _, _, _, _, _, _, _, he, _⟩ := mem_splitsF (l' := lb.1) (b' := lb.2) h
    rw [he]; rfl

theorem block_params_nil {f : Func} {l : IR.Label} {b' : Block} (h : (func f).block l = some b') : b'.params = [] :=
  params_nil (lb := (l, b')) (Func.block_mem h)

/-- A destructed edge, to a block without parameters, keeps the registers. -/
theorem takeEdge_func {a' : Act} {f : Func} (hfn : a'.fn = func f) (l : IR.Label) :
    takeEdge a' ⟨l, []⟩ = ((func f).block l).map fun b' => (a'.regs, b') := by
  unfold takeEdge
  rw [hfn]
  cases hb : (func f).block l with
  | none => rfl
  | some b' =>
    simp [block_params_nil hb, assignParams]

/-- The target block of an edge of a well-formed function, and its arity. -/
theorem edge_target {f : Func} (hok : f.Ok) {l : IR.Label} {b : Block} (hb : f.block l = some b) {e : Edge}
    (he : e ∈ b.term.edges) : ∃ bt, f.block e.target = some bt ∧ bt.params.length = e.args.length := by
  have := hok.edges (l, b) (Func.block_mem hb) e he
  unfold Func.edgeOk at this
  cases hbt : f.block e.target with
  | none => rw [hbt] at this; cases this
  | some bt => rw [hbt] at this; exact ⟨bt, rfl, by simpa using this⟩

theorem paramsOf_eq {f : Func} {l : IR.Label} {b : Block} (h : f.block l = some b) : f.paramsOf l = b.params := by
  rw [Func.paramsOf_def, h]; rfl

/-! ### Moves -/

theorem rename_id_base (b : Base) : b.rename id = b := by cases b <;> rfl
theorem rename_id_addr (a : Addr) : a.rename id = a := by
  rcases a with ⟨b, i, d⟩; cases i <;> simp [Addr.rename, rename_id_base]
theorem rename_id_opnd (o : Opnd) : o.rename id = o := by
  cases o <;> simp [Opnd.rename, rename_id_addr]

theorem rename_id_arg : Arg.rename id = id := by funext x; rfl

theorem rename_id_instr (i : Mx.Instr) : i.rename id = i := by
  cases i <;> simp [Mx.Instr.rename, rename_id_opnd, rename_id_addr, rename_id_arg]

theorem setW_b64 (ρ : Regs) (d : VReg) (v : BitVec 64) : ρ.setW .b64 d (low .b64 v) = ρ.set d v := by
  simp [Regs.setW, low, Bits.n]

theorem exec_mv (P : List Mx.Unit) (FL : Bridge.FlatLayout) (R : Nat → Bool) (a : Act) (m : FMem) (d s : VReg) :
    exec P FL R a m (mv d s) = .ok (a.regs.set d (a.regs s), m) := by
  simp only [mv, exec, readOp, Alloc.res_ok_bind]
  rw [setW_b64]; rfl

theorem isSelf_eq {i : Mx.Instr} (h : isSelf i = true) : ∃ d, i = mv d d := by
  cases i with
  | mov w d s =>
    cases w <;> cases s <;> simp [isSelf] at h
    subst h; exact ⟨_, rfl⟩
  | _ => simp [isSelf] at h

theorem isSelf_mv (d s : VReg) (h : d ≠ s) : isSelf (mv d s) = false := by
  simp [isSelf, mv, h]

/-- A body is self-moves followed by its first other instruction, or
self-moves only. -/
theorem split_self : ∀ code : List Mx.Instr, ∃ sl rest, code = sl ++ rest ∧ (∀ i ∈ sl, isSelf i = true) ∧
    dropSelf code = dropSelf rest ∧ (rest = [] ∨ ∃ i r, rest = i :: r ∧ isSelf i = false)
  | [] => ⟨[], [], rfl, by simp, rfl, .inl rfl⟩
  | i :: is => by
    cases h : isSelf i with
    | false => exact ⟨[], i :: is, rfl, by simp, rfl, .inr ⟨i, is, rfl, h⟩⟩
    | true =>
      obtain ⟨sl, rest, rfl, hs, hd, hr⟩ := split_self is
      refine ⟨i :: sl, rest, rfl, ?_, ?_, hr⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact h
        · exact hs j hj
      · simp [dropSelf, h] at hd ⊢; exact hd

theorem dropSelf_cons_false {i : Mx.Instr} {is : List Mx.Instr} (h : isSelf i = false) :
    dropSelf (i :: is) = i :: dropSelf is := by
  simp [dropSelf, h]

theorem dropSelf_sub {i : Mx.Instr} {code : List Mx.Instr} (h : i ∈ dropSelf code) : i ∈ code :=
  (List.mem_filter.mp h).1

/-! ### Units -/

variable (P : List Mx.Unit) (FL : Bridge.FlatLayout)

theorem zipIdx_unit : (P.map Destruct.unit).zipIdx = P.zipIdx.map fun (g, u) => (Destruct.unit g, u) := by
  rw [List.zipIdx_map]; rfl

theorem funcsOf_unit : funcsOf (P.map Destruct.unit) = (funcsOf P).map fun p => (p.1, func p.2) := by
  unfold funcsOf
  rw [zipIdx_unit, List.flatMap_map, List.map_flatMap]
  congr 1; funext x
  simp [Destruct.unit, List.map_map, Function.comp_def]

theorem findDef_unit (s : C.Sym) :
    findDef (P.map Destruct.unit) s = (findDef P s).map fun p => (p.1, func p.2) := by
  unfold findDef
  rw [funcsOf_unit, List.find?_map]
  rfl

theorem findDirect_unit (u : Nat) (f : SymRef) :
    findDirect (P.map Destruct.unit) u f = (findDirect P u f).map fun p => (p.1, func p.2) :=
  findDef_unit P _

theorem findByAddr_unit (fa : Nat) :
    findByAddr (P.map Destruct.unit) FL fa = (findByAddr P FL fa).map fun p => (p.1, func p.2) := by
  unfold findByAddr
  rw [funcsOf_unit, List.find?_map]
  rfl

theorem symsOf_unit : symsOf (P.map Destruct.unit) = symsOf P := by
  unfold symsOf
  rw [zipIdx_unit, List.flatMap_map]
  congr 1; funext x
  simp [Destruct.unit, List.map_map, Function.comp_def]

theorem isFuncSym_unit : isFuncSym (P.map Destruct.unit) = isFuncSym P := by
  funext s
  unfold isFuncSym
  rw [zipIdx_unit, List.any_map]
  congr 1; funext x
  simp [Destruct.unit, Function.comp_def, List.any_map]

theorem symAt_unit : symAt (P.map Destruct.unit) FL = symAt P FL := by
  funext x
  unfold symAt
  rw [symsOf_unit, isFuncSym_unit]

theorem readOnly_unit : readOnly (P.map Destruct.unit) FL = readOnly P FL := by
  funext x
  unfold readOnly
  rw [zipIdx_unit, List.any_map]
  rfl

theorem writable_unit : writable (P.map Destruct.unit) FL = writable P FL := by
  funext h x
  unfold writable
  rw [symsOf_unit, zipIdx_unit, List.any_map]
  rfl

theorem declFits_unit : declFits (P.map Destruct.unit) = declFits P := by
  funext name args ret
  unfold declFits
  rw [List.all_map]
  rfl

theorem EnvResp_unit : EnvResp (P.map Destruct.unit) FL (.windows FL) = EnvResp P FL (.windows FL) := by
  unfold EnvResp; rw [symsOf_unit, readOnly_unit]

theorem EnvRespBad_unit : EnvRespBad (P.map Destruct.unit) FL (.windows FL) = EnvRespBad P FL (.windows FL) := by
  unfold EnvRespBad; rw [symsOf_unit, readOnly_unit]

theorem exec_unit : exec (P.map Destruct.unit) FL = exec P FL := by
  funext R a m i
  cases i <;> simp only [exec, writable_unit]

theorem vexec_unit : vexec (P.map Destruct.unit) FL = vexec P FL := by
  funext R Ro a m i
  cases i <;> simp only [vexec, writable_unit]

theorem aexec_unit : aexec (P.map Destruct.unit) FL = aexec P FL := by
  funext R a m i
  cases i <;> simp only [aexec, writable_unit]

/-- A function found in the units is one of a unit's functions. -/
theorem findDef_mem {s : C.Sym} {u : Nat} {fn : Func} (h : findDef P s = some (u, fn)) : ∃ m ∈ P, fn ∈ m.funcs := by
  have hm := List.mem_of_find?_eq_some h
  unfold funcsOf at hm
  obtain ⟨⟨g, u'⟩, hg, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨fn', hfn, he⟩ := List.mem_map.mp hm
  cases he
  exact ⟨g, List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hg), hfn⟩

theorem findByAddr_mem {fa : Nat} {u : Nat} {fn : Func} (h : findByAddr P FL fa = some (u, fn)) :
    ∃ m ∈ P, fn ∈ m.funcs := by
  have hm := List.mem_of_find?_eq_some h
  unfold funcsOf at hm
  obtain ⟨⟨g, u'⟩, hg, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨fn', hfn, he⟩ := List.mem_map.mp hm
  cases he
  exact ⟨g, List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hg), hfn⟩

end VerifiedCC.Proof.Destruct
