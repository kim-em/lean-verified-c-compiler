/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Rules
import VerifiedCCLogic.PtrCells
import VerifiedCCLogic.Lvalue

/-!
# Assignment through an lvalue

(Sketch; the definition is normative.) `lhs = rhs` for an lvalue `lhs` that `locVal` locates (a variable, `*p`,
an array element `a[i]`, a member `e.i` or `p->i`), of a non-volatile
integer type other than `_Bool` (`intTy`) or of a pointer type
(`ptrTy`: an object or `void` pointer, accessed with chunk `.ptr`, or a
function pointer, with chunk `.fnPtr`, C17 6.5.16.1p1), with no `volatile` object declaration found through named
variables (`volFree`, the `namedObj` check), whose bytes are a
writable slot (`SlotAt`), and a right operand with a value: an integer
(`pureVal`) or a pointer (`ptrVal`). It evaluates silently to the value
`w`, and writes `w`'s bytes `bs` (`Mem.encode`) at the location
(`setMem m b off bs`, C17 6.5.16.1p2: the value replaces the object's).
The frontend converts the right operand to the assignment expression's
type, the type of the left operand after lvalue conversion (6.5.16p3,
6.3.2.1p2: unqualified, so `int *` for `int *restrict p`), so in its
ASTs `w` is of that type; the rule itself checks only `w`'s kind
(`AsgVal`). As `Assign` for a variable, on the way it passes
through the forms of `ASL`: the source, the node with its operands
partly evaluated (`PE`), and, if the store is deferred (`Red.defer`),
the pending store over the value.

* `exec_assignL`: the evaluation, against `C.Step`;
* `exec_assignLStmt`, `exec_nullForAssignL`: the statement `lhs = rhs;`
  and a `for` step;
* `asgL_int`, `asgL_ptr`, `asgL_fnPtr`: the premises for an integer, an
  object or `void` pointer, and a function pointer;
* `cellValAt_setMem_self`, `cellValAt_setMem_disjoint`,
  `ptrCellAt_setMem_disjoint`, `ptrCellAt_storePtrMem`: what the object
  reads back, and the objects of its block whose bytes are disjoint from
  the write unchanged. These lemmas say nothing of an overlapping object,
  such as another member of a union: its read depends on the bytes
  actually written (C17 6.5.2.3p3, footnote 97, 6.2.6.1p7), and may be
  unchanged.
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- The value `w` of the right operand, of the left one's kind: an
integer when the chunk `c` is an integer chunk, or a pointer when it is
`.ptr` or `.fnPtr` (both store a pointer as its eight fragments,
`Mem.encode`). Only the
value's kind is checked, not that the integer is in the range of the left
operand's type: that is the frontend's conversion of the right operand
(C17 6.5.16.1p2, 6.3.1.3p2), so a hand-built `unsigned char` assignment
of an unconverted `256` meets this. (Sketch; the definition is normative.) -/
def AsgVal (X : Ctx) (m : Mem) (lhs rhs : Ast.Expr) (c : Chunk) (w : Val) : Prop :=
  (∃ n s v, c = .int n s ∧ w = .int v ∧ intTy lhs.ty = true ∧ pureVal X m rhs = some v) ∨
    (∃ q, (c = .ptr ∨ c = .fnPtr) ∧ w = .ptr q ∧ ptrTy lhs.ty = true ∧ ptrVal X m rhs = some q)

/-- **The assignment `lhs = rhs`** writes the value `w`, in the bytes
`bs`, to the slot at offset `off` of block `b`, accessed with chunk `c`
at alignment `al`. -/
structure AsgL (X : Ctx) (m : Mem) (lhs rhs : Ast.Expr) (b off : Nat) (c : Chunk) (al : Nat) (w : Val)
    (bs : List AByte) : Prop where
  loc : locVal X m lhs = some (.blk b off .whole)
  vol : volFree X lhs = true
  acc : accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some (c, al)
  slot : SlotAt m b off c.size al
  enc : Mem.encode c w = some bs
  val : AsgVal X m lhs rhs c w

/-- The write of the assignment. -/
def asgLTouch (m : Mem) (lhs : Ast.Expr) (b off : Nat) (c : Chunk) : Touch :=
  ⟨true, b, off, c.size, false, false, MemberRepr m b off lhs, touchKindAt m b off c lhs⟩

/-- The pending store of the assignment (`Red.defer`). -/
def asgLPend (b off : Nat) (bs : List AByte) : PendStore := ⟨b, off, bs, false⟩

/-- The forms of the evaluation. -/
inductive ASL (X : Ctx) (m : Mem) (lhs rhs : Ast.Expr) (ty : QualType) (cat : ValueCat) (loc : SrcPos)
    (b off : Nat) (w : Val) (bs : List AByte) : RExpr → Mem → Prop
  | src : ASL X m lhs rhs ty cat loc b off w bs (.src (.mk (.assign lhs rhs) ty cat loc)) m
  | node {kl kr} : PE X m lhs kl → PE X m rhs kr → ASL X m lhs rhs ty cat loc b off w bs (.op (.assign lhs rhs) ty [kl, kr]) m
  | pend {fp} : ASL X m lhs rhs ty cat loc b off w bs (.pend (asgLPend b off bs) (.val w fp)) m
  | done {fp} : ASL X m lhs rhs ty cat loc b off w bs (.val w fp) (setMem m b off bs)

/-! ### Slots: stores and what they leave -/

section
variable {m : Mem} {b : BlockId} {off al : Nat}

theorem encode_length {c : Chunk} {w : Val} {bs : List AByte} (h : Mem.encode c w = some bs)
    (hc : (∃ n s v, c = .int n s ∧ w = .int v) ∨ ∃ q, (c = .ptr ∨ c = .fnPtr) ∧ w = .ptr q) : bs.length = c.size := by
  rcases hc with ⟨n, s, v, rfl, rfl⟩ | ⟨q, rfl | rfl, rfl⟩
  · rw [encode_int] at h; cases h; simp [bytesOfInt, Chunk.size]
  · rw [encode_ptr] at h; cases h; simp [ptrFrags_length, Chunk.size]
  · rw [encode_fnPtr] at h; cases h; simp [ptrFrags_length, Chunk.size]

/-- **A store into a slot**, of any chunk whose encoding of the value is
`bs`. -/
theorem store_slot {c : Chunk} {w : Val} {bs : List AByte} (h : SlotAt m b off c.size al)
    (he : Mem.encode c w = some bs) : m.Store c al (.blk b off .whole) w b off (setMem m b off bs) := by
  obtain ⟨blk, hb, hok, hw⟩ := h
  have := Mem.Store.mk (c := c) (v := w) (p := .blk b off .whole) (resolve_at hb hok) hb hw he
  simpa [setMem, hb, Mem.commit] using this

theorem store_slot_inv {c : Chunk} {w : Val} {bs : List AByte} (h : SlotAt m b off c.size al)
    (he : Mem.encode c w = some bs) {b' off' : Nat} {m' : Mem}
    (hs : m.Store c al (.blk b off .whole) w b' off' m') : b' = b ∧ off' = off ∧ m' = setMem m b off bs := by
  obtain ⟨blk, hb, hok, -⟩ := h
  cases hs with
  | mk hr hb' _ he' =>
    obtain ⟨rfl, rfl⟩ := resolve_at_inv hr
    rw [hb] at hb'; cases hb'
    rw [he] at he'; cases he'
    exact ⟨rfl, rfl, by simp [setMem, hb, Mem.commit]⟩

theorem SlotAt.nonvol {n : Nat} {blk : Block} (h : SlotAt m b off n al) (hb : m.blocks b = some blk) :
    blockVolFree blk = true := by
  obtain ⟨blk', hb', hok, -⟩ := h
  rw [hb] at hb'; cases hb'; exact hok.2.2.2.2.2.2.2

/-- **An integer object reads back what was stored into it**: `v`
wrapped to its `n` bytes (`intOfBytes_bytesOfInt`), `v` itself when
representable. -/
theorem cellValAt_setMem_self {n : Nat} {s : Bool} (h : ReadAt m b off n al) (v : Int) :
    cellValAt (setMem m b off ((bytesOfInt n v).map VerifiedCC.C.AByte.int)) b off n s al =
      some (wrapInt s n v) := by
  obtain ⟨blk, hb, hok⟩ := h
  have hl : ((bytesOfInt n v).map VerifiedCC.C.AByte.int).length = n := by simp [bytesOfInt]
  have hok' : ReadOK (Mem.setBytes blk off ((bytesOfInt n v).map VerifiedCC.C.AByte.int)) off n al := by
    simpa [ReadOK, BlkAligned, Block.isObject, Mem.setBytes, blockVolFree] using hok
  have hg := getBytes_setBytes_at blk off ((bytesOfInt n v).map VerifiedCC.C.AByte.int)
  rw [hl] at hg
  simp [cellValAt, setMem_blocks_self hb, hok', hg, intsOf_map, intOfBytes_bytesOfInt]

theorem getBytes_setBytes_disjoint (blk : Block) {off off' n : Nat} {bs : List AByte}
    (hd : off' + n ≤ off ∨ off + bs.length ≤ off') :
    Mem.getBytes (Mem.setBytes blk off bs) off' n = Mem.getBytes blk off' n := by
  apply List.ext_getElem (by simp [Mem.getBytes])
  intro i h1 h2
  simp only [Mem.getBytes, List.length_map, List.length_range] at h1 h2
  simp only [Mem.getBytes, Mem.setBytes, List.getElem_map, List.getElem_range]
  split
  · omega
  · rfl

/-- **A write leaves the rest of its block**: an integer object of the
block not overlapping the bytes written reads as before. -/
theorem cellValAt_setMem_disjoint {bs : List AByte} {off' n : Nat} {s : Bool} {al' : Nat}
    (hd : off' + n ≤ off ∨ off + bs.length ≤ off') :
    cellValAt (setMem m b off bs) b off' n s al' = cellValAt m b off' n s al' := by
  cases hb : m.blocks b with
  | none => simp [cellValAt, setMem_none hb, hb]
  | some blk =>
    have hok : ReadOK (Mem.setBytes blk off bs) off' n al' ↔ ReadOK blk off' n al' := by
      simp [ReadOK, BlkAligned, Block.isObject, Mem.setBytes, blockVolFree]
    simp [cellValAt, setMem_blocks_self hb, hb, getBytes_setBytes_disjoint blk hd, hok]

/-- As `cellValAt_setMem_disjoint`, for a pointer object. -/
theorem ptrCellAt_setMem_disjoint {bs : List AByte} {off' al' : Nat}
    (hd : off' + 8 ≤ off ∨ off + bs.length ≤ off') :
    ptrCellAt (setMem m b off bs) b off' al' = ptrCellAt m b off' al' := by
  cases hb : m.blocks b with
  | none => simp [ptrCellAt, setMem_none hb, hb]
  | some blk =>
    have hok : ReadOK (Mem.setBytes blk off bs) off' 8 al' ↔ ReadOK blk off' 8 al' := by
      simp [ReadOK, BlkAligned, Block.isObject, Mem.setBytes, blockVolFree]
    simp [ptrCellAt, setMem_blocks_self hb, hb, getBytes_setBytes_disjoint blk hd, hok]
end

/-! ### The premises -/

section
variable {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {b off : Nat} {al : Nat}

/-- **The premises for an integer**: `lhs` of integer type `t` with
access `.int n s`, written `v`'s `n` bytes. -/
theorem asgL_int {n : Nat} {s : Bool} {v : Int} (hl : locVal X m lhs = some (.blk b off .whole))
    (hv : volFree X lhs = true) (ht : intTy lhs.ty = true) (hacc : accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some (.int n s, al))
    (hs : SlotAt m b off n al) (hr : pureVal X m rhs = some v) :
    AsgL X m lhs rhs b off (.int n s) al (.int v) ((bytesOfInt n v).map VerifiedCC.C.AByte.int) :=
  ⟨hl, hv, hacc, by simpa [Chunk.size] using hs, encode_int n s v, .inl ⟨n, s, v, rfl, rfl, ht, hr⟩⟩

/-- **The premises for a pointer**: `lhs` of pointer type, written `q`'s
eight fragments. -/
theorem asgL_ptr {q : Ptr} (hl : locVal X m lhs = some (.blk b off .whole)) (hv : volFree X lhs = true)
    (ht : ptrTy lhs.ty = true) (hacc : accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some (.ptr, al)) (hs : SlotAt m b off 8 al)
    (hr : ptrVal X m rhs = some q) :
    AsgL X m lhs rhs b off .ptr al (.ptr q) (ptrFrags q) :=
  ⟨hl, hv, hacc, by simpa [Chunk.size] using hs, encode_ptr q, .inr ⟨q, .inl rfl, rfl, ht, hr⟩⟩

/-- **The premises for a function pointer**: `lhs` of function pointer
type (its access chunk `.fnPtr`), written `q`'s eight fragments, as for
an object pointer (C17 6.5.16.1p1: `dispatch.refine = dispatch.refine1`,
nauty.c:277). -/
theorem asgL_fnPtr {q : Ptr} (hl : locVal X m lhs = some (.blk b off .whole)) (hv : volFree X lhs = true)
    (ht : ptrTy lhs.ty = true) (hacc : accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some (.fnPtr, al))
    (hs : SlotAt m b off 8 al) (hr : ptrVal X m rhs = some q) :
    AsgL X m lhs rhs b off .fnPtr al (.ptr q) (ptrFrags q) :=
  ⟨hl, hv, hacc, by simpa [Chunk.size] using hs, encode_fnPtr q, .inr ⟨q, .inr rfl, rfl, ht, hr⟩⟩

variable {c : Chunk} {w : Val} {bs : List AByte}

theorem AsgL.len (h : AsgL X m lhs rhs b off c al w bs) : bs.length = c.size := by
  rcases h.val with ⟨n, s, v, rfl, rfl, -⟩ | ⟨q, hc, rfl, -⟩
  · exact encode_length h.enc (.inl ⟨n, s, v, rfl, rfl⟩)
  · exact encode_length h.enc (.inr ⟨q, hc, rfl⟩)

/-- The left operand's type: a non-volatile integer type other than
`_Bool`, or a pointer type. -/
theorem AsgL.ty (h : AsgL X m lhs rhs b off c al w bs) :
    lhs.ty.quals.volatile = false ∧ ((∃ k, lhs.ty.ty = .int k ∧ k ≠ .bool) ∨ ∃ q, lhs.ty.ty = .pointer q) := by
  rcases h.val with ⟨n, s, v, -, -, ht, -⟩ | ⟨q, -, -, ht, -⟩
  · obtain ⟨k, hk, hb, hv⟩ := intTy_ty ht; exact ⟨hv, .inl ⟨k, hk, hb⟩⟩
  · obtain ⟨q', hq, hv⟩ := ptrTy_ty ht; exact ⟨hv, .inr ⟨q', hq⟩⟩

theorem AsgL.rhs_good (h : AsgL X m lhs rhs b off c al w bs) : Good X m rhs := by
  rcases h.val with ⟨n, s, v, -, -, -, hr⟩ | ⟨q, -, -, -, hr⟩
  · exact .inl (by simp [hr])
  · exact .inr (.inr (.inl (by simp [hr])))

theorem AsgL.rhs_done (h : AsgL X m lhs rhs b off c al w bs) {kr : RExpr} (hk : PE X m rhs kr)
    (hd : kr.done.isSome) : ∃ fp, Reads fp ∧ kr = .val w fp := by
  rcases h.val with ⟨n, s, v, -, rfl, -, hr⟩ | ⟨q, -, rfl, -, hr⟩
  · obtain ⟨x, fp, hx, hf, rfl⟩ := hk.done_val hd (by simp [hr])
    rw [hr] at hx; cases hx; exact ⟨fp, hf, rfl⟩
  · obtain ⟨x, fp, hx, hf, rfl⟩ := hk.done_ptr hd (by simp [hr])
    rw [hr] at hx; cases hx; exact ⟨fp, hf, rfl⟩

theorem AsgL.lhs_done (h : AsgL X m lhs rhs b off c al w bs) {kl : RExpr} (hk : PE X m lhs kl)
    (hd : kl.done.isSome) : ∃ fp, Reads fp ∧ kl = .loc (.blk b off .whole) fp := by
  obtain ⟨q, fp, hq, hf, rfl⟩ := hk.done_loc hd (by simp [h.loc])
  rw [h.loc] at hq; cases hq; exact ⟨fp, hf, rfl⟩

/-! ### The node's steps -/

/-- The steps of the node with its operands evaluated that make a
value: the store. -/
theorem AsgL.red_val (h : AsgL X m lhs rhs b off c al w bs) {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : PE X m rhs kr) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m (.val v' fp') m') :
    v' = w ∧ m' = setMem m b off bs ∧ fp'.getLast? = some (asgLTouch m lhs b off c) ∧ Reads fp'.dropLast := by
  obtain ⟨htv, hty⟩ := h.ty
  have ha := h.acc
  cases hred
  all_goals first
    | (rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all [Ast.Expr.ty]; done)
    | (cases hl; done)
    | skip
  have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) _ = some _›
  have hst := ‹m.Store _ _ _ _ _ _ _›
  rw [ha] at hacc
  simp only [Option.some.injEq, Prod.mk.injEq] at hacc
  obtain ⟨rfl, rfl⟩ := hacc
  obtain ⟨f₁, hf₁, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
  cases hkl
  obtain ⟨f₂, hf₂, hkr⟩ := h.rhs_done hr (by simp [RExpr.done])
  cases hkr
  obtain ⟨rfl, rfl, rfl⟩ := store_slot_inv h.slot h.enc hst
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [asgLTouch]
  · simpa using reads_append hf₁ hf₂

/-- **The steps of the node**: the store, made or deferred. -/
theorem AsgL.red_node (h : AsgL X m lhs rhs b off c al w bs) {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : PE X m rhs kr) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m r' m') :
    (∃ fp, r' = .val w fp ∧ m' = setMem m b off bs) ∨
      (∃ fp, r' = .pend (asgLPend b off bs) (.val w fp) ∧ m' = m) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := h.red_val hl hr hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl', -⟩ := h.red_val hl hr hin
      rw [hl'] at hlast
      cases hlast
      obtain ⟨blk, hb, -⟩ := h.slot
      have hlen := h.len
      simp only [asgLTouch] at hb₁ hb₂ ⊢
      rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
      rw [setMem_blocks_self hb] at hb₂
      have hbe := Option.some.inj hb₂; subst hbe
      refine .inr ⟨fp₀, ?_, ?_⟩
      · have := getBytes_setBytes_at blk off bs
        rw [hlen] at this
        simp [asgLPend, this, rmwNode]
      · rw [← hlen]; exact setMem_revert hb rfl
    | pendLift _ hk => exact absurd hk (fun hk => getElem_pair_pend hl hr hk)
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .op _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- The node with its operands evaluated has a step, in any memory where
the slot is one. -/
theorem AsgL.red_exists (h : AsgL X m lhs rhs b off c al w bs) {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : PE X m rhs kr) (hdl : kl.done.isSome) (hdr : kr.done.isSome) {m₁ : Mem}
    (hs : SlotAt m₁ b off c.size al) : ∃ r' m', Red X (.op (.assign lhs rhs) ty [kl, kr]) m₁ r' m' := by
  obtain ⟨htv, -⟩ := h.ty
  obtain ⟨f₁, hf₁, rfl⟩ := h.lhs_done hl hdl
  obtain ⟨f₂, hf₂, rfl⟩ := h.rhs_done hr hdr
  exact ⟨_, _, .assign htv h.acc (noConflict_reads (by simp [hf₁, hf₂])) (store_slot hs h.enc)
    (not_writeClash_reads (reads_append hf₁ hf₂) _)⟩

theorem accessed_assign {l r : Ast.Expr} {ty : QualType} {kl kr : RExpr} {x : Ptr × QualType × Option Ast.Expr}
    (h : accessed (.op (.assign l r) ty [kl, kr]) = some x) :
    ∃ p f₁ v f₂, kl = .loc p f₁ ∧ kr = .val v f₂ ∧ x = (p, l.ty, some l) := by
  cases kl <;> cases kr <;>
    first | (simp [accessed] at h; done) | exact ⟨_, _, _, _, rfl, rfl, by simp [accessed] at h; exact h.symm⟩

/-- **The node is not undefined.** -/
theorem AsgL.not_redUB (h : AsgL X m lhs rhs b off c al w bs) {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : PE X m rhs kr) : ¬ RedUB X (.op (.assign lhs rhs) ty [kl, kr]) m := by
  obtain ⟨htv, hty⟩ := h.ty
  intro hu
  cases hu with
  | placed hrm hs hn =>
    exact hn (h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp)) (slotAt_revealMore hrm h.slot))
  | picked _ hrc =>
    obtain ⟨_, _, _, _, hrt, -⟩ := hrc
    simp [readTarget] at hrt
  | volObj hacc htv' hen hva hres hb₁ hvt hs =>
    obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨f₁', -, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
    cases hkl
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    exact not_volTouch (by simpa using namedObj_volFree h.vol) (h.slot.nonvol hb₁) hvt
  | volCplxStore hvol => simp [htv] at hvol
  | nullptrAccess hn =>
    cases kl <;> cases kr <;> simp only [NullptrRedex] at hn <;>
      (rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all)
  | bitField _ hbf => cases hbf; cases hl
  | volBitField hba =>
    cases kl <;> cases kr <;> first | (simp [bfAccessed] at hba; done) | (cases hl <;> simp_all [bfAccessed])
  | volAgg hacc _ _ htc =>
    obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all
  | earlyRead hl' => simp [compoundLhs] at hl'
  | earlyVolObj hl' => simp [compoundLhs] at hl'
  | volVa hva => simp [vaAccessed] at hva

end

/-! ### Inertness and the evaluation -/

section
variable {L : Linked} {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {b off : Nat} {c : Chunk} {al : Nat} {w : Val}
  {bs : List AByte}

theorem AsgL.inert_node (h : AsgL ⟨L, a⟩ m lhs rhs b off c al w bs) {ty : QualType} {kl kr : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) (hr : PE ⟨L, a⟩ m rhs kr) : Inert L a m (.op (.assign lhs rhs) ty [kl, kr]) := by
  obtain ⟨htv, hty⟩ := h.ty
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by
      intro _ _ _ _ hv
      cases hv with
      | store hvol => simp [htv] at hvol
    notVolRedex := by cases kl <;> cases kr <;> simp [VolRedex, htv]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp [AggNodeIn, *] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := h.not_redUB hl hr
    slice := fun hs => h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp)) h.slot }

theorem AsgL.red_pend (h : AsgL ⟨L, a⟩ m lhs rhs b off c al w bs) {fp : Footprint} {r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.pend (asgLPend b off bs) (.val w fp)) m r' m') :
    r' = .val w fp ∧ m' = setMem m b off bs := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', -⟩ := h.slot
    simp only [asgLPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [setMem, hb', asgLPend]⟩

theorem AsgL.inert_pend (h : AsgL ⟨L, a⟩ m lhs rhs b off c al w bs) {fp : Footprint} :
    Inert L a m (.pend (asgLPend b off bs) (.val w fp)) := by
  have hfire : ∀ m₁, SlotAt m₁ b off c.size al →
      ∃ r' m', Red ⟨L, a⟩ (.pend (asgLPend b off bs) (.val w fp)) m₁ r' m' := by
    intro m₁ hs
    obtain ⟨blk, hb, hok, -⟩ := hs
    exact ⟨_, _, .pendFire (by simpa [asgLPend] using hb) hok.2.1⟩
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ h; cases h
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intros; simp_all
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm _ hn => exact hn (hfire _ (slotAt_revealMore hrm h.slot))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ h.slot }

/-- The work left in the evaluation. -/
def asgLW (lhs rhs : Ast.Expr) : RExpr → Nat
  | .src _ => ew lhs + ew rhs + 3
  | .op _ _ kids => Wl kids + 2
  | .pend _ _ => 1
  | _ => 0

/-- **The steps of the evaluation.** -/
theorem step_ASL {E : EnvSpec} {log : List Event} (ha : AsgL ⟨L, a⟩ m lhs rhs b off c al w bs) {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {r : RExpr} {m' : Mem} (h : ASL ⟨L, a⟩ m lhs rhs ty cat loc b off w bs r m')
    (hd : r.done = none) {ec : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm ec) {l : Option Event}
    {st : State} (hs : Step L E log (.expr r ec k a stk m') l st) :
    l = none ∧ ∃ r' m'', st = .expr r' ec k a stk m'' ∧ ASL ⟨L, a⟩ m lhs rhs ty cat loc b off w bs r' m'' ∧
      asgLW lhs rhs r' < asgLW lhs rhs r := by
  cases h with
  | src =>
    have hin : Inert L a m (.src (.mk (.assign lhs rhs) ty cat loc)) := inert_src (by intros; simp)
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plug_src hp; exact hin)
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plugRet_src hp; exact hin)
      not_exprConflict_src hd hc hs
    obtain ⟨rfl, rfl⟩ := plug_src hp
    refine ⟨rfl, _, _, rfl, ?_⟩
    have hl : Good ⟨L, a⟩ m lhs := good_of_locVal ha.loc
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node (.src hl) (.src ha.rhs_good), by simp [asgLW, Wl, W]⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node kl kr hl hr =>
    have hpos : ∀ r₀ x r', Plug (.op (.assign lhs rhs) ty [kl, kr]) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact ha.inert_node hl hr
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hr; exact he₀.inert
    have hposr : ∀ r₀ x r', PlugRet (.op (.assign lhs rhs) ty [kl, kr]) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact ha.inert_node hl hr
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hr; exact he₀.inert
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert hpos hposr (not_exprConflict_node hl hr) hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
    · rcases ha.red_node hl hr hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
      · exact ⟨.done, by simp [asgLW]⟩
      · exact ⟨.pend, by simp [asgLW]⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hl
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨.node (back hx) hr, by simp [asgLW, Wl]; omega⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hr
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨.node hl (back hx), by simp [asgLW, Wl]; omega⟩
  | @pend fp =>
    have hpos : ∀ r₀ x r', Plug (.pend (asgLPend b off bs) (.val w fp)) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      cases hp with
      | here => exact ha.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x r', PlugRet (.pend (asgLPend b off bs) (.val w fp)) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      cases hp with
      | here => exact ha.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert hpos hposr not_exprConflict_pend hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := ha.red_pend hred
      exact ⟨.done, by simp [asgLW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => simp [RExpr.done] at hd

theorem step_ASL_exists {E : EnvSpec} {log : List Event} (ha : AsgL ⟨L, a⟩ m lhs rhs b off c al w bs)
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {r : RExpr} {m' : Mem}
    (h : ASL ⟨L, a⟩ m lhs rhs ty cat loc b off w bs r m') (hd : r.done = none) {ec : ExprCont} {k : Cont}
    {stk : List Frame} : ∃ st, Step L E log (.expr r ec k a stk m') none st := by
  cases h with
  | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
  | @node kl kr hl hr =>
    have hnc := not_exprConflict_node (ty := ty) hl hr
    cases hdl : kl.done with
    | none =>
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
      exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
    | some _ =>
      cases hdr : kr.done with
      | none =>
        obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hr hdr
        exact step_of_red hnc he₀.not_builtin (.kid (i := 1) rfl hp) hred
      | some _ =>
        obtain ⟨r', m'', hred⟩ := ha.red_exists (ty := ty) hl hr (by simp [hdl]) (by simp [hdr]) ha.slot
        exact step_of_red hnc rfl .here hred
  | pend =>
    obtain ⟨blk, hb, hok, -⟩ := ha.slot
    exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [asgLPend] using hb) hok.2.1)
  | done => simp [RExpr.done] at hd

/-- **An assignment through an lvalue evaluates silently to the right
operand's value `w`**, in the memory with `w`'s encoding `bs` written at
the location (`setMem m b off bs`). -/
theorem exec_assignL {E : EnvSpec} {log : List Event} (ha : AsgL ⟨L, a⟩ m lhs rhs b off c al w bs)
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {ec : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm ec) :
    Exec L E log (fun st => ∃ fp, st = .expr (.val w fp) ec k a stk (setMem m b off bs))
      (.expr (.src (.mk (.assign lhs rhs) ty cat loc)) ec k a stk m) := by
  suffices key : ∀ r m', ASL ⟨L, a⟩ m lhs rhs ty cat loc b off w bs r m' →
      Exec L E log (fun st => ∃ fp, st = .expr (.val w fp) ec k a stk (setMem m b off bs))
        (.expr r ec k a stk m') from key _ _ .src
  intro r
  induction hw : asgLW lhs rhs r using Nat.strongRecOn generalizing r with
  | ind n ih =>
    intro m' h
    cases hd : r.done with
    | some _ =>
      cases h with
      | done => exact .done ⟨_, rfl⟩
      | _ => simp [RExpr.done] at hd
    | none =>
      refine .step (step_ASL_exists ha h hd) (fun l st hs => (step_ASL ha h hd hc hs).1) ?_
      intro st hs
      obtain ⟨-, r', m'', rfl, h', hw'⟩ := step_ASL ha h hd hc hs
      exact ih _ (hw ▸ hw') r' rfl m'' h'

variable {E : EnvSpec} {log : List Event} {Q : State → Prop}

/-- **An assignment statement through an lvalue** (`p->v.next = q;`,
`data[i] = x;`). -/
theorem exec_assignLStmt {ty : QualType} {cat : ValueCat} {loc : SrcPos} {k : Cont} {stk : List Frame}
    (ha : AsgL ⟨L, a⟩ m lhs rhs b off c al w bs) (h : Exec L E log Q (.stmt .null k a stk (setMem m b off bs))) :
    Exec L E log Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m) :=
  only_exprS.exec <| (exec_assignL ha notAsm_discard).bind fun _ ⟨_, he⟩ => he ▸ only_discardV.exec h

/-- **A `for` step that is an assignment through an lvalue**. -/
theorem exec_nullForAssignL {cnd : Option Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {body : Stmt}
    {i : ForInit} {k : Cont} {stk : List Frame} (ha : AsgL ⟨L, a⟩ m lhs rhs b off c al w bs)
    (h : Exec L E log Q (.stmt (.for cnd (some (.mk (.assign lhs rhs) ty cat loc)) body i) k a stk
      (setMem m b off bs))) :
    Exec L E log Q (.stmt .null (.loopFor cnd (some (.mk (.assign lhs rhs) ty cat loc)) body i k) a stk m) :=
  exec_nullForStep (exec_assignL ha notAsm_forStep) fun _ ⟨fp, he⟩ => ⟨_, fp, _, he, h⟩

end

end VerifiedCC.Logic
