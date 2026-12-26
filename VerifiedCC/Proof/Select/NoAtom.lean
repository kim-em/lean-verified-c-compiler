/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Ok

/-!
# Selected code before an atomic access has none

`Mx.Step.exec` steps an instruction only where it is no atomic access
that hits a volatile byte (`Mx.atomHit`; docs/design/ATOMICS.md,
A5-1c-iii-b, with the frames' volatile slot bytes since A4). Selection's
simulation steps the code it emits by `Step.exec` one instruction at a
time; this file shows that code has no atomic access but where the
simulation steps it by its own rules: every instruction of a tile of a
non-atomic instruction, of the code before a selected atomic
operation's access, of a terminator's code, and of the new entry block's
code is an `Mx` instruction other than an atomic access (`NoAtom`), so
it does not hit (`NoAtom.atomHit`).

* `selInstr_noAtom`: the whole code of an instruction other than an
  atomic operation;
* `selInstr_dropLast_noAtom`: all but the last instruction of any
  instruction's code;
* `selTerm_noAtom`, `entry_noAtom`: a terminator's code, and the entry
  block's.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR Rules

/-- Code with no `Mx` atomic access (`afence`, which accesses nothing, is
allowed). -/
def NoAtom (is : List Mx.Instr) : Prop := ∀ i ∈ is, i.isAtomic = false ∨ i = .afence

theorem NoAtom.nil : NoAtom [] := fun _ h => nomatch h

theorem NoAtom.append {a b : List Mx.Instr} (ha : NoAtom a) (hb : NoAtom b) : NoAtom (a ++ b) := by
  intro i h; rcases List.mem_append.1 h with h | h
  · exact ha i h
  · exact hb i h

theorem NoAtom.sub {a b : List Mx.Instr} (h : NoAtom b) (hs : ∀ i ∈ a, i ∈ b) : NoAtom a := fun i hi => h i (hs i hi)

/-- Instructions all non-atomic satisfy `NoAtom`. -/
theorem NoAtom.of_mem {is : List Mx.Instr} (h : ∀ i ∈ is, i.isAtomic = false) : NoAtom is := fun i hi => .inl (h i hi)

/-- A straight-line instruction is non-atomic or is `afence`. -/
theorem noAtom_of_straight {i : Mx.Instr} (h : i.straight = true) : i.isAtomic = false ∨ i = .afence := by
  cases i <;> simp_all [Mx.Instr.straight, Mx.Instr.isAtomic]

theorem NoAtom.of_codeIn {S : SlotId → Prop} {G : SymRef → Prop} {is : List Mx.Instr} (h : CodeIn S G is) :
    NoAtom is := fun i hi => noAtom_of_straight (h i hi).1

/-- An instruction of code with no atomic access does not hit. -/
theorem NoAtom.atomHit {FL : Bridge.FlatLayout} {a : Mx.Act} {stk : List Mx.Frame}
    {is : List Mx.Instr} (h : NoAtom is) {i : Mx.Instr} (hi : i ∈ is) : Mx.atomHit FL a stk i = false := by
  rcases h i hi with h | rfl
  · exact Mx.atomHit_of_not_atomic FL h
  · rfl

section

variable {opt : List Rule} {va : VaOffs}

private theorem eIn {t : Sty} (e : Expr t) : ExprIn (fun _ => True) (fun _ => True) e :=
  ⟨fun _ _ => trivial, fun _ _ => trivial⟩

private theorem addrNA (p : Expr .ptr) (k : Nat) : NoAtom (selAddr (ET opt) p k).1 :=
  NoAtom.of_codeIn (selAddr_in opt p k (eIn p)).1

private theorem toRegNA {t : Sty} (e : Expr t) (k : Nat) : NoAtom (toReg (ET opt t e k)).1 :=
  NoAtom.of_codeIn (toReg_selExpr_in opt e k (eIn e))

private theorem exprNA {t : Sty} (e : Expr t) (k : Nat) : NoAtom (ET opt t e k).1 :=
  NoAtom.of_codeIn (selExpr_in opt e k (eIn e))

private theorem argsNA (es : List AExpr) (k : Nat) : NoAtom (selArgs (ET opt) es k).1 :=
  NoAtom.of_codeIn (selArgs_in opt es k fun a _ => eIn a.2)

private theorem one {i : Mx.Instr} (h : i.isAtomic = false) : NoAtom [i] := by
  intro j hj; simp only [List.mem_singleton] at hj; subst hj; exact .inl h

/-- A bit-field access's code (BF-2) has no atomic access. -/
private theorem bfNA {a : Mx.Addr} {o : Mx.Opnd} {y : Mx.Instr} (h : BfInstr a o y) : y.isAtomic = false := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
    ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl

/-- **The code of an instruction other than an atomic operation** has no
atomic access. -/
theorem selInstr_noAtom (i : IR.Instr) (ha : i.isAtomic = false) (k : Nat) : NoAtom (selInstr opt va i k).1 := by
  cases i with
  | call dst f sig args =>
    cases f with
    | direct f => rw [selInstr_direct]; exact (argsNA args k).append (one rfl)
    | indirect p => rw [selInstr_indirect]; exact ((toRegNA p k).append (argsNA args _)).append (one rfl)
  | vload x p al q => rw [selInstr_vload]; exact (addrNA p k).append (one rfl)
  | vstore p v al => rw [selInstr_vstore]; exact ((addrNA p k).append (exprNA v _)).append (one rfl)
  | vaStart p =>
    rw [selInstr_vaStart]
    rcases va with _ | ⟨gp, fp, o⟩
    · exact NoAtom.nil
    refine (addrNA p k).append (NoAtom.of_mem fun y hy => ?_)
    simp only [vaStartCode, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | vaEnd p => rw [selInstr_vaEnd]; exact NoAtom.nil
  | vaCopy d s =>
    rw [selInstr_vaCopy]
    refine ((addrNA d k).append (addrNA s _)).append (NoAtom.of_mem fun y hy => ?_)
    simp only [vaCopyCode, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | vaArg x p fn =>
    rw [selInstr_vaArg]
    refine (addrNA p k).append (NoAtom.of_mem fun y hy => ?_)
    simp only [vaArgCode, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> rfl
  | aload | astore | armw | afence | asfence => simp [IR.Instr.isAtomic] at ha
  | ptrAddDyn | ptrDiffDyn => exact NoAtom.nil
  | bfload x p bf sz =>
    rw [selInstr_bfload]
    exact (addrNA p k).append (NoAtom.of_mem fun y hy => bfNA (bfLoadCode_bf (o := .imm 0) hy))
  | bfstore p v bf sz ini =>
    rw [selInstr_bfstore]
    exact ((addrNA p k).append (exprNA v _)).append (NoAtom.of_mem fun y hy => bfNA (bfStoreCode_bf hy))
  | _ =>
    rw [selInstr_tile opt va (fun _ _ _ _ h => by cases h) rfl rfl rfl rfl]
    exact NoAtom.of_codeIn (tileInstr_in (S := fun _ => True) (G := fun _ => True) opt _
      ⟨fun _ _ => trivial, fun _ _ => trivial⟩ k)

/-- **All but the last instruction of any instruction's code** have no
atomic access: an atomic operation's code is its operands' code, then
the access. -/
theorem selInstr_dropLast_noAtom (i : IR.Instr) (k : Nat) : NoAtom (selInstr opt va i k).1.dropLast := by
  cases hat : i.isAtomic with
  | false => exact (selInstr_noAtom i hat k).sub fun _ h => List.dropLast_subset _ h
  | true =>
    cases i with
    | aload x p al o kd => rw [selInstr_aload, List.dropLast_concat]; exact addrNA p k
    | astore p v al o =>
      rw [selInstr_astore, List.dropLast_concat]; exact (addrNA p k).append (toRegNA v _)
    | armw op x p v al o kd =>
      rw [selInstr_armw]
      split
      · rw [List.dropLast_concat]; exact (addrNA p k).append (toRegNA v _)
      · exact NoAtom.nil
    | afence o => rw [selInstr_afence]; cases o <;> exact NoAtom.nil
    | asfence o => rw [selInstr_asfence]; exact NoAtom.nil
    | _ => simp [IR.Instr.isAtomic] at hat

private theorem selEdge_code (T : Rules.ETiler) (e : Cfg.Edge) (k : Nat) : (selEdge T e k).1 = (selArgs T e.args k).1 := by
  unfold selEdge; split; rename_i h; rw [h]

/-- A terminator's code has no atomic access. -/
theorem selTerm_noAtom (cb : Bool) (t : Cfg.Term) (k : Nat) : NoAtom (selTerm opt cb t k).1 := by
  cases t with
  | jump e => rw [selTerm_jump, selEdge_code]; exact argsNA _ _
  | branch c t f =>
    rcases selTerm_branch_cases opt cb c t f k with h | ⟨w', s', op, a, b, -, -, he⟩
    · rw [selTerm_branch opt cb c t f k h, selEdge_code, selEdge_code]
      exact ((toRegNA c k).append (argsNA _ _)).append (argsNA _ _)
    · rw [he]
      simp only [cmpBranchK, selEdge_code]
      exact (((toRegNA a k).append (exprNA b _)).append (argsNA _ _)).append (argsNA _ _)
  | ret v first =>
    rcases v with _ | ⟨t, e⟩
    · rw [selTerm_retNone]; exact NoAtom.nil
    · rw [selTerm_ret]; exact toRegNA e k
  | trap => rw [selTerm_trap]; exact NoAtom.nil

/-- The new entry block's code has no atomic access. -/
theorem entry_noAtom (f : Cfg.Func) : NoAtom (entryBlock f).body := by
  refine NoAtom.of_mem fun y hy => ?_
  simp only [entryBlock, zeroTemps, resMov, paramStores, List.mem_append, List.mem_map] at hy
  rcases hy with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl

end

end VerifiedCC.Backend.X64.Select
