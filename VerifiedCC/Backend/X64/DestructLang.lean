/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Destruct
import VerifiedCC.Backend.Mach.Destruct

/-!
# x86-64's destruction is the machine language's at `Mx.lang`

`Destruct.func` (`Backend/X64/Destruct.lean`) and
`Mach.Destruct.func` at `Mx.lang` (`Backend/Mach/Destruct.lean`) give the
same function (`func_lang`): the same blocks, labels, moves and
positions. A self-move is a 64-bit copy with equal sides (`isSelf_lang`),
and every terminator of `Mx` has at most two edges, so each block's
range of split labels is two wide, as x86-64's `splitLabel base l j =
base + 2 * l + j` (`splitWidth_lang`).
-/

namespace VerifiedCC.Backend.X64.Destruct

open VerifiedCC.Backend.X64.Mx

theorem isSelf_lang (i : Mx.Instr) : isSelf i = Mach.Destruct.isSelf (L := lang) i := by
  unfold Mach.Destruct.isSelf
  cases i <;> try rfl
  case mov w d s => cases w <;> cases s <;> rfl

theorem dropSelf_lang (is : List Mx.Instr) : dropSelf is = Mach.Destruct.dropSelf (L := lang) is := by
  simp only [dropSelf, Mach.Destruct.dropSelf, isSelf_lang]

theorem dropSelfPos_lang : ∀ (is : List Mx.Instr) (ps : List (Option IR.LinePos)),
    dropSelfPos is ps = Mach.Destruct.dropSelfPos (L := lang) is ps
  | [], _ => rfl
  | i :: is, ps => by
    simp only [dropSelfPos, Mach.Destruct.dropSelfPos, isSelf_lang, dropSelfPos_lang is ps.tail]

theorem splitWidth_lang (f : Func) : Mach.Destruct.splitWidth (L := lang) f = 2 := by
  unfold Mach.Destruct.splitWidth
  suffices h : ∀ l : List Nat, (∀ n ∈ l, n ≤ 2) → l.foldr max 2 = 2 by
    apply h
    simp only [List.mem_map]
    rintro n ⟨lb, -, rfl⟩
    show lb.2.term.edges.length ≤ 2
    cases lb.2.term <;> simp [Term.edges]
  intro l hl
  induction l with
  | nil => rfl
  | cons n l ih =>
    simp only [List.foldr_cons]
    rw [ih fun m hm => hl m (List.mem_cons_of_mem _ hm)]
    have := hl n (List.mem_cons_self ..)
    omega

theorem seq_lang (t : VReg) (ps : List (VReg × VReg)) : seq t ps = Mach.Destruct.seq (L := lang) t ps := by
  rw [seq]
  dsimp only
  split
  · rename_i p hf
    have : (ps.erase p).length < ps.length := by
      have hm := List.mem_of_find?_eq_some hf
      have := List.length_erase_of_mem hm
      have := List.length_pos_of_mem hm
      omega
    rw [Mach.Destruct.seq_some (L := lang) hf, seq_lang t (ps.erase p)]
  · rename_i hf
    split
    · exact (Mach.Destruct.seq_nil (L := lang) t).symm
    · rename_i a b rest _ _
      have : (rest.map fun q => if q.2 == a then (q.1, t) else q).length < ((a, b) :: rest).length := by simp
      rw [Mach.Destruct.seq_none (L := lang) hf, seq_lang t (rest.map _)]
termination_by ps.length

section
variable (blk : IR.Label → Option Block) (t : VReg) (base : Nat)

theorem dTerm_lang (l : IR.Label) (tm : Term) :
    dTerm blk base l tm = Mach.Destruct.dTerm (L := lang) blk 2 base l tm := by
  cases tm <;> rfl

theorem moves_lang (ps : List VReg) (e : Edge) : moves t ps e = Mach.Destruct.moves (L := lang) t ps e := by
  simp only [moves, Mach.Destruct.moves, seq_lang]
  rfl

theorem edgeMoves_lang (e : Edge) : edgeMoves blk t e = Mach.Destruct.edgeMoves (L := lang) blk t e := by
  simp only [edgeMoves, Mach.Destruct.edgeMoves, moves_lang]
  rfl

theorem tailMoves_lang (tm : Term) :
    tailMoves blk t tm = Mach.Destruct.tailMoves (L := lang) blk t tm := by
  cases tm
  case jmp e => exact edgeMoves_lang blk t e
  all_goals rfl

theorem dBlock_lang (l : IR.Label) (b : Block) :
    dBlock blk t base l b = Mach.Destruct.dBlock (L := lang) blk t 2 base l b := by
  simp only [dBlock, Mach.Destruct.dBlock, dropSelf_lang, tailMoves_lang, dTerm_lang blk base]

theorem splitOf_lang (l j : Nat) (e : Edge) :
    splitOf blk t base l j e = Mach.Destruct.splitOf (L := lang) blk t 2 base l j e := by
  simp only [splitOf, Mach.Destruct.splitOf, edgeMoves_lang]
  rfl

theorem splits_lang (lb : IR.Label × Block) :
    splits blk t base lb = Mach.Destruct.splits (L := lang) blk t 2 base lb := by
  rcases lb with ⟨l, ⟨ps, body, tm⟩⟩
  cases tm
  case br w c x y e₁ e₂ =>
    simp only [splits, splitOf_lang]
    show _ = ([Mach.Destruct.splitOf (L := lang) blk t 2 base l 0 e₁,
      Mach.Destruct.splitOf (L := lang) blk t 2 base l 1 e₂]).flatten
    simp
  all_goals rfl

theorem dBlockPos_lang (pt : IR.PosIndex) (l : IR.Label) (b : Block) :
    dBlockPos blk t pt l b = Mach.Destruct.dBlockPos (L := lang) blk t pt l b := by
  simp only [dBlockPos, Mach.Destruct.dBlockPos, dropSelfPos_lang, tailMoves_lang]

theorem splitsPos_lang (lb : IR.Label × Block) :
    splitsPos blk t base lb = Mach.Destruct.splitsPos (L := lang) blk t 2 base lb := by
  simp only [splitsPos, Mach.Destruct.splitsPos, splits_lang]

theorem funcAt_lang (f : Func) :
    funcAt blk t base f = Mach.Destruct.funcAt (L := lang) blk t 2 base f := by
  have h₁ : splits blk t base = Mach.Destruct.splits (L := lang) blk t 2 base := funext (splits_lang blk t base)
  have h₂ : splitsPos blk t base = Mach.Destruct.splitsPos (L := lang) blk t 2 base :=
    funext (splitsPos_lang blk t base)
  simp only [funcAt, Mach.Destruct.funcAt, dBlock_lang, dBlockPos_lang, h₁, h₂]

end

/-- **x86-64's destruction is the machine language's** at `Mx.lang`. -/
theorem func_lang (f : Func) : func f = Mach.Destruct.func (L := lang) f := by
  rw [func_eq, Mach.Destruct.func_eq, splitWidth_lang, funcAt_lang]
  rfl

end VerifiedCC.Backend.X64.Destruct
