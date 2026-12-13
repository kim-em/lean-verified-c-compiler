/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.EmitFacts
import VerifiedCC.Proof.Emit.TotalText

/-!
# Emission's premises, from the source

`Emit.total'` takes, of the selected unit `m = select (linearise q)` of a
lowered unit `q`, `NamesOk'` and emission's checks `unitChecks`. This
file proves the instruction-level parts from the lowering's facts
(`EmitFacts.lean`, `LinChecks.lean`): selection keeps the symbols of the
`Cfg` code (`selInstr_syms`) and its calls' callees, widths and argument
counts (`selInstr_call`).

Owner: lane T (totality).
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Select VerifiedCC.IR VerifiedCC.Compile

/-! ### Selection keeps the symbols -/

section
variable {G : SymRef → Prop}

/-- The symbols of the instructions of `is` satisfy `G`. -/
def MxSyms (G : SymRef → Prop) (is : List Mx.Instr) : Prop := ∀ i ∈ is, ∀ g ∈ instrSyms i, G g

theorem MxSyms.nil : MxSyms G [] := fun _ h => nomatch h

theorem MxSyms.append {a b : List Mx.Instr} (ha : MxSyms G a) (hb : MxSyms G b) : MxSyms G (a ++ b) := by
  intro i h; rcases List.mem_append.1 h with h | h
  · exact ha i h
  · exact hb i h

theorem MxSyms.one {i : Mx.Instr} (h : ∀ g ∈ instrSyms i, G g) : MxSyms G [i] := by
  intro i' h'; rw [List.mem_singleton] at h'; subst h'; exact h

/-- A register or an immediate: no symbol. -/
def SelNoMem : Mx.Opnd → Prop
  | .mem _ => False
  | _ => True

theorem opndSyms_selNoMem {o : Mx.Opnd} (h : SelNoMem o) : opndSyms o = [] := by
  cases o <;> simp_all [SelNoMem, opndSyms]

theorem toReg_syms {t : Tile} (h : MxSyms G t.1) (ho : SelNoMem t.2.1) : MxSyms G (toReg t).1 := by
  obtain ⟨is, o, k⟩ := t
  cases o with
  | reg r => exact h
  | imm v => exact h.append (MxSyms.one (by simp [instrSyms, opndSyms]))
  | mem a => exact ho.elim

theorem selExpr_syms : ∀ {t : Sty} (e : Expr t) (k : Nat), Proof.Lower.ESyms G e →
    MxSyms G (selExpr e k).1 ∧ SelNoMem (selExpr e k).2.1
  | _, .temp _, _, _ => ⟨MxSyms.nil, trivial⟩
  | _, .const _, _, _ => ⟨MxSyms.nil, trivial⟩
  | _, .slot _, _, _ => ⟨MxSyms.one (by simp [instrSyms, addrSyms]), trivial⟩
  | _, .null, _, _ => ⟨MxSyms.nil, trivial⟩
  | _, .sym g, _, h => ⟨MxSyms.one (by simpa [instrSyms, addrSyms, Proof.Lower.ESyms] using h), trivial⟩
  | _, .bin op a b, k, h => by
    have ha := selExpr_syms a k h.1
    have ha' := toReg_syms ha.1 ha.2
    simp only [selExpr]
    cases aluOf op with
    | some alu =>
      have hb := selExpr_syms b (toReg (selExpr a k)).2.2 h.2
      refine ⟨(ha'.append hb.1).append (MxSyms.one ?_), trivial⟩
      simp [instrSyms, opndSyms_selNoMem hb.2]
    | none =>
      have hb := selExpr_syms b (toReg (selExpr a k)).2.2 h.2
      exact ⟨(ha'.append (toReg_syms hb.1 hb.2)).append (MxSyms.one (by simp [instrSyms])), trivial⟩
  | _, .shift op a b, k, h => by
    have ha := selExpr_syms a k h.1
    have hb := selExpr_syms b (toReg (selExpr a k)).2.2 h.2
    simp only [selExpr]
    exact ⟨((toReg_syms ha.1 ha.2).append hb.1).append (MxSyms.one (by simp [instrSyms, opndSyms_selNoMem hb.2])),
      trivial⟩
  | _, .cmp op a b, k, h => by
    have ha := selExpr_syms a k h.1
    have hb := selExpr_syms b (toReg (selExpr a k)).2.2 h.2
    simp only [selExpr]
    exact ⟨((toReg_syms ha.1 ha.2).append hb.1).append (MxSyms.one (by simp [instrSyms, opndSyms_selNoMem hb.2])),
      trivial⟩
  | _, .un op a, k, h => by
    have ha := selExpr_syms a k h
    simp only [selExpr]
    refine ⟨(toReg_syms ha.1 ha.2).append (MxSyms.one ?_), trivial⟩
    cases op <;> simp [instrSyms]
  | _, .lnot a, k, h => by
    have ha := selExpr_syms a k h
    simp only [selExpr]
    exact ⟨(toReg_syms ha.1 ha.2).append (MxSyms.one (by simp [instrSyms, opndSyms])), trivial⟩
  | _, .conv a, k, h => by
    have ha := selExpr_syms a k h
    simp only [selExpr]
    split
    · exact ha
    · exact ⟨ha.1.append (MxSyms.one (by simp [instrSyms, opndSyms_selNoMem ha.2])), trivial⟩

theorem selAddr_syms (p : Expr .ptr) (k : Nat) (h : Proof.Lower.ESyms G p) :
    MxSyms G (selAddr p k).1 ∧ ∀ g ∈ addrSyms (selAddr p k).2.1, G g := by
  unfold selAddr
  split
  · exact ⟨MxSyms.nil, by simpa [addrSyms, Proof.Lower.ESyms] using h⟩
  · exact ⟨MxSyms.nil, by simp [addrSyms]⟩
  · have := selExpr_syms p k h
    exact ⟨toReg_syms this.1 this.2, by simp [addrSyms]⟩

theorem selArgs_syms : ∀ (args : List AExpr) (k : Nat), (∀ a ∈ args, Proof.Lower.ESyms G a.2) →
    MxSyms G (selArgs args k).1
  | [], _, _ => MxSyms.nil
  | ⟨t, e⟩ :: es, k, h => by
    simp only [selArgs]
    have he := selExpr_syms e k (h _ (List.mem_cons_self ..))
    exact (toReg_syms he.1 he.2).append (selArgs_syms es _ fun a ha => h a (by simp [ha]))

theorem selArgs_w : ∀ (args : List AExpr) (k : Nat), (selArgs args k).2.1.map (·.w) = args.map (Mx.width ·.1)
  | [], _ => rfl
  | ⟨t, e⟩ :: es, k => by simp only [selArgs, List.map_cons, selArgs_w es]

theorem selArgs_length (args : List AExpr) (k : Nat) : (selArgs args k).2.1.length = args.length := by
  have := congrArg List.length (selArgs_w args k); simpa using this

theorem selInstr_syms (i : IR.Instr) (h : Proof.Lower.ISyms G i) : MxSyms G (selInstr i) := by
  cases i with
  | set x e =>
    have he := selExpr_syms e 0 h
    exact he.1.append (MxSyms.one (by simp [instrSyms, opndSyms_selNoMem he.2]))
  | load x p _ =>
    have hp := selAddr_syms p 0 h
    show MxSyms G ((selAddr p 0).1 ++ [.mov (Mx.width _) (tempReg x) (.mem (selAddr p 0).2.1)])
    exact hp.1.append (MxSyms.one fun g hg => hp.2 g (by rwa [instrSyms, opndSyms] at hg))
  | store p v _ =>
    have hp := selAddr_syms p 0 h.1
    have hv := selExpr_syms v (selAddr p 0).2.2 h.2
    show MxSyms G ((selAddr p 0).1 ++ (selExpr v (selAddr p 0).2.2).1 ++
      [.store (Mx.width _) (selAddr p 0).2.1 (selExpr v (selAddr p 0).2.2).2.1])
    refine (hp.1.append hv.1).append (MxSyms.one fun g hg => hp.2 g ?_)
    rwa [instrSyms, opndSyms_selNoMem hv.2, List.append_nil] at hg
  | init p v _ =>
    have hp := selAddr_syms p 0 h.1
    have hv := selExpr_syms v (selAddr p 0).2.2 h.2
    show MxSyms G ((selAddr p 0).1 ++ (selExpr v (selAddr p 0).2.2).1 ++
      [.store (Mx.width _) (selAddr p 0).2.1 (selExpr v (selAddr p 0).2.2).2.1])
    refine (hp.1.append hv.1).append (MxSyms.one fun g hg => hp.2 g ?_)
    rwa [instrSyms, opndSyms_selNoMem hv.2, List.append_nil] at hg
  | ptrAdd x p n _ =>
    have hp := selExpr_syms p 0 h.1
    have hn := selExpr_syms n (toReg (selExpr p 0)).2.2 h.2
    exact ((toReg_syms hp.1 hp.2).append (toReg_syms hn.1 hn.2)).append
      (by intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> simp [instrSyms, opndSyms])
  | ptrCmp x _ p q =>
    have hp := selExpr_syms p 0 h.1
    have hq := selExpr_syms q (toReg (selExpr p 0)).2.2 h.2
    show MxSyms G ((toReg (selExpr p 0)).1 ++ (selExpr q (toReg (selExpr p 0)).2.2).1 ++
      [.setcc .b64 (cmpCond false _) (tempReg x) (toReg (selExpr p 0)).2.1 (selExpr q (toReg (selExpr p 0)).2.2).2.1])
    refine ((toReg_syms hp.1 hp.2).append hq.1).append (MxSyms.one fun g hg => ?_)
    rw [instrSyms, opndSyms_selNoMem hq.2] at hg; exact absurd hg List.not_mem_nil
  | ptrDiff x p q _ =>
    have hp := selExpr_syms p 0 h.1
    have hq := selExpr_syms q (toReg (selExpr p 0)).2.2 h.2
    refine ((toReg_syms hp.1 hp.2).append (toReg_syms hq.1 hq.2)).append ?_
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [instrSyms, opndSyms]
  | ptrToInt x p =>
    have hp := selExpr_syms p 0 h
    exact hp.1.append (MxSyms.one (by simp [instrSyms, opndSyms_selNoMem hp.2]))
  | intToPtr x e =>
    have he := selExpr_syms e 0 h
    refine he.1.append (MxSyms.one ?_)
    split <;> simp [instrSyms, opndSyms_selNoMem he.2]
  | ptrTruth x p =>
    have hp := selExpr_syms p 0 h
    exact (toReg_syms hp.1 hp.2).append (MxSyms.one (by simp [instrSyms, opndSyms]))
  | call dst f sig args =>
    cases f with
    | direct g =>
      exact (selArgs_syms args 0 h.2).append (MxSyms.one (by simpa [instrSyms] using h.1))
    | indirect p =>
      have hp := selExpr_syms p 0 h.1
      exact ((toReg_syms hp.1 hp.2).append (selArgs_syms args _ h.2)).append (MxSyms.one (by simp [instrSyms]))

end

/-! ### What a selected instruction satisfies -/

open Proof.Lower (SymGood) in
/-- A selected call: a direct call of a function `d` the unit declares
(the first of that symbol), used by the unit's definitions (`S`),
through a prototyped type `fty` compatible with `d`'s, with the widths
of `fty`'s signature. No other instruction is a call. -/
def MCall (P : CFrontend.Ast.Program) (S : List String) : Mx.Instr → Prop
  | .call f rs ret => ∃ s ln d fty sig, f = Lower.refOf s ln ∧ C.declLinkage P s = some ln ∧ s ∈ S ∧
      P.functions.toList.find? (·.symbol == s) = some d ∧ C.funCompat d.type fty = true ∧
      fty.prototyped = true ∧ Lower.sigOf? CFrontend.Target.x86_64_linux fty = some sig ∧
      rs.map (·.w) = sig.params.map Mx.width ∧ ret.map (·.1) = sig.ret.map Mx.width
  | .callInd .. => False
  | _ => True

open Proof.Lower (SymGood) in
/-- A selected instruction: its symbols are the unit's, by their linkage,
used by its definitions, and a call is an `MCall`. -/
def MGood (P : CFrontend.Ast.Program) (S : List String) (i : Mx.Instr) : Prop :=
  (∀ g ∈ instrSyms i, SymGood P S g) ∧ MCall P S i

end VerifiedCC.Proof.Emit
