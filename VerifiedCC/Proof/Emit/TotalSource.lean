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

/-- Not a call. -/
def NotCall : Mx.Instr → Prop
  | .call .. | .callInd .. => False
  | _ => True

/-- The instructions of `is` are no calls, and their symbols satisfy `G`. -/
def MxSyms (G : SymRef → Prop) (is : List Mx.Instr) : Prop :=
  ∀ i ∈ is, (∀ g ∈ instrSyms i, G g) ∧ NotCall i

theorem MxSyms.nil : MxSyms G [] := fun _ h => nomatch h

theorem MxSyms.append {a b : List Mx.Instr} (ha : MxSyms G a) (hb : MxSyms G b) : MxSyms G (a ++ b) := by
  intro i h; rcases List.mem_append.1 h with h | h
  · exact ha i h
  · exact hb i h

theorem MxSyms.one {i : Mx.Instr} (h : ∀ g ∈ instrSyms i, G g) (hc : NotCall i := by trivial) : MxSyms G [i] := by
  intro i' h'; rw [List.mem_singleton] at h'; subst h'; exact ⟨h, hc⟩

/-- A register or an immediate: no symbol. -/
def OpNoMem : Mx.Opnd → Prop
  | .mem _ => False
  | _ => True

theorem opndSyms_noMem {o : Mx.Opnd} (h : OpNoMem o) : opndSyms o = [] := by
  cases o <;> simp_all [OpNoMem, opndSyms]

theorem toReg_syms {t : Tile} (h : MxSyms G t.1) (ho : OpNoMem t.2.1) : MxSyms G (toReg t).1 := by
  obtain ⟨is, o, k⟩ := t
  cases o with
  | reg r => exact h
  | imm v => exact h.append (MxSyms.one (by simp [instrSyms, opndSyms]))
  | mem a => exact ho.elim

theorem selExpr_syms : ∀ {t : Sty} (e : Expr t) (k : Nat), Proof.Lower.ESyms G e →
    MxSyms G (selExpr e k).1 ∧ OpNoMem (selExpr e k).2.1
  | _, .temp _, _, _ => ⟨MxSyms.nil, trivial⟩
  | _, .const _, _, _ => ⟨MxSyms.nil, trivial⟩
  | _, .slot _, _, _ => ⟨MxSyms.one (by simp [instrSyms, addrSyms]), trivial⟩
  | _, .null, _, _ => ⟨MxSyms.nil, trivial⟩
  | _, .fconst _, _, _ | _, .fneg _, _, _ | _, .fcmp .., _, _ | _, .ftruth _, _, _ | _, .itof _, _, _
  | _, .ftoi _, _, _ => ⟨MxSyms.nil, trivial⟩
  | _, .sym g, _, h => ⟨MxSyms.one (by simpa [instrSyms, addrSyms, Proof.Lower.ESyms] using h), trivial⟩
  | _, .bin op a b, k, h => by
    have ha := selExpr_syms a k h.1
    have ha' := toReg_syms ha.1 ha.2
    simp only [selExpr]
    cases aluOf op with
    | some alu =>
      have hb := selExpr_syms b (toReg (selExpr a k)).2.2 h.2
      refine ⟨(ha'.append hb.1).append (MxSyms.one ?_), trivial⟩
      simp [instrSyms, opndSyms_noMem hb.2]
    | none =>
      have hb := selExpr_syms b (toReg (selExpr a k)).2.2 h.2
      exact ⟨(ha'.append (toReg_syms hb.1 hb.2)).append (MxSyms.one (by simp [instrSyms])), trivial⟩
  | _, .shift op a b, k, h => by
    have ha := selExpr_syms a k h.1
    have hb := selExpr_syms b (toReg (selExpr a k)).2.2 h.2
    simp only [selExpr]
    exact ⟨((toReg_syms ha.1 ha.2).append hb.1).append (MxSyms.one (by simp [instrSyms, opndSyms_noMem hb.2])),
      trivial⟩
  | _, .cmp op a b, k, h => by
    have ha := selExpr_syms a k h.1
    have hb := selExpr_syms b (toReg (selExpr a k)).2.2 h.2
    simp only [selExpr]
    exact ⟨((toReg_syms ha.1 ha.2).append hb.1).append (MxSyms.one (by simp [instrSyms, opndSyms_noMem hb.2])),
      trivial⟩
  | _, .un op a, k, h => by
    have ha := selExpr_syms a k h
    simp only [selExpr]
    refine ⟨(toReg_syms ha.1 ha.2).append (MxSyms.one ?_ ?_), trivial⟩
    all_goals cases op <;> simp [instrSyms, NotCall]
  | _, .lnot a, k, h => by
    have ha := selExpr_syms a k h
    simp only [selExpr]
    exact ⟨(toReg_syms ha.1 ha.2).append (MxSyms.one (by simp [instrSyms, opndSyms])), trivial⟩
  | _, .conv a, k, h => by
    have ha := selExpr_syms a k h
    simp only [selExpr]
    split
    · exact ha
    · exact ⟨ha.1.append (MxSyms.one (by simp [instrSyms, opndSyms_noMem ha.2])), trivial⟩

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

theorem selArgs_length' (args : List AExpr) (k : Nat) : (selArgs args k).2.1.length = args.length := by
  have := congrArg List.length (selArgs_w args k); simpa using this

/-- The instruction is no call. -/
def IRNotCall : IR.Instr → Prop
  | .call .. => False
  | _ => True

/-- A copy's pieces name no symbol (their memory operands are registers). -/
theorem selPieces_syms (w : Bits) (rd rs t : Mx.VReg) : ∀ o q, MxSyms G (selPieces w rd rs t o q)
  | _, 0 => MxSyms.nil
  | o, q + 1 => by
    simp only [selPieces]
    refine MxSyms.append (a := [_]) (MxSyms.one (by simp [instrSyms, opndSyms, addrSyms]))
      (MxSyms.append (a := [_]) (MxSyms.one (by simp [instrSyms, opndSyms, addrSyms])) (selPieces_syms w rd rs t _ q))

theorem selCopy_syms (rd rs t : Mx.VReg) (n : Nat) : MxSyms G (selCopy rd rs t n) := by
  unfold selCopy
  split
  · exact MxSyms.one (by simp [instrSyms, opndSyms])
  · exact (selPieces_syms _ _ _ _ _ _).append (selPieces_syms _ _ _ _ _ _)

theorem selInstr_syms (i : IR.Instr) (h : Proof.Lower.ISyms G i) (hc : IRNotCall i) : MxSyms G (selInstr i) := by
  cases i with
  | set x e =>
    have he := selExpr_syms e 0 h
    exact he.1.append (MxSyms.one (by simp [instrSyms, opndSyms_noMem he.2]))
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
    rwa [instrSyms, opndSyms_noMem hv.2, List.append_nil] at hg
  | init p v _ =>
    have hp := selAddr_syms p 0 h.1
    have hv := selExpr_syms v (selAddr p 0).2.2 h.2
    show MxSyms G ((selAddr p 0).1 ++ (selExpr v (selAddr p 0).2.2).1 ++
      [.store (Mx.width _) (selAddr p 0).2.1 (selExpr v (selAddr p 0).2.2).2.1])
    refine (hp.1.append hv.1).append (MxSyms.one fun g hg => hp.2 g ?_)
    rwa [instrSyms, opndSyms_noMem hv.2, List.append_nil] at hg
  | ptrAdd x p n _ _ =>
    have hp := selExpr_syms p 0 h.1
    have hn := selExpr_syms n (toReg (selExpr p 0)).2.2 h.2
    exact ((toReg_syms hp.1 hp.2).append (toReg_syms hn.1 hn.2)).append
      (by intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> exact ⟨by simp [instrSyms, opndSyms], trivial⟩)
  | ptrCmp x _ p q =>
    have hp := selExpr_syms p 0 h.1
    have hq := selExpr_syms q (toReg (selExpr p 0)).2.2 h.2
    show MxSyms G ((toReg (selExpr p 0)).1 ++ (selExpr q (toReg (selExpr p 0)).2.2).1 ++
      [.setcc .b64 (cmpCond false _) (tempReg x) (toReg (selExpr p 0)).2.1 (selExpr q (toReg (selExpr p 0)).2.2).2.1])
    refine ((toReg_syms hp.1 hp.2).append hq.1).append (MxSyms.one fun g hg => ?_)
    rw [instrSyms, opndSyms_noMem hq.2] at hg; exact absurd hg List.not_mem_nil
  | ptrDiff x p q _ =>
    have hp := selExpr_syms p 0 h.1
    have hq := selExpr_syms q (toReg (selExpr p 0)).2.2 h.2
    refine ((toReg_syms hp.1 hp.2).append (toReg_syms hq.1 hq.2)).append ?_
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [instrSyms, opndSyms], trivial⟩
  | ptrToInt x p =>
    have hp := selExpr_syms p 0 h
    exact hp.1.append (MxSyms.one (by simp [instrSyms, opndSyms_noMem hp.2]))
  | intToPtr x e =>
    have he := selExpr_syms e 0 h
    refine he.1.append (MxSyms.one ?_ ?_)
    all_goals split <;> simp [instrSyms, opndSyms_noMem he.2, NotCall]
  | ptrTruth x p =>
    have hp := selExpr_syms p 0 h
    exact (toReg_syms hp.1 hp.2).append (MxSyms.one (by simp [instrSyms, opndSyms]))
  | copy d s n =>
    have hd := selExpr_syms d 0 h.1
    have hs := selExpr_syms s (toReg (selExpr d 0)).2.2 h.2
    exact ((toReg_syms hd.1 hd.2).append (toReg_syms hs.1 hs.2)).append (selCopy_syms _ _ _ n)
  | call _ _ _ _ => exact hc.elim
  | farith | fconv => exact MxSyms.nil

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

theorem mCall_of_notCall {P : CFrontend.Ast.Program} {S : List String} {i : Mx.Instr} (h : NotCall i) :
    MCall P S i := by
  cases i <;> first | trivial | exact h.elim

theorem mGood_of_syms {P : CFrontend.Ast.Program} {S : List String} {is : List Mx.Instr}
    (h : MxSyms (Proof.Lower.SymGood P S) is) : ∀ i ∈ is, MGood P S i :=
  fun i hi => ⟨(h i hi).1, mCall_of_notCall (h i hi).2⟩

/-! ### The lowered bodies -/

section
open CFrontend CFrontend.Ast Proof.Lower Compile.Lower
variable {p : Ast.Program} {q : Lc.Unit}

/-- What every instruction of a lowered body satisfies. -/
def BI (p : Ast.Program) (i : IR.Instr) : Prop := IGood p (C.usedSyms p) i ∧ i.sigOk = true
/-- What every condition satisfies. -/
def BC (p : Ast.Program) {w : Bits} {s : Bool} (c : IR.Expr (.int w s)) : Prop := CGood p (C.usedSyms p) c
/-- What every returned value satisfies. -/
def BR (p : Ast.Program) (ret : Option Sty) (v : Option AExpr) : Prop :=
  RGood p (C.usedSyms p) v ∧ ∀ e, v = some e → some e.1 = ret

theorem stmtRefs_used {f : FunctionDecl} {b : FunctionBody} (hf : f ∈ p.functions.toList) (hb : f.body = some b) :
    ∀ x ∈ C.stmtRefs b.body, x ∈ C.usedSyms p := by
  intro x hx
  unfold C.usedSyms
  exact List.mem_append.2 (.inl (List.mem_flatMap.2 ⟨f, hf, by rw [hb]; exact hx⟩))

/-- **The body of a lowered `Typed` function** names only the unit's
symbols, used by it, calls declared functions at their signature, and
returns values of its result type. -/
theorem body_good (ht : Frontend.Typed p) {f : FunctionDecl} {b : FunctionBody} {fn : Lc.Func}
    (hf : f ∈ p.functions.toList) (hb : f.body = some b)
    (hfn : func Target.x86_64_linux p f b = .ok fn) (hck : fn.check = true) :
    fn.body.Every (BI p) (BC p) (BR p fn.sig.ret) := by
  obtain ⟨-, -, -, -, n, hl⟩ := func_inv hfn
  have htf := typed_func' ht hf hb
  simp only [Frontend.Typed.func, Bool.and_eq_true] at htf
  have h1 := lowS_good (E := (funcCtx Target.x86_64_linux p b).E)
    (Y := { T := Target.x86_64_linux, P := p, vars := funcVars b }) (S := C.usedSyms p)
    rfl rfl hl rfl rfl htf.1.1.1.2 (stmtRefs_used hf hb)
  have h2 : fn.body.check fn.sig.ret 0 = true := by
    simp only [Lc.Func.check, Bool.and_eq_true] at hck; exact hck.1.1.1.1.2
  exact (h1.and _ (Lc.Stmt.Every.of_check _ h2)).mono (fun _ h => h) (fun _ h => h.1) (fun _ h => h)

/-- The blocks of the linearisation of a lowered function. -/
theorem lin_good (hq : lower p = .ok q) (hok : Lc.Ok q) {fn : Lc.Func} (h : fn ∈ q.funcs) :
    ∀ lb ∈ (Compile.lineariseFunc fn).blocks, Linearise.BlockEvery (BI p) (BC p) (BR p fn.sig.ret) lb.2 := by
  obtain ⟨f, hf, b, hb, hfn⟩ := lowered_func hq h
  have hck : fn.check = true := by
    simp only [Lc.Ok, Lc.Unit.check, Bool.and_eq_true, List.all_eq_true] at hok; exact hok.2 fn h
  exact Linearise.every_blocks ⟨RGood.none, fun _ h => nomatch h⟩ (body_good (lower_ok hq).2.1 hf hb hfn hck)

end

/-! ### Selection keeps what the lowered bodies satisfy -/

section
open CFrontend CFrontend.Ast Proof.Lower Compile.Lower
variable {p : Ast.Program}

theorem selInstr_good {i : IR.Instr} (h : BI p i) : ∀ x ∈ selInstr i, MGood p (C.usedSyms p) x := by
  cases i with
  | call dst f sig args =>
    obtain ⟨⟨hs, s, ln, d, fty, hf, hl, hu, hd, hc, hpr, hsig, hdst⟩, hok⟩ := h
    subst hf
    have hpre := mGood_of_syms (selArgs_syms (G := SymGood p (C.usedSyms p)) args 0 hs.2)
    show ∀ x ∈ (selArgs args 0).1 ++ [.call (refOf s ln) (selArgs args 0).2.1 (selDst dst)], _
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hpre x hx
    · rw [List.mem_singleton] at hx; subst hx
      simp only [IR.Instr.sigOk, Bool.and_eq_true, beq_iff_eq] at hok
      refine ⟨by simpa [instrSyms] using hs.1, s, ln, d, fty, sig, rfl, hl, hu, hd, hc, hpr, hsig, ?_, ?_⟩
      · rw [selArgs_w, ← hok.1, List.map_map]; rfl
      · rw [← hdst]; cases dst <;> rfl
  | _ =>
    exact mGood_of_syms (selInstr_syms _ h.1.1 trivial)

theorem selInst_good {i : Cfg.Inst} (h : Linearise.InstEvery (BI p) i) :
    ∀ x ∈ selInst i, MGood p (C.usedSyms p) x := by
  cases i with
  | op i => exact selInstr_good h
  | alloc _ | free _ => intro x hx; exact nomatch hx

/-- An edge without arguments: no code. -/
theorem selEdge_nil {e : Cfg.Edge} (h : e.args = []) (k : Nat) : (selEdge e k).1 = [] := by
  simp [selEdge, h, selArgs]

theorem selTerm_good {ret : Option Sty} {t : Cfg.Term} (h : Linearise.TermEvery (BC p) (BR p ret) t) :
    (∀ x ∈ (selTerm t).1, MGood p (C.usedSyms p) x) ∧
      (∀ g ∈ termSyms (selTerm t).2, SymGood p (C.usedSyms p) g) ∧
      (∀ w r, (selTerm t).2 = .ret (some (w, r)) → ret.map (fun t => (Mx.width t).n) = some w.n) := by
  cases t with
  | jump e =>
    refine ⟨?_, by simp [selTerm, termSyms], by simp [selTerm]⟩
    show ∀ x ∈ (selEdge e 0).1, _
    rw [selEdge_nil h]; intro x hx; exact nomatch hx
  | branch c t f =>
    obtain ⟨hc, ht, hf⟩ := h
    have he := selExpr_syms (G := SymGood p (C.usedSyms p)) c 0 hc
    refine ⟨?_, by simp [selTerm, termSyms, opndSyms], by simp [selTerm]⟩
    show ∀ x ∈ (toReg (selExpr c 0)).1 ++ (selEdge t _).1 ++ (selEdge f _).1, _
    rw [selEdge_nil ht, selEdge_nil hf, List.append_nil, List.append_nil]
    exact mGood_of_syms (toReg_syms he.1 he.2)
  | ret v =>
    cases v with
    | none => exact ⟨by simp [selTerm], by simp [selTerm, termSyms], by simp [selTerm]⟩
    | some v =>
      obtain ⟨t, e⟩ := v
      have he := selExpr_syms (G := SymGood p (C.usedSyms p)) e 0 (h.1 _ rfl)
      refine ⟨mGood_of_syms (toReg_syms he.1 he.2), by simp [selTerm, termSyms], ?_⟩
      intro w r hr
      simp only [selTerm, Mx.Term.ret.injEq, Option.some.injEq, Prod.mk.injEq] at hr
      rw [← h.2 _ rfl, ← hr.1]; rfl
  | trap => exact ⟨by simp [selTerm], by simp [selTerm, termSyms], by simp [selTerm]⟩

end

/-! ### The selected unit -/

section
open CFrontend CFrontend.Ast Proof.Lower Compile.Lower
variable {p : Ast.Program} {q : Lc.Unit}

theorem entryBlock_good (f : Cfg.Func) : ∀ x ∈ (entryBlock f).body, MGood p (C.usedSyms p) x := by
  intro x hx
  simp only [entryBlock, zeroTemps, paramStores, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩
  · exact ⟨by simp [instrSyms, opndSyms], trivial⟩
  · exact ⟨by simp [instrSyms, opndSyms, addrSyms], trivial⟩

theorem selBlock_good {ret : Option Sty} {b : Cfg.Block} (h : Linearise.BlockEvery (BI p) (BC p) (BR p ret) b) :
    (∀ x ∈ (selBlock b).body, MGood p (C.usedSyms p) x) ∧
      (∀ g ∈ termSyms (selBlock b).term, SymGood p (C.usedSyms p) g) ∧
      (∀ w r, (selBlock b).term = .ret (some (w, r)) → ret.map (fun t => (Mx.width t).n) = some w.n) := by
  obtain ⟨-, hi, ht⟩ := h
  have := selTerm_good ht
  refine ⟨?_, this.2.1, this.2.2⟩
  show ∀ x ∈ b.body.flatMap selInst ++ (selTerm b.term).1, _
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨i, hi', hx⟩ := List.mem_flatMap.1 hx
    exact selInst_good (hi i hi') x hx
  · exact this.1 x hx

/-- **The blocks of the selected unit of a lowered unit**: their
instructions are `MGood`, their terminators name the unit's symbols, and
return values of their function's result width. -/
theorem select_good (hq : lower p = .ok q) {f : Mx.Func} (hf : f ∈ (Backend.X64.select (Compile.linearise q)).funcs) :
    ∀ lb ∈ f.blocks, (∀ x ∈ lb.2.body, MGood p (C.usedSyms p) x) ∧
      (∀ g ∈ termSyms lb.2.term, SymGood p (C.usedSyms p) g) ∧ Backend.X64.retWidthOk f lb.2.term = true := by
  have hok := lower_lcOk hq
  simp only [Backend.X64.select, Compile.linearise, List.map_map, List.mem_map, Function.comp_def] at hf
  obtain ⟨fn, hfn, rfl⟩ := hf
  have hb := lin_good hq hok hfn
  intro lb hlb
  simp only [selFunc, List.mem_cons, List.mem_map] at hlb
  rcases hlb with rfl | ⟨lb', hlb', rfl⟩
  · exact ⟨entryBlock_good _, by simp [entryBlock, termSyms], by simp [entryBlock, Backend.X64.retWidthOk]⟩
  · have := selBlock_good (hb lb' hlb')
    refine ⟨this.1, this.2.1, ?_⟩
    cases hterm : (selBlock lb'.2).term with
    | ret v =>
      cases v with
      | some v =>
        obtain ⟨w, r⟩ := v
        simp only [Backend.X64.retWidthOk, beq_iff_eq]
        exact this.2.2 w r hterm
      | none => rfl
    | _ => rfl

end

/-! ### `unitChecks`, clause by clause -/

theorem unitChecks_intro {m : Mx.Unit} {secs : List ObjSection}
    (hp : ∀ f ∈ m.funcs, f.params.length ≤ argRegs.length)
    (hr : ∀ f ∈ m.funcs, ∀ lb ∈ f.blocks, (∀ i ∈ lb.2.body, callResolved m i = true) ∧ retWidthOk f lb.2.term = true)
    (hd : secs.all (fun s => s.dirs.all dirPlaceable) = true)
    (ha : ∀ f ∈ m.funcs, ∀ lb ∈ f.blocks, ∀ i ∈ lb.2.body, callArgsOk i = true)
    (hdc : ∀ d ∈ m.decls, d.sig.params.length ≤ argRegs.length)
    (hdf : ∀ d ∈ m.decls, (d.sig.params.all (!·.isFlt) && d.sig.ret.all (!·.isFlt)) = true)
    (hg : ∀ g ∈ m.globals, globalAlignOk g = true)
    (hc : ∀ f ∈ m.funcs, ∀ lb ∈ f.blocks, ∀ i ∈ lb.2.body, callDeclared m i = true)
    (hff : ∀ f ∈ m.funcs, (f.sig.params.all (!·.isFlt) && f.sig.ret.all (!·.isFlt)) = true) :
    unitChecks m secs = true := by
  have hff' := fun f hf => Bool.and_eq_true _ _ ▸ hff f hf
  have hdf' := fun d hd => Bool.and_eq_true _ _ ▸ hdf d hd
  simp only [unitChecks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨fun f hf => ⟨hp f hf, fun lb hlb => ⟨fun i hi => (hr f hf lb hlb).1 i hi, (hr f hf lb hlb).2⟩⟩,
    by simpa [List.all_eq_true] using hd⟩, ha⟩, fun d hd => ⟨hdc d hd, by
      have := hdf' d hd; simp only [List.all_eq_true] at this; exact this⟩⟩, hg⟩, hc⟩, fun f hf => by
      have := hff' f hf; simp only [List.all_eq_true] at this; exact this⟩

end VerifiedCC.Proof.Emit
