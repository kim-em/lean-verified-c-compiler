/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.EmitFacts
import VerifiedCC.Proof.Emit.TotalText
import VerifiedCC.Proof.Ssa.Preserve
import VerifiedCC.Proof.Opt.Pass
import VerifiedCC.Proof.Prune.Basic

/-!
# Emission's premises, from the source

This file proves, of the selected unit `m = selectWith opt cb g` (any
optional rules `opt`, either compare-and-branch mode `cb`) of a unit `g` whose blocks are `BlockGood` (for
the intake, the middle end's output of a lowered unit `q` after the
passes of any level, `middleAt o q`: `Proof.Emit.post_good`, `Proof/Emit/TotalUnit.lean`), the facts
behind `NamesOk'` and emission's checks `unitChecks` that read the
bodies. `Emit.total'` takes
those premises of the *prepared* unit `prepare m` (preparation, which
destroys SSA block parameters, can change the code and so the sections
`unitChecks` reads), and `Main/Total.lean` supplies them by the
transport lemmas `Proof.Destruct.prepare_ok`,
`Proof.Destruct.namesOk'_prepare` and `Proof.Destruct.unitChecks_prepare`
from the facts on `m`. This file proves the instruction-level parts from the lowering's facts
(`EmitFacts.lean`, `LinChecks.lean`): SSA construction keeps them
(`BlockGood.rw`), selection keeps the symbols of the `Cfg` code
(`selInstr_syms`) and its calls' callees, widths and argument counts
(`selInstr_good`), and `BlockGood` is a fact of each reference of a
unit (`KeyGood`, over `Opt.Refs`) with `Opt.ProgCommon`'s call and
return typing (`blocksGood_of_refs`, `refs_middle`), which the passes
keep (`Opt.run_refs`, `Opt.run_pre`; docs/design/OPT.md, section 2.1,
*Emission's facts*).

Owner: lane T (totality).
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Select VerifiedCC.IR VerifiedCC.Compile

/-! ### Selection keeps the symbols -/

section
variable {G : SymRef → Prop}

/-- Not a call, and not a dynamic-stack instruction (selection makes
none yet; docs/design/VLA.md section 10, row 5). -/
def NotCall : Mx.Instr → Prop
  | .call .. | .callInd .. => False
  | .dynAlloc .. | .alloca .. | .release .. => False
  | .aloop .. => False
  | _ => True

/-- The instructions of `is` are no calls and no dynamic-stack
instructions (`NotCall`), and their symbols satisfy `G`. -/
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

theorem opndSyms_eq (o : Mx.Opnd) : opndSyms o = o.refSyms := by
  cases o <;> rfl

theorem instrSyms_eq (i : Mx.Instr) : instrSyms i = i.refSyms := by
  cases i <;> (try simp only [instrSyms, Mx.Instr.refSyms, opndSyms_eq, addrSyms, Mx.Addr.refSyms]) <;> rfl

/-- Straight-line code naming symbols of `G`. -/
theorem MxSyms.of_codeIn {is : List Mx.Instr} (h : CodeIn (fun _ => True) G is) : MxSyms G is := by
  intro i hi
  obtain ⟨hs, -, hg⟩ := h i hi
  refine ⟨fun g hg' => hg g (by rwa [instrSyms_eq] at hg'), ?_⟩
  cases i <;> simp_all [Mx.Instr.straight, NotCall]

theorem esyms_iff : ∀ {t : Sty} {e : Expr t}, Proof.Lower.ESyms G e ↔ ∀ g ∈ exprSyms e, G g := by
  intro t e
  induction e with
  | sym g => simp [Proof.Lower.ESyms, exprSyms]
  | bin _ a b iha ihb | shift _ a b iha ihb | cmp _ a b iha ihb | fcmp _ a b iha ihb =>
    simp only [Proof.Lower.ESyms, exprSyms, List.mem_append, iha, ihb]
    exact ⟨fun h g hg => hg.elim (h.1 g) (h.2 g), fun h => ⟨fun g hg => h g (.inl hg), fun g hg => h g (.inr hg)⟩⟩
  | un _ a ih | lnot a ih | conv a ih | fneg a ih | ftruth a ih | itof a ih | ftoi a ih =>
    simp only [Proof.Lower.ESyms, exprSyms, ih]
  | temp | const | slot | null | fconst => simp [Proof.Lower.ESyms, exprSyms]

theorem exprIn_syms {t : Sty} {e : Expr t} (h : Proof.Lower.ESyms G e) : ExprIn (fun _ => True) G e :=
  ⟨fun _ _ => trivial, esyms_iff.1 h⟩

theorem selExpr_syms (opt : List Rules.Rule) {t : Sty} (e : Expr t) (k : Nat) (h : Proof.Lower.ESyms G e) :
    MxSyms G (selExpr opt e k).1 ∧ OpNoMem (selExpr opt e k).2.1 := by
  refine ⟨MxSyms.of_codeIn (selExpr_in opt e k (exprIn_syms h)), ?_⟩
  have := selExpr_resOK opt e k
  revert this; cases (selExpr opt e k).2.1 <;> simp [ResOK, OpNoMem]

theorem selArgs_syms (opt : List Rules.Rule) (args : List AExpr) (k : Nat)
    (h : ∀ a ∈ args, Proof.Lower.ESyms G a.2) : MxSyms G (selArgs (ET opt) args k).1 :=
  MxSyms.of_codeIn (selArgs_in opt args k fun a ha => exprIn_syms (h a ha))

theorem selArgs_w (T : Rules.ETiler) : ∀ (args : List AExpr) (k : Nat),
    (selArgs T args k).2.1.map (·.w) = args.map (Mx.width ·.1)
  | [], _ => rfl
  | ⟨t, e⟩ :: es, k => by simp only [selArgs, List.map_cons, selArgs_w T es]

theorem selArgs_flt (T : Rules.ETiler) : ∀ (args : List AExpr) (k : Nat),
    (selArgs T args k).2.1.map (·.flt) = args.map (·.1.isFlt)
  | [], _ => rfl
  | ⟨t, e⟩ :: es, k => by simp only [selArgs, List.map_cons, selArgs_flt T es]

theorem selArgs_noFlt (T : Rules.ETiler) (args : List AExpr) (k : Nat) :
    (selArgs T args k).2.1.all (!·.flt) = args.all (!·.1.isFlt) := by
  have h := congrArg (fun l => l.all (!·)) (selArgs_flt T args k)
  simpa [List.all_map, Function.comp_def] using h

theorem selArgs_length' (T : Rules.ETiler) (args : List AExpr) (k : Nat) :
    (selArgs T args k).2.1.length = args.length := by
  have := congrArg List.length (selArgs_w T args k); simpa using this


/-- `va_arg`'s code has no dynamic-stack instruction and no `cmpxchg`
loop. -/
theorem vaArgCode_notDyn {t : Sty} {d : Mx.VReg} {a : Mx.Addr} {k : Nat} {y : Mx.Instr}
    (hy : y ∈ Rules.vaArgCode t d a k) : y.isDyn = false ∧ y.isLoop = false := by
  simp only [Rules.vaArgCode, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- The instruction is no call. -/
def IRNotCall : IR.Instr → Prop
  | .call .. => False
  | _ => True

theorem isyms_irSyms {i : IR.Instr} (h : Proof.Lower.ISyms G i) (hc : IRNotCall i) :
    ∀ g ∈ instrSymsIR i, G g := by
  cases i <;> simp only [Proof.Lower.ISyms, instrSymsIR, List.mem_append] at h ⊢
  all_goals first
    | exact esyms_iff.1 h
    | exact fun g hg => hg.elim (esyms_iff.1 h.1 g) (esyms_iff.1 h.2 g)
    | exact fun g hg => hg.elim (fun hg => hg.elim (esyms_iff.1 h.1 g) (esyms_iff.1 h.2.1 g)) (esyms_iff.1 h.2.2 g)
    | exact fun g hg => absurd hg List.not_mem_nil
    | exact hc.elim

theorem selInstr_syms (opt : List Rules.Rule) (va : VaOffs) (i : IR.Instr) (h : Proof.Lower.ISyms G i)
    (hc : IRNotCall i) (k : Nat) : MxSyms G (selInstr opt va i k).1 := by
  have hnc : ∀ dst f sig args, i ≠ .call dst f sig args := by
    rintro _ _ _ _ rfl; exact hc
  by_cases hva : i.isVa = true
  · cases i with
    | vaStart p =>
      rw [selInstr_vaStart]
      rcases va with _ | ⟨gp, fp, o⟩
      · exact MxSyms.nil
      have ha := selAddr_in (S := fun _ => True) opt p k (exprIn_syms h)
      refine (MxSyms.of_codeIn ha.1).append ?_
      generalize (selAddr (ET opt) p k).2.1 = a at ha ⊢
      have e : ∀ d, Mx.Addr.refSyms { a with disp := d } = a.refSyms := fun _ => rfl
      intro x hx
      simp only [Rules.vaStartCode, List.mem_cons, List.not_mem_nil, or_false] at hx
      refine ⟨fun g hg => ?_, by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial⟩
      rw [instrSyms_eq] at hg
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Mx.Instr.refSyms, Mx.Opnd.refSyms, e, List.append_nil] at hg <;>
        first | exact ha.2.2 g hg | simp [Mx.Addr.refSyms] at hg
    | vaEnd p => rw [selInstr_vaEnd]; exact MxSyms.nil
    | vaCopy d e =>
      rw [selInstr_vaCopy]
      have ha := selAddr_in (S := fun _ => True) opt d k (exprIn_syms h.1)
      have hb := selAddr_in (S := fun _ => True) opt e (selAddr (ET opt) d k).2.2 (exprIn_syms h.2)
      refine ((MxSyms.of_codeIn ha.1).append (MxSyms.of_codeIn hb.1)).append ?_
      intro y hy
      obtain ⟨hs, hc₁, hc₂⟩ := vaCopyCode_mem hy
      refine ⟨fun g hg => (hs g (by rwa [instrSyms_eq] at hg)).elim (ha.2.2 g) (hb.2.2 g), ?_⟩
      cases y <;> first | trivial | exact hc₁ _ _ _ rfl | exact hc₂ _ _ _ rfl
    | vaArg x p fn =>
      rw [selInstr_vaArg]
      have ha := selAddr_in (S := fun _ => True) opt p k (exprIn_syms h)
      refine (MxSyms.of_codeIn ha.1).append ?_
      intro y hy
      obtain ⟨hs, hc₁, hc₂⟩ := vaArgCode_mem hy
      have hnd := vaArgCode_notDyn hy
      refine ⟨fun g hg => ha.2.2 g (hs g (by rwa [instrSyms_eq] at hg)), ?_⟩
      cases y <;> first | trivial | exact hc₁ _ _ _ rfl | exact hc₂ _ _ _ rfl |
        simp [Mx.Instr.isDyn, Mx.Instr.isLoop] at hnd
    | _ => simp [IR.Instr.isVa] at hva
  by_cases hbf : i.isBf = true
  · -- A bit-field access's code is byte moves, shifts and arithmetic (`BfInstr`), so no call, no
    -- dynamic-stack instruction and no `aloop`.
    have hc' : ∀ {a : Mx.Addr} {o : Mx.Opnd} {y : Mx.Instr}, BfInstr a o y → NotCall y := fun h => by
      rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
        ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
    cases i with
    | bfload x p bf sz =>
      rw [selInstr_bfload]
      have ha := selAddr_in (S := fun _ => True) opt p k (exprIn_syms h)
      refine (MxSyms.of_codeIn ha.1).append ?_
      intro y hy
      obtain ⟨-, hs, -, -, -⟩ := (bfLoadCode_bf (o := .imm 0) hy).facts
      refine ⟨fun g hg => ?_, hc' (bfLoadCode_bf (o := .imm 0) hy)⟩
      rcases hs g (by rwa [instrSyms_eq] at hg) with hg | hg
      · exact ha.2.2 g hg
      · simp [Mx.Opnd.refSyms] at hg
    | bfstore p v bf sz ini =>
      rw [selInstr_bfstore]
      have ha := selAddr_in (S := fun _ => True) opt p k (exprIn_syms h.1)
      have hv' := selExpr_syms opt v (selAddr (ET opt) p k).2.2 h.2
      refine ((MxSyms.of_codeIn ha.1).append hv'.1).append ?_
      intro y hy
      obtain ⟨-, hs, -, -, -⟩ := (bfStoreCode_bf hy).facts
      refine ⟨fun g hg => ?_, hc' (bfStoreCode_bf hy)⟩
      rcases hs g (by rwa [instrSyms_eq] at hg) with hg | hg
      · exact ha.2.2 g hg
      · revert hg hv'; cases (ET opt _ v (selAddr (ET opt) p k).2.2).2.1 <;> simp [OpNoMem, Mx.Opnd.refSyms]
    | _ => simp [IR.Instr.isBf] at hbf
  by_cases hat : i.isAtomic = true
  · cases i with
    | aload x p al o kd =>
      rw [selInstr_aload]
      have ha := selAddr_in (S := fun _ => True) opt p k (exprIn_syms h)
      exact (MxSyms.of_codeIn ha.1).append (MxSyms.one fun g hg => by
        rw [instrSyms_eq] at hg; exact ha.2.2 g (by simpa [Mx.Instr.refSyms] using hg))
    | astore p v al o =>
      rw [selInstr_astore]
      have ha := selAddr_in (S := fun _ => True) opt p k (exprIn_syms h.1)
      refine ((MxSyms.of_codeIn ha.1).append
        (MxSyms.of_codeIn (toReg_selExpr_in opt v _ (exprIn_syms h.2)))).append (MxSyms.one fun g hg => ?_)
      rw [instrSyms_eq] at hg
      exact ha.2.2 g (by simpa [Mx.Instr.refSyms] using hg)
    | armw op x p v al o kd =>
      rw [selInstr_armw]
      have ha := selAddr_in (S := fun _ => True) opt p k (exprIn_syms h.1)
      refine ((MxSyms.of_codeIn ha.1).append
        (MxSyms.of_codeIn (toReg_selExpr_in opt v _ (exprIn_syms h.2)))).append
        (MxSyms.one (fun g hg => ?_) (by cases op <;> trivial))
      rw [instrSyms_eq] at hg
      exact ha.2.2 g (by cases op <;> simpa [Rules.armwInstr, Mx.Instr.refSyms] using hg)
    | afence o =>
      rw [selInstr_afence]
      cases o <;> first | exact MxSyms.nil | exact MxSyms.one (fun g hg => by
        rw [instrSyms_eq] at hg; simp [Mx.Instr.refSyms] at hg)
    | asfence o => rw [selInstr_asfence]; exact MxSyms.nil
    | _ => simp [IR.Instr.isAtomic] at hat
  cases hv : Cfg.isVol i
  · rw [selInstr_tile opt va hnc hv (by simpa using hva) (by simpa using hat) (by simpa using hbf)]
    exact MxSyms.of_codeIn (tileInstr_in opt i ⟨fun _ _ => trivial, isyms_irSyms h hc⟩ k)
  · cases i with
    | vload x p al q =>
      rw [selInstr_vload]
      have ha := selAddr_in (S := fun _ => True) opt p k (exprIn_syms h)
      exact (MxSyms.of_codeIn ha.1).append (MxSyms.one fun g hg => by
        rw [instrSyms_eq] at hg; exact ha.2.2 g (by simpa [Mx.Instr.refSyms] using hg))
    | vstore p v al =>
      rw [selInstr_vstore]
      have ha := selAddr_in (S := fun _ => True) opt p k (exprIn_syms h.1)
      have hv' := selExpr_syms opt v (selAddr (ET opt) p k).2.2 h.2
      refine ((MxSyms.of_codeIn ha.1).append hv'.1).append (MxSyms.one fun g hg => ?_)
      rw [instrSyms_eq] at hg
      simp only [Mx.Instr.refSyms, List.mem_append] at hg
      rcases hg with hg | hg
      · exact ha.2.2 g hg
      · revert hg hv'; cases (ET opt _ v (selAddr (ET opt) p k).2.2).2.1 <;> simp [OpNoMem, Mx.Opnd.refSyms]
    | _ => simp [Cfg.isVol] at hv

end

theorem mapM_some_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → r.length = l.length
  | [], r, h => by simp at h; subst h; rfl
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => rw [ha] at h; cases h
    | some b =>
      cases hl : l.mapM f with
      | none => rw [ha, hl] at h; cases h
      | some r' =>
        rw [ha, hl] at h
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        simp [mapM_some_length hl]

/-! ### What a selected instruction satisfies -/

/-- What an indirect call's signature satisfies (fn-ptr F2, F3a, F3c,
F3d): it is the signature, with floating types (fn-ptr F3c), of the call
type `Slice.callType fty args` (prototyped, not variadic; for a variadic
`fty`, since fn-ptr F3d, its parameters followed by the trailing
arguments' types), which is a function type of `Typed`
(`Typed.funTypeOk` with floats), with at most `Slice.maxCallArgs`
parameters of class INTEGER and `Slice.maxSseArgs` of class SSE, the
trailing arguments' C types and the variadic mark aside (`Sig.vaTys`,
`Sig.va`). -/
def IndKey (es : Array LeanCFrontend.Ast.EnumInfo) (sig : Sig) : Prop :=
  ∃ fty args, Lower.sigOf? es LeanCFrontend.Target.x86_64_linux (Frontend.Slice.callType fty args) true =
      some { sig with vaTys := [], va := false } ∧
    Frontend.Slice.intCount (Frontend.Slice.callType fty args).params ≤ Frontend.Slice.maxCallArgs ∧
    Frontend.Slice.sseCount (Frontend.Slice.callType fty args).params ≤ Frontend.Slice.maxSseArgs ∧
    Frontend.Typed.funTypeOk es (Frontend.Slice.callType fty args) true true = true

open Proof.Lower (SymGood) in
/-- A selected call: a direct call of a function `d` the unit declares
(the first of that symbol), used by the unit's definitions (`S`),
through a type `fty` compatible with `d`'s declared type
(`C.funCompatIn` within the unit, `C.EnumCmp.within`: an enumerated type compatible with its integer type, C17 6.7.2.2p4) and with `Slice.CallDefOK` (both prototyped,
`d` a definition whose entry type, `Slice.defType`, is compatible
with the call's, `Slice.callType`, or `d` a declaration without a
prototype called with no argument through an `fty` without one and with
no parameter list), two separate conditions, with the widths of the signature of its call type
(`Slice.callType fty args`: `fty`'s for a prototyped non-variadic `fty`,
else its parameters followed by the trailing arguments' types, all of
them for a type without a prototype), with at most `Slice.maxCallArgs`
arguments of class INTEGER and `Slice.maxSseArgs` of class SSE if
variadic (`Typed.callArity`). A selected indirect call (fn-ptr F3a,
F3c) has the widths and classes of a signature `IndKey` takes. No other
instruction is a call, and no selected instruction is a dynamic-stack
instruction (`dynAlloc`, `alloca`, `release`: selection makes none yet). -/
def MCall (P : LeanCFrontend.Ast.Program) (S : List String) : Mx.Instr → Prop
  | .call f rs ret => ∃ s ln d fty args sig, f = Lower.refOf s ln ∧ C.declLinkage P s = some ln ∧ s ∈ S ∧
      P.functions.toList.find? (·.symbol == s) = some d ∧
        C.funCompatIn (· == ·) (C.EnumCmp.within P.enums) d.type fty = true ∧
      Frontend.Slice.CallDefOK d fty args ∧
      Lower.sigOf? P.enums LeanCFrontend.Target.x86_64_linux (Frontend.Slice.callType fty args) true = some sig ∧
      Frontend.Typed.callArity fty args = true ∧
      rs.map (·.w) = sig.params.map Mx.width ∧ ret.map (·.1) = sig.ret.map Mx.width ∧
      rs.map (·.flt) = sig.params.map Sty.isFlt ∧ ret.map (·.2.1) = sig.ret.map Sty.isFlt ∧
      Frontend.Typed.funTypeOk P.enums (Frontend.Slice.callType fty args) true true = true
  | .callInd _ rs ret => ∃ sig, IndKey P.enums sig ∧
      rs.map (·.w) = sig.params.map Mx.width ∧ ret.map (·.1) = sig.ret.map Mx.width ∧
      rs.map (·.flt) = sig.params.map Sty.isFlt ∧ ret.map (·.2.1) = sig.ret.map Sty.isFlt
  | .dynAlloc .. | .alloca .. | .release .. => False
  | .aloop .. => False
  | _ => True

open Proof.Lower (SymGood) in
/-- A selected instruction: each of its symbols is the unit's, by its
linkage, used by its definitions, or the internal object of one of the
unit's string literals (`SymGood`), and it is an `MCall` (a call as
`MCall` says; no dynamic-stack instruction). -/
def MGood (P : LeanCFrontend.Ast.Program) (S : List String) (i : Mx.Instr) : Prop :=
  (∀ g ∈ instrSyms i, SymGood P S g) ∧ MCall P S i

theorem mCall_of_notCall {P : LeanCFrontend.Ast.Program} {S : List String} {i : Mx.Instr} (h : NotCall i) :
    MCall P S i := by
  cases i <;> first | trivial | exact h.elim

/-- Selection's instructions are no dynamic-stack instructions. -/
theorem MCall.not_dyn {P : LeanCFrontend.Ast.Program} {S : List String} {i : Mx.Instr} (h : MCall P S i) :
    i.isDyn = false := by
  cases i <;> first | rfl | exact h.elim

/-- Selection makes no `cmpxchg`-loop read-modify-write yet (PR A7). -/
theorem MCall.not_loop {P : LeanCFrontend.Ast.Program} {S : List String} {i : Mx.Instr} (h : MCall P S i) :
    i.isLoop = false := by
  cases i <;> first | rfl | exact h.elim

theorem mGood_of_syms {P : LeanCFrontend.Ast.Program} {S : List String} {is : List Mx.Instr}
    (h : MxSyms (Proof.Lower.SymGood P S) is) : ∀ i ∈ is, MGood P S i :=
  fun i hi => ⟨(h i hi).1, mCall_of_notCall (h i hi).2⟩

/-! ### The lowered bodies -/

section
open LeanCFrontend LeanCFrontend.Ast Proof.Lower Compile.Lower
variable {p : Ast.Program} {q : Lc.Unit}

/-- What a direct call's reference (its callee and signature) satisfies
in a lowered unit: as `CallGood`, without the destination, which is no
reference (selection takes the result's width from the signature,
`selDst`, so a pass may drop a dead result's destination): a direct call
of a function `d` the unit declares, through a function type `fty`
compatible with `d`'s declared type (`C.funCompatIn` within the unit, `C.EnumCmp.within`: an enumerated type compatible with its integer type, C17 6.7.2.2p4) and with
`Slice.CallDefOK` (both prototyped, `d` a definition whose entry type
is compatible with the call's, or `d` a declaration without a prototype
called with no argument through an `fty` without one and with no
parameter list), two separate conditions, at the signature of
`Slice.callType fty args` (for a variadic `fty` or one without a
prototype, its parameters followed by the trailing arguments' types),
its trailing arguments' C types aside (`Sig.vaTys`), with
`Typed.callArity`. -/
def CallKey (P : Ast.Program) (S : List String) (f : SymRef) (sig : Sig) : Prop :=
  ∃ s ln d fty args, f = refOf s ln ∧ C.declLinkage P s = some ln ∧ s ∈ S ∧
    P.functions.toList.find? (·.symbol == s) = some d ∧
      C.funCompatIn (· == ·) (C.EnumCmp.within P.enums) d.type fty = true ∧
    Frontend.Slice.CallDefOK d fty args ∧
      sigOf? P.enums Target.x86_64_linux (Frontend.Slice.callType fty args) true = some { sig with vaTys := [], va := false } ∧
    Frontend.Typed.callArity fty args = true ∧ Frontend.Typed.funTypeOk P.enums (Frontend.Slice.callType fty args) true true = true

/-- A call is direct, of a callee and signature `CallKey` takes, or
indirect, of a signature `IndKey` takes. -/
def CallK (P : Ast.Program) (S : List String) : IR.Instr → Prop
  | .call _ (.direct f) sig _ => CallKey P S f sig
  | .call _ (.indirect _) sig _ => IndKey P.enums sig
  | _ => True

/-- A signature type of the slice is one of the volatile slice: the
`vol := true` check admits every type the `vol := false` one does. -/
theorem sigTyOk_volTrue {es : Array EnumInfo} {q : QualType} {vol : Bool} (h : Frontend.Typed.sigTyOk es q vol = true) :
    Frontend.Typed.sigTyOk es q true = true := by
  cases vol
  · simp only [Frontend.Typed.sigTyOk] at h ⊢
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp h
    exact Option.isSome_iff_exists.mpr ⟨τ, Proof.Lower.sliceAt_of_slice (vo := true) hτ⟩
  · exact h

theorem funTypeOk_volTrue {es : Array EnumInfo} {f : FunType} {vol : Bool} (h : Frontend.Typed.funTypeOk es f true vol = true) :
    Frontend.Typed.funTypeOk es f true true = true := by
  simp only [Frontend.Typed.funTypeOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h ⊢
  exact ⟨⟨h.1.1, fun q hq => (h.1.2 q hq).imp_left sigTyOk_volTrue⟩,
    h.2.imp_left (·.imp_left sigTyOk_volTrue)⟩

theorem callK_of_callGood {P : Ast.Program} {S : List String} {i : IR.Instr} {vol : Bool} (h : CallGood P S i vol) : CallK P S i := by
  cases i with
  | call dst f sig args =>
    cases f with
    | indirect _ =>
      obtain ⟨fty, cargs, h1, h2, h3, h4⟩ := h
      exact ⟨fty, cargs, h1, h2, h3, funTypeOk_volTrue h4⟩
    | direct _ =>
      obtain ⟨s, ln, d, fty, cargs, rfl, h1, h2, h3, h4, h5, h6, -, h8, h9⟩ := h
      exact ⟨s, ln, d, fty, cargs, rfl, h1, h2, h3, h4, h5, h6, h8, funTypeOk_volTrue h9⟩
  | _ => trivial

/-- What every instruction of a lowered body satisfies: its symbols are
the unit's (`ISyms`), a call is a `CallK`, and it agrees with its
signature. -/
def BI (p : Ast.Program) (i : IR.Instr) : Prop :=
  (ISyms (SymGood p (C.usedSyms p)) i ∧ CallK p (C.usedSyms p) i) ∧ i.sigOk = true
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
    (hfn : func Target.x86_64_linux p.view f b true = .ok fn) (hck : fn.check = true) :
    fn.body.Every (BI p) (BC p) (BR p fn.sig.ret) := by
  have htf := typed_func' ht hf hb
  simp only [Frontend.Typed.func, Bool.and_eq_true] at htf
  have h1 : fn.body.Every (IGood p (C.usedSyms p) true) (CGood p (C.usedSyms p)) (RGood p (C.usedSyms p)) := by
    have hbody : ∀ n bd n', LowEntryAt true (funcCtx Target.x86_64_linux p b) b n bd n' →
        bd.Every (IGood p (C.usedSyms p) true) (CGood p (C.usedSyms p)) (RGood p (C.usedSyms p)) := by
      intro _ _ _ hl
      rcases hl with ⟨-, hl⟩ | ⟨-, hl⟩
      · exact lowS_good (vo := true) (E := (funcCtx Target.x86_64_linux p b).E)
          (Y := { T := Target.x86_64_linux, P := p, vars := funcVars b }) (S := C.usedSyms p)
          rfl rfl hl rfl rfl htf.1.1.1.2 (stmtRefs_used hf hb)
      · -- `C.volEntry`'s lowering.
        exact lowS_good (vo := true) (E := (funcCtx Target.x86_64_linux p b).E)
          (Y := { T := Target.x86_64_linux, P := p, vars := funcVars b }) (S := C.usedSyms p)
          rfl rfl hl rfl rfl (Progress.volEntry_typed (typed_func' ht hf hb))
          (fun x hx => stmtRefs_used hf hb x (Progress.stmtRefs_volEntry b x hx))
    cases hm : C.retInMem Target.x86_64_linux p.composites p.enums f.type.ret.ty
    · obtain ⟨-, -, -, -, n, hl⟩ := func_inv hfn hm
      exact hbody _ _ _ hl
    · obtain ⟨n, hl⟩ := funcMem_body hfn hm
      exact hbody _ _ _ hl
  have h2 : fn.body.check fn.sig.ret 0 = true := by
    simp only [Lc.Func.check, Bool.and_eq_true] at hck; exact hck.1.1.1.1.1.2
  exact (h1.and _ (Lc.Stmt.Every.of_check _ h2 h1.isStatic)).mono (fun _ h => ⟨⟨h.1.1, callK_of_callGood h.1.2⟩, h.2⟩)
    (fun _ h => h.1) (fun _ h => h)

/-- The blocks of the linearisation of a lowered function. -/
theorem lin_good (hq : lower p = .ok q) (hok : Lc.Ok q) {fn : Lc.Func} (h : fn ∈ q.funcs) :
    ∀ lb ∈ (Compile.lineariseFunc fn).blocks, Linearise.BlockEvery (BI p) (BC p) (BR p fn.sig.ret) lb.2 := by
  obtain ⟨f, hf, b, hb, hfn⟩ := lowered_func hq h
  have hck : fn.check = true := by
    simp only [Lc.Ok, Lc.Unit.check, Bool.and_eq_true, List.all_eq_true] at hok; exact hok.2 fn h
  exact Linearise.every_blocks ⟨RGood.none, fun _ h => nomatch h⟩ (body_good (lower_ok hq).2.1 hf hb hfn hck)

/-- Edge arguments naming only the unit's symbols, by their linkage. -/
def ArgsGood (p : Ast.Program) (args : List AExpr) : Prop := ∀ a ∈ args, ESyms (SymGood p (C.usedSyms p)) a.2

/-- What every terminator of the middle end's output satisfies: as
`Linearise.TermEvery`, with edge arguments (SSA construction's block
arguments) that name only the unit's symbols. -/
def TermGood (p : Ast.Program) (ret : Option Sty) : Cfg.Term → Prop
  | .jump e => ArgsGood p e.args
  | .branch c t f => BC p c ∧ ArgsGood p t.args ∧ ArgsGood p f.args
  | .ret v _ => BR p ret v
  | .trap => True

/-- What every block instruction of the middle end's output satisfies:
an instruction `BI`, a dynamic allocation's size good symbols (milestone
9; selection gives the dynamic allocations no code yet). -/
def InstGood (p : Ast.Program) : Cfg.Inst → Prop
  | .op i => BI p i
  | .alloc _ | .free _ => True
  | .dynAlloc _ n dims => ESyms (SymGood p (C.usedSyms p)) n ∧ ∀ e ∈ dims, ESyms (SymGood p (C.usedSyms p)) e
  | .alloca _ n => ESyms (SymGood p (C.usedSyms p)) n
  | .callMem _ f sig _ _ args =>
    ISyms (SymGood p (C.usedSyms p)) (.call none f sig args) ∧ CallK p (C.usedSyms p) (.call none f sig args)
  | .endFull => True

theorem InstGood.of_every {i : Cfg.Inst} (h : Linearise.InstEvery (BI p) i) : InstGood p i := by
  cases i with
  | op i => exact h
  | alloc _ | free _ => trivial
  | dynAlloc _ _ _ | alloca _ _ | callMem _ _ _ _ _ _ | endFull => exact h.elim

/-- What every block of the middle end's output satisfies. -/
def BlockGood (p : Ast.Program) (ret : Option Sty) (b : Cfg.Block) : Prop :=
  (∀ i ∈ b.body, InstGood p i) ∧ TermGood p ret b.term

theorem BlockGood.of_every {ret : Option Sty} {b : Cfg.Block} (h : Linearise.BlockEvery (BI p) (BC p) (BR p ret) b) :
    BlockGood p ret b := by
  obtain ⟨-, hi, ht⟩ := h
  refine ⟨fun i h => InstGood.of_every (hi i h), ?_⟩
  revert ht
  cases b.term with
  | jump e => intro h; simp [TermGood, ArgsGood, show e.args = [] from h]
  | branch c t f =>
    rintro ⟨hc, ht, hf⟩
    exact ⟨hc, by simp [ArgsGood, ht], by simp [ArgsGood, hf]⟩
  | ret v _ => exact And.left
  | trap => exact id

end

/-! ### SSA construction keeps them -/

section
open LeanCFrontend LeanCFrontend.Ast Proof.Lower Compile.Ssa
variable {G : SymRef → Prop} {p : Ast.Program}

theorem esyms_renE (r : ATemp → Nat) : ∀ {t : Sty} (e : Expr t), ESyms G (renE r e) ↔ ESyms G e
  | _, .temp _ | _, .const _ | _, .sym _ | _, .slot _ | _, .null | _, .fconst _ => Iff.rfl
  | _, .bin _ a b | _, .shift _ a b | _, .cmp _ a b | _, .fcmp _ a b => by
      simp only [renE, ESyms, esyms_renE r a, esyms_renE r b]
  | _, .un _ a | _, .lnot a | _, .conv a | _, .fneg a | _, .ftruth a | _, .itof a | _, .ftoi a => by
      simp only [renE, ESyms, esyms_renE r a]

theorem isyms_renI (u d : ATemp → Nat) (i : IR.Instr) : ISyms G (renI u d i) ↔ ISyms G i := by
  cases i with
  | call dst f sig args =>
    cases f <;> simp [renI, renCallee, ISyms, esyms_renE, renA]
  | _ => simp only [renI, ISyms, esyms_renE]

theorem callK_renI {P : Ast.Program} {S : List String} (u d : ATemp → Nat) {i : IR.Instr}
    (h : CallK P S i) : CallK P S (renI u d i) := by
  cases i with
  | call dst f sig args => cases f <;> exact h
  | _ => trivial

theorem instGood_rwInst (N : Nat) (σ : Env) (n : Nat) {i : Cfg.Inst} (h : InstGood p i) :
    InstGood p (rwInst N σ n i) := by
  cases i with
  | op i =>
    obtain ⟨⟨hs, hc⟩, hk⟩ := h
    exact ⟨⟨(isyms_renI _ _ i).2 hs, callK_renI _ _ hc⟩, by rw [Proof.Ssa.sigOk_renI]; exact hk⟩
  | alloc _ | free _ => trivial
  | dynAlloc _ e dims =>
    refine ⟨(esyms_renE _ e).2 h.1, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (esyms_renE _ y).2 (h.2 y hy)
  | alloca _ e => exact (esyms_renE _ e).2 h
  | callMem _ f sig _ _ args =>
    exact ⟨(isyms_renI (uRen N σ) (dRen N n) (.call none f sig args)).2 h.1,
      callK_renI (uRen N σ) (dRen N n) h.2⟩
  | endFull => trivial

/-- SSA renaming keeps `InstEvery` (which excludes the dynamic
allocations), for callers that need it rather than `InstGood`. -/
theorem instEvery_rwInst (N : Nat) (σ : Env) (n : Nat) {i : Cfg.Inst} (h : Linearise.InstEvery (BI p) i) :
    Linearise.InstEvery (BI p) (rwInst N σ n i) := by
  cases i with
  | op i =>
    obtain ⟨⟨hs, hc⟩, hk⟩ := h
    exact ⟨⟨(isyms_renI _ _ i).2 hs, callK_renI _ _ hc⟩, by rw [Proof.Ssa.sigOk_renI]; exact hk⟩
  | alloc _ | free _ => trivial
  | dynAlloc _ _ _ | alloca _ _ | callMem _ _ _ _ _ _ | endFull => exact h.elim

theorem argsGood_rwEdge (N : Nat) (phi : IR.Label → List ATemp) (σ : Env) {e : Cfg.Edge}
    (h : ArgsGood p e.args) : ArgsGood p (rwEdge N phi σ e).args := by
  intro a ha
  simp only [rwEdge, List.mem_append, List.mem_map] at ha
  rcases ha with ⟨a, ha, rfl⟩ | ⟨x, _, rfl⟩
  · exact (esyms_renE _ a.2).2 (h a ha)
  · trivial

theorem termGood_rwTerm {ret : Option Sty} (N : Nat) (phi : IR.Label → List ATemp) (σ : Env) {t : Cfg.Term}
    (h : TermGood p ret t) : TermGood p ret (rwTerm N phi σ t) := by
  cases t with
  | jump e => exact argsGood_rwEdge N phi σ (e := e) h
  | branch c a b =>
    obtain ⟨hc, ha, hb⟩ := h
    exact ⟨(esyms_renE _ c).2 hc, argsGood_rwEdge N phi σ ha, argsGood_rwEdge N phi σ hb⟩
  | ret v =>
    obtain ⟨hg, ht⟩ := h
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · cases v with
      | none => cases he
      | some v =>
        simp only [Option.map_some, Option.some.injEq] at he
        subst he
        exact (esyms_renE _ v.2).2 (hg v rfl)
    · cases v with
      | none => cases he
      | some v =>
        simp only [Option.map_some, Option.some.injEq] at he
        subst he
        exact ht v rfl
  | trap => trivial

/-- **SSA construction keeps `BlockGood`.** -/
theorem BlockGood.rw {ret : Option Sty} {b : Cfg.Block} (h : BlockGood p ret b) (c : Cert) (l : IR.Label) :
    BlockGood p ret (rwBlock c l b) := by
  obtain ⟨hi, ht⟩ := h
  refine ⟨fun i hi' => ?_, termGood_rwTerm _ _ _ ht⟩
  obtain ⟨i, hi'', σ, n, rfl⟩ := Proof.Ssa.mem_rwBody hi'
  exact instGood_rwInst _ _ _ (hi i hi'')

/-- The blocks of the middle end's output for a lowered function. -/
theorem middle_good {q : Lc.Unit} (hq : Compile.lower p = .ok q) (hok : Lc.Ok q) {fn : Lc.Func} (h : fn ∈ q.funcs) :
    ∀ lb ∈ (Compile.middleFunc fn).blocks, BlockGood p fn.sig.ret lb.2 :=
  Proof.Ssa.func_blocks (P := BlockGood p fn.sig.ret) (fun lb hlb => BlockGood.of_every (lin_good hq hok h lb (Proof.Prune.mem_pruneFunc_blocks (l := lb.1) (b := lb.2) hlb)))
    ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩ (fun _ _ _ h => h.rw _ _)

end

/-! ### Emission's facts over the references

docs/design/OPT.md, section 2.1, *Emission's facts*. What `BlockGood`
asks of a unit's blocks is a fact of each of its references (`KeyGood`,
over `Opt.Refs`) together with `Opt.ProgCommon`'s call and return
typing: `blocksGood_of_refs`. The middle end's output has it of every
reference (`refs_middle`), and a pass adds no reference
(`Opt.Pass.Correct.refs`, `Opt.run_refs`) and keeps `ProgCommon`
(`Opt.run_pre`), so the units after the passes have `BlockGood` too
(`Proof.Emit.post_good`, `Proof/Emit/TotalUnit.lean`). -/

section
open LeanCFrontend LeanCFrontend.Ast Proof.Lower Compile.Lower
open Proof.Opt (RefKey exprRefs instrRefs instRefs edgeRefs termRefs funcRefs Refs ProgCommon)
variable {p : Ast.Program}

/-- **What emission's totality takes of one reference** of the code of a
unit lowered from `p`: a symbol named is one of the unit's by its
linkage, used by its definitions, or a string literal's object
(`SymGood`); a direct call has a callee and signature as `CallKey`
asks, an indirect one a signature as `IndKey` asks; a slot named,
nothing. -/
def KeyGood (p : Ast.Program) : RefKey → Prop
  | .sym r => SymGood p (C.usedSyms p) r
  | .call (some f) sig => CallKey p (C.usedSyms p) f sig
  | .call none sig => IndKey p.enums sig
  | .slot _ _ => True

theorem esyms_iff_refs (fn : SymRef) : ∀ {t : Sty} (e : Expr t),
    ESyms (SymGood p (C.usedSyms p)) e ↔ ∀ k ∈ exprRefs fn e, KeyGood p k := by
  intro t e
  induction e with
  | bin _ a b iha ihb | shift _ a b iha ihb | cmp _ a b iha ihb | fcmp _ a b iha ihb =>
    simp only [ESyms, exprRefs, List.mem_append, or_imp, forall_and, iha, ihb]
  | un _ a ih | lnot a ih | conv a ih | fneg a ih | ftruth a ih | itof a ih | ftoi a ih =>
    simp only [ESyms, exprRefs, ih]
  | sym g => simp [ESyms, exprRefs, KeyGood]
  | slot => simp [ESyms, exprRefs, KeyGood]
  | temp | const | null | fconst => simp [ESyms, exprRefs]

theorem args_iff_refs (fn : SymRef) (args : List AExpr) :
    (∀ a ∈ args, ESyms (SymGood p (C.usedSyms p)) a.2) ↔ ∀ k ∈ args.flatMap (fun a => exprRefs fn a.2), KeyGood p k := by
  simp only [List.mem_flatMap, esyms_iff_refs fn]
  exact ⟨fun h k ⟨a, ha, hk⟩ => h a ha k hk, fun h a ha k hk => h k ⟨a, ha, hk⟩⟩

/-- An instruction of the middle end's output: its references. -/
theorem refs_of_bi (fn : SymRef) {i : IR.Instr} (h : BI p i) : ∀ k ∈ instrRefs fn i, KeyGood p k := by
  obtain ⟨⟨hs, hc⟩, -⟩ := h
  cases i with
  | call dst f sig args =>
    cases f with
    | indirect q =>
      have hq := (esyms_iff_refs fn q).1 hs.1
      have ha := (args_iff_refs fn args).1 hs.2
      intro k hk
      simp only [instrRefs, List.mem_cons, List.mem_append] at hk
      rcases hk with (rfl | hk) | hk
      · exact hc
      · exact hq k hk
      · exact ha k hk
    | direct g =>
      have ha := (args_iff_refs fn args).1 hs.2
      intro k hk
      simp only [instrRefs, List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact hc
      · exact ha k hk
  | _ =>
    simp only [ISyms] at hs
    simp only [instrRefs, List.mem_append, or_imp, forall_and, ← esyms_iff_refs fn]
    first | exact hs | exact ⟨hs.1, hs.2⟩ | exact ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩ | exact fun _ h => absurd h List.not_mem_nil

/-- An instruction whose references are good and that agrees with its
signature (`Bridge.CallTyped`): `BI`. -/
theorem bi_of_refs (fn : SymRef) {i : IR.Instr} (hr : ∀ k ∈ instrRefs fn i, KeyGood p k)
    (hc : Bridge.CallTyped (.op i)) : BI p i := by
  cases i with
  | call dst f sig args =>
    obtain ⟨hargs, hdst⟩ := hc
    cases f with
    | indirect q =>
      have hk : IndKey p.enums sig := hr (.call none sig) (by simp [instrRefs])
      have hq := (esyms_iff_refs fn q).2 fun k hk => hr k (by
        simp only [instrRefs, List.mem_cons, List.mem_append]; exact .inl (.inr hk))
      have ha := (args_iff_refs fn args).2 fun k hk => hr k (by
        simp only [instrRefs, List.mem_cons, List.mem_append]; exact .inr hk)
      refine ⟨⟨⟨hq, ha⟩, hk⟩, ?_⟩
      simp only [IR.Instr.sigOk, hargs, beq_self_eq_true, Bool.true_and]
      cases dst with
      | none => rfl
      | some x => simp [← hdst x rfl]
    | direct g =>
      have hk : CallKey p (C.usedSyms p) g sig := hr (.call (some g) sig) (by simp [instrRefs])
      obtain ⟨s, ln, -, -, -, rfl, hl, hu, -⟩ := hk
      have ha := (args_iff_refs fn args).2 fun k hk => hr k (by simp only [instrRefs]; exact List.mem_cons_of_mem _ hk)
      refine ⟨⟨⟨.inl ⟨s, ln, rfl, hl, hu⟩, ha⟩, hr (.call (some _) sig) (by simp [instrRefs])⟩, ?_⟩
      simp only [IR.Instr.sigOk, hargs, beq_self_eq_true, Bool.true_and]
      cases dst with
      | none => rfl
      | some x => simp [← hdst x rfl]
  | _ =>
    simp only [instrRefs, List.mem_append, or_imp, forall_and, ← esyms_iff_refs fn] at hr
    refine ⟨⟨?_, trivial⟩, rfl⟩
    simp only [ISyms]
    all_goals first | exact hr | exact ⟨hr.1, hr.2⟩ | exact ⟨hr.1.1, hr.1.2, hr.2⟩

theorem refs_of_inst (fn : SymRef) {i : Cfg.Inst} (h : InstGood p i) :
    ∀ k ∈ instRefs fn i, KeyGood p k := by
  cases i with
  | op i => exact refs_of_bi fn h
  | alloc ss | free ss =>
    intro k hk
    simp only [instRefs, List.mem_map] at hk
    obtain ⟨s, -, rfl⟩ := hk
    trivial
  | dynAlloc s n dims =>
    intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · trivial
    · rcases List.mem_append.1 hk with hk | hk
      · exact (esyms_iff_refs fn n).1 h.1 k hk
      · obtain ⟨e, he, hk⟩ := List.mem_flatMap.1 hk
        exact (esyms_iff_refs fn e).1 (h.2 e he) k hk
  | alloca _ n => exact (esyms_iff_refs fn n).1 h
  | callMem _ f sig _ _ args =>
    obtain ⟨hs, hc⟩ := h
    cases f with
    | indirect q =>
      have hq := (esyms_iff_refs fn q).1 hs.1
      have ha := (args_iff_refs fn args).1 hs.2
      intro k hk
      simp only [instRefs, List.mem_cons, List.mem_append] at hk
      rcases hk with (rfl | hk) | hk
      · exact hc
      · exact hq k hk
      · exact ha k hk
    | direct g =>
      have ha := (args_iff_refs fn args).1 hs.2
      intro k hk
      simp only [instRefs, List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact hc
      · exact ha k hk
  | endFull => intro k hk; simp [instRefs] at hk

theorem inst_of_refs (fn : SymRef) {i : Cfg.Inst} (hr : ∀ k ∈ instRefs fn i, KeyGood p k)
    (hc : Bridge.CallTyped i) : InstGood p i := by
  cases i with
  | op i => exact bi_of_refs fn hr hc
  | alloc _ | free _ => trivial
  | dynAlloc _ n dims =>
    exact ⟨(esyms_iff_refs fn n).2 fun k hk => hr k (List.mem_cons_of_mem _ (List.mem_append_left _ hk)),
      fun e he => (esyms_iff_refs fn e).2 fun k hk =>
        hr k (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, hk⟩)))⟩
  | alloca _ n => exact (esyms_iff_refs fn n).2 hr
  | callMem _ f sig _ _ args =>
    cases f with
    | indirect q =>
      have hk : IndKey p.enums sig := hr (.call none sig) (by simp [instRefs])
      have hq := (esyms_iff_refs fn q).2 fun k hk => hr k (by
        simp only [instRefs, List.mem_cons, List.mem_append]; exact .inl (.inr hk))
      have ha := (args_iff_refs fn args).2 fun k hk => hr k (by
        simp only [instRefs, List.mem_cons, List.mem_append]; exact .inr hk)
      exact ⟨⟨hq, ha⟩, hk⟩
    | direct g =>
      have hk : CallKey p (C.usedSyms p) g sig := hr (.call (some g) sig) (by simp [instRefs])
      obtain ⟨s, ln, -, -, -, rfl, hl, hu, -⟩ := hk
      have ha := (args_iff_refs fn args).2 fun k hk => hr k (by simp only [instRefs]; exact List.mem_cons_of_mem _ hk)
      exact ⟨⟨.inl ⟨s, ln, rfl, hl, hu⟩, ha⟩, hr (.call (some _) sig) (by simp [instRefs])⟩
  | endFull => trivial

theorem refs_of_term (fn : SymRef) {ret : Option Sty} {t : Cfg.Term} (h : TermGood p ret t) :
    ∀ k ∈ termRefs fn t, KeyGood p k := by
  cases t with
  | jump e => exact (args_iff_refs fn e.args).1 h
  | branch c t f =>
    obtain ⟨hc, ht, hf⟩ := h
    simp only [termRefs, edgeRefs, List.mem_append, or_imp, forall_and]
    exact ⟨⟨(esyms_iff_refs fn c).1 hc, (args_iff_refs fn _).1 ht⟩, (args_iff_refs fn _).1 hf⟩
  | ret v first =>
    intro k hk
    cases v with
    | none =>
      simp only [termRefs, List.mem_map] at hk
      obtain ⟨_, -, rfl⟩ := hk; trivial
    | some v =>
      simp only [termRefs, List.mem_append, List.mem_map] at hk
      rcases hk with hk | ⟨_, -, rfl⟩
      · exact (esyms_iff_refs fn v.2).1 (h.1 v rfl) k hk
      · trivial
  | trap => intro k hk; exact nomatch hk

theorem term_of_refs {fn : Cfg.Func} {t : Cfg.Term} (hr : ∀ k ∈ termRefs fn.name t, KeyGood p k)
    (ht : Bridge.RetTyped fn t) : TermGood p fn.sig.ret t := by
  cases t with
  | jump e => exact (args_iff_refs fn.name e.args).2 hr
  | branch c t f =>
    simp only [termRefs, edgeRefs, List.mem_append, or_imp, forall_and] at hr
    exact ⟨(esyms_iff_refs fn.name c).2 hr.1.1, (args_iff_refs fn.name _).2 hr.1.2, (args_iff_refs fn.name _).2 hr.2⟩
  | ret v =>
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · subst he; exact (esyms_iff_refs fn.name e.2).2 fun k hk => hr k (List.mem_append_left _ hk)
    · subst he; exact ht
  | trap => trivial

/-- **The references of a function whose blocks are `BlockGood`.** -/
theorem refs_of_blockGood {fn : Cfg.Func} {ret : Option Sty} (h : ∀ lb ∈ fn.blocks, BlockGood p ret lb.2) :
    ∀ k ∈ funcRefs fn, KeyGood p k := by
  intro k hk
  simp only [funcRefs, List.mem_flatMap, List.mem_append] at hk
  obtain ⟨lb, hlb, (⟨i, hi, hk⟩ | hk)⟩ := hk
  · exact refs_of_inst fn.name ((h lb hlb).1 i hi) k hk
  · exact refs_of_term fn.name (h lb hlb).2 k hk

/-- **`BlockGood` from the references** and `ProgCommon`'s typing of the
calls and returns of a function's blocks. -/
theorem blockGood_of_refs {fn : Cfg.Func} (hr : ∀ k ∈ funcRefs fn, KeyGood p k) {lb : IR.Label × Cfg.Block}
    (hlb : lb ∈ fn.blocks) (hc : ∀ i ∈ lb.2.body, Bridge.CallTyped i) (ht : Bridge.RetTyped fn lb.2.term) :
    BlockGood p fn.sig.ret lb.2 := by
  have hr' : ∀ k ∈ lb.2.body.flatMap (instRefs fn.name) ++ termRefs fn.name lb.2.term, KeyGood p k :=
    fun k hk => hr k (List.mem_flatMap.2 ⟨lb, hlb, hk⟩)
  simp only [List.mem_append, List.mem_flatMap, or_imp, forall_and] at hr'
  exact ⟨fun i hi => inst_of_refs fn.name (fun k hk => hr'.1 k ⟨i, hi, hk⟩) (hc i hi), term_of_refs hr'.2 ht⟩

/-- **Every block of a unit is `BlockGood`** when every reference of the
unit is good (`KeyGood`, over `Opt.Refs`) and `ProgCommon` holds of it:
the facts emission's totality takes of the bodies, for any unit with
these facts, such as the units after the passes
(`Proof.Emit.post_good`, `Proof/Emit/TotalUnit.lean`). -/
theorem blocksGood_of_refs {g : Cfg.Unit} (hr : ∀ k, Refs g k → KeyGood p k) (hp : ProgCommon g) :
    ∀ fn ∈ g.funcs, ∀ lb ∈ fn.blocks, BlockGood p fn.sig.ret lb.2 := by
  intro fn hfn lb hlb
  obtain ⟨l, b⟩ := lb
  exact blockGood_of_refs (fun k hk => hr k ⟨fn, hfn, hk⟩) hlb (hp.calls fn hfn l b hlb) (hp.rets fn hfn l b hlb)

/-- **Every reference of the middle end's output is good**, for a lowered
unit (`middle_good`, `refs_of_blockGood`). -/
theorem refs_middle {q : Lc.Unit} (hq : Compile.lower p = .ok q) (hok : Lc.Ok q) :
    ∀ k, Refs (Compile.middle q) k → KeyGood p k := by
  rintro k ⟨fn, hfn, hk⟩
  rw [Compile.middle_eq] at hfn
  obtain ⟨fn, hfn', rfl⟩ := List.mem_map.1 hfn
  exact refs_of_blockGood (middle_good hq hok hfn') k hk

end

/-! ### Selection keeps what the lowered bodies satisfy -/

section
open LeanCFrontend LeanCFrontend.Ast Proof.Lower Compile.Lower
variable {p : Ast.Program} {opt : List Rules.Rule} {cb : Bool} {va : VaOffs}

theorem selInstr_good {i : IR.Instr} (h : BI p i) (k : Nat) : ∀ x ∈ (selInstr opt va i k).1, MGood p (C.usedSyms p) x := by
  cases i with
  | call dst f sig args =>
    cases f with
    | indirect pe =>
    obtain ⟨⟨hs, hk⟩, hok⟩ := h
    have he := selExpr_syms (G := SymGood p (C.usedSyms p)) opt pe k hs.1
    have hpre := mGood_of_syms (toReg_syms he.1 he.2)
    have hpre' := mGood_of_syms (selArgs_syms (G := SymGood p (C.usedSyms p)) opt args
      (toReg (selExpr opt pe k)).2.2 hs.2)
    rw [selInstr_indirect]
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact hpre x hx
      · exact hpre' x hx
    · rw [List.mem_singleton] at hx; subst hx
      simp only [IR.Instr.sigOk, Bool.and_eq_true, beq_iff_eq] at hok
      refine ⟨by simp [instrSyms], sig, hk, ?_, ?_, ?_, ?_⟩
      · rw [selArgs_w, ← hok.1, List.map_map]; rfl
      · cases sig.ret <;> rfl
      · rw [selArgs_flt, ← hok.1, List.map_map]; rfl
      · cases sig.ret <;> rfl
    | direct f =>
    obtain ⟨⟨hs, s, ln, d, fty, cargs, hf, hl, hu, hd, hc, hpr, hsig, har, hft⟩, hok⟩ := h
    subst hf
    have hpre := mGood_of_syms (selArgs_syms (G := SymGood p (C.usedSyms p)) opt args k hs.2)
    rw [selInstr_direct]
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hpre x hx
    · rw [List.mem_singleton] at hx; subst hx
      simp only [IR.Instr.sigOk, Bool.and_eq_true, beq_iff_eq] at hok
      refine ⟨by simpa [instrSyms] using hs.1, s, ln, d, fty, cargs, { sig with vaTys := [], va := false }, rfl, hl, hu, hd, hc, hpr,
        hsig, har, ?_, ?_,
        ?_, ?_, ?_⟩
      · rw [selArgs_w, ← hok.1, List.map_map]; rfl
      · cases sig.ret <;> rfl
      · rw [selArgs_flt, ← hok.1, List.map_map]; rfl
      · cases sig.ret <;> rfl
      · exact hft
  | _ =>
    exact mGood_of_syms (selInstr_syms opt va _ h.1.1 trivial k)

theorem selInst_good {i : Cfg.Inst} (h : InstGood p i) (k : Nat) :
    ∀ x ∈ (selInst opt va i k).1, MGood p (C.usedSyms p) x := by
  cases i with
  | op i => exact selInstr_good h k
  | alloc _ | free _ | dynAlloc _ _ _ | alloca _ _ | callMem _ _ _ _ _ _ | endFull => intro x hx; exact nomatch hx

/-- An edge without arguments: no code. -/
theorem selEdge_nil (T : Rules.ETiler) {e : Cfg.Edge} (h : e.args = []) (k : Nat) : (selEdge T e k).1 = [] := by
  simp [selEdge, h, selArgs]

theorem selEdge_fst (T : Rules.ETiler) (e : Cfg.Edge) (k : Nat) : (selEdge T e k).1 = (selArgs T e.args k).1 := by
  unfold selEdge; split; rename_i h; rw [h]

theorem selTerm_good {ret : Option Sty} {t : Cfg.Term} (h : TermGood p ret t) (k : Nat) :
    (∀ x ∈ (selTerm opt cb t k).1, MGood p (C.usedSyms p) x) ∧
      (∀ g ∈ termSyms (selTerm opt cb t k).2, SymGood p (C.usedSyms p) g) ∧
      (∀ w r, (selTerm opt cb t k).2 = .ret (some (w, r)) → ret.map (fun t => (Mx.width t).n) = some w.n) := by
  cases t with
  | jump e =>
    rw [selTerm_jump]
    refine ⟨?_, by simp [termSyms], by simp⟩
    rw [selEdge_fst]; exact mGood_of_syms (selArgs_syms opt _ _ h)
  | branch c t f =>
    obtain ⟨hc, ht, hf⟩ := h
    rcases selTerm_branch_cases opt cb c t f k with hb | ⟨w', s', op, a, b, -, hcc, hb⟩
    · have he := selExpr_syms (G := SymGood p (C.usedSyms p)) opt c k hc
      rw [selTerm_branch _ _ _ _ _ _ hb]
      refine ⟨?_, by simp [termSyms, opndSyms], by simp⟩
      rw [selEdge_fst, selEdge_fst]
      exact mGood_of_syms (((toReg_syms he.1 he.2).append (selArgs_syms opt _ _ ht)).append (selArgs_syms opt _ _ hf))
    · obtain ⟨rfl, rfl, rfl⟩ := condCmp_some hcc
      obtain ⟨ha, hb'⟩ : Proof.Lower.ESyms (SymGood p (C.usedSyms p)) a ∧
          Proof.Lower.ESyms (SymGood p (C.usedSyms p)) b := hc
      have hea := selExpr_syms (G := SymGood p (C.usedSyms p)) opt a k ha
      have heb := selExpr_syms (G := SymGood p (C.usedSyms p)) opt b (toReg (ET opt _ a k)).2.2 hb'
      rw [hb]
      simp only [cmpBranchK]
      refine ⟨?_, ?_, by simp⟩
      · rw [selEdge_fst, selEdge_fst]
        exact mGood_of_syms ((((toReg_syms hea.1 hea.2).append heb.1).append (selArgs_syms opt _ _ ht)).append
          (selArgs_syms opt _ _ hf))
      · have := heb.2
        revert this
        cases (selExpr opt b (toReg (ET opt _ a k)).2.2).2.1 <;> simp [termSyms, opndSyms, OpNoMem]
  | ret v =>
    cases v with
    | none => rw [selTerm_retNone]; exact ⟨by simp, by simp [termSyms], by simp⟩
    | some v =>
      obtain ⟨t, e⟩ := v
      have he := selExpr_syms (G := SymGood p (C.usedSyms p)) opt e k (h.1 _ rfl)
      rw [selTerm_ret]
      refine ⟨mGood_of_syms (toReg_syms he.1 he.2), by simp [termSyms], ?_⟩
      intro w r hr
      simp only [Mx.Term.ret.injEq, Option.some.injEq, Prod.mk.injEq] at hr
      rw [← h.2 _ rfl, ← hr.1]; rfl
  | trap => rw [selTerm_trap]; exact ⟨by simp, by simp [termSyms], by simp⟩

end

/-! ### The selected unit -/

section
open LeanCFrontend LeanCFrontend.Ast Proof.Lower Compile.Lower
variable {p : Ast.Program} {q : Lc.Unit} {opt : List Rules.Rule} {cb : Bool} {va : VaOffs}

theorem entryBlock_good (f : Cfg.Func) : ∀ x ∈ (entryBlock f).body, MGood p (C.usedSyms p) x := by
  intro x hx
  simp only [entryBlock, zeroTemps, resMov, paramStores, List.mem_append, List.mem_map] at hx
  rcases hx with (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩
  · exact ⟨by simp [instrSyms, opndSyms], trivial⟩
  · exact ⟨by simp [instrSyms, opndSyms], trivial⟩
  · exact ⟨by simp [instrSyms, opndSyms, addrSyms], trivial⟩

theorem selBody_good : ∀ {is : List Cfg.Inst}, (∀ i ∈ is, InstGood p i) → ∀ k,
    ∀ x ∈ (selBody opt va is k).1, MGood p (C.usedSyms p) x
  | [], _, k => by simp [selBody_nil]
  | i :: is, h, k => by
    rw [selBody_cons]
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact selInst_good (h i List.mem_cons_self) k x hx
    · exact selBody_good (fun j hj => h j (List.mem_cons_of_mem _ hj)) _ x hx

theorem selBlock_good {ret : Option Sty} {b : Cfg.Block} (h : BlockGood p ret b) (k : Nat) :
    (∀ x ∈ (selBlock opt cb va b k).1.body, MGood p (C.usedSyms p) x) ∧
      (∀ g ∈ termSyms (selBlock opt cb va b k).1.term, SymGood p (C.usedSyms p) g) ∧
      (∀ w r, (selBlock opt cb va b k).1.term = .ret (some (w, r)) → ret.map (fun t => (Mx.width t).n) = some w.n) := by
  obtain ⟨hi, ht⟩ := h
  have := selTerm_good (opt := opt) (cb := cb) ht (selBody opt va b.body k).2
  refine ⟨?_, this.2.1, this.2.2⟩
  rw [selBlock_body]
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact selBody_good hi k x hx
  · exact this.1 x hx

/-- **The blocks of the selected unit of a unit whose blocks are
`BlockGood`** (such as the middle end's output of a lowered unit, after
the passes: `Proof.Emit.post_good`, `Proof/Emit/TotalUnit.lean`): their instructions are `MGood`, their
terminators name the unit's symbols, and return values of their
function's result width, for any optional rules `opt`. -/
theorem select_good {g : Cfg.Unit} (hg : ∀ fn ∈ g.funcs, ∀ lb ∈ fn.blocks, BlockGood p fn.sig.ret lb.2)
    {f : Mx.Func} (hf : f ∈ (Backend.X64.selectWith opt cb g).funcs) :
    ∀ lb ∈ f.blocks, (∀ x ∈ lb.2.body, MGood p (C.usedSyms p) x) ∧
      (∀ g ∈ termSyms lb.2.term, SymGood p (C.usedSyms p) g) ∧ Backend.X64.retWidthOk f lb.2.term = true := by
  simp only [Backend.X64.selectWith, List.mem_map] at hf
  obtain ⟨fn, hfn, rfl⟩ := hf
  have hb := hg fn hfn
  intro lb hlb
  simp only [selFunc, List.mem_cons] at hlb
  rcases hlb with rfl | hlb
  · exact ⟨entryBlock_good _, by simp [entryBlock, termSyms], by simp [entryBlock, Backend.X64.retWidthOk]⟩
  · obtain ⟨l, mb⟩ := lb
    obtain ⟨b, k, hlb', rfl⟩ := mem_selBlocks opt cb fn.va hlb
    have := selBlock_good (opt := opt) (cb := cb) (va := fn.va) (hb _ hlb') k
    refine ⟨this.1, this.2.1, ?_⟩
    cases hterm : (selBlock opt cb fn.va b k).1.term with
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
    (hp : ∀ f ∈ m.funcs, regsFit f.pflt = true) (hv : ∀ f ∈ m.funcs, vaFixedOk f = true)
    (hr : ∀ f ∈ m.funcs, ∀ lb ∈ f.blocks, (∀ i ∈ lb.2.body, callResolved m i = true) ∧ retWidthOk f lb.2.term = true)
    (hd : secs.all (fun s => s.dirs.all dirPlaceable) = true)
    (ha : ∀ f ∈ m.funcs, ∀ lb ∈ f.blocks, ∀ i ∈ lb.2.body, callArgsOk i = true)
    (hdc : ∀ d ∈ m.decls, regsFit (d.sig.params.map Sty.isFlt) = true)
    (hg : ∀ g ∈ m.globals, globalAlignOk g = true)
    (hc : ∀ f ∈ m.funcs, ∀ lb ∈ f.blocks, ∀ i ∈ lb.2.body, callDeclared m i = true)
    (hro : ∀ f ∈ m.funcs, releaseOk f = true) :
    unitChecks m secs = true := by
  simp only [unitChecks, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨⟨fun f hf => ⟨⟨hp f hf, hv f hf⟩, fun lb hlb => ⟨fun i hi => (hr f hf lb hlb).1 i hi, (hr f hf lb hlb).2⟩⟩,
    by simpa [List.all_eq_true] using hd⟩, ha⟩, hdc⟩, hg⟩, hc⟩, hro⟩

end VerifiedCC.Proof.Emit
