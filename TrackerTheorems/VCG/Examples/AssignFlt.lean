/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AssignFlt
import TrackerTheorems.NautyCanonIO.Program

/-!
# nauty.c:469, `stats->grpsize1 = 1.0;` (`reach_vcg_asgFltConstAt`)

* `stmt469_eq`: the statement in the frontend's tree of nauty.c
  (`TrackerTheorems.NautyCanonIO.nauty`, function 355, `nauty`; its
  body's statement 65) is `asg469 ..`. The tree is compared in full: the
  global `stats` of pointer type read and dereferenced, its member 0, of
  type `double`, assigned the constant of bits `0x3ff0000000000000`
  (`1.0`). Only the source positions and the types and composite of
  `stats` and `*stats` are left free.
* `grpsize1`: the rule on that statement, over a frame of either mode.
  The left operand's location (`locVal`), its `volFree` and its slot are
  hypotheses here. Discharging `locVal` and `volFree` from the frame is
  left to the shared `stats->f` lemma (a follow-up).
* `grpsize1_cell`: on a live block, the cell then holds `0x3ff0000000000000`
  as one 8-byte unsigned cell (`CellsAt … 8 false [bits]`, the form the
  downstream nauty proofs' `DoubleAt` in their `Spec/Mem.lean` is stated
  in; it is not defined here).
* `fltBytes_one`, `fltBytes_negOne32`: the bytes written, as literal
  lists, for `1.0` as a double and `-1.0` as a float.
-/

namespace VerifiedCC.Logic.VCG.Examples.AssignFltEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- `double`. -/
abbrev tD : QualType := .mk (.float .double) {} none

/-- `stats->grpsize1`, `stats` of type `tP` pointing at a `tS` of composite `c`. -/
abbrev grpLv (tP tS : QualType) (c : CompositeId) (l₁ l₂ l₃ : SrcPos) : Ast.Expr :=
  .mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var (.global "stats" none)) tP .lvalue l₁) false false [])
    tP .rvalue l₂) false) tS .lvalue l₃) c 0) tD .lvalue l₃

/-- `1.0`. -/
abbrev one (l : SrcPos) : Ast.Expr := .mk (.floatConst (.binary64 0x3ff0000000000000#64)) tD .rvalue l

/-- `stats->grpsize1 = 1.0`. -/
abbrev asg469 (tP tS : QualType) (c : CompositeId) (l₁ l₂ l₃ l₄ l₅ : SrcPos) : Ast.Expr :=
  .mk (.assign (grpLv tP tS c l₁ l₂ l₃) (one l₄)) tD .rvalue l₅

/-- `nauty`'s statement 65 in the frontend's tree of nauty.c (module
documentation). -/
def stmt469 : Option Stmt :=
  match TrackerTheorems.NautyCanonIO.nauty.functions[355]? with
  | some d => if d.symbol = "nauty" then
      match d.body with
      | some b => match b.body with
        | .block _ ss => ss[65]?
        | _ => none
      | none => none
    else none
  | none => none

set_option maxRecDepth 200000 in
/-- **The frontend's nauty.c:469 is `asg469 ..`.** -/
theorem stmt469_eq : ∃ (tP tS : QualType) (c : CompositeId) (l₁ l₂ l₃ l₄ l₅ : SrcPos),
    stmt469 = some (.expr (asg469 tP tS c l₁ l₂ l₃ l₄ l₅)) :=
  ⟨_, _, _, _, _, _, _, _, rfl⟩

theorem access_tD {L : Linked} (hT : L.target = .x86_64_linux) (es : Array EnumInfo) :
    accessOf L.target es tD = some (.flt .f64, 8) := by rw [hT]; rfl

/-- The premises of the rule at nauty.c:469: the location, `volFree` and
the slot are the caller's; the rest is the statement's, on the x86-64
Linux target (`hT`), whose `double` is accessed as `(.flt .f64, 8)`. -/
theorem asgLF469 {L : Linked} {A : Act} {M : Mem} (hT : L.target = .x86_64_linux) {tP tS : QualType}
    {c : CompositeId} {l₁ l₂ l₃ l₄ : SrcPos} {b off : Nat}
    (hl : locVal ⟨L, A⟩ M (grpLv tP tS c l₁ l₂ l₃) = some (.blk b off .whole))
    (hv : volFree ⟨L, A⟩ (grpLv tP tS c l₁ l₂ l₃) = true) (hs : SlotAt M b off 8 8) :
    AsgLF ⟨L, A⟩ M (grpLv tP tS c l₁ l₂ l₃) (one l₄) b off .f64 8 (.f64 0x3ff0000000000000#64) :=
  ⟨hl, hv, ⟨⟨_, rfl⟩, rfl⟩, access_tD hT _, hs, ⟨_, _, _, _, _, rfl, rfl, by rw [hT]; rfl, rfl⟩⟩

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {tP tS : QualType} {c : CompositeId} {l₁ l₂ l₃ l₄ l₅ : SrcPos} {b off : Nat}

/-- **`stats->grpsize1 = 1.0;`** over a frame of either mode, into a block
that no frame slot but an object tracks: the frame holds after the write,
the bound of `K` is kept, and the cell reads back as `0x3ff0000000000000`. -/
theorem grpsize1 (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (hl : locVal ⟨L, A⟩ M (grpLv tP tS c l₁ l₂ l₃) = some (.blk b off .whole))
    (hv : volFree ⟨L, A⟩ (grpLv tP tS c l₁ l₂ l₃) = true) (hs : SlotAt M b off 8 8)
    (hobj : ∀ s ∈ flat S, s.b = b → ∃ n al, s.lay = .obj n al) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (asg469 tP tS c l₁ l₂ l₃ l₄ l₅)) k A stk M, log))
    (h : ∀ M', FrB heap L (VerifiedCC.Logic.setMem m₀ b off (fltBytes .f64 (.f64 0x3ff0000000000000#64))) A S M' →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off
        (fltBytes .f64 (.f64 0x3ff0000000000000#64))).next) →
      cellValAt M' b off 8 false 8 = some 0x3ff0000000000000 → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (asg469 tP tS c l₁ l₂ l₃ l₄ l₅)) k A stk M, log) :=
  reach_vcg_asgFltConstAt hIK hF (asgLF469 hT hl hv hs) hobj hKb hK hI
    fun hF' hK' hc hI' => h _ hF' hK' (by simpa [fltBits, FFmt.bytes] using hc) hI'

/-- On a live block, the cell holds `1.0`'s bits as one 8-byte unsigned
cell (`CellsAt … 8 false [bits]`, the form of the downstream nauty
proofs' `DoubleAt`). -/
theorem grpsize1_cell (hT : L.target = .x86_64_linux)
    (hl : locVal ⟨L, A⟩ M (grpLv tP tS c l₁ l₂ l₃) = some (.blk b off .whole))
    (hv : volFree ⟨L, A⟩ (grpLv tP tS c l₁ l₂ l₃) = true) (hs : SlotAt M b off 8 8) (hla : LiveAt M b (off + 8) 8) :
    CellsAt (VerifiedCC.Logic.setMem M b off (fltBytes .f64 (.f64 0x3ff0000000000000#64))) b off 8 false
      [0x3ff0000000000000] :=
  CellsAt.fltBytes64 (asgLF469 (l₄ := l₁) hT hl hv hs) hla

/-- `1.0`'s bytes as a double, little-endian: `00 00 00 00 00 00 f0 3f`. -/
theorem fltBytes_one : fltBytes .f64 (.f64 0x3ff0000000000000#64) =
    [.int 0x00#8, .int 0x00#8, .int 0x00#8, .int 0x00#8,
      .int 0x00#8, .int 0x00#8, .int 0xf0#8, .int 0x3f#8] := by decide

/-- `-1.0`'s bytes as a float, sign bit set, little-endian: `00 00 80 bf`. -/
theorem fltBytes_negOne32 : fltBytes .f32 (.f32 0xbf800000#32) =
    [.int 0x00#8, .int 0x00#8, .int 0x80#8, .int 0xbf#8] := by decide

end

end VerifiedCC.Logic.VCG.Examples.AssignFltEx
