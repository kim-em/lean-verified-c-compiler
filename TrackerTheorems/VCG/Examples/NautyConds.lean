/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.NautyCanon.Program
import TrackerTheorems.NautyCanonIO.Program
import TrackerTheorems.VCG.LeafFrag
import TrackerTheorems.VCG.Examples.AsgCmp
import TrackerTheorems.VCG.Examples.RdAsgCmp
import TrackerTheorems.VCG.Tactic

/-!
# The PR3d fixtures at the recorded nauty conditions

The trees of `Examples/AsgCmp.lean` and `Examples/RdAsgCmp.lean` have the
operator shapes of the frontend's for nauty's tests (lean-cc's AST
record), positions (and, at naugraph.c:422, the assignment's right
operand `workset0 & g[lab[i]]`) abstracted. Here the complete conditions are pinned: the record is the checked-in program (`TrackerTheorems/NautyCanon/Program.lean`):
`condsAt P f n` is the list of the conditions of the `if` statements of
`f`'s body in `P` whose condition is at line `n`, and each recorded test
below is, by `rfl`, exactly one such condition, the tree the rule takes
with the recorded positions and types:

* naugraph.c:269 and :280 (`refine`): `if ((x = ((*set1++) & (*set2++))) != 0)`,
  `reach_vcg_iteRdAsgCmp`'s (`RdAsgCmpEx.cond`);
* naugraph.c:422 (`refine1`): `if ((x = workset0 & g[lab[i]]) != 0)`,
  `reach_vcg_iteAsg`'s;
* nautil.c:284 (`orbjoin`): `if ((orbits[i] = orbits[orbits[i]]) == i)`,
  `reach_vcg_iteAsgLt`'s.

Then each rule is applied to the recorded statement.
-/

namespace VerifiedCC.Logic.VCG.Examples.NautyConds

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run

mutual
/-- The `if` statements of `s` whose condition is at line `n` (of any
source file: the expected trees pin the file, column and offset), with
their arms. Only the statement forms on the paths to the tests here are
entered: not a `vlaExit`'s body, nor a statement expression inside an
expression, so this is no general enumeration of a function's `if`s. -/
def itesS (n : Nat) : Stmt → List (Ast.Expr × Stmt × Stmt)
  | .block _ ⟨ss⟩ => itesL n ss
  | .ite c t e => (if c.loc.line == n then [(c, t, e)] else []) ++ itesS n t ++ itesS n e
  | .while _ b => itesS n b
  | .doWhile b _ => itesS n b
  | .for _ _ b _ => itesS n b
  | .label _ s => itesS n s
  | .case _ _ s => itesS n s
  | .default s => itesS n s
  | .switch _ s => itesS n s
  | _ => []
/-- `itesS` over a statement list. -/
def itesL (n : Nat) : List Stmt → List (Ast.Expr × Stmt × Stmt)
  | [] => []
  | s :: ss => itesS n s ++ itesL n ss
end

/-- The `if` statements of `f`'s body in `P` whose condition is at line `n`. -/
def itesAt (P : Program) (f : String) (n : Nat) : List (Ast.Expr × Stmt × Stmt) :=
  match defBody? P f with
  | some b => itesS n b.body
  | none => []

/-- Their conditions. -/
def condsAt (P : Program) (f : String) (n : Nat) : List Ast.Expr := (itesAt P f n).map (·.1)

theorem cond_of_mem {P : Program} {f : String} {n : Nat} {c : Ast.Expr} {tS eS : Stmt} {c₀ : Ast.Expr}
    (h : condsAt P f n = [c₀]) (hm : (c, tS, eS) ∈ itesAt P f n) : c = c₀ := by
  have : c ∈ condsAt P f n := List.mem_map.mpr ⟨_, hm, rfl⟩
  rw [h] at this; simpa using this

/-- A position in naugraph.c. -/
abbrev ng (l c o : Nat) : SrcPos := { file := "cache/nauty/unpacked/nauty2_9_3/naugraph.c", line := l, col := c, offset := o }
/-- A position in nautil.c. -/
abbrev nu (l c o : Nat) : SrcPos := { file := "cache/nauty/unpacked/nauty2_9_3/nautil.c", line := l, col := c, offset := o }

/-! ### naugraph.c:269 and :280 -/

open RdAsgCmpEx in
/-- `set *`. -/
abbrev tSetP : QualType := .mk (.pointer tSet) {} none
/-- `setword`. -/
abbrev tSW : QualType := .mk (.int .ulong) {} (some "setword")

open RdAsgCmpEx in
/-- naugraph.c:269's positions. -/
abbrev l269 : Pos := ⟨ng 269 55 6294, ng 269 28 6267, ng 269 26 6265, ng 269 41 6280,
  ⟨ng 269 33 6272, ng 269 37 6276, ng 269 32 6271, ng 269 32 6271⟩,
  ⟨ng 269 45 6284, ng 269 49 6288, ng 269 44 6283, ng 269 44 6283⟩, ng 269 58 6297, ng 269 58 6297⟩

open RdAsgCmpEx in
/-- naugraph.c:280's positions. -/
abbrev l280 : Pos := ⟨ng 280 59 6916, ng 280 32 6889, ng 280 30 6887, ng 280 45 6902,
  ⟨ng 280 37 6894, ng 280 41 6898, ng 280 36 6893, ng 280 36 6893⟩,
  ⟨ng 280 49 6906, ng 280 53 6910, ng 280 48 6905, ng 280 48 6905⟩, ng 280 62 6919, ng 280 62 6919⟩

theorem conds269 : condsAt TrackerTheorems.NautyCanon.naugraph "refine" 269 = [RdAsgCmpEx.cond tSetP tSW l269] := by rfl
theorem conds280 : condsAt TrackerTheorems.NautyCanon.naugraph "refine" 280 = [RdAsgCmpEx.cond tSetP tSW l280] := by rfl

/-! ### naugraph.c:422 and nautil.c:284 -/

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `unsigned long`. -/
abbrev tUL : QualType := .mk (.int .ulong) {} none
/-- `set` (`unsigned long`). -/
abbrev tSt : QualType := .mk (.int .ulong) {} (some "set")
/-- `graph` (`unsigned long`). -/
abbrev tG : QualType := .mk (.int .ulong) {} (some "graph")
/-- `graph *`. -/
abbrev tGP : QualType := .mk (.pointer tG) {} none
/-- `int *`. -/
abbrev tIP : QualType := .mk (.pointer tI) {} none

/-- The value of the local `x` of type `t`, its two nodes at `l`. -/
abbrev rd (x : String) (t : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l) false false []) t .rvalue l

/-- `p[i]` as an lvalue, of element type `te` and size `sz`, `p` of type `tp`, its nodes at `l`. -/
abbrev eltL (tp te : QualType) (p i : Ast.Expr) (sz : Nat) (l : SrcPos) : Ast.Expr :=
  .mk (.deref (.mk (.ptrAdd p i sz false) tp .rvalue l) true) te .lvalue l

/-- `p[i]`'s value. -/
abbrev elt (tp te : QualType) (p i : Ast.Expr) (sz : Nat) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (eltL tp te p i sz l) false false []) te .rvalue l

/-- naugraph.c:422's `workset0 & g[lab[i]]`. -/
abbrev rhs422 : Ast.Expr :=
  .mk (.arith .bitAnd (.unsigned 64) (rd "workset0" tSt (ng 422 26 12062))
    (elt tGP tG (rd "g" tGP (ng 422 37 12073))
      (elt tIP tI (rd "lab" tIP (ng 422 39 12075)) (rd "i" tI (ng 422 43 12079)) 4 (ng 422 42 12078)) 8
      (ng 422 38 12074)) false) tUL .rvalue (ng 422 35 12071)

/-- naugraph.c:422's `0`, converted. -/
abbrev zero422 : Ast.Expr :=
  .mk (.conv .usualArith (.mk (.intConst 0) tI .rvalue (ng 422 51 12087)) false false []) tUL .rvalue (ng 422 51 12087)

/-- naugraph.c:422's `(x = workset0 & g[lab[i]]) != 0`. -/
abbrev cond422 : Ast.Expr :=
  .mk (.cmp .ne (.unsigned 64) (.mk (.assign (.mk (.var (.local "x")) tSW .lvalue (ng 422 22 12058)) rhs422)
    tUL .rvalue (ng 422 24 12060)) zero422 false) tI .rvalue (ng 422 48 12084)

theorem conds422 : condsAt TrackerTheorems.NautyCanon.naugraph "refine1" 422 = [cond422] := by rfl

/-- nautil.c:284's `orbits[i]`, the lvalue stored to. -/
abbrev lhs284 : Ast.Expr :=
  eltL tIP tI (rd "orbits" tIP (nu 284 14 4034)) (rd "i" tI (nu 284 21 4041)) 4 (nu 284 20 4040)

/-- nautil.c:284's `orbits[orbits[i]]`. -/
abbrev rhs284 : Ast.Expr :=
  elt tIP tI (rd "orbits" tIP (nu 284 26 4046))
    (elt tIP tI (rd "orbits" tIP (nu 284 33 4053)) (rd "i" tI (nu 284 40 4060)) 4 (nu 284 39 4059)) 4 (nu 284 32 4052)

/-- nautil.c:284's `(orbits[i] = orbits[orbits[i]]) == i`. -/
abbrev cond284 : Ast.Expr :=
  .mk (.cmp .eq (.signed 32) (.mk (.assign lhs284 rhs284) tI .rvalue (nu 284 24 4044)) (rd "i" tI (nu 284 48 4068))
    false) tI .rvalue (nu 284 45 4065)

theorem conds284 : condsAt TrackerTheorems.NautyCanon.nautil "orbjoin" 284 = [cond284] := by rfl

/-! ### Reads that avoid a block -/

section
variable {L : Linked} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- A read of a local whose slot is not in block `bx` avoids `bx`. -/
theorem la_rd (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) {bx : BlockId}
    (hne : s.b ≠ bx) {t : QualType} {l : SrcPos} : LoadsAvoid ⟨L, A⟩ M bx (rd x t l) := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  refine loadsAvoid_of (allSub_conv ?_ (allSub_var (la_other fun _ _ _ _ _ _ _ h => by cases h)))
  intro s' cst fe rp ty cat loc he p hp
  cases he
  rw [locVal_var (X := ⟨L, A⟩) (m := M) (r := .local s.x) hok.loc] at hp
  cases hp
  exact hne

/-- A read of a local whose slot is not in block `b` agrees across a write to `b`. -/
theorem va_rd (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) {b : BlockId}
    (hne : s.b ≠ b) {off : Nat} {bs : List AByte} {t : QualType} {l : SrcPos} :
    ∀ e₀, Sub e₀ (rd x t l) → ValsAgree ⟨L, A⟩ (VerifiedCC.Logic.setMem M b off bs) M e₀ := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  exact allSub_conv (va_rdVar (r := .local s.x) hok.loc (setMem_blocks_ne hne)) (allSub_var va_var)

/-- `0`, converted, reads nothing. -/
theorem la_zero {bx : BlockId} {tc t : QualType} {l l' : SrcPos} :
    LoadsAvoid ⟨L, A⟩ M bx (.mk (.conv .usualArith (.mk (.intConst 0) tc .rvalue l) false false []) t .rvalue l') :=
  loadsAvoid_of (allSub_conv (la_other fun _ _ _ _ _ _ _ h => by cases h)
    (allSub_const (la_other fun _ _ _ _ _ _ _ h => by cases h)))

/-- `0`, converted, agrees across any write. -/
theorem va_zero {M' : Mem} {tc t : QualType} {l l' : SrcPos} :
    ∀ e₀, Sub e₀ (.mk (.conv .usualArith (.mk (.intConst 0) tc .rvalue l) false false []) t .rvalue l') →
      ValsAgree ⟨L, A⟩ M' M e₀ :=
  allSub_conv (by simp [ValsAgree, pureVal, ptrVal, locVal, intConvKind]) (allSub_const va_const)
end

/-! ### naugraph.c:422 at concrete cells -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {sx sw sg sl si : Slot} {bg bl : BlockId}

/-- **`refine1`'s test at naugraph.c:422, the word nonzero**: `workset0 =
0b101`, `i = 1`, `lab = {0, 2, 0}`, row `g[2] = 0b100` (`g` one word per
row, `m = 1`): `x = 0b100`, and the `then` branch is taken. The recorded
statement is any `if` the program has at that line (`conds422`). -/
theorem reach422_ne (hIK : IKeep I K) (hT : L.target = .x86_64_linux) (hF : Fr L m₀ A S M)
    (hlx : look S "x" = some sx) (hlayx : sx.lay = .int 8 false 8)
    (hlw : look S "workset0" = some sw) (hlayw : sw.lay = .int 8 false 8) (hvw : sw.v = .int 5)
    (hlg : look S "g" = some sg) (hlayg : sg.lay = .ptr) (hvg : sg.v = .ptr (.blk bg 0 .whole))
    (hll : look S "lab" = some sl) (hlayl : sl.lay = .ptr) (hvl : sl.v = .ptr (.blk bl 0 .whole))
    (hli : look S "i" = some si) (hlayi : si.lay = .int 4 true 4) (hvi : si.v = .int 1)
    (hlox : LayOK L A tSW (.int 8 false 8)) (hlow : LayOK L A tSt (.int 8 false 8)) (hlog : LayOK L A tGP .ptr)
    (hlol : LayOK L A tIP .ptr) (hloi : LayOK L A tI (.int 4 true 4))
    (hG : IntsAt M bg 0 8 false 3 (fun j => if j = 2 then 4 else 1))
    (hL : IntsAt M bl 0 4 true 3 (fun j => if j = 1 then 2 else 0))
    (hK : ∀ b, K b → b < m₀.next) {c : Ast.Expr} {tS eS : Stmt}
    (hc : (c, tS, eS) ∈ itesAt TrackerTheorems.NautyCanon.naugraph "refine1" 422)
    (hI : I (.stmt (.ite c tS eS) k A stk M, log))
    (h : ∀ M', Fr L m₀ A (upd S "x" (.int 4)) M' → I (.stmt tS k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt tS k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite c tS eS) k A stk M, log) := by
  obtain rfl := cond_of_mem conds422 hc
  have hv : pureVal ⟨L, A⟩ M rhs422 = some 4 := by c_val
  have e : (if cmpRes .ne 4 0 ≠ 0 then tS else eS) = tS := by simp [cmpRes, cmpNum]
  exact reach_vcg_iteAsg (y := 0) hIK hF hlx hlayx hlox hv (by decide) (by c_val) va_zero la_zero rfl hK hI
    fun M' hF' hI' => by rw [e] at hI' ⊢; exact h M' hF' hI'

/-- **The word zero**: `workset0 = 0b001` against the same row: `x = 0`,
and the `else` branch is taken. -/
theorem reach422_eq (hIK : IKeep I K) (hT : L.target = .x86_64_linux) (hF : Fr L m₀ A S M)
    (hlx : look S "x" = some sx) (hlayx : sx.lay = .int 8 false 8)
    (hlw : look S "workset0" = some sw) (hlayw : sw.lay = .int 8 false 8) (hvw : sw.v = .int 1)
    (hlg : look S "g" = some sg) (hlayg : sg.lay = .ptr) (hvg : sg.v = .ptr (.blk bg 0 .whole))
    (hll : look S "lab" = some sl) (hlayl : sl.lay = .ptr) (hvl : sl.v = .ptr (.blk bl 0 .whole))
    (hli : look S "i" = some si) (hlayi : si.lay = .int 4 true 4) (hvi : si.v = .int 1)
    (hlox : LayOK L A tSW (.int 8 false 8)) (hlow : LayOK L A tSt (.int 8 false 8)) (hlog : LayOK L A tGP .ptr)
    (hlol : LayOK L A tIP .ptr) (hloi : LayOK L A tI (.int 4 true 4))
    (hG : IntsAt M bg 0 8 false 3 (fun j => if j = 2 then 4 else 1))
    (hL : IntsAt M bl 0 4 true 3 (fun j => if j = 1 then 2 else 0))
    (hK : ∀ b, K b → b < m₀.next) {c : Ast.Expr} {tS eS : Stmt}
    (hc : (c, tS, eS) ∈ itesAt TrackerTheorems.NautyCanon.naugraph "refine1" 422)
    (hI : I (.stmt (.ite c tS eS) k A stk M, log))
    (h : ∀ M', Fr L m₀ A (upd S "x" (.int 0)) M' → I (.stmt eS k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt eS k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite c tS eS) k A stk M, log) := by
  obtain rfl := cond_of_mem conds422 hc
  have hv : pureVal ⟨L, A⟩ M rhs422 = some 0 := by c_val
  have e : (if cmpRes .ne 0 0 ≠ 0 then tS else eS) = eS := by simp [cmpRes, cmpNum]
  exact reach_vcg_iteAsg (y := 0) hIK hF hlx hlayx hlox hv (by decide) (by c_val) va_zero la_zero rfl hK hI
    fun M' hF' hI' => by rw [e] at hI' ⊢; exact h M' hF' hI'
end

/-! ### nautil.c:284 at a concrete caller array -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {so si : Slot} {bo : BlockId}

/-- **`orbjoin`'s test at nautil.c:284**, `orbits = {2, 0, 1}` (the
caller's array, below the entry `next`) and `i = 2`: `orbits[2] =
orbits[orbits[2]] = orbits[1] = 0` is stored at byte 8, and `0 == 2` is
false, so the `else` branch is taken (`orbits[0] = 2`: an inner index
read as 0 would store 2 and take the `then` branch), from the memory with
the store; the
continuation is given the protected blocks' bound in the memory after
the store (`next` unchanged). -/
theorem reach284 (hIK : IKeep I K) (hF : Fr L m₀ A S M)
    (hlo : look S "orbits" = some so) (hlayo : so.lay = .ptr) (hvo : so.v = .ptr (.blk bo 0 .whole))
    (hli : look S "i" = some si) (hlayi : si.lay = .int 4 true 4) (hvi : si.v = .int 2)
    (hloo : LayOK L A tIP .ptr) (hloi : LayOK L A tI (.int 4 true 4))
    (hO : IntsAt M bo 0 4 true 3 (fun j => if j = 2 then 1 else if j = 0 then 2 else 0)) (hs : SlotAt M bo 8 4 4)
    (hvf : volFree ⟨L, A⟩ lhs284 = true) (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4))
    (hb : bo < m₀.next) (hsh : ∀ blk, M.blocks bo = some blk → blk.shared = false) (hKb : ¬ K bo)
    (hK : ∀ b, K b → b < m₀.next) {c : Ast.Expr} {tS eS : Stmt}
    (hc : (c, tS, eS) ∈ itesAt TrackerTheorems.NautyCanon.nautil "orbjoin" 284)
    (hI : I (.stmt (.ite c tS eS) k A stk M, log))
    (h : ∀ M', Fr L (VerifiedCC.Logic.setMem m₀ bo 8 ((bytesOfInt 4 0).map VerifiedCC.C.AByte.int)) A S M' →
      (∀ b', K b' → b' < m₀.next) → I (.stmt eS k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt eS k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite c tS eS) k A stk M, log) := by
  obtain rfl := cond_of_mem conds284 hc
  have hv : pureVal ⟨L, A⟩ M rhs284 = some 0 := by c_val
  have hi : pureVal ⟨L, A⟩ M (rd "i" tI (nu 284 21 4041)) = some 2 := by c_val
  have hp := hF.ptrVal hlo hlayo hvo hloo (l₁ := nu 284 14 4034) (l₂ := nu 284 14 4034) (f₁ := false) (f₂ := false)
    (rp := []) (c := .rvalue) (t' := tIP)
  obtain ⟨-, ⟨blk, hbk, hal, hobj, hsz⟩, -⟩ := hO
  have hl : locVal ⟨L, A⟩ M lhs284 = some (.blk bo 8 .whole) := by
    rw [locVal_deref]
    exact ptrVal_ptrAdd (sz := 4) hp hi hbk hal hobj (by omega) (by decide) (by push_cast; exact_mod_cast (show 8 ≤ blk.size by omega))
  have hne : si.b ≠ bo := by have := hF.slot_ge (lookL_mem hli).1; bomega
  have e : (if cmpRes .eq 0 2 ≠ 0 then tS else eS) = eS := by simp [cmpRes, cmpNum]
  exact reach_vcg_iteAsgLt (y := 2) hIK hF (asgL_int hl hvf rfl hacc hs hv) hb hsh (by decide) (by c_val)
    (va_rd hF hli hne) (la_rd hF hli hne) hKb hK hI fun M' hF' hK' hI' => by
      rw [e] at hI' ⊢; exact h M' hF' (by simpa using hK') hI'
end

/-! ### naugraph.c:269 and :280, the recorded statements -/

open RdAsgCmpEx in
/-- **`reach_vcg_iteRdAsgCmp` at `refine`'s recorded tests** (naugraph.c:269
and :280, `conds269`, `conds280`): any `if` the program has at either
line, with the positions and types the record gives; `R`'s premises (`0`,
converted) are discharged here. -/
theorem reach_refine {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
    {log : List Event} (hIK : IKeep I K) (hT : L.target = .x86_64_linux) {m₀ : Mem} {A : Act} {Sc : List Scope}
    {M : Mem} {k : Cont} {stk : List Frame} {n : Nat} {l : Pos} {heap : Bool}
    (hn : condsAt TrackerTheorems.NautyCanon.naugraph "refine" n = [cond tSetP tSW l])
    (hF : FrB heap L m₀ A Sc M) {s₁ s₂ sx : Slot}
    (hl₁ : look Sc "set1" = some s₁) (hl₂ : look Sc "set2" = some s₂) (hlx : look Sc "x" = some sx)
    (hlay₁ : s₁.lay = .ptr) (hlay₂ : s₂.lay = .ptr) (hlayx : sx.lay = .int 8 false 8)
    (hlo₁ : LayOK L A tSetP .ptr) (hlox : LayOK L A tSW (.int 8 false 8))
    {b₁ o₁ b₂ o₂ : Nat} (hv₁ : s₁.v = .ptr (.blk b₁ o₁ .whole)) (hv₂ : s₂.v = .ptr (.blk b₂ o₂ .whole))
    (hb₁ : b₁ < m₀.next ∨ HeapBlock M b₁) (hb₂ : b₂ < m₀.next) {c₁ c₂ : Int}
    (hc₁ : cellValAt M b₁ o₁ 8 false 8 = some c₁) (hc₂ : cellValAt M b₂ o₂ 8 false 8 = some c₂)
    (hadd₁ : addPtr M (.blk b₁ o₁ .whole) (incBy true 8) = some (.blk b₁ (o₁ + 8) .whole))
    (hadd₂ : addPtr M (.blk b₂ o₂ .whole) (incBy true 8) = some (.blk b₂ (o₂ + 8) .whole))
    (hvf₁ : volFree ⟨L, A⟩ (RdAsgCmpEx.rd "set1" tSetP l.r₁ s₁ b₁ o₁ c₁).Lx = true)
    (hvf₂ : volFree ⟨L, A⟩ (RdAsgCmpEx.rd "set2" tSetP l.r₂ s₂ b₂ o₂ c₂).Lx = true)
    (hacc : accessOf L.target (L.enums A.unit) tSet = some (.int 8 false, 8))
    {v : Int} (har : intArith .bitAnd false 64 c₁ c₂ = some v) (hwv : wrapInt false 8 v = v)
    (hK : ∀ b, K b → b < m₀.next) {c : Ast.Expr} {tS eS : Stmt}
    (hc : (c, tS, eS) ∈ itesAt TrackerTheorems.NautyCanon.naugraph "refine" n)
    (hI : I (.stmt (.ite c tS eS) k A stk M, log))
    (h : ∀ M', FrB heap L m₀ A (upd (upd (upd Sc "set1" (.ptr (.blk b₁ (o₁ + 8) .whole))) "set2"
        (.ptr (.blk b₂ (o₂ + 8) .whole))) "x" (.int v)) M' →
      KeptOut [s₁.b, s₂.b, sx.b] M M' →
      I (.stmt (if v ≠ 0 then tS else eS) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (if v ≠ 0 then tS else eS) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite c tS eS) k A stk M, log) := by
  obtain rfl := cond_of_mem hn hc
  exact reach_setCond hIK hF hl₁ hl₂ hlx hlay₁ hlay₂ hlayx hlo₁ rfl hlox hv₁ hv₂ hb₁ hb₂ hc₁ hc₂ hadd₁ hadd₂ hvf₁ hvf₂
    hacc har hwv (by c_val) la_zero la_zero la_zero hK hI h

/-! ### The same trees in nauty-canon16-io's units -/

/-- `TrackerTheorems/NautyCanonIO/Program.lean` records the same four tests. -/
theorem condsIO :
    condsAt TrackerTheorems.NautyCanonIO.naugraph "refine" 269 = [RdAsgCmpEx.cond tSetP tSW l269] ∧
    condsAt TrackerTheorems.NautyCanonIO.naugraph "refine" 280 = [RdAsgCmpEx.cond tSetP tSW l280] ∧
    condsAt TrackerTheorems.NautyCanonIO.naugraph "refine1" 422 = [cond422] ∧
    condsAt TrackerTheorems.NautyCanonIO.nautil "orbjoin" 284 = [cond284] :=
  ⟨by rfl, by rfl, by rfl, by rfl⟩

end VerifiedCC.Logic.VCG.Examples.NautyConds
