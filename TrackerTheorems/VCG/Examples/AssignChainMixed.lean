/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.NautyCanonIO.Program
import TrackerTheorems.VCG.AssignChainMixed
import TrackerTheorems.VCG.HeapIte
import TrackerTheorems.VCG.AmbRun
import TrackerTheorems.VCG.AmbPost
import TrackerTheorems.VCG.AmbFrame

/-!
# `count[i] = bmin = bmax = cnt;` on nauty's statements

naugraph.c:272 (`refine`) and 426 (`refine1`), as the frontend gives
them (`TrackerTheorems.NautyCanonIO.naugraph`): the head `count[i]`,
`count` an `int *` parameter and `i` an `int` local, and the tail
`bmin = bmax = cnt`, three `int` locals.

* `exprAt` finds the statement by its function's symbol, its source
  file and its source line, the only expression statement there in the
  function's body; `stmt272_eq`, `stmt426_eq` check it node by node, the
  source positions left free (`c272`).
* `head272`: the head's premises (`LinkG`) from the frame: `count`'s slot
  holding a literal pointer into a heap block, `i`'s the index. The
  disjointness (`LinkG.avoid`, `LinkG.agree`) is discharged from the
  frame: `bmin` and `bmax` are slots of their own blocks (`FrB.b_ne`),
  other than `count`'s and `i`'s, and the heap block is no slot's
  (`FrB.heap_ne`).
* `tail272`: the tail (`AsgChain`), `bmin` and `bmax` the frame's integer
  slots.
* `reach272`: the statement over the frame (`reach_vcg_assignChainMixed`):
  after it the destination cell of `count[i]` holds `cnt`'s value
  (`cellValAt`), and the updated frame has the slots of `bmin` and
  `bmax` holding it.
* `real272`, `real272_cell`: `count`'s cell holding an ambiguous `malloc`
  result `.amb b₁ b₂ j` of a class the view selects (`inKc`): in the
  literal view (`viewMem`) the cell holds `.blk b₂ 0`
  (`ptrCellAt_viewMem_some`), `reach272` runs there, and `reach_of_view`
  lifts it to a real state related to the view's by `SimR`. At the end
  the real destination cell holds the value too
  (`MRel.cellValAt_of_view`), at the statement's own continuation,
  activation and trace, and the view's updated frame gives the real one
  (`FrB.back`), with `bmin`'s and `bmax`'s slots. `SimR` at the
  statement is a premise: its establishment in the middle of `refine`
  (the mode switch) is the simulation's, not this rule's.
-/

namespace VerifiedCC.Logic.VCG.Examples.ChainMixEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic VerifiedCC.Proof.Progress LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### The statements as the frontend gives them -/

mutual
/-- The expression statements, in source order, at source file `file`
and line `line`, in the statement and the statements nested in it as
statements (not into expressions). -/
def exprsIn (file : String) (line : Nat) : Stmt → List Ast.Expr
  | .expr e => if e.loc.file = file ∧ e.loc.line = line then [e] else []
  | .ite _ t e => exprsIn file line t ++ exprsIn file line e
  | .block _ ⟨ss⟩ => exprsInList file line ss
  | .while _ b => exprsIn file line b
  | .doWhile b _ => exprsIn file line b
  | .for _ _ b _ => exprsIn file line b
  | .switch _ b => exprsIn file line b
  | .case _ _ s => exprsIn file line s
  | .default s => exprsIn file line s
  | .label _ s => exprsIn file line s
  | .vlaExit _ s => exprsIn file line s
  | _ => []

/-- `exprsIn` over a list of statements. -/
def exprsInList (file : String) (line : Nat) : List Stmt → List Ast.Expr
  | [] => []
  | s :: ss => exprsIn file line s ++ exprsInList file line ss
end

/-- The expression statement (`exprsIn`) at source file `file` and line
`line` in the body of the first function of the program `p` with symbol
`f` and a body, if it is the only one there. -/
def exprAt (p : Ast.Program) (f file : String) (line : Nat) : Option Ast.Expr :=
  match p.functions.find? (fun d => d.symbol = f && d.body.isSome) with
  | some d => match d.body with
    | some b => match exprsIn file line b.body with
      | [e] => some e
      | _ => none
    | none => none
  | none => none

/-- nauty's `naugraph.c`, as the unit's source positions name it. -/
abbrev naugraphC : String := "cache/nauty/unpacked/nauty2_9_3/naugraph.c"

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `int *`. -/
abbrev tPI : QualType := .mk (.pointer tI) {} none

/-- A read of the variable `r` of type `t`. -/
abbrev rd (r : VarRef) (t : QualType) (l l' : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var r) t .lvalue l) false false []) t .rvalue l'

/-- `count[i]`. -/
abbrev hd (l₁ l₂ l₃ l₄ l₅ l₆ : SrcPos) : Ast.Expr :=
  .mk (.deref (.mk (.ptrAdd (rd (.local "count") tPI l₁ l₂) (rd (.local "i") tI l₃ l₄) 4 false) tPI .rvalue l₅) true)
    tI .lvalue l₆

/-- `bmin = bmax = cnt`. -/
abbrev tl (l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ : SrcPos) : Ast.Expr :=
  .mk (.assign (.mk (.var (.local "bmin")) tI .lvalue l₇)
    (.mk (.assign (.mk (.var (.local "bmax")) tI .lvalue l₈) (rd (.local "cnt") tI l₉ l₁₀)) tI .rvalue l₁₁)) tI
    .rvalue l₁₂

/-- `count[i] = bmin = bmax = cnt`. -/
abbrev c272 (l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ : SrcPos) : Ast.Expr :=
  .mk (.assign (hd l₁ l₂ l₃ l₄ l₅ l₆) (tl l₇ l₈ l₉ l₁₀ l₁₁ l₁₂)) tI .rvalue l₁₃

set_option maxRecDepth 200000 in
/-- **naugraph.c:272 is `count[i] = bmin = bmax = cnt;`**: the only
expression statement of `refine` at that file and line. -/
theorem stmt272_eq : ∃ l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃,
    exprAt TrackerTheorems.NautyCanonIO.naugraph "refine" naugraphC 272 =
      some (c272 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

set_option maxRecDepth 200000 in
/-- **naugraph.c:426 is `count[i] = bmin = bmax = cnt;`**: the only
expression statement of `refine1` at that file and line. -/
theorem stmt426_eq : ∃ l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃,
    exprAt TrackerTheorems.NautyCanonIO.naugraph "refine1" naugraphC 426 =
      some (c272 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

/-! ### The head and the tail from the frame -/

section
variable {heap : Bool} {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- An integer slot's cell. -/
theorem FrB.cellAt (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) {n : Nat}
    {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) : CellAt M s.b n al := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have h := (hF.base.slots s (by simpa [flat] using hs)).val
  rw [hlay] at h
  exact h.cellAt

theorem FrB.mem_flat {x : String} {s : Slot} (hl : look S x = some s) : s ∈ flat S := by
  obtain ⟨hs, -⟩ := lookL_mem hl; simpa [flat] using hs

/-- **The head `count[i]`'s premises from the frame** (module
documentation): `count`'s slot holds a literal pointer to offset `o` of
a heap block `b`, `i`'s slot the index `k`, the element a slot of `b`.
The disjointness from the tail's blocks, `bmin`'s and `bmax`'s slots,
holds by the frame: they are other slots than `count`'s and `i`'s, and
no slot is a heap block. -/
theorem head272 (hF : FrB heap L m₀ A S M) {sc si smn smx : Slot} (hc : look S "count" = some sc)
    (hi : look S "i" = some si) (hmn : look S "bmin" = some smn) (hmx : look S "bmax" = some smx)
    (hloP : LayOK L A tPI .ptr) (hloI : LayOK L A tI (.int 4 true 4)) {b o : Nat}
    (hq : ptrCellAt M sc.b 0 8 = some (.blk b o .whole)) (hlay : si.lay = .int 4 true 4) {k : Nat}
    (hk : si.v = .int k) (hh : HeapBlock M b) {blk : Block} (hb : M.blocks b = some blk) (hal : blk.alive = true)
    (hobj : blk.isObject = true) (hsz : o + 4 * k + 4 ≤ blk.size) (hsl : SlotAt M b (o + 4 * k) 4 4) (v : Int)
    (l₁ l₂ l₃ l₄ l₅ l₆ : SrcPos) :
    LinkG ⟨L, A⟩ M [smn.b, smx.b] (hd l₁ l₂ l₃ l₄ l₅ l₆) b (o + 4 * k) (.int 4 true) 4 (.int v)
      ((bytesOfInt 4 v).map VerifiedCC.C.AByte.int) := by
  have hp : VerifiedCC.Logic.ptrVal ⟨L, A⟩ M (rd (.local "count") tPI l₁ l₂) = some (.blk b o .whole) :=
    hF.ptrVal_at hc hloP hq
  have hiv : pureVal ⟨L, A⟩ M (rd (.local "i") tI l₃ l₄) = some (k : Int) := hF.pureVal hi hlay hk hloI
  have hpa := ptrVal_ptrAdd (sz := 4) (pt := tPI) (cat := .rvalue) (l := l₅) hp hiv hb hal hobj (by omega)
    (by omega) (by push_cast; omega)
  have e : ((o : Int) + (k : Int) * ((4 : Nat) : Int)).toNat = o + 4 * k := by omega
  rw [e] at hpa
  have hrc := hF.refBlock hc
  have hri := hF.refBlock hi
  have hcmn : sc.b ≠ smn.b := hF.b_ne hmn hc (by decide)
  have hcmx : sc.b ≠ smx.b := hF.b_ne hmx hc (by decide)
  have himn : si.b ≠ smn.b := hF.b_ne hmn hi (by decide)
  have himx : si.b ≠ smx.b := hF.b_ne hmx hi (by decide)
  have hbmn : smn.b ≠ b := hF.heap_ne hh smn (FrB.mem_flat hmn)
  have hbmx : smx.b ≠ b := hF.heap_ne hh smx (FrB.mem_flat hmx)
  have hno : ∀ e, (∀ s cst fe rp ty cat loc, e ≠ .mk (.conv .lvalue s cst fe rp) ty cat loc) →
      ∀ bx, LA ⟨L, A⟩ M bx e := fun e h bx => la_other h
  exact {
    loc := by simp only [locVal, hpa]
    vol := by simp [volFree, namedObj, ptrObj, rd]
    acc := hloI.2
    slot := hsl
    enc := rfl
    len := by simp [bytesOfInt, Chunk.size]
    ty := ⟨rfl, .inl ⟨.int, rfl, by decide⟩⟩
    notB := by simp [Ne.symm hbmn, Ne.symm hbmx]
    avoid := by
      intro bx hbx
      have hc' : sc.b ≠ bx := by simp at hbx; rcases hbx with rfl | rfl <;> assumption
      have hi' : si.b ≠ bx := by simp at hbx; rcases hbx with rfl | rfl <;> assumption
      exact loadsAvoid_of (allSub_deref (hno _ (fun _ _ _ _ _ _ _ h => by cases h) _)
        (allSub_ptrAdd (hno _ (fun _ _ _ _ _ _ _ h => by cases h) _)
          (allSub_conv (la_rdVar hrc hc') (allSub_var (hno _ (fun _ _ _ _ _ _ _ h => by cases h) _)))
          (allSub_conv (la_rdVar hri hi') (allSub_var (hno _ (fun _ _ _ _ _ _ _ h => by cases h) _)))))
    agree := by
      intro M' hM'
      have ec := hM'.blocks (b' := sc.b) (by simp [hcmn, hcmx])
      have ei := hM'.blocks (b' := si.b) (by simp [himn, himx])
      have eb := hM'.blocks (b' := b) (by simp [Ne.symm hbmn, Ne.symm hbmx])
      have hvc : ValsAgree ⟨L, A⟩ M' M (rd (.local "count") tPI l₁ l₂) := va_rdVar hrc ec
      have hvi : ValsAgree ⟨L, A⟩ M' M (rd (.local "i") tI l₃ l₄) := va_rdVar hri ei
      have hvp := va_ptrAdd (sz := 4) (sub := false) (t := tPI) (c := .rvalue) (l := l₅) hvc hvi hp eb
      exact allSub_deref (va_deref hvp) (allSub_ptrAdd hvp (allSub_conv hvc (allSub_var va_var))
        (allSub_conv hvi (allSub_var va_var))) }

/-- **The tail `bmin = bmax = cnt`** from the frame: `bmin` and `bmax`
integer slots, `cnt` one of value `v`. -/
theorem tail272 (hF : FrB heap L m₀ A S M) {smn smx sn : Slot} (hmn : look S "bmin" = some smn)
    (hmx : look S "bmax" = some smx) (hn : look S "cnt" = some sn) (hloI : LayOK L A tI (.int 4 true 4))
    (hlmn : smn.lay = .int 4 true 4) (hlmx : smx.lay = .int 4 true 4) (hln : sn.lay = .int 4 true 4) {v : Int}
    (hv : sn.v = .int v) (l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ : SrcPos) :
    AsgChain ⟨L, A⟩ M (.int 4 true) (.int v) ((bytesOfInt 4 v).map VerifiedCC.C.AByte.int)
      (tl l₇ l₈ l₉ l₁₀ l₁₁ l₁₂) [smn.b, smx.b] := by
  have hpv : pureVal ⟨L, A⟩ M (rd (.local "cnt") tI l₉ l₁₀) = some v := hF.pureVal hn hln hv hloI
  have hlk : ∀ {x s l}, look S x = some s → LinkV ⟨L, A⟩ (.mk (.var (.local x)) tI .lvalue l) s.b (.int 4 true) 4
      (.int v) ((bytesOfInt 4 v).map VerifiedCC.C.AByte.int) := fun {x s l} hl =>
    { var := ⟨_, _, _, rfl, hF.refBlock hl⟩
      vol := by
        have := (hF.base.slots s (FrB.mem_flat hl)).vol
        rw [(lookL_mem hl).2] at this
        exact volFree_local this
      acc := hloI.2
      enc := rfl
      len := by simp [bytesOfInt, Chunk.size]
      ty := ⟨rfl, .inl ⟨.int, rfl, by decide⟩⟩ }
  have hne : smx.b ≠ smn.b := hF.b_ne hmn hmx (by decide)
  exact .link (hlk hmn) (by simp [Ne.symm hne]) (slotAt_of_cellAt (FrB.cellAt hF hmn hlmn))
    (.link (hlk hmx) (by simp) (slotAt_of_cellAt (FrB.cellAt hF hmx hlmx)) (.pureInt (.inl (by simp [hpv])) hpv))

end

/-! ### The statement over the frame -/

section
variable {heap : Bool} {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **naugraph.c:272 (and 426) over the frame**: `count` points to offset
`o` of a heap block `b` of `int`s, `i` holds `j` with element `j` in
the block, and `bmin`, `bmax`, `cnt` are `int` slots, `cnt` holding `v`.
After the statement the destination cell of `count[i]` holds `v`
(wrapped to `int`), and the updated frame has the slots of `bmin` and
`bmax` holding it. -/
theorem reach272 (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {sc si smn smx sn : Slot}
    (hc : look S "count" = some sc) (hi : look S "i" = some si) (hmn : look S "bmin" = some smn)
    (hmx : look S "bmax" = some smx) (hn : look S "cnt" = some sn) (hloP : LayOK L A tPI .ptr)
    (hloI : LayOK L A tI (.int 4 true 4)) {b o : Nat} (hq : ptrCellAt M sc.b 0 8 = some (.blk b o .whole))
    (hlay : si.lay = .int 4 true 4) {j : Nat} (hj : si.v = .int j) (hlmn : smn.lay = .int 4 true 4)
    (hlmx : smx.lay = .int 4 true 4) (hln : sn.lay = .int 4 true 4) {v : Int} (hv : sn.v = .int v)
    (hh : HeapBlock M b) {blk : Block} (hb : M.blocks b = some blk) (hal : blk.alive = true)
    (hobj : blk.isObject = true) (hsz : o + 4 * j + 4 ≤ blk.size) (hsl : SlotAt M b (o + 4 * j) 4 4)
    (hKb : ¬ K b) (hK : ∀ b', K b' → b' < m₀.next) {l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ : SrcPos}
    (hI : I (.stmt (.expr (c272 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃)) k A stk M, log))
    (h : ∀ M', cellValAt M' b (o + 4 * j) 4 true 4 = some (wrapInt true 4 v) →
      FrB heap L (setMem m₀ b (o + 4 * j) ((bytesOfInt 4 v).map VerifiedCC.C.AByte.int)) A
        (updAll S ["bmin", "bmax"] (.int (wrapInt true 4 v))) M' →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (c272 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃)) k A stk M, log) := by
  have hsmn := hF.slot_ge (FrB.mem_flat hmn)
  have hsmx := hF.slot_ge (FrB.mem_flat hmx)
  refine reach_vcg_assignChainMixed (xs := [("bmin", smn), ("bmax", smx)]) hIK hF
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl)
        · exact ⟨hmn, hlmn⟩
        · exact ⟨hmx, hlmx⟩)
    (by simp) rfl (tail272 hF hmn hmx hn hloI hlmn hlmx hln hv _ _ _ _ _ _)
    (head272 hF hc hi hmn hmx hloP hloI hq hlay hj hh hb hal hobj hsz hsl v _ _ _ _ _ _) hh
    (by
      simp only [List.map, List.mem_cons, List.not_mem_nil, or_false]
      intro b' hb'
      obtain h' | h' | h' := hb' <;> subst h'
      · exact hKb
      · exact fun hk => absurd (hK _ hk) (Nat.not_lt.mpr hsmn)
      · exact fun hk => absurd (hK _ hk) (Nat.not_lt.mpr hsmx))
    hK hI fun M' hM' hF' _ hI' => h M' ?_ hF' hI'
  subst hM'
  exact cellValAt_setMem_self (by
    obtain ⟨blk', hb', hr⟩ := hsl.readAt
    refine ⟨blk', ?_, hr⟩
    rw [setMems_blocks_notin (by
      simp only [List.map, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨Ne.symm (hF.heap_ne hh smn (FrB.mem_flat hmn)), Ne.symm (hF.heap_ne hh smx (FrB.mem_flat hmx))⟩)]
    exact hb') v

end

/-! ### An ambiguous `count`, lifted from the literal view -/

/-- After the statement, at its continuation `k`, activation `A` and
trace `log`: the destination cell of `count[i]` (offset `off` of `b`)
holds `x`, and the frame `FrB heap L m₀ A S` holds. -/
def After272 (heap : Bool) (L : Linked) (m₀ : Mem) (A : Act) (S : List Scope) (k : Cont) (log : List Event)
    (b off : Nat) (x : Int) (c : State × List Event) : Prop :=
  ∃ V, c = (.stmt .null k A [] V, log) ∧ cellValAt V b off 4 true 4 = some x ∧ FrB heap L m₀ A S V

theorem heapBlock_viewMem {Kc : List Nat} {m : Mem} {b : BlockId} (h : HeapBlock m b) :
    HeapBlock (viewMem Kc m) b := by
  obtain ⟨blk, hb, he⟩ := h
  exact ⟨litBlk Kc m blk, by rw [viewMem_blocks, hb]; rfl, he⟩

section
variable {fl vo va am mem : Bool} {heap : Bool} {L : Linked} {E : EnvSpec} {log : List Event} {m₀ : Mem} {A : Act}
  {S : List Scope} {M : Mem} {k : Cont} {Kc : List Nat}

/-- **naugraph.c:272 with `count` ambiguous**: the real memory `M`'s cell
of `count` holds `.amb b₁ b₂ j .whole`, its class one the view selects
(`hin`); in the literal view `viewMem Kc M` it is `.blk b₂ 0`, and the
frame (`hF`) and `reach272`'s other premises hold there. Every real state
related to the view's state at the statement by `SimR` reaches, each
real state along the way related to a view state by `SimR`, one related
to a view end (`After272`): there the destination cell of `count[i]`
holds `cnt`'s value and the updated frame holds. -/
theorem real272 (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L) (hvv : va = true → vo = false ∧ am = false)
    (hF : FrB heap L m₀ A S (viewMem Kc M)) {sc si smn smx sn : Slot}
    (hc : look S "count" = some sc) (hi : look S "i" = some si) (hmn : look S "bmin" = some smn)
    (hmx : look S "bmax" = some smx) (hn : look S "cnt" = some sn) (hloP : LayOK L A tPI .ptr)
    (hloI : LayOK L A tI (.int 4 true 4)) {b₁ b₂ j : Nat}
    (hq : ptrCellAt M sc.b 0 8 = some (.amb b₁ b₂ j .whole)) (hin : inKc Kc M j = true)
    (hlay : si.lay = .int 4 true 4) {x : Nat} (hx : si.v = .int x) (hlmn : smn.lay = .int 4 true 4)
    (hlmx : smx.lay = .int 4 true 4) (hln : sn.lay = .int 4 true 4) {v : Int} (hv : sn.v = .int v)
    (hh : HeapBlock M b₂) {blk : Block} (hb : M.blocks b₂ = some blk) (hal : blk.alive = true)
    (hobj : blk.isObject = true) (hsz : 4 * x + 4 ≤ blk.size) (hsl : SlotAt M b₂ (4 * x) 4 4)
    {l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ : SrcPos} {s : State × List Event}
    (hsim : SimR ⟨fl, vo, va, am, mem⟩ L s
      (.stmt (.expr (c272 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃)) k A [] (viewMem Kc M), log)) :
    Reach (openLTS L E) (Lift (SimR ⟨fl, vo, va, am, mem⟩ L) fun _ => True)
      (Lift (SimR ⟨fl, vo, va, am, mem⟩ L) fun _ => False)
      (Lift (SimR ⟨fl, vo, va, am, mem⟩ L) (After272 heap L
        (setMem m₀ b₂ (4 * x) ((bytesOfInt 4 v).map VerifiedCC.C.AByte.int)) A
        (updAll S ["bmin", "bmax"] (.int (wrapInt true 4 v))) k log b₂ (4 * x) (wrapInt true 4 v))) s := by
  have hqv : ptrCellAt (viewMem Kc M) sc.b 0 8 = some (.blk b₂ 0 .whole) := by
    rw [ptrCellAt_viewMem_some hq]; simp [litPtr, hin]
  have hview : Reach (openLTS L E) (fun _ => True) (fun _ => False) (After272 heap L
        (setMem m₀ b₂ (4 * x) ((bytesOfInt 4 v).map VerifiedCC.C.AByte.int)) A
        (updAll S ["bmin", "bmax"] (.int (wrapInt true 4 v))) k log b₂ (4 * x) (wrapInt true 4 v))
      (.stmt (.expr (c272 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃)) k A [] (viewMem Kc M), log) :=
    reach272 (K := fun _ => False) (fun _ _ _ _ _ _ _ _ h => h) hF hc hi hmn hmx hn hloP hloI hqv hlay hx hlmn
      hlmx hln hv (heapBlock_viewMem hh) (blk := litBlk Kc M blk) (by rw [viewMem_blocks, hb]; rfl) hal hobj
      (by simpa [litBlk] using hsz) (by simpa using slotAt_viewMem hsl) id (fun _ h => h.elim) trivial
      fun M' hcell hF' _ => .done ⟨M', rfl, by simpa using hcell, by simpa using hF'⟩
  exact reach_of_view hU hvv (fun _ h => h) (fun c ⟨_, e, _⟩ => by subst e; trivial) hview s hsim

/-- **The real end of `real272`**: at the statement's continuation `k`,
activation `A` and trace `log`, the real destination cell of `count[i]`
holds `cnt`'s value (`MRel.cellValAt_of_view`), and the view's frame
gives the real one (`FrB.back`). -/
theorem real272_cell {F : Flags} {m₀' : Mem} {S' : List Scope} {b off : Nat} {x : Int} {c : State × List Event}
    (h : Lift (SimR F L) (After272 heap L m₀' A S' k log b off x) c) :
    ∃ stk M', c = (.stmt .null k A stk M', log) ∧ cellValAt M' b off 4 true 4 = some x ∧
      FrB heap L (rMem M' m₀') A (realS M' S') M' := by
  obtain ⟨⟨c₁, t⟩, ⟨K, ⟨ht, hr⟩, -⟩, V, e, hv, hF⟩ := h
  obtain ⟨s₁, t'⟩ := c
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  simp only at ht hr
  subst ht
  cases hr with
  | stmt hm => exact ⟨_, _, rfl, hm.cellValAt_of_view hv, hF.back hm⟩

end

end VerifiedCC.Logic.VCG.Examples.ChainMixEx
