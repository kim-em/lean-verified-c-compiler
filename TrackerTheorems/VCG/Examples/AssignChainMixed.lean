/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.NautyCanonIO.Program
import TrackerTheorems.VCG.AssignChainMixed
import TrackerTheorems.VCG.HeapIte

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
* `head272`: the head's location, its reads' disjointness from the
  tail's blocks (`LoadsAvoid`) and its values' agreement across the
  tail's stores (`ValsAgree`), in any memory `V` where `count` reads as a
  block pointer into a block `b` and `i` as the index: the real memory
  for a literal `count`, the view for an ambiguous one. The disjointness
  is the frame's: `bmin` and `bmax` are slots of their own blocks
  (`FrB.b_ne`), other than `count`'s and `i`'s, and the heap block is no
  slot's (`FrB.heap_ne`).
* `tail272`: the tail (`AsgChain`), `bmin` and `bmax` the frame's integer
  slots; `cnt272`: its innermost operand, `cnt`, reads the same in every
  real memory of the run (`hcm`).
* `reach272`: `count`'s slot holding a literal pointer into a heap block,
  no cells (`E = []`), by `reach_vcg_assignChainMixed`: after it the
  destination cell of `count[i]` holds `cnt`'s value (`cellValAt`), and
  the updated frame has the slots of `bmin` and `bmax` holding it.
* `reach272amb`: `count`'s slot holding an ambiguous `malloc` result
  `.amb b₁ b₂ j`, no choice made, its cell the only one (`cell272`): the
  view locates `count[i]` in `b₂`; the same conclusions, in the memory
  `M'` after the stores, made in `M₁`, the memory with the choices the
  run made (`HInv`) and the original bytes.
* `reach272d`: `count[q - p] = bmin = bmax = cnt;`, a head outside the
  heap fragment (`hdD_not_frag`: no pointer difference in `HFrag`), with
  no cells, by the same rule.
* `commit272`: with the index positive, `count + i`'s pointer step
  commits the class (`Mem.commitAdd`): the choice is none before and
  `true` after, and the memory after is one with choices among
  `HChoice`, those the tail's forms are moved to (`AsgChain.formsQ`);
  `wM_commit`: in `wM`, with `i` one, the step exists and so commits.
* `wM`, `wM_facts`: a concrete memory where the amb fixture's non-frame
  facts hold together: the unresolved cell (`HCells`), no choice
  (`choiceOf = none`), the element a slot of `b₂` (`SlotAt`), and the
  class `0` issued (`0 < ambNext`).
-/

namespace VerifiedCC.Logic.VCG.Examples.ChainMixEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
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

/-- `int` bytes. -/
abbrev ib (v : Int) : List AByte := (bytesOfInt 4 v).map VerifiedCC.C.AByte.int

theorem hfrag272 (l₁ l₂ l₃ l₄ l₅ l₆ : SrcPos) : HFrag (hd l₁ l₂ l₃ l₄ l₅ l₆) :=
  .deref (.ptrAdd (.conv (.inl rfl) .var) (.conv (.inl rfl) .var))

/-- **The head `count[i]` in a memory `V`** (module documentation):
`count` reading as offset `o` of a block `b`, `i` as the index `k`
(counted from `count`), the element at byte offset `o + 4 * k` in the
block. -/
theorem head272 (hF : FrB heap L m₀ A S M) {sc si smn smx : Slot} (hc : look S "count" = some sc)
    (hi : look S "i" = some si) (hmn : look S "bmin" = some smn) (hmx : look S "bmax" = some smx)
    {V : Mem} {b o k : Nat} {l₁ l₂ l₃ l₄ l₅ l₆ : SrcPos}
    (hp : VerifiedCC.Logic.ptrVal ⟨L, A⟩ V (rd (.local "count") tPI l₁ l₂) = some (.blk b o .whole))
    (hiv : pureVal ⟨L, A⟩ V (rd (.local "i") tI l₃ l₄) = some (k : Int)) {blk : Block}
    (hb : V.blocks b = some blk) (hal : blk.alive = true) (hobj : blk.isObject = true)
    (hsz : o + 4 * k + 4 ≤ blk.size) :
    locVal ⟨L, A⟩ V (hd l₁ l₂ l₃ l₄ l₅ l₆) = some (.blk b (o + 4 * k) .whole) ∧
      (∀ bx ∈ [smn.b, smx.b], LoadsAvoid ⟨L, A⟩ V bx (hd l₁ l₂ l₃ l₄ l₅ l₆)) ∧
      ∀ V' : Mem, V'.blocks sc.b = V.blocks sc.b → V'.blocks si.b = V.blocks si.b → V'.blocks b = V.blocks b →
        ∀ e₀, Sub e₀ (hd l₁ l₂ l₃ l₄ l₅ l₆) → ValsAgree ⟨L, A⟩ V' V e₀ := by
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
  have hno : ∀ e, (∀ s cst fe rp ty cat loc, e ≠ .mk (.conv .lvalue s cst fe rp) ty cat loc) →
      ∀ bx, LA ⟨L, A⟩ V bx e := fun e h bx => la_other h
  refine ⟨by simp only [locVal, hpa], ?_, ?_⟩
  · intro bx hbx
    have hc' : sc.b ≠ bx := by simp at hbx; rcases hbx with rfl | rfl <;> assumption
    have hi' : si.b ≠ bx := by simp at hbx; rcases hbx with rfl | rfl <;> assumption
    exact loadsAvoid_of (allSub_deref (hno _ (fun _ _ _ _ _ _ _ h => by cases h) _)
      (allSub_ptrAdd (hno _ (fun _ _ _ _ _ _ _ h => by cases h) _)
        (allSub_conv (la_rdVar hrc hc') (allSub_var (hno _ (fun _ _ _ _ _ _ _ h => by cases h) _)))
        (allSub_conv (la_rdVar hri hi') (allSub_var (hno _ (fun _ _ _ _ _ _ _ h => by cases h) _)))))
  · intro V' ec ei eb
    have hvc : ValsAgree ⟨L, A⟩ V' V (rd (.local "count") tPI l₁ l₂) := va_rdVar hrc ec
    have hvi : ValsAgree ⟨L, A⟩ V' V (rd (.local "i") tI l₃ l₄) := va_rdVar hri ei
    have hvp := va_ptrAdd (sz := 4) (sub := false) (t := tPI) (c := .rvalue) (l := l₅) hvc hvi hp eb
    exact allSub_deref (va_deref hvp) (allSub_ptrAdd hvp (allSub_conv hvc (allSub_var va_var))
      (allSub_conv hvi (allSub_var va_var)))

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

/-- **The tail's innermost operand `cnt`** reads the same in every real
memory of the run (`hcm`): `HInv` keeps the blocks. -/
theorem cnt272 (hF : FrB heap L m₀ A S M) {sn : Slot} (hn : look S "cnt" = some sn) {E : List HCell}
    {B : List BlockId} {l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ : SrcPos} (hB : B.length = 2) :
    ∀ M₁, HInv M E M₁ → ∀ e₀, Sub e₀ (chainCore (tl l₇ l₈ l₉ l₁₀ l₁₁ l₁₂) B) → ValsAgree ⟨L, A⟩ M₁ M e₀ := by
  intro M₁ hI₁
  match B, hB with
  | [_, _], _ => exact allSub_conv (va_rdVar (hF.refBlock hn) (congrFun hI₁.blocks _)) (allSub_var va_var)

end

/-! ### The statement over the frame -/

section
variable {heap : Bool} {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

theorem not_mem_pair {x y z : BlockId} (hy : x ≠ y) (hz : x ≠ z) : x ∉ [y, z] := by simp [hy, hz]

/-- The tail's slots, and their blocks unprotected. -/
theorem tailSlots (hF : FrB heap L m₀ A S M) {smn smx : Slot} (hmn : look S "bmin" = some smn)
    (hmx : look S "bmax" = some smx) (hlmn : smn.lay = .int 4 true 4) (hlmx : smx.lay = .int 4 true 4)
    (hK : ∀ b', K b' → b' < m₀.next) :
    (∀ p ∈ [("bmin", smn), ("bmax", smx)], look S p.1 = some p.2 ∧ p.2.lay = .int 4 true 4) ∧
      ∀ b' ∈ [smn.b, smx.b], ¬ K b' := by
  refine ⟨?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl)
    · exact ⟨hmn, hlmn⟩
    · exact ⟨hmx, hlmx⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro b' (rfl | rfl) hk
    · exact absurd (hK _ hk) (Nat.not_lt.mpr (hF.slot_ge (FrB.mem_flat hmn)))
    · exact absurd (hK _ hk) (Nat.not_lt.mpr (hF.slot_ge (FrB.mem_flat hmx)))

/-- **naugraph.c:272 (and 426) over the frame, `count` literal**: `count`
points to offset `o` of a heap block `b` of `int`s, `i` holds `j` with
element `j` in the block, and `bmin`, `bmax`, `cnt` are `int` slots,
`cnt` holding `v`; no cells (`E = []`). After the statement the
destination cell of `count[i]` holds `v` (wrapped to `int`), and the
updated frame has the slots of `bmin` and `bmax` holding it. -/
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
    (h : ∀ m₀' M₁ M', HInv M [] M₁ → M' = setMem (setMems M₁ [smn.b, smx.b] (ib v)) b (o + 4 * j) (ib v) →
      cellValAt M' b (o + 4 * j) 4 true 4 = some (wrapInt true 4 v) →
      FrB heap L (setMem m₀' b (o + 4 * j) (ib v)) A (updAll S ["bmin", "bmax"] (.int (wrapInt true 4 v))) M' →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (c272 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃)) k A stk M, log) := by
  have hbmn : smn.b ≠ b := hF.heap_ne hh smn (FrB.mem_flat hmn)
  have hbmx : smx.b ≠ b := hF.heap_ne hh smx (FrB.mem_flat hmx)
  obtain ⟨hloc, hav, hag⟩ := head272 (V := hview M []) hF hc hi hmn hmx (hF.ptrVal_at hc hloP hq)
    (hF.pureVal hi hlay hj hloI) hb hal hobj hsz (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (l₄ := l₄)
    (l₅ := l₅) (l₆ := l₆)
  have hcB : sc.b ∉ [smn.b, smx.b] := not_mem_pair (hF.b_ne hmn hc (by decide)) (hF.b_ne hmx hc (by decide))
  have hiB : si.b ∉ [smn.b, smx.b] := not_mem_pair (hF.b_ne hmn hi (by decide)) (hF.b_ne hmx hi (by decide))
  have hbB : b ∉ [smn.b, smx.b] := not_mem_pair (Ne.symm hbmn) (Ne.symm hbmx)
  obtain ⟨hxs, hKB⟩ := tailSlots hF hmn hmx hlmn hlmx hK
  refine reach_vcg_assignChainMixed (E := []) (xs := [("bmin", smn), ("bmax", smx)]) hIK hF
    (fun c hc => by cases hc) hxs (by simp) (tail272 hF hmn hmx hn hloI hlmn hlmx hln hv _ _ _ _ _ _)
    (cnt272 hF hn rfl) (fun _ => hfrag272 _ _ _ _ _ _) hloc rfl (by simp [volFree, namedObj, ptrObj, rd]) hloI.2 rfl hsl
    (.inl hh) hav (fun Mt hS => hag (hview Mt []) (hS.blocks hcB) (hS.blocks hiB) (hS.blocks hbB))
    (fun c hc => by cases hc) hKb hKB hK hI fun m₀' M₁ _ _ _ hI₁ _ hF' _ _ _ hI' => h m₀' M₁ _ hI₁ rfl ?_ hF' hI'
  obtain ⟨blk', hb', hr⟩ := hsl.readAt
  exact cellValAt_setMem_self ⟨blk', by
    simp only [List.map_cons, List.map_nil]; rw [setMems_blocks_notin hbB, hI₁.blocks]; exact hb', hr⟩ v

/-! ### A head outside the heap fragment, with no cells -/

/-- `long`, the type of a pointer difference here. -/
abbrev tL : QualType := .mk (.int .long) {} none

/-- `count[q - p]`, `p` and `q` `int *` locals. -/
abbrev hdD (l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ : SrcPos) : Ast.Expr :=
  .mk (.deref (.mk (.ptrAdd (rd (.local "count") tPI l₁ l₂)
    (.mk (.ptrDiff (rd (.local "q") tPI l₃ l₄) (rd (.local "p") tPI l₅ l₆) 4) tL .rvalue l₇) 4 false) tPI .rvalue l₈)
    true) tI .lvalue l₉

/-- `count[q - p] = bmin = bmax = cnt`. -/
abbrev cD (l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ : SrcPos) : Ast.Expr :=
  .mk (.assign (hdD l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉) (tl l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅)) tI .rvalue l₁₆

/-- **`count[q - p]` is outside the heap fragment**: `HFrag` has no
pointer difference. -/
theorem hdD_not_frag (l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ : SrcPos) : ¬ HFrag (hdD l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉) := by
  intro h
  cases h with
  | deref h => cases h with
    | ptrAdd _ h => cases h

section
variable {X : Ctx} {V' V : Mem}

/-- `q - p` at the model's block level (`ptrDiffVal`): `q` and `p` carry
one live object's block id, `q`'s offset `4 * k` bytes past `p`'s, and
`k` in range of `long`. (No bound on the offsets: the check is the
block's, not C's same array, C17 6.5.6p9.) -/
theorem pureVal_ptrDiffD {a b : Ast.Expr} {l : SrcPos} {bp op k : Nat}
    (ha : ptrVal X V a = some (.blk bp (op + 4 * k) .whole)) (hb : ptrVal X V b = some (.blk bp op .whole))
    (hl : liveObjB V bp = true) (hr : InRange X.L.target .long k) :
    pureVal X V (.mk (.ptrDiff a b 4) tL .rvalue l) = some (k : Int) := by
  have e : (((op + 4 * k : Nat) : Int) - (op : Int)) = 4 * (k : Int) := by push_cast; omega
  simp only [pureVal, ha, hb]
  show ptrDiffVal X.L.target V .long 4 (.blk bp (op + 4 * k) .whole) (.blk bp op .whole) = some (k : Int)
  show (if bp = bp ∧ liveObjB V bp = true ∧ 0 < 4 ∧ (((op + 4 * k : Nat) : Int) - (op : Int)) % ((4 : Nat) : Int) = 0 ∧
      InRange X.L.target .long ((((op + 4 * k : Nat) : Int) - (op : Int)) / ((4 : Nat) : Int))
    then some ((((op + 4 * k : Nat) : Int) - (op : Int)) / ((4 : Nat) : Int)) else none) = some (k : Int)
  rw [e]
  have h4 : (4 * (k : Int)) / ((4 : Nat) : Int) = k := by omega
  rw [h4]
  split
  · rfl
  · rename_i hn; exact absurd ⟨rfl, hl, by decide, by omega, hr⟩ hn

/-- A pointer difference from a pointer into a block that is the same in
both memories. -/
theorem va_ptrDiffD {a b : Ast.Expr} {sz : Nat} {t : QualType} {c : ValueCat} {l : SrcPos} {bp o₁ : Nat}
    {s₁ : PtrSub} (ha : ValsAgree X V' V a) (hb : ValsAgree X V' V b)
    (hpa : ptrVal X V a = some (.blk bp o₁ s₁)) (he : V'.blocks bp = V.blocks bp) :
    ValsAgree X V' V (.mk (.ptrDiff a b sz) t c l) := by
  refine ⟨?_, by simp [ptrVal], by simp [locVal]⟩
  simp only [pureVal, ha.2.1, hb.2.1, hpa]
  generalize t.ty = T
  cases ptrVal X V b with
  | none => cases T <;> rfl
  | some q =>
    have hl : liveObjB V' bp = liveObjB V bp := by simp only [liveObjB, he]
    cases T <;> cases q <;> simp only [ptrDiffVal, hl]

theorem allSub_ptrDiffD {P : Ast.Expr → Prop} {a b : Ast.Expr} {sz : Nat} {t : QualType} {c : ValueCat}
    {l : SrcPos} (h : P (.mk (.ptrDiff a b sz) t c l)) (ha : AllSub P a) (hb : AllSub P b) :
    AllSub P (.mk (.ptrDiff a b sz) t c l) :=
  allSub_node h fun _ hk => by cases hk <;> assumption

end

section
variable {heap : Bool} {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **The head `count[q - p]` from the frame**: `count` pointing to
offset `o` of a block `b`, `p` and `q` carrying block id `b` at offsets
`op` and `op + 4 * k` (no bound on those), and the element `k` from
`count`, at byte offset `o + 4 * k`, in the block. -/
theorem headD (hF : FrB heap L m₀ A S M) {sc sq sp smn smx : Slot} (hc : look S "count" = some sc)
    (hq : look S "q" = some sq) (hp : look S "p" = some sp) (hmn : look S "bmin" = some smn)
    (hmx : look S "bmax" = some smx) {b o op k : Nat} {l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ : SrcPos}
    (hpc : VerifiedCC.Logic.ptrVal ⟨L, A⟩ M (rd (.local "count") tPI l₁ l₂) = some (.blk b o .whole))
    (hpq : VerifiedCC.Logic.ptrVal ⟨L, A⟩ M (rd (.local "q") tPI l₃ l₄) = some (.blk b (op + 4 * k) .whole))
    (hpp : VerifiedCC.Logic.ptrVal ⟨L, A⟩ M (rd (.local "p") tPI l₅ l₆) = some (.blk b op .whole))
    (hr : InRange L.target .long k) {blk : Block} (hb : M.blocks b = some blk) (hal : blk.alive = true)
    (hobj : blk.isObject = true) (hsz : o + 4 * k + 4 ≤ blk.size) :
    locVal ⟨L, A⟩ M (hdD l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉) = some (.blk b (o + 4 * k) .whole) ∧
      (∀ bx ∈ [smn.b, smx.b], LoadsAvoid ⟨L, A⟩ M bx (hdD l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉)) ∧
      ∀ V' : Mem, V'.blocks sc.b = M.blocks sc.b → V'.blocks sq.b = M.blocks sq.b →
        V'.blocks sp.b = M.blocks sp.b → V'.blocks b = M.blocks b →
        ∀ e₀, Sub e₀ (hdD l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉) → ValsAgree ⟨L, A⟩ V' M e₀ := by
  have hiv := pureVal_ptrDiffD (l := l₇) hpq hpp (by simp [liveObjB, hb, hal, hobj]) hr
  have hpa := ptrVal_ptrAdd (sz := 4) (pt := tPI) (cat := .rvalue) (l := l₈) hpc hiv hb hal hobj (by omega)
    (by omega) (by push_cast; omega)
  have e : ((o : Int) + (k : Int) * ((4 : Nat) : Int)).toNat = o + 4 * k := by omega
  rw [e] at hpa
  have hrc := hF.refBlock hc
  have hrq := hF.refBlock hq
  have hrp := hF.refBlock hp
  have hno : ∀ e, (∀ s cst fe rp ty cat loc, e ≠ .mk (.conv .lvalue s cst fe rp) ty cat loc) →
      ∀ bx, LA ⟨L, A⟩ M bx e := fun e h bx => la_other h
  refine ⟨by simp only [locVal, hpa], ?_, ?_⟩
  · intro bx hbx
    have hne : ∀ {x : String} {s : Slot}, look S x = some s → x ≠ "bmin" → x ≠ "bmax" → s.b ≠ bx :=
      fun hx h₁ h₂ => by
        simp at hbx; rcases hbx with rfl | rfl
        · exact hF.b_ne hmn hx (fun h => h₁ h.symm)
        · exact hF.b_ne hmx hx (fun h => h₂ h.symm)
    exact loadsAvoid_of (allSub_deref (hno _ (fun _ _ _ _ _ _ _ h => by cases h) _)
      (allSub_ptrAdd (hno _ (fun _ _ _ _ _ _ _ h => by cases h) _)
        (allSub_conv (la_rdVar hrc (hne hc (by decide) (by decide)))
          (allSub_var (hno _ (fun _ _ _ _ _ _ _ h => by cases h) _)))
        (allSub_ptrDiffD (hno _ (fun _ _ _ _ _ _ _ h => by cases h) _)
          (allSub_conv (la_rdVar hrq (hne hq (by decide) (by decide)))
            (allSub_var (hno _ (fun _ _ _ _ _ _ _ h => by cases h) _)))
          (allSub_conv (la_rdVar hrp (hne hp (by decide) (by decide)))
            (allSub_var (hno _ (fun _ _ _ _ _ _ _ h => by cases h) _))))))
  · intro V' ec eq ep eb
    have hvc : ValsAgree ⟨L, A⟩ V' M (rd (.local "count") tPI l₁ l₂) := va_rdVar hrc ec
    have hvq : ValsAgree ⟨L, A⟩ V' M (rd (.local "q") tPI l₃ l₄) := va_rdVar hrq eq
    have hvp : ValsAgree ⟨L, A⟩ V' M (rd (.local "p") tPI l₅ l₆) := va_rdVar hrp ep
    have hvd : ValsAgree ⟨L, A⟩ V' M (.mk (.ptrDiff (rd (.local "q") tPI l₃ l₄) (rd (.local "p") tPI l₅ l₆) 4)
        tL .rvalue l₇) := va_ptrDiffD hvq hvp hpq eb
    have hva := va_ptrAdd (sz := 4) (sub := false) (t := tPI) (c := .rvalue) (l := l₈) hvc hvd hpc eb
    exact allSub_deref (va_deref hva) (allSub_ptrAdd hva (allSub_conv hvc (allSub_var va_var))
      (allSub_ptrDiffD hvd (allSub_conv hvq (allSub_var va_var)) (allSub_conv hvp (allSub_var va_var))))

end

section
variable {heap : Bool} {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`count[q - p] = bmin = bmax = cnt;` over the frame**, a head outside
the heap fragment (`hdD_not_frag`), by the same rule with no cells
(`E = []`): `count`, `p` and `q` hold literal block pointers to offsets
`o`, `op` and `op + 4 * k` of a heap block `b`, the subtraction the
model's block-level one (`pureVal_ptrDiffD`), and the element `k` from
`count`, at byte offset `o + 4 * k`, a writable slot; the rest as
`reach272`. -/
theorem reach272d (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {sc sq sp smn smx sn : Slot}
    (hc : look S "count" = some sc) (hq : look S "q" = some sq) (hp : look S "p" = some sp)
    (hmn : look S "bmin" = some smn) (hmx : look S "bmax" = some smx) (hn : look S "cnt" = some sn)
    (hloP : LayOK L A tPI .ptr) (hloI : LayOK L A tI (.int 4 true 4)) {b o op k' : Nat}
    (hqc : ptrCellAt M sc.b 0 8 = some (.blk b o .whole))
    (hqq : ptrCellAt M sq.b 0 8 = some (.blk b (op + 4 * k') .whole))
    (hqp : ptrCellAt M sp.b 0 8 = some (.blk b op .whole)) (hr : InRange L.target .long k')
    (hlmn : smn.lay = .int 4 true 4) (hlmx : smx.lay = .int 4 true 4) (hln : sn.lay = .int 4 true 4) {v : Int}
    (hv : sn.v = .int v) (hh : HeapBlock M b) {blk : Block} (hb : M.blocks b = some blk) (hal : blk.alive = true)
    (hobj : blk.isObject = true) (hsz : o + 4 * k' + 4 ≤ blk.size) (hsl : SlotAt M b (o + 4 * k') 4 4)
    (hKb : ¬ K b) (hK : ∀ b', K b' → b' < m₀.next)
    {l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ : SrcPos}
    (hI : I (.stmt (.expr (cD l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆)) k A stk M, log))
    (h : ∀ m₀' M₁ M', HInv M [] M₁ → M' = setMem (setMems M₁ [smn.b, smx.b] (ib v)) b (o + 4 * k') (ib v) →
      cellValAt M' b (o + 4 * k') 4 true 4 = some (wrapInt true 4 v) →
      FrB heap L (setMem m₀' b (o + 4 * k') (ib v)) A (updAll S ["bmin", "bmax"] (.int (wrapInt true 4 v))) M' →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (cD l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆)) k A stk M, log) := by
  have hbmn : smn.b ≠ b := hF.heap_ne hh smn (FrB.mem_flat hmn)
  have hbmx : smx.b ≠ b := hF.heap_ne hh smx (FrB.mem_flat hmx)
  obtain ⟨hloc, hav, hag⟩ := headD (M := M) hF hc hq hp hmn hmx (hF.ptrVal_at hc hloP hqc)
    (hF.ptrVal_at hq hloP hqq) (hF.ptrVal_at hp hloP hqp) hr hb hal hobj hsz (l₁ := l₁) (l₂ := l₂)
    (l₃ := l₃) (l₄ := l₄) (l₅ := l₅) (l₆ := l₆) (l₇ := l₇) (l₈ := l₈) (l₉ := l₉)
  have hcB : sc.b ∉ [smn.b, smx.b] := not_mem_pair (hF.b_ne hmn hc (by decide)) (hF.b_ne hmx hc (by decide))
  have hqB : sq.b ∉ [smn.b, smx.b] := not_mem_pair (hF.b_ne hmn hq (by decide)) (hF.b_ne hmx hq (by decide))
  have hpB : sp.b ∉ [smn.b, smx.b] := not_mem_pair (hF.b_ne hmn hp (by decide)) (hF.b_ne hmx hp (by decide))
  have hbB : b ∉ [smn.b, smx.b] := not_mem_pair (Ne.symm hbmn) (Ne.symm hbmx)
  obtain ⟨hxs, hKB⟩ := tailSlots hF hmn hmx hlmn hlmx hK
  refine reach_vcg_assignChainMixed (E := []) (xs := [("bmin", smn), ("bmax", smx)]) hIK hF
    (fun c hc => by cases hc) hxs (by simp) (tail272 hF hmn hmx hn hloI hlmn hlmx hln hv _ _ _ _ _ _)
    (cnt272 hF hn rfl) (fun hE => absurd rfl hE) hloc rfl (by simp [volFree, namedObj, ptrObj, rd]) hloI.2 rfl
    hsl (.inl hh) hav (fun Mt hS => hag Mt (hS.blocks hcB) (hS.blocks hqB) (hS.blocks hpB) (hS.blocks hbB))
    (fun c hc => by cases hc) hKb hKB hK hI fun m₀' M₁ _ _ _ hI₁ _ hF' _ _ _ hI' => h m₀' M₁ _ hI₁ rfl ?_ hF' hI'
  obtain ⟨blk', hb', hr'⟩ := hsl.readAt
  exact cellValAt_setMem_self ⟨blk', by
    simp only [List.map_cons, List.map_nil]; rw [setMems_blocks_notin hbB, hI₁.blocks]; exact hb', hr'⟩ v

end

/-! ### An ambiguous `count`, through the view -/

/-- `count`'s cell holding the ambiguous `malloc` result `.amb b₁ b₂ j`,
the view's literal its upper block's start. -/
abbrev cell272 (sc b₁ b₂ j : Nat) : HCell := ⟨sc, 0, .amb b₁ b₂ j .whole, b₂, 0⟩

theorem hview_blocks_ne {m : Mem} {E : List HCell} {x : BlockId} (hx : ∀ c ∈ E, c.sb ≠ x) :
    (hview m E).blocks x = m.blocks x := by
  rw [hview_blocks]
  cases m.blocks x with
  | none => rfl
  | some blk =>
    simp only [Option.map_some, wblk, Option.some.injEq]
    cases blk; congr 1; funext i
    rcases wb_cases E x i _ with ⟨-, he⟩ | ⟨c, hc, ⟨rfl, -⟩, -⟩
    · exact he
    · exact absurd rfl (hx c hc)

theorem hview_blocks_congr {m m' : Mem} {E : List HCell} {x : BlockId} (h : m'.blocks x = m.blocks x) :
    (hview m' E).blocks x = (hview m E).blocks x := by
  rw [hview_blocks, hview_blocks, h]

/-- **The cell is a heap cell**: `count`'s slot holds the ambiguity, no
choice made, its upper block live. -/
theorem hcells272 {M : Mem} {sc b₁ b₂ j : Nat} (hq : ptrCellAt M sc 0 8 = some (.amb b₁ b₂ j .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf j = none) (ha₂ : M.aliveB b₂ = true) (hs₂ : 0 < M.blockSize b₂) :
    HCells M [cell272 sc b₁ b₂ j] := by
  intro c hc
  simp only [List.mem_singleton] at hc; subst hc
  exact ⟨hq, .inr ⟨rfl, b₁, j, hne, rfl, hch⟩, ha₂, hs₂⟩

/-- **naugraph.c:272 (and 426) over the frame, `count` ambiguous**:
`count`'s slot holds `.amb b₁ b₂ j`, no choice made (`hch`), the upper
block `b₂` a heap block of `int`s with element `x` a slot; the rest as
`reach272`. The view locates `count[i]` at `4 * x` in `b₂`. After the
statement, in the memory `M'`, the stores made in `M₁` (the memory with
the choices the run made, still holding the original bytes), the
destination cell holds `v` and the updated frame has the slots of
`bmin` and `bmax` holding it. -/
theorem reach272amb (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {sc si smn smx sn : Slot}
    (hc : look S "count" = some sc) (hi : look S "i" = some si) (hmn : look S "bmin" = some smn)
    (hmx : look S "bmax" = some smx) (hn : look S "cnt" = some sn) (hloP : LayOK L A tPI .ptr)
    (hloI : LayOK L A tI (.int 4 true 4)) {b₁ b₂ j : Nat}
    (hq : ptrCellAt M sc.b 0 8 = some (.amb b₁ b₂ j .whole)) (hne : b₁ ≠ b₂) (hch : M.choiceOf j = none)
    (hlay : si.lay = .int 4 true 4) {x : Nat} (hx : si.v = .int x) (hlmn : smn.lay = .int 4 true 4)
    (hlmx : smx.lay = .int 4 true 4) (hln : sn.lay = .int 4 true 4) {v : Int} (hv : sn.v = .int v)
    (hh : HeapBlock M b₂) {blk : Block} (hb : M.blocks b₂ = some blk) (hal : blk.alive = true)
    (hobj : blk.isObject = true) (hsz : 4 * x + 4 ≤ blk.size) (hsl : SlotAt M b₂ (4 * x) 4 4)
    (hKb : ¬ K b₂) (hK : ∀ b', K b' → b' < m₀.next) {l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ : SrcPos}
    (hI : I (.stmt (.expr (c272 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃)) k A stk M, log))
    (h : ∀ m₀' M₁ M', HInv M [cell272 sc.b b₁ b₂ j] M₁ →
      M' = setMem (setMems M₁ [smn.b, smx.b] (ib v)) b₂ (4 * x) (ib v) →
      cellValAt M' b₂ (4 * x) 4 true 4 = some (wrapInt true 4 v) →
      FrB heap L (setMem m₀' b₂ (4 * x) (ib v)) A (updAll S ["bmin", "bmax"] (.int (wrapInt true 4 v))) M' →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (c272 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃)) k A stk M, log) := by
  have hbmn : smn.b ≠ b₂ := hF.heap_ne hh smn (FrB.mem_flat hmn)
  have hbmx : smx.b ≠ b₂ := hF.heap_ne hh smx (FrB.mem_flat hmx)
  have hcb : sc.b ≠ b₂ := hF.heap_ne hh sc (FrB.mem_flat hc)
  have hci : sc.b ≠ si.b := hF.b_ne hi hc (by decide)
  have hD : HDisj [cell272 sc.b b₁ b₂ j] := by
    intro c hc d hd _ _ _
    simp only [List.mem_singleton] at hc hd; subst hc hd; exact ⟨rfl, rfl⟩
  have hqv : ptrCellAt (hview M [cell272 sc.b b₁ b₂ j]) sc.b 0 8 = some (.blk b₂ 0 .whole) :=
    ptrCellAt_hview_lit hD (c := cell272 sc.b b₁ b₂ j) (by simp) hq
  have hvi : ValsAgree ⟨L, A⟩ (hview M [cell272 sc.b b₁ b₂ j]) M (rd (.local "i") tI l₃ l₄) :=
    va_rdVar (hF.refBlock hi) (hview_blocks_ne (by simpa using hci))
  have hbv : (hview M [cell272 sc.b b₁ b₂ j]).blocks b₂ = some blk := by
    rw [hview_blocks_ne (by simpa using hcb)]; exact hb
  obtain ⟨hloc, hav, hag⟩ := head272 (V := hview M [cell272 sc.b b₁ b₂ j]) (o := 0) hF hc hi hmn hmx
    (hF.ptrVal_at hc hloP hqv) (by rw [hvi.1]; exact hF.pureVal hi hlay hx hloI) hbv hal hobj (by omega)
    (l₁ := l₁) (l₂ := l₂) (l₅ := l₅) (l₆ := l₆)
  rw [Nat.zero_add] at hloc
  have hcB : sc.b ∉ [smn.b, smx.b] := not_mem_pair (hF.b_ne hmn hc (by decide)) (hF.b_ne hmx hc (by decide))
  have hiB : si.b ∉ [smn.b, smx.b] := not_mem_pair (hF.b_ne hmn hi (by decide)) (hF.b_ne hmx hi (by decide))
  have hbB : b₂ ∉ [smn.b, smx.b] := not_mem_pair (Ne.symm hbmn) (Ne.symm hbmx)
  obtain ⟨hxs, hKB⟩ := tailSlots hF hmn hmx hlmn hlmx hK
  have hE : HCells M [cell272 sc.b b₁ b₂ j] :=
    hcells272 hq hne hch (by simp [Mem.aliveB, hb, hal]) (by simp only [Mem.blockSize, hb]; omega)
  refine reach_vcg_assignChainMixed (E := [cell272 sc.b b₁ b₂ j]) (xs := [("bmin", smn), ("bmax", smx)]) hIK hF
    hE hxs (by simp) (tail272 hF hmn hmx hn hloI hlmn hlmx hln hv _ _ _ _ _ _)
    (cnt272 hF hn rfl) (fun _ => hfrag272 _ _ _ _ _ _) hloc rfl (by simp [volFree, namedObj, ptrObj, rd]) hloI.2 rfl hsl
    (.inl hh) hav
    (fun Mt hS => hag _ (hview_blocks_congr (hS.blocks hcB)) (hview_blocks_congr (hS.blocks hiB))
      (hview_blocks_congr (hS.blocks hbB)))
    (by simpa using hcB) hKb hKB hK hI fun m₀' M₁ _ _ _ hI₁ _ hF' _ _ _ hI' => h m₀' M₁ _ hI₁ rfl ?_ hF' hI'
  obtain ⟨blk', hb', hr⟩ := hsl.readAt
  exact cellValAt_setMem_self ⟨blk', by
    simp only [List.map_cons, List.map_nil]; rw [setMems_blocks_notin hbB, hI₁.blocks]; exact hb', hr⟩ v

/-- **The head's pointer step commits the class** (`commit272`): `count
+ i` with `count` the uncommitted ambiguity and `i` positive. Before the
step `j` has no choice; after it, `true`, and the memory is `M` with
choices `HChoice` admits, so the tail's forms, live at the step, are
moved to it (`AsgChain.formsQ`'s closure) in `reach_vcg_assignChainMixed`. -/
theorem commit272 {L : Linked} {A : Act} {M : Mem} {sc b₁ b₂ j : Nat} (hch : M.choiceOf j = none)
    {n : Int} (hn : 0 < n) {e i : Ast.Expr}
    {ty : QualType} {f₁ f₂ : Footprint} {r : RExpr} {M' : Mem}
    (hred : Red ⟨L, A⟩ (.op (.ptrAdd e i 4 false) ty [.val (.ptr (.amb b₁ b₂ j .whole)) f₁, .val (.int n) f₂])
      M r M') :
    M'.choiceOf j = some true ∧ M' = { M with ambChoice := M'.ambChoice } ∧
      HChoice M [cell272 sc b₁ b₂ j] M'.ambChoice := by
  have hc := PtrTo.choiceOf_commit_self (m := M) (b₁ := b₁) (b₂ := b₂) (s := .whole) hch
  have hpos : 0 < n * 4 := by omega
  have key : M' = M.commit (.amb b₁ b₂ j .whole) true := by
    cases hred
    case ptrAdd => simp [Mem.commitAdd, show n * 4 ≠ 0 by omega, show (0 : Int) < n * 4 from hpos]
    case pendLift i' _ _ _ hk =>
      match i', hk with
      | 0, hk => simp at hk
      | 1, hk => simp at hk
    all_goals simp_all [vmStride]
  subst key
  have hI : HInv M [cell272 sc b₁ b₂ j] (M.commit (.amb b₁ b₂ j .whole) true) :=
    (HInv.refl M _).commit (c := cell272 sc b₁ b₂ j) (by simp)
  refine ⟨hc, commit_eq _ _ _, ?_, fun h => nomatch h⟩
  show HInv M _ _
  rw [← commit_eq]; exact hI

end

/-! ### A concrete memory for the ambiguous fixture -/

/-- `count`'s slot (block 0): the ambiguity `.amb 1 2 0` in its eight
fragments. -/
def cblk : Block where
  size := 8
  align := 8
  contents := fun i => if i < 8 then .frag (.amb 1 2 0 .whole) i else .int 0
  alive := true
  addr := none
  exposed := false
  born := 0
  died := none
  shared := false
  kind := .object true
  owner := .unit
  ty := .unknown
  regLike := false

/-- The lower candidate of the ambiguity (block 1), an `int` array of two
elements. -/
def ablk : Block where
  size := 8
  align := 8
  contents := fun _ => .int 0
  alive := true
  addr := none
  exposed := false
  born := 0
  died := none
  shared := false
  kind := .object true
  owner := .unit
  ty := .unknown
  regLike := false

/-- The upper candidate (block 2), likewise, a block of the environment's
heap. -/
def hblk : Block where
  size := 8
  align := 8
  contents := fun _ => .int 0
  alive := true
  addr := some 4096
  exposed := true
  born := 0
  died := none
  shared := true
  kind := .object true
  owner := .envHeap
  ty := .unknown
  regLike := false

/-- Blocks 0, 1 and 2, the ambiguity class `0` issued (`ambNext`). -/
def wM : Mem :=
  { Mem.empty with
    blocks := fun b => if b = 0 then some cblk else if b = 1 then some ablk
      else if b = 2 then some hblk else none
    next := 3, clock := 3, ambNext := 1 }

/-- **The non-frame facts of `reach272amb` hold together in `wM`**: the
cell holds the unresolved ambiguity and is a heap cell (`HCells`), no
choice is made, element 1 of `b₂` is a slot, and the class `0` has been
issued (`0 < ambNext`). -/
theorem wM_facts :
    ptrCellAt wM 0 0 8 = some (.amb 1 2 0 .whole) ∧ wM.choiceOf 0 = none ∧
      HCells wM [cell272 0 1 2 0] ∧ SlotAt wM 2 (4 * 1) 4 4 ∧ HeapBlock wM 2 ∧ 0 < wM.ambNext := by
  have hq : ptrCellAt wM 0 0 8 = some (.amb 1 2 0 .whole) := by decide
  have hch : wM.choiceOf 0 = none := rfl
  refine ⟨hq, hch, hcells272 hq (by decide) hch (by decide) (by decide), ?_, ⟨_, rfl, rfl, rfl, rfl⟩, by decide⟩
  exact ⟨hblk, rfl, by decide, rfl, fun _ _ _ _ _ h => h⟩

/-- **The commit fires in `wM`**: the head's pointer step `count + i`,
`count` the unresolved `.amb 1 2 0` and `i` one, steps to element 1 of
block 2; the class has no choice before and `true` after, and the
memory after is one `HChoice` admits (`commit272`). -/
theorem wM_commit {L : Linked} {A : Act} {e i : Ast.Expr} {ty : QualType} :
    ∃ M', Red ⟨L, A⟩ (.op (.ptrAdd e i 4 false) ty [.val (.ptr (.amb 1 2 0 .whole)) [], .val (.int 1) []]) wM
        (.val (.ptr (.blk 2 4 .whole)) []) M' ∧
      wM.choiceOf 0 = none ∧ M'.choiceOf 0 = some true ∧ HChoice wM [cell272 0 1 2 0] M'.ambChoice := by
  have hr : Red ⟨L, A⟩ (.op (.ptrAdd e i 4 false) ty [.val (.ptr (.amb 1 2 0 .whole)) [], .val (.int 1) []]) wM
      (.val (.ptr (.blk 2 4 .whole)) ([] ++ [])) _ :=
    .ptrAdd (by
      rintro i j f₁ f₂ - hi - ⟨x, hx, -⟩
      match i, hi with
      | 0, hi | 1, hi => simp at hi; subst hi; simp at hx
      | _ + 2, hi => simp at hi) (by
      show wM.PtrAdd (wM.norm (.amb 1 2 0 .whole)) (1 * 4) (.blk 2 4 .whole)
      have : wM.norm (.amb 1 2 0 .whole) = .amb 1 2 0 .whole := by decide
      rw [this]
      exact .ambUp (blk := hblk) rfl rfl (by decide) (by decide))
  obtain ⟨h₁, -, h₂⟩ := commit272 (sc := 0) rfl (by decide : (0 : Int) < 1) hr
  exact ⟨_, hr, rfl, h₁, h₂⟩

end VerifiedCC.Logic.VCG.Examples.ChainMixEx
