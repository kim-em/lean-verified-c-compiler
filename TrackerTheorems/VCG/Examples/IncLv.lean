/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.NautyCanonIO.Program
import TrackerTheorems.VCG.IncLt

/-!
# `++p[i];` through an lvalue (`reach_vcg_incLt`, `reach_vcg_incLHeap`)

* `bucket590_eq`, `bucket591_eq`: naugraph.c:590–591, `++bucket[v1]; ++bucket[v2];` in
  `bestcell`, in the frontend's tree of naugraph (`TrackerTheorems.NautyCanonIO.naugraph`,
  function 376, `bestcell`; its body's statement 17, a block, its statement 1, a `for`, whose
  body is a block, its statement 4, a block, its statement 1, a `for`, whose body is a block, its
  statement 3, an `if`, whose then-branch is a block, its statements 0 and 1), compared in full
  (`incE`: prefix `++` in `int` arithmetic, of `*(bucket + v1)`, `bucket` the static `int *`
  read, `v1` the `int` local read, the element 4 bytes); only the source positions are free.
* `incL_elem`: `p[i]`, `p` pointing at the start of a live object and `i` holding `j`, is an
  `IncL` (`++`, `int` arithmetic, `x + 1` in range) at byte `4 j` of the block, from the target
  (x86-64 Linux) and the element's slot and value.
* `inc_value`: the expression `++p[i]` has value 6 and `p[i]++` value 5, for an element
  holding 5 (`exec_incL`).
* The regressions, on the frame with `p` a pointer slot, `i` an `int` slot holding 1, and a
  two-`int` block holding 7 and 5, `++p[i];` makes it 7 and 6: into a block below the frame's
  entry memory's `next` (`reach_vcg_incLt`), and into a block of the environment's heap
  allocated after the frame's entry (`reach_vcg_incLHeap`; such a block is not protected, as
  `K` holds only of blocks below the entry memory's `next`).

`bucket` is a global, and the regressions read a local pointer: a global pointer's read is
DYNALLOC PR A's `ptrv_static` (`TrackerTheorems/VCG/FreeFrame.lean`, branch vcg-dynalloc), not
imported here; nauty's site combines it with these rules. The rule itself takes any `locVal`.
-/

namespace VerifiedCC.Logic.VCG.Examples.IncLvEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- `int`, as the frontend writes it. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `int *`. -/
abbrev tPI : QualType := .mk (.pointer tI) {} none

/-- The pointer variable `r` read. -/
abbrev rdP (r : VarRef) (l₁ l₂ : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var r) tPI .lvalue l₁) false false []) tPI .rvalue l₂

/-- The `int` local `x` read. -/
abbrev rdV (x : String) (l₁ l₂ : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) tI .lvalue l₁) false false []) tI .rvalue l₂

/-- `p[i]`, of `int` elements. -/
abbrev elemE (p i : Ast.Expr) (l₁ l₂ : SrcPos) : Ast.Expr :=
  .mk (.deref (.mk (.ptrAdd p i 4 false) tPI .rvalue l₁) true) tI .lvalue l₂

/-- `++lv` (`pre`) or `lv++`, in `int` arithmetic. -/
abbrev incE (pre : Bool) (lv : Ast.Expr) (l : SrcPos) : Ast.Expr :=
  .mk (.incDec pre true lv (.signed 32) tI false) tI .rvalue l

/-- Statement `j` of the then-branch of `bestcell`'s test at naugraph.c:589 in the frontend's
tree of naugraph (module documentation). -/
def bucketInc (j : Nat) : Option Stmt :=
  match TrackerTheorems.NautyCanonIO.naugraph.functions[376]? with
  | some d => if d.symbol = "bestcell" then
      match d.body with
      | some b => match b.body with
        | .block _ ss => match ss[17]? with
          | some (Stmt.block _ ts) => match ts[1]? with
            | some (Stmt.for _ _ (Stmt.block _ us) _) => match us[4]? with
              | some (Stmt.block _ vs) => match vs[1]? with
                | some (Stmt.for _ _ (Stmt.block _ ws) _) => match ws[3]? with
                  | some (Stmt.ite _ (Stmt.block _ xs) _) => xs[j]?
                  | _ => none
                | _ => none
              | _ => none
            | _ => none
          | _ => none
        | _ => none
      | none => none
    else none
  | none => none

set_option maxRecDepth 200000 in
/-- **The frontend's naugraph.c:590 is `++bucket[v1];`.** -/
theorem bucket590_eq : ∃ l₁ l₂ l₃ l₄ l₅ l₆ l₇ : SrcPos,
    bucketInc 0 = some (.expr (incE true (elemE (rdP (.global "bucket" none) l₁ l₂) (rdV "v1" l₃ l₄) l₅ l₆) l₇)) :=
  ⟨_, _, _, _, _, _, _, rfl⟩

set_option maxRecDepth 200000 in
/-- **The frontend's naugraph.c:591 is `++bucket[v2];`.** -/
theorem bucket591_eq : ∃ l₁ l₂ l₃ l₄ l₅ l₆ l₇ : SrcPos,
    bucketInc 1 = some (.expr (incE true (elemE (rdP (.global "bucket" none) l₁ l₂) (rdV "v2" l₃ l₄) l₅ l₆) l₇)) :=
  ⟨_, _, _, _, _, _, _, rfl⟩

section
variable {L : Linked} {A : Act} {M : Mem}

theorem acc_tI (hT : L.target = .x86_64_linux) : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4) := by
  rw [hT]; rfl

/-- **`++p[i]` and `p[i]++` are `IncL`s** at byte `4 j` of `p`'s block, for `p` pointing at its
start and `i` holding `j`. -/
theorem incL_elem (hT : L.target = .x86_64_linux) {p i : Ast.Expr} {l₁ l₂ : SrcPos} {b : BlockId} {blk : Block}
    {j : Nat} {x r : Int} (hp : ptrVal ⟨L, A⟩ M p = some (.blk b 0 .whole))
    (hi : pureVal ⟨L, A⟩ M i = some (j : Int)) (hb : M.blocks b = some blk) (hal : blk.alive = true)
    (hobj : blk.isObject = true) (hsz : 4 * j + 4 ≤ blk.size)
    (hvol : volFree ⟨L, A⟩ (elemE p i l₁ l₂) = true) (hs : SlotAt M b (4 * j) 4 4)
    (hc : cellValAt M b (4 * j) 4 true 4 = some x) (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31)
    (har : intArith .add true 32 x 1 = some r) :
    IncL ⟨L, A⟩ M (elemE p i l₁ l₂) true (.signed 32) tI b (4 * j) 4 true 4 x r .int := by
  refine ⟨?_, hvol, rfl, rfl, acc_tI hT, hs, hc, .int, true, 32, rfl, rfl, ?_⟩
  · rw [locVal_deref, ptrVal_ptrAdd hp hi hb hal hobj (Nat.zero_le _) (by omega) (by omega)]
    congr 2; omega
  · rw [convInt_signed (by decide) (by rw [hT]; rfl) (by rw [hT]; decide) (by rw [hT]; exact h0)
      (by rw [hT]; exact h1)]
    exact har

theorem convInt_6 (hT : L.target = .x86_64_linux) : convInt L.target .int 6 = 6 := by rw [hT]; rfl

/-- **The value of `++p[i]` is the new element, of `p[i]++` the old** (`exec_incL`), for an
element holding 5: 6 and 5, the element 6 after either. -/
theorem inc_value (hT : L.target = .x86_64_linux) {E : EnvSpec} {log : List Event} {p i : Ast.Expr}
    {l₁ l₂ l : SrcPos} {b : BlockId} {blk : Block} {j : Nat} (hp : ptrVal ⟨L, A⟩ M p = some (.blk b 0 .whole))
    (hi : pureVal ⟨L, A⟩ M i = some (j : Int)) (hb : M.blocks b = some blk) (hal : blk.alive = true)
    (hobj : blk.isObject = true) (hsz : 4 * j + 4 ≤ blk.size)
    (hvol : volFree ⟨L, A⟩ (elemE p i l₁ l₂) = true) (hs : SlotAt M b (4 * j) 4 4)
    (hc : cellValAt M b (4 * j) 4 true 4 = some 5) {c : ExprCont} {kc : Cont} {stk : List Frame} (hca : NotAsm c)
    (pre : Bool) :
    Exec L E log (fun st => ∃ fp, st = .expr (.val (.int (if pre then 6 else 5)) fp) c kc A stk
        (setMem M b (4 * j) (cpdLBytes 4 6)))
      (.expr (.src (incE pre (elemE p i l₁ l₂) l)) c kc A stk M) := by
  have h := exec_incL (pre := pre) (fe := false) (ty := tI) (cat := .rvalue) (loc := l) (E := E) (log := log)
    (kc := kc) (stk := stk) (incL_elem (r := 6) hT hp hi hb hal hobj hsz hvol hs hc (by decide) (by decide) rfl) hca
  simp only [incVal, convInt_6 hT] at h
  exact h

/-- After the store of `6` at byte 4 of a block holding 7 and 5, it holds 7 and 6. -/
theorem after_store (hT : L.target = .x86_64_linux) {b : BlockId} (hs : SlotAt M b 4 4 4)
    (h7 : cellValAt M b 0 4 true 4 = some 7) :
    cellValAt (setMem M b 4 (cpdLBytes 4 (convInt L.target .int 6))) b 4 4 true 4 = some 6 ∧
      cellValAt (setMem M b 4 (cpdLBytes 4 (convInt L.target .int 6))) b 0 4 true 4 = some 7 := by
  rw [convInt_6 hT]
  refine ⟨?_, ?_⟩
  · rw [cpdLBytes, cellValAt_setMem_self hs.readAt]; rfl
  · rw [cellValAt_setMem_disjoint (.inl (by omega))]; exact h7

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {lp₁ lp₂ li₁ li₂ l₁ l₂ l : SrcPos}

/-- **`++p[i];` into a block below the frame's entry memory's `next`** (`reach_vcg_incLt`): `p`
a pointer slot holding the start of a two-`int` block holding 7 and 5, `i` an `int` slot
holding 1; after it the block holds 7 and 6. -/
theorem incLt_regress (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    {sp : Slot} (hlp : look S "p" = some sp) (hlayp : sp.lay = .ptr) {b : BlockId} (hvp : sp.v = .ptr (.blk b 0 .whole))
    (hlop : LayOK L A tPI .ptr) {si : Slot} (hli : look S "i" = some si) (hlayi : si.lay = .int 4 true 4)
    (hvi : si.v = .int 1) (hloi : LayOK L A tI (.int 4 true 4))
    {blk : Block} (hb : M.blocks b = some blk) (hal : blk.alive = true) (hobj : blk.isObject = true)
    (hsz : blk.size = 8)
    (hvol : volFree ⟨L, A⟩ (elemE (rdP (.local "p") lp₁ lp₂) (rdV "i" li₁ li₂) l₁ l₂) = true)
    (hs : SlotAt M b 4 4 4) (h5 : cellValAt M b 4 4 true 4 = some 5) (h7 : cellValAt M b 0 4 true 4 = some 7)
    (hlt : b < m₀.next) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (incE true (elemE (rdP (.local "p") lp₁ lp₂) (rdV "i" li₁ li₂) l₁ l₂) l)) k A stk M, log))
    (hk : ∀ M', cellValAt M' b 4 4 true 4 = some 6 → cellValAt M' b 0 4 true 4 = some 7 →
      FrB heap L (VerifiedCC.Logic.setMem m₀ b 4 (cpdLBytes 4 6)) A S M' →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (incE true (elemE (rdP (.local "p") lp₁ lp₂) (rdV "i" li₁ li₂) l₁ l₂) l)) k A stk M, log) := by
  have ha := incL_elem (j := 1) (x := 5) (r := 6) hT (hF.ptrVal hlp hlayp hvp hlop) (hF.pureVal hli hlayi hvi hloi)
    hb hal hobj (by omega) hvol hs h5 (by decide) (by decide) rfl
  refine reach_vcg_incLt hIK hF ha hlt hKb hK hI fun hF' _ hI' => ?_
  obtain ⟨e6, e7⟩ := after_store hT hs h7
  rw [convInt_6 hT] at hF' hI' e6 e7 ⊢
  exact hk _ e6 e7 hF' hI'

/-- **`++p[i];` into a block of the environment's heap allocated after the frame's entry**
(`reach_vcg_incLHeap`, `m₀.next ≤ b`): no premise about the block's place is needed, and it is
not protected. -/
theorem incLHeap_regress (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB true L m₀ A S M)
    {sp : Slot} (hlp : look S "p" = some sp) (hlayp : sp.lay = .ptr) {b : BlockId} (hvp : sp.v = .ptr (.blk b 0 .whole))
    (hlop : LayOK L A tPI .ptr) {si : Slot} (hli : look S "i" = some si) (hlayi : si.lay = .int 4 true 4)
    (hvi : si.v = .int 1) (hloi : LayOK L A tI (.int 4 true 4))
    {blk : Block} (hb : M.blocks b = some blk) (hal : blk.alive = true) (hobj : blk.isObject = true)
    (hsz : blk.size = 8) (hh : HeapBlock M b) (hnew : m₀.next ≤ b)
    (hvol : volFree ⟨L, A⟩ (elemE (rdP (.local "p") lp₁ lp₂) (rdV "i" li₁ li₂) l₁ l₂) = true)
    (hs : SlotAt M b 4 4 4) (h5 : cellValAt M b 4 4 true 4 = some 5) (h7 : cellValAt M b 0 4 true 4 = some 7)
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (incE true (elemE (rdP (.local "p") lp₁ lp₂) (rdV "i" li₁ li₂) l₁ l₂) l)) k A stk M, log))
    (hk : ∀ M', cellValAt M' b 4 4 true 4 = some 6 → cellValAt M' b 0 4 true 4 = some 7 →
      FrB true L (VerifiedCC.Logic.setMem m₀ b 4 (cpdLBytes 4 6)) A S M' →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (incE true (elemE (rdP (.local "p") lp₁ lp₂) (rdV "i" li₁ li₂) l₁ l₂) l)) k A stk M, log) := by
  have ha := incL_elem (j := 1) (x := 5) (r := 6) hT (hF.ptrVal hlp hlayp hvp hlop) (hF.pureVal hli hlayi hvi hloi)
    hb hal hobj (by omega) hvol hs h5 (by decide) (by decide) rfl
  refine reach_vcg_incLHeap hIK hF ha hh (fun hKb => by have := hK _ hKb; bomega) hK hI fun hF' _ hI' => ?_
  obtain ⟨e6, e7⟩ := after_store hT hs h7
  rw [convInt_6 hT] at hF' hI' e6 e7 ⊢
  exact hk _ e6 e7 hF' hI'

end

end VerifiedCC.Logic.VCG.Examples.IncLvEx
