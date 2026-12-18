/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic
import LeanCFrontend.Frontend

/-! Tests of `VerifiedCCLogic` (milestone 14, #241): a scalar loop proved
with `c_exec` against `C.Step`, its non-vacuity, and a check that the
frontend gives the AST the proof is about. -/

namespace VerifiedCC.LogicTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

/-- The program. -/
def twiceSrc : String :=
  "int twice(int n) { int s = 0; loop: while (n > 0) { s = s + 2; n = n - 1; } return s; }"

def tInt : QualType := .mk (.int .int) {} none
def pos (c : Nat) : SrcPos := { file := "twice.c", line := 1, col := c, offset := c - 1 }
def var (x : String) (c : Nat) : Expr := .mk (.var (.local x)) tInt .lvalue (pos c)
def rd (x : String) (c : Nat) : Expr := .mk (.conv .lvalue (var x c) false false) tInt .rvalue (pos c)
def lit (v : Int) (c : Nat) : Expr := .mk (.intConst v) tInt .rvalue (pos c)

def cond : Expr := .mk (.cmp .gt (.signed 32) (rd "n" 44) (lit 0 48) false) tInt .rvalue (pos 46)
def addS : Expr := .mk (.arith .add (.signed 32) (rd "s" 57) (lit 2 61) false) tInt .rvalue (pos 59)
def subN : Expr := .mk (.arith .sub (.signed 32) (rd "n" 68) (lit 1 72) false) tInt .rvalue (pos 70)
def incS : Expr := .mk (.assign (var "s" 53) addS) tInt .rvalue (pos 55)
def decN : Expr := .mk (.assign (var "n" 64) subN) tInt .rvalue (pos 66)
def loopBody : Stmt := .block #[] #[.expr incS, .expr decN]

/-- The body of `twice`, as the frontend gives it (`frontend_shape`). -/
def body : Stmt :=
  .block #["s"] #[.init "s" #[.store #[] (lit 0 28)], .label "loop" (.while cond loopBody), .ret (some (rd "s" 84))]

def lvS : LocalVar := { name := "s", source := "s", type := tInt, align := 4, loc := pos 24 }
def lvN : LocalVar := { name := "n", source := "n", type := tInt, align := 4, loc := pos 15 }

def twiceBody : FunctionBody := { params := #[{ var := lvN, incoming := tInt }], locals := #[lvS], body := body }

/-! ### The frontend's AST -/

def parse (src : String) : Except (List String) Ast.Program :=
  let opts : LeanCFrontend.Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "twice.c" src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

/-- The frontend gives `twiceSrc` the body `twiceBody`. -/
def frontendBody? : Option FunctionBody :=
  match parse twiceSrc with
  | .ok p => (p.functions.toList.find? (·.name == "twice")).bind (·.body)
  | .error _ => none

#guard frontendBody? == some twiceBody

/-! ### The proof -/

theorem hacc {L : Linked} (hT : L.target = Target.x86_64_linux) : accessOf L.target tInt = some (.int 4 true, 4) := by
  rw [hT]; rfl

theorem hsize {L : Linked} (hT : L.target = Target.x86_64_linux) (cs : Array Composite) :
    objSize L.target cs tInt.ty = some 4 := by
  rw [hT]; rfl

example (T : Target) (cs : Array Composite) : volRanges T cs 4 tInt = [] := by rfl
example : localKind tInt = .object true := by rfl

theorem wrap4 {v : Int} (h1 : -2147483648 ≤ v) (h2 : v < 2147483648) : wrapInt true 4 v = v :=
  wrapInt_signed (by simpa using h1) (by simpa using h2) (by decide)

/-- The loop's invariant: `n` is some `i` between 0 and its first value
`N`, and `s` is `2 * (N - i)`. -/
def Inv (bn bs : BlockId) (N : Int) (m : Mem) : Prop :=
  ∃ i, 0 ≤ i ∧ i ≤ N ∧ cellVal m bn 4 true 4 = some i ∧ cellVal m bs 4 true 4 = some (2 * (N - i))

/-- The variant: `n`. -/
def Var (bn : BlockId) (m : Mem) : Nat := ((cellVal m bn 4 true 4).getD 0).toNat

theorem twice_exec {L : Linked} {E : EnvSpec} {log : List Event} (hT : L.target = Target.x86_64_linux) {a : Act}
    (hb : a.body = twiceBody) {bn : BlockId} (hn : a.locals "n" = some bn) {m : Mem} {N : Int}
    (hN : cellVal m bn 4 true 4 = some N) (h0 : 0 ≤ N) (hmax : 2 * N < 2 ^ 31) (hfresh : bn ≠ m.next)
    {a' m' bs} (hroom : AllocLocals L a m ["s"] a' m' bs) {k : Cont} {stk : List Frame} :
    Exec L E log (fun st => ∃ k' a'' m'', st = .ret (.int (2 * N)) k' a'' stk m'') (.stmt body k a stk m) := by
  refine exec_block hroom ?_
  obtain ⟨lv, sz, hlv, hsz, rfl, rfl, rfl⟩ := allocLocals_one hroom
  have hlv' : lv = lvS := by simp [Act.localVar, hb, twiceBody, lvN, lvS] at hlv; exact hlv.symm
  subst hlv'
  change objSize _ _ tInt.ty = _ at hsz
  rw [hsize hT] at hsz; cases hsz
  refine exec_nullSeq ?_
  refine exec_init (b := m.next) (lv := lvS) (by simp [Act.bind]) (by simpa [Act.localVar, Act.bind] using hlv)
    rfl rfl (hacc hT) rfl ?_ (v := 0) rfl ?_
  · exact cellAt_alloc (m := m) (size := 4) (align := 4) (by decide) (by decide) (by decide) (by decide)
  refine exec_nullSeq (exec_label ?_)
  -- Facts about the activation.
  have hdS : declVol ⟨L, a.bind "s" m.next⟩ (.local "s") = false := by
    simp [declVol, Act.localVar, Act.bind, hb, twiceBody, lvS, lvN, tInt]; rfl
  have hdN : declVol ⟨L, a.bind "s" m.next⟩ (.local "n") = false := by
    simp [declVol, Act.localVar, Act.bind, hb, twiceBody, lvS, lvN, tInt]; rfl
  have hbS : refBlock ⟨L, a.bind "s" m.next⟩ (.local "s") = some m.next := by simp [refBlock, Act.bind]
  have hbN : refBlock ⟨L, a.bind "s" m.next⟩ (.local "n") = some bn := by simp [refBlock, Act.bind, hn]
  have hrS : ∀ mm, readVal ⟨L, a.bind "s" m.next⟩ mm (.local "s") tInt = cellVal mm m.next 4 true 4 :=
    fun mm => readVal_eq rfl hdS hbS (hacc hT)
  have hrN : ∀ mm, readVal ⟨L, a.bind "s" m.next⟩ mm (.local "n") tInt = cellVal mm bn 4 true 4 :=
    fun mm => readVal_eq rfl hdN hbN (hacc hT)
  have hit : intTy tInt = true := rfl
  refine exec_loop (Inv bn m.next N) (Var bn) ?_ _ ?_
  · rintro mm ⟨i, hi0, hiN, hci, hcs⟩
    refine exec_while (x := if 0 < i then 1 else 0) ?_ ?_ ?_
    · simp [cond, rd, lit, var, pureVal, hrN, hci, hit, Ast.Expr.ty, cmpIsInt, cmpNum]
    · intro hx
      have hi : 0 < i := if h : 0 < i then h else by simp [h] at hx
      unfold loopBody incS decN
      refine exec_block (xs := #[]) .nil (exec_nullSeq ?_)
      have hS : 2 * (N - i) + 2 < 2 ^ 31 := by omega
      refine exec_assignStmt (b := m.next) (n := 4) (s := true) (al := 4) (v := 2 * (N - i) + 2)
        ⟨⟨_, _, _, rfl, hbS, hit, hdS, hacc hT⟩, cellAt_of_cellVal hcs, ?_⟩ (exec_nullSeq ?_)
      · simp [addS, rd, lit, var, pureVal, hrS, hcs, hit, Ast.Expr.ty, arithIntOf]
        exact intArith_add_signed ⟨by simp; omega, by simp; omega⟩
      have hne : bn ≠ m.next := hfresh
      have hcS : CellAt mm m.next 4 4 := cellAt_of_cellVal hcs
      have hcN : CellAt mm bn 4 4 := cellAt_of_cellVal hci
      refine exec_assignStmt (b := bn) (n := 4) (s := true) (al := 4) (v := i - 1)
        ⟨⟨_, _, _, rfl, hbN, hit, hdN, hacc hT⟩, cellAt_storeMem_ne hne hcN, ?_⟩ (exec_nullSeqEnd ?_)
      · simp [subN, rd, lit, var, pureVal, hrN, cellVal_storeMem_ne hne, hci, hit, Ast.Expr.ty, arithIntOf]
        exact intArith_sub_signed ⟨by simp; omega, by simp; omega⟩
      refine exec_nullEnd (exec_nullWhile (.done (.inr ⟨_, rfl, ⟨i - 1, by omega, by omega, ?_, ?_⟩, ?_⟩)))
      · simp only [Mem.freeAll]
        rw [cellVal_storeMem' (cellAt_storeMem_ne hne hcN), wrap4 (by omega) (by omega)]
      · simp only [Mem.freeAll]
        rw [cellVal_storeMem_ne hne.symm, cellVal_storeMem' hcS, wrap4 (by omega) (by omega)]
        congr 1; omega
      · simp only [Var, Mem.freeAll]
        rw [cellVal_storeMem' (cellAt_storeMem_ne hne hcN), wrap4 (by omega) (by omega), hci]
        simp; omega
    · intro hx
      have hi : i = 0 := by
        have : ¬ 0 < i := fun h => by simp [h] at hx
        omega
      subst hi
      refine exec_nullSeq (exec_ret (x := 2 * N) ?_ (.done (.inl ⟨_, _, _, rfl⟩)))
      simp [rd, var, pureVal, hrS, hcs]
  · have hcA : CellAt (m.alloc 4 (localAlign L.target (L.comps a.unit) lvS) (volRanges L.target (L.comps a.unit) 4 lvS.type)
        (localKind lvS.type) Owner.unit (regLikeIn a.body lvS)).1 m.next 4 4 :=
      cellAt_alloc (m := m) (size := 4) (align := 4) (by decide) (by decide) (by decide) (by decide)
    refine ⟨N, h0, Int.le_refl N, ?_, ?_⟩
    · rw [cellVal_storeMem_ne hfresh, cellVal_alloc_ne hfresh, hN]
    · rw [cellVal_storeMem' hcA, wrap4 (by decide) (by decide)]; simp

theorem twice_c_exec {L : Linked} {E : EnvSpec} {log : List Event} (hT : L.target = Target.x86_64_linux) {a : Act}
    (hb : a.body = twiceBody) {bn : BlockId} (hn : a.locals "n" = some bn) {m : Mem} {N : Int}
    (hN : cellVal m bn 4 true 4 = some N) (h0 : 0 ≤ N) (hmax : 2 * N < 2 ^ 31) (hfresh : bn ≠ m.next)
    {a' m' bs} (hroom : AllocLocals L a m ["s"] a' m' bs) {k : Cont} {stk : List Frame} :
    Exec L E log (fun st => ∃ k' a'' m'', st = .ret (.int (2 * N)) k' a'' stk m'') (.stmt body k a stk m) := by
  have hroom' := hroom
  obtain ⟨lv, sz, hlv, hsz, rfl, rfl, rfl⟩ := allocLocals_one hroom'
  have hlv' : lv = lvS := by simp [Act.localVar, hb, twiceBody, lvN, lvS] at hlv; exact hlv.symm
  subst hlv'
  change objSize _ _ tInt.ty = _ at hsz
  rw [hsize hT] at hsz; cases hsz
  have hdS : declVol ⟨L, a.bind "s" m.next⟩ (.local "s") = false := by
    simp [declVol, Act.localVar, Act.bind, hb, twiceBody, lvS, lvN, tInt]; rfl
  have hdN : declVol ⟨L, a.bind "s" m.next⟩ (.local "n") = false := by
    simp [declVol, Act.localVar, Act.bind, hb, twiceBody, lvS, lvN, tInt]; rfl
  have hbS : refBlock ⟨L, a.bind "s" m.next⟩ (.local "s") = some m.next := by simp [refBlock, Act.bind]
  have hbN : refBlock ⟨L, a.bind "s" m.next⟩ (.local "n") = some bn := by simp [refBlock, Act.bind, hn]
  have hrS : ∀ mm, readVal ⟨L, a.bind "s" m.next⟩ mm (.local "s") tInt = cellVal mm m.next 4 true 4 :=
    fun mm => readVal_eq rfl hdS hbS (hacc hT)
  have hrN : ∀ mm, readVal ⟨L, a.bind "s" m.next⟩ mm (.local "n") tInt = cellVal mm bn 4 true 4 :=
    fun mm => readVal_eq rfl hdN hbN (hacc hT)
  have hA : accessOf L.target tInt = some (.int 4 true, 4) := hacc hT
  have hcA : CellAt (m.alloc 4 (localAlign L.target (L.comps a.unit) lvS) (volRanges L.target (L.comps a.unit) 4 lvS.type)
      (localKind lvS.type) Owner.unit (regLikeIn a.body lvS)).1 m.next 4 4 :=
    cellAt_alloc (m := m) (size := 4) (align := 4) (by decide) (by decide) (by decide) (by decide)
  c_exec using loop "loop" (inv := Inv bn m.next N) (variant := Var bn)
  · rintro mm ⟨i, hi0, hiN, hci, hcs⟩
    have hcS : CellAt mm m.next 4 4 := cellAt_of_cellVal hcs
    have hcN : CellAt mm bn 4 4 := cellAt_of_cellVal hci
    have hit : intTy tInt = true := rfl
    have hadd : 0 < i → intArith .add true 32 (2 * (N - i)) 2 = some (2 * (N - i) + 2) := fun _ =>
      intArith_add_signed ⟨by simp; omega, by simp; omega⟩
    have hsub : intArith .sub true 32 i 1 = some (i - 1) := intArith_sub_signed ⟨by simp; omega, by simp; omega⟩
    have hv1 : 0 < i → valOf L (a.bind "s" m.next) mm addS = 2 * (N - i) + 2 := fun h => by
      simp [valOf, addS, rd, lit, var, pureVal, hrS, hcs, hit, Ast.Expr.ty, arithIntOf, hadd h]
    have hv2 : ∀ v, valOf L (a.bind "s" m.next) (storeMem mm m.next 4 v) subN = i - 1 := fun v => by
      simp [valOf, subN, rd, lit, var, pureVal, hrN, hci, hit, Ast.Expr.ty, arithIntOf, hsub, cellVal_storeMem_ne hfresh]
    c_exec (names := [hpos, hzero])
    all_goals try simp [valOf, cond, rd, lit, var, pureVal, hrN, hci, hit, Ast.Expr.ty, cmpIsInt, cmpNum] at hpos
    all_goals try simp [valOf, cond, rd, lit, var, pureVal, hrN, hci, hit, Ast.Expr.ty, cmpIsInt, cmpNum] at hzero
    · -- `n` is 0: the loop exits, and `return s` gives `2 * N`.
      have hi : i = 0 := by omega
      subst hi
      have hv : valOf L (a.bind "s" m.next) mm (rd "s" 84) = 2 * N := by simp [valOf, rd, var, pureVal, hrS, hcs]
      rw [hv]; exact .done (.inl ⟨_, _, _, rfl⟩)
    · simp [cond, rd, lit, var, pureVal, hrN, hci, hit, Ast.Expr.ty, cmpIsInt, cmpNum]
    · simp [addS, rd, lit, var, pureVal, hrS, hcs, hit, Ast.Expr.ty, arithIntOf, hadd hpos]
    · exact cellAt_storeMem_ne hfresh hcN
    · simp [subN, rd, lit, var, pureVal, hrN, hci, hit, Ast.Expr.ty, arithIntOf, hsub, cellVal_storeMem_ne hfresh]
    · have hcN' : CellAt (storeMem mm m.next 4 (2 * (N - i) + 2)) bn 4 4 := cellAt_storeMem_ne hfresh hcN
      rw [hv1 hpos, hv2]
      refine ⟨i - 1, by omega, by omega, ?_, ?_⟩
      · simp only [Mem.freeAll]
        rw [cellVal_storeMem' hcN', wrap4 (by omega) (by omega)]
      · simp only [Mem.freeAll]
        rw [cellVal_storeMem_ne hfresh.symm, cellVal_storeMem' hcS, wrap4 (by omega) (by omega)]
        congr 1; omega
    · have hcN' : CellAt (storeMem mm m.next 4 (2 * (N - i) + 2)) bn 4 4 := cellAt_storeMem_ne hfresh hcN
      rw [hv1 hpos, hv2]
      simp only [Var, Mem.freeAll]
      rw [cellVal_storeMem' hcN', wrap4 (by omega) (by omega), hci]
      simp; omega
    · simp [rd, var, pureVal, hrS, hcs]
  · rw [show ∀ mm, valOf L (a.bind "s" m.next) mm (lit 0 28) = 0 from fun _ => rfl]
    refine ⟨N, h0, Int.le_refl N, ?_, ?_⟩
    · rw [cellVal_storeMem_ne hfresh, cellVal_alloc_ne hfresh, hN]
    · rw [cellVal_storeMem' hcA, wrap4 (by decide) (by decide)]; simp

end VerifiedCC.LogicTests
