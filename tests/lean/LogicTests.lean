/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic
import TrackerTheorems.Logic.CompoundCallN
import TrackerTheorems.Logic.CallOp
import TrackerTheorems.Logic.CallValR
import TrackerTheorems.Logic.KeepsPFrame
import TrackerTheorems.Logic.IncCall1
import TrackerTheorems.Logic.PutcharCall
import TrackerTheorems.Logic.AsgCond
import LeanCFrontend.Frontend
import VerifiedCC.C.WritableTactics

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
def rd (x : String) (c : Nat) : Expr := .mk (.conv .lvalue (var x c) false false []) tInt .rvalue (pos c)
def lit (v : Int) (c : Nat) : Expr := .mk (.intConst v) tInt .rvalue (pos c)

def cond : Expr := .mk (.cmp .gt (.signed 32) (rd "n" 44) (lit 0 48) false) tInt .rvalue (pos 46)
def addS : Expr := .mk (.arith .add (.signed 32) (rd "s" 57) (lit 2 61) false) tInt .rvalue (pos 59)
def subN : Expr := .mk (.arith .sub (.signed 32) (rd "n" 68) (lit 1 72) false) tInt .rvalue (pos 70)
def incS : Expr := .mk (.assign (var "s" 53) addS) tInt .rvalue (pos 55)
def decN : Expr := .mk (.assign (var "n" 64) subN) tInt .rvalue (pos 66)
def loopBody : Stmt := .block #[] #[.expr incS, .expr decN]

/-- The body of `twice`, as the frontend gives it (the `#guard` on
`frontendBody?` below). -/
def body : Stmt :=
  .block #["s"] #[.init "s" #[.store #[] (lit 0 28)], .label "loop" (.while cond loopBody), .ret (some (rd "s" 84))]

def lvS : LocalVar := { name := "s", source := "s", type := tInt, align := 4, loc := pos 24 }
def lvN : LocalVar := { name := "n", source := "n", type := tInt, align := 4, loc := pos 15 }

def twiceBody : FunctionBody := { params := #[{ var := lvN, incoming := tInt }], locals := #[lvS], body := body }

/-! ### The frontend's AST -/

def parse' (file src : String) : Except (List String) Ast.Program :=
  let opts : LeanCFrontend.Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect file src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

def parse (src : String) : Except (List String) Ast.Program := parse' "twice.c" src

/-- The frontend gives `twiceSrc` the body `twiceBody`. -/
def frontendBody? : Option FunctionBody :=
  match parse twiceSrc with
  | .ok p => (p.functions.toList.find? (·.name == "twice")).bind (·.body)
  | .error _ => none

#guard frontendBody? == some twiceBody

/-! ### The proof -/

theorem hacc {L : Linked} {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tInt = some (.int 4 true, 4) := by
  rw [hT]; rfl

theorem hsize {L : Linked} {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) (cs : Array Composite) :
    objSize L.target cs es tInt.ty = some 4 := by
  rw [hT]; rfl

example (cs : Array Composite) : volFreeIn cs tInt = true := by rfl
example : constObj tInt = false := by rfl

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
  change objSize _ _ _ tInt.ty = _ at hsz
  rw [hsize hT] at hsz; cases hsz
  refine exec_nullSeq ?_
  refine exec_init (b := m.next) (lv := lvS) (by simp [Act.bind]) (by simpa [Act.localVar, Act.bind] using hlv)
    rfl rfl (hacc hT) rfl ?_ (v := 0) rfl ?_
  · exact cellAt_alloc (m := m) (size := 4) (align := 4) (by decide) (by decide) (by decide) (by decide) (tyVolFree_declared rfl rfl) (tyConstFree_declared rfl rfl)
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
  · have hcA : CellAt (m.alloc 4 (localAlign L.target (L.comps a.unit) (L.enums a.unit) lvS) (L.declTy a.unit lvS.type)
        (.object true) Owner.unit (regLikeIn a.body lvS)).1 m.next 4 4 :=
      cellAt_alloc (m := m) (size := 4) (align := 4) (by decide) (by decide) (by decide) (by decide) (tyVolFree_declared rfl rfl) (tyConstFree_declared rfl rfl)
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
  change objSize _ _ _ tInt.ty = _ at hsz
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
  have hA : accessOf L.target (L.enums a.unit) tInt = some (.int 4 true, 4) := hacc hT
  have hcA : CellAt (m.alloc 4 (localAlign L.target (L.comps a.unit) (L.enums a.unit) lvS) (L.declTy a.unit lvS.type)
      (.object true) Owner.unit (regLikeIn a.body lvS)).1 m.next 4 4 :=
    cellAt_alloc (m := m) (size := 4) (align := 4) (by decide) (by decide) (by decide) (by decide) (tyVolFree_declared rfl rfl) (tyConstFree_declared rfl rfl)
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


/-! ### Non-vacuity

A concrete link, activation and memory meet every premise of
`twice_c_exec`, with `n = 3`; and the judgment then refutes any other
result, here 7. -/

def LW : Linked := { target := .x86_64_linux, units := [], profile := fun _ => Profile.base }
def aW : Act := { unit := 0, fn := default, body := twiceBody, locals := fun x => if x = "n" then some 0 else none,
                  va := none }
/-- Block 0 is `n`, holding 3. -/
def mW : Mem := storeMem (Mem.empty.alloc 4 4 (LW.declTy 0 lvN.type) (.object true) .unit false).1 0 4 3

theorem mW_n : cellVal mW 0 4 true 4 = some 3 := by
  have h := cellVal_storeMem' (s := true)
    (cellAt_alloc (m := Mem.empty) (size := 4) (align := 4) (ty := LW.declTy 0 lvN.type) (owner := .unit) (rl := false) (n := 4) (al := 4)
      (by decide) (by decide) (by decide) (by decide) (tyVolFree_declared rfl rfl) (tyConstFree_declared rfl rfl)) 3
  rw [wrap4 (by decide) (by decide)] at h
  exact h

theorem mW_next : mW.next = 1 := by rw [mW, storeMem_next]; rfl

theorem mW_blocks (b : BlockId) (blk : Block) (h : mW.blocks b = some blk) :
    b = 0 ∧ blk.size = 4 ∧ blk.align = 4 ∧ blk.addr = none := by
  obtain ⟨blk₀, h₀, hs, ha, hd⟩ := storeMem_shape h
  simp only [Mem.alloc, Mem.update, Mem.empty] at h₀
  by_cases hb : b = 0
  · simp only [hb, ite_true, Option.some.injEq] at h₀
    subst h₀; exact ⟨hb, hs, ha, hd⟩
  · simp [hb] at h₀

/-- `s` fits: the allocation keeps a consistent placement. -/
theorem aW_room : ∃ a' m' bs, AllocLocals LW aW mW ["s"] a' m' bs := by
  refine ⟨_, _, _, .cons (lv := lvS) (n := 4) rfl rfl ⟨fun b => 16 * (b + 1), ?_⟩ .nil⟩
  refine consistent_spread (by decide) (fun b blk h => ?_) ?_ ?_
  · simp only [Mem.alloc, Mem.update] at h
    split at h
    · rename_i hb
      cases h
      rw [mW_next] at hb
      rw [alloc_next, mW_next]
      refine ⟨by simp [hb], rfl, ?_, ?_, by decide⟩ <;> decide
    · obtain ⟨rfl, hs, ha, hd⟩ := mW_blocks b blk h
      rw [alloc_next, mW_next]
      exact ⟨by simp, hd, by omega, by rw [ha], by omega⟩
  · show (storeMem _ _ _ _).constraints = []
    rw [storeMem_constraints]; rfl
  · show 16 * (mW.next + 1 + 1) ≤ _
    rw [mW_next]; decide

/-- **Non-vacuity**: the premises of `twice_c_exec` hold for `n = 3`, so
`twice(3)` returns 6 on every execution, and not 7. -/
theorem twice_nonvacuous {E : EnvSpec} {log : List Event} {k : Cont} :
    Exec LW E log (fun st => ∃ k' a'' m'', st = .ret (.int 6) k' a'' [] m'') (.stmt body k aW [] mW) ∧
      ¬ Exec LW E log (fun st => ∃ k' a'' m'', st = .ret (.int 7) k' a'' [] m'') (.stmt body k aW [] mW) := by
  obtain ⟨a', m', bs, hroom⟩ := aW_room
  have h6 := twice_c_exec (N := 3) (bn := 0) rfl rfl rfl mW_n (by decide) (by decide) (by rw [mW_next]; decide)
    hroom (k := k) (stk := []) (E := E) (log := log)
  refine ⟨h6, fun h7 => ?_⟩
  obtain ⟨t, ⟨k₁, a₁, m₁, rfl⟩, ⟨k₂, a₂, m₂, h⟩⟩ :=
    exec_ret_agree h6 h7 (fun _ ⟨_, _, _, h⟩ => ⟨_, _, _, _, h⟩) (fun _ ⟨_, _, _, h⟩ => ⟨_, _, _, _, h⟩)
      (fun ⟨_, _, _, h⟩ => by cases h) (fun ⟨_, _, _, h⟩ => by cases h)
  simp at h


/-! ### A function specification -/

/-- `twice` as a specification: on x86-64, for units with no composite
types, it returns twice its argument `N` when `0 ≤ N` and `2 * N < 2 ^ 31`. -/
def twiceSpec : FunSpec where
  body := twiceBody
  names := []
  binds := { target := .x86_64_linux, comps := #[], globals := [] }
  pre L a m := ∃ bn N, a.locals "n" = some bn ∧ cellVal m bn 4 true 4 = some N ∧ 0 ≤ N ∧ 2 * N < 2 ^ 31 ∧
    bn ≠ m.next ∧ ∃ a' m' bs, AllocLocals L a m ["s"] a' m' bs
  post a m stk st := ∃ bn, a.locals "n" = some bn ∧
    ∃ k' a'' m'', st = .ret (.int (2 * (cellVal m bn 4 true 4).getD 0)) k' a'' stk m''

theorem twiceSpec_holds : twiceSpec.Holds := by
  intro L E log a k stk m hb hB ⟨bn, N, hn, hN, h0, hmax, hfresh, a', m', bs, hroom⟩
  have hT : L.target = .x86_64_linux := congrArg Bindings.target hB
  refine (twice_c_exec hT hb hn hN h0 hmax hfresh hroom).mono fun st ⟨k', a'', m'', h⟩ => ⟨bn, hn, k', a'', m'', ?_⟩
  rw [hN]; exact h

/-! ### Equal bodies, other bindings

Two units, each `static int x = …; static int f(void) { return x; }`:
the bodies of `f` are equal, but `x` denotes a different object in each,
so a specification of one `f` listing `x` does not apply to the other. -/

def unitSrc (v : Nat) : String := s!"static int x = {v}; static int f(void) \{ return x; }"

def unitOf (v : Nat) : Option Program :=
  match parse (unitSrc v) with
  | .ok p => some p
  | .error _ => none

def fBody? (P : Program) : Option FunctionBody := (P.functions.toList.find? (·.name == "f")).bind (·.body)

def twoUnits : Option Linked := do
  let P₁ ← unitOf 1
  let P₂ ← unitOf 2
  pure { target := .x86_64_linux, units := [P₁, P₂], profile := fun _ => Profile.base }

def sameBodies : Option Bool := do
  let L ← twoUnits
  let b₁ ← (L.units[0]?).bind fBody?
  let b₂ ← (L.units[1]?).bind fBody?
  pure (b₁ == b₂)

-- The two bodies of `f` are equal.
#guard sameBodies == some true
-- Its `x` is block 0 in unit 0 and block 2 in unit 1 (after unit 0's
-- `f`): the bindings differ.
#guard (twoUnits.map fun L => ((bindingsOf L 0 ["x"]).globals.map (·.2.1), (bindingsOf L 1 ["x"]).globals.map (·.2.1)))
  == some ([some 0], [some 2])


/-! ### Integer conversions and unsigned remainder

`return (int)((unsigned long)n % 10);`, as the frontend gives it: the
casts and the usual arithmetic conversion of `10` are `pureVal`'s. -/

def posD (c : Nat) : SrcPos := { file := "d.c", line := 1, col := c, offset := c - 1 }
def tUL : QualType := .mk (.int .ulong) {} none
def digitE : Expr :=
  .mk (.conv .cast
    (.mk (.arith .rem (.unsigned 64)
      (.mk (.conv .cast (.mk (.conv .lvalue (.mk (.var (.local "n")) tInt .lvalue (posD 44)) false false []) tInt .rvalue
        (posD 44)) true false []) tUL .rvalue (posD 44))
      (.mk (.conv .usualArith (.mk (.intConst 10) tInt .rvalue (posD 48)) false false []) tUL .rvalue (posD 48)) false)
      tUL .rvalue (posD 46)) true false []) tInt .rvalue (posD 46)

def digitBody? : Option Stmt :=
  match parse' "d.c" "int d(int n) { return (int)((unsigned long)n % 10); }" with
  | .ok p => ((p.functions.toList.find? (·.name == "d")).bind (·.body)).map (·.body)
  | .error _ => none

#guard digitBody? == some (.block #[] #[.ret (some digitE)])

theorem digit_val {L : Linked} {a : Act} {m : Mem} (hT : L.target = Target.x86_64_linux) {n : Int}
    (hr : readVal ⟨L, a⟩ m (.local "n") tInt = some n) (h0 : 0 ≤ n) (h1 : n < 2 ^ 31) :
    pureVal ⟨L, a⟩ m digitE = some (n % 10) := by
  have h1 : intTy tInt = true := rfl
  have h2 : intTy tUL = true := rfl
  have h3 : tInt.ty = .int .int := rfl
  have h4 : tUL.ty = .int .ulong := rfl
  have wl : Target.x86_64_linux.intWidth .ulong = 64 := by decide
  have wi : Target.x86_64_linux.intWidth .int = 32 := by decide
  have hu : ∀ x : Int, 0 ≤ x → x < 2 ^ 31 → convInt Target.x86_64_linux .ulong x = x := fun x a b =>
    convInt_unsigned (by decide) (by decide) a (by rw [wl]; omega)
  have hs : ∀ x : Int, 0 ≤ x → x < 10 → convInt Target.x86_64_linux .int x = x := fun x a b =>
    convInt_signed (by decide) (by decide) (by decide) (by rw [wi]; omega) (by rw [wi]; omega)
  simp [digitE, pureVal, hr, intConvKind, Ast.Expr.ty, arithIntOf, intArith, hT, h1, h2, h3, h4,
    hu n h0 (by omega), hu 10 (by decide) (by decide)]
  exact hs _ (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))

/-- `return (int)((unsigned long)n % 10);` returns `n % 10` for
`0 ≤ n < 2 ^ 31`. -/
theorem digit_exec {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {k : Cont} {stk : List Frame}
    (hT : L.target = Target.x86_64_linux) {n : Int} (hr : readVal ⟨L, a⟩ m (.local "n") tInt = some n) (h0 : 0 ≤ n)
    (h1 : n < 2 ^ 31) :
    Exec L E log (fun st => st = .ret (.int (n % 10)) k a stk m) (.stmt (.ret (some digitE)) k a stk m) :=
  exec_ret (digit_val hT hr h0 h1) (.done rfl)


/-! ### A read through a pointer

`int a[3] = {1, 2, 3}; int f(void) { return a[2]; }`, as the frontend
gives it: `a[2]` is `*(a + 2)`, the decay of the global `a` (`decayPtr`),
pointer arithmetic within it (`addPtr`), and an integer read at byte
offset 8 of its block (`cellValAt`). -/

def posA (c : Nat) : SrcPos := { file := "a.c", line := 1, col := c, offset := c - 1 }
def tArr3 : QualType := .mk (.array tInt (.fixed 3)) {} none
def tPInt : QualType := .mk (.pointer tInt) {} none
/-- The global `a`, as an lvalue. -/
def aV : Expr := .mk (.var (.global "a" none)) tArr3 .lvalue (posA 44)
def a2E : Expr :=
  .mk (.conv .lvalue
    (.mk (.deref
      (.mk (.ptrAdd
        (.mk (.conv .arrayDecay aV false false []) tPInt .rvalue
          (posA 44))
        (.mk (.intConst 2) tInt .rvalue (posA 46)) 4 false) tPInt .rvalue (posA 45)) true) tInt .lvalue (posA 45))
    false false []) tInt .rvalue (posA 45)

def a2Body? : Option Stmt :=
  match parse' "a.c" "int a[3] = {1, 2, 3}; int f(void) { return a[2]; }" with
  | .ok p => ((p.functions.toList.find? (·.name == "f")).bind (·.body)).map (·.body)
  | .error _ => none

#guard a2Body? == some (.block #[] #[.ret (some a2E)])

/-- `a[2]` reads the integer at offset 8 of `a`'s block: the hypotheses
are the unit's declaration of `a` (for `volFree`), its block, live and
aligned to 4 with `int[3]`'s 12 bytes (`DecayOK`; the decay itself asks
no bytes, its read of `a[2]` the 4 at offset 8), and the integer
there. -/
theorem a2_val {L : Linked} {a : Act} {m : Mem} (hT : L.target = Target.x86_64_linux) {P : Program}
    {g : GlobalVar} {b : BlockId} {blk : Block} (hu : L.units[a.unit]? = some P)
    (hg : P.globals.toList.find? (·.symbol == "a") = some g) (hgt : g.type = tArr3)
    (hres : L.resolve a.unit "a" = some b) (hb : m.blocks b = some blk) (hok : DecayOK blk 12 4)
    {v : Int} (hc : cellValAt m b 8 4 true 4 = some v) :
    pureVal ⟨L, a⟩ m a2E = some v := by
  have hx : decayExtent L a m aV = (0, 4) := by
    simp [decayExtent, aV, tArr3, tInt, QualType.ty, QualType.quals, Ast.Expr.ty,
      runtimeArray, lenRuntime, arrayExtent, rowSize, objSize, scalarSize, rowAlign, hT]
    rfl
  simp only [aV] at hx
  have hok0 : DecayOK blk 0 4 := ⟨hok.1, hok.2.1, Nat.zero_le _, hok.2.2.2⟩
  have hd : ptrVal ⟨L, a⟩ m (.mk (.conv .arrayDecay aV false false []) tPInt .rvalue (posA 44)) = some (.blk b 0 .whole) := by
    simp [ptrVal, decayPtr, aV, refBlock, hres, hx, hb, hok0]
    rfl
  have hp : ptrVal ⟨L, a⟩ m (.mk (.ptrAdd (.mk (.conv .arrayDecay aV false false []) tPInt .rvalue (posA 44))
      (.mk (.intConst 2) tInt .rvalue (posA 46)) 4 false) tPInt .rvalue (posA 45)) = some (.blk b 8 .whole) := by
    have := hok.2.2.1
    simp [ptrVal.eq_5, hd, pureVal, addPtr, hb, hok.1, hok.2.1]
    omega
  have hv : volFree ⟨L, a⟩ (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay aV false false []) tPInt .rvalue (posA 44))
      (.mk (.intConst 2) tInt .rvalue (posA 46)) 4 false) tPInt .rvalue (posA 45)) true) tInt .lvalue (posA 45)) = true := by
    simp [volFree, namedObj, ptrObj, constOff, aV, hu, hg, hgt, pendAcc, constVal, subscriptObj, natIdx, tArr3,
      QualType.quals]
    rfl
  rw [a2E, pureVal.eq_3]
  have ha : accessOf L.target (L.enums a.unit) tInt = some (.int 4 true, 4) := by rw [hT]; rfl
  simp [hv, hp, ha, hc]
  rfl

/-- `return a[2];` returns the integer at offset 8 of `a`'s block. -/
theorem a2_exec {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {k : Cont} {stk : List Frame}
    (hT : L.target = Target.x86_64_linux) {P : Program} {g : GlobalVar} {b : BlockId} {blk : Block}
    (hu : L.units[a.unit]? = some P) (hg : P.globals.toList.find? (·.symbol == "a") = some g) (hgt : g.type = tArr3)
    (hres : L.resolve a.unit "a" = some b) (hb : m.blocks b = some blk) (hok : DecayOK blk 12 4)
    {v : Int} (hc : cellValAt m b 8 4 true 4 = some v) :
    Exec L E log (fun st => st = .ret (.int v) k a stk m) (.stmt (.ret (some a2E)) k a stk m) :=
  exec_ret (a2_val hT hu hg hgt hres hb hok hc) (.done rfl)

/-- `return a[2];` with `c_exec`: the read through the pointer is a
shape its screening admits (`readShape`), so it applies `exec_ret_auto`
and stops at the return. -/
theorem a2_c_exec {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {k : Cont} {stk : List Frame}
    (hT : L.target = Target.x86_64_linux) {P : Program} {g : GlobalVar} {b : BlockId} {blk : Block}
    (hu : L.units[a.unit]? = some P) (hg : P.globals.toList.find? (·.symbol == "a") = some g) (hgt : g.type = tArr3)
    (hres : L.resolve a.unit "a" = some b) (hb : m.blocks b = some blk) (hok : DecayOK blk 12 4)
    {v : Int} (hc : cellValAt m b 8 4 true 4 = some v) :
    Exec L E log (fun st => st = .ret (.int v) k a stk m) (.stmt (.ret (some a2E)) k a stk m) := by
  have hv := a2_val hT hu hg hgt hres hb hok hc
  c_exec
  all_goals (try simp only [valOf, hv, Option.getD_some])
  all_goals first | exact .done rfl | trivial


/-! ### Unary operators

`return -n;`, `return !n;` and `return ~u;`, as the frontend gives them:
unary minus and complement (`Red.unary`, `intUnary`) and logical negation
(`Red.logNot`) of an integer are `pureVal`'s. `-n` has no value when it
overflows (`n` is `INT_MIN`). -/

def posU (c : Nat) : SrcPos := { file := "u.c", line := 1, col := c, offset := c - 1 }
def tUInt : QualType := .mk (.int .uint) {} none
def rdU (x : String) (t : QualType) (c : Nat) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue (posU c)) false false []) t .rvalue (posU c)
def negE : Expr := .mk (.unary .neg (.signed 32) (rdU "n" tInt 24)) tInt .rvalue (posU 23)
def notE : Expr := .mk (.logNot (rdU "n" tInt 24)) tInt .rvalue (posU 23)
def complE : Expr := .mk (.unary .bitNot (.unsigned 32) (rdU "n" tUInt 34)) tUInt .rvalue (posU 33)

def bodyU? (src : String) : Option Stmt :=
  match parse' "u.c" src with
  | .ok p => ((p.functions.toList.find? (·.name == "f")).bind (·.body)).map (·.body)
  | .error _ => none

#guard bodyU? "int f(int n) { return -n; }" == some (.block #[] #[.ret (some negE)])
#guard bodyU? "int f(int n) { return !n; }" == some (.block #[] #[.ret (some notE)])
#guard bodyU? "unsigned f(unsigned n) { return ~n; }" == some (.block #[] #[.ret (some complE)])

/-- `-n` is the negation of `n`, when that fits `int`. -/
theorem neg_val {L : Linked} {a : Act} {m : Mem} {n : Int} (hr : readVal ⟨L, a⟩ m (.local "n") tInt = some n)
    (h0 : -2 ^ 31 < n) (h1 : n < 2 ^ 31) : pureVal ⟨L, a⟩ m negE = some (-n) := by
  have ht : intTy tInt = true := rfl
  have hf : FitsSigned 32 (-n) := ⟨by simp; omega, by simp; omega⟩
  simp [negE, rdU, pureVal, Ast.Expr.ty, ht, hr, arithIntOf, intUnary, checkS, hf]

/-- `!n` is 1 exactly when `n` is 0. -/
theorem not_val {L : Linked} {a : Act} {m : Mem} {n : Int} (hr : readVal ⟨L, a⟩ m (.local "n") tInt = some n) :
    pureVal ⟨L, a⟩ m notE = some (if n = 0 then 1 else 0) := by
  have ht : intTy tInt = true := rfl
  simp [notE, rdU, pureVal, Ast.Expr.ty, ht, hr]

/-- `~u` is `u`'s bits flipped. -/
theorem compl_val {L : Linked} {a : Act} {m : Mem} {n : Int} (hr : readVal ⟨L, a⟩ m (.local "n") tUInt = some n) :
    pureVal ⟨L, a⟩ m complE = some ((~~~(BitVec.ofInt 32 n)).toNat) := by
  have ht : intTy tUInt = true := rfl
  simp [complE, rdU, pureVal, Ast.Expr.ty, ht, hr, arithIntOf, intUnary]

/-- `-1U` wraps (C17 6.2.5p9). -/
example {L : Linked} {a : Act} {m : Mem} :
    pureVal ⟨L, a⟩ m (.mk (.unary .neg (.unsigned 32) (.mk (.intConst 1) tUInt .rvalue (posU 2))) tUInt .rvalue
      (posU 1)) = some (2 ^ 32 - 1) := rfl

/-- `~0` of a signed `int` is -1 (C17 6.5.3.3p4) in the model's 32-bit
two's complement `int` (C17 6.2.6.2p2 allows others). -/
example {L : Linked} {a : Act} {m : Mem} :
    pureVal ⟨L, a⟩ m (.mk (.unary .bitNot (.signed 32) (.mk (.intConst 0) tInt .rvalue (posU 2))) tInt .rvalue
      (posU 1)) = some (-1) := rfl

/-- `return -n;` returns `-n`. -/
theorem neg_exec {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {k : Cont} {stk : List Frame}
    {n : Int} (hr : readVal ⟨L, a⟩ m (.local "n") tInt = some n) (h0 : -2 ^ 31 < n) (h1 : n < 2 ^ 31) :
    Exec L E log (fun st => st = .ret (.int (-n)) k a stk m) (.stmt (.ret (some negE)) k a stk m) :=
  exec_ret (neg_val hr h0 h1) (.done rfl)

/-- `return !n;` with `c_exec`: logical negation is a shape its screening
admits (`pureShape`). -/
theorem not_c_exec {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {k : Cont} {stk : List Frame}
    {n : Int} (hr : readVal ⟨L, a⟩ m (.local "n") tInt = some n) :
    Exec L E log (fun st => st = .ret (.int (if n = 0 then 1 else 0)) k a stk m) (.stmt (.ret (some notE)) k a stk m) := by
  have hv := not_val (L := L) (a := a) (m := m) hr
  c_exec
  all_goals (try simp only [valOf, hv, Option.getD_some])
  all_goals first | exact .done rfl | trivial

/-- `return -n;` with `c_exec`. -/
theorem neg_c_exec {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {k : Cont} {stk : List Frame}
    {n : Int} (hr : readVal ⟨L, a⟩ m (.local "n") tInt = some n) (h0 : -2 ^ 31 < n) (h1 : n < 2 ^ 31) :
    Exec L E log (fun st => st = .ret (.int (-n)) k a stk m) (.stmt (.ret (some negE)) k a stk m) := by
  have hv := neg_val (L := L) (a := a) (m := m) hr h0 h1
  c_exec
  all_goals (try simp only [valOf, hv, Option.getD_some])
  all_goals first | exact .done rfl | trivial

/-- `-INT_MIN` overflows: it has no value. -/
def negMinE : Expr := .mk (.unary .neg (.signed 32) (lit (-2147483648) 1)) tInt .rvalue (pos 1)

theorem negMin_none {X : Ctx} {m : Mem} : pureVal X m negMinE = none := by
  simp [negMinE, lit, pureVal, Ast.Expr.ty, intTy, tInt, arithIntOf, intUnary, checkS, FitsSigned]

/-! ### A read through a pointer variable

`int f(int *p) { return *p; }`, as the frontend gives it: the read of
the pointer variable `p` (`readPtr`: its cell's whole pointer,
`ptrCellAt`), then an integer read where it points (`pureVal`'s `*p`
case, `cellValAt`), in any live object. -/

def rdP : Expr := .mk (.conv .lvalue (.mk (.var (.local "p")) tPInt .lvalue (posU 25)) false false []) tPInt .rvalue (posU 25)
def derefPE : Expr := .mk (.conv .lvalue (.mk (.deref rdP false) tInt .lvalue (posU 24)) false false []) tInt .rvalue (posU 24)

#guard bodyU? "int f(int *p) { return *p; }" == some (.block #[] #[.ret (some derefPE)])

/-- The pointer `p` holds, read whole. -/
theorem rdP_val {L : Linked} {a : Act} {m : Mem} (hT : L.target = Target.x86_64_linux) {bp : BlockId} {q : Ptr}
    (hbp : a.locals "p" = some bp) (hd : declVol ⟨L, a⟩ (.local "p") = false) (hp : ptrCellAt m bp 0 8 = some q) :
    ptrVal ⟨L, a⟩ m rdP = some q := by
  have ha : accessOf L.target (L.enums a.unit) tPInt = some (.ptr, 8) := by rw [hT]; rfl
  have ht : ptrTy tPInt = true := rfl
  simp [rdP, ptrVal, readPtr, ht, hd, refBlock, hbp, ha, hp]

/-- `*p` reads the integer where `p` points. -/
theorem derefP_val {L : Linked} {a : Act} {m : Mem} (hT : L.target = Target.x86_64_linux) {bp b off : Nat}
    {v : Int} (hbp : a.locals "p" = some bp) (hd : declVol ⟨L, a⟩ (.local "p") = false)
    (hp : ptrCellAt m bp 0 8 = some (.blk b off .whole)) (hc : cellValAt m b off 4 true 4 = some v) :
    pureVal ⟨L, a⟩ m derefPE = some v := by
  have hv : volFree ⟨L, a⟩ (.mk (.deref rdP false) tInt .lvalue (posU 24)) = true := by
    simp [volFree, namedObj, ptrObj, rdP]
  have ha : accessOf L.target (L.enums a.unit) tInt = some (.int 4 true, 4) := by rw [hT]; rfl
  rw [derefPE, pureVal.eq_3]
  simp [hv, rdP_val hT hbp hd hp, ha, hc]
  rfl

/-- `return *p;` with `c_exec`: the read of a pointer variable is a shape
its screening admits (`ptrVarShape`). -/
theorem derefP_c_exec {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {k : Cont}
    {stk : List Frame} (hT : L.target = Target.x86_64_linux) {bp b off : Nat} {v : Int}
    (hbp : a.locals "p" = some bp) (hd : declVol ⟨L, a⟩ (.local "p") = false)
    (hp : ptrCellAt m bp 0 8 = some (.blk b off .whole)) (hc : cellValAt m b off 4 true 4 = some v) :
    Exec L E log (fun st => st = .ret (.int v) k a stk m) (.stmt (.ret (some derefPE)) k a stk m) := by
  have hv := derefP_val hT hbp hd hp hc
  c_exec
  all_goals (try simp only [valOf, hv, Option.getD_some])
  all_goals first | exact .done rfl | trivial

/-! ### Conditions: pointer comparison and `&&`

`int f(int *p, int *e, int v) { while (p != e && *p != v) p++; return 0; }`,
the scan of `find` in ptrdiff.c. Its test is a condition (`condVal`):
`p != e` compares two pointers into one live block by their offsets
(`Red.ptrEq`, which records the comparison, `Observed`), and `*p != v`
is evaluated only if `p != e`. -/

def ptrRd (x : String) (c : Nat) : Expr := rdU x tPInt c
def neE : Expr := .mk (.cmp .ne .pointer (ptrRd "p" 39) (ptrRd "e" 44) false) tInt .rvalue (posU 41)
def starP : Expr :=
  .mk (.conv .lvalue (.mk (.deref (ptrRd "p" 50) false) tInt .lvalue (posU 49)) false false []) tInt .rvalue (posU 49)
def neV : Expr := .mk (.cmp .ne (.signed 32) starP (rdU "v" tInt 55) false) tInt .rvalue (posU 52)
def findC : Expr := .mk (.logAnd neE neV) tInt .rvalue (posU 46)
def incP : Stmt := .expr (.mk (.ptrIncDec false true (.mk (.var (.local "p")) tPInt .lvalue (posU 58)) 4) tPInt .rvalue (posU 59))

#guard bodyU? "int f(int *p, int *e, int v) { while (p != e && *p != v) p++; return 0; }" ==
  some (.block #[] #[.while findC incP, .ret (some (.mk (.intConst 0) tInt .rvalue (posU 70)))])

/-- A pointer variable read whole. -/
theorem ptrRd_val {L : Linked} {a : Act} {m : Mem} (hT : L.target = Target.x86_64_linux) {x : String} {c : Nat}
    {bp : BlockId} {q : Ptr} (hbp : a.locals x = some bp) (hd : declVol ⟨L, a⟩ (.local x) = false)
    (hp : ptrCellAt m bp 0 8 = some q) : ptrVal ⟨L, a⟩ m (ptrRd x c) = some q := by
  have ha : accessOf L.target (L.enums a.unit) tPInt = some (.ptr, 8) := by rw [hT]; rfl
  have ht : ptrTy tPInt = true := rfl
  simp [ptrRd, rdU, ptrVal, readPtr, ht, hd, refBlock, hbp, ha, hp]

/-- `p != e` for two pointers into one live block: their offsets differ. -/
theorem neE_val {L : Linked} {a : Act} {m : Mem} (hT : L.target = Target.x86_64_linux) {bp be b o oe : Nat}
    (hbp : a.locals "p" = some bp) (hbe : a.locals "e" = some be) (hdp : declVol ⟨L, a⟩ (.local "p") = false)
    (hde : declVol ⟨L, a⟩ (.local "e") = false) (hp : ptrCellAt m bp 0 8 = some (.blk b o .whole))
    (he : ptrCellAt m be 0 8 = some (.blk b oe .whole)) (hal : m.isAlive b) :
    condVal ⟨L, a⟩ m neE = some (if o = oe then 0 else 1) := by
  have hl : m.aliveB b = true := aliveB_iff.mpr hal
  have hne : (CmpOp.ne == CmpOp.eq) = false := rfl
  simp only [neE, condVal, ptrRd_val hT hbp hdp hp, ptrRd_val hT hbe hde he, ptrEqVal_blk_self, hl]
  by_cases h : o = oe <;> simp [h, hne]

/-- Two pointers into different blocks that the model does not keep
apart (`apartB`: both alive, strictly inside, lifetimes overlapping,
addresses apart) are outside `condVal` (their comparison may depend on
the placement, `Mem.PtrEq.unknownMay`; one past the end of one may be
the start of the other, C17 6.5.9p6). -/
theorem neE_none {L : Linked} {a : Act} {m : Mem} (hT : L.target = Target.x86_64_linux) {bp be b b' o oe : Nat}
    (hbp : a.locals "p" = some bp) (hbe : a.locals "e" = some be) (hdp : declVol ⟨L, a⟩ (.local "p") = false)
    (hde : declVol ⟨L, a⟩ (.local "e") = false) (hp : ptrCellAt m bp 0 8 = some (.blk b o .whole))
    (he : ptrCellAt m be 0 8 = some (.blk b' oe .whole)) (hb : b ≠ b') (hap : apartB m b o b' oe = false) :
    condVal ⟨L, a⟩ m neE = none := by
  simp [neE, condVal, ptrRd_val hT hbp hdp hp, ptrRd_val hT hbe hde he, ptrEqVal, hb, hap]

/-- `*p != v`. -/
theorem neV_val {L : Linked} {a : Act} {m : Mem} (hT : L.target = Target.x86_64_linux) {bp b o : Nat} {x v : Int}
    (hbp : a.locals "p" = some bp) (hdp : declVol ⟨L, a⟩ (.local "p") = false)
    (hp : ptrCellAt m bp 0 8 = some (.blk b o .whole)) (hx : cellValAt m b o 4 true 4 = some x)
    (hv : readVal ⟨L, a⟩ m (.local "v") tInt = some v) :
    pureVal ⟨L, a⟩ m neV = some (if x = v then 0 else 1) := by
  have hvf : volFree ⟨L, a⟩ (.mk (.deref (ptrRd "p" 50) false) tInt .lvalue (posU 49)) = true := by
    simp [volFree, namedObj, ptrObj, ptrRd, rdU]
  have ha : accessOf L.target (L.enums a.unit) tInt = some (.int 4 true, 4) := by rw [hT]; rfl
  have hs : pureVal ⟨L, a⟩ m starP = some x := by
    rw [starP, pureVal.eq_3]
    simp [hvf, ptrRd_val hT hbp hdp hp, ha, hx]
    rfl
  have hr : pureVal ⟨L, a⟩ m (rdU "v" tInt 55) = some v := hv
  have hti : intTy tInt = true := rfl
  rw [neV, pureVal.eq_7]
  simp only [Ast.Expr.ty, starP, rdU, hti, cmpIsInt, Bool.and_self, ↓reduceIte]
  rw [← starP, ← rdU, hs, hr]
  by_cases h : x = v <;> simp [h, cmpNum]

/-- **The test of the scan**: 0 at the end, else whether `*p` is not `v`
(`*p` is read only before the end). -/
theorem findC_val {L : Linked} {a : Act} {m : Mem} (hT : L.target = Target.x86_64_linux) {bp be b o oe : Nat}
    {x v : Int} (hbp : a.locals "p" = some bp) (hbe : a.locals "e" = some be)
    (hdp : declVol ⟨L, a⟩ (.local "p") = false) (hde : declVol ⟨L, a⟩ (.local "e") = false)
    (hp : ptrCellAt m bp 0 8 = some (.blk b o .whole)) (he : ptrCellAt m be 0 8 = some (.blk b oe .whole)) (hal : m.isAlive b)
    (hx : o ≠ oe → cellValAt m b o 4 true 4 = some x) (hv : readVal ⟨L, a⟩ m (.local "v") tInt = some v) :
    condVal ⟨L, a⟩ m findC = some (if o = oe then 0 else if x = v then 0 else 1) := by
  have hn := neE_val hT hbp hbe hdp hde hp he hal
  by_cases h : o = oe
  · simp [findC, condVal, hn, h]
  · have hw := condVal_of_pureVal (neV_val hT hbp hdp hp (hx h) hv)
    simp only [findC, condVal, hn, h, ite_false, hw]
    by_cases h' : x = v <;> simp [h']

/-- **`c_exec` runs the scan's test** (`exec_whileC_auto`): it leaves the
two branches, each in an observed memory. -/
theorem find_while_c_exec {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {a : Act} {m : Mem}
    {k : Cont} {stk : List Frame} (hv : (condVal ⟨L, a⟩ m findC).isSome)
    (ht : ∀ m', Observed m m' → Exec L E log Q (.stmt incP (.loopWhile findC incP k) a stk m'))
    (hf : ∀ m', Observed m m' → Exec L E log Q (.stmt .null k a stk m')) :
    Exec L E log Q (.stmt (.while findC incP) k a stk m) := by
  c_exec
  all_goals first | exact ht _ ‹_› | exact hf _ ‹_›

def retNe : Expr := .mk (.cmp .ne .pointer (ptrRd "p" 32) (ptrRd "q" 37) false) tInt .rvalue (posU 34)

#guard bodyU? "int f(int *p, int *q) { return p != q; }" == some (.block #[] #[.ret (some retNe)])

/-- `return p != q;` for `q` one `int` past `p` in one block
returns 1 (`exec_retC_auto`). -/
theorem retNe_c_exec {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {k : Cont}
    {stk : List Frame} (hT : L.target = Target.x86_64_linux) {bp bq b o : Nat}
    (hbp : a.locals "p" = some bp) (hbq : a.locals "q" = some bq) (hdp : declVol ⟨L, a⟩ (.local "p") = false)
    (hdq : declVol ⟨L, a⟩ (.local "q") = false) (hp : ptrCellAt m bp 0 8 = some (.blk b o .whole))
    (hq : ptrCellAt m bq 0 8 = some (.blk b (o + 4) .whole)) (hal : m.isAlive b) :
    Exec L E log (fun st => ∃ m', st = .ret (.int 1) k a stk m')
      (.stmt (.ret (some retNe)) k a stk m) := by
  have hv : condVal ⟨L, a⟩ m retNe = some 1 := by
    have hl : m.aliveB b = true := aliveB_iff.mpr hal
    have hne : (CmpOp.ne == CmpOp.eq) = false := rfl
    simp [retNe, condVal, ptrRd_val hT hbp hdp hp, ptrRd_val hT hbq hdq hq, hl, hne]
  c_exec
  all_goals first | exact .done ⟨_, by rw [cvalOf_eq hv]⟩ | simp [hv]

/-! ### Skipped right operands, `||` and `!` over conditions

`return p != q && p++;` and `return p == q || p++;` for `p` and `q`
equal: the right operand, outside `condVal`'s forms, is not evaluated
(C17 6.5.13p4, 6.5.14p4), so `c_exec` takes the condition rule and `p`
is not incremented. `return !(p == q || n);` skips `n` when `p == q`. -/

def incPU (c : Nat) : Expr :=
  .mk (.ptrIncDec false true (.mk (.var (.local "p")) tPInt .lvalue (posU c)) 4) tPInt .rvalue (posU (c + 1))
def andInc : Expr :=
  .mk (.logAnd (.mk (.cmp .ne .pointer (ptrRd "p" 32) (ptrRd "q" 37) false) tInt .rvalue (posU 34)) (incPU 42))
    tInt .rvalue (posU 39)
def orInc : Expr :=
  .mk (.logOr (.mk (.cmp .eq .pointer (ptrRd "p" 32) (ptrRd "q" 37) false) tInt .rvalue (posU 34)) (incPU 42))
    tInt .rvalue (posU 39)
def eqPQ : Expr := .mk (.cmp .eq .pointer (ptrRd "p" 41) (ptrRd "q" 46) false) tInt .rvalue (posU 43)
def notOr : Expr := .mk (.logNot (.mk (.logOr eqPQ (rdU "n" tInt 51)) tInt .rvalue (posU 48))) tInt .rvalue (posU 39)

#guard bodyU? "int f(int *p, int *q) { return p != q && p++; }" == some (.block #[] #[.ret (some andInc)])
#guard bodyU? "int f(int *p, int *q) { return p == q || p++; }" == some (.block #[] #[.ret (some orInc)])
#guard bodyU? "int f(int *p, int *q, int n) { return !(p == q || n); }" == some (.block #[] #[.ret (some notOr)])

/-- **`return p != q && p++;` returns 0** for equal `p` and `q`, the
increment skipped: the memory returned in only observes the first
(`Observed`), so `p`'s cell is unchanged. -/
theorem andInc_c_exec {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {k : Cont}
    {stk : List Frame} (hT : L.target = Target.x86_64_linux) {bp bq b o : Nat}
    (hbp : a.locals "p" = some bp) (hbq : a.locals "q" = some bq) (hdp : declVol ⟨L, a⟩ (.local "p") = false)
    (hdq : declVol ⟨L, a⟩ (.local "q") = false) (hp : ptrCellAt m bp 0 8 = some (.blk b o .whole))
    (hq : ptrCellAt m bq 0 8 = some (.blk b o .whole)) (hal : m.isAlive b) :
    Exec L E log (fun st => ∃ m', Observed m m' ∧ st = .ret (.int 0) k a stk m')
      (.stmt (.ret (some andInc)) k a stk m) := by
  have hv : condVal ⟨L, a⟩ m andInc = some 0 := by
    have hl : m.aliveB b = true := aliveB_iff.mpr hal
    have hne : (CmpOp.ne == CmpOp.eq) = false := rfl
    simp [andInc, condVal, ptrRd_val hT hbp hdp hp, ptrRd_val hT hbq hdq hq, hl, hne]
  c_exec
  all_goals first | exact .done ⟨_, ‹_›, by rw [cvalOf_eq hv]⟩ | simp [hv]

/-- **`return p == q || p++;` returns 1** for equal `p` and `q`, the
increment skipped (the memory only observed, as for `&&`). -/
theorem orInc_c_exec {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {k : Cont}
    {stk : List Frame} (hT : L.target = Target.x86_64_linux) {bp bq b o : Nat}
    (hbp : a.locals "p" = some bp) (hbq : a.locals "q" = some bq) (hdp : declVol ⟨L, a⟩ (.local "p") = false)
    (hdq : declVol ⟨L, a⟩ (.local "q") = false) (hp : ptrCellAt m bp 0 8 = some (.blk b o .whole))
    (hq : ptrCellAt m bq 0 8 = some (.blk b o .whole)) (hal : m.isAlive b) :
    Exec L E log (fun st => ∃ m', Observed m m' ∧ st = .ret (.int 1) k a stk m')
      (.stmt (.ret (some orInc)) k a stk m) := by
  have hv : condVal ⟨L, a⟩ m orInc = some 1 := by
    have hl : m.aliveB b = true := aliveB_iff.mpr hal
    have heq : (CmpOp.eq == CmpOp.eq) = true := rfl
    simp [orInc, condVal, ptrRd_val hT hbp hdp hp, ptrRd_val hT hbq hdq hq, hl, heq]
  c_exec
  all_goals first | exact .done ⟨_, ‹_›, by rw [cvalOf_eq hv]⟩ | simp [hv]

/-- `!(p == q || n)`: 0 for equal pointers (`n` not read), else `!n`. -/
theorem notOr_val {L : Linked} {a : Act} {m : Mem} (hT : L.target = Target.x86_64_linux) {bp bq b o₁ o₂ : Nat}
    {n : Int} (hbp : a.locals "p" = some bp) (hbq : a.locals "q" = some bq)
    (hdp : declVol ⟨L, a⟩ (.local "p") = false) (hdq : declVol ⟨L, a⟩ (.local "q") = false)
    (hp : ptrCellAt m bp 0 8 = some (.blk b o₁ .whole)) (hq : ptrCellAt m bq 0 8 = some (.blk b o₂ .whole)) (hal : m.isAlive b)
    (hn : o₁ ≠ o₂ → readVal ⟨L, a⟩ m (.local "n") tInt = some n) :
    condVal ⟨L, a⟩ m notOr = some (if o₁ = o₂ then 0 else if n = 0 then 1 else 0) := by
  have hl : m.aliveB b = true := aliveB_iff.mpr hal
  have heq : (CmpOp.eq == CmpOp.eq) = true := rfl
  by_cases h : o₁ = o₂
  · simp [notOr, eqPQ, condVal, ptrRd_val hT hbp hdp hp, ptrRd_val hT hbq hdq hq, hl, h, heq]
  · have hr : condVal ⟨L, a⟩ m (rdU "n" tInt 51) = some n := condVal_of_pureVal (hn h)
    have hb : (o₁ == o₂) = false := by simpa using h
    simp only [notOr, eqPQ, condVal, ptrRd_val hT hbp hdp hp, ptrRd_val hT hbq hdq hq, ptrEqVal_blk_self, hl, h, hr, heq,
      hb]
    by_cases h' : n = 0 <;> simp [h']

/-- **`return !(p == q || n);` returns 0** for equal `p` and `q`,
whatever `n` (`c_exec` through `!` and `||`). -/
theorem notOr_c_exec {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {k : Cont}
    {stk : List Frame} (hT : L.target = Target.x86_64_linux) {bp bq b o : Nat}
    (hbp : a.locals "p" = some bp) (hbq : a.locals "q" = some bq) (hdp : declVol ⟨L, a⟩ (.local "p") = false)
    (hdq : declVol ⟨L, a⟩ (.local "q") = false) (hp : ptrCellAt m bp 0 8 = some (.blk b o .whole))
    (hq : ptrCellAt m bq 0 8 = some (.blk b o .whole)) (hal : m.isAlive b) :
    Exec L E log (fun st => ∃ m', st = .ret (.int 0) k a stk m') (.stmt (.ret (some notOr)) k a stk m) := by
  have hv : condVal ⟨L, a⟩ m notOr = some 0 := by
    simpa using notOr_val (n := 0) hT hbp hbq hdp hdq hp hq hal (fun h => absurd rfl h)
  c_exec
  all_goals first | exact .done ⟨_, by rw [cvalOf_eq hv]⟩ | simp [hv]

/-! ### Pointer subtraction

`long f(int *p, int *q) { return p - q; }`: the element distance of two
pointers into one live object (`Red.ptrDiff`, C17 6.5.6p9), a pure
expression (`pureVal`). -/

def tLong : QualType := .mk (.int .long) {} none
def subPQ : Expr := .mk (.ptrDiff (ptrRd "p" 33) (ptrRd "q" 37) 4) tLong .rvalue (posU 35)

#guard bodyU? "long f(int *p, int *q) { return p - q; }" == some (.block #[] #[.ret (some subPQ)])

/-- `p - q` for `p` and `q` into one live object, a whole number of
`int`s apart, is that number. -/
theorem subPQ_val {L : Linked} {a : Act} {m : Mem} (hT : L.target = Target.x86_64_linux) {bp bq b o₁ o₂ : Nat}
    (hbp : a.locals "p" = some bp) (hbq : a.locals "q" = some bq) (hdp : declVol ⟨L, a⟩ (.local "p") = false)
    (hdq : declVol ⟨L, a⟩ (.local "q") = false) (hp : ptrCellAt m bp 0 8 = some (.blk b o₁ .whole))
    (hq : ptrCellAt m bq 0 8 = some (.blk b o₂ .whole)) (hl : m.isLiveObject b) (hd : ((o₁ : Int) - o₂) % 4 = 0)
    (hr : InRange L.target .long (((o₁ : Int) - o₂) / 4)) :
    pureVal ⟨L, a⟩ m subPQ = some (((o₁ : Int) - o₂) / 4) := by
  have hty : tLong.ty = .int .long := rfl
  simp [subPQ, hty, pureVal, ptrRd_val hT hbp hdp hp, ptrRd_val hT hbq hdq hq, ptrDiffVal,
    liveObjB_iff.mpr hl, hd, hr]

/-- Pointers into different blocks have no difference (C17 6.5.6p9). -/
theorem subPQ_none {L : Linked} {a : Act} {m : Mem} (hT : L.target = Target.x86_64_linux) {bp bq b b' o₁ o₂ : Nat}
    (hbp : a.locals "p" = some bp) (hbq : a.locals "q" = some bq) (hdp : declVol ⟨L, a⟩ (.local "p") = false)
    (hdq : declVol ⟨L, a⟩ (.local "q") = false) (hp : ptrCellAt m bp 0 8 = some (.blk b o₁ .whole))
    (hq : ptrCellAt m bq 0 8 = some (.blk b' o₂ .whole)) (hb : b ≠ b') :
    pureVal ⟨L, a⟩ m subPQ = none := by
  have hty : tLong.ty = .int .long := rfl
  simp [subPQ, hty, pureVal, ptrRd_val hT hbp hdp hp, ptrRd_val hT hbq hdq hq, ptrDiffVal, hb]

/-- The other refusals of `ptrDiffVal`: a common block that is no live
object (C17 6.2.4p2), a byte distance no multiple of the element size,
and a quotient outside the result type (C17 6.5.6p9). -/
example {m : Mem} {b : BlockId} (hd : liveObjB m b = false) :
    ptrDiffVal .x86_64_linux m .long 4 (.blk b 8 .whole) (.blk b 0 .whole) = none := by
  simp [ptrDiffVal, hd]

example {m : Mem} {b : BlockId} : ptrDiffVal .x86_64_linux m .long 4 (.blk b 2 .whole) (.blk b 0 .whole) = none := by
  simp [ptrDiffVal]

example {m : Mem} {b : BlockId} : ptrDiffVal .x86_64_linux m .long 1 (.blk b (2 ^ 63) .whole) (.blk b 0 .whole) = none := by
  have : ¬ InRange .x86_64_linux .long ((((2 ^ 63 : Nat) : Int) - ((0 : Nat) : Int)) / ((1 : Nat) : Int)) := by
    decide
  simp only [ptrDiffVal, ite_eq_right_iff]
  exact fun h => absurd h.2.2.2.2 this

/-- **`c_exec` runs `return p - q;`** for `p` two `int`s past `q`: it
returns 2. -/
theorem subPQ_c_exec {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {k : Cont}
    {stk : List Frame} (hT : L.target = Target.x86_64_linux) {bp bq b o : Nat}
    (hbp : a.locals "p" = some bp) (hbq : a.locals "q" = some bq) (hdp : declVol ⟨L, a⟩ (.local "p") = false)
    (hdq : declVol ⟨L, a⟩ (.local "q") = false) (hp : ptrCellAt m bp 0 8 = some (.blk b (o + 8) .whole))
    (hq : ptrCellAt m bq 0 8 = some (.blk b o .whole)) (hl : m.isLiveObject b) :
    Exec L E log (fun st => st = .ret (.int 2) k a stk m) (.stmt (.ret (some subPQ)) k a stk m) := by
  have h2 : (((o + 8 : Nat) : Int) - (o : Nat)) / 4 = 2 := by omega
  have hr : InRange L.target .long ((((o + 8 : Nat) : Int) - (o : Nat)) / 4) := by
    rw [hT, h2]; decide
  have hv := subPQ_val hT hbp hbq hdp hdq hp hq hl (by omega) hr
  rw [h2] at hv
  c_exec
  all_goals (try simp only [valOf, hv, Option.getD_some])
  all_goals first | exact .done rfl | trivial

/-! ### A `for` loop

`int tf(int n) { int s = 0; for (; n > 0; n = n - 1) s = s + 2; return s; }`,
as the frontend gives it, proved with the `for` rules. -/

def posF (c : Nat) : SrcPos := { file := "tf.c", line := 1, col := c, offset := c - 1 }
def varF (x : String) (c : Nat) : Expr := .mk (.var (.local x)) tInt .lvalue (posF c)
def rdF (x : String) (c : Nat) : Expr := .mk (.conv .lvalue (varF x c) false false []) tInt .rvalue (posF c)
def litF (v : Int) (c : Nat) : Expr := .mk (.intConst v) tInt .rvalue (posF c)
def condF : Expr := .mk (.cmp .gt (.signed 32) (rdF "n" 35) (litF 0 39) false) tInt .rvalue (posF 37)
def subF : Expr := .mk (.arith .sub (.signed 32) (rdF "n" 46) (litF 1 50) false) tInt .rvalue (posF 48)
def stepF : Expr := .mk (.assign (varF "n" 42) subF) tInt .rvalue (posF 44)
def addF : Expr := .mk (.arith .add (.signed 32) (rdF "s" 57) (litF 2 61) false) tInt .rvalue (posF 59)
def bodyF : Stmt := .expr (.mk (.assign (varF "s" 53) addF) tInt .rvalue (posF 55))
def tfStmt : Stmt :=
  .block #["s"] #[.init "s" #[.store #[] (litF 0 25)], .for (some condF) (some stepF) bodyF .none, .ret (some (rdF "s" 71))]
def lvSF : LocalVar := { name := "s", source := "s", type := tInt, align := 4, loc := posF 21 }
def lvNF : LocalVar := { name := "n", source := "n", type := tInt, align := 4, loc := posF 12 }
def tfBody : FunctionBody := { params := #[{ var := lvNF, incoming := tInt }], locals := #[lvSF], body := tfStmt }

#guard (match parse' "tf.c" "int tf(int n) { int s = 0; for (; n > 0; n = n - 1) s = s + 2; return s; }" with
  | .ok p => (p.functions.toList.find? (·.name == "tf")).bind (·.body)
  | .error _ => none) == some tfBody

theorem tf_exec {L : Linked} {E : EnvSpec} {log : List Event} (hT : L.target = Target.x86_64_linux) {a : Act}
    (hb : a.body = tfBody) {bn : BlockId} (hn : a.locals "n" = some bn) {m : Mem} {N : Int}
    (hN : cellVal m bn 4 true 4 = some N) (h0 : 0 ≤ N) (hmax : 2 * N < 2 ^ 31) (hfresh : bn ≠ m.next)
    {a' m' bs} (hroom : AllocLocals L a m ["s"] a' m' bs) {k : Cont} {stk : List Frame} :
    Exec L E log (fun st => ∃ k' a'' m'', st = .ret (.int (2 * N)) k' a'' stk m'') (.stmt tfStmt k a stk m) := by
  refine exec_block hroom ?_
  obtain ⟨lv, sz, hlv, hsz, rfl, rfl, rfl⟩ := allocLocals_one hroom
  have hlv' : lv = lvSF := by simp [Act.localVar, hb, tfBody, lvNF, lvSF] at hlv; exact hlv.symm
  subst hlv'
  change objSize _ _ _ tInt.ty = _ at hsz
  rw [hsize hT] at hsz; cases hsz
  refine exec_nullSeq ?_
  refine exec_init (b := m.next) (lv := lvSF) (by simp [Act.bind]) (by simpa [Act.localVar, Act.bind] using hlv)
    rfl rfl (hacc hT) rfl ?_ (v := 0) rfl ?_
  · exact cellAt_alloc (m := m) (size := 4) (align := 4) (by decide) (by decide) (by decide) (by decide) (tyVolFree_declared rfl rfl) (tyConstFree_declared rfl rfl)
  refine exec_nullSeq ?_
  have hdS : declVol ⟨L, a.bind "s" m.next⟩ (.local "s") = false := by
    simp [declVol, Act.localVar, Act.bind, hb, tfBody, lvSF, lvNF, tInt]; rfl
  have hdN : declVol ⟨L, a.bind "s" m.next⟩ (.local "n") = false := by
    simp [declVol, Act.localVar, Act.bind, hb, tfBody, lvSF, lvNF, tInt]; rfl
  have hbS : refBlock ⟨L, a.bind "s" m.next⟩ (.local "s") = some m.next := by simp [refBlock, Act.bind]
  have hbN : refBlock ⟨L, a.bind "s" m.next⟩ (.local "n") = some bn := by simp [refBlock, Act.bind, hn]
  have hrS : ∀ mm, readVal ⟨L, a.bind "s" m.next⟩ mm (.local "s") tInt = cellVal mm m.next 4 true 4 :=
    fun mm => readVal_eq rfl hdS hbS (hacc hT)
  have hrN : ∀ mm, readVal ⟨L, a.bind "s" m.next⟩ mm (.local "n") tInt = cellVal mm bn 4 true 4 :=
    fun mm => readVal_eq rfl hdN hbN (hacc hT)
  have hit : intTy tInt = true := rfl
  refine exec_loopFor (Inv bn m.next N) (Var bn) ?_ _ ?_
  · rintro mm ⟨i, hi0, hiN, hci, hcs⟩
    refine exec_for (x := if 0 < i then 1 else 0) ?_ ?_ ?_
    · simp [condF, rdF, litF, varF, pureVal, hrN, hci, hit, Ast.Expr.ty, cmpIsInt, cmpNum]
    · intro hx
      have hi : 0 < i := if h : 0 < i then h else by simp [h] at hx
      have hcS : CellAt mm m.next 4 4 := cellAt_of_cellVal hcs
      have hcN : CellAt mm bn 4 4 := cellAt_of_cellVal hci
      refine exec_assignStmt (b := m.next) (n := 4) (s := true) (al := 4) (v := 2 * (N - i) + 2)
        ⟨⟨_, _, _, rfl, hbS, hit, hdS, hacc hT⟩, hcS, ?_⟩ ?_
      · simp [addF, rdF, litF, varF, pureVal, hrS, hcs, hit, Ast.Expr.ty, arithIntOf]
        exact intArith_add_signed ⟨by simp; omega, by simp; omega⟩
      refine exec_nullForAssign (b := bn) (n := 4) (s := true) (al := 4) (v := i - 1)
        ⟨⟨_, _, _, rfl, hbN, hit, hdN, hacc hT⟩, cellAt_storeMem_ne hfresh hcN, ?_⟩
        (.done (.inr ⟨_, rfl, ⟨i - 1, by omega, by omega, ?_, ?_⟩, ?_⟩))
      · simp [subF, rdF, litF, varF, pureVal, hrN, cellVal_storeMem_ne hfresh, hci, hit, Ast.Expr.ty, arithIntOf]
        exact intArith_sub_signed ⟨by simp; omega, by simp; omega⟩
      · rw [cellVal_storeMem' (cellAt_storeMem_ne hfresh hcN), wrap4 (by omega) (by omega)]
      · rw [cellVal_storeMem_ne hfresh.symm, cellVal_storeMem' hcS, wrap4 (by omega) (by omega)]
        congr 1; omega
      · simp only [Var]
        rw [cellVal_storeMem' (cellAt_storeMem_ne hfresh hcN), wrap4 (by omega) (by omega), hci]
        simp; omega
    · intro hx
      have hi : i = 0 := by
        have : ¬ 0 < i := fun h => by simp [h] at hx
        omega
      subst hi
      refine exec_nullSeq (exec_ret (x := 2 * N) ?_ (.done (.inl ⟨_, _, _, rfl⟩)))
      simp [rdF, varF, pureVal, hrS, hcs]
  · have hcA : CellAt (m.alloc 4 (localAlign L.target (L.comps a.unit) (L.enums a.unit) lvSF)
        (L.declTy a.unit lvSF.type) (.object true) Owner.unit (regLikeIn a.body lvSF)).1
        m.next 4 4 :=
      cellAt_alloc (m := m) (size := 4) (align := 4) (by decide) (by decide) (by decide) (by decide) (tyVolFree_declared rfl rfl) (tyConstFree_declared rfl rfl)
    refine ⟨N, h0, Int.le_refl N, ?_, ?_⟩
    · rw [cellVal_storeMem_ne hfresh, cellVal_alloc_ne hfresh, hN]
    · rw [cellVal_storeMem' hcA, wrap4 (by decide) (by decide)]; simp


/-- `tf` again, with `c_exec`. -/
theorem tf_c_exec {L : Linked} {E : EnvSpec} {log : List Event} (hT : L.target = Target.x86_64_linux) {a : Act}
    (hb : a.body = tfBody) {bn : BlockId} (hn : a.locals "n" = some bn) {m : Mem} {N : Int}
    (hN : cellVal m bn 4 true 4 = some N) (h0 : 0 ≤ N) (hmax : 2 * N < 2 ^ 31) (hfresh : bn ≠ m.next)
    {a' m' bs} (hroom : AllocLocals L a m ["s"] a' m' bs) {k : Cont} {stk : List Frame} :
    Exec L E log (fun st => ∃ k' a'' m'', st = .ret (.int (2 * N)) k' a'' stk m'') (.stmt tfStmt k a stk m) := by
  have hroom' := hroom
  obtain ⟨lv, sz, hlv, hsz, rfl, rfl, rfl⟩ := allocLocals_one hroom'
  have hlv' : lv = lvSF := by simp [Act.localVar, hb, tfBody, lvNF, lvSF] at hlv; exact hlv.symm
  subst hlv'
  change objSize _ _ _ tInt.ty = _ at hsz
  rw [hsize hT] at hsz; cases hsz
  have hdS : declVol ⟨L, a.bind "s" m.next⟩ (.local "s") = false := by
    simp [declVol, Act.localVar, Act.bind, hb, tfBody, lvSF, lvNF, tInt]; rfl
  have hdN : declVol ⟨L, a.bind "s" m.next⟩ (.local "n") = false := by
    simp [declVol, Act.localVar, Act.bind, hb, tfBody, lvSF, lvNF, tInt]; rfl
  have hbS : refBlock ⟨L, a.bind "s" m.next⟩ (.local "s") = some m.next := by simp [refBlock, Act.bind]
  have hbN : refBlock ⟨L, a.bind "s" m.next⟩ (.local "n") = some bn := by simp [refBlock, Act.bind, hn]
  have hrS : ∀ mm, readVal ⟨L, a.bind "s" m.next⟩ mm (.local "s") tInt = cellVal mm m.next 4 true 4 :=
    fun mm => readVal_eq rfl hdS hbS (hacc hT)
  have hrN : ∀ mm, readVal ⟨L, a.bind "s" m.next⟩ mm (.local "n") tInt = cellVal mm bn 4 true 4 :=
    fun mm => readVal_eq rfl hdN hbN (hacc hT)
  have hA : accessOf L.target (L.enums a.unit) tInt = some (.int 4 true, 4) := hacc hT
  have hcA : CellAt (m.alloc 4 (localAlign L.target (L.comps a.unit) (L.enums a.unit) lvSF)
      (L.declTy a.unit lvSF.type) (.object true) Owner.unit (regLikeIn a.body lvSF)).1
      m.next 4 4 :=
    cellAt_alloc (m := m) (size := 4) (align := 4) (by decide) (by decide) (by decide) (by decide) (tyVolFree_declared rfl rfl) (tyConstFree_declared rfl rfl)
  c_exec using loop "for" (inv := Inv bn m.next N) (variant := Var bn)
  · rintro mm ⟨i, hi0, hiN, hci, hcs⟩
    have hcS : CellAt mm m.next 4 4 := cellAt_of_cellVal hcs
    have hcN : CellAt mm bn 4 4 := cellAt_of_cellVal hci
    have hit : intTy tInt = true := rfl
    have hadd : 0 < i → intArith .add true 32 (2 * (N - i)) 2 = some (2 * (N - i) + 2) := fun _ =>
      intArith_add_signed ⟨by simp; omega, by simp; omega⟩
    have hsub : intArith .sub true 32 i 1 = some (i - 1) := intArith_sub_signed ⟨by simp; omega, by simp; omega⟩
    have hv1 : 0 < i → valOf L (a.bind "s" m.next) mm addF = 2 * (N - i) + 2 := fun h => by
      simp [valOf, addF, rdF, litF, varF, pureVal, hrS, hcs, hit, Ast.Expr.ty, arithIntOf, hadd h]
    have hv2 : ∀ v, valOf L (a.bind "s" m.next) (storeMem mm m.next 4 v) subF = i - 1 := fun v => by
      simp [valOf, subF, rdF, litF, varF, pureVal, hrN, hci, hit, Ast.Expr.ty, arithIntOf, hsub,
        cellVal_storeMem_ne hfresh]
    c_exec (names := [hpos, hzero])
    all_goals try simp [valOf, condF, rdF, litF, varF, pureVal, hrN, hci, hit, Ast.Expr.ty, cmpIsInt, cmpNum] at hpos
    all_goals try simp [valOf, condF, rdF, litF, varF, pureVal, hrN, hci, hit, Ast.Expr.ty, cmpIsInt, cmpNum] at hzero
    · have hi : i = 0 := by omega
      subst hi
      have hv : valOf L (a.bind "s" m.next) mm (rdF "s" 71) = 2 * N := by simp [valOf, rdF, varF, pureVal, hrS, hcs]
      rw [hv]; exact .done (.inl ⟨_, _, _, rfl⟩)
    · simp [condF, rdF, litF, varF, pureVal, hrN, hci, hit, Ast.Expr.ty, cmpIsInt, cmpNum]
    · simp [addF, rdF, litF, varF, pureVal, hrS, hcs, hit, Ast.Expr.ty, arithIntOf, hadd hpos]
    · exact cellAt_storeMem_ne hfresh hcN
    · simp [subF, rdF, litF, varF, pureVal, hrN, hci, hit, Ast.Expr.ty, arithIntOf, hsub, cellVal_storeMem_ne hfresh]
    · have hcN' : CellAt (storeMem mm m.next 4 (2 * (N - i) + 2)) bn 4 4 := cellAt_storeMem_ne hfresh hcN
      rw [hv1 hpos, hv2]
      refine ⟨i - 1, by omega, by omega, ?_, ?_⟩
      · rw [cellVal_storeMem' hcN', wrap4 (by omega) (by omega)]
      · rw [cellVal_storeMem_ne hfresh.symm, cellVal_storeMem' hcS, wrap4 (by omega) (by omega)]
        congr 1; omega
    · have hcN' : CellAt (storeMem mm m.next 4 (2 * (N - i) + 2)) bn 4 4 := cellAt_storeMem_ne hfresh hcN
      rw [hv1 hpos, hv2]
      simp only [Var]
      rw [cellVal_storeMem' hcN', wrap4 (by omega) (by omega), hci]
      simp; omega
    · simp [rdF, varF, pureVal, hrS, hcs]
  · rw [show ∀ mm, valOf L (a.bind "s" m.next) mm (litF 0 25) = 0 from fun _ => rfl]
    refine ⟨N, h0, Int.le_refl N, ?_, ?_⟩
    · rw [cellVal_storeMem_ne hfresh, cellVal_alloc_ne hfresh, hN]
    · rw [cellVal_storeMem' hcA, wrap4 (by decide) (by decide)]; simp


/-! ### `++` and `--`

`int tc(int n) { int s = 0; for (; n > 0; n--) ++s; return s; }`, as the
frontend gives it, proved with `c_exec`: a postfix decrement as the `for`
step and a prefix increment as the body. -/

def posC (c : Nat) : SrcPos := { file := "tc.c", line := 1, col := c, offset := c - 1 }
def varC (x : String) (c : Nat) : Expr := .mk (.var (.local x)) tInt .lvalue (posC c)
def rdC (x : String) (c : Nat) : Expr := .mk (.conv .lvalue (varC x c) false false []) tInt .rvalue (posC c)
def litC (v : Int) (c : Nat) : Expr := .mk (.intConst v) tInt .rvalue (posC c)
def condC : Expr := .mk (.cmp .gt (.signed 32) (rdC "n" 35) (litC 0 39) false) tInt .rvalue (posC 37)
def stepC : Expr := .mk (.incDec false false (varC "n" 42) (.signed 32) tInt false) tInt .rvalue (posC 43)
def bodyC : Stmt := .expr (.mk (.incDec true true (varC "s" 49) (.signed 32) tInt false) tInt .rvalue (posC 47))
def tcStmt : Stmt :=
  .block #["s"] #[.init "s" #[.store #[] (litC 0 25)], .for (some condC) (some stepC) bodyC .none,
    .ret (some (rdC "s" 59))]
def lvSC : LocalVar := { name := "s", source := "s", type := tInt, align := 4, loc := posC 21 }
def lvNC : LocalVar := { name := "n", source := "n", type := tInt, align := 4, loc := posC 12 }
def tcBody : FunctionBody := { params := #[{ var := lvNC, incoming := tInt }], locals := #[lvSC], body := tcStmt }

#guard (match parse' "tc.c" "int tc(int n) { int s = 0; for (; n > 0; n--) ++s; return s; }" with
  | .ok p => (p.functions.toList.find? (·.name == "tc")).bind (·.body)
  | .error _ => none) == some tcBody

/-- The invariant of `tc`'s loop: `n` is some `i` between 0 and `N`, and
`s` is `N - i`. -/
def InvC (bn bs : BlockId) (N : Int) (m : Mem) : Prop :=
  ∃ i, 0 ≤ i ∧ i ≤ N ∧ cellVal m bn 4 true 4 = some i ∧ cellVal m bs 4 true 4 = some (N - i)

theorem tc_c_exec {L : Linked} {E : EnvSpec} {log : List Event} (hT : L.target = Target.x86_64_linux) {a : Act}
    (hb : a.body = tcBody) {bn : BlockId} (hn : a.locals "n" = some bn) {m : Mem} {N : Int}
    (hN : cellVal m bn 4 true 4 = some N) (h0 : 0 ≤ N) (hmax : N < 2 ^ 31) (hfresh : bn ≠ m.next)
    {a' m' bs} (hroom : AllocLocals L a m ["s"] a' m' bs) {k : Cont} {stk : List Frame} :
    Exec L E log (fun st => ∃ k' a'' m'', st = .ret (.int N) k' a'' stk m'') (.stmt tcStmt k a stk m) := by
  have hroom' := hroom
  obtain ⟨lv, sz, hlv, hsz, rfl, rfl, rfl⟩ := allocLocals_one hroom'
  have hlv' : lv = lvSC := by simp [Act.localVar, hb, tcBody, lvNC, lvSC] at hlv; exact hlv.symm
  subst hlv'
  change objSize _ _ _ tInt.ty = _ at hsz
  rw [hsize hT] at hsz; cases hsz
  have hdS : declVol ⟨L, a.bind "s" m.next⟩ (.local "s") = false := by
    simp [declVol, Act.localVar, Act.bind, hb, tcBody, lvSC, lvNC, tInt]; rfl
  have hdN : declVol ⟨L, a.bind "s" m.next⟩ (.local "n") = false := by
    simp [declVol, Act.localVar, Act.bind, hb, tcBody, lvSC, lvNC, tInt]; rfl
  have hbS : refBlock ⟨L, a.bind "s" m.next⟩ (.local "s") = some m.next := by simp [refBlock, Act.bind]
  have hbN : refBlock ⟨L, a.bind "s" m.next⟩ (.local "n") = some bn := by simp [refBlock, Act.bind, hn]
  have hrS : ∀ mm, readVal ⟨L, a.bind "s" m.next⟩ mm (.local "s") tInt = cellVal mm m.next 4 true 4 :=
    fun mm => readVal_eq rfl hdS hbS (hacc hT)
  have hrN : ∀ mm, readVal ⟨L, a.bind "s" m.next⟩ mm (.local "n") tInt = cellVal mm bn 4 true 4 :=
    fun mm => readVal_eq rfl hdN hbN (hacc hT)
  have hA : accessOf L.target (L.enums a.unit) tInt = some (.int 4 true, 4) := hacc hT
  have hcA : CellAt (m.alloc 4 (localAlign L.target (L.comps a.unit) (L.enums a.unit) lvSC)
      (L.declTy a.unit lvSC.type) (.object true) Owner.unit (regLikeIn a.body lvSC)).1
      m.next 4 4 :=
    cellAt_alloc (m := m) (size := 4) (align := 4) (by decide) (by decide) (by decide) (by decide) (tyVolFree_declared rfl rfl) (tyConstFree_declared rfl rfl)
  c_exec using loop "for" (inv := InvC bn m.next N) (variant := Var bn)
  · rintro mm ⟨i, hi0, hiN, hci, hcs⟩
    have hit : intTy tInt = true := rfl
    have hcS : CellAt mm m.next 4 4 := cellAt_of_cellVal hcs
    have hcN : CellAt mm bn 4 4 := cellAt_of_cellVal hci
    have hcv : ∀ x : Int, -2 ^ 31 ≤ x → x < 2 ^ 31 → convInt L.target .int x = x := fun x h1 h2 => by
      have wi : Target.x86_64_linux.intWidth .int = 32 := by decide
      rw [hT]; exact convInt_signed (by decide) (by decide) (by decide) (by rw [wi]; omega) (by rw [wi]; omega)
    have hS : cellOf mm m.next 4 true 4 = N - i := by simp [cellOf, hcs]
    have hI : 0 < i → incOf L.target true true 32 .int (N - i) = N - i + 1 := fun h => by
      simp [incOf, hcv (N - i) (by omega) (by omega), intArith_add_signed (w := 32) (x := N - i) (y := 1)
        ⟨by simp; omega, by simp; omega⟩]
    have hc1 : ∀ v, cellVal (storeMem mm m.next 4 v) bn 4 true 4 = some i := fun v => by
      rw [cellVal_storeMem_ne hfresh, hci]
    have hD : incOf L.target false true 32 .int i = i - 1 := by
      simp [incOf, hcv i (by omega) (by omega), intArith_sub_signed (w := 32) (x := i) (y := 1)
        ⟨by simp; omega, by simp; omega⟩]
    c_exec (names := [hpos, hzero])
    all_goals try simp [valOf, condC, rdC, litC, varC, pureVal, hrN, hci, hit, Ast.Expr.ty, cmpIsInt, cmpNum] at hpos
    all_goals try simp [valOf, condC, rdC, litC, varC, pureVal, hrN, hci, hit, Ast.Expr.ty, cmpIsInt, cmpNum] at hzero
    · have hi : i = 0 := by omega
      subst hi
      have hv : valOf L (a.bind "s" m.next) mm (rdC "s" 59) = N := by simp [valOf, rdC, varC, pureVal, hrS, hcs]
      rw [hv]; exact .done (.inl ⟨_, _, _, rfl⟩)
    · simp [condC, rdC, litC, varC, pureVal, hrN, hci, hit, Ast.Expr.ty, cmpIsInt, cmpNum]
    · rw [hS, hcv (N - i) (by omega) (by omega)]
      simp [intArith_add_signed (w := 32) (x := N - i) (y := 1) ⟨by simp; omega, by simp; omega⟩]
    · simp only [cellOf, hc1, Option.getD_some, hcv i (by omega) (by omega)]
      simp [intArith_sub_signed (w := 32) (x := i) (y := 1) ⟨by simp; omega, by simp; omega⟩]
    · have hcN' : ∀ v, CellAt (storeMem mm m.next 4 v) bn 4 4 := fun v => cellAt_storeMem_ne hfresh hcN
      simp only [hS, hI hpos, cellOf, hc1, Option.getD_some, hD, hcv (N - i + 1) (by omega) (by omega),
        hcv (i - 1) (by omega) (by omega)]
      refine ⟨i - 1, by omega, by omega, ?_, ?_⟩
      · rw [cellVal_storeMem' (hcN' _), wrap4 (by omega) (by omega)]
      · rw [cellVal_storeMem_ne hfresh.symm, cellVal_storeMem' hcS, wrap4 (by omega) (by omega)]
        congr 1; omega
    · have hcN' : ∀ v, CellAt (storeMem mm m.next 4 v) bn 4 4 := fun v => cellAt_storeMem_ne hfresh hcN
      simp only [hS, hI hpos, cellOf, hc1, Option.getD_some, hD, hcv (N - i + 1) (by omega) (by omega),
        hcv (i - 1) (by omega) (by omega)]
      simp only [Var]
      rw [cellVal_storeMem' (hcN' _), wrap4 (by omega) (by omega), hci]
      simp; omega
    · simp [rdC, varC, pureVal, hrS, hcs]
  · rw [show ∀ mm, valOf L (a.bind "s" m.next) mm (litC 0 25) = 0 from fun _ => rfl]
    refine ⟨N, h0, Int.le_refl N, ?_, ?_⟩
    · rw [cellVal_storeMem_ne hfresh, cellVal_alloc_ne hfresh, hN]
    · rw [cellVal_storeMem' hcA, wrap4 (by decide) (by decide)]; simp


/-! ### Pointer cells and statements

A memory with an `int t[4]` (block 0) and an `int *p` (block 1) holding
`&t[0]`: the pointer's cell reads back what was stored, a store
elsewhere keeps it, and `p++` (`exec_ptrIncDecStmt`) on it, with its
premises met concretely, leaves `&t[1]` in the cell. -/

def tIntPtr : QualType := .mk (.pointer tInt) {} none
def lvP : LocalVar := { name := "p", source := "p", type := tIntPtr, align := 8, loc := pos 1 }
def aP : Act := { unit := 0, fn := default, body := { params := #[], locals := #[lvP], body := .null },
                  locals := fun x => if x = "p" then some 1 else none, va := none }
/-- `int t[4]`'s type. -/
def tIntArr4 : QualType := .mk (.array tInt (.fixed 4)) {} none
/-- `t`, then `p`'s cell, its bytes not yet set. -/
def mT : Mem := (Mem.empty.alloc 16 4 (LW.declTy 0 tIntArr4) (.object true) .unit false).1
def mP₀ : Mem := (mT.alloc 8 8 (LW.declTy 0 tIntPtr) (.object true) .unit false).1
/-- `p = &t[0]`. -/
def mP : Mem := storePtrMem mP₀ 1 0 (.blk 0 0 .whole)

theorem mP₀_slot : SlotAt mP₀ 1 0 8 8 :=
  slotAt_of_cellAt (cellAt_alloc (m := mT) (size := 8) (align := 8) (ty := LW.declTy 0 tIntPtr) (owner := .unit)
    (rl := false) (n := 8) (al := 8) (by decide) (by decide) (by decide) (by decide) (tyVolFree_declared rfl rfl) (tyConstFree_declared rfl rfl))

/-- A stored pointer reads back. -/
theorem mP_cell : ptrCellAt mP 1 0 8 = some (.blk 0 0 .whole) := ptrCellAt_storePtrMem mP₀_slot.readAt _

/-- A pointer slot not yet set (its bytes `.undef`, `Decode.ptrIndet`)
holds no pointer `readPtr` reads. -/
example : readPtr ⟨LW, aP⟩ mP₀ (.local "p") tIntPtr = none := by decide

/-- Nor do eight integer zero bytes (`Decode.ptrInts`): `readPtr` reads a
whole pointer's fragments only. -/
example : readPtr ⟨LW, aP⟩ (storeMem mP₀ 1 8 0) (.local "p") tIntPtr = none := by decide

/-- A store into another block keeps the pointer's cell. -/
example (n : Nat) (v : Int) : ptrCellAt (storeMem mP 0 n v) 1 0 8 = some (.blk 0 0 .whole) := by
  rw [ptrCellAt_storeMem_ne (by decide)]; exact mP_cell

/-- `p++` moves `p` by one `int`, within `t`. -/
theorem mP_add : addPtr mP (.blk 0 0 .whole) (incBy true 4) = some (.blk 0 4 .whole) := by decide

/-- `p++;` on `p`, its premises met: every execution stores `&t[1]`, which
then reads back. -/
example {E : EnvSpec} {log : List Event} {k : Cont} {stk : List Frame} :
    Exec LW E log (fun st => st = .stmt .null k aP stk (storePtrMem mP 1 0 (.blk 0 4 .whole)) ∧
        ptrCellAt (storePtrMem mP 1 0 (.blk 0 4 .whole)) 1 0 8 = some (.blk 0 4 .whole))
      (.stmt (.expr (.mk (.ptrIncDec false true (.mk (.var (.local "p")) tIntPtr .lvalue (pos 1)) 4) tIntPtr .rvalue
        (pos 2))) k aP stk mP) := by
  have hslot : SlotAt mP 1 0 8 8 := by unfold mP; exact slotAt_storePtrMem mP₀_slot
  refine exec_ptrIncDecStmt (pre := false) ⟨⟨.local "p", tIntPtr, pos 1, rfl, rfl, by decide, rfl, rfl⟩, mP_cell, hslot,
    mP_add⟩ (.done ⟨rfl, ptrCellAt_storePtrMem hslot.readAt _⟩)

/-- `int *e = <pure pointer>;` stores the pointer: its cell then reads it. -/
example {E : EnvSpec} {L : Linked} {a : Act} {m : Mem} {k : Cont} {stk : List Frame} {log : List Event}
    {b : BlockId} {lv : LocalVar} {e : Expr} {q : Ptr} (hb : a.locals "e" = some b) (hlv : a.localVar "e" = some lv)
    (hcomp : holdsComp lv.type.ty = false) (hbf : bfSubobject L.target (L.comps a.unit) (L.enums a.unit) lv.type [] = none)
    (hacc : accessOf L.target (L.enums a.unit) lv.type = some (.ptr, 8)) (hvol : lv.type.quals.volatile = false)
    (hc : SlotAt m b 0 8 8) (hv : ptrVal ⟨L, a⟩ m e = some q) :
    Exec L E log (fun st => ∃ m', st = .stmt .null k a stk m' ∧ ptrCellAt m' b 0 8 = some q)
      (.stmt (.init "e" #[.store #[] e]) k a stk m) :=
  exec_initPtr (.inl rfl) hb hlv hcomp hbf hacc hvol hc.readAt hv (.done ⟨_, rfl, ptrCellAt_storePtrMem hc.readAt q⟩)

/-- `int *const e = <pure pointer>;` initialises a read-only block too
(`ReadAt`: no writability, C17 6.7.3p6 and 6.7.9p11). -/
example {E : EnvSpec} {L : Linked} {a : Act} {m : Mem} {k : Cont} {stk : List Frame} {log : List Event}
    {b : BlockId} {lv : LocalVar} {e : Expr} {q : Ptr} {blk : Block} (hb : a.locals "e" = some b)
    (hlv : a.localVar "e" = some lv) (hcomp : holdsComp lv.type.ty = false)
    (hbf : bfSubobject L.target (L.comps a.unit) (L.enums a.unit) lv.type [] = none)
    (hacc : accessOf L.target (L.enums a.unit) lv.type = some (.ptr, 8)) (hvol : lv.type.quals.volatile = false)
    (hblk : m.blocks b = some blk) (hok : ReadOK blk 0 8 8) (hro : blk.isWritable = false)
    (hv : ptrVal ⟨L, a⟩ m e = some q) :
    Exec L E log (fun st => ∃ m', st = .stmt .null k a stk m' ∧ ptrCellAt m' b 0 8 = some q ∧ ¬ SlotAt m b 0 8 8)
      (.stmt (.init "e" #[.store #[] e]) k a stk m) :=
  exec_initPtr (.inl rfl) hb hlv hcomp hbf hacc hvol ⟨blk, hblk, hok⟩ hv
    (.done ⟨_, rfl, ptrCellAt_storePtrMem ⟨blk, hblk, hok⟩ q,
      fun ⟨blk', hb', _, hw⟩ => by rw [hblk] at hb'; cases hb'; exact absurd hw.1 (by simp [hro])⟩)

/-- `const long d = 7;` into a readable block reads back 7
(`cellValAt_storeMem_eq`). -/
example {m : Mem} {b : BlockId} (h : ReadAt m b 0 8 8) : cellValAt (storeMem m b 8 7) b 0 8 true 8 = some 7 :=
  cellValAt_storeMem_eq h (by decide)

/-! ### `c_exec` at its edges -/

section Edges
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {k : Cont} {stk : List Frame}

/-- `while (0) ;` is run to its exit: the branch where `0 ≠ 0` is closed,
not followed round the loop. -/
example : Exec L E log (fun st => st = .stmt .null k a stk m) (.stmt (.while (lit 0 1) .null) k a stk m) := by
  c_exec
  exact .done rfl

/-- `while (1) ;` with no invariant: `c_exec` stops at the loop's test the
second time it meets it, rather than unrolling the loop forever. -/
example {Q : State → Prop} (h : Exec L E log Q (.stmt (.while (lit 1 1) .null) k a stk m)) :
    Exec L E log Q (.stmt (.while (lit 1 1) .null) k a stk m) := by
  c_exec
  exact h

/-- A postcondition that looks like a pass's but is not: `c_exec` does
not take its second disjunct for the loop's return edge. -/
example : Exec L E log (fun st => st = .stmt .null k a stk m ∨
      ∃ m', st = .stmt (.while (lit 0 1) .null) k a stk m' ∧ False ∧ True)
    (.stmt (.label "l" (.while (lit 0 1) .null)) k a stk m) := by
  c_exec
  exact .done (.inl rfl)

/-- `int x;` is run by `exec_initNone`: the memory after it is the one
before, or that with the object's 4 bytes (not fewer) made
indeterminate. -/
example {b : BlockId} {lv : LocalVar} (hb : a.locals "x" = some b) (hlv : a.localVar "x" = some lv)
    (hcomp : holdsComp lv.type.ty = false) (hn : objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty = some 4) :
    Exec L E log (fun st => st = .stmt .null k a stk m ∨ ∃ blk, m.blocks b = some blk ∧ blk.alive ∧ 4 ≤ blk.size ∧
      st = .stmt .null k a stk (m.update b (Mem.setBytes blk 0 (List.replicate 4 .undef))))
      (.stmt (.init "x" #[]) k a stk m) := by
  c_exec
  rename_i hr
  rcases hr with rfl | ⟨blk, hblk, hal, hsz, rfl⟩
  · exact .done (.inl rfl)
  · exact .done (.inr ⟨blk, hblk, hal, hsz, rfl⟩)

/-- `return n--;` is outside `pureVal`: `c_exec` leaves the goal as it is
rather than applying `exec_ret_auto` with an unprovable side condition. -/
example {Q : State → Prop} (h : Exec L E log Q (.stmt (.ret (some stepC)) k a stk m)) :
    Exec L E log Q (.stmt (.ret (some stepC)) k a stk m) := by
  c_exec
  exact h

/-- `return v[0];` for a variable length array `v` is outside `pureVal`
(`decayPtr` refuses a runtime bound): `c_exec` leaves the goal as it is
(`decayShape`). So does `return a[0][1];`, whose decay is of `a[0]`, no
variable. -/
def tVla : QualType := .mk (.array tInt (.variable "n")) {} none
def vla0E : Expr :=
  .mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay
      (.mk (.var (.local "v")) tVla .lvalue (pos 1)) false false []) tPInt .rvalue (pos 1))
      (lit 0 1) 4 false) tPInt .rvalue (pos 1)) true) tInt .lvalue (pos 1)) false false []) tInt .rvalue (pos 1)
example {Q : State → Prop} (h : Exec L E log Q (.stmt (.ret (some vla0E)) k a stk m)) :
    Exec L E log Q (.stmt (.ret (some vla0E)) k a stk m) := by
  c_exec
  exact h

def tArr23 : QualType := .mk (.array tArr3 (.fixed 2)) {} none
def tPArr3 : QualType := .mk (.pointer tArr3) {} none
def a01E : Expr :=
  .mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay
      (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay (.mk (.var (.global "a" none)) tArr23 .lvalue (pos 1))
        false false []) tPArr3 .rvalue (pos 1)) (lit 0 1) 12 false) tPArr3 .rvalue (pos 1)) true) tArr3 .lvalue (pos 1))
      false false []) tPInt .rvalue (pos 1))
      (lit 1 1) 4 false) tPInt .rvalue (pos 1)) true) tInt .lvalue (pos 1)) false false []) tInt .rvalue (pos 1)
example {Q : State → Prop} (h : Exec L E log Q (.stmt (.ret (some a01E)) k a stk m)) :
    Exec L E log Q (.stmt (.ret (some a01E)) k a stk m) := by
  c_exec
  exact h

/-- `return -INT_MIN;` has no value, so `c_exec` leaves the goal as it is
rather than applying `exec_ret_auto` with a side condition that is false. -/
example {Q : State → Prop} (h : Exec L E log Q (.stmt (.ret (some negMinE)) k a stk m)) :
    Exec L E log Q (.stmt (.ret (some negMinE)) k a stk m) := by
  c_exec
  exact h

/-- `-x` of a floating kind is outside `pureVal` (`arithIntOf`), whatever
its operand's type: `c_exec` leaves the goal as it is (`pureShape`'s
screening of the kind; the operand's type `tp` is unknown, so no side
condition would be decided false). -/
example {Q : State → Prop} {tp : QualType}
    (h : Exec L E log Q (.stmt (.ret (some (.mk (.unary .neg .double (.mk (.conv .lvalue
      (.mk (.var (.local "x")) tp .lvalue (pos 1)) false false []) tp .rvalue (pos 1))) tp .rvalue (pos 1)))) k a stk m)) :
    Exec L E log Q (.stmt (.ret (some (.mk (.unary .neg .double (.mk (.conv .lvalue
      (.mk (.var (.local "x")) tp .lvalue (pos 1)) false false []) tp .rvalue (pos 1))) tp .rvalue (pos 1)))) k a stk m) := by
  c_exec
  exact h

/-- `return *p;` for a `volatile` pointer variable `p` is outside
`pureVal` (`readPtr` reads no `volatile` object): `c_exec` leaves the
goal as it is (`ptrTyShape`; the pointee type `tq` is unknown, so no side
condition would be decided false). -/
example {Q : State → Prop} {tq : QualType}
    (h : Exec L E log Q (.stmt (.ret (some (.mk (.conv .lvalue (.mk (.deref (.mk (.conv .lvalue
      (.mk (.var (.local "p")) (.mk (.pointer tq) { volatile := true } none) .lvalue (pos 1)) false false [])
      (.mk (.pointer tq) { volatile := true } none) .rvalue (pos 1)) false) tq .lvalue (pos 1)) false false [])
      tq .rvalue (pos 1)))) k a stk m)) :
    Exec L E log Q (.stmt (.ret (some (.mk (.conv .lvalue (.mk (.deref (.mk (.conv .lvalue
      (.mk (.var (.local "p")) (.mk (.pointer tq) { volatile := true } none) .lvalue (pos 1)) false false [])
      (.mk (.pointer tq) { volatile := true } none) .rvalue (pos 1)) false) tq .lvalue (pos 1)) false false [])
      tq .rvalue (pos 1)))) k a stk m) := by
  c_exec
  exact h

/-- A relational pointer comparison is a condition `condVal` takes (of
two pointers into one live object, `ptrRelVal`): `c_exec` runs the
`while`'s test, leaving its two branches: the body's, then the exit's. -/
example {Q : State → Prop} {body : Stmt}
    (hv : (condVal ⟨L, a⟩ m (.mk (.cmp .lt .pointer (ptrRd "p" 1) (ptrRd "e" 2) false) tInt .rvalue (pos 1))).isSome)
    (ht : ∀ m', Observed m m' → Exec L E log Q (.stmt body
      (.loopWhile (.mk (.cmp .lt .pointer (ptrRd "p" 1) (ptrRd "e" 2) false) tInt .rvalue (pos 1)) body k) a stk m'))
    (hf : ∀ m', Observed m m' → Exec L E log Q (.stmt .null k a stk m')) :
    Exec L E log Q (.stmt (.while (.mk (.cmp .lt .pointer (ptrRd "p" 1) (ptrRd "e" 2) false) tInt .rvalue (pos 1))
      body) k a stk m) := by
  c_exec
  · exact ht _ ‹_›
  · exact hf _ ‹_›

/-- A pointer comparison with an operand outside `ptrVal` (a null pointer
constant, `nullToPointer`) is no condition `condVal` takes: `c_exec`
leaves the `while` as it is (`condShape`; `p`'s cell is unknown, so the
side condition would not be decided false). -/
example {Q : State → Prop} {body : Stmt}
    (h : Exec L E log Q (.stmt (.while (.mk (.cmp .ne .pointer (ptrRd "p" 1)
      (.mk (.conv .nullToPointer (lit 0 2) false false []) tPInt .rvalue (pos 2)) false) tInt .rvalue (pos 1))
      body) k a stk m)) :
    Exec L E log Q (.stmt (.while (.mk (.cmp .ne .pointer (ptrRd "p" 1)
      (.mk (.conv .nullToPointer (lit 0 2) false false []) tPInt .rvalue (pos 2)) false) tInt .rvalue (pos 1))
      body) k a stk m) := by
  c_exec
  exact h

/-- A pointer difference with an operand outside `ptrVal` (a null pointer
constant, `nullToPointer`) is no pure expression: `c_exec` leaves the
`return` as it is (`pureShape`; `p`'s cell is unknown, so the side
condition would not be decided false). -/
example {Q : State → Prop}
    (h : Exec L E log Q (.stmt (.ret (some (.mk (.ptrDiff (ptrRd "p" 1)
      (.mk (.conv .nullToPointer (lit 0 2) false false []) tPInt .rvalue (pos 2)) 4) tLong .rvalue (pos 1)))) k a stk m)) :
    Exec L E log Q (.stmt (.ret (some (.mk (.ptrDiff (ptrRd "p" 1)
      (.mk (.conv .nullToPointer (lit 0 2) false false []) tPInt .rvalue (pos 2)) 4) tLong .rvalue (pos 1)))) k a stk m) := by
  c_exec
  exact h

-- The screens of both operands of a pointer comparison and of a pointer
-- difference, checked directly (not through a side condition decided
-- false): a null pointer constant on either side is refused, two pointer
-- reads are not.
run_elab do
  let shape (f : Lean.Expr → Lean.Meta.MetaM Bool) (stx : Lean.Term) : Lean.Elab.Term.TermElabM Bool := do
    let e ← Lean.Elab.Term.elabTerm stx (some (Lean.mkConst ``LeanCFrontend.Ast.Expr))
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    f (← Lean.instantiateMVars e)
  let ok ← shape VerifiedCC.Logic.CExec.condShape
    (← `(.mk (.cmp .ne .pointer (ptrRd "p" 1) (ptrRd "q" 2) false) tInt .rvalue (pos 1)))
  let l ← shape VerifiedCC.Logic.CExec.condShape
    (← `(.mk (.cmp .ne .pointer (.mk (.conv .nullToPointer (lit 0 1) false false []) tPInt .rvalue (pos 1))
      (ptrRd "p" 2) false) tInt .rvalue (pos 1)))
  let r ← shape VerifiedCC.Logic.CExec.condShape
    (← `(.mk (.cmp .ne .pointer (ptrRd "p" 1)
      (.mk (.conv .nullToPointer (lit 0 2) false false []) tPInt .rvalue (pos 2)) false) tInt .rvalue (pos 1)))
  unless ok && !l && !r do throwError "condShape: pointer comparison operands ({ok}, {l}, {r})"
  let ok ← shape VerifiedCC.Logic.CExec.pureShape
    (← `(.mk (.ptrDiff (ptrRd "p" 1) (ptrRd "q" 2) 4) tLong .rvalue (pos 1)))
  let l ← shape VerifiedCC.Logic.CExec.pureShape
    (← `(.mk (.ptrDiff (.mk (.conv .nullToPointer (lit 0 1) false false []) tPInt .rvalue (pos 1)) (ptrRd "p" 2) 4)
      tLong .rvalue (pos 1)))
  let r ← shape VerifiedCC.Logic.CExec.pureShape
    (← `(.mk (.ptrDiff (ptrRd "p" 1) (.mk (.conv .nullToPointer (lit 0 2) false false []) tPInt .rvalue (pos 2)) 4)
      tLong .rvalue (pos 1)))
  unless ok && !l && !r do throwError "pureShape: pointer difference operands ({ok}, {l}, {r})"
  -- The operand of `!` and the left operand of `&&` and `||` are
  -- evaluated, so are screened: `!p++`, `p++ && 0` and `p++ || 1` are not
  -- conditions.
  let n ← shape VerifiedCC.Logic.CExec.condShape (← `(.mk (.logNot (incPU 1)) tInt .rvalue (pos 1)))
  let an ← shape VerifiedCC.Logic.CExec.condShape (← `(.mk (.logAnd (incPU 1) (lit 0 4)) tInt .rvalue (pos 1)))
  let o ← shape VerifiedCC.Logic.CExec.condShape (← `(.mk (.logOr (incPU 1) (lit 1 4)) tInt .rvalue (pos 1)))
  unless !n && !an && !o do throwError "condShape: !, && and || operands ({n}, {an}, {o})"

def orOne : Expr := .mk (.logOr (lit 1 1) (incPU 6)) tInt .rvalue (pos 3)

/-- `if (1 || p++)`: the condition's value is computed (`condVal`, `p++`
skipped), and the `else` closed without an equation in the context. -/
example {Q : State → Prop} {t e : Stmt} (ht : ∀ m', Observed m m' → Exec L E log Q (.stmt t k a stk m')) :
    Exec L E log Q (.stmt (.ite orOne t e) k a stk m) := by
  c_exec
  exact ht _ ‹_›

/-- The same for `while (1 || p++)`. -/
example {Q : State → Prop} {body : Stmt}
    (ht : ∀ m', Observed m m' → Exec L E log Q (.stmt body (.loopWhile orOne body k) a stk m')) :
    Exec L E log Q (.stmt (.while orOne body) k a stk m) := by
  c_exec
  exact ht _ ‹_›

/-- The same for `for (; 1 || p++;)`. -/
example {Q : State → Prop} {body : Stmt}
    (ht : ∀ m', Observed m m' → Exec L E log Q (.stmt body (.loopFor (some orOne) none body .none k) a stk m')) :
    Exec L E log Q (.stmt (.for (some orOne) none body .none) k a stk m) := by
  c_exec
  exact ht _ ‹_›

/-- The discharger sees the side condition as it is first, about the
observing memory `m` (not the observed `m₀`): the discharger here closes
only that exact goal, from a hypothesis no evaluation uses. -/
example {Q : State → Prop} {m₀ : Mem} {x y : Expr} {t e : Stmt} (_ho : Observed m₀ m)
    (hv : (condVal ⟨L, a⟩ m (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1))).isSome = true)
    (ht : ∀ m', Observed m m' → Exec L E log Q (.stmt t k a stk m'))
    (hf : ∀ m', Observed m m' → Exec L E log Q (.stmt e k a stk m')) :
    Exec L E log Q (.stmt (.ite (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) t e) k a stk m) := by
  c_exec (disch := (guard_target =~
    ((condVal ⟨L, a⟩ m (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1))).isSome = true); exact hv))
  · exact ht _ ‹_›
  · exact hf _ ‹_›

/-- The same for a pure `return`. -/
example {m₀ : Mem} {x : Expr} (_ho : Observed m₀ m) (hv : (pureVal ⟨L, a⟩ m x).isSome = true) :
    Exec L E log (fun st => ∃ v, st = .ret (.int v) k a stk m) (.stmt (.ret (some x)) k a stk m) := by
  c_exec (disch := (guard_target =~ ((pureVal ⟨L, a⟩ m x).isSome = true); exact hv))
  exact .done ⟨_, rfl⟩

/-- A rule whose side condition is false in the memory observed
(`condVal … m₀ c = none`, `Observed m₀ m`) is not applied: the goal is
left as it was. -/
example {Q : State → Prop} {m₀ : Mem} {x y : Expr} {t e : Stmt} (_ho : Observed m₀ m)
    (_hn : condVal ⟨L, a⟩ m₀ (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) = none)
    (h : Exec L E log Q (.stmt (.ite (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) t e) k a stk m)) :
    Exec L E log Q (.stmt (.ite (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) t e) k a stk m) := by
  c_exec
  exact h

/-- The same for a pure `return` (`pureVal … m₀ x = none`). -/
example {Q : State → Prop} {m₀ : Mem} {x : Expr} (_ho : Observed m₀ m) (_hn : pureVal ⟨L, a⟩ m₀ x = none)
    (h : Exec L E log Q (.stmt (.ret (some x)) k a stk m)) : Exec L E log Q (.stmt (.ret (some x)) k a stk m) := by
  c_exec
  exact h

/-! The normal form (`CExec.normalize`): facts about any memory a chain of
observations relates to the current one, and condition values stated with
either evaluator. -/

/-- A fact at the middle of a chain `m₀ → m₁ → m` decides the test in `m`:
its side condition and its refuted branch. -/
example {Q : State → Prop} {m₀ m₁ : Mem} {x y : Expr} {t e : Stmt} (_ho₁ : Observed m₀ m₁) (_ho₂ : Observed m₁ m)
    (_hv : condVal ⟨L, a⟩ m₁ (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) = some 0)
    (hf : ∀ m', Observed m m' → Exec L E log Q (.stmt e k a stk m')) :
    Exec L E log Q (.stmt (.ite (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) t e) k a stk m) := by
  c_exec
  exact hf _ ‹_›

/-- The same for an integer test, `if (n)`. -/
example {Q : State → Prop} {m₀ m₁ : Mem} {t e : Stmt} (_ho₁ : Observed m₀ m₁) (_ho₂ : Observed m₁ m)
    (_hv : pureVal ⟨L, a⟩ m₁ (rdU "n" tInt 1) = some 0) (hf : Exec L E log Q (.stmt e k a stk m)) :
    Exec L E log Q (.stmt (.ite (rdU "n" tInt 1) t e) k a stk m) := by
  c_exec
  exact hf

/-- A fact on another observation of a common origin `m₀`. -/
example {Q : State → Prop} {m₀ m₁ : Mem} {x y : Expr} {t e : Stmt} (_ho₁ : Observed m₀ m₁) (_ho₂ : Observed m₀ m)
    (_hv : condVal ⟨L, a⟩ m₁ (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) = some 0)
    (hf : ∀ m', Observed m m' → Exec L E log Q (.stmt e k a stk m')) :
    Exec L E log Q (.stmt (.ite (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) t e) k a stk m) := by
  c_exec
  exact hf _ ‹_›

/-- A side condition false at the middle of a chain: the rule is rolled
back. -/
example {Q : State → Prop} {m₀ m₁ : Mem} {x y : Expr} {t e : Stmt} (_ho₁ : Observed m₀ m₁) (_ho₂ : Observed m₁ m)
    (_hn : condVal ⟨L, a⟩ m₁ (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) = none)
    (h : Exec L E log Q (.stmt (.ite (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) t e) k a stk m)) :
    Exec L E log Q (.stmt (.ite (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) t e) k a stk m) := by
  c_exec
  exact h

/-- A repeated test entered in an observed memory (`Observed m₀ m`): the
outer branch hypothesis and the inner one meet in the normal form, so the
inner `else` is refuted. -/
example {Q : State → Prop} {m₀ : Mem} {x y : Expr} (_ho : Observed m₀ m)
    (hv : (condVal ⟨L, a⟩ m (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1))).isSome)
    (ht : ∀ m', Observed m m' → ∀ m'', Observed m' m'' → Exec L E log Q (.stmt .null k a stk m''))
    (hf : ∀ m', Observed m m' → Exec L E log Q (.stmt .null k a stk m')) :
    Exec L E log Q (.stmt (.ite (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1))
      (.ite (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) .null (.ret none)) .null) k a stk m) := by
  c_exec
  all_goals first | exact ht _ ‹_› _ ‹_› | exact hf _ ‹_›

/-- `if (n)`, a pure test, decided by a `condVal` fact
(`condVal_eq_pureVal`). -/
example {Q : State → Prop} {t e : Stmt} (_hz : condVal ⟨L, a⟩ m (rdU "n" tInt 1) = some 0)
    (hf : Exec L E log Q (.stmt e k a stk m)) :
    Exec L E log Q (.stmt (.ite (rdU "n" tInt 1) t e) k a stk m) := by
  c_exec
  exact hf

/-! Failing checks are skipped: `c_exec` finishes and leaves the goals. -/

/-- A cycle of observations (`Observed m n`, `Observed n m`): the normal
form's rewriting reaches the recursion depth, and is skipped, in the
discharge, the rollback and the refutation alike. -/
example {Q : State → Prop} {n : Mem} {x y : Expr} {t e : Stmt} (_ho₁ : Observed m n) (_ho₂ : Observed n m)
    (hv : (condVal ⟨L, a⟩ m (.mk (.cmp .eq .pointer x y false) tInt .rvalue (pos 1))).isSome = true)
    (ht : ∀ m', Observed m m' → Exec L E log Q (.stmt t k a stk m'))
    (hf : ∀ m', Observed m m' → Exec L E log Q (.stmt e k a stk m')) :
    Exec L E log Q (.stmt (.ite (.mk (.cmp .eq .pointer x y false) tInt .rvalue (pos 1)) t e) k a stk m) := by
  c_exec (disch := fail)
  · exact ht _ ‹_›
  · exact hf _ ‹_›
  · exact hv

/-- An equation that rewrites to itself (`condVal_cvalOf`: `condVal … c`
is `some (cvalOf … c)`, whose unfolding is `condVal … c` again): the
evaluation reaches the recursion depth, and is skipped. -/
example {Q : State → Prop} {x y : Expr} {t e : Stmt}
    (hv : (condVal ⟨L, a⟩ m (.mk (.cmp .eq .pointer x y false) tInt .rvalue (pos 1))).isSome = true)
    (ht : ∀ m', Observed m m' → Exec L E log Q (.stmt t k a stk m'))
    (hf : ∀ m', Observed m m' → Exec L E log Q (.stmt e k a stk m')) :
    Exec L E log Q (.stmt (.ite (.mk (.cmp .eq .pointer x y false) tInt .rvalue (pos 1)) t e) k a stk m) := by
  have _h := condVal_cvalOf hv
  c_exec (disch := fail)
  · exact ht _ ‹_›
  · exact hf _ ‹_›
  · exact hv

/-- The same for a pure test (`pureVal_valOf`). -/
example {Q : State → Prop} {t e : Stmt} (hv : (pureVal ⟨L, a⟩ m (rdU "n" tInt 1)).isSome = true)
    (ht : Exec L E log Q (.stmt t k a stk m)) (hf : Exec L E log Q (.stmt e k a stk m)) :
    Exec L E log Q (.stmt (.ite (rdU "n" tInt 1) t e) k a stk m) := by
  have _h := pureVal_valOf hv
  c_exec (disch := fail)
  · exact ht
  · exact hf
  · exact hv

/-- A memory with `n` more records of the same same-block comparison. -/
def chainObs : Nat → Mem → Mem
  | 0, m => m
  | n + 1, m => (chainObs n m).observe (.blk 0 0 .whole) (.blk 0 0 .whole) true

set_option maxRecDepth 128 in
/-- An observation whose two memories are only told apart by a deep
unfolding: collecting the normal form's rewrites (`observedLemmas`)
reaches the recursion depth, and is skipped. -/
example {Q : State → Prop} {t e : Stmt} (_ho : Observed (chainObs 299 m) (chainObs 300 m))
    (hv : (pureVal ⟨L, a⟩ m (rdU "n" tInt 1)).isSome = true)
    (ht : Exec L E log Q (.stmt t k a stk m)) (hf : Exec L E log Q (.stmt e k a stk m)) :
    Exec L E log Q (.stmt (.ite (rdU "n" tInt 1) t e) k a stk m) := by
  c_exec (disch := fail)
  · exact ht
  · exact hf
  · exact hv

/-! Evaluation (`CExec.evalPrep`): a short circuit computed from the
expression, and an operand's value given by the context, inside a larger
condition. -/

def mul23 : Expr := .mk (.arith .mul (.signed 32) (lit 2 1) (lit 3 2) false) tInt .rvalue (pos 1)
def orMulN : Expr := .mk (.logOr mul23 (rdU "n" tInt 5)) tInt .rvalue (pos 3)

/-- `if (2 * 3 || n)`: `n` skipped, the `else` impossible. -/
example {Q : State → Prop} {t e : Stmt} (ht : ∀ m', Observed m m' → Exec L E log Q (.stmt t k a stk m')) :
    Exec L E log Q (.stmt (.ite orMulN t e) k a stk m) := by
  c_exec
  exact ht _ ‹_›

/-- The same for `while (2 * 3 || n)`: no exit. -/
example {Q : State → Prop} {body : Stmt}
    (ht : ∀ m', Observed m m' → Exec L E log Q (.stmt body (.loopWhile orMulN body k) a stk m')) :
    Exec L E log Q (.stmt (.while orMulN body) k a stk m) := by
  c_exec
  exact ht _ ‹_›

/-- The same for `for (; 2 * 3 || n;)`. -/
example {Q : State → Prop} {body : Stmt}
    (ht : ∀ m', Observed m m' → Exec L E log Q (.stmt body (.loopFor (some orMulN) none body .none k) a stk m')) :
    Exec L E log Q (.stmt (.for (some orMulN) none body .none) k a stk m) := by
  c_exec
  exact ht _ ‹_›

/-- `if (c || p++)` with `c`'s value 1 given: the side condition and the
`else` are decided by `c`'s value. -/
example {Q : State → Prop} {x y : Expr} {t e : Stmt}
    (_hc : condVal ⟨L, a⟩ m (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) = some 1)
    (ht : ∀ m', Observed m m' → Exec L E log Q (.stmt t k a stk m')) :
    Exec L E log Q (.stmt (.ite (.mk (.logOr (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) (incPU 6))
      tInt .rvalue (pos 3)) t e) k a stk m) := by
  c_exec
  exact ht _ ‹_›

/-- `if (c && p++)` with `c`'s value 1 given: `p++` is needed, outside
`condVal`, so the side condition is false and the rule is not applied. -/
example {Q : State → Prop} {x y : Expr} {t e : Stmt}
    (_hc : condVal ⟨L, a⟩ m (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) = some 1)
    (h : Exec L E log Q (.stmt (.ite (.mk (.logAnd (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1))
      (incPU 6)) tInt .rvalue (pos 3)) t e) k a stk m)) :
    Exec L E log Q (.stmt (.ite (.mk (.logAnd (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) (incPU 6))
      tInt .rvalue (pos 3)) t e) k a stk m) := by
  c_exec
  exact h

/-- `if (!c)` with `c`'s value 1 given: the side condition and the `then`
are decided. -/
example {Q : State → Prop} {x y : Expr} {t e : Stmt}
    (_hc : condVal ⟨L, a⟩ m (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) = some 1)
    (hf : ∀ m', Observed m m' → Exec L E log Q (.stmt e k a stk m')) :
    Exec L E log Q (.stmt (.ite (.mk (.logNot (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1))) tInt .rvalue
      (pos 3)) t e) k a stk m) := by
  c_exec
  exact hf _ ‹_›

/-- A branch refuted by a condition's value in the context
(`condVal … = some 0`): only the `else` is left. -/
example {Q : State → Prop} {x y : Expr} {t e : Stmt}
    (hz : condVal ⟨L, a⟩ m (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) = some 0)
    (hf : ∀ m', Observed m m' → Exec L E log Q (.stmt e k a stk m')) :
    Exec L E log Q (.stmt (.ite (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) t e) k a stk m) := by
  c_exec
  exact hf _ ‹_›

/-- The same the other way round (`some 0 = condVal …`), the side
condition too (by evaluation, `CExec.evalPrep`). -/
example {Q : State → Prop} {x y : Expr} {t e : Stmt}
    (_hz : some 0 = condVal ⟨L, a⟩ m (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)))
    (hf : ∀ m', Observed m m' → Exec L E log Q (.stmt e k a stk m')) :
    Exec L E log Q (.stmt (.ite (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) t e) k a stk m) := by
  c_exec
  exact hf _ ‹_›

/-- **A repeated condition**, `if (c) { if (c) ; else return; }`: the
inner test is in a memory observing the outer's, which keeps `c`'s value
(`Observed.condVal_eq`), so its side condition is the outer's and its
`else` is refuted. -/
example {Q : State → Prop} {x y : Expr}
    (hv : (condVal ⟨L, a⟩ m (.mk (.cmp .eq .pointer x y false) tInt .rvalue (pos 1))).isSome)
    (ht : ∀ m', Observed m m' → ∀ m'', Observed m' m'' → Exec L E log Q (.stmt .null k a stk m''))
    (hf : ∀ m', Observed m m' → Exec L E log Q (.stmt .null k a stk m')) :
    Exec L E log Q (.stmt (.ite (.mk (.cmp .eq .pointer x y false) tInt .rvalue (pos 1))
      (.ite (.mk (.cmp .eq .pointer x y false) tInt .rvalue (pos 1)) .null (.ret none)) .null) k a stk m) := by
  c_exec
  all_goals first | exact ht _ ‹_› _ ‹_› | exact hf _ ‹_›

/-- A `for` on a pointer comparison takes the condition rule: each
branch is in an observed memory. -/
example {Q : State → Prop} {x y : Expr}
    (hv : (condVal ⟨L, a⟩ m (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1))).isSome)
    (ht : ∀ m', Observed m m' → Exec L E log Q
      (.stmt (.for (some (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1))) none .null .none) k a stk m'))
    (hf : ∀ m', Observed m m' → Exec L E log Q (.stmt .null k a stk m')) :
    Exec L E log Q
      (.stmt (.for (some (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1))) none .null .none) k a stk m) := by
  c_exec
  all_goals first | exact ht _ ‹_› | exact hf _ ‹_›

/-- A pointer comparison of operands of unknown shape is a condition, not
a pure expression (`pureShape`): `c_exec` takes the condition rule. -/
example {Q : State → Prop} {x y : Expr} {body : Stmt}
    (hv : (condVal ⟨L, a⟩ m (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1))).isSome)
    (ht : ∀ m', Observed m m' → Exec L E log Q
      (.stmt body (.loopWhile (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) body k) a stk m'))
    (hf : ∀ m', Observed m m' → Exec L E log Q (.stmt .null k a stk m')) :
    Exec L E log Q (.stmt (.while (.mk (.cmp .ne .pointer x y false) tInt .rvalue (pos 1)) body) k a stk m) := by
  c_exec
  all_goals first | exact ht _ ‹_› | exact hf _ ‹_›

/-- A `for` step that is not a constructor: no rule, and the goal left. -/
example {Q : State → Prop} {st : Option Expr}
    (h : Exec L E log Q (.stmt .null (.loopFor none st .null .none k) a stk m)) :
    Exec L E log Q (.stmt .null (.loopFor none st .null .none k) a stk m) := by
  c_exec
  exact h

def tShort : QualType := .mk (.int .short) {} none

/-- The integer promotion of a `short` (C17 6.3.1.1p2) is in `pureVal`. -/
example (hT : L.target = Target.x86_64_linux) :
    pureVal ⟨L, a⟩ m (.mk (.conv .intPromotion (.mk (.intConst 5) tShort .rvalue (pos 1)) false false []) tInt .rvalue
      (pos 1)) = some 5 := by
  have wi : Target.x86_64_linux.intWidth .int = 32 := by decide
  have h5 : convInt L.target .int 5 = 5 := by
    rw [hT]; exact convInt_signed (by decide) (by decide) (by decide) (by rw [wi]; omega) (by rw [wi]; omega)
  have ht : intTy tShort = true := rfl
  have hi : tInt.ty = .int .int := rfl
  simp [pureVal, intConvKind, Ast.Expr.ty, ht, hi, h5]

/-- `*p = 2;` and `++*p;` assign through a pointer, outside the rules:
`c_exec` leaves the goal as it is. -/
example {Q : State → Prop} {tp : QualType}
    (h : Exec L E log Q (.stmt (.expr (.mk (.assign (.mk (.deref (.mk (.conv .lvalue (.mk (.var (.local "p")) tp
      .lvalue (pos 1)) false false []) tp .rvalue (pos 1)) false) tInt .lvalue (pos 1)) (lit 2 1)) tInt .rvalue (pos 1)))
      k a stk m)) :
    Exec L E log Q (.stmt (.expr (.mk (.assign (.mk (.deref (.mk (.conv .lvalue (.mk (.var (.local "p")) tp
      .lvalue (pos 1)) false false []) tp .rvalue (pos 1)) false) tInt .lvalue (pos 1)) (lit 2 1)) tInt .rvalue (pos 1)))
      k a stk m) := by
  c_exec
  exact h

example {Q : State → Prop} {tp : QualType}
    (h : Exec L E log Q (.stmt (.expr (.mk (.incDec true true (.mk (.deref (.mk (.conv .lvalue (.mk (.var (.local "p"))
      tp .lvalue (pos 1)) false false []) tp .rvalue (pos 1)) false) tInt .lvalue (pos 1)) (.signed 32) tInt false) tInt
      .rvalue (pos 1))) k a stk m)) :
    Exec L E log Q (.stmt (.expr (.mk (.incDec true true (.mk (.deref (.mk (.conv .lvalue (.mk (.var (.local "p"))
      tp .lvalue (pos 1)) false false []) tp .rvalue (pos 1)) false) tInt .lvalue (pos 1)) (.signed 32) tInt false) tInt
      .rvalue (pos 1))) k a stk m) := by
  c_exec
  exact h

/-- `if (n) { if (n) ; else x = 1; }`: the inner `else` is decided by the
outer test and closed, and no witness of the assignment is left
unassigned (the declaration would have metavariables). -/
example (hv : (pureVal ⟨L, a⟩ m (rd "n" 1)).isSome) :
    Exec L E log (fun st => ∃ m', st = .stmt .null k a stk m')
      (.stmt (.ite (rd "n" 1) (.ite (rd "n" 1) .null (.expr (.mk (.assign (var "x" 1) (lit 1 1)) tInt .rvalue (pos 1))))
        .null) k a stk m) := by
  c_exec
  all_goals exact .done ⟨_, rfl⟩

def tDouble : QualType := .mk (.float .double) {} none
def tVolInt : QualType := .mk (.int .int) { volatile := true } none

/-- `return (double)1;` converts to a floating type, outside `pureVal`:
the goal is left. -/
example {Q : State → Prop}
    (h : Exec L E log Q (.stmt (.ret (some (.mk (.conv .cast (lit 1 1) false false []) tDouble .rvalue (pos 1)))) k a stk m)) :
    Exec L E log Q (.stmt (.ret (some (.mk (.conv .cast (lit 1 1) false false []) tDouble .rvalue (pos 1)))) k a stk m) := by
  c_exec
  exact h

/-- A read of a `volatile int` is outside `pureVal`, and an assignment
to one outside `exec_assign`: the goals are left. -/
example {Q : State → Prop}
    (h : Exec L E log Q (.stmt (.ret (some (.mk (.conv .lvalue (.mk (.var (.local "x")) tVolInt .lvalue (pos 1)) false
      false []) tInt .rvalue (pos 1)))) k a stk m)) :
    Exec L E log Q (.stmt (.ret (some (.mk (.conv .lvalue (.mk (.var (.local "x")) tVolInt .lvalue (pos 1)) false
      false []) tInt .rvalue (pos 1)))) k a stk m) := by
  c_exec
  exact h

example {Q : State → Prop}
    (h : Exec L E log Q (.stmt (.expr (.mk (.assign (.mk (.var (.local "x")) tVolInt .lvalue (pos 1)) (lit 1 1)) tVolInt
      .rvalue (pos 1))) k a stk m)) :
    Exec L E log Q (.stmt (.expr (.mk (.assign (.mk (.var (.local "x")) tVolInt .lvalue (pos 1)) (lit 1 1)) tVolInt
      .rvalue (pos 1))) k a stk m) := by
  c_exec
  exact h

/-- `if (n) s = s + 2;` with `n` known to be 0: the branch that assigns
is closed by that hypothesis, though nothing gives the cell of `s`. -/
example (hz : pureVal ⟨L, a⟩ m (rd "n" 1) = some 0) :
    Exec L E log (fun st => st = .stmt .null k a stk m) (.stmt (.ite (rd "n" 1) (.expr incS) .null) k a stk m) := by
  c_exec
  exact .done rfl

/-- The same with the value hypothesis named `hc`, the name `c_exec`
gives a branch hypothesis it is not given a name for. -/
example (hc : pureVal ⟨L, a⟩ m (rd "n" 1) = some 0) :
    Exec L E log (fun st => st = .stmt .null k a stk m) (.stmt (.ite (rd "n" 1) (.expr incS) .null) k a stk m) := by
  c_exec
  exact .done rfl

/-- `if (e) ; else s = s + 2;` with `e`'s value some `i ≠ 0`: the
`else` branch is closed. -/
example {e : Expr} {i : Int} (hv : pureVal ⟨L, a⟩ m e = some i) (hi : i ≠ 0) :
    Exec L E log (fun st => st = .stmt .null k a stk m) (.stmt (.ite e .null (.expr incS)) k a stk m) := by
  c_exec
  exact .done rfl

def lvVol : LocalVar := { name := "x", source := "x", type := tVolInt, align := 4, loc := pos 1 }
def tS : QualType := .mk (.composite 0) {} none
def lvS0 : LocalVar := { name := "s", source := "s", type := tS, align := 4, loc := pos 1 }

/-- `volatile int x = 1;` is outside `exec_init`: the goal is left. -/
example {Q : State → Prop} {b : BlockId} (_hb : a.locals "x" = some b) (_hlv : a.localVar "x" = some lvVol)
    (h : Exec L E log Q (.stmt (.init "x" #[.store #[] (lit 1 1)]) k a stk m)) :
    Exec L E log Q (.stmt (.init "x" #[.store #[] (lit 1 1)]) k a stk m) := by
  c_exec
  exact h

/-- `struct S s;` is outside `exec_initNone` (it may be zeroed,
`initAgg`): the goal is left. -/
example {Q : State → Prop} {b : BlockId} (_hb : a.locals "s" = some b) (_hlv : a.localVar "s" = some lvS0)
    (h : Exec L E log Q (.stmt (.init "s" #[]) k a stk m)) :
    Exec L E log Q (.stmt (.init "s" #[]) k a stk m) := by
  c_exec
  exact h

def divZ : Expr := .mk (.arith .div (.signed 32) (lit 1 1) (lit 0 1) false) tInt .rvalue (pos 1)

/-- `return 1 / 0;` is undefined: no rule applies, and the goal is left. -/
example {Q : State → Prop} (h : Exec L E log Q (.stmt (.ret (some divZ)) k a stk m)) :
    Exec L E log Q (.stmt (.ret (some divZ)) k a stk m) := by
  c_exec
  exact h

/-- `int x = 1;` with no object for `x`: no rule applies, and the goal is
left. -/
example {Q : State → Prop} (_hn : a.locals "x" = none)
    (h : Exec L E log Q (.stmt (.init "x" #[.store #[] (lit 1 1)]) k a stk m)) :
    Exec L E log Q (.stmt (.init "x" #[.store #[] (lit 1 1)]) k a stk m) := by
  c_exec
  exact h

/-- Branches decided by a value and an arithmetic fact, or by a value
equality written the other way round. -/
example {e : Expr} {i : Int} (hv : pureVal ⟨L, a⟩ m e = some i) (hi : i = 1) :
    Exec L E log (fun st => st = .stmt .null k a stk m) (.stmt (.ite e .null (.expr incS)) k a stk m) := by
  c_exec
  exact .done rfl

example {e : Expr} (hz : some 0 = pureVal ⟨L, a⟩ m e) :
    Exec L E log (fun st => st = .stmt .null k a stk m) (.stmt (.ite e (.expr incS) .null) k a stk m) := by
  c_exec
  exact .done rfl

/-- An expression whose node is stuck on a variable is unknown, not
outside the rules: with its value given, `return` runs. -/
example {flag : Bool} (hv : (pureVal ⟨L, a⟩ m (.mk (if flag then .intConst 2 else .intConst 3) tInt .rvalue (pos 1))).isSome) :
    Exec L E log (fun st => ∃ v, st = .ret (.int v) k a stk m)
      (.stmt (.ret (some (.mk (if flag then .intConst 2 else .intConst 3) tInt .rvalue (pos 1)))) k a stk m) := by
  c_exec
  exact .done ⟨_, rfl⟩

/-- A caller's hypothesis named `hc` is not shadowed by the branch
hypotheses `c_exec` names itself. -/
example {e : Expr} (hv : (pureVal ⟨L, a⟩ m e).isSome)
    (hc : Exec L E log (fun st => st = .stmt .null k a stk m) (.stmt .null k a stk m)) :
    Exec L E log (fun st => st = .stmt .null k a stk m) (.stmt (.ite e .null .null) k a stk m) := by
  c_exec
  all_goals exact hc

/-- The invariant is the caller's: its `m'` is the caller's memory, not
the successor memory `int x;` introduces. -/
example {b : BlockId} {lv : LocalVar} (hb : a.locals "x" = some b) (hlv : a.localVar "x" = some lv)
    (hcomp : holdsComp lv.type.ty = false) (hn : objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty = some 4)
    {J : Mem → Mem → Prop} {m' : Mem} (hJ : ∀ x, J m' x) :
    Exec L E log (fun _ => True)
      (.stmt (.init "x" #[]) (.seq [.label "l" (.while (lit 0 1) .null)] k) a stk m) := by
  c_exec using loop "l" (inv := fun mm => J m' mm) (variant := fun _ => 0)
  all_goals first | exact hJ _ | (intro _ _; exact .done (.inl trivial))

/-- `n -= 4;` is a compound assignment of a pure value: `c_exec` runs it
by `exec_compoundStmt_auto`, leaving the stored value's computation and
the absence of overflow. -/
example (hT : L.target = Target.x86_64_linux) {b : BlockId} (hb : a.locals "n" = some b)
    (hd : declVol ⟨L, a⟩ (.local "n") = false) (hc : cellVal m b 4 true 4 = some 7) :
    Exec L E log (fun st => st = .stmt .null k a stk (storeMem m b 4 3))
      (.stmt (.expr (.mk (.compoundAssign .sub (.signed 32) (var "n" 1) (lit 4 1) tInt .usualArith .assign false)
        tInt .rvalue (pos 1))) k a stk m) := by
  have hA := hacc (L := L) (es := L.enums a.unit) hT
  have hb' : refBlock ⟨L, a⟩ (.local "n") = some b := hb
  have h7 : convInt L.target .int 7 = 7 := by rw [hT]; decide
  have h3 : convInt L.target .int 3 = 3 := by rw [hT]; decide
  have hv : cellOf m b 4 true 4 = 7 := by simp [cellOf, hc]
  have h4 : valOf L a m (lit 4 1) = 4 := rfl
  have hs : intArith .sub true 32 7 4 = some 3 := by decide
  c_exec
  · simp only [cpdOf, hv, h4, h7, hs, Option.getD_some, h3]
    exact .done rfl
  · simp [hv, h4, h7, hs]

end Edges

/-! ### Only the composites an object contains are checked for `const`

`struct A { int x; } a;` in a unit that also declares
`struct Unused { const int c; }`: `a`'s block has no `const` bit, so its
`int` member reads (`cellVal`), whatever the unrelated composite holds. -/

section ConstReach

def cfA : Composite :=
  { tag := some "A", isUnion := false, complete := true, hasFlexibleArray := false, packed := false,
    size := 4, align := 4, members := #[{ name := some "x", type := tInt, offset := 0, align := 4 }] }
def cfUnused : Composite :=
  { tag := some "Unused", isUnion := false, complete := true, hasFlexibleArray := false, packed := false,
    size := 4, align := 4,
    members := #[{ name := some "c", type := .mk (.int .int) { const := true } none, offset := 0, align := 4 }] }

/-- `a`, holding 7 in its member `x`, in the table `#[A, Unused]`. -/
def cfObj : ObjType :=
  { target := Target.x86_64_linux, unit := 0, comps := #[cfA, cfUnused], enums := #[],
    type := .mk (.composite 0) {} none }

def cfBlk : Block :=
  { size := 4, align := 4, contents := (fun j => .int (if j = 0 then 7 else 0)), alive := true, addr := none,
    exposed := false, born := 0, died := none, kind := .object true, owner := .unit,
    ty := .declared cfObj }

def cfMem : Mem :=
  { blocks := fun b => if b = 0 then some cfBlk else none, next := 1, clock := 0, ambRep := id,
    vaSlots := fun _ _ => none, vaLive := fun _ _ => false, retMasks := [], handoffViews := [] }

theorem cellVal_a_x : cellVal cfMem 0 4 true 4 = some 7 := by decide +kernel

/-- The const composite is not `const`-free, so the check does read the
members of the composites it reaches. -/
theorem constFreeIn_unused : constFreeIn #[cfA, cfUnused] (.mk (.composite 1) {} none) = false := by
  decide +kernel

end ConstReach

section UnnamedBitField

/-- `struct S { volatile unsigned : 3; int x; }`: the unnamed bit-field is
padding (C17 6.7.2.1p12) and holds no leaf, so `S` is volatile-free by
the check, and a cell of it may be read (`blockVolFree`). -/
def ubfVTy : QualType := .mk (.int .uint) { volatile := true } none

def ubfITy : QualType := .mk (.int .int) {} none

def ubfComps : Array Composite :=
  #[{ tag := some "S", isUnion := false, size := 8, align := 4, complete := true, hasFlexibleArray := false,
      packed := false,
      members := #[{ name := none, type := ubfVTy, offset := 0, align := 4,
                     bitField := some { unitOffset := 0, unitSize := 4, bitPos := 0, width := 3, «signed» := false } },
        { name := some "x", type := ubfITy, offset := 4, align := 4 }] }]

example : volFreeIn ubfComps (.mk (.composite 0) {} none) = true := by decide +kernel

/-- A named volatile bit-field still fails the check. -/
def ubfNamedComps : Array Composite :=
  #[{ tag := some "S", isUnion := false, size := 8, align := 4, complete := true, hasFlexibleArray := false,
      packed := false,
      members := #[{ name := some "v", type := ubfVTy, offset := 0, align := 4,
                     bitField := some { unitOffset := 0, unitSize := 4, bitPos := 0, width := 3, «signed» := false } },
        { name := some "x", type := ubfITy, offset := 4, align := 4 }] }]

example : volFreeIn ubfNamedComps (.mk (.composite 0) {} none) = false := by decide +kernel

end UnnamedBitField

/-! ### Callees that change the caller's memory (`TrackerTheorems/Logic/CallEff.lean`, `CompoundCall.lean`)

The interface `CalleeSpecR` and its two rules on small forms: `f((unsigned
long)g(1))` up to the call of `f` (`exec_call1CastR`), and `s += (unsigned
long)g(1)` for an `unsigned long` local `s` (`exec_cpdCastR`), the
compound assignment's facts (`CpdV`) built from the cell's, so that a
change to either rule's premises or to `CpdV` fails here. -/

namespace CallEff

def tUL : QualType := .mk (.int .ulong) {} none
def tV : QualType := .mk .void {} none
def gFty : FunType := .mk tInt [tInt] false true
def fFty : FunType := .mk tV [tUL] false true
def gArgs : Array Expr := #[lit 1 10]
/-- `unsigned long g(int)`, the callee of the bare-call fixtures: its call
is of type `unsigned long` (C17 6.5.2.2p5), with no conversion around it
in `s += g(1)` or `10UL / g(1)` (C17 6.3.1.8p1, both operands already of
the common type). -/
def gUFty : FunType := .mk tUL [tInt] false true
/-- `g`'s designator type and the type of its decay. -/
def gUT : QualType := .mk (.function gUFty) {} none
def gUP : QualType := .mk (.pointer gUT) {} none
/-- The argument list `(1)`, the `1` at column `c` of `u.c`. -/
def gUArgs (c : Nat) : Array Expr := #[.mk (.intConst 1) tInt .rvalue (posU c)]
/-- `s += g(1)`, as the frontend gives it (the `#guard` below). -/
def cpdCallE : Expr :=
  .mk (.compoundAssign .add (.unsigned 64) (.mk (.var (.local "s")) tUL .lvalue (posU 49))
    (callNE (.global "g" none) gUT (posU 54) gUP (posU 54) (gUArgs 56) gUFty false tUL .rvalue (posU 55))
    tUL .usualArith .assign false) tUL .rvalue (posU 51)
/-- `(10UL / g(1)) * 3UL`, as the frontend gives it (the `#guard` below). -/
def opCallE : Expr :=
  opCQE .div (.unsigned 64) (.mk (.intConst 10) tUL .rvalue (posU 55)) false tUL .rvalue (posU 60) (.global "g" none)
    gUT (posU 62) gUP (posU 62) (gUArgs 64) gUFty false tUL .rvalue (posU 63) .mul (.unsigned 64)
    (.mk (.intConst 3) tUL .rvalue (posU 70)) false tUL .rvalue (posU 68)

#guard bodyU? "unsigned long g(int); void f(unsigned long s) { s += g(1); }" == some (.block #[] #[.expr cpdCallE])
#guard bodyU? "unsigned long g(int); unsigned long f(void) { return (10UL / g(1)) * 3UL; }" ==
  some (.block #[] #[.ret (some opCallE)])
/-- `(unsigned long)g(1)`, of designator type `gT` and pointer type `gP`. -/
def castG (gT gP : QualType) : Expr :=
  castCE (.global "g" none) gT (pos 1) gP (pos 2) gArgs gFty false tInt .rvalue (pos 3) false tUL .rvalue (pos 4)

variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {I : Mem → Prop} {R : Mem → Mem → Prop}
  {bf bg : BlockId} {m₀ : Mem} {K : Cont} {stk : List Frame} {w : Int} {fT fP gT gP : QualType}

/-- A callee that keeps the caller's memory meets `CalleeSpecR` for `Keeps`. -/
example (hs : CalleeSpec L E log a I bg gArgs gFty [.int 1] (.int w)) :
    CalleeSpecR L E log a I Keeps bg gArgs gFty [.int 1] (.int w) := hs.toR

/-- `f((unsigned long)g(1))`, up to the call of `f`: its argument is `g`'s
value converted, in a memory `R` relates to the memory of the call. -/
example [E.PreTrue] (hs : CalleeSpecR L E log a I R bg gArgs gFty [.int 1] (.int w)) (hI : I m₀) (hok : MemOK m₀)
    (hbf : refBlock ⟨L, a⟩ (.global "f" none) = some bf) (hbg : refBlock ⟨L, a⟩ (.global "g" none) = some bg) :
    Exec L E log (fun s => ∃ M fpa, R m₀ M ∧ MemOK M ∧ Reads fpa ∧
        s = .expr (ready1 (.global "f" none) fT (pos 5) fP (pos 6) (castG gT gP) fFty false tV bf
          (convInt L.target .ulong w) fpa) .discard K a stk M)
      (.expr (.src (call1E (.global "f" none) fT (pos 5) fP (pos 6) (castG gT gP) fFty false tV .rvalue (pos 7)))
        .discard K a stk m₀) :=
  exec_call1CastR notAsm_discard hs hI hok hbf hbg rfl rfl rfl

/-- `s += (unsigned long)g(1)`, `s` an `unsigned long` local of block `b`
holding 5 and `g` returning 2, a memory `R` relates to the memory of the
call keeping `s`'s block: `s` ends holding 7, the expression's value. -/
example [E.PreTrue] (hT : L.target = Target.x86_64_linux) {b : BlockId} (hb : a.locals "s" = some b)
    (hd : declVol ⟨L, a⟩ (.local "s") = false) (hc : cellVal m₀ b 8 false 8 = some 5)
    (hs : CalleeSpecR L E log a I R bg gArgs gFty [.int 1] (.int 2)) (hI : I m₀) (hok : MemOK m₀)
    (hRb : ∀ M, R m₀ M → M.blocks b = m₀.blocks b) (hbg : refBlock ⟨L, a⟩ (.global "g" none) = some bg) :
    Exec L E log (fun st => ∃ M fp, R m₀ M ∧ MemOK M ∧
        st = .expr (.val (.int 7) fp) .discard K a stk (storeMem M b 8 7))
      (.expr (.src (.mk (.compoundAssign .add (.unsigned 64) (.mk (.var (.local "s")) tUL .lvalue (pos 8)) (castG gT gP)
        tUL .usualArith .assign false) tUL .rvalue (pos 9))) .discard K a stk m₀) := by
  have hacc : accessOf L.target (L.enums a.unit) tUL = some (.int 8 false, 8) := by rw [hT]; rfl
  have h2 : convInt L.target .ulong 2 = 2 := by rw [hT]; decide
  have h5 : convInt L.target .ulong 5 = 5 := by rw [hT]; decide
  have h7 : convInt L.target .ulong 7 = 7 := by rw [hT]; decide
  have hcpd : CpdV ⟨L, a⟩ m₀ (.mk (.var (.local "s")) tUL .lvalue (pos 8)) .add (.unsigned 64) tUL .usualArith .assign
      b 8 false 8 5 (convInt L.target .ulong 2) 7 .ulong :=
    ⟨⟨.local "s", tUL, pos 8, rfl, hb, rfl, hd, hacc, rfl⟩, hc, ⟨rfl, rfl⟩,
      ⟨.ulong, false, 64, rfl, rfl, by rw [h5, h2]; decide⟩⟩
  have := exec_cpdCastR (c := .discard) (kk := K) (stk := stk) (ty := tUL) (cat := .rvalue) (loc := pos 9)
    (fe := false) (lhs := .mk (.var (.local "s")) tUL .lvalue (pos 8)) (rg := .global "g" none) (tg := gT) (lvg := pos 1)
    (pTg := gP) (lfg := pos 2) (geng := false) (tyg := tInt) (catg := .rvalue) (lg := pos 3) (fe' := false) (tyc := tUL)
    (catc := .rvalue) (lc := pos 4) notAsm_discard hs hI hok hcpd hRb hbg rfl rfl rfl
  rwa [h7] at this

/-- `s += g(1)`, the call itself the right operand (`exec_cpdCallR`), `g`
an `unsigned long g(int)`, `s` an `unsigned long` local of block `b`
holding 5 and `g` returning 2: `s`
ends holding 7, the expression's value. -/
example [E.PreTrue] (hT : L.target = Target.x86_64_linux) {b : BlockId} (hb : a.locals "s" = some b)
    (hd : declVol ⟨L, a⟩ (.local "s") = false) (hc : cellVal m₀ b 8 false 8 = some 5)
    (hs : CalleeSpecR L E log a I R bg (gUArgs 56) gUFty [.int 1] (.int 2)) (hI : I m₀) (hok : MemOK m₀)
    (hRb : ∀ M, R m₀ M → M.blocks b = m₀.blocks b) (hbg : refBlock ⟨L, a⟩ (.global "g" none) = some bg) :
    Exec L E log (fun st => ∃ M fp, R m₀ M ∧ MemOK M ∧
        st = .expr (.val (.int 7) fp) .discard K a stk (storeMem M b 8 7))
      (.expr (.src cpdCallE) .discard K a stk m₀) := by
  have hacc : accessOf L.target (L.enums a.unit) tUL = some (.int 8 false, 8) := by rw [hT]; rfl
  have h5 : convInt L.target .ulong 5 = 5 := by rw [hT]; decide
  have h7 : convInt L.target .ulong 7 = 7 := by rw [hT]; decide
  have hcpd : CpdV ⟨L, a⟩ m₀ (.mk (.var (.local "s")) tUL .lvalue (posU 49)) .add (.unsigned 64) tUL .usualArith
      .assign b 8 false 8 5 2 7 .ulong :=
    ⟨⟨.local "s", tUL, posU 49, rfl, hb, rfl, hd, hacc, rfl⟩, hc, ⟨rfl, rfl⟩,
      ⟨.ulong, false, 64, rfl, rfl, by rw [h5]; decide⟩⟩
  have := exec_cpdCallR (c := .discard) (kk := K) (stk := stk) (ty := tUL) (cat := .rvalue) (loc := posU 51)
    (fe := false) (rg := .global "g" none) (tg := gUT) (lvg := posU 54) (pTg := gUP) (lfg := posU 54)
    (geng := false) (tyg := tUL) (catg := .rvalue) (lg := posU 55) notAsm_discard hs hI hok hcpd hRb hbg rfl
  rwa [h7] at this

/-- `(10UL / g(1)) * 3UL` as a whole expression (`exec_opCallQ`, the form
of `lcm`'s `a / gcd(a, b) * b`), `g` an `unsigned long g(int)` returning 2,
in `unsigned long` arithmetic: it reaches 15, in a sound memory keeping the
caller's. -/
example [E.PreTrue] (hs : CalleeSpec L E log a I bg (gUArgs 64) gUFty [.int 1] (.int 2))
    (hI : ∀ M, Keeps m₀ M → MemOK M → I M) (hok : MemOK m₀)
    (hbg : refBlock ⟨L, a⟩ (.global "g" none) = some bg) :
    Exec L E log (fun s => ∃ M fp, Keeps m₀ M ∧ MemOK M ∧ s = .expr (.val (.int 15) fp) .discard K a stk M)
      (.expr (.src opCallE) .discard K a stk m₀) :=
  exec_opCallQ (x := 10) (y := 3) (z := 5) notAsm_discard hs hI hok hbg rfl rfl (by simp [pureVal])
    (by decide) rfl (by simp [pureVal]) (by decide)

end CallEff

/-! ### The rules for `roman`: `I op c`, `*(O + I) = R`, `x = c`, and a
call changing the caller's memory

Each statement applied as the rules state it, so that a change to a
rule's premises or conclusion fails here. -/

namespace RomanRules

variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {Q : State → Prop} {K : Cont}
  {stk : List Frame}

/-- `while (d-- > 0) body`: the test reads `d`'s old value, the store of
the new one made before the body or the exit. -/
example {lhs : Expr} {inc : Bool} {kd : ArithKind} {ct : QualType} {b n : Nat} {s : Bool} {al : Nat} {x r : Int}
    {kl : IntKind} {kc : CmpKind} {o : CmpOp} {fe fe' : Bool} {tyI tyC ty : QualType} {catI catC cat : ValueCat}
    {locI locC loc : SrcPos} {c : Int} {body : Stmt} (ha : Inc ⟨L, a⟩ m lhs inc kd ct b n s al x r kl)
    (hk : cmpIsInt kc)
    (ht : cmpRes o (incVal L.target false kl x r) c ≠ 0 →
      Exec L E log Q (.stmt body (.loopWhile (.mk (.cmp o kc (.mk (.incDec false inc lhs kd ct fe) tyI catI locI)
        (.mk (.intConst c) tyC catC locC) fe') ty cat loc) body K) a stk (storeMem m b n (convInt L.target kl r))))
    (hf : cmpRes o (incVal L.target false kl x r) c = 0 →
      Exec L E log Q (.stmt .null K a stk (storeMem m b n (convInt L.target kl r)))) :
    Exec L E log Q (.stmt (.while (.mk (.cmp o kc (.mk (.incDec false inc lhs kd ct fe) tyI catI locI)
      (.mk (.intConst c) tyC catC locC) fe') ty cat loc) body) K a stk m) :=
  exec_whileInc ha hk ht hf

/-- `*(O + I) = R;`, `out[len++] = c;`: both stores made. -/
example {S : IAS} (hS : S.OK L a m)
    (h : Exec L E log Q (.stmt .null K a stk (setMem (S.mS L.target m) S.bo S.off S.bs))) :
    Exec L E log Q (.stmt (.expr S.A) K a stk m) :=
  exec_asgIncStmt hS h

/-- `x = c;`, `c` a condition: the store into a memory the start observes. -/
example {lhs rhs : Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {b n : Nat} {s : Bool} {al : Nat} {v : Int}
    (ha : AsgCnd ⟨L, a⟩ m lhs rhs b n s al v)
    (h : ∀ m', Observed m m' → Exec L E log Q (.stmt .null K a stk (storeMem m' b n v))) :
    Exec L E log Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) K a stk m) :=
  exec_assignCStmt ha h

/-- `x = 1 || 0;`, `x` an `int` local in cell `b`: `1` is stored. -/
example (hT : L.target = Target.x86_64_linux) {b : BlockId} (hb : a.locals "x" = some b)
    (hd : declVol ⟨L, a⟩ (.local "x") = false) (hc : CellAt m b 4 4)
    (h : ∀ m', Observed m m' → Exec L E log Q (.stmt .null K a stk (storeMem m' b 4 1))) :
    Exec L E log Q (.stmt (.expr (.mk (.assign (.mk (.var (.local "x")) tInt .lvalue (pos 1))
      (.mk (.logOr (lit 1 2) (lit 0 3)) tInt .rvalue (pos 4))) tInt .rvalue (pos 5))) K a stk m) :=
  exec_assignCStmt (s := true) (al := 4)
    ⟨⟨.local "x", tInt, pos 1, rfl, by simp [refBlock, hb], rfl, hd, by rw [hT]; rfl⟩, hc, by
      simp [condVal, pureVal, lit]⟩ h

/-- `x = g(e₁, …, eₙ);`, the callee changing the caller's memory: the
store into the memory the call returns in, the caller's invariant `P`
holding there. -/
example [E.PreTrue] {I P : Mem → Prop} {R : Mem → Mem → Prop} {lhs : Expr} {rg : VarRef} {tg pTg tyg ty : QualType}
    {lvg lfg lg loc : SrcPos} {es : Array Expr} {ftyg : FunType} {geng : Bool} {catg cat : ValueCat} {bg : BlockId}
    {b n : Nat} {sg : Bool} {al : Nat} {v : Int} {vs : List Val}
    (hs : CalleeSpecR L E log a I R bg es ftyg vs (.int v)) (hP₀ : P m)
    (hPR : ∀ M M₂, P M → MemOK M → R M M₂ → MemOK M₂ → P M₂) (hI : ∀ M, P M → MemOK M → I M) (hok : MemOK m)
    (hlv : ∀ M, P M → AsgVar ⟨L, a⟩ M lhs b n sg al) (hbg : refBlock ⟨L, a⟩ rg = some bg)
    (hpv : ∀ M, P M → argVals ⟨L, a⟩ M es.toList = some vs)
    (h : ∀ M, P M → MemOK M → Exec L E log Q (.stmt .null K a stk (storeMem M b n v))) :
    Exec L E log Q
      (.stmt (.expr (.mk (.assign lhs (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg)) ty cat loc)) K a stk m) :=
  exec_asgCallVRStmt hs hP₀ hPR hI hok hlv hbg hpv h

/-- `x = g(e₁, …, eₙ);` with an invariant after the call: the callee's
return establishes `P'`, stronger than `P`, and the store is into a
memory with `P'`. -/
example [E.PreTrue] {I P P' : Mem → Prop} {R : Mem → Mem → Prop} {lhs : Expr} {rg : VarRef}
    {tg pTg tyg ty : QualType} {lvg lfg lg loc : SrcPos} {es : Array Expr} {ftyg : FunType} {geng : Bool}
    {catg cat : ValueCat} {bg : BlockId} {b n : Nat} {sg : Bool} {al : Nat} {v : Int} {vs : List Val}
    (hs : CalleeSpecR L E log a I R bg es ftyg vs (.int v)) (hP₀ : P m)
    (hPR : ∀ M M₂, P M → MemOK M → R M M₂ → MemOK M₂ → P' M₂) (hP' : ∀ M, P' M → P M)
    (hI : ∀ M, P M → MemOK M → I M) (hok : MemOK m)
    (hlv : ∀ M, P M → AsgVar ⟨L, a⟩ M lhs b n sg al) (hbg : refBlock ⟨L, a⟩ rg = some bg)
    (hpv : ∀ M, P M → argVals ⟨L, a⟩ M es.toList = some vs)
    (h : ∀ M, P' M → MemOK M → Exec L E log Q (.stmt .null K a stk (storeMem M b n v))) :
    Exec L E log Q
      (.stmt (.expr (.mk (.assign lhs (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg)) ty cat loc)) K a stk m) :=
  exec_asgCallVRPStmt hs hP₀ hPR hP' hI hok hlv hbg hpv h

/-- An assignment's node does not step while its right operand is
unevaluated: each rule for the node takes it done. -/
example {X : Ctx} {l r e : Expr} {ty : QualType} {p : Ptr} {fp : Footprint} {r' : RExpr} {m m' : Mem} :
    ¬ Red X (.op (.assign l r) ty [.loc p fp, .src e]) m r' m' := fun hred => by
  simpa [RExpr.done] using red_assign_rdone (fun _ _ h => by cases h) (fun _ _ h => by cases h) hred

end RomanRules

/-! ### The rules for `digits`: `do … while`, `*(O + I) = g()` and
`g(*(O + I))`

Each statement applied as the rules state it, so that a change to a
rule's premises or conclusion fails here. -/

namespace DigitsRules

variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {Q : State → Prop} {K : Cont}
  {stk : List Frame}

/-- `do body while (c);`: the body first. -/
example {body : Stmt} {c : Expr} (h : Exec L E log Q (.stmt body (.loopDo body c K) a stk m)) :
    Exec L E log Q (.stmt (.doWhile body c) K a stk m) :=
  exec_doWhile h

/-- The end of the body: the test's value decides, the statement again
or its end. -/
example {body : Stmt} {c : Expr} {x : Int} (hv : pureVal ⟨L, a⟩ m c = some x)
    (ht : x ≠ 0 → Exec L E log Q (.stmt (.doWhile body c) K a stk m))
    (hf : x = 0 → Exec L E log Q (.stmt .null K a stk m)) :
    Exec L E log Q (.stmt .null (.loopDo body c K) a stk m) :=
  exec_nullDo hv ht hf

/-- `buf[len++] = next_digit();`: from a base memory before the call
(`G₀`), every order of the increment, the call and the store ends in a
base memory after the call (`G₁`) with the value written; the call made
before or after the increment's store (`hR₀`, `hR₁`). -/
example [E.PreTrue] {S : IAS} {g : GC} {I : Mem → Prop} {Rr : Mem → Mem → Prop} {G G₀ G₁ : Mem → Prop}
    {ec : ExprCont} (hc : NotAsm ec) (hG : G₀ m) (hG₀ : ∀ mb, G₀ mb → G mb) (hG₁ : ∀ mb, G₁ mb → G mb)
    (hOK : ∀ mb, G mb → S.OK L a mb ∧ MemOK mb ∧ MemOK (S.mS L.target mb))
    (hI : ∀ mb, G₀ mb → I mb ∧ I (S.mS L.target mb))
    (hne : ∀ mb, G mb → S.mS L.target mb ≠ mb)
    (hag : ∀ mb mb', G mb → G mb' →
      (∀ e₀, Sub e₀ S.O → ValsAgree ⟨L, a⟩ mb' mb e₀) ∧ ∀ e₀, Sub e₀ S.lv → ValsAgree ⟨L, a⟩ mb' mb e₀)
    (hb : refBlock ⟨L, a⟩ g.r = some g.bf) (hs : CalleeSpecR L E log a I Rr g.bf #[] g.fty [] S.w)
    (hR₀ : ∀ mb M, G₀ mb → Rr mb M → MemOK M → G₁ M)
    (hR₁ : ∀ mb M, G₀ mb → Rr (S.mS L.target mb) M → MemOK M → ∃ mb', G₁ mb' ∧ M = S.mS L.target mb') :
    Exec L E log (fun st => ∃ mb fp, G₁ mb ∧
        st = .expr (.val S.w fp) ec K a stk (setMem (S.mS L.target mb) S.bo S.off S.bs))
      (.expr (.src (S.AC g)) ec K a stk m) :=
  exec_asgIncCall hc hG hG₀ hG₁ hOK hI hne hag hb hs hR₀ hR₁

/-- `putchar(buf[--len]);`: the call reached ready, its argument the
byte read and converted, the decrement's store made. -/
example [E.PreTrue] {S : IAS} {D : LdC} {g : GC} {n : Nat} {sg : Bool} {al : Nat} {c : Int} {kC kA : IntKind}
    {ec : ExprCont} (hS : S.OK L a m) (hD : D.OK L a m S n sg al c kC kA) (hc : NotAsm ec)
    (hb : refBlock ⟨L, a⟩ g.r = some g.bf) :
    Exec L E log (fun s => ∃ fpa, WAt S.bx fpa ∧
        s = .expr (ready1 g.r g.t g.lv g.pT g.lf (D.Ac S) g.fty g.gen g.ty g.bf (convInt L.target kA c) fpa)
          ec K a stk (S.mS L.target m))
      (.expr (.src (call1E g.r g.t g.lv g.pT g.lf (D.Ac S) g.fty g.gen g.ty g.cat g.l)) ec K a stk m) :=
  exec_call1Inc hS hD hc hb _ m .src

/-- The types of the other new lemmas the digits proof uses, restated in full, so that a change to
any premise fails here and not only in a tracker file. -/
example : ∀ {L : VerifiedCC.C.Linked} {E : VerifiedCC.C.EnvSpec}
      {log : List VerifiedCC.C.Event} {a : VerifiedCC.C.Act} {m : VerifiedCC.C.Mem} {r : LeanCFrontend.Ast.VarRef}
      {t : LeanCFrontend.Ast.QualType} {lv : LeanCFrontend.SrcPos} {pT : LeanCFrontend.Ast.QualType}
      {lf : LeanCFrontend.SrcPos} {e : LeanCFrontend.Ast.Expr} {fty : LeanCFrontend.Ast.FunType} {gen : Bool}
      {ty : LeanCFrontend.Ast.QualType} {bf : VerifiedCC.C.BlockId} {v : Int} {fpa : VerifiedCC.C.Footprint}
      {c : VerifiedCC.C.ExprCont} {kk : VerifiedCC.C.Cont} {stk : List VerifiedCC.C.Frame} [VerifiedCC.C.EnvSpec.PreTrue E]
      {P : List VerifiedCC.C.Event → Prop} {W Q : VerifiedCC.C.State × List VerifiedCC.C.Event → Prop},
      (∀ (c : VerifiedCC.C.State × List VerifiedCC.C.Event), VerifiedCC.Logic.PutW c → W c) →
        VerifiedCC.C.EnvSpec.contract E "putchar" = VerifiedCC.C.Libc.putchar →
          (¬∃ (d : Nat × LeanCFrontend.Ast.FunctionDecl),
                d ∈ VerifiedCC.C.Linked.funDecls L (VerifiedCC.C.Sym.mk Option.none "putchar") ∧
                  LeanCFrontend.Ast.FunctionDecl.noreturn (Prod.snd d) = Bool.true) →
            VerifiedCC.Logic.NotAsm c →
              (∃ (blk : VerifiedCC.C.Block),
                  VerifiedCC.C.Mem.blocks m bf = Option.some blk ∧
                    VerifiedCC.C.Block.alive blk = Bool.true ∧
                      VerifiedCC.C.Block.kind blk = VerifiedCC.C.BlockKind.function Option.none "putchar") →
                LeanCFrontend.Ast.QualType.ty (LeanCFrontend.Ast.Expr.ty e) =
                    LeanCFrontend.Ast.CType.int LeanCFrontend.IntKind.int →
                  VerifiedCC.C.scalarSize (VerifiedCC.C.Linked.target L)
                        #[] (LeanCFrontend.Ast.CType.int LeanCFrontend.IntKind.int) =
                      Option.some 4 →
                    LeanCFrontend.Target.isSigned (VerifiedCC.C.Linked.target L) LeanCFrontend.IntKind.int = Bool.true →
                      LeanCFrontend.Ast.CType.nonAtomic
                            (LeanCFrontend.Ast.QualType.ty (LeanCFrontend.Ast.FunType.ret fty)) =
                          LeanCFrontend.Ast.CType.int LeanCFrontend.IntKind.int →
                        VerifiedCC.C.noAbiTy (VerifiedCC.C.Linked.target L)
                              (LeanCFrontend.Ast.QualType.ty (LeanCFrontend.Ast.FunType.ret fty)) =
                            Bool.false →
                          (∃ (h : Nat),
                              ∃ (t' : LeanCFrontend.Ast.FunType),
                                ∃ (knr : Bool),
                                  VerifiedCC.C.ExtCallOK L E m (VerifiedCC.C.Act.unit a) "putchar" fty
                                    [LeanCFrontend.Ast.QualType.ty (LeanCFrontend.Ast.Expr.ty e)] [VerifiedCC.C.Val.int v] h
                                    t' knr) →
                            VerifiedCC.C.Mem.EnvClosed m →
                            VerifiedCC.C.Mem.SharedResolved m →
                              P log →
                                (∀ (sp : Nat),
                                    P
                                      (log ++
                                        [VerifiedCC.C.Event.extCall "putchar"
                                            [VerifiedCC.C.AbiVal.mk 32 (BitVec.ofInt 32 v)] sp])) →
                                  (∀ (sp h : Nat) (t' : LeanCFrontend.Ast.FunType) (knr : Bool) (rv : BitVec 32)
                                      (ops : List VerifiedCC.C.EnvOp),
                                      VerifiedCC.C.ExtCallOK L E m (VerifiedCC.C.Act.unit a) "putchar" fty
                                          [LeanCFrontend.Ast.QualType.ty (LeanCFrontend.Ast.Expr.ty e)]
                                          [VerifiedCC.C.Val.int v] h t' knr →
                                        VerifiedCC.Logic.PutcharRet (BitVec.ofInt 32 v) rv ops →
                                          TrackerTheorems.Run.Reach (VerifiedCC.C.openLTS L E)
                                            (fun (c : VerifiedCC.C.State × List VerifiedCC.C.Event) => P (Prod.snd c)) W Q
                                            (VerifiedCC.C.State.expr
                                                (VerifiedCC.C.RExpr.val (VerifiedCC.C.Val.int (BitVec.toInt rv))
                                                  (VerifiedCC.C.Footprint.settleCall fpa))
                                                c kk a stk (VerifiedCC.C.Mem.recordExt m "putchar" h
                                                  { unit := VerifiedCC.C.Act.unit a, fty := fty,
                                                    argTys := [LeanCFrontend.Ast.CType.int LeanCFrontend.IntKind.int],
                                                    vals := [VerifiedCC.C.Val.int v] }),
                                              log ++
                                                [VerifiedCC.C.Event.extCall "putchar"
                                                    [VerifiedCC.C.AbiVal.mk 32 (BitVec.ofInt 32 v)] sp,
                                                  VerifiedCC.C.Event.extRet (Option.some (VerifiedCC.C.AbiVal.mk 32 rv))
                                                    ops])) →
                                    VerifiedCC.C.Act.outDest a = Option.none →
                                    TrackerTheorems.Run.Reach (VerifiedCC.C.openLTS L E)
                                      (fun (c : VerifiedCC.C.State × List VerifiedCC.C.Event) => P (Prod.snd c)) W Q
                                      (VerifiedCC.C.State.expr (VerifiedCC.Logic.ready1 r t lv pT lf e fty gen ty bf v fpa)
                                          c kk a stk m,
                                        log) :=
  @VerifiedCC.Logic.reach_putchar

example : ∀ {L : VerifiedCC.C.Linked} {E : VerifiedCC.C.EnvSpec} [VerifiedCC.C.EnvSpec.PreTrue E]
      {log : List VerifiedCC.C.Event} {r : VerifiedCC.C.RExpr} {c : VerifiedCC.C.ExprCont} {k : VerifiedCC.C.Cont}
      {a : VerifiedCC.C.Act} {stk : List VerifiedCC.C.Frame} {m : VerifiedCC.C.Mem},
      (∀ (r₀ x r' : VerifiedCC.C.RExpr),
          VerifiedCC.C.Plug r r₀ x r' → VerifiedCC.Logic.Inert L a m r₀ ∨ VerifiedCC.Logic.CallAt r₀) →
        (∀ (r₀ x r' : VerifiedCC.C.RExpr),
            VerifiedCC.C.PlugRet r r₀ x r' → VerifiedCC.Logic.Inert L a m r₀ ∨ VerifiedCC.Logic.CallAt r₀) →
          ¬VerifiedCC.C.ExprConflict r →
            VerifiedCC.C.RExpr.done r = Option.none →
              VerifiedCC.Logic.NotAsm c →
                (∀ (fn : LeanCFrontend.Ast.Expr) (args : Array LeanCFrontend.Ast.Expr) (fty : LeanCFrontend.Ast.FunType)
                    (gen : Bool) (ty : LeanCFrontend.Ast.QualType) (kids : List VerifiedCC.C.RExpr)
                    (x e' : VerifiedCC.C.RExpr),
                    VerifiedCC.C.Plug r (VerifiedCC.C.RExpr.op (LeanCFrontend.Ast.ExprNode.call fn args fty gen) ty kids) x
                        e' →
                      (∀ (k : VerifiedCC.C.RExpr), k ∈ kids → Option.isSome (VerifiedCC.C.RExpr.done k) = Bool.true) →
                        VerifiedCC.C.RExpr.rmwOpen r = Bool.false →
                          ∃ (l : Option VerifiedCC.C.Event),
                            ∃ (s : VerifiedCC.C.State), VerifiedCC.C.CallStep L E log r c k a stk m l s) →
                  ∀ {l : Option VerifiedCC.C.Event} {s : VerifiedCC.C.State},
                    VerifiedCC.C.Step L E log (VerifiedCC.C.State.expr r c k a stk m) l s →
                      (l = Option.none ∧
                          ∃ (r₀ : VerifiedCC.C.RExpr),
                            ∃ (x : VerifiedCC.C.RExpr),
                              ∃ (r' : VerifiedCC.C.RExpr),
                                ∃ (m' : VerifiedCC.C.Mem),
                                  VerifiedCC.C.Plug r r₀ x r' ∧
                                    VerifiedCC.Logic.Inert L a m r₀ ∧
                                      VerifiedCC.C.Red (VerifiedCC.C.Ctx.mk L a) r₀ m x m' ∧
                                        s = VerifiedCC.C.State.expr r' c k a stk m') ∨
                        VerifiedCC.C.CallStep L E log r c k a stk m l s :=
  @VerifiedCC.Logic.step_callsA

example : ∀ {L : VerifiedCC.C.Linked} {a : VerifiedCC.C.Act} {m : VerifiedCC.C.Mem}
      {S : VerifiedCC.Logic.IAS},
      VerifiedCC.Logic.IAS.OK L a m S →
        ∀ {M : VerifiedCC.C.Mem},
          VerifiedCC.Logic.SlotAt M (VerifiedCC.Logic.IAS.bo S) (VerifiedCC.Logic.IAS.off S)
              (VerifiedCC.C.Chunk.size (VerifiedCC.Logic.IAS.c S)) (VerifiedCC.Logic.IAS.alA S) →
            ∀ {R : LeanCFrontend.Ast.Expr} {kL kR : VerifiedCC.C.RExpr},
              (Option.isSome (VerifiedCC.C.RExpr.done kL) = Bool.true →
                  ∃ (fp : VerifiedCC.C.Footprint),
                    kL = VerifiedCC.C.RExpr.loc (VerifiedCC.Logic.IAS.q S) fp ∧
                      VerifiedCC.Logic.WAt (VerifiedCC.Logic.IAS.bx S) fp) →
                (∀ (x : LeanCFrontend.Ast.Expr) (c : LeanCFrontend.Ast.CompositeId) (i : Nat)
                    (t : LeanCFrontend.Ast.QualType) (ks : List VerifiedCC.C.RExpr),
                    kL ≠ VerifiedCC.C.RExpr.op (LeanCFrontend.Ast.ExprNode.bitField x c i) t ks) →
                  (Option.isSome (VerifiedCC.C.RExpr.done kR) = Bool.true →
                      ∃ (fp : VerifiedCC.C.Footprint),
                        VerifiedCC.Logic.Reads fp ∧ kR = VerifiedCC.C.RExpr.val (VerifiedCC.Logic.IAS.w S) fp) →
                    VerifiedCC.Logic.TAvoid (VerifiedCC.Logic.IAS.bx S) kR →
                      VerifiedCC.Logic.Inert L a M
                        (VerifiedCC.C.RExpr.op (LeanCFrontend.Ast.ExprNode.assign (VerifiedCC.Logic.IAS.Lx S) R)
                          (VerifiedCC.Logic.IAS.ty S) [kL, kR]) :=
  @VerifiedCC.Logic.IAS.OK.inert_asgR

example : ∀ {L : VerifiedCC.C.Linked} {E : VerifiedCC.C.EnvSpec}
      {log : List VerifiedCC.C.Event} {a : VerifiedCC.C.Act} {I : VerifiedCC.C.Mem → Prop}
      {R : VerifiedCC.C.Mem → VerifiedCC.C.Mem → Prop} {bg : VerifiedCC.C.BlockId} {fty : LeanCFrontend.Ast.FunType}
      {w : VerifiedCC.C.Val},
      VerifiedCC.Logic.CalleeSpecR L E log a I R bg #[] fty [] w →
        ∀ {Q : VerifiedCC.C.State → Prop} {r : VerifiedCC.C.RExpr} {c : VerifiedCC.C.ExprCont} {k : VerifiedCC.C.Cont}
          {stk : List VerifiedCC.C.Frame} {m : VerifiedCC.C.Mem},
          VerifiedCC.Logic.MemOK m →
            I m →
              (∀ (fn : LeanCFrontend.Ast.Expr) (args : Array LeanCFrontend.Ast.Expr) (fty' : LeanCFrontend.Ast.FunType)
                  (gen : Bool) (ty : LeanCFrontend.Ast.QualType) (kids : List VerifiedCC.C.RExpr)
                  (x e' : VerifiedCC.C.RExpr),
                  VerifiedCC.C.Plug r (VerifiedCC.C.RExpr.op (LeanCFrontend.Ast.ExprNode.call fn args fty' gen) ty kids) x
                      e' →
                    (∀ (kd : VerifiedCC.C.RExpr), kd ∈ kids → Option.isSome (VerifiedCC.C.RExpr.done kd) = Bool.true) →
                      ∃ (fn' : LeanCFrontend.Ast.Expr),
                        ∃ (gen' : Bool),
                          ∃ (ty' : LeanCFrontend.Ast.QualType),
                            VerifiedCC.C.RExpr.op (LeanCFrontend.Ast.ExprNode.call fn args fty' gen) ty kids =
                              VerifiedCC.C.RExpr.op (LeanCFrontend.Ast.ExprNode.call fn' #[] fty gen') ty'
                                [VerifiedCC.C.RExpr.val (VerifiedCC.C.Val.ptr (VerifiedCC.C.Ptr.blk bg 0 .whole)) []]) →
                (∀ (fn : LeanCFrontend.Ast.Expr) (gen : Bool) (ty : LeanCFrontend.Ast.QualType) (e' : VerifiedCC.C.RExpr),
                    VerifiedCC.C.Plug r
                        (VerifiedCC.C.RExpr.op (LeanCFrontend.Ast.ExprNode.call fn #[] fty gen) ty
                          [VerifiedCC.C.RExpr.val (VerifiedCC.C.Val.ptr (VerifiedCC.C.Ptr.blk bg 0 .whole)) []])
                        (VerifiedCC.C.RExpr.hole []) e' →
                      (∃ (e'' : VerifiedCC.C.RExpr),
                          VerifiedCC.C.PlugRet e' (VerifiedCC.C.RExpr.hole []) (VerifiedCC.C.RExpr.val w []) e'') ∧
                        ∀ (M : VerifiedCC.C.Mem) (fp : VerifiedCC.C.Footprint) (e'' : VerifiedCC.C.RExpr),
                          R m M →
                            VerifiedCC.Logic.MemOK M →
                              VerifiedCC.C.PlugRet e' (VerifiedCC.C.RExpr.hole fp)
                                  (VerifiedCC.C.RExpr.val w (VerifiedCC.C.Footprint.settleCall fp)) e'' →
                                VerifiedCC.Logic.Exec L E log Q (VerifiedCC.C.State.expr e'' c k a stk M)) →
                  ∀ {l : Option VerifiedCC.C.Event} {s : VerifiedCC.C.State},
                    VerifiedCC.C.CallStep L E log r c k a stk m l s → l = Option.none ∧ VerifiedCC.Logic.Exec L E log Q s :=
  @VerifiedCC.Logic.CalleeSpecR.exec0

end DigitsRules

/-! ### Relational pointer comparison, identity pointer casts and `break`

The constructs of revcast.c's `reverse` and `main`:
`while (lo < hi)` for two `char *` into one object (`Red.ptrRel`, C17
6.5.8p5: `condVal_ptrRel`, the comparison of the offsets; pointers into
two blocks are outside `condVal`), `(char *)s` for `char *s`, an identity
cast the frontend elaborates as `.conv .cast` (`ptrVal_cast`, C17
6.5.4p5; a `.cast` to an incompatible pointer type is outside `ptrVal`),
and `break` out of `for (;;)` (`exec_break`). -/

namespace RevcastRules

variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {Q : State → Prop} {k : Cont}
  {stk : List Frame}

def tCh : QualType := .mk (.int .char) {} none
def tPCh : QualType := .mk (.pointer tCh) {} none
/-- `lo < hi`, two `char *` locals. -/
def ltE : Expr := .mk (.cmp .lt .pointer (rdU "lo" tPCh 1) (rdU "hi" tPCh 2) false) tInt .rvalue (posU 1)
/-- `(char *)s`, `s` a `char *` local. -/
def castE : Expr := .mk (.conv .cast (rdU "s" tPCh 2) true false []) tPCh .rvalue (posU 1)
/-- `(char *)p` tagged `.cast`, `p` an `int *` local: no identity cast. -/
def castBadE : Expr := .mk (.conv .cast (rdU "p" tPInt 2) true false []) tPCh .rvalue (posU 1)

/-- A `char *` local read whole. -/
theorem chRd_val (hT : L.target = Target.x86_64_linux) {x : String} {c : Nat} {bp : BlockId} {q : Ptr}
    (hbp : a.locals x = some bp) (hd : declVol ⟨L, a⟩ (.local x) = false) (hp : ptrCellAt m bp 0 8 = some q) :
    ptrVal ⟨L, a⟩ m (rdU x tPCh c) = some q := by
  have ha : accessOf L.target (L.enums a.unit) tPCh = some (.ptr, 8) := by rw [hT]; rfl
  have ht : ptrTy tPCh = true := rfl
  simp [rdU, ptrVal, readPtr, ht, hd, refBlock, hbp, ha, hp]

/-- `lo < hi` for two pointers into one live object: their offsets compared. -/
theorem ltE_val (hT : L.target = Target.x86_64_linux) {bl bh b o₁ o₂ : Nat} (hbl : a.locals "lo" = some bl)
    (hbh : a.locals "hi" = some bh) (hdl : declVol ⟨L, a⟩ (.local "lo") = false)
    (hdh : declVol ⟨L, a⟩ (.local "hi") = false) (hl : ptrCellAt m bl 0 8 = some (.blk b o₁ .whole))
    (hh : ptrCellAt m bh 0 8 = some (.blk b o₂ .whole)) (hlo : m.isLiveObject b) :
    condVal ⟨L, a⟩ m ltE = some (if o₁ < o₂ then 1 else 0) := by
  rw [ltE, condVal_ptrRel (.inl rfl) (chRd_val hT hbl hdl hl) (chRd_val hT hbh hdh hh) hlo]
  by_cases h : o₁ < o₂ <;> simp [cmpNum, h]

/-- Two pointers into different blocks are outside `condVal` (C17
6.5.8p5 leaves their relational comparison undefined). -/
theorem ltE_none (hT : L.target = Target.x86_64_linux) {bl bh b b' o₁ o₂ : Nat} (hbl : a.locals "lo" = some bl)
    (hbh : a.locals "hi" = some bh) (hdl : declVol ⟨L, a⟩ (.local "lo") = false)
    (hdh : declVol ⟨L, a⟩ (.local "hi") = false) (hl : ptrCellAt m bl 0 8 = some (.blk b o₁ .whole))
    (hh : ptrCellAt m bh 0 8 = some (.blk b' o₂ .whole)) (hb : b ≠ b') :
    condVal ⟨L, a⟩ m ltE = none := by
  simp [ltE, condVal, ptrRelVal, chRd_val hT hbl hdl hl, chRd_val hT hbh hdh hh, hb]

/-- `x o y`, `o` a relational operator, two `char *` locals. -/
def relE (o : CmpOp) (x y : String) : Expr :=
  .mk (.cmp o .pointer (rdU x tPCh 1) (rdU y tPCh 2) false) tInt .rvalue (posU 1)

/-- `x o y` for two pointers into one live object: their offsets compared
with `o`. -/
theorem relE_val (hT : L.target = Target.x86_64_linux) {o : CmpOp} {x y : String} {bx byk b ox oy : Nat}
    (ho : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge) (hbx : a.locals x = some bx) (hby : a.locals y = some byk)
    (hdx : declVol ⟨L, a⟩ (.local x) = false) (hdy : declVol ⟨L, a⟩ (.local y) = false)
    (hx : ptrCellAt m bx 0 8 = some (.blk b ox .whole)) (hy : ptrCellAt m byk 0 8 = some (.blk b oy .whole))
    (hlo : m.isLiveObject b) :
    condVal ⟨L, a⟩ m (relE o x y) = some (if cmpNum o (ox : Int) (oy : Int) then 1 else 0) :=
  condVal_ptrRel ho (chRd_val hT hbx hdx hx) (chRd_val hT hby hdy hy) hlo

section RelOps
variable (hT : L.target = Target.x86_64_linux) {bl bh b : Nat} (hbl : a.locals "lo" = some bl)
  (hbh : a.locals "hi" = some bh) (hdl : declVol ⟨L, a⟩ (.local "lo") = false)
  (hdh : declVol ⟨L, a⟩ (.local "hi") = false) (hlo : m.isLiveObject b)
include hT hbl hbh hdl hdh hlo

/-- `hi > lo`, the operands reversed, `lo` the start of a 4-byte array and
`hi` its end (one past its last element, C17 6.5.8p5): true. -/
example (hl : ptrCellAt m bl 0 8 = some (.blk b 0 .whole)) (hh : ptrCellAt m bh 0 8 = some (.blk b 4 .whole)) :
    condVal ⟨L, a⟩ m (relE .gt "hi" "lo") = some 1 := by
  rw [relE_val hT (.inr (.inl rfl)) hbh hbl hdh hdl hh hl hlo]; decide

/-- `lo <= hi` and `lo >= hi` for two equal one-past pointers of a 4-byte
array are true, `lo < hi` and `lo > hi` false: the non-strict operators
are not the strict ones (C17 6.5.8p5, p6). -/
example (hl : ptrCellAt m bl 0 8 = some (.blk b 4 .whole)) (hh : ptrCellAt m bh 0 8 = some (.blk b 4 .whole)) :
    condVal ⟨L, a⟩ m (relE .le "lo" "hi") = some 1 ∧ condVal ⟨L, a⟩ m (relE .ge "lo" "hi") = some 1 ∧
      condVal ⟨L, a⟩ m (relE .lt "lo" "hi") = some 0 ∧ condVal ⟨L, a⟩ m (relE .gt "lo" "hi") = some 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [relE_val hT (.inr (.inr (.inl rfl))) hbl hbh hdl hdh hl hh hlo]; decide
  · rw [relE_val hT (.inr (.inr (.inr rfl))) hbl hbh hdl hdh hl hh hlo]; decide
  · rw [relE_val hT (.inl rfl) hbl hbh hdl hdh hl hh hlo]; decide
  · rw [relE_val hT (.inr (.inl rfl)) hbl hbh hdl hdh hl hh hlo]; decide

end RelOps

/-- Two pointers into one dead block are outside `condVal` (C17 6.2.4p2:
the object's lifetime has ended). -/
theorem ltE_none_dead (hT : L.target = Target.x86_64_linux) {bl bh b o₁ o₂ : Nat} {blk : Block}
    (hbl : a.locals "lo" = some bl) (hbh : a.locals "hi" = some bh) (hdl : declVol ⟨L, a⟩ (.local "lo") = false)
    (hdh : declVol ⟨L, a⟩ (.local "hi") = false) (hl : ptrCellAt m bl 0 8 = some (.blk b o₁ .whole))
    (hh : ptrCellAt m bh 0 8 = some (.blk b o₂ .whole)) (hb : m.blocks b = some blk) (hd : blk.alive = false) :
    condVal ⟨L, a⟩ m ltE = none := by
  simp [ltE, condVal, ptrRelVal, chRd_val hT hbl hdl hl, chRd_val hT hbh hdh hh, liveObjB, hb, hd]

/-- Two pointers into one live block that is no object (a function's) are
outside `condVal` (C17 6.5.8p2: relational operands point to objects). -/
theorem ltE_none_fn (hT : L.target = Target.x86_64_linux) {bl bh b o₁ o₂ : Nat} {blk : Block}
    (hbl : a.locals "lo" = some bl) (hbh : a.locals "hi" = some bh) (hdl : declVol ⟨L, a⟩ (.local "lo") = false)
    (hdh : declVol ⟨L, a⟩ (.local "hi") = false) (hl : ptrCellAt m bl 0 8 = some (.blk b o₁ .whole))
    (hh : ptrCellAt m bh 0 8 = some (.blk b o₂ .whole)) (hb : m.blocks b = some blk) (hn : blk.isObject = false) :
    condVal ⟨L, a⟩ m ltE = none := by
  simp [ltE, condVal, ptrRelVal, chRd_val hT hbl hdl hl, chRd_val hT hbh hdh hh, liveObjB, hb, hn]

/-- A stored null pointer is no pointer into an object: outside `condVal`. -/
theorem ltE_none_null (hT : L.target = Target.x86_64_linux) {bl bh : Nat} {q : Ptr}
    (hbl : a.locals "lo" = some bl) (hbh : a.locals "hi" = some bh) (hdl : declVol ⟨L, a⟩ (.local "lo") = false)
    (hdh : declVol ⟨L, a⟩ (.local "hi") = false) (hl : ptrCellAt m bl 0 8 = some (.addr 0))
    (hh : ptrCellAt m bh 0 8 = some q) :
    condVal ⟨L, a⟩ m ltE = none := by
  simp [ltE, condVal, ptrRelVal, chRd_val hT hbl hdl hl, chRd_val hT hbh hdh hh]

/-- `ptrRelVal` has no value for an operator other than the four relational
ones: `==` of two equal pointers into a live object is `condVal`'s
`Red.ptrEq` branch, not this one. -/
example {b : BlockId} : ptrRelVal m .eq (some (.blk b 0 .whole)) (some (.blk b 0 .whole)) = none := by
  simp [ptrRelVal]

/-- **The step of `lo < hi` records nothing**: from its two operands'
values, the comparison leaves the memory as it is. -/
example (hT : L.target = Target.x86_64_linux) {bl bh b o₁ o₂ : Nat} (hbl : a.locals "lo" = some bl)
    (hbh : a.locals "hi" = some bh) (hdl : declVol ⟨L, a⟩ (.local "lo") = false)
    (hdh : declVol ⟨L, a⟩ (.local "hi") = false) (hl : ptrCellAt m bl 0 8 = some (.blk b o₁ .whole))
    (hh : ptrCellAt m bh 0 8 = some (.blk b o₂ .whole)) (hlo : m.isLiveObject b) {kl kh r' : RExpr} {m' : Mem}
    (hkl : PE ⟨L, a⟩ m (rdU "lo" tPCh 1) kl) (hkh : PE ⟨L, a⟩ m (rdU "hi" tPCh 2) kh)
    (hr : Red ⟨L, a⟩ (.op (.cmp .lt .pointer (rdU "lo" tPCh 1) (rdU "hi" tPCh 2) false) tInt [kl, kh]) m r' m') :
    m' = m :=
  red_ptrRelC_mem (by decide) (Option.isSome_iff_exists.mpr ⟨_, ltE_val hT hbl hbh hdl hdh hl hh hlo⟩) hkl hkh hr

/-- **`while (lo < hi)` tests the offsets**: the body runs while `lo` is
below `hi`, in the same memory (a relational comparison records nothing). -/
example (hT : L.target = Target.x86_64_linux) {body : Stmt} {bl bh b o₁ o₂ : Nat} (hbl : a.locals "lo" = some bl)
    (hbh : a.locals "hi" = some bh) (hdl : declVol ⟨L, a⟩ (.local "lo") = false)
    (hdh : declVol ⟨L, a⟩ (.local "hi") = false) (hl : ptrCellAt m bl 0 8 = some (.blk b o₁ .whole))
    (hh : ptrCellAt m bh 0 8 = some (.blk b o₂ .whole)) (hlo : m.isLiveObject b) (h12 : o₁ < o₂)
    (ht : ∀ m', Observed m m' → Exec L E log Q (.stmt body (.loopWhile ltE body k) a stk m')) :
    Exec L E log Q (.stmt (.while ltE body) k a stk m) :=
  exec_whileC (ltE_val hT hbl hbh hdl hdh hl hh hlo) (fun m' ho _ => ht m' ho)
    (fun _ _ h0 => by simp [h12] at h0)

/-- `(char *)s` keeps `s`'s pointer. -/
theorem castE_val (hT : L.target = Target.x86_64_linux) {bs : BlockId} {q : Ptr} (hbs : a.locals "s" = some bs)
    (hd : declVol ⟨L, a⟩ (.local "s") = false) (hp : ptrCellAt m bs 0 8 = some q) :
    ptrVal ⟨L, a⟩ m castE = some q :=
  ptrVal_cast (chRd_val hT hbs hd hp) (by decide)

/-- A `.cast` between incompatible pointer types is no identity cast. -/
theorem castBadE_none : ptrVal ⟨L, a⟩ m castBadE = none := by
  cases h : ptrVal ⟨L, a⟩ m castBadE with
  | none => rfl
  | some p => obtain ⟨-, hc⟩ := ptrVal_cast_inv h; exact absurd hc (by decide)

/-- **`break` in `for (;;) { … break; … }`**: execution continues after
the loop, in the block of the loop's body freed. -/
example {body : Stmt} {rest : List Stmt} {bs : List BlockId}
    (h : Exec L E log Q (.stmt .null k a stk (m.freeAll (bs ++ [])))) :
    Exec L E log Q (.stmt .break (.seq rest (.endBlock bs (.loopFor none none body .none k))) a stk m) :=
  exec_break rfl h

/-- **`break` in a `switch` inside a loop** (C17 6.8.6.3p2: the smallest
enclosing `switch` or loop): execution continues after the `switch`, still
in the loop's body, the block `bi` between the `break` and the `switch`
freed and the block `bo` of the loop's body around the `switch` kept
(C17 6.2.4p6). -/
example {body : Stmt} {rest rest' : List Stmt} {bi bo : List BlockId}
    (h : Exec L E log Q (.stmt .null (.seq rest' (.endBlock bo (.loopFor none none body .none k))) a stk
      (m.freeAll bi))) :
    Exec L E log Q (.stmt .break (.seq rest (.endBlock bi (.endSwitch (.seq rest' (.endBlock bo
      (.loopFor none none body .none k)))))) a stk m) :=
  exec_break (bs := bi) (by simp [Cont.breakOut]) h

end RevcastRules

/-! ### A structure initialised by explicit zeros

`void f(void) { struct rec t = { 0, 0 }; }`, as the frontend gives it:
`t`'s steps are a store of `0` into each member (`exec_initZeros`, which
`exec_initZeroAgg` does not cover: it wants zero steps after the first
store). Every byte is zero after, on every order of the two values'
evaluations: here each value is converted to `unsigned` as if by
assignment (`convAtWrite`), so it is evaluated in its store's turn
(`Step.initStore`) or early only as the head step (`Step.initEarly`);
`{ 0u, 0u }` below also takes `Step.initSlotsEarly`. The composite table
the proofs use is the frontend's entry for `struct rec`, guarded member
by member. -/

namespace InitZeros

def izSrc : String := "struct rec { unsigned key; unsigned serial; }; void f(void) { struct rec t = { 0, 0 }; }"

def izBody? : Option FunctionBody := match parse' "s.c" izSrc with
  | .ok p => (p.functions.toList.find? (·.name == "f")).bind (·.body)
  | .error _ => none

def izPos (c : Nat) : SrcPos := { file := "s.c", line := 1, col := c, offset := c - 1 }
def izInt : QualType := .mk (.int .int) {} none
def izUInt : QualType := .mk (.int .uint) {} none
def izRec : QualType := .mk (.composite 1) {} none
def izZero (c : Nat) : Expr :=
  .mk (.conv .assign (.mk (.intConst 0) izInt .rvalue (izPos c)) false false []) izUInt .rvalue (izPos c)
def izSteps : Array InitStep := #[.store #[.member 1 0] (izZero 80), .store #[.member 1 1] (izZero 83)]
def izLv : LocalVar := { name := "t", source := "t", type := izRec, align := 4, loc := izPos 74 }
def izFBody : FunctionBody := { params := #[], locals := #[izLv], body := .block #["t"] #[.init "t" izSteps] }

#guard izBody? == some izFBody

def izComp : Composite :=
  { tag := some "rec", isUnion := false,
    members := #[{ name := some "key", type := izUInt, offset := 0, align := 4 },
      { name := some "serial", type := izUInt, offset := 4, align := 4 }],
    size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def izP : Ast.Program :=
  { target := "x86_64-linux", composites := #[default, izComp], enums := #[], globals := #[], functions := #[],
    strings := #[] }
def izL : Linked := { target := .x86_64_linux, units := [izP], profile := fun _ => Profile.base }

/-- The layout facts of a composite the proofs read: its kind, size,
alignment and flags, and each member's name, type, offset, bit-field
width and alignment. -/
def layoutOf (c : Composite) :=
  (c.isUnion, c.size, c.align, c.complete, c.hasFlexibleArray, c.packed,
    c.members.toList.map fun mb => (mb.name, mb.type, mb.offset, mb.bitField, mb.align))

-- The frontend's `struct rec` (entry 1) is laid out as `izComp`.
#guard (match parse' "s.c" izSrc with
  | .ok p => p.composites[1]?.map layoutOf
  | .error _ => none) == some (layoutOf izComp)
def izA : Act :=
  { unit := 0, fn := default, body := izFBody, locals := (fun x => if x = "t" then some 0 else none), va := none }

/-- **`t`'s members are `unsigned` destinations** (`IntDestOK`): member
`j` of `struct rec` at offset `4 j`, readable as 4 bytes aligned to 4 in
a block of at least 8 bytes readable so at offset 0. -/
theorem iz_dest {a : Act} (ha : a.unit = 0) {blk : Block} (hok : ReadOK blk 0 4 4) (hsz : 8 ≤ blk.size) (j : Nat)
    (hj : j < 2) :
    IntDestOK izL a blk izRec 8 #[.member 1 j] := by
  obtain ⟨-, hal, hobj, -, hdv, -, -, hvol⟩ := hok
  have hok' : ∀ off, 4 ∣ off → off + 4 ≤ 8 → ReadOK blk off 4 4 := fun off h4 hle =>
    ⟨by decide, hal, hobj, by omega, hdv, h4, by decide, hvol⟩
  unfold IntDestOK; rw [ha]
  match j, hj with
  | 0, _ => exact ⟨0, izUInt, 4, false, 4, rfl, rfl, rfl, rfl, hok' 0 (by decide) (by decide), by decide, rfl⟩
  | 1, _ => exact ⟨4, izUInt, 4, false, 4, rfl, rfl, rfl, rfl, hok' 4 (by decide) (by decide), by decide, rfl⟩

/-- **`struct rec t = { 0, 0 };`** leaves `t`'s 8 bytes zero, in a live
object block of at least 8 bytes, recorded alignment a multiple of 4,
with no volatile range (`ReadOK` at each member). -/
theorem t_init {E : EnvSpec} {log : List Event} {k : Cont} {stk : List Frame} {m : Mem} {blk : Block}
    (hblk : m.blocks 0 = some blk) (hok : ReadOK blk 0 4 4) (hsz : 8 ≤ blk.size) :
    Exec izL E log (fun st => st = .stmt .null k izA stk (zeroMem m 0 8)) (.stmt (.init "t" izSteps) k izA stk m) := by
  refine exec_initZeros (lv := izLv) rfl rfl rfl (by simp [izSteps]) rfl rfl hblk hok.2.1 hsz ?_ (.done rfl)
  intro s hs
  simp only [izSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact .inr ⟨_, _, rfl, iz_dest rfl hok hsz 0 (by decide), rfl⟩
  · exact .inr ⟨_, _, rfl, iz_dest rfl hok hsz 1 (by decide), rfl⟩

/-! `struct rec t = { 0u, 0u };`: the values already have the members'
type, so the frontend adds no conversion (`convAtWrite` is false) and the
second value may be evaluated while the first is held, before the first
write (`Step.initSlotsEarly`, C17 6.7.9p23), an order the converted
values above cannot take. Its shape is guarded, the step witnessed from
the first value's `Step.initEarly`, and `exec_initZeros` covers it too. -/

def iuSrc : String := "struct rec { unsigned key; unsigned serial; }; void f(void) { struct rec t = { 0u, 0u }; }"

def iuBody? : Option FunctionBody := match parse' "s.c" iuSrc with
  | .ok p => (p.functions.toList.find? (·.name == "f")).bind (·.body)
  | .error _ => none

def iuZero (c : Nat) : Expr := .mk (.intConst 0) izUInt .rvalue (izPos c)
def iuSteps : Array InitStep := #[.store #[.member 1 0] (iuZero 80), .store #[.member 1 1] (iuZero 84)]
def iuFBody : FunctionBody := { params := #[], locals := #[izLv], body := .block #["t"] #[.init "t" iuSteps] }

#guard iuBody? == some iuFBody

-- The `{ 0u, 0u }` unit's `struct rec` is laid out as `izComp` too.
#guard (match parse' "s.c" iuSrc with
  | .ok p => p.composites[1]?.map layoutOf
  | .error _ => none) == some (layoutOf izComp)

/-- The first value is evaluated early, its write held back
(`Step.initEarly`). -/
example {E : EnvSpec} {log : List Event} {k : Cont} {stk : List Frame} {m : Mem} :
    Step izL E log (.stmt .null (.initRest 0 izRec iuSteps.toList k) izA stk m) none
      (.expr (.src (iuZero 80)) (.initHold 0 izRec [] #[.member 1 0] (iuZero 80)
        [.step (.store #[.member 1 1] (iuZero 84))]) k izA stk m) :=
  .initEarly (pre := []) rfl (.inl ⟨0, izUInt, rfl⟩) (fun ⟨i, _, _, _, _, _, _, _, _, _, h, _⟩ => by
    match i, h with
    | 0, h => cases h
    | 1, h => cases h) (fun _ => rfl)

/-- **With the first value held, the second is evaluated** before the
first write (`Step.initSlotsEarly`). -/
example {E : EnvSpec} {log : List Event} {k : Cont} {stk : List Frame} {m : Mem} {v : Val} {fp : Footprint} :
    Step izL E log (.stmt .null (.initSlots 0 izRec
        [.held #[.member 1 0] (iuZero 80) v fp, .step (.store #[.member 1 1] (iuZero 84))] k) izA stk m) none
      (.expr (.src (iuZero 84)) (.initHold 0 izRec [.held #[.member 1 0] (iuZero 80) v fp] #[.member 1 1]
        (iuZero 84) []) k izA stk m) :=
  .initSlotsEarly (pre := [.held #[.member 1 0] (iuZero 80) v fp]) (post := []) rfl (.inl ⟨4, izUInt, rfl⟩)
    (fun ⟨i, _, _, _, _, _, _, _, _, _, h, _⟩ => by
      match i, h with
      | 0, h => cases h)
    (fun h => by cases h)

def izAu : Act := { izA with body := iuFBody }

/-- **`struct rec t = { 0u, 0u };`** leaves `t`'s 8 bytes zero, on every
order of its values' evaluations, `Step.initSlotsEarly`'s included. -/
theorem t_initU {E : EnvSpec} {log : List Event} {k : Cont} {stk : List Frame} {m : Mem} {blk : Block}
    (hblk : m.blocks 0 = some blk) (hok : ReadOK blk 0 4 4) (hsz : 8 ≤ blk.size) :
    Exec izL E log (fun st => st = .stmt .null k izAu stk (zeroMem m 0 8)) (.stmt (.init "t" iuSteps) k izAu stk m) := by
  refine exec_initZeros (lv := izLv) rfl rfl rfl (by simp [iuSteps]) rfl rfl hblk hok.2.1 hsz ?_ (.done rfl)
  intro s hs
  simp only [iuSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact .inr ⟨_, _, rfl, iz_dest rfl hok hsz 0 (by decide), rfl⟩
  · exact .inr ⟨_, _, rfl, iz_dest rfl hok hsz 1 (by decide), rfl⟩

end InitZeros

/-! ### Structure assignment

`t = s;` for two `struct rec { unsigned key; unsigned serial; }` locals
(`s` block 0 holding `{3, 5}`, `t` block 1, its bytes not yet set), by
`exec_assignAggStmt`, its premises met concretely: afterwards `t` holds
`s`'s eight bytes and `s` is unchanged. -/

namespace AggRules

def tU : QualType := .mk (.int .uint) {} none
def recComp : Composite :=
  { tag := some "rec", isUnion := false,
    members := #[{ name := some "key", type := tU, offset := 0, align := 4 },
      { name := some "serial", type := tU, offset := 4, align := 4 }],
    size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def progR : Program :=
  { target := "x86_64-linux", composites := #[recComp], enums := #[], globals := #[], functions := #[], strings := #[] }
def LR : Linked := { target := .x86_64_linux, units := [progR], profile := fun _ => Profile.base }
def tRec : QualType := .mk (.composite 0) {} none
def lvRs : LocalVar := { name := "s", source := "s", type := tRec, align := 4, loc := pos 1 }
def lvRt : LocalVar := { name := "t", source := "t", type := tRec, align := 4, loc := pos 2 }
def aR : Act := { unit := 0, fn := default, body := { params := #[], locals := #[lvRs, lvRt], body := .null },
                  locals := fun x => if x = "s" then some 0 else if x = "t" then some 1 else none, va := none }
def sL : Expr := .mk (.var (.local "s")) tRec .lvalue (pos 7)
def tL : Expr := .mk (.var (.local "t")) tRec .lvalue (pos 3)
/-- `t = s;`, as the frontend elaborates it: the right operand `s`'s
lvalue conversion. -/
def asgTS : Stmt := .expr (.mk (.assign tL (.mk (.conv .lvalue sL false false []) tRec .rvalue (pos 7))) tRec .rvalue (pos 5))

/-- `{3, 5}`'s bytes. -/
def sBytes : List AByte := ((bytesOfInt 4 3) ++ (bytesOfInt 4 5)).map VerifiedCC.C.AByte.int
def mR₀ : Mem :=
  ((Mem.empty.alloc 8 4 (LR.declTy 0 tRec) (.object true) .unit false).1.alloc 8 4 (LR.declTy 0 tRec)
    (.object true) .unit false).1
def mR : Mem := setMem mR₀ 0 0 sBytes

theorem asgTS_pre : AsgAgg ⟨LR, aR⟩ mR tL sL 1 0 0 0 8 4 sBytes where
  loc := rfl
  srcLoc := rfl
  vol := by decide
  srcVol := by decide
  arrVol := by decide
  srcArrVol := by decide
  nonvol := rfl
  srcNonvol := rfl
  sameTy := rfl
  comp := ⟨0, rfl⟩
  noVolIn := noVolIn_ints (d := recComp) rfl (by decide) rfl rfl
  size := rfl
  align := rfl
  laid := laidOut_ints (d := recComp) rfl (by decide)
  noPad := fun i _ => noPad_ints (d := recComp) rfl (by decide) i
  read := ⟨_, rfl, by decide +kernel⟩
  bytes := by decide
  slot := ⟨_, rfl, by decide +kernel, by writable_bytes⟩
  overlap := .inr (.inl (by decide))

/-- **`t = s;`** copies `s`'s bytes into `t`. -/
example {E : EnvSpec} {log : List Event} {k : Cont} {stk : List Frame} :
    Exec LR E log (fun st => st = .stmt .null k aR stk (setMem mR 1 0 sBytes) ∧
        bytesAt (setMem mR 1 0 sBytes) 1 0 8 = some sBytes ∧
        bytesAt (setMem mR 1 0 sBytes) 0 0 8 = some sBytes)
      (.stmt asgTS k aR stk mR) :=
  exec_assignAggStmt asgTS_pre (.done ⟨rfl, bytesAt_setMem_self (by decide),
    (bytesAt_setMem_ne (by decide)).trans asgTS_pre.bytes⟩)

/-! An inexact overlap: in `union u { struct rec r; struct pr { unsigned pad;
struct rec r2; } s; } w;`, `w.s.r2 = w.r;` copies the eight bytes at
offset 0 of `w`'s block onto those at offset 4, which C17 6.5.16.1p3
makes undefined. Every premise of `AsgAgg` but `overlap` holds for it
(`asgOv_iff`'s right-to-left direction builds the rest), so the copy is
excluded by `overlap` alone (`asgOv_excluded`). -/

def prComp : Composite :=
  { tag := some "pr", isUnion := false,
    members := #[{ name := some "pad", type := tU, offset := 0, align := 4 },
      { name := some "r2", type := tRec, offset := 4, align := 4 }],
    size := 12, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def tPr : QualType := .mk (.composite 1) {} none
def uComp : Composite :=
  { tag := some "u", isUnion := true,
    members := #[{ name := some "r", type := tRec, offset := 0, align := 4 },
      { name := some "s", type := tPr, offset := 0, align := 4 }],
    size := 12, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def progU : Program :=
  { target := "x86_64-linux", composites := #[recComp, prComp, uComp], enums := #[], globals := #[],
    functions := #[], strings := #[] }
def LU : Linked := { target := .x86_64_linux, units := [progU], profile := fun _ => Profile.base }
def tU' : QualType := .mk (.composite 2) {} none
def lvW : LocalVar := { name := "w", source := "w", type := tU', align := 4, loc := pos 1 }
def aU : Act := { unit := 0, fn := default, body := { params := #[], locals := #[lvW], body := .null },
                  locals := fun x => if x = "w" then some 0 else none, va := none }
def wL : Expr := .mk (.var (.local "w")) tU' .lvalue (pos 2)
/-- `w.r`, at offset 0. -/
def wr : Expr := .mk (.member wL 2 0) tRec .lvalue (pos 3)
/-- `w.s.r2`, at offset 4. -/
def wsr2 : Expr := .mk (.member (.mk (.member wL 2 1) tPr .lvalue (pos 4)) 1 1) tRec .lvalue (pos 5)
def mU : Mem := setMem (Mem.empty.alloc 12 4 (LU.declTy 0 tU') (.object true) .unit false).1 0 0 sBytes

theorem asgOv_iff :
    AsgAgg ⟨LU, aU⟩ mU wsr2 wr 0 4 0 0 8 4 sBytes ↔
      ((0 = 0 ∧ 4 = 0) ∨ (0 : Nat) ≠ 0 ∨ 4 + 8 ≤ 0 ∨ 0 + 8 ≤ 4) :=
  ⟨fun h => h.overlap, fun h =>
    { loc := rfl
      srcLoc := rfl
      vol := by decide
      srcVol := by decide
      arrVol := by decide
      srcArrVol := by decide
      nonvol := rfl
      srcNonvol := rfl
      sameTy := rfl
      comp := ⟨0, rfl⟩
      noVolIn := noVolIn_ints (d := recComp) rfl (by decide) rfl rfl
      size := rfl
      align := rfl
      laid := laidOut_ints (d := recComp) rfl (by decide)
      noPad := fun i _ => noPad_ints (d := recComp) rfl (by decide) i
      read := ⟨_, rfl, by decide +kernel⟩
      bytes := by decide
      slot := ⟨_, rfl, by decide +kernel, by writable_bytes⟩
      overlap := h }⟩

/-- **`w.s.r2 = w.r;` is excluded**: its bytes at offset 4 of `w`'s
block overlap the source's at offset 0 inexactly. -/
theorem asgOv_excluded : ¬ AsgAgg ⟨LU, aU⟩ mU wsr2 wr 0 4 0 0 8 4 sBytes :=
  fun h => absurd (asgOv_iff.mp h) (by decide)

end AggRules

/-! ### Frames kept but for placement constraints

A callee's frame of two blocks pushed onto `m`, kept but for constraints
(`KeepsP`, as after a condition that records placement constraints), a
write into an old block made on both sides (`KeepsP.setMem`,
`Pushed.setMem`), then the frame's blocks freed (`KeepsP.callN`): what is
left keeps `m` with the write, but for constraints. -/

namespace KeepsPFrames

example {m m' m₂ : Mem} (hf : Mem.Fresh m) (hp : Pushed m m' 2) (h : KeepsP m' m₂) {b : BlockId}
    (hb : b < m.next) (bs : List AByte) :
    KeepsP (setMem m b 0 bs) ((setMem m₂ b 0 bs).freeAll (List.range' m.next 2)) := by
  have := KeepsP.callN (fresh_setMem hf b 0 bs) (hp.setMem hb 0 bs) (h.setMem (by rw [hp.next]; bomega) 0 bs)
  rwa [setMem_next] at this

/-- Recorded constraints are forgotten: a frame kept (`h`), then a call's
frame kept and observed after (`h'`, `ho`), compose to one kept but for
constraints (`KeepsP.of_keeps_trans`). -/
example {m m₁ m₂ m₃ : Mem} (h : Keeps m m₁) (h' : Keeps m₁ m₂) (ho : Observed m₂ m₃) : KeepsP m m₃ :=
  KeepsP.of_keeps_trans h ((KeepsP.of_keeps h').of_observed ho)

end KeepsPFrames

namespace Crc32Rules

variable {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {a : Act} {m : Mem} {Q : State → Prop}
  {k : Cont} {stk : List Frame}

/-- `sizeof(int)`, of type `size_t` (`unsigned long` here, C17 6.5.3.4p5). -/
def sizeofInt : Expr := .mk (.sizeofType tInt 4 false) tUL .rvalue (pos 1)

/-- **`sizeof(int)`** (C17 6.5.3.4p2, p5: the size, an integer constant
of type `size_t`) is the size the frontend recorded. -/
example {X : Ctx} : pureVal X m sizeofInt = some 4 := by simp [sizeofInt]

/-- Its evaluation reads nothing that changes the memory: it ends in the
value 4, with a footprint of reads only, in the memory `m` it started in
(`exec_pure`'s `ValOut`). -/
example {c : ExprCont} (hc : NotAsm c) :
    Exec L E log (fun s => ∃ fp, Reads fp ∧ s = .expr (.val (.int 4) fp) c k a stk m)
      (.expr (.src sizeofInt) c k a stk m) :=
  (exec_pure hc (by simp [sizeofInt])).mono fun _ ⟨v, fp, hv, hr, hs⟩ => by
    simp [sizeofInt] at hv; subst hv; exact ⟨fp, hr, hs⟩

/-- **`x = c ? t : e;`** (C17 6.5.15p4, 6.5.16.1p2): with the condition
and the chosen operand's value `z` known (`CondOK`), the statement stores
`z` in `x`'s cell. -/
example {lhs c t e : Ast.Expr} {b n al : Nat} {sg bc : Bool} {z : Int}
    (hl : AsgVar ⟨L, a⟩ m lhs b n sg al) (hok : CondOK ⟨L, a⟩ m c t e tInt bc z)
    (h : Exec L E log Q (.stmt .null k a stk (storeMem m b n z))) :
    Exec L E log Q (.stmt (.expr (.mk (.assign lhs (.mk (.cond c t e) tInt .rvalue (pos 2))) tInt .rvalue (pos 1)))
      k a stk m) :=
  exec_asgCondStmt hl hok h

/-- **The skipped operand is not evaluated** (C17 6.5.15p4): in
`x = 0 ? 1 / 0 : 7;`, `CondOK` holds from the condition and the picked
operand alone, though `1 / 0` has no value, and the statement stores 7. -/
example {lhs : Ast.Expr} {b n al : Nat} {sg : Bool}
    (hl : AsgVar ⟨L, a⟩ m lhs b n sg al)
    (h : Exec L E log Q (.stmt .null k a stk (storeMem m b n 7))) :
    Exec L E log Q (.stmt (.expr (.mk (.assign lhs (.mk (.cond (lit 0 2) divZ (lit 7 3)) tInt .rvalue (pos 2)))
      tInt .rvalue (pos 1))) k a stk m) := by
  have : pureVal ⟨L, a⟩ m divZ = none := by simp [divZ, lit, pureVal, Ast.Expr.ty, arithIntOf, intArith]
  exact exec_asgCondStmt hl ⟨⟨0, by simp [lit, pureVal], rfl⟩, by simp [lit, pureVal], ⟨_, rfl⟩⟩ h

end Crc32Rules
/-! ### The decay of a member array

`decayPtr`'s member case: `w.b`, the array member `i` of the
structure or union of entry `c` in the local variable `w`, decays to
the start of `w`'s block when the member is at offset 0 of it
(`memberPtr` keeps the pointer) and the block passes the decay's check
(`member_decay_zero`), and to no pointer when the member is at a
nonzero offset (`member_decay_nonzero`), which `decayPtr` leaves to
other rules. -/

section MemberDecay

def tUC8 : QualType := .mk (.array (.mk (.int .uchar) {} none) (.fixed 8)) {} none
def tUCP : QualType := .mk (.pointer (.mk (.int .uchar) {} none)) {} none
def wV (c : CompositeId) : Expr := .mk (.var (.local "w")) (.mk (.composite c) {} none) .lvalue (posA 1)
def wMem (c : CompositeId) (i : Nat) : Expr := .mk (.member (wV c) c i) tUC8 .lvalue (posA 2)

theorem member_decay_zero {X : Ctx} {m : Mem} {c : CompositeId} {i : Nat} {b : BlockId} {blk : Block} {n al : Nat}
    (hr : refBlock X (.local "w") = some b) (hx : decayExtent X.L X.act m (wMem c i) = (n, al))
    (hb : m.blocks b = some blk) (hm : memberPtr X m c i (.blk b 0 .whole) = some (.blk b 0 .whole)) (hok : DecayOK blk n al) :
    ptrVal X m (.mk (.conv .arrayDecay (wMem c i) false false []) tUCP .rvalue (posA 2)) = some (.blk b 0 .whole) := by
  simp only [wMem, wV, tUC8] at hx
  simp [ptrVal, decayPtr, wMem, wV, hr, hx, hb, hm, hok, runtimeArray, tUC8, QualType.ty, lenRuntime]

theorem member_decay_nonzero {X : Ctx} {m : Mem} {c : CompositeId} {i : Nat} {b : BlockId} {blk : Block} {o : Nat}
    (ho : o ≠ 0) (hr : refBlock X (.local "w") = some b) (hb : m.blocks b = some blk)
    (hm : memberPtr X m c i (.blk b 0 .whole) = some (.blk b o .whole)) :
    ptrVal X m (.mk (.conv .arrayDecay (wMem c i) false false []) tUCP .rvalue (posA 2)) = none := by
  simp [ptrVal, decayPtr, wMem, wV, hr, hb, hm, ho, runtimeArray, tUC8, QualType.ty, lenRuntime]

end MemberDecay

section EnvAlloc

/-! A block the environment allocates (`Mem.EnvOps.alloc`, `malloc`'s)
records alignment 1 and holds its address. With an 8-aligned address it
is a cell for an 8-byte access with alignment 8 (`CellOK`, by
`BlkAligned.of_addr`), which its recorded alignment alone does not
give; so a store of an integer into it reads back (`cellVal_storeMem`). -/

theorem cellOK_envAlloc {m : Mem} {n a : Nat} {blk : Block} (hn : 8 ≤ n)
    (hb : (m.alloc n 1 .unknown (.object true) .envHeap false).1.blocks m.next = some blk) (ha : 8 ∣ a) :
    CellOK { blk with addr := some a, exposed := true, shared := true } 8 8 ∧ ¬ 8 ∣ blk.align := by
  simp only [Mem.alloc, Mem.update, ite_true, Option.some.injEq] at hb
  subst hb
  exact ⟨⟨by decide, rfl, rfl, hn, .of_addr rfl ha, by decide, rfl, rfl⟩, by simp⟩

example {m : Mem} {n a : Nat} {blk : Block} (hn : 8 ≤ n)
    (hb : (m.alloc n 1 .unknown (.object true) .envHeap false).1.blocks m.next = some blk) (ha : 8 ∣ a)
    (s : Bool) (v : Int) :
    let m₁ := (m.alloc n 1 .unknown (.object true) .envHeap false).1.update m.next
      { blk with addr := some a, exposed := true, shared := true }
    cellVal (storeMem m₁ m.next 8 v) m.next 8 s 8 = some (intOfBytes s (bytesOfInt 8 v)) :=
  cellVal_storeMem ⟨_, by simp [Mem.update], (cellOK_envAlloc hn hb ha).1⟩ v

/-! A conversion of a pointer to the start of that block, to a pointer to
a type whose alignment divides 8 (`double *` from `char *`, say),
keeps it (`castPtr`, by `BlkAligned.of_addr`): the address is 8-aligned,
though the recorded alignment is 1. -/

example {X : Ctx} {m : Mem} {n a : Nat} {blk : Block} {q₀ q : QualType}
    (hb : (m.alloc n 1 .unknown (.object true) .envHeap false).1.blocks m.next = some blk) (ha : 8 ∣ a)
    (hq : ptrAlign X.L.target (X.L.prog X.act.unit) q ∣ 8) :
    castPtr X ((m.alloc n 1 .unknown (.object true) .envHeap false).1.update m.next
        { blk with addr := some a, exposed := true, shared := true })
      (.pointer q₀) (.pointer q) (.blk m.next 0 .whole) = some (.blk m.next 0 .whole) := by
  have hal : blk.alive = true := by simp [Mem.alloc, Mem.update] at hb; rw [← hb]
  exact castPtr_aligned (blk := { blk with addr := some a, exposed := true, shared := true }) (by simp [Mem.update]) hal (Nat.dvd_zero _) (.of_addr rfl (Nat.dvd_trans hq ha))

end EnvAlloc

/-! ### Typedef'd parameters

`typedef int myint; int f(myint n);`: the parameter's declared and
incoming types carry the typedef's spelling (`written`), and it is still
an integer parameter (`IntParam.x86`) and a function-pointer parameter a
pointer parameter (`PtrParam.x86`), so both enter as themselves
(`bindParams_args`). -/

namespace TypedefParams

def myintTy : QualType := .mk (.int .int) {} (some "myint")

def myintParam : Param := { var := { name := "n", type := myintTy, align := 4, loc := default }, incoming := myintTy }

def fnPtrTy : QualType := .mk (.pointer (.mk (.function (.mk myintTy [myintTy] false true)) {} none)) {} none

def fnPtrParam : Param := { var := { name := "f", type := fnPtrTy, align := 8, loc := default }, incoming := fnPtrTy }

theorem myint_param : IntParam Target.x86_64_linux myintParam 4 true :=
  IntParam.x86 rfl rfl rfl (by simp [x86Ints])

theorem fnPtr_param : PtrParam Target.x86_64_linux fnPtrParam := PtrParam.x86 rfl rfl rfl

/-- The chunk of the function-pointer parameter is `.fnPtr`. -/
example : accessOf Target.x86_64_linux #[] fnPtrParam.var.type = some (.fnPtr, 8) := rfl

/-- `typedef int (*callback)(int); int apply(callback p, int x);`: the
alias spells the pointer type itself. -/
def tIntQ : QualType := .mk (.int .int) {} none

def callbackTy : QualType := .mk (.pointer (.mk (.function (.mk tIntQ [tIntQ] false true)) {} none)) {} (some "callback")

def callbackParam : Param := { var := { name := "p", type := callbackTy, align := 8, loc := default }, incoming := callbackTy }

theorem callback_param : PtrParam Target.x86_64_linux callbackParam := PtrParam.x86 rfl rfl rfl

/-- `typedef int I; int f(x) I x;`: a K&R parameter declared `I`, passed
as the promoted, unspelled `int`. -/
def knrParam : Param := { var := { name := "x", type := myintTy, align := 4, loc := default }, incoming := tIntQ }

theorem knr_param : IntParam Target.x86_64_linux knrParam 4 true := IntParam.x86 rfl rfl rfl (by simp [x86Ints])

theorem alias_entry {L : Linked} (hT : L.target = .x86_64_linux) {a : Act} {m : Mem} {pl : BlockId → Nat}
    {X : Nat} (hs : CallSlot m pl X) {x : Int} (hx : Fits true 4 x) (q : Ptr) :
    BindParams L a m [knrParam, callbackParam] [.int x, .ptr q] (bindFrom a ["x", "p"] m.next)
      (pushArgs (L.declTy a.unit) m [knrParam, callbackParam] [.int x, .ptr q]) (List.range' m.next 2) :=
  bindParams_args (.int (hT ▸ knr_param) hx (.ptr (hT ▸ callback_param) .nil)) hs

theorem typedef_entry {L : Linked} (hT : L.target = .x86_64_linux) {a : Act} {m : Mem} {pl : BlockId → Nat}
    {X : Nat} (hs : CallSlot m pl X) {x : Int} (hx : Fits true 4 x) (q : Ptr) :
    BindParams L a m [myintParam, fnPtrParam] [.int x, .ptr q] (bindFrom a ["n", "f"] m.next)
      (pushArgs (L.declTy a.unit) m [myintParam, fnPtrParam] [.int x, .ptr q]) (List.range' m.next 2) :=
  bindParams_args (.int (hT ▸ myint_param) hx (.ptr (hT ▸ fnPtr_param) .nil)) hs

end TypedefParams

section EnvAlloc

/-! A block the environment allocates (`Mem.EnvOps.alloc`, `malloc`'s)
records alignment 1 and holds its address. With an 8-aligned address it
is a cell for an 8-byte access with alignment 8 (`CellOK`, by
`BlkAligned.of_addr`), which its recorded alignment alone does not
give; so a store of an integer into it reads back (`cellVal_storeMem`). -/

theorem cellOK_envAlloc {m : Mem} {n a : Nat} {blk : Block} (hn : 8 ≤ n)
    (hb : (m.alloc n 1 .unknown (.object true) .envHeap false).1.blocks m.next = some blk) (ha : 8 ∣ a) :
    CellOK { blk with addr := some a, exposed := true, shared := true } 8 8 ∧ ¬ 8 ∣ blk.align := by
  simp only [Mem.alloc, Mem.update, ite_true, Option.some.injEq] at hb
  subst hb
  exact ⟨⟨by decide, rfl, rfl, hn, .of_addr rfl ha, by decide, rfl, rfl⟩, by simp⟩

example {m : Mem} {n a : Nat} {blk : Block} (hn : 8 ≤ n)
    (hb : (m.alloc n 1 .unknown (.object true) .envHeap false).1.blocks m.next = some blk) (ha : 8 ∣ a)
    (s : Bool) (v : Int) :
    let m₁ := (m.alloc n 1 .unknown (.object true) .envHeap false).1.update m.next
      { blk with addr := some a, exposed := true, shared := true }
    cellVal (storeMem m₁ m.next 8 v) m.next 8 s 8 = some (intOfBytes s (bytesOfInt 8 v)) :=
  cellVal_storeMem ⟨_, by simp [Mem.update], (cellOK_envAlloc hn hb ha).1⟩ v

/-! A conversion of a pointer to the start of that block, to a pointer to
a type whose alignment divides 8 (`double *` from `char *`, say),
keeps it (`castPtr`, by `BlkAligned.of_addr`): the address is 8-aligned,
though the recorded alignment is 1. -/

example {X : Ctx} {m : Mem} {n a : Nat} {blk : Block} {q₀ q : QualType}
    (hb : (m.alloc n 1 .unknown (.object true) .envHeap false).1.blocks m.next = some blk) (ha : 8 ∣ a)
    (hq : ptrAlign X.L.target (X.L.prog X.act.unit) q ∣ 8) :
    castPtr X ((m.alloc n 1 .unknown (.object true) .envHeap false).1.update m.next
        { blk with addr := some a, exposed := true, shared := true })
      (.pointer q₀) (.pointer q) (.blk m.next 0 .whole) = some (.blk m.next 0 .whole) := by
  have hal : blk.alive = true := by simp [Mem.alloc, Mem.update] at hb; rw [← hb]
  exact castPtr_aligned (blk := { blk with addr := some a, exposed := true, shared := true }) (by simp [Mem.update]) hal (Nat.dvd_zero _) (.of_addr rfl (Nat.dvd_trans hq ha))

end EnvAlloc

end VerifiedCC.LogicTests
