/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsMemcpy
import LeanCFrontend.Frontend
import Lean.Elab.Tactic

/-!
# A copy to an object defined `volatile`, from the frontend

`SemTestsMemcpy.memcpy_volatile_dst_ub` checks `RedUB.volCopy` on a
redex with its operands evaluated and a block already marked volatile.
These tests run the pinned frontend on

```c
void f(void) {
  volatile int v; int d; int s = 0;
  __builtin_memcpy((void *)&v, &s, 4);
  __builtin_memcpy(&d, &s, 4);
}
```

and check, from the elaborated calls, what the rule judges them by: the
destination operand designates `v` and `d` (`addrObj`, through the
conversion to `void *`), `namedObj` finds `v` declared `volatile` and
`d` not, and the blocks their declarations give them (`AllocLocals`:
of the declared type `Linked.declTy` of each) have, in their 4 bytes,
volatile bits for `v` and none for `d` (`Block.VolBits`, checked by
`Block.volAtB` and `Block.noVolBitsB`), so the first copy touches a
volatile bit and the second, the control, none.
`copy_v_wrong` and `copy_d_steps` step the elaborated calls themselves
(`elab_calls`): the first goes wrong (`RedUB.volCopy`, by the
designation alone), the second copies (`Red.memcpy`) and is not
undefined (`copy_d_not_ub`).
`frontend_memcpy_ptr_local`, `assign_ptrs`, `load_ptrs`, `copy_ptr_wrong`
and `copy_ptr_plain` do the same through pointer locals, stepped from the
assignments through the loads (`p = (int
*)&v; __builtin_memcpy(p, &s, 4);`, and `q = &d` as the control): the
operand designates nothing, so the volatile bits of the block, from its
declared type, judge the copy, which goes wrong to `v` and touches
nothing of `d`.
The intake refuses such a call (`tests/intake/reject/memcpy-volatile-dst.c`:
a `__builtin_memcpy` operand converted from a pointer to a volatile
object, `Slice.checkMemcpyPtr`). The checks run in the
interpreter when the file is elaborated (`run_tac`).
-/

namespace VerifiedCC.C.SemTestsVolCopyFrontend

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

def T : Target := Target.x86_64_linux

/-- Parse and elaborate a C source. -/
def parse (src : String) : Except (List String) Ast.Program :=
  let opts : LeanCFrontend.Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

def src : String :=
  "void f(void) { volatile int v; int d; int s = 0; " ++
  "__builtin_memcpy((void *)&v, &s, 4); __builtin_memcpy(&d, &s, 4); }"

/-- The destination operands of the `__builtin_memcpy` statements of `ss`. -/
def memcpyDsts (ss : Array Stmt) : List Ast.Expr :=
  ss.toList.filterMap fun
    | .expr (.mk (.builtin .memcpy args _ _) _ _ _) => args.toList[0]?
    | .expr (.mk (.conv .toVoid (.mk (.builtin .memcpy args _ _) _ _ _) _ _ _) _ _ _) => args.toList[0]?
    | _ => none

/-- Whether a 4-byte copy at offset 0 meets a volatile bit of a block
of declared type `L.declTy 0 t`: `some true` when a check finds a
volatile bit (`Block.volAtB`), `some false` when one finds none
(`Block.noVolBitsB`), `none` when neither decides. -/
def hits (L : Linked) (t : QualType) : Option Bool :=
  let blk : VerifiedCC.C.Block :=
    { size := 4, align := 4, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
      born := 0, died := none, kind := .object true, owner := .unit, ty := L.declTy 0 t }
  if (List.range 4).any (blk.volAtB · 0) then some true
  else if blk.noVolBitsB 0 4 (fun _ => 255) then some false else none

/-- For each copy: the name its destination designates, whether that
object is declared `volatile`, and whether a 4-byte copy at offset 0
meets a volatile bit of the block its declaration gives it (`hits`). -/
def judge : Except String (List (String × Bool × Option Bool)) := do
  let p ← match parse src with
    | .ok p => pure p
    | .error ids => throw s!"rejected: {ids}"
  let (d, body) ← match p.functions.toList.find? (·.name == "f") with
    | some d => match d.body with
      | some b => pure (d, b)
      | none => throw "no body"
    | none => throw "no function f"
  let ss ← match body.body with
    | .block _ ss => pure ss
    | _ => throw "no block"
  let L : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [p] }
  let X : Ctx := ⟨L, Act.start 0 d body⟩
  (memcpyDsts ss).mapM fun e => do
    match addrObj e with
    | some o@(.mk (.var (.local x)) _ _ _) =>
      match namedObj X o, X.act.localVar x with
      | some (_, v, _, _), some lv =>
        pure (x, v, hits L lv.type)
      | _, _ => throw s!"'{x}' is not named"
    | _ => throw "the destination designates no local"

/-- **The copy to `v` is judged against `v`, volatile, and meets its
volatile bits; the copy to `d`, against `d`, meets none.** -/
theorem frontend_memcpy_volatile_dst : True := by
  run_tac do
    match judge with
    | .ok r => unless r == [("v", true, some true), ("d", false, some false)] do throwError m!"got {r}"
    | .error e => throwError m!"{e}"
  trivial

/-! ### The elaborated copies, stepped

The two calls as the frontend elaborates them, written out
(`elab_calls` checks that the elaboration gives exactly these, and the
declarations of `v`, `d` and `s`), with their operands evaluated: the
destination to block 1 and `&s` to block 0 of `SemTestsMemcpy.mcMem`,
whose block 1 has no volatile bit, so that only the designation judges
the copy to `v`. That copy goes wrong (`RedUB.volCopy`: `(void *)&v`
designates `v`, declared `volatile`); the copy to `d` takes its step
(`Red.memcpy`). -/

def pos (c : Nat) : SrcPos := { file := "test.c", line := 1, col := c, offset := c - 1 }
def intT : QualType := .mk (.int .int) {} none
def vintT : QualType := .mk (.int .int) { volatile := true } none
def ptrTo (t : QualType) : QualType := .mk (.pointer t) {} none
def voidPT : QualType := ptrTo (.mk .void {} none)
def cvoidPT : QualType := ptrTo (.mk .void { const := true } none)

/-- `&x` converted to `dst` (explicitly when `cast`), `&` at column `c`. -/
def addrArg (x : String) (t dst : QualType) (c : Nat) (cast : Bool) : Ast.Expr :=
  .mk (.conv .pointerToPointer (.mk (.addrOf (.mk (.var (.local x)) t .lvalue (pos (c + 1)))) (ptrTo t) .rvalue (pos c))
    cast false []) dst .rvalue (pos c)

/-- The count `4`, converted to `size_t`, at column `c`. -/
def countArg (c : Nat) : Ast.Expr :=
  .mk (.conv .assign (.mk (.intConst 4) intT .rvalue (pos c)) false false []) (.mk (.int .ulong) {} none) .rvalue (pos c)

def nodeV : ExprNode :=
  .builtin .memcpy #[addrArg "v" vintT voidPT 75 true, addrArg "s" intT cvoidPT 79 false, countArg 83]
    "__builtin_memcpy" false
def nodeD : ExprNode :=
  .builtin .memcpy #[addrArg "d" intT voidPT 104 false, addrArg "s" intT cvoidPT 108 false, countArg 112]
    "__builtin_memcpy" false

def localsF : Array LocalVar :=
  #[{ name := "v", source := "v", type := vintT, align := 4, loc := pos 29, notRegisterable := true },
    { name := "d", source := "d", type := intT, align := 4, loc := pos 36, notRegisterable := true },
    { name := "s", source := "s", type := intT, align := 4, loc := pos 43, notRegisterable := true }]

/-- **The frontend elaborates the calls and declarations to these.** -/
theorem elab_calls : True := by
  run_tac do
    let some p := (parse src).toOption | throwError "rejected"
    let some d := p.functions.toList.find? (fun (d : FunctionDecl) => d.name == "f") | throwError "no f"
    let some b := d.body | throwError "no body"
    let .block _ ss := b.body | throwError "no block"
    let calls := ss.toList.filterMap fun | .expr e => some e | _ => none
    unless calls == [.mk nodeV voidPT .rvalue (pos 66), .mk nodeD voidPT .rvalue (pos 103)] do
      throwError "the calls differ"
    unless b.locals == localsF do throwError "the locals differ"
  trivial

/-- An activation of `f` with its locals, as the frontend declares them. -/
def actF : Act :=
  { unit := 0, fn := default, body := { params := #[], locals := localsF, body := .block #[] #[] },
    locals := fun x => if x = "s" then some 0 else if x = "v" ∨ x = "d" then some 1 else none, va := none }

def ctxF : Ctx := ⟨{ target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [] }, actF⟩

/-- The copy of 4 bytes, its operands evaluated. -/
def copyR (n : ExprNode) : RExpr := .op n voidPT [.val (.ptr (.blk 1 0 .whole)) [], .val (.ptr (.blk 0 0 .whole)) [], .val (.int 4) []]

theorem copyR_no_conflict (n : ExprNode) : ¬ ExprConflict (copyR n) := by
  rintro ⟨n, ty, kids, r', e', hp, i, j, ki, kj, -, hi, hj, x, hx, -⟩
  cases hp with
  | here =>
    have hki := List.mem_of_getElem? (unseqKids_getElem? hi)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hki
    rcases hki with rfl | rfl | rfl <;> simp [RExpr.touched] at hx
  | kid hk hp' =>
    have hk' := List.mem_of_getElem? hk
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk'
    rcases hk' with rfl | rfl | rfl <;> cases hp'

/-- **The elaborated copy to `v` goes wrong**, by the designation. -/
theorem copy_v_wrong (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    Step ctxF.L E log (.expr (copyR nodeV) c k actF stk SemTestsMemcpy.mcMem) none .wrong :=
  .exprUBSome (r' := .hole []) (e' := .hole []) .here
    (.volCopy (q := .blk 1 0 .whole) (by decide) (.inl ⟨rfl, rfl⟩)
      (.blk rfl rfl rfl (by decide) (SemTestsMemcpy.aligned_one _ _)) rfl (.inl ⟨rfl, _, 0, Nat.le_refl _, by omega, by decide⟩))

/-- **The elaborated copy to `d` takes its step.** -/
theorem copy_d_steps (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    Step ctxF.L E log (.expr (copyR nodeD) c k actF stk SemTestsMemcpy.mcMem) none
      (.expr (.val (.ptr (.blk 1 0 .whole)) []) c k actF stk (SemTestsMemcpy.copied SemTestsMemcpy.mcMem 0 0 4)) :=
  .exprStep (r := copyR nodeD) (copyR_no_conflict _) (show PlugRet _ _ _ _ from .here)
    (.memcpy SemTestsMemcpy.noConflict_nil3 (by decide) (.blk rfl rfl rfl (by decide) (SemTestsMemcpy.aligned_one _ _))
      (.blk rfl rfl rfl (by decide) (SemTestsMemcpy.aligned_one _ _)) rfl (by writable_bytes) rfl (.inl (by decide)))

/-- Revealing more addresses keeps every block but for its address. -/
theorem revealMore_same {m m₁ : Mem} (h : Mem.RevealMore m m₁) :
    ∀ {b blk}, m.blocks b = some blk → ∃ blk', m₁.blocks b = some blk' ∧ { blk' with addr := blk.addr } = blk := by
  induction h with
  | refl => exact fun hb => ⟨_, hb, rfl⟩
  | @step _ _ _ b' _ hr _ ih =>
    intro b blk hb
    cases hr with
    | known => exact ih hb
    | fresh hb' =>
      by_cases hbb : b = b'
      · subst hbb; rw [hb] at hb'; cases hb'
        obtain ⟨blk', h1, h2⟩ := @ih b _ (by simp only [Mem.update, ↓reduceIte]; try exact rfl)
        exact ⟨blk', h1, by simpa using congrArg (fun x : Block => { x with addr := blk.addr }) h2⟩
      · exact ih (by simp [Mem.update, hbb, hb])
  | dead hr _ ih =>
    intro b blk hb
    cases hr with
    | @fresh b' _ _ _ _ hb' =>
      by_cases hbb : b = b'
      · subst hbb; rw [hb] at hb'; cases hb'
        obtain ⟨blk', h1, h2⟩ := @ih b _ (by simp only [Mem.update, ↓reduceIte]; try exact rfl)
        exact ⟨blk', h1, by simpa using congrArg (fun x : Block => { x with addr := blk.addr }) h2⟩
      · exact ih (by simp [Mem.update, hbb, hb])
    | _ => exact ih hb

/-- The copy steps in every memory with more addresses revealed. -/
theorem copy_d_steps_revealed {m₁ : Mem} (hm : Mem.RevealMore SemTestsMemcpy.mcMem m₁) :
    ∃ r' m', Red ctxF (copyR nodeD) m₁ r' m' := by
  obtain ⟨b0, h0, e0⟩ := revealMore_same hm (b := 0) rfl
  obtain ⟨b1, h1, e1⟩ := revealMore_same hm (b := 1) rfl
  have a0 : b0.alive = true := congrArg Block.alive e0
  have k0 : b0.kind = .object true := congrArg Block.kind e0
  have s0 : b0.size = 16 := congrArg Block.size e0
  have a1 : b1.alive = true := congrArg Block.alive e1
  have k1 : b1.kind = .object true := congrArg Block.kind e1
  have s1 : b1.size = 16 := congrArg Block.size e1
  have t1 := congrArg Block.ty e1
  dsimp only at t1
  exact ⟨_, _, .memcpy SemTestsMemcpy.noConflict_nil3 (by decide)
    (.blk h1 a1 (by simp [Block.isObject, k1]) (by rw [s1]; decide) (SemTestsMemcpy.aligned_one _ _))
    (.blk h0 a0 (by simp [Block.isObject, k0]) (by rw [s0]; decide) (SemTestsMemcpy.aligned_one _ _)) h1
    (Block.writableBytes_of_constFree (by simp [Block.isWritable, k1])
      (by unfold Block.constFree; rw [t1]; decide +kernel) _ _) h0 (.inl (by decide))⟩

/-- **And it is not undefined**: neither its destination `&d` nor its
source `&s` designates a volatile object, so `RedUB.volCopy` does not
apply, and it has a step whatever more addresses are revealed, so
`RedUB.placed` does not either. -/
theorem copy_d_not_ub : ¬ RedUB ctxF (copyR nodeD) SemTestsMemcpy.mcMem := by
  intro h
  cases h with
  | placed hm _ hn => exact hn (copy_d_steps_revealed hm)
  | picked _ hc => obtain ⟨_, _, _, _, ht, -⟩ := hc; cases ht
  | nullptrAccess hn => exact hn.elim
  | bitField _ hb _ => cases hb
  | volBitField ha => cases ha
  | volVa ha => cases ha
  | volAgg ha _ _ hc => cases ha <;> cases hc
  | volObj ha => simp [accessed, copyR] at ha
  | volCopy _ hq hr _ hv =>
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hr <;>
    · rcases hv with h | h
      · cases h.1
      · obtain ⟨r, hr, -⟩ := h
        have h0 : ∀ k, volRanges ctxF.L.target (ctxF.L.comps ctxF.act.unit) (ctxF.L.enums ctxF.act.unit) k intT = [] := fun _ => rfl
        simp only [h0] at hr
        cases hr

/-! ### Through a pointer local -/

def srcP : String :=
  "void g(void) { volatile int v; int d; int s = 0; int *p; int *q; p = (int *)&v; q = &d; " ++
  "__builtin_memcpy(p, &s, 4); __builtin_memcpy(q, &s, 4); }"

/-- The pointer local an operand reads, through conversions. -/
def readsLocal : Ast.Expr → Option String
  | .mk (.conv .lvalue (.mk (.var (.local x)) _ _ _) _ _ _) _ _ _ => some x
  | .mk (.conv _ e _ _ _) _ _ _ => readsLocal e
  | _ => none

/-- For each copy of `srcP`: whether its destination designates no
object (`addrObj`), the pointer local it reads, the local that pointer
was assigned the address of, and whether a 4-byte copy at offset 0 meets
a volatile bit of the block that local's declaration gives it
(`AllocLocals`, `hits`). -/
def judgePtr : Except String (List (Bool × String × String × Option Bool)) := do
  let p ← match parse srcP with
    | .ok p => pure p
    | .error ids => throw s!"rejected: {ids}"
  let (d, body) ← match p.functions.toList.find? (·.name == "g") with
    | some d => match d.body with
      | some b => pure (d, b)
      | none => throw "no body"
    | none => throw "no function g"
  let ss ← match body.body with
    | .block _ ss => pure ss
    | _ => throw "no block"
  let X : Ctx := ⟨{ target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [p] }, Act.start 0 d body⟩
  let assigned := ss.toList.filterMap fun
    | .expr (.mk (.assign (.mk (.var (.local x)) _ _ _) r) _ _ _) => some (x, r)
    | _ => none
  (memcpyDsts ss).mapM fun e => do
    let some x := readsLocal e | throw "the destination reads no local"
    let some (_, r) := assigned.find? (·.1 == x) | throw s!"'{x}' is not assigned"
    match addrObj r with
    | some (.mk (.var (.local y)) _ _ _) =>
      match X.act.localVar y with
      | some lv => pure ((addrObj e).isNone, x, y, hits X.L lv.type)
      | none => throw s!"'{y}' is not a local"
    | _ => throw s!"'{x}' is assigned no local's address"

/-- **Through a pointer local, only the bytes judge the copy**:
`p = (int *)&v; __builtin_memcpy(p, &s, 4);` copies to `v`, but the
operand `p` designates nothing (`addrObj`), so the copy is judged by the
volatile bits `v`'s declaration gives its block, which it meets; the
control through `q = &d` meets none of `d`'s. -/
theorem frontend_memcpy_ptr_local : True := by
  run_tac do
    match judgePtr with
    | .ok r => unless r == [(true, "p", "v", some true), (true, "q", "d", some false)] do throwError m!"got {r}"
    | .error e => throwError m!"{e}"
  trivial

/-- A live local of `size` bytes, alignment `align` and declared type
`ty` (so its volatile bits are `ty`'s), holding `bytes`. -/
def locBlk (size align : Nat) (ty : QualType) (bytes : Nat → AByte := fun _ => .int 0) : Block :=
  { size, align, contents := bytes, alive := true, addr := none, exposed := false, born := 0, died := none,
    kind := .object true, owner := .unit, ty := SemTests.fixTy ty }

def intPT : QualType := ptrTo intT

/-- The blocks of `int *p` and `int *q`: 8 bytes, 8-aligned. -/
def ptrBlk : Block := locBlk 8 8 intPT

/-- `s` (block 0), `v` (block 1), `d` (block 2), `p` (block 3) and `q`
(block 4), each of its declaration's size and declared type (as
`AllocLocals` gives them), so `v`'s bits volatile and `d`'s not. -/
def memP : Mem :=
  { blocks := fun b =>
      if b = 0 then some (locBlk 4 4 intT)
      else if b = 1 then some (locBlk 4 4 vintT)
      else if b = 2 then some (locBlk 4 4 intT)
      else if b = 3 ∨ b = 4 then some ptrBlk
      else none,
    next := 5, clock := 5, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

def pLv (x : String) : Ast.Expr := .mk (.var (.local x)) intPT .lvalue default

/-- The bytes of the pointer `q`, stored whole. -/
def ptrBytes (q : Ptr) : List AByte := (List.range 8).map fun i => .frag q i

/-- After `p = (int *)&v`: `p`'s block, its bytes written. -/
def memPa : Mem := (memP.commit (.blk 3 0 .whole) true).update 3 (Mem.setBytes ptrBlk 0 (ptrBytes (.blk 1 0 .whole)))

/-- After `q = &d` too. -/
def memPb : Mem := (memPa.commit (.blk 4 0 .whole) true).update 4 (Mem.setBytes ptrBlk 0 (ptrBytes (.blk 2 0 .whole)))

theorem noConflict_nil2 : NoConflict [[], []] := by
  rintro (_ | _ | i) (_ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all

/-- **The assignments store the pointers**: `p = (int *)&v` (its right
operand evaluated to `v`'s block) stores it whole into `p`, and `q = &d`
`d`'s into `q`. -/
theorem assign_ptrs (rp rq : Ast.Expr) :
    (∃ r', Red ctxF (.op (.assign (pLv "p") rp) intPT [.loc (.blk 3 0 .whole) [], .val (.ptr (.blk 1 0 .whole)) []]) memP r' memPa) ∧
    ∃ r', Red ctxF (.op (.assign (pLv "q") rq) intPT [.loc (.blk 4 0 .whole) [], .val (.ptr (.blk 2 0 .whole)) []]) memPa r' memPb :=
  ⟨⟨_, .assign rfl rfl noConflict_nil2
      (.mk (.blk rfl rfl rfl (by decide) (SemTestsR1.aligned_of memP 3 _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8)))
        rfl (by writable_bytes) rfl)
      (fun ⟨_, hx, _⟩ => by simp at hx)⟩,
   ⟨_, .assign rfl rfl noConflict_nil2
      (.mk (.blk rfl rfl rfl (by decide) (SemTestsR1.aligned_of memPa 4 _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8)))
        rfl (by writable_bytes) rfl)
      (fun ⟨_, hx, _⟩ => by simp at hx)⟩⟩

/-- **Reading `p` and `q` gives back the pointers to `v` and `d`**, with
their provenance (`Decode.ptrWhole`). -/
theorem load_ptrs :
    (∃ fp, Red ctxF (.op (.conv .lvalue (pLv "p") false false []) intPT [.loc (.blk 3 0 .whole) []]) memPb
      (.val (.ptr (.blk 1 0 .whole)) fp) memPb) ∧
    ∃ fp, Red ctxF (.op (.conv .lvalue (pLv "q") false false []) intPT [.loc (.blk 4 0 .whole) []]) memPb
      (.val (.ptr (.blk 2 0 .whole)) fp) memPb :=
  ⟨⟨_, .load rfl rfl
      (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (SemTestsR1.aligned_of memPb 3 _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8)))
        rfl (.ptrWhole (by decide))) (by simp))
      (fun ⟨_, hx, _⟩ => by simp at hx)⟩,
   ⟨_, .load rfl rfl
      (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (SemTestsR1.aligned_of memPb 4 _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8)))
        rfl (.ptrWhole (by decide))) (by simp))
      (fun ⟨_, hx, _⟩ => by simp at hx)⟩⟩

/-- A copy of 4 bytes from block 0 to block `b`, its destination operand
`dst`, its operands evaluated. -/
def copyP (dst : Ast.Expr) (b : Nat) : RExpr :=
  .op (.builtin .memcpy #[dst, addrArg "s" intT cvoidPT 0 false, countArg 0] "__builtin_memcpy" false) voidPT
    [.val (.ptr (.blk b 0 .whole)) [], .val (.ptr (.blk 0 0 .whole)) [], .val (.int 4) []]

/-- **The copy through `p` then goes wrong**: whatever its operand, when
it designates nothing (as `frontend_memcpy_ptr_local` finds of `p`), the
copy to the block `p` was read as pointing to (`load_ptrs`) meets the
volatile bits of `v`'s declared type (`RedUB.volCopy`, by the bits). -/
theorem copy_ptr_wrong (dst : Ast.Expr) (h : addrObj dst = none) (E : EnvSpec) (log : List Event) (c : ExprCont)
    (k : Cont) (stk : List Frame) : Step ctxF.L E log (.expr (copyP dst 1) c k actF stk memPb) none .wrong :=
  .exprUBSome (r' := .hole []) (e' := .hole []) .here
    (.volCopy (q := .blk 1 0 .whole) (by decide) (.inl ⟨rfl, rfl⟩)
      (.blk rfl rfl rfl (by decide) (SemTestsMemcpy.aligned_one _ _)) rfl
      (by
        show VolTouch _ ((some dst).bind addrObj) _ _ _ _
        rw [Option.bind_some, h]
        exact Block.volBits_255 0 (by decide) (by decide) (by decide +kernel)))

/-- **The control through `q` completes**: the copy to `d`'s block takes
its step (`Red.memcpy`), and touches no volatile bit. -/
theorem copy_ptr_plain (dst : Ast.Expr) (h : addrObj dst = none) :
    (∃ r' m', Red ctxF (copyP dst 2) memPb r' m') ∧
    ∀ blk, memPb.blocks 2 = some blk → ¬ VolTouch ctxF ((some dst).bind addrObj) blk 0 4 (fun _ => 255) := by
  refine ⟨⟨_, _, .memcpy SemTestsMemcpy.noConflict_nil3 (by decide)
    (.blk rfl rfl rfl (by decide) (SemTestsMemcpy.aligned_one _ _))
    (.blk rfl rfl rfl (by decide) (SemTestsMemcpy.aligned_one _ _)) rfl (by writable_bytes) rfl (.inl (by decide))⟩, fun blk hb => ?_⟩
  rw [Option.bind_some, h]
  simp only [memPb, memPa, memP, Mem.update, Mem.commit] at hb; cases hb
  exact Block.not_volBits_of_volFree (by decide +kernel) _ _ _

/-- The control's copy steps in every memory with more addresses
revealed. -/
theorem copy_ptr_plain_steps_revealed (dst : Ast.Expr) {m₁ : Mem} (hm : Mem.RevealMore memPb m₁) :
    ∃ r' m', Red ctxF (copyP dst 2) m₁ r' m' := by
  obtain ⟨b0, h0, e0⟩ := revealMore_same hm (b := 0) rfl
  obtain ⟨b2, h2, e2⟩ := revealMore_same hm (b := 2) rfl
  have a0 : b0.alive = true := congrArg Block.alive e0
  have k0 : b0.kind = .object true := congrArg Block.kind e0
  have s0 : b0.size = 4 := congrArg Block.size e0
  have a2 : b2.alive = true := congrArg Block.alive e2
  have k2 : b2.kind = .object true := congrArg Block.kind e2
  have s2 : b2.size = 4 := congrArg Block.size e2
  have t2 := congrArg Block.ty e2
  dsimp only at t2
  exact ⟨_, _, .memcpy SemTestsMemcpy.noConflict_nil3 (by decide)
    (.blk h2 a2 (by simp [Block.isObject, k2]) (by rw [s2]; decide) (SemTestsMemcpy.aligned_one _ _))
    (.blk h0 a0 (by simp [Block.isObject, k0]) (by rw [s0]; decide) (SemTestsMemcpy.aligned_one _ _)) h2
    (Block.writableBytes_of_constFree (by simp [Block.isWritable, k2])
      (by unfold Block.constFree; rw [t2]; decide +kernel) _ _) h0 (.inl (by decide))⟩

/-- **And the control is not undefined**: its destination operand
designates nothing, so it is judged by `d`'s block's bits, none
volatile, and its source `&s` designates a non-volatile object, so
`RedUB.volCopy` does not apply; it has a step whatever more addresses
are revealed, so `RedUB.placed` does not either. -/
theorem copy_ptr_plain_not_ub (dst : Ast.Expr) (h : addrObj dst = none) : ¬ RedUB ctxF (copyP dst 2) memPb := by
  intro hu
  cases hu with
  | placed hm _ hn => exact hn (copy_ptr_plain_steps_revealed dst hm)
  | picked _ hc => obtain ⟨_, _, _, _, ht, -⟩ := hc; cases ht
  | nullptrAccess hn => exact hn.elim
  | bitField _ hb _ => cases hb
  | volBitField ha => cases ha
  | volVa ha => cases ha
  | volAgg ha _ _ hc => cases ha <;> cases hc
  | volObj ha => simp [accessed, copyP] at ha
  | volCopy _ hq hr hb hv =>
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hr
    · change VolTouch ctxF (addrObj dst) _ _ _ _ at hv
      rw [h] at hv
      simp only [memPb, memPa, memP, Mem.update, Mem.commit] at hb; cases hb
      exact Block.not_volBits_of_volFree (by decide +kernel) _ _ _ hv
    · rcases hv with h | h
      · cases h.1
      · obtain ⟨r, hr, -⟩ := h
        have h0 : ∀ k, volRanges ctxF.L.target (ctxF.L.comps ctxF.act.unit) (ctxF.L.enums ctxF.act.unit) k intT = [] := fun _ => rfl
        simp only [h0] at hr
        cases hr


/-! ### A union's volatile array, designated whole (#1296)

The frontend's operands that `docs/C-SEMANTICS.md` c17-1296-1 lists,
elaborated from source, with the designation `VolTouch` is given for
each (`namedObj` of the lvalue for a compare-exchange's `*expected`,
`AtomicUBSome.volExpected`, an `asm` read-write output, `Step.asmVolUB`,
and a compound assignment's left operand, `RedUB.earlyVolObj`; of
`addrObj` of the operand for a `__builtin_memcpy` source,
`RedUB.volCopy`, and an overflow builtin's result, `accessed` for
`RedUB.volObj`). -/

def srcUA : String :=
  "union U { int a[2]; volatile int v[2]; }; union W { volatile int v[2][2]; int a[2][2]; }; " ++
  "struct S { volatile int v[2]; int s; }; " ++
  "union U3 { struct S s; int b[3]; }; " ++
  "void f(void) { union U u; union W w; struct S t; union U3 u3; volatile union U u4; " ++
  "unsigned char x = 0; int d[2]; " ++
  "__atomic_compare_exchange_n(&x, (unsigned char *)&u.v, 1, 0, 5, 5); " ++
  "__asm__(\"\" : \"+r\"(*(unsigned char *)&u.v)); " ++
  "__builtin_memcpy(d, (const void *)w.v[1], 8); " ++
  "__builtin_add_overflow(1, 2, (unsigned char *)&u.v); " ++
  "*(unsigned char *)&u.v += 1; " ++
  "__builtin_memcpy(d, (const void *)u3.s.v, 8); " ++
  "__builtin_memcpy(d, (const void *)u4.v, 8); " ++
  "__atomic_compare_exchange_n(&x, (unsigned char *)&t.v, 1, 0, 5, 5); }"

/-- The judged operands of `f`'s statements, in order, with the
designation each rule hands `VolTouch`. -/
def judgedUA (ss : Array Stmt) : List (Option Ast.Expr) :=
  ss.toList.flatMap fun
    | .expr e =>
      let rec go : Ast.Expr → List (Option Ast.Expr)
        | .mk (.conv _ e' _ _ _) _ _ _ => go e'
        | .mk (.atomicCompareExchange _ ex _ _ _ _ _ _) _ _ _ => [some ex]
        | .mk (.builtin .memcpy args _ _) _ _ _ => [(args.toList[1]?).bind addrObj]
        | .mk (.builtin (.overflow _) args _ _) _ _ _ => [(args.toList[2]?).bind addrObj]
        | .mk n _ _ _ => (compoundLhs n).toList.map some
      go e
    | .asm _ outs _ => outs.toList.map some
    | _ => []

/-- For each judged operand: the designated object's own volatility
(`namedObj`), its bytes, and whether those bytes of the block of the
local it is in, of the local's declared type, hold no volatile bit
(`Block.noVolBitsB`, so `VolTouch` finds none: its first disjunct needs
the volatility, its second a volatile bit in the bytes) or a volatile
bit (`Block.volAtB`). -/
def judgeUA : Except String (List (Bool × Nat × Nat × Option Bool)) := do
  let p ← match parse srcUA with
    | .ok p => pure p
    | .error ids => throw s!"rejected: {ids}"
  let (d, body) ← match p.functions.toList.find? (·.name == "f") with
    | some d => match d.body with
      | some b => pure (d, b)
      | none => throw "no body"
    | none => throw "no function f"
  let ss ← match body.body with
    | .block _ ss => pure ss
    | _ => throw "no block"
  let L : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [p] }
  let X : Ctx := ⟨L, Act.start 0 d body⟩
  (judgedUA ss).mapM fun e => do
    let rec root : Ast.Expr → Option String
      | .mk (.var (.local x)) _ _ _ => some x
      | .mk (.member e _ _) _ _ _ => root e
      | .mk (.deref (.mk (.ptrAdd q _ _ _) _ _ _) _) _ _ _ => rootP q
      | .mk (.deref q _) _ _ _ => rootP q
      | _ => none
    , rootP : Ast.Expr → Option String
      | .mk (.conv _ q _ _ _) _ _ _ => rootP q
      | .mk (.addrOf q) _ _ _ => root q
      | .mk (.ptrAdd q _ _ _) _ _ _ => rootP q
      | q => root q
    match e.bind (namedObj X), e.bind root with
    | some (_, v, _, loc), some x =>
      match loc 0, loc 8, X.act.localVar x with
      | some (lo, some hi), _, some lv | none, some (lo, some hi), some lv =>
        let blk : VerifiedCC.C.Block :=
          { size := 16, align := 4, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
            born := 0, died := none, kind := .object true, owner := .unit, ty := L.declTy 0 lv.type }
        let bits := if blk.noVolBitsB lo (hi - lo) (fun _ => 255) then some false
          else if (List.range (hi - lo)).any (fun i => (List.range 8).any (blk.volAtB (lo + i))) then some true else none
        pure (v, lo, hi, bits)
      | _, _, _ => throw s!"no bytes for '{x}'"
    | _, _ => throw "an operand designates no local"

/-- **A compare-exchange's `*expected`, an `asm` read-write output and a
copy source that designate a union's volatile array whole touch no
volatile bit** (pins today's behaviour; see #1296): `(unsigned char
*)&u.v` as `expected` and `"+r"(*(unsigned char *)&u.v)` designate the
array `u.v`, bytes 0 to 8, with no volatility, and `u.a` covers those
bytes; `(const void *)w.v[1]` designates the row `w.v[1]`, bytes 8 to
16, likewise, and so do the overflow builtin's result `(unsigned char
*)&u.v` and the left operand of `*(unsigned char *)&u.v += 1`. So does
a copy from `(const void *)u3.s.v` of a structure `s`
with a volatile array member in `union { struct S s; int b[3]; } u3`.
In `volatile union U u4`, `u4.v` is volatile and so are its bits. The same `expected` into the structure `t`, whose `t.v`
no other member covers, meets a volatile bit. -/
theorem frontend_union_vol_array_designations : True := by
  run_tac do
    match judgeUA with
    | .ok r =>
      unless r == [(false, 0, 8, some false), (false, 0, 8, some false), (false, 8, 16, some false),
          (false, 0, 8, some false), (false, 0, 8, some false),
          (false, 0, 8, some false), (true, 0, 8, some true),
          (false, 0, 8, some true)] do throwError m!"got {r}"
    | .error e => throwError m!"{e}"
  trivial

/-! ### From an ordinary object through a pointer to volatile (#1190 (a))

```c
void g(void) { int s = 1; int d; volatile int *vp = &s; __builtin_memcpy(&d, (void *)vp, 4); }
```

The intake admits a pointer to volatile as the source of
`__builtin_memcpy` when it is cast to `void *` (`VolFlipTests`). The
frontend elaborates the source operand to the read of `vp`, the explicit
cast to `void *` and the implicit conversion to `const void *`
(`elab_vp_call`). Stepped from `vp`'s block holding the pointer to `s`
(`memVP`: `s`, `d` and `vp` in blocks 0, 1 and 2), the read gives that
pointer, its provenance whole, with the footprint of the read of `vp`'s
8 bytes alone, and each conversion gives the same pointer and footprint,
whatever step it takes (`vp_src_operand`): neither loses provenance or
makes an access. The copy of 4 bytes from `s` to `d`, distinct valid
buffers, then takes its step (`copy_vp_steps`, C17 7.24.2.1p2), the
bytes of `s` in `d`. -/

def vpT : QualType := ptrTo vintT
def lvVp : Ast.Expr := .mk (.var (.local "vp")) vpT .lvalue (pos 86)
def rdVp : Ast.Expr := .mk (.conv .lvalue lvVp false false []) vpT .rvalue (pos 86)
def castVp : Ast.Expr := .mk (.conv .pointerToPointer rdVp true false []) voidPT .rvalue (pos 86)

/-- The source operand: `(void *)vp`, converted to `const void *`. -/
def srcVpArg : Ast.Expr := .mk (.conv .pointerToPointer castVp false false []) cvoidPT .rvalue (pos 86)

def nodeVP : ExprNode :=
  .builtin .memcpy #[addrArg "d" intT voidPT 74 false, srcVpArg, countArg 90] "__builtin_memcpy" false

def srcVP : String :=
  "void g(void) { int s = 1; int d; volatile int *vp = &s; __builtin_memcpy(&d, (void *)vp, 4); }"

/-- **The frontend elaborates the copy to this.** -/
theorem elab_vp_call : True := by
  run_tac do
    let some p := (parse srcVP).toOption | throwError "rejected"
    let some d := p.functions.toList.find? (fun (d : FunctionDecl) => d.name == "g") | throwError "no g"
    let some b := d.body | throwError "no body"
    let .block _ ss := b.body | throwError "no block"
    unless ss.toList.getLast? == some (.expr (.mk nodeVP voidPT .rvalue (pos 73))) do
      throwError "the copy differs"
    unless (b.locals.toList.map (·.type)) == [intT, intT, vpT] do throwError "the locals differ"
  trivial

/-- `s` (block 0, holding 1), `d` (block 1) and `vp` (block 2, holding
the pointer to `s`), each of its declaration's size and type. -/
def memVP : Mem :=
  { blocks := fun b =>
      if b = 0 then some (locBlk 4 4 intT (fun _ => .int 1))
      else if b = 1 then some (locBlk 4 4 intT)
      else if b = 2 then some (Mem.setBytes (locBlk 8 8 vpT) 0 (ptrBytes (.blk 0 0 .whole)))
      else none,
    next := 3, clock := 3, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- The footprint of the read of `vp`: its 8 bytes, read. -/
def fpVp : Footprint := [⟨false, 2, 0, 8, false, false, MemberRepr memVP 2 0 lvVp, touchKind (.ptr) lvVp⟩]

/-- **The source operand gives the pointer to `s`, with the footprint of
the read of `vp` alone**: the read, then each conversion, whatever step
it takes, keeps the pointer, its provenance and the footprint, and the
memory. -/
theorem vp_src_operand :
    Red ctxF (.op (.conv .lvalue lvVp false false []) vpT [.loc (.blk 2 0 .whole) []]) memVP
      (.val (.ptr (.blk 0 0 .whole)) fpVp) memVP ∧
    (∀ r m', Red ctxF (.op (.conv .pointerToPointer rdVp true false []) voidPT [.val (.ptr (.blk 0 0 .whole)) fpVp]) memVP r m' →
      r = .val (.ptr (.blk 0 0 .whole)) fpVp ∧ m' = memVP) ∧
    (∃ r m', Red ctxF (.op (.conv .pointerToPointer rdVp true false []) voidPT [.val (.ptr (.blk 0 0 .whole)) fpVp]) memVP r m') ∧
    (∀ r m', Red ctxF (.op (.conv .pointerToPointer castVp false false []) cvoidPT [.val (.ptr (.blk 0 0 .whole)) fpVp]) memVP r m' →
      r = .val (.ptr (.blk 0 0 .whole)) fpVp ∧ m' = memVP) ∧
    (∃ r m', Red ctxF (.op (.conv .pointerToPointer castVp false false []) cvoidPT [.val (.ptr (.blk 0 0 .whole)) fpVp]) memVP r m') := by
  refine ⟨.load rfl rfl
      (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (SemTestsR1.aligned_of memVP 2 _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8)))
        rfl (.ptrWhole (by decide))) (by simp))
      (fun ⟨_, hx, _⟩ => by simp at hx), ?_, ⟨_, _, .conv (.ptrToPtr rfl (.inr (.inr (SemTestsMemcpy.aligned_one _ _))))⟩, ?_,
      ⟨_, _, .convQualImplicit (by decide)⟩⟩
  · intro r m' h
    cases h with
    | conv hc =>
      cases hc <;> first | exact ⟨rfl, rfl⟩ | (exfalso; simp_all)
    | pendLift _ hk => have h := List.mem_of_getElem? hk; simp at h
    | convEnumFlt hk => simp at hk
  · intro r m' h
    cases h with
    | conv hc =>
      cases hc <;> first | exact ⟨rfl, rfl⟩ | (exfalso; simp_all)
    | pendLift _ hk => have h := List.mem_of_getElem? hk; simp at h
    | convEnumFlt hk => simp at hk
    | convQualImplicit _ => exact ⟨rfl, rfl⟩

theorem noConflict_vp : NoConflict [[], fpVp, []] := by
  rintro (_ | _ | _ | i) (_ | _ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all

/-- The copy, its operands evaluated as the elaborated ones are: `&d`
to `d`'s block, the source to `s`'s with `fpVp`, the count 4. -/
def copyVP : RExpr :=
  .op nodeVP voidPT [.val (.ptr (.blk 1 0 .whole)) [], .val (.ptr (.blk 0 0 .whole)) fpVp, .val (.int 4) []]

/-- **The copy takes its step**: 4 bytes from `s` to `d`, the bytes of
`s` in `d`. -/
theorem copy_vp_steps :
    Red ctxF copyVP memVP (.val (.ptr (.blk 1 0 .whole)) (Footprint.settleCall ([] ++ fpVp ++ [])))
      (((memVP.commit (.blk 1 0 .whole) true).commit (.blk 0 0 .whole) true).update 1
        (Mem.setBytes (locBlk 4 4 intT) 0 (Mem.getBytes (locBlk 4 4 intT (fun _ => .int 1)) 0 4))) :=
  .memcpy noConflict_vp (by decide) (.blk rfl rfl rfl (by decide) (SemTestsMemcpy.aligned_one _ _))
    (.blk rfl rfl rfl (by decide) (SemTestsMemcpy.aligned_one _ _)) rfl (by writable_bytes) rfl (.inl (by decide))

/-! ### From an object defined `volatile` through a pointer to volatile

```c
volatile int s = 1;
void g(void) { int d; volatile int *vp = &s; __builtin_memcpy(&d, (void *)vp, 4); }
void z(void) { int d; volatile int *vp = &s; __builtin_memcpy(&d, (void *)vp, 0); }
```

The same admitted spelling, from a file-scope `volatile int s`
(`VolFlipTests.vol_ptr_size_init_admitted`), a copy of 4 bytes in `g`
and one of 0 bytes in `z`, each in its own function. The frontend
elaborates both calls to the conversions of `elab_vp_call`
(`elab_vv_calls`). From `vp`'s block holding the pointer to `s`
(`memVV`: `s`, `d` and `vp` in blocks 0, 1 and 2, `s`'s of its volatile
declared type, as at either call), the read of `vp` and both conversions
give the pointer to `s` with the footprint of the read alone, at each
call's column (`vv_src_operand`). The copy of 4 bytes is then undefined
(`copy_vv_ub`, `RedUB.volCopy`: the source operand designates nothing,
`addrObj` is `none`, so the bytes at the evaluated pointer judge it, and
they are `s`'s, volatile; C17 6.7.3p7, N1570's p6, as the model reads 7.24.1p3); the
copy of 0 bytes accesses none (7.24.1p2): it takes its `Red.memcpyZero`
step, leaving the memory as it is (`copy_vv_zero`), and the bytes it
copies, none, touch no volatile object (`copy_vv_zero_no_volTouch`). -/

/-- The count `k`, converted to `size_t`, at column `c`. -/
def countArgK (k : Int) (c : Nat) : Ast.Expr :=
  .mk (.conv .assign (.mk (.intConst k) intT .rvalue (pos c)) false false []) (.mk (.int .ulong) {} none) .rvalue (pos c)

/-- The source operand at `vp`'s column `c`: `(void *)vp`, converted to `const void *`. -/
def srcVpAt (c : Nat) : Ast.Expr :=
  .mk (.conv .pointerToPointer (.mk (.conv .pointerToPointer
    (.mk (.conv .lvalue (.mk (.var (.local "vp")) vpT .lvalue (pos c)) false false []) vpT .rvalue (pos c))
    true false []) voidPT .rvalue (pos c)) false false []) cvoidPT .rvalue (pos c)

/-- The copy of `k` bytes, `(` at column `c`, `vp` at `v`, the count at `n`. -/
def nodeVV (k : Int) (c v n : Nat) : ExprNode :=
  .builtin .memcpy #[addrArg "d" intT voidPT (c + 1) false, srcVpAt v, countArgK k n] "__builtin_memcpy" false

def srcVV : String :=
  "volatile int s = 1; void g(void) { int d; volatile int *vp = &s; __builtin_memcpy(&d, (void *)vp, 4); } " ++
  "void z(void) { int d; volatile int *vp = &s; __builtin_memcpy(&d, (void *)vp, 0); }"

/-- **The frontend elaborates the two copies to these**, `g`'s and `z`'s. -/
theorem elab_vv_calls : True := by
  run_tac do
    let some p := (parse srcVV).toOption | throwError "rejected"
    for (f, k, c, v, n) in [("g", (4 : Int), 82, 95, 99), ("z", 0, 166, 179, 183)] do
      let some d := p.functions.toList.find? (fun (d : FunctionDecl) => d.name == f) | throwError "no {f}"
      let some b := d.body | throwError "no body"
      let .block _ ss := b.body | throwError "no block"
      let calls := ss.toList.filterMap fun | .expr e => some e | _ => none
      unless calls == [.mk (nodeVV k c v n) voidPT .rvalue (pos c)] do throwError "the copies of {f} differ"
      unless (b.locals.toList.map (·.type)) == [intT, vpT] do throwError "the locals of {f} differ"
    unless (p.globals.toList.map (·.type)) == [vintT] do throwError "the globals differ"
  trivial

/-- `s` (block 0, of type `volatile int`), `d` (block 1) and `vp` (block
2, holding the pointer to `s`). -/
def memVV : Mem :=
  { memVP with blocks := fun b => if b = 0 then some (locBlk 4 4 vintT (fun _ => .int 1)) else memVP.blocks b }

/-- The footprint of the read of `vp`, at column `c`, in `memVV`. -/
def fpVv (c : Nat) : Footprint := [⟨false, 2, 0, 8, false, false, MemberRepr memVV 2 0 (.mk (.var (.local "vp")) vpT .lvalue (pos c)),
  touchKind (.ptr) (.mk (.var (.local "vp")) vpT .lvalue (pos c))⟩]

/-- **The source operand gives the pointer to `s`, with the footprint of
the read of `vp` alone**, through the read and both conversions, at
`vp`'s column `c` (95 in `g`, 179 in `z`). -/
theorem vv_src_operand (c : Nat) :
    Red ctxF (.op (.conv .lvalue (.mk (.var (.local "vp")) vpT .lvalue (pos c)) false false []) vpT
      [.loc (.blk 2 0 .whole) []]) memVV (.val (.ptr (.blk 0 0 .whole)) (fpVv c)) memVV ∧
    Red ctxF (.op (.conv .pointerToPointer (.mk (.conv .lvalue (.mk (.var (.local "vp")) vpT .lvalue (pos c)) false false [])
      vpT .rvalue (pos c)) true false []) voidPT [.val (.ptr (.blk 0 0 .whole)) (fpVv c)]) memVV
      (.val (.ptr (.blk 0 0 .whole)) (fpVv c)) memVV ∧
    Red ctxF (.op (.conv .pointerToPointer (.mk (.conv .pointerToPointer (.mk (.conv .lvalue
      (.mk (.var (.local "vp")) vpT .lvalue (pos c)) false false []) vpT .rvalue (pos c)) true false []) voidPT .rvalue (pos c))
      false false []) cvoidPT [.val (.ptr (.blk 0 0 .whole)) (fpVv c)]) memVV (.val (.ptr (.blk 0 0 .whole)) (fpVv c)) memVV :=
  ⟨.load rfl rfl
      (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (SemTestsR1.aligned_of memVV 2 _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8)))
        rfl (.ptrWhole (by decide))) (by simp))
      (fun ⟨_, hx, _⟩ => by simp at hx),
   .conv (.ptrToPtr rfl (.inr (.inr (SemTestsMemcpy.aligned_one _ _)))), .convQualImplicit (show qualsOnly voidPT.ty cvoidPT.ty = true by decide)⟩

theorem noConflict_vv (c : Nat) : NoConflict [[], fpVv c, []] := by
  rintro (_ | _ | _ | i) (_ | _ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all

/-- The copy of `k` bytes, its operands evaluated as `vv_src_operand` gives them. -/
def copyVV (k : Int) (c v n : Nat) : RExpr :=
  .op (nodeVV k c v n) voidPT [.val (.ptr (.blk 1 0 .whole)) [], .val (.ptr (.blk 0 0 .whole)) (fpVv v), .val (.int k) []]

/-- **The copy of 4 bytes is undefined** (`RedUB.volCopy`): its source
operand designates nothing, so the bytes it reads judge it, and they are
`s`'s, of its volatile declared type. -/
theorem copy_vv_ub : RedUB ctxF (copyVV 4 82 95 99) memVV :=
  .volCopy (q := .blk 0 0 .whole) (by decide) (.inr ⟨rfl, rfl⟩)
    (.blk rfl rfl rfl (by decide) (SemTestsMemcpy.aligned_one _ _)) rfl
    (by
      show VolTouch _ ((some (srcVpAt 95)).bind addrObj) _ _ _ _
      rw [Option.bind_some, (by rfl : addrObj (srcVpAt 95) = none)]
      exact Block.volBits_255 0 (by decide) (by decide) (by decide +kernel))

/-- **The copy of 0 bytes accesses none**: `z`'s copy, its source operand
evaluated as `vv_src_operand 179` gives it, takes its `Red.memcpyZero`
step, from valid pointers, and leaves the memory as it is. -/
theorem copy_vv_zero :
    Red ctxF (copyVV 0 166 179 183) memVV (.val (.ptr (.blk 1 0 .whole)) (Footprint.settleCall ([] ++ fpVv 179 ++ []))) memVV :=
  .memcpyZero (noConflict_vv 179) rfl (SemTestsMemcpy.zd rfl rfl rfl (by decide) rfl (by decide +kernel))
    (SemTestsMemcpy.zs rfl rfl rfl (by decide))

/-- **The zero copy has no volatility judgment**: `RedUB.volCopy` judges
a copy by the bytes it reads or writes (`VolTouch`, of a count of
`n.toNat` bytes), and for `z`'s source operand, which designates nothing
(`addrObj` is `none`), 0 bytes touch no volatile byte of any block, at
any offset (besides `volCopy`'s own `0 < n.toNat`). -/
theorem copy_vv_zero_no_volTouch (blk : Block) (off : Nat) :
    ¬ VolTouch ctxF ((some (srcVpAt 179)).bind addrObj) blk off (0 : Int).toNat (fun _ => 255) := by
  rw [Option.bind_some, (by rfl : addrObj (srcVpAt 179) = none)]
  rintro ⟨j, k, h1, h2, -⟩
  simp at h2; omega

/-! ### To a static object defined `volatile` through an ordinary pointer slot

```c
static volatile int v; static int o; static int s = 1;
void w(void) { int *d = (int *)&v; __builtin_memcpy((void *)d, &s, 4); }
void x(void) { int *d = (int *)&o; __builtin_memcpy((void *)d, &s, 4); }
```

The intake admits both (`VolFlipTests.vol_ptr_size_init_admitted`): `d`
is an ordinary `int *` slot, and the destination `(void *)d` a pointer
cast. The frontend elaborates each destination to `dstD` (`elab_wd_dsts`),
which designates nothing (`addrObj` is `none`), so the bytes at the
evaluated pointer judge the copy. With `d` read as pointing to a block
whose declared type is `volatile int` (`memPb`'s block 1: the bits are
the declared type's, as for `v`), the copy is undefined
(`copy_wd_wrong`, `RedUB.volCopy`); to one of type `int` (block 2, as
for `o`), it takes its step and is not undefined (`copy_xd_plain`). -/

/-- The destination `(void *)d`, `d` an `int *` at column `c`. -/
def dstD (c : Nat) : Ast.Expr :=
  .mk (.conv .pointerToPointer (.mk (.conv .lvalue (.mk (.var (.local "d")) intPT .lvalue (pos c)) false false [])
    intPT .rvalue (pos c)) true false []) voidPT .rvalue (pos c)

def srcWD : String :=
  "static volatile int v; static int o; static int s = 1; void w(void) { int *d = (int *)&v; " ++
  "__builtin_memcpy((void *)d, &s, 4); } void x(void) { int *d = (int *)&o; __builtin_memcpy((void *)d, &s, 4); }"

/-- **The frontend elaborates the two destinations to `dstD`**, `w`'s at
column 116 and `x`'s at 189, and they designate nothing. -/
theorem elab_wd_dsts : True := by
  run_tac do
    let some p := (parse srcWD).toOption | throwError "rejected"
    for (f, c) in [("w", 116), ("x", 189)] do
      let some d := p.functions.toList.find? (fun (d : FunctionDecl) => d.name == f) | throwError "no {f}"
      let some b := d.body | throwError "no body"
      let .block _ ss := b.body | throwError "no block"
      let dsts := ss.toList.filterMap fun
        | .expr (.mk (.builtin .memcpy args _ _) _ _ _) => args[0]?
        | _ => none
      unless dsts == [dstD c] do throwError "the destination of {f} differs"
      unless (addrObj (dstD c)).isNone do throwError "the destination of {f} designates"
  trivial

/-- **The copy to the volatile block goes wrong** (`RedUB.volCopy`). -/
theorem copy_wd_wrong (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    Step ctxF.L E log (.expr (copyP (dstD 116) 1) c k actF stk memPb) none .wrong :=
  copy_ptr_wrong (dstD 116) rfl E log c k stk

/-- **The copy to the ordinary block is defined**: it steps, and is not
undefined. -/
theorem copy_xd_plain :
    (∃ r' m', Red ctxF (copyP (dstD 189) 2) memPb r' m') ∧ ¬ RedUB ctxF (copyP (dstD 189) 2) memPb :=
  ⟨(copy_ptr_plain (dstD 189) rfl).1, copy_ptr_plain_not_ub (dstD 189) rfl⟩

/-! ### A zero copy from a null pointer to volatile

```c
void zn(void) { int d; volatile int *vp = 0; __builtin_memcpy(&d, (void *)vp, 0); }
```

The intake admits it (`VolFlipTests.vol_ptr_size_init_admitted`), with
the cast chain of `z`'s copy (`elab_zn_call`), but `vp` holds the null
pointer (`.addr 0`, `Conv.nullInt`), so the evaluated source is no valid
argument even for 0 bytes (C17 7.24.1p2): the copy has no step in any
memory (`copy_zn_stuck`), where `z`'s takes its `Red.memcpyZero` one
(`copy_vv_zero`). -/

def srcZN : String :=
  "void zn(void) { int d; volatile int *vp = 0; __builtin_memcpy(&d, (void *)vp, 0); }"

/-- **The frontend elaborates the copy to `nodeVV 0 62 75 79`.** -/
theorem elab_zn_call : True := by
  run_tac do
    let some p := (parse srcZN).toOption | throwError "rejected"
    let some d := p.functions.toList.find? (fun (d : FunctionDecl) => d.name == "zn") | throwError "no zn"
    let some b := d.body | throwError "no body"
    let .block _ ss := b.body | throwError "no block"
    let calls := ss.toList.filterMap fun | .expr e => some e | _ => none
    unless calls == [.mk (nodeVV 0 62 75 79) voidPT .rvalue (pos 62)] do throwError "the copy differs"
    unless (b.locals.toList.map (·.type)) == [intT, vpT] do throwError "the locals differ"
  trivial

/-- **The zero copy from the null source has no step**, whatever the
memory and footprints. -/
theorem copy_zn_stuck (m : Mem) (fd fs fn : Footprint) :
    ¬ ∃ r m', Red ctxF (.op (nodeVV 0 62 75 79) voidPT
      [.val (.ptr (.blk 1 0 .whole)) fd, .val (.ptr (.addr 0)) fs, .val (.int 0) fn]) m r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ _ hs => cases hs

end VerifiedCC.C.SemTestsVolCopyFrontend
