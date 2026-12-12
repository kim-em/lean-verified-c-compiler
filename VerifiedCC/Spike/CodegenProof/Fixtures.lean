/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Trace
import VerifiedCC.Spike.Examples

/-!
# Codegen proof: complete x86 runs of the integer spike fixtures

The integer fixtures of `Spike/Examples.lean`, transformed by constant
propagation (`fixProg`, i.e. `ConstProp.transfProg`), compiled by
`Codegen.compile` and run on the x86 machine (`X64.lts`) from the loaded
state `tinyState`, each to a final state, with the expected trace. The runs are checked by the
abstract interpreter of `CodegenProof/Trace.lean` (`arun`, evaluated by the
kernel) and turned into `Star` runs by `arun_sound`.

* `exposed_runs`: returning an exposed stack address. `main` takes the
  address of its 8-byte object, converts it to an integer and returns it:
  `callIn main, retOut 0x1FFD8` (the object sits right below `main`'s frame
  under the environment's stack pointer `0x1FFF8`).
* `bytecopy_runs`: copying a pointer through bytes and storing through the
  copy: `callIn main, retOut 42`.
* `reuse_runs`: a dead stack slot reused. The two objects of the `scope` in
  the loop get the same address, so `s` (the xor of both addresses) is 0:
  `callIn main, retOut 0`.
* `callback_runs`: re-entry while an external call is pending. `main`
  calls the external `f`; the environment calls the exported `cb` below the
  pending call's stack pointer, `cb` returns 5, then `f` returns 7 and
  `main` returns it: `callIn main, extCall f, callIn cb, retOut 5,
  extRet 7, retOut 7`.
* `envAccess_runs`: ordered environment accesses. `main` passes the address
  of its one-byte object to the external `f`; `f`'s response writes 5 to
  that byte and then reads it back, seeing 5; after the return `main` loads
  the byte and returns it: `callIn main, extCall f [0x1FFC8],
  extRet 0 [write 0x1FFC8 5, read 0x1FFC8 5], retOut 5`. A lifting that
  applied the reads before the writes, or dropped the writes, fails here.
* `fold_runs`: constant propagation across pointer operations, an object's
  lifetime and a callback. Folding changes this program
  (`fold_folded`): the pointer offset, the stored value, a variable live
  across the external call and the callback's result become constants. The
  five fixtures above have nothing to fold (constant propagation leaves
  them unchanged); this one checks that the concrete run goes through folded
  code: `callIn main, extCall f, callIn cb, retOut 42, extRet 7,
  retOut 25`.
-/

set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

deriving instance DecidableEq for VerifiedCC.Spike.Event

/-! ### The common setting -/

/-- The image of a compiled fixture: code at `0x1000`, guard
`[0x10000, 0x11000)`, stack `[0x11000, 0x20000)`, the functions the
program exports. -/
def fixImage (P : Prog) (out : Output) [WellFormedLayout out.code] : Image where
  exe := out.code.toExecutable
  extArity := fun g => out.externs.lookup g
  exported := fun f => ∃ fn, P.funcs.lookup f = some fn ∧ fn.exported = true
  envRet := Codegen.envRet
  codeLo := 0x1000
  codeHi := 0x8000
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x20000

theorem fix_good {P : Prog} {out : Output} (hc : compile P (fun _ => none) = .ok out) [l : WellFormedLayout out.code]
    (hstart : l.start.toBitVec.toNat = 0x1000) (hsize : Kraken.Program.size out.code ≤ 0x7000) :
    Good (fixImage P out) out.code := by
  obtain ⟨_, hS⟩ := setup_of_compile (l := l)
    (L := { stackLo := 0x11000, globalAddr := fun _ => none, overhead := out.frame }) hc
    (I := fixImage P out) rfl (fun _ => rfl) (fun _ => Iff.rfl) rfl
    ⟨by rw [hstart]; simp only [fixImage]; omega, by rw [hstart]; simp only [fixImage]; omega, by simp only [fixImage]; omega⟩
    (by simp only [fixImage, guardSize]; omega) (by simp only [fixImage]; omega) (fun _ => rfl) rfl rfl
  exact hS.good

/-- The boundary as the interpreter sees it. -/
def fixBnd (P : Prog) (out : Output) : ABnd where
  exts := out.externs
  exported := fun f => match P.funcs.lookup f with
    | some fn => fn.exported
    | none => false
  envRet := Codegen.envRet
  stackLo := 0x11000
  top := 0x20000

theorem fixBnd_ok (P : Prog) (out : Output) [WellFormedLayout out.code] : (fixBnd P out).OK (fixImage P out) where
  ext _ := rfl
  exp f h := by
    simp only [fixBnd] at h
    split at h
    · rename_i fn hl; exact ⟨fn, hl, h⟩
    · cases h
  env := rfl
  lo := rfl
  top := rfl

/-- The loaded memory, as a function. -/
def stackF (lo n : Nat) : Nat → Option (BitVec 8) := fun a => if lo ≤ a ∧ a < lo + n then some 0 else none

theorem byte_stackMem_eq {lo n : Nat} (h : lo + n ≤ 2 ^ 64) : byte (stackMem lo n) = stackF lo n := by
  funext a
  induction n with
  | zero =>
    simp only [stackMem, List.range_zero, List.foldl_nil, byte, stackF]
    split <;> simp
  | succ n ih =>
    have e : stackMem lo (n + 1) = (stackMem lo n).insert (BitVec.ofNat 64 (lo + n)) (UInt8.ofBitVec 0) := by
      simp only [stackMem, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlt : lo + n < 2 ^ 64 := by omega
    rw [e, byte_insert _ hlt, ih (by omega)]
    simp only [stackF]
    by_cases ha : a = lo + n
    · subst ha; rw [ite_t rfl, ite_t ⟨by omega, by omega⟩]
    · rw [ite_f ha]
      by_cases h1 : lo ≤ a ∧ a < lo + n
      · rw [ite_t h1, ite_t ⟨h1.1, by omega⟩]
      · rw [ite_f h1, ite_f (by omega)]

/-- The interpreter's start: the loaded state, the environment in control. -/
def fixStart : AM := { regs := {}, mem := stackF 0x11000 0xF000, k := 0, ctl := [], waiting := true }

theorem fixStart_rel (prog : Program) [WellFormedLayout prog] : ARel prog fixStart (.wait tinyState []) :=
  ⟨tinyState.data, ⟨rfl, byte_stackMem_eq (by decide), rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩,
    ⟨tinyState.pc, rfl⟩⟩

/-- A compiled fixture's output, read off a successful compilation. -/
def fixOut (P : Prog) : Output :=
  match compile P (fun _ => none) with
  | .ok o => o
  | .error _ => ⟨[], [], fun _ => 0⟩

theorem fixOut_ok {P : Prog} (h : (compile P (fun _ => none)).toBool = true) :
    compile P (fun _ => none) = .ok (fixOut P) := by
  unfold fixOut
  revert h
  cases compile P (fun _ => none) with
  | ok o => intro _; rfl
  | error e => intro h; cases h

/-- The checker's verdict gives a complete run. -/
theorem fix_runs {P : Prog} [WellFormedLayout (fixOut P).code] (hG : Good (fixImage P (fixOut P)) (fixOut P).code)
    {n : Nat} {sc : List EnvAct} {tr : List Event}
    (h : arun (fixOut P).code (fixBnd P (fixOut P)) n sc fixStart = some tr) :
    ∃ t, Star (X64.lts (fixImage P (fixOut P))) (.wait tinyState []) tr t ∧
      (X64.lts (fixImage P (fixOut P))).final t :=
  arun_sound hG (fixBnd_ok P _) n h (fixStart_rel _)

/-- The environment calls `main` with no arguments at `0x1FFF8`. -/
def callMain : EnvAct := .call "main" [] 0x1FFF8

/-- The fixtures are compiled after constant propagation, as the driver
compiles a program (`ConstProp.transfProg`, under any float model: the
integer fixtures have no floating-point operation; `nanFM` is the one at
hand). -/
def fixProg (P : Prog) : Prog := ConstProp.transfProg Examples.nanFM P

deriving instance DecidableEq for VerifiedCC.Spike.Expr, VerifiedCC.Spike.Stmt

/-- The integer fixtures of `Spike/Examples.lean`, after constant
propagation. -/
def exposedF : Prog := fixProg Examples.exposedProg
def bytecopyF : Prog := fixProg Examples.bytecopyProg
def reuseF : Prog := fixProg Examples.reuseProg
def cbF : Prog := fixProg Examples.cbProg

/-! ### Returning an exposed stack address -/

theorem exposed_compiles : (compile exposedF (fun _ => none)).toBool = true := by decide +kernel

instance exposedLayout : WellFormedLayout (fixOut exposedF).code where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

theorem exposed_good : Good (fixImage exposedF (fixOut exposedF))
    (fixOut exposedF).code :=
  fix_good (fixOut_ok exposed_compiles) (by decide) (by decide +kernel)

/-- **The compiled `exposedProg` returns its object's address.** -/
theorem exposed_runs : ∃ t, Star (X64.lts (fixImage exposedF (fixOut exposedF)))
    (.wait tinyState []) [.callIn "main" [] [], .retOut 0x1FFD8] t ∧
      (X64.lts (fixImage exposedF (fixOut exposedF))).final t :=
  fix_runs exposed_good (n := 17) (sc := [callMain]) (by decide +kernel)

/-! ### Copying a pointer through bytes -/

theorem bytecopy_compiles : (compile bytecopyF (fun _ => none)).toBool = true := by decide +kernel

instance bytecopyLayout : WellFormedLayout (fixOut bytecopyF).code where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

theorem bytecopy_good : Good (fixImage bytecopyF (fixOut bytecopyF))
    (fixOut bytecopyF).code :=
  fix_good (fixOut_ok bytecopy_compiles) (by decide) (by decide +kernel)

/-- **The compiled `bytecopyProg` stores through the copied pointer** and
returns 42. -/
theorem bytecopy_runs : ∃ t, Star (X64.lts (fixImage bytecopyF (fixOut bytecopyF)))
    (.wait tinyState []) [.callIn "main" [] [], .retOut 42] t ∧
      (X64.lts (fixImage bytecopyF (fixOut bytecopyF))).final t :=
  fix_runs bytecopy_good (n := 216) (sc := [callMain]) (by decide +kernel)

/-! ### Reusing a dead stack slot -/

theorem reuse_compiles : (compile reuseF (fun _ => none)).toBool = true := by decide +kernel

instance reuseLayout : WellFormedLayout (fixOut reuseF).code where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

theorem reuse_good : Good (fixImage reuseF (fixOut reuseF)) (fixOut reuseF).code :=
  fix_good (fixOut_ok reuse_compiles) (by decide) (by decide +kernel)

/-- **Both iterations' objects of the compiled `reuseProg` share an
address**: the xor of the two addresses, returned, is 0. -/
theorem reuse_runs : ∃ t, Star (X64.lts (fixImage reuseF (fixOut reuseF)))
    (.wait tinyState []) [.callIn "main" [] [], .retOut 0] t ∧
      (X64.lts (fixImage reuseF (fixOut reuseF))).final t :=
  fix_runs reuse_good (n := 95) (sc := [callMain]) (by decide +kernel)

/-! ### Re-entry while an external call is pending -/

theorem callback_compiles : (compile cbF (fun _ => none)).toBool = true := by decide +kernel

instance callbackLayout : WellFormedLayout (fixOut cbF).code where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

theorem callback_good : Good (fixImage cbF (fixOut cbF)) (fixOut cbF).code :=
  fix_good (fixOut_ok callback_compiles) (by decide) (by decide +kernel)

/-- **A callback during a pending external call.** The environment calls
`cb` at `0x1FF08`, below the pending call's stack pointer. -/
theorem callback_runs : ∃ t, Star (X64.lts (fixImage cbF (fixOut cbF)))
    (.wait tinyState [])
    [.callIn "main" [] [], .extCall "f" [], .callIn "cb" [] [], .retOut 5, .extRet 7 [], .retOut 7] t ∧
      (X64.lts (fixImage cbF (fixOut cbF))).final t :=
  fix_runs callback_good (n := 25) (sc := [callMain, .call "cb" [] 0x1FF08, .ret 7]) (by decide +kernel)

/-! ### Ordered environment accesses -/

/-- `long main(void) { unsigned char x[1]; f(x); return x[0]; }`, with `f`
external. -/
def envAccMain : Func :=
  { params := [], exported := true,
    body := .scope "x" 1 (.seq (.ext "r" "f" [.var "x"]) (.seq (.load "t" .u8 (.var "x")) (.ret (.var "t")))) }

def envAccProg : Prog := { funcs := [("main", envAccMain)], globals := [] }

def envAccF : Prog := fixProg envAccProg

theorem envAcc_compiles : (compile envAccF (fun _ => none)).toBool = true := by decide +kernel

instance envAccLayout : WellFormedLayout (fixOut envAccF).code where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

theorem envAcc_good : Good (fixImage envAccF (fixOut envAccF)) (fixOut envAccF).code :=
  fix_good (fixOut_ok envAcc_compiles) (by decide) (by decide +kernel)

/-- **The environment's write is seen by its own later read and by the
unit.** `main`'s object is at `0x1FFC8`; the response of `f` writes 5 there
and reads 5 back; `main` then returns the byte. -/
theorem envAccess_runs : ∃ t, Star (X64.lts (fixImage envAccF (fixOut envAccF)))
    (.wait tinyState [])
    [.callIn "main" [] [], .extCall "f" [0x1FFC8], .extRet 0 [.write 0x1FFC8 5, .read 0x1FFC8 5], .retOut 5] t ∧
      (X64.lts (fixImage envAccF (fixOut envAccF))).final t :=
  fix_runs envAcc_good (n := 28) (sc := [callMain, .ret 0 [.write 0x1FFC8 5, .read 0x1FFC8 5]]) (by decide +kernel)

/-! ### Constant propagation across pointers, lifetimes and callbacks -/

/-- `long main(void) { long k = 3; { char x[8]; char *p = x + (k + 4);
*p = k * 5; long r = f(); long t = *p; return t + r + k; } }`, with `f`
external. -/
def foldMain : Func :=
  { params := [], exported := true,
    body := .seq (.assign "k" (.const 3)) (.scope "x" 8
      (.seq (.ptrAdd "p" (.var "x") (.binop .add (.var "k") (.const 4)))
      (.seq (.store .u8 (.var "p") (.binop .mul (.var "k") (.const 5)))
      (.seq (.ext "r" "f" [])
      (.seq (.load "t" .u8 (.var "p"))
        (.ret (.binop .add (.binop .add (.var "t") (.var "r")) (.var "k")))))))) }

/-- `long cb(void) { long a = 2; return a * 21; }`, exported. -/
def foldCb : Func :=
  { params := [], exported := true, body := .seq (.assign "a" (.const 2)) (.ret (.binop .mul (.var "a") (.const 21))) }

def foldProg : Prog := { funcs := [("main", foldMain), ("cb", foldCb)], globals := [] }

def foldF : Prog := fixProg foldProg

/-- **Constant propagation folded the integer expressions**: the pointer
offset `k + 4` to 7, the stored `k * 5` to 15, `k` after the external call
and inside the object's lifetime to 3, and the callback's `a * 21` to 42. So
the run below goes through folded code. -/
theorem fold_folded : foldF.funcs.map (fun p => p.2.body) =
    [.seq (.assign "k" (.const 3)) (.scope "x" 8
      (.seq (.ptrAdd "p" (.var "x") (.const 7))
      (.seq (.store .u8 (.var "p") (.const 15))
      (.seq (.ext "r" "f" [])
      (.seq (.load "t" .u8 (.var "p"))
        (.ret (.binop .add (.binop .add (.var "t") (.var "r")) (.const 3)))))))),
     .seq (.assign "a" (.const 2)) (.ret (.const 42))] := by decide +kernel

theorem fold_compiles : (compile foldF (fun _ => none)).toBool = true := by decide +kernel

instance foldLayout : WellFormedLayout (fixOut foldF).code where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

theorem fold_good : Good (fixImage foldF (fixOut foldF)) (fixOut foldF).code :=
  fix_good (fixOut_ok fold_compiles) (by decide) (by decide +kernel)

/-- **The folded program runs as the source does.** `main` stores 15 at
`x + 7`, calls `f`; the environment calls `cb` back at `0x1FE08`, which
returns the folded 42; `f` returns 7; `main` loads the byte back and returns
`15 + 7 + 3`. -/
theorem fold_runs : ∃ t, Star (X64.lts (fixImage foldF (fixOut foldF)))
    (.wait tinyState [])
    [.callIn "main" [] [], .extCall "f" [], .callIn "cb" [] [], .retOut 42, .extRet 7 [], .retOut 25] t ∧
      (X64.lts (fixImage foldF (fixOut foldF))).final t :=
  fix_runs fold_good (n := 63) (sc := [callMain, .call "cb" [] 0x1FE08, .ret 7]) (by decide +kernel)

end VerifiedCC.Spike.CodegenProof
