/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Trace
import VerifiedCC.Spike.Examples
import VerifiedCC.Spike.EndToEnd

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
* `glob_runs`: initialized globals. The program has two globals placed by
  the loader in the data image (`dataImage`, `loadImage`): `p`, whose
  initializer is the address of `x` (`InitByte.sym "x" 0 i`), and `x`,
  holding 42. Compiled with those global addresses (`globAddr`), `main`
  takes `addrOf p`, loads the pointer, loads through it and returns the
  pointee: `callIn main, retOut 42`, from the state `globState`, which
  satisfies the loader assumption (`glob_loaded`).
* `share_runs`: initial sharing, followed by the environment (thirteenth
  review). The exported global `g` is initialised with the address of the
  private global `h`, which holds 1. The environment's first call of
  `main` reads `g`'s eight bytes (`0x9008`, little-endian) and writes 5 to
  `h`; `main` loads `h` and returns it: `callIn main [] shareAcc,
  retOut 5`, from `shareState` (`share_loaded`). For the same loaded image
  and the source memory `shMem` (`g` and `h` shared, `h` because `g`
  points to it) `Bridge.InitRel` holds (`share_initRel`), the source has
  the same trace, defined and final (`share_source_runs`: the accesses
  are no contract violation), and `spike_correct` applies
  (`share_spike_correct`).
* `short_runs`: short and empty initializers. The 8-byte global `y` is
  initialised with the one byte 42 and the 8-byte global `z` with nothing;
  the data image maps all eight bytes of each, zero-padded (`shortSegs_eq`),
  so `main` reads `y` and `z` as `i64` and returns `y + z`:
  `callIn main, retOut 42`.
* `icall_runs`: an internal call that resumes its caller (twelfth
  review). The exported `main(a)` computes `l = a + 3`, calls the
  non-exported `g(a, 7)`, which returns `x * 10 + y`, and returns `r + l`;
  called with `a = 5`: `callIn main [5], retOut 65`, with no external event
  (`57 + 8`: the arguments arrive in order, and `l` survives the call).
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
  code := [(0x1000, 0x8000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x20000

theorem fix_good {P : Prog} {ga : String → Option Nat} {out : Output} (hc : compile P ga = .ok out)
    [l : WellFormedLayout out.code]
    (hstart : l.start.toBitVec.toNat = 0x1000) (hsize : Kraken.Program.size out.code ≤ 0x7000) :
    Good (fixImage P out) out.code := by
  obtain ⟨_, hS⟩ := setup_of_compile (l := l)
    (L := { stackLo := 0x11000, globalAddr := ga, overhead := out.frame }) hc
    (I := fixImage P out) rfl (fun _ => rfl) (fun _ => Iff.rfl) rfl
    ⟨(0x1000, 0x8000), List.mem_singleton_self _, by rw [hstart]; decide, by rw [hstart]; show 0x1000 + _ ≤ 0x8000; omega, by decide⟩
    (by simp only [fixImage, guardSize]; omega) (by simp only [fixImage]; omega) (fun _ => rfl) rfl rfl rfl
  exact hS.good

/-- The boundary's addresses hold in the image of a compiled fixture
(`boundary_of_compile`). -/
theorem fix_boundary {P : Prog} {ga : String → Option Nat} {out : Output} (hc : compile P ga = .ok out)
    [l : WellFormedLayout out.code]
    (hstart : l.start.toBitVec.toNat = 0x1000) (hsize : Kraken.Program.size out.code ≤ 0x7000) :
    Boundary (fixImage P out) :=
  boundary_of_compile hc rfl (fun _ => rfl) (fun _ => Iff.rfl) rfl
    ⟨(0x1000, 0x8000), List.mem_singleton_self _, by rw [hstart]; decide, by rw [hstart]; show 0x1000 + _ ≤ 0x8000; omega, by decide⟩

/-- The executable's extent lies in the canonical lower half, in the
image of a compiled fixture (`extent_of_compile`). -/
theorem fix_extent {P : Prog} {out : Output} [l : WellFormedLayout out.code]
    (hstart : l.start.toBitVec.toNat = 0x1000) (hsize : Kraken.Program.size out.code ≤ 0x7000) :
    (fixImage P out).exe.startAddr.toBitVec.toNat + ((fixImage P out).exe.program.map (·.size)).sum ≤
      2 ^ 47 :=
  extent_of_compile rfl ⟨(0x1000, 0x8000), List.mem_singleton_self _, by rw [hstart]; decide, by rw [hstart]; show 0x1000 + _ ≤ 0x8000; omega⟩
    (fun r hr => by simp only [fixImage, List.mem_singleton] at hr; subst hr; decide)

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

/-! ### Initialized globals in the data image

The fixtures above run with no globals (`compile P (fun _ => none)`) and
the stack as the only data memory. Here the loader places two globals in
the data image, outside the code, the guard and the stack: `p`, whose
initializer is the address of `x` (`InitByte.sym`, resolved by the loader
through the global addresses), and `x`, holding 42. -/

/-- The byte an initializer byte denotes once the globals are placed at
`ga`: byte `i` (little-endian) of the address of `name` plus `off`. -/
def InitByte.toByte (ga : String → Option Nat) : InitByte → Option (BitVec 8)
  | .int v => some v
  | .sym name off i => (ga name).map fun a => (BitVec.ofNat 64 (a + off)).extractLsb' (8 * i) 8

/-- The data image of the globals `gs` placed at `ga`: for each global, its
address and its `g.size` initial bytes, the initializer padded with zero
bytes up to the size and cut off at it, as `Bridge.InitRel.declared`
specifies the global's object (`none` if a global or a symbol has no
address). -/
def dataImage (ga : String → Option Nat) (gs : List Global) : Option (List (Nat × List (BitVec 8))) :=
  gs.mapM fun g => do
    let a ← ga g.name
    let bs ← (List.range g.size).mapM fun i => InitByte.toByte ga (g.init.getD i (.int 0))
    pure (a, bs)

/-- Map the bytes `bs` at `a, a + 1, …`. -/
def insertBytes : DataMem → Nat → List (BitVec 8) → DataMem
  | m, _, [] => m
  | m, a, b :: bs => insertBytes (m.insert (BitVec.ofNat 64 a) (UInt8.ofBitVec b)) (a + 1) bs

/-- Load the segments of a data image. -/
def loadImage (segs : List (Nat × List (BitVec 8))) (m : DataMem) : DataMem :=
  segs.foldl (fun m s => insertBytes m s.1 s.2) m

/-- `loadImage`, on memory as a function. -/
def loadF (segs : List (Nat × List (BitVec 8))) (f : Nat → Option (BitVec 8)) : Nat → Option (BitVec 8) :=
  segs.foldl (fun f s => fun x => if s.1 ≤ x ∧ x < s.1 + s.2.length then s.2[x - s.1]? else f x) f

theorem byte_insertBytes (bs : List (BitVec 8)) : ∀ (m : DataMem) (a : Nat), a + bs.length ≤ 2 ^ 64 →
    ∀ x, byte (insertBytes m a bs) x = if a ≤ x ∧ x < a + bs.length then bs[x - a]? else byte m x := by
  induction bs with
  | nil => intro m a _ x; rw [ite_f (by simp)]; rfl
  | cons b bs ih =>
    intro m a h x
    simp only [insertBytes, List.length_cons] at h ⊢
    rw [ih _ _ (by omega), byte_insert _ (by omega)]
    by_cases h1 : a + 1 ≤ x ∧ x < a + 1 + bs.length
    · rw [ite_t h1, ite_t ⟨by omega, by omega⟩]
      obtain ⟨k, rfl⟩ : ∃ k, x = a + 1 + k := ⟨x - (a + 1), by omega⟩
      rw [show a + 1 + k - a = k + 1 by omega, show a + 1 + k - (a + 1) = k by omega, List.getElem?_cons_succ]
    · rw [ite_f h1]
      by_cases hx : x = a
      · subst hx; rw [ite_t rfl, ite_t ⟨Nat.le_refl _, by omega⟩, Nat.sub_self, List.getElem?_cons_zero]
      · rw [ite_f hx]
        by_cases h2 : a ≤ x ∧ x < a + (bs.length + 1)
        · exact absurd h2 (by omega)
        · rw [ite_f h2]

theorem byte_loadImage (segs : List (Nat × List (BitVec 8))) : ∀ (m : DataMem) (f : Nat → Option (BitVec 8)),
    (∀ s ∈ segs, s.1 + s.2.length ≤ 2 ^ 64) → byte m = f → byte (loadImage segs m) = loadF segs f := by
  induction segs with
  | nil => intro m f _ h; exact h
  | cons s segs ih =>
    intro m f hs h
    simp only [loadImage, loadF, List.foldl_cons] at ih ⊢
    refine ih _ _ (fun s' h' => hs s' (List.mem_cons_of_mem _ h')) ?_
    funext x
    rw [byte_insertBytes _ _ _ (hs s List.mem_cons_self), h]

/-- `p` at `0x9000`, `x` at `0x9008`. -/
def globAddr : String → Option Nat := fun g => if g = "p" then some 0x9000 else if g = "x" then some 0x9008 else none

/-- `long x = 42; long *p = &x;` -/
def globVars : List Global :=
  [{ name := "p", size := 8, init := (List.range 8).map (.sym "x" 0 ·) },
   { name := "x", size := 8, init := .int 42 :: List.replicate 7 (.int 0) }]

/-- `long main(void) { long **q = &p; long *a = *q; long v = *a; return v; }`. -/
def globMain : Func :=
  { params := [], exported := true,
    body := .seq (.addrOf "q" "p") (.seq (.load "a" .ptr (.var "q"))
      (.seq (.load "v" .i64 (.var "a")) (.ret (.var "v")))) }

def globProg : Prog := { funcs := [("main", globMain)], globals := globVars }

def globF : Prog := fixProg globProg

def globSegs : List (Nat × List (BitVec 8)) := (dataImage globAddr globVars).getD []

/-- **The data image resolves the symbol**: `p`'s eight bytes are the
address of `x`, `0x9008`, little-endian. -/
theorem globSegs_eq : dataImage globAddr globVars = some globSegs ∧
    globSegs = [(0x9000, [0x08, 0x90, 0, 0, 0, 0, 0, 0]), (0x9008, [42, 0, 0, 0, 0, 0, 0, 0])] := by
  decide +kernel

/-- The loaded state: the stack and the data image mapped. -/
def globState : MachineState := ⟨{ dmem := loadImage globSegs (stackMem 0x11000 0xF000) }, 0⟩

def globStart : AM := { fixStart with mem := loadF globSegs (stackF 0x11000 0xF000) }

theorem globStart_rel (prog : Program) [WellFormedLayout prog] : ARel prog globStart (.wait globState []) :=
  ⟨globState.data, ⟨rfl, byte_loadImage _ _ _ (by rw [globSegs_eq.2]; decide) (byte_stackMem_eq (by decide)),
    rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩, ⟨globState.pc, rfl⟩⟩

theorem byte_globState : byte globState.data.dmem = fun x =>
    if 0x9008 ≤ x ∧ x < 0x9008 + 8 then [42, 0, 0, 0, 0, 0, 0, 0][x - 0x9008]?
    else if 0x9000 ≤ x ∧ x < 0x9000 + 8 then [0x08, 0x90, 0, 0, 0, 0, 0, 0][x - 0x9000]?
    else stackF 0x11000 0xF000 x := by
  have h := byte_loadImage globSegs (stackMem 0x11000 0xF000) _ (by rw [globSegs_eq.2]; decide)
    (byte_stackMem_eq (by decide))
  rw [globSegs_eq.2] at h
  exact h

theorem glob_compiles : (compile globF globAddr).toBool = true := by decide +kernel

/-- `globF`'s output, read off its successful compilation. -/
def globOut : Output :=
  match compile globF globAddr with
  | .ok o => o
  | .error _ => ⟨[], [], fun _ => 0⟩

theorem globOut_ok : compile globF globAddr = .ok globOut := by
  have h := glob_compiles
  unfold globOut
  revert h
  cases compile globF globAddr with
  | ok o => intro _; rfl
  | error e => intro h; cases h

instance globLayout : WellFormedLayout globOut.code where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

/-- The loader assumption holds of `globState`: the data image lies
outside the code, the guard and the stack. -/
theorem glob_loaded : Loaded (fixImage globF globOut) globState := by
  have hb := byte_globState
  refine ⟨fun r hr a h1 h2 => ?_, by decide, by simp only [fixImage]; exact List.pairwise_singleton _ _,
    fun a h1 h2 => ?_, fun a h1 h2 => ?_, by decide, ?_, by decide, by decide, fix_boundary globOut_ok (by decide) (by decide +kernel),
    fix_extent (by decide) (by decide +kernel), labels_of_compile globOut_ok rfl,
    ⟨by decide, by decide, fun a h => ?_⟩,
    (fun _ h => by cases h), ⟨rfl, rfl⟩⟩
  all_goals try simp only [fixImage] at *
  all_goals try (simp only [List.mem_singleton] at hr; subst hr; simp only at h1 h2)
  all_goals rw [hb]; simp only [stackF]
  · rw [ite_f (by omega), ite_f (by omega), ite_f (by omega)]
  · rw [ite_f (by omega), ite_f (by omega), ite_f (by omega)]
  · rw [ite_f (by omega), ite_f (by omega), ite_t (by omega)]; rfl
  · rw [ite_f (by omega), ite_f (by omega), ite_f (by omega)]
  · rw [ite_f (by omega), ite_f (by omega), ite_f (by omega)]

theorem glob_good : Good (fixImage globF globOut) globOut.code :=
  fix_good globOut_ok (by decide) (by decide +kernel)

/-- **Loads through an initialized global pointer.** `main` takes the
address of `p`, loads from it the pointer to `x` that the data image holds
(the resolved `InitByte.sym`), loads `x` through it and returns 42. -/
theorem glob_runs : ∃ t, Star (X64.lts (fixImage globF globOut))
    (.wait globState []) [.callIn "main" [] [], .retOut 42] t ∧
      (X64.lts (fixImage globF globOut)).final t :=
  arun_sound glob_good (fixBnd_ok globF _) 20 (sc := [callMain]) (by decide +kernel) (globStart_rel _)

/-! ### Initial sharing, then the environment follows it (thirteenth review)

The exported global `g` is initialised with the address of the private
global `h` (`InitByte.sym "h" 0 i`), so `h` is reachable from shared
memory before the unit runs and `Bridge.InitRel.closed` makes it shared.
The environment's first call of `main` follows the exported initializer:
its access list reads `g`'s eight bytes (the address of `h`, `0x9008`,
little-endian) and then writes 5 to the low byte of `h`. `main` then
loads `h` and returns it, observing the environment's write:
`callIn main [] shareAcc, retOut 5`. The same loaded image is related to
the source's initial memory by `InitRel` (`share_initRel`), and the
source has the same trace, defined and ending in a final state
(`share_source_runs`): no `envBad`. -/

/-- `g` at `0x9000`, `h` at `0x9008`. -/
def shareAddr : String → Option Nat := fun n => if n = "g" then some 0x9000 else if n = "h" then some 0x9008 else none

/-- `long h = 1; long *g = &h;`, with `g` exported and `h` not. -/
def shareVars : List Global :=
  [{ name := "g", size := 8, init := (List.range 8).map (.sym "h" 0 ·), exported := true },
   { name := "h", size := 8, init := [.int 1] }]

/-- `long main(void) { long *q = &h; long v = *q; return v; }`, exported. -/
def shareMain : Func :=
  { params := [], exported := true,
    body := .seq (.addrOf "q" "h") (.seq (.load "v" .i64 (.var "q")) (.ret (.var "v"))) }

def shareProg : Prog := { funcs := [("main", shareMain)], globals := shareVars }

def shareF : Prog := fixProg shareProg

/-- Constant propagation leaves the program as it is. -/
theorem share_transf (fm : FloatModel) : ConstProp.transfProg fm shareProg = shareProg := rfl

def shareSegs : List (Nat × List (BitVec 8)) := (dataImage shareAddr shareVars).getD []

/-- **The data image resolves the symbol**: `g`'s eight bytes are the
address of `h`, `0x9008`, little-endian; `h` holds 1. -/
theorem shareSegs_eq : dataImage shareAddr shareVars = some shareSegs ∧
    shareSegs = [(0x9000, [0x08, 0x90, 0, 0, 0, 0, 0, 0]), (0x9008, [1, 0, 0, 0, 0, 0, 0, 0])] := by
  decide +kernel

/-- The environment's accesses when it first calls `main`: it reads `g`'s
eight bytes, the address of `h`, and writes 5 to the low byte of `h`. -/
def shareAcc : List Access :=
  [.read 0x9000 0x08, .read 0x9001 0x90, .read 0x9002 0, .read 0x9003 0,
   .read 0x9004 0, .read 0x9005 0, .read 0x9006 0, .read 0x9007 0, .write 0x9008 5]

/-- The loaded state: the stack and the data image mapped. -/
def shareState : MachineState := ⟨{ dmem := loadImage shareSegs (stackMem 0x11000 0xF000) }, 0⟩

def shareStart : AM := { fixStart with mem := loadF shareSegs (stackF 0x11000 0xF000) }

theorem shareStart_rel (prog : Program) [WellFormedLayout prog] : ARel prog shareStart (.wait shareState []) :=
  ⟨shareState.data, ⟨rfl, byte_loadImage _ _ _ (by rw [shareSegs_eq.2]; decide) (byte_stackMem_eq (by decide)),
    rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩, ⟨shareState.pc, rfl⟩⟩

theorem byte_shareState : byte shareState.data.dmem = fun x =>
    if 0x9008 ≤ x ∧ x < 0x9008 + 8 then [1, 0, 0, 0, 0, 0, 0, 0][x - 0x9008]?
    else if 0x9000 ≤ x ∧ x < 0x9000 + 8 then [0x08, 0x90, 0, 0, 0, 0, 0, 0][x - 0x9000]?
    else stackF 0x11000 0xF000 x := by
  have h := byte_loadImage shareSegs (stackMem 0x11000 0xF000) _ (by rw [shareSegs_eq.2]; decide)
    (byte_stackMem_eq (by decide))
  rw [shareSegs_eq.2] at h
  exact h

theorem share_compiles : (compile shareF shareAddr).toBool = true := by decide +kernel

/-- `shareF`'s output, read off its successful compilation. -/
def shareOut : Output :=
  match compile shareF shareAddr with
  | .ok o => o
  | .error _ => ⟨[], [], fun _ => 0⟩

theorem shareOut_ok : compile shareF shareAddr = .ok shareOut := by
  have h := share_compiles
  unfold shareOut
  revert h
  cases compile shareF shareAddr with
  | ok o => intro _; rfl
  | error e => intro h; cases h

instance shareLayout : WellFormedLayout shareOut.code where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

/-- The loader assumption holds of `shareState`. -/
theorem share_loaded : Loaded (fixImage shareF shareOut) shareState := by
  have hb := byte_shareState
  refine ⟨fun r hr a h1 h2 => ?_, by decide, by simp only [fixImage]; exact List.pairwise_singleton _ _,
    fun a h1 h2 => ?_, fun a h1 h2 => ?_, by decide, ?_, by decide, by decide, fix_boundary shareOut_ok (by decide) (by decide +kernel),
    fix_extent (by decide) (by decide +kernel), labels_of_compile shareOut_ok rfl,
    ⟨by decide, by decide, fun a h => ?_⟩,
    (fun _ h => by cases h), ⟨rfl, rfl⟩⟩
  all_goals try simp only [fixImage] at *
  all_goals try (simp only [List.mem_singleton] at hr; subst hr; simp only at h1 h2)
  all_goals rw [hb]; simp only [stackF]
  · rw [ite_f (by omega), ite_f (by omega), ite_f (by omega)]
  · rw [ite_f (by omega), ite_f (by omega), ite_f (by omega)]
  · rw [ite_f (by omega), ite_f (by omega), ite_t (by omega)]; rfl
  · rw [ite_f (by omega), ite_f (by omega), ite_f (by omega)]
  · rw [ite_f (by omega), ite_f (by omega), ite_f (by omega)]

theorem share_good : Good (fixImage shareF shareOut) shareOut.code :=
  fix_good shareOut_ok (by decide) (by decide +kernel)

/-- **The environment follows the exported initializer.** It calls `main`
after reading `g`'s eight bytes, `h`'s address, and writing 5 to `h`;
`main` loads `h` and returns the environment's 5. -/
theorem share_runs : ∃ t, Star (X64.lts (fixImage shareF shareOut))
    (.wait shareState []) [.callIn "main" [] shareAcc, .retOut 5] t ∧
      (X64.lts (fixImage shareF shareOut)).final t :=
  arun_sound share_good (fixBnd_ok shareF _) 16 (sc := [.call "main" [] 0x1FFF8 shareAcc]) (by decide +kernel)
    (shareStart_rel _)

/-! #### The source side of the sharing fixture -/

/-- The source's symbol table: `g` is block 0, `h` block 1. -/
def shareGenv : String → Option BlockId := fun n => if n = "g" then some 0 else if n = "h" then some 1 else none

/-- The block of `g`: the eight fragments of the pointer to `h`, exported,
so shared and exposed at its loader address. -/
def shBlkG : Block :=
  { size := 8, contents := fun i => .frag (.blk 1 0) i, alive := true, addr := some 0x9000, exposed := true,
    born := 0, died := none, shared := true }

/-- The block of `h`, holding 1: not exported, but reachable from `g`, so
shared and exposed at its loader address too (`Bridge.InitRel.closed`). -/
def shBlkH : Block :=
  { size := 8, contents := fun i => if i = 0 then .int 1 else .int 0, alive := true, addr := some 0x9008,
    exposed := true, born := 0, died := none, shared := true }

def shBlocks : BlockId → Option Block := fun b =>
  if b = 0 then some shBlkG else if b = 1 then some shBlkH else none

/-- The source's initial memory: the two globals. -/
def shMem : Mem := { blocks := shBlocks, next := 2, clock := 1 }

/-- Where the loader put the blocks. -/
def shTa : Bridge.TA := fun b => if b = 0 then some 0x9000 else if b = 1 then some 0x9008 else none

/-- The flat layout code generation uses. -/
def shareFlat : Flat.Layout where
  stackLo := 0x11000
  globalAddr := shareAddr
  overhead := shareOut.frame

theorem shBlocks_cases {b : BlockId} {blk : Block} (h : shBlocks b = some blk) :
    (b = 0 ∧ blk = shBlkG) ∨ (b = 1 ∧ blk = shBlkH) := by
  simp only [shBlocks] at h
  split at h
  · cases h; left; exact ⟨‹_›, rfl⟩
  · split at h
    · cases h; right; exact ⟨‹_›, rfl⟩
    · cases h

theorem shareGenv_cases {n : String} {b : BlockId} (h : shareGenv n = some b) :
    (n = "g" ∧ b = 0) ∨ (n = "h" ∧ b = 1) := by
  simp only [shareGenv] at h
  split at h
  · cases h; left; exact ⟨‹_›, rfl⟩
  · split at h
    · cases h; right; exact ⟨‹_›, rfl⟩
    · cases h

/-- Every block of the initial memory is shared. -/
theorem shMem_closed : ∀ b blk, Mem.Reachable shMem [] b → shMem.blocks b = some blk → blk.shared = true :=
  fun _ _ _ hb => by rcases shBlocks_cases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl

theorem shMem_update_h : shMem.update 1 { shBlkH with exposed := true } = shMem := by
  simp only [Mem.update, shMem]
  congr 1
  funext b
  split
  · subst_vars; rfl
  · rfl

/-- **The loaded image and the source's initial memory are related**, by
the layout code generation uses and the placement the loader chose:
`g` exported at `0x9000`, `h` shared because `g` points to it, at
`0x9008`. -/
theorem share_initRel (fm : FloatModel) :
    Bridge.InitRel (ConstProp.transfProg fm shareProg) shareGenv shareFlat shMem (byte shareState.data.dmem)
      0x20000 shTa := by
  rw [share_transf, byte_shareState]
  constructor
  · intro b hb
    match b, hb with
    | n + 2, _ => simp [shMem, shBlocks]
  · intro b hb
    match b, hb with
    | 0, _ | 1, _ => rfl
    | n + 2, h => exact absurd h (by simp [shMem])
  · intro b blk hb
    rcases shBlocks_cases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨rfl, rfl, by decide⟩
  · intro b blk hb; rcases shBlocks_cases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨_, rfl, by decide, by decide, by decide⟩
  · intro b blk a hb ha
    rcases shBlocks_cases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases ha <;> rfl
  · intro b blk hb hx
    rcases shBlocks_cases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro b b' blk blk' a a' hne hb hb' hta hta'
    rcases shBlocks_cases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases shBlocks_cases hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [shTa] at hta hta' <;> subst hta hta' <;> simp_all [shBlkG, shBlkH]
  · intro b blk a i hb hta hi
    rcases shBlocks_cases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [shTa] at hta <;>
      subst hta <;> simp only [shBlkG, shBlkH] at hi ⊢
    · refine ⟨(Mem.bytesOf (BitVec.ofNat 64 0x9008)).getD i 0, ?_, hi, _, _, rfl, by decide, rfl, ?_⟩
      · match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      · match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    · match i, hi with
      | 0, _ => exact ⟨1, rfl, rfl⟩
      | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact ⟨0, rfl, rfl⟩
  · intro g; constructor
    · intro b hb
      rcases shareGenv_cases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl, rfl⟩
    · intro hg
      simp only [shareGenv] at hg; simp only [shareFlat, shareAddr]
      split at hg
      · cases hg
      · split at hg
        · cases hg
        · simp [*]
  · intro g b hg
    rcases shareGenv_cases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro g hg
    simp only [shareProg, shareVars, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · refine ⟨0, shBlkG, rfl, rfl, rfl, fun i hi => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    · refine ⟨1, shBlkH, rfl, rfl, rfl, fun i hi => ?_, fun h => by cases h⟩
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  · intro g hg; simp only [shareProg, shareVars, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> decide
  · intro name b hg
    rcases shareGenv_cases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨shareVars[0], by simp [shareProg, shareVars], rfl⟩
    · exact ⟨shareVars[1], by simp [shareProg, shareVars], rfl⟩
  · intro n₁ n₂ b h₁ h₂
    rcases shareGenv_cases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases shareGenv_cases h₂ with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> first | rfl | cases h
  · intro b hb
    obtain ⟨blk, hb⟩ := Option.isSome_iff_exists.1 hb
    rcases shBlocks_cases hb with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨"g", rfl⟩
    · exact ⟨"h", rfl⟩
  · intro a h1 h2; simp only [shareFlat] at h1
    rw [ite_f (by omega), ite_f (by omega)]; simp only [stackF]; rw [ite_t (by omega)]; rfl
  · decide
  · decide
  · intro b blk a hb hta
    rcases shBlocks_cases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [shTa] at hta <;>
      subst hta <;> left <;> decide
  · intro g; have := EndToEnd.frame_aligned shareOut_ok g; simpa [shareFlat, VerifiedCC.Spike.blockAlign] using this
  · exact shMem_closed
  · intro b blk hb; rcases shBlocks_cases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  · intro b blk hb hx
    have hg : Bridge.ExportReach shareProg shareGenv shMem 0 :=
      .root (g := shareVars[0]) (by simp [shareProg, shareVars]) rfl rfl
    rcases shBlocks_cases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hg
    · exact .frag (b' := 0) (blk' := shBlkG) (i := 0) (p := .blk 1 0) hg rfl (by decide) (by decide)
        (Or.inl ⟨0, rfl⟩)
  · rfl
  · intro _ _; rfl

/-- An environment read of byte `a` of `g`: it sees byte `a - 0x9000` of
`h`'s address, and leaves the memory as it was (`h` is already exposed at
its address). -/
theorem share_read {a : Nat} {v : BitVec 8} (h1 : 0x9000 ≤ a) (h2 : a < 0x9008)
    (hv : Mem.intByte shMem (shBlkG.contents (a - 0x9000)) = some v) : Mem.ReadOK shMem a v shMem := by
  have hpi : Mem.PtrToInt shMem (.blk 1 0) shMem (BitVec.ofNat 64 (0x9008 + 0)) := by
    have := Mem.PtrToInt.blk (m := shMem) (b := 1) (off := 0) (blk := shBlkH) (a := 0x9008) rfl (by decide)
      (.mk (.known rfl rfl rfl) rfl)
    rwa [shMem_update_h] at this
  exact ⟨0, shBlkG, 0x9000, shMem, ⟨rfl, rfl, rfl, rfl, h1, h2⟩, .fragLive ⟨shBlkH, rfl, rfl⟩ hpi .nil,
    Or.inl hv, .done shMem_closed⟩

/-- The memory after the environment's accesses: 5 in the low byte of `h`. -/
def shMem1 : Mem := shMem.update 1 (Mem.setBytes shBlkH 0 [.int 5])

/-- **The source accepts the environment's accesses**: the reads of `g`
see the address of `h` (no read outside shared memory, so no
contract violation), and the write hits `h`, which is shared. -/
theorem share_env_accesses : Mem.EnvAccesses shMem shareAcc shMem1 :=
  .read (share_read (by decide) (by decide) rfl) <| .read (share_read (by decide) (by decide) rfl) <|
  .read (share_read (by decide) (by decide) rfl) <| .read (share_read (by decide) (by decide) rfl) <|
  .read (share_read (by decide) (by decide) rfl) <| .read (share_read (by decide) (by decide) rfl) <|
  .read (share_read (by decide) (by decide) rfl) <| .read (share_read (by decide) (by decide) rfl) <|
  .write (b := 1) (blk := shBlkH) (base := 0x9008) ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩ .nil

/-- `main`'s load of `h` sees the environment's 5. -/
theorem share_load : Mem.Load shMem1 .i64 (.blk 1 0) shMem1 (.int 5) := by
  have hb : Mem.getBytes (Mem.setBytes shBlkH 0 [.int 5]) 0 8 =
      [.int 5, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0] := by decide
  have he : Mem.ExposeFrags shMem1 [.int 5, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0] shMem1 := by
    repeat (first | exact .nil | refine .other (fun p i h => by cases h) ?_)
  have hd : Mem.Decode shMem1 .i64 [.int 5, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0] shMem1
      (.int 5) := by
    have := Mem.Decode.int (c := .i64) (ints := [5, 0, 0, 0, 0, 0, 0, 0]) (by decide) he rfl
    rwa [show Mem.ofBytes [5, 0, 0, 0, 0, 0, 0, 0] = 5 by decide] at this
  refine Mem.Load.mk (b := 1) (off := 0) (blk := Mem.setBytes shBlkH 0 [.int 5])
    (.blk rfl rfl (by decide) (by decide)) rfl ?_
  show Mem.Decode shMem1 .i64 (Mem.getBytes _ 0 8) shMem1 (.int 5)
  rw [hb]; exact hd

/-- Every block of `shMem1` is shared. -/
theorem shMem1_closed (roots : List Val) :
    ∀ b blk, Mem.Reachable shMem1 roots b → shMem1.blocks b = some blk → blk.shared = true := by
  intro b blk _ hb
  simp only [shMem1, Mem.update] at hb
  split at hb
  · cases hb; rfl
  · rcases shBlocks_cases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl

/-- **The source has the same trace, defined.** From the initial memory
`shMem`, the environment calls `main` with the accesses `shareAcc` (no
contract violation), and `main` returns 5, ending in a final state: the
behaviour `.term [callIn main [] shareAcc, retOut 5]`, neither UB nor
`envBad`. -/
theorem share_source_runs (fm : FloatModel) : ∃ t, Star (Spike.lts fm shareProg shareGenv) (.wait [] shMem)
    [.callIn "main" [] shareAcc, .retOut 5] t ∧ (Spike.lts fm shareProg shareGenv).final t := by
  have hnot : ∀ x k env stk', ([] : List Frame) ≠ .internal x k env :: stk' := fun _ _ _ _ h => by cases h
  have h := Star.step (L := Spike.lts fm shareProg shareGenv)
    (Step.callIn (f := "main") (args := []) (fn := shareMain) hnot rfl rfl rfl share_env_accesses) <|
    Star.step Step.seq <| Star.step (Step.addrOf rfl) <| Star.step Step.skipSeq <| Star.step Step.seq <|
    Star.step (Step.load rfl share_load) <| Star.step Step.skipSeq <|
    Star.step (Step.retTop rfl hnot (.int .nil)) <|
    Star.step (Step.retOut hnot (.int .nil) (.done (shMem1_closed _))) (.refl _)
  exact ⟨.wait [] (freeAll shMem1 Cont.stop.scopes), by simpa using h, trivial⟩

/-- **Every hypothesis of `spike_correct` holds for the sharing fixture**,
with this loaded image and the related source memory, so the compiled run
`share_runs` is one the source permits. -/
theorem share_spike_correct (fm : FloatModel) :
    Refines (X64.lts (fixImage shareF shareOut)) (.wait shareState []) (Spike.lts fm shareProg shareGenv)
      (.wait [] shMem) := by
  have hc : compile (ConstProp.transfProg fm shareProg) shareAddr = .ok shareOut := by
    rw [share_transf]; exact shareOut_ok
  have hsize : Kraken.Program.size shareOut.code ≤ 0x7000 := by decide +kernel
  have hs : shareLayout.start.toBitVec.toNat = 0x1000 := by decide
  exact EndToEnd.spike_correct (l := shareLayout) fm hc (fixImage shareF shareOut) rfl (fun _ => rfl)
    (fun _ => Iff.rfl) rfl ⟨(0x1000, 0x8000), List.mem_singleton_self _, by rw [hs]; decide, by rw [hs]; show 0x1000 + _ ≤ 0x8000; omega⟩
    (by simp only [fixImage, guardSize]; omega) rfl
    shareFlat rfl rfl rfl shareState share_loaded _ (fun _ => rfl) _ _ _ (share_initRel fm)

/-! ### Short and empty initializers

An initializer shorter than its global is padded with zero bytes (C11
6.7.9p10), so the data image maps the whole object. -/

/-- `y` at `0x9000`, `z` at `0x9008`. -/
def shortAddr : String → Option Nat := fun g => if g = "y" then some 0x9000 else if g = "z" then some 0x9008 else none

/-- `long y = 42; long z;`, with `y`'s initializer the single byte 42 and
`z`'s empty. -/
def shortVars : List Global :=
  [{ name := "y", size := 8, init := [.int 42] }, { name := "z", size := 8, init := [] }]

/-- `long main(void) { long *p = &y; long a = *p; long *q = &z; long b = *q;
return a + b; }`. -/
def shortMain : Func :=
  { params := [], exported := true,
    body := .seq (.addrOf "p" "y") (.seq (.load "a" .i64 (.var "p"))
      (.seq (.addrOf "q" "z") (.seq (.load "b" .i64 (.var "q"))
        (.ret (.binop .add (.var "a") (.var "b")))))) }

def shortProg : Prog := { funcs := [("main", shortMain)], globals := shortVars }

def shortF : Prog := fixProg shortProg

def shortSegs : List (Nat × List (BitVec 8)) := (dataImage shortAddr shortVars).getD []

/-- **The data image pads short initializers**: `y`'s eight bytes are 42
and seven zeros, `z`'s are eight zeros. -/
theorem shortSegs_eq : dataImage shortAddr shortVars = some shortSegs ∧
    shortSegs = [(0x9000, [42, 0, 0, 0, 0, 0, 0, 0]), (0x9008, [0, 0, 0, 0, 0, 0, 0, 0])] := by
  decide +kernel

def shortState : MachineState := ⟨{ dmem := loadImage shortSegs (stackMem 0x11000 0xF000) }, 0⟩

def shortStart : AM := { fixStart with mem := loadF shortSegs (stackF 0x11000 0xF000) }

theorem shortStart_rel (prog : Program) [WellFormedLayout prog] : ARel prog shortStart (.wait shortState []) :=
  ⟨shortState.data, ⟨rfl, byte_loadImage _ _ _ (by rw [shortSegs_eq.2]; decide) (byte_stackMem_eq (by decide)),
    rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩, ⟨shortState.pc, rfl⟩⟩

theorem byte_shortState : byte shortState.data.dmem = fun x =>
    if 0x9008 ≤ x ∧ x < 0x9008 + 8 then [0, 0, 0, 0, 0, 0, 0, 0][x - 0x9008]?
    else if 0x9000 ≤ x ∧ x < 0x9000 + 8 then [42, 0, 0, 0, 0, 0, 0, 0][x - 0x9000]?
    else stackF 0x11000 0xF000 x := by
  have h := byte_loadImage shortSegs (stackMem 0x11000 0xF000) _ (by rw [shortSegs_eq.2]; decide)
    (byte_stackMem_eq (by decide))
  rw [shortSegs_eq.2] at h
  exact h

theorem short_compiles : (compile shortF shortAddr).toBool = true := by decide +kernel

def shortOut : Output :=
  match compile shortF shortAddr with
  | .ok o => o
  | .error _ => ⟨[], [], fun _ => 0⟩

theorem shortOut_ok : compile shortF shortAddr = .ok shortOut := by
  have h := short_compiles
  unfold shortOut
  revert h
  cases compile shortF shortAddr with
  | ok o => intro _; rfl
  | error e => intro h; cases h

instance shortLayout : WellFormedLayout shortOut.code where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

/-- The loader assumption holds of `shortState`. -/
theorem short_loaded : Loaded (fixImage shortF shortOut) shortState := by
  have hb := byte_shortState
  refine ⟨fun r hr a h1 h2 => ?_, by decide, by simp only [fixImage]; exact List.pairwise_singleton _ _,
    fun a h1 h2 => ?_, fun a h1 h2 => ?_, by decide, ?_, by decide, by decide, fix_boundary shortOut_ok (by decide) (by decide +kernel),
    fix_extent (by decide) (by decide +kernel), labels_of_compile shortOut_ok rfl,
    ⟨by decide, by decide, fun a h => ?_⟩,
    (fun _ h => by cases h), ⟨rfl, rfl⟩⟩
  all_goals try simp only [fixImage] at *
  all_goals try (simp only [List.mem_singleton] at hr; subst hr; simp only at h1 h2)
  all_goals rw [hb]; simp only [stackF]
  · rw [ite_f (by omega), ite_f (by omega), ite_f (by omega)]
  · rw [ite_f (by omega), ite_f (by omega), ite_f (by omega)]
  · rw [ite_f (by omega), ite_f (by omega), ite_t (by omega)]; rfl
  · rw [ite_f (by omega), ite_f (by omega), ite_f (by omega)]
  · rw [ite_f (by omega), ite_f (by omega), ite_f (by omega)]

theorem short_good : Good (fixImage shortF shortOut) shortOut.code :=
  fix_good shortOut_ok (by decide) (by decide +kernel)

/-- **Short and empty initializers are zero-padded.** `main` reads the
8-byte `y`, initialised with the single byte 42, as 42, and the 8-byte
`z`, with an empty initializer, as 0, and returns their sum. -/
theorem short_runs : ∃ t, Star (X64.lts (fixImage shortF shortOut))
    (.wait shortState []) [.callIn "main" [] [], .retOut 42] t ∧
      (X64.lts (fixImage shortF shortOut)).final t :=
  arun_sound short_good (fixBnd_ok shortF _) 28 (sc := [callMain]) (by decide +kernel) (shortStart_rel _)

/-! ### An internal call that resumes its caller -/

/-- `long main(long a) { long l = a + 3; long r = g(a, 7); return r + l; }`,
exported. `l` is live across the call. -/
def icallMain : Func :=
  { params := ["a"], exported := true,
    body := .seq (.assign "l" (.binop .add (.var "a") (.const 3)))
      (.seq (.call "r" "g" [.var "a", .const 7]) (.ret (.binop .add (.var "r") (.var "l")))) }

/-- `long g(long x, long y) { return x * 10 + y; }`, not exported. -/
def icallG : Func :=
  { params := ["x", "y"], exported := false,
    body := .ret (.binop .add (.binop .mul (.var "x") (.const 10)) (.var "y")) }

def icallProg : Prog := { funcs := [("main", icallMain), ("g", icallG)], globals := [] }

def icallF : Prog := fixProg icallProg

/-- Constant propagation leaves the call and its arguments in place: the
run below goes through a compiled internal call. -/
theorem icall_unfolded : icallF.funcs.map (fun p => p.2.body) = [icallMain.body, icallG.body] := by
  decide +kernel

theorem icall_compiles : (compile icallF (fun _ => none)).toBool = true := by decide +kernel

instance icallLayout : WellFormedLayout (fixOut icallF).code where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

theorem icall_good : Good (fixImage icallF (fixOut icallF)) (fixOut icallF).code :=
  fix_good (fixOut_ok icall_compiles) (by decide) (by decide +kernel)

/-- **A non-exported callee returns to its caller.** The environment calls
`main` with `a = 5`; `main` computes `l = 8`, calls the internal `g(5, 7)`,
which returns `5 * 10 + 7 = 57` to `main`, and `main` returns `57 + 8 = 65`.
The trace has no external event: the call and the return of `g` stay inside
the unit, and the caller resumes with its arguments passed in order and its
local intact. -/
theorem icall_runs : ∃ t, Star (X64.lts (fixImage icallF (fixOut icallF)))
    (.wait tinyState []) [.callIn "main" [5] [], .retOut 65] t ∧
      (X64.lts (fixImage icallF (fixOut icallF))).final t :=
  fix_runs icall_good (n := 56) (sc := [.call "main" [5] 0x1FFF8]) (by decide +kernel)

end VerifiedCC.Spike.CodegenProof
