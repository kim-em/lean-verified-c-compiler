/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCCSpec.C.Closed
import VerifiedCC.C.SemTests
import VerifiedCC.C.SemTestsFloat
import VerifiedCC.C.SemTestsR1
import VerifiedCC.C.SemTestsFltCompound
import VerifiedCC.C.SemTestsCompLit
import VerifiedCC.C.SemTestsVolatile
import VerifiedCC.C.SemTestsCallInMem
import VerifiedCC.C.SemTestsBitfields
import VerifiedCC.C.SemTestsVarargs
import VerifiedCC.C.SemTestsEnumConv
import VerifiedCC.C.SemTestsCompLitBF
import LeanCFrontend.Float.Complex
import LeanCFrontend.Frontend
import Lean.Elab.Tactic

/-!
# Semantics tests of the complex types (`float _Complex`, `double _Complex`)

One test, or a positive and a negative one, per rule of
`docs/C-SEMANTICS.md`, *Complex types*, on concrete bit patterns, like
`SemTestsFloat.lean`.

GCC's multiplication and division (`cmul`, `cdiv`) are computations whose
floating operations may each give any result the C view permits
(`FComp.Results`). `FComp.runX86` runs one with the x86 result of every
operation (`X86Float.C.BinOp.eval`, which the C view permits:
`runX86_results`), so a concrete product or quotient is a permitted
result once `runX86` computes it. `runX86` is checked against the
frontend's interpreter (`LeanCFrontend.Float.Complex`, the agreed profile
entry, validated against GCC 13 and 15) on the operands of the
frontend's `tests/interp/progs/complex_muldiv.c`: every combination of
special parts, the ends of the range, and pseudo-random operands from
the program's generator (`differential`, run in the interpreter when the
file is elaborated); and against GCC's own bits on a corpus of operands
that `tests/complex-gcc/profile.c` draws (`gcc_corpus`).

The last section runs the pinned frontend on C source and checks the
shapes the rules above take (`frontend_mixed`, `frontend_ops`,
`frontend_parts`, `frontend_convs`, `frontend_static`), and what it
refuses (`frontend_refused`).
-/

namespace VerifiedCC.C.SemTestsComplex

variable {Pu : LeanCFrontend.Ast.Program}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C IEEEFloat
open VerifiedCC.C.SemTests (blk0 mem1 fixTy fxArr)

/-- No operand of a redex whose operands are all evaluated has a
pending store (`Red.pendLift`, docs/C-SEMANTICS.md, *Deferred stores and
early reads*). -/
theorem pend_kid_false {kids : List RExpr} {i : Nat} {st : PendStore} {k : RExpr}
    (hk : ∀ x ∈ kids, x.done.isSome) (hi : kids[i]? = some (.pend st k)) : False := by
  simpa [RExpr.done] using hk _ (List.mem_of_getElem? hi)

abbrev T : Target := Target.x86_64_linux

/-! ### Running a computation with the x86 results -/

/-- The computation with the x86 result of every operation. -/
def _root_.VerifiedCC.C.FComp.runX86 {α : Type} : FComp α → α
  | .ret a => a
  | .bin f o a b k => (k (X86Float.C.BinOp.eval f.format o a b)).runX86
  | .widen a k => (k (X86Float.C.convertEval .binary32 .binary64 a)).runX86
  | .narrow a k => (k (X86Float.C.convertEval .binary64 .binary32 a)).runX86

theorem fmt_wf : ∀ f : FFmt, f.format.WF
  | .f32 => Format.binary32_wf
  | .f64 => Format.binary64_wf

/-- **The x86 run is a result the semantics permits.** -/
theorem runX86_results {α : Type} : ∀ c : FComp α, c.Results c.runX86
  | .ret _ => rfl
  | .bin f o a b k => ⟨_, X86Float.C.BinOp.eval_permitted (fmt_wf f) o a b, runX86_results (k _)⟩
  | .widen a k => ⟨_, X86Float.C.convertEval_permitted .binary32 .binary64 Format.binary64_wf (by decide) a, runX86_results (k _)⟩
  | .narrow a k => ⟨_, X86Float.C.convertEval_permitted .binary64 .binary32 Format.binary32_wf (by decide) a, runX86_results (k _)⟩

/-! ### The x86 run against the frontend's interpreter -/

section Differential

open Lean Elab Tactic
open LeanCFrontend.Float.Complex (mul divFloat divDouble)

/-- Whether a part of the x86 run is the interpreter's: the same bit
pattern, or both NaNs (the C view leaves a NaN result's sign and payload
open). -/
def same (f : FFmt) (x : f.Bits) (y : FloatBits) : Bool :=
  match f, y with
  | .f32, .binary32 b => if x.isNaN then IEEEFloat.Bits.isNaN (f := Format.binary32) b else x == b
  | .f64, .binary64 b => if x.isNaN then IEEEFloat.Bits.isNaN (f := Format.binary64) b else x == b
  | _, _ => false

def fb : (f : FFmt) → f.Bits → FloatBits
  | .f32, x => .binary32 x
  | .f64, x => .binary64 x

/-- One product or quotient: the x86 run of the semantics' computation
against the interpreter's result, as a mismatch message. -/
def check (tag : String) (f : FFmt) (c : FComp (f.Bits × f.Bits)) (r : FloatBits × FloatBits) :
    Option String :=
  let (x, y) := c.runX86
  if same f x r.1 && same f y r.2 then none
  else some s!"{tag}: semantics {repr (fb f x)} {repr (fb f y)}, interpreter {repr r.1} {repr r.2}"

def bits32 : FloatBits → FFmt.f32.Bits
  | .binary32 b => b
  | _ => 0

def bits64 : FloatBits → FFmt.f64.Bits
  | .binary64 b => b
  | _ => 0

/-- The checks of `(a + bi)·(c + di)`, `(a + bi)/(c + di)` and, when
`real`, `a/(c + di)`, in format `f`. -/
def checks (tag : String) (f : FFmt) (a b c d : FloatBits) (real : Bool) : List String :=
  match f with
  | .f32 =>
    let (a', b', c', d') := (bits32 a, bits32 b, bits32 c, bits32 d)
    [check s!"{tag} f*" .f32 (cmul .f32 a' b' c' d') (mul false a b c d),
     check s!"{tag} f/" .f32 (cdiv .f32 a' b' c' d') (divFloat false a b c d)] ++
    (if real then [check s!"{tag} fr/" .f32 (cdiv .f32 a' FFmt.f32.zero c' d')
      (divFloat false a (.binary32 0) c d)] else [])
    |>.filterMap id
  | .f64 =>
    let (a', b', c', d') := (bits64 a, bits64 b, bits64 c, bits64 d)
    [check s!"{tag} *" .f64 (cmul .f64 a' b' c' d') (mul false a b c d),
     check s!"{tag} /" .f64 (cdiv .f64 a' b' c' d') (divDouble false a b c d)] ++
    (if real then [check s!"{tag} r/" .f64 (cdiv .f64 a' FFmt.f64.zero c' d')
      (divDouble false a (.binary64 0) c d)] else [])
    |>.filterMap id

/-- `0, -0, 1, -1, ∞, -∞, NaN, 3` (`special` of `complex_muldiv.c`). -/
def special64 : List FloatBits :=
  [0, 0x8000000000000000, 0x3FF0000000000000, 0xBFF0000000000000, 0x7FF0000000000000,
   0xFFF0000000000000, 0x7FF8000000000000, 0x4008000000000000].map .binary64

def special32 : List FloatBits :=
  [0, 0x80000000, 0x3F800000, 0xBF800000, 0x7F800000, 0xFF800000, 0x7FC00000,
   0x40400000].map .binary32

/-- Every combination of special parts (all of them, not the program's
third). -/
def specialChecks : List String := Id.run do
  let mut out := []
  for f in [FFmt.f32, FFmt.f64] do
    let sp := if f matches .f32 then special32 else special64
    for a in sp do for b in sp do for c in sp do for d in sp do
      out := out ++ checks s!"{repr a} {repr b} {repr c} {repr d}" f a b c d true
  return out

def dmul (x y : FloatBits) : FloatBits := FloatBits.mul false x y
def ddiv (x y : FloatBits) : FloatBits := FloatBits.div false x y
def tof (x : FloatBits) : FloatBits := FloatBits.convert false .binary32 x

/-- `DBL_MAX, -DBL_MAX, DBL_MAX/3, DBL_MIN, 2^-1074, -2^-1060, 2^-60,
2^600, 1, 1.5·2^-1023` (`edge` of `complex_muldiv.c`). -/
def edge : Array FloatBits :=
  let m : FloatBits := .binary64 0x7FEFFFFFFFFFFFFF
  #[m, .binary64 0xFFEFFFFFFFFFFFFF, ddiv m (.binary64 0x4008000000000000),
    .binary64 0x0010000000000000, .binary64 1, .binary64 0x8000000000004000,
    .binary64 0x3C30000000000000, .binary64 0x6570000000000000,
    .binary64 0x3FF0000000000000, .binary64 0x000C000000000000]

/-- The program's checks at the ends of the range. -/
def edgeChecks : List String := Id.run do
  let mut out := []
  for i in [0:10] do
    for j in [0:10] do
      out := out ++ checks s!"edge {i} {j}" .f64 edge[i]! edge[j]! edge[j]! edge[(i + j) % 10]! false
      -- `(float)(edge[i]·2^-900) + 1i` over `FLT_MAX + (float)edge[j] i`
      let a := tof (dmul edge[i]! (.binary64 0x07B0000000000000))
      out := out ++ (checks s!"edgef {i} {j}" .f32 a (.binary32 0x3F800000)
        (.binary32 0x7F7FFFFF) (tof edge[j]!) false).filter (·.startsWith s!"edgef {i} {j} f/")
  return out

/-- The program's generator (xorshift64, then a ratio of small integers,
sometimes scaled by `2^1000`, `2^-1040` or `2^-500`). -/
def next (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

def pick (s : UInt64) : FloatBits × UInt64 :=
  let s1 := next s
  let s2 := next s1
  let s3 := next s2
  let n := FloatBits.ofInt .binary64 ((s1 % 2000001).toNat - 1000000 : Int)
  let v := ddiv n (FloatBits.ofInt .binary64 ((s2 % 1000).toNat + 1))
  let v := match (s3 % 8).toNat with
    | 0 => dmul v (.binary64 0x7E70000000000000)
    | 1 => dmul v (.binary64 0x0000000400000000)
    | 2 => dmul v (.binary64 0x20B0000000000000)
    | _ => v
  (v, s3)

def randChecks : List String := Id.run do
  let mut out := []
  let mut s : UInt64 := 88172645463325252
  for i in [0:300] do
    let mut v := #[]
    for _ in [0:8] do
      let (x, s') := pick s
      v := v.push x
      s := s'
    out := out ++ checks s!"rand {i}" .f64 v[0]! v[1]! v[2]! v[3]! false
    out := out ++ checks s!"rand {i}" .f32 (tof v[4]!) (tof v[5]!) (tof v[6]!) (tof v[7]!) false
  return out

def expectNone (l : List String) : TacticM Unit :=
  unless l.isEmpty do throwError m!"{l.length} mismatches: {l.take 5}"

/-- **The x86 run of `cmul` and `cdiv` is the interpreter's**, on every
combination of special parts in both formats (including a real dividend),
at the ends of the range, and on 300 pseudo-random operands of each
format. None of these operands reaches the boundaries where the
interpreter, following lean-c-frontend's profile entry, is not GCC
(`gcc_boundaries`). -/
theorem differential : True := by
  run_tac do
    expectNone specialChecks
    expectNone edgeChecks
    expectNone randChecks
  trivial

/-! The compiler's products and quotients on 48 quadruples of each
format, drawn by `tests/complex-gcc/profile.c` as its random run draws
them (special values, random bit patterns, random powers of two; the
binary32 operands narrowed, scaled or raw): the output of `profile.c
--corpus` built by the host's GCC (`gcc14-gcc`, GCC 14.2.1 20250110,
package gcc14-14.2.1-7.amzn2023.0.3, target x86_64-linux, the flags
of `run.sh`, `-O0 -ffp-contract=off -static-libgcc`) — recorded as provenance only: a
host-compiler cross-check, not lvcc's reference compiler, the pinned
GCC 11 of decision 43 — which `run.sh` checks is this block. A NaN result is recorded as the default quiet NaN, as the
NaN choice rule leaves its sign and payload open (`same` counts every
NaN as one value), so any compiler the profile describes gives this
block. Each entry is `(a, b, c, d, re (p·q), im (p·q), re (p/q),
im (p/q))` for `p = a + bi`, `q = c + di`. -/

-- BEGIN GCC CORPUS
def gccCorpus64 : List (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) := [
  (0x8010000000000000, 0x4BA0000000000000, 0x71DD0913271687B2, 0x61B97BCD4B21C371, 0xED697BCD4B21C371, 0x7D8D0913271687B2, 0x098EF3FC2A47A46B, 0x19B1A234C5DB7DFE),
  (0x1FBA72B020C49BA6, 0x1330000000000000, 0xBE1EDEFCFABD75DA, 0x7B59BAF2B613ED82, 0xCE99BAF2B613ED82, 0x5B25441CD328CA51, 0x0000000000000000, 0x8000000000000000),
  (0xAF29109CC782D2B7, 0x6F59333333333333, 0x7FF8000000000000, 0x5E90000000000000, 0xFFF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0x7FF8000000000000),
  (0x7FDFFFFFFFFFFFFF, 0x60BE51EB851EB852, 0xCA9D54BD4E78980E, 0xF0F1333333333333, 0x7FF8000000000000, 0xFFF0000000000000, 0xAFBC346404C34641, 0x4EDDC47711DC4771),
  (0x45A0000000000000, 0x7FDFFFFFFFFFFFFF, 0x79780D4E5B2B3B2A, 0x8010000000000000, 0x7F280D4E5B2B3B2A, 0x7FF0000000000000, 0x0C15498801283539, 0x4655498801283538),
  (0xF046C8B439581062, 0x7FC92593C865B4C2, 0x37F0000000000000, 0x827789374BC6A7F0, 0xE846C8B439581062, 0x77C92593C865B4C2, 0xFFF0000000000000, 0x7FF0000000000000),
  (0x0EC6680CABB95F09, 0x0E80000000000000, 0x55C0000000000000, 0xF6FD2F1A9FBE76C8, 0x458D2F1A9FBE76C8, 0xC5D46F46F2A0DDD7, 0x8000000000000000, 0x0000000000000000),
  (0x3CB0000000000000, 0x0000000000000001, 0xF2D7AE147AE147AE, 0x6FA0000000000000, 0xEF97AE147AE147AE, 0x6C60000000000000, 0x89C59F22983759F2, 0x868D37E98F6D64CB),
  (0xF31D333333333333, 0x1AA0000000000000, 0x8000000000000000, 0x3FF0000000000000, 0x9AA0000000000000, 0xF31D333333333333, 0x1AA0000000000000, 0x731D333333333333),
  (0x6A01074DE3FA4927, 0x298564256E5E6B1D, 0x5E80000000000000, 0xBFF0000000000000, 0x7FF0000000000000, 0xEA01074DE3FA4927, 0x4B71074DE3FA4927, 0x2CE1074DE3FA4927),
  (0x5200000000000000, 0xBAEAD0E560418938, 0x4008000000000000, 0x0F10000000000000, 0x5218000000000000, 0xBB041CAC083126EA, 0x51E5555555555555, 0xBAD1E098EAD65B7B),
  (0xEA295863C3F93CD5, 0x0010000000000000, 0x7050000000000000, 0xDC21E506A8288B49, 0xFFF0000000000000, 0x7FF0000000000000, 0xB9C95863C3F93CD5, 0xA59C58B59FA36A7D),
  (0x3330000000000000, 0x4008000000000000, 0x3F832675D87260A1, 0x0350000000000000, 0x32C32675D87260A1, 0x3F9CB9B0C4AB90F2, 0x339ABC6818BA7BE1, 0x40740D4E128BDCE9),
  (0x4CEB26E978D4FDF4, 0x034126E978D4FDF4, 0xD79BE353F7CED916, 0xA20DE1288F9E2416, 0xE497A9B845564B66, 0xAF095A4F999A88DC, 0xB53F27CD79C204FF, 0x000042C2BBEAEDD1),
  (0xFFF0000000000000, 0x0000000000000000, 0x640CF1A9FBE76C8C, 0x7FF8000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0x7FF8000000000000, 0x7FF8000000000000),
  (0xC1FB89C6995148C7, 0x6D749FBE76C8B439, 0x3370000000000000, 0x7FDFFFFFFFFFFFFF, 0xFFF0000000000000, 0xFFF0000000000000, 0x2D849FBE76C8B43A, 0x020B89C6995148C8),
  (0x8010000000000000, 0x3930000000000000, 0x0350000000000000, 0xA8A43FA8C475C04F, 0x21E43FA8C475C04F, 0x0000000000000000, 0xD079491DE99D0960, 0x2B23FAE5CD9B3137),
  (0x4E0E28F5C28F5C29, 0x1C50000000000000, 0x887251EB851EB852, 0xBFF0000000000000, 0x1C50000000000000, 0xCE0E28F5C28F5C29, 0x9C50000000000000, 0x4E0E28F5C28F5C29),
  (0xFFEFFFFFFFFFFFFF, 0x0010000000000000, 0xFBE84DD2F1A9FBE8, 0x94B76DEBF8169729, 0x7FF0000000000000, 0x54B76DEBF8169728, 0x43F511058FC1FAF1, 0x8000000000000000),
  (0x498167CCD723CF80, 0x5450000000000000, 0x7713966E88FE6B6B, 0x7C14D29D73F31667, 0x7FF8000000000000, 0x7FF0000000000000, 0x182896AA0C6CAEFF, 0x1327214C7D99F143),
  (0x6E36742B312BF809, 0xDAB76B89B2074AE2, 0x19A0000000000000, 0x501645A1CAC08312, 0x6AE04CE4F4BD6545, 0x7E5F41736B5BECB8, 0xCA90D323A79E4018, 0xDE10216E7A210EE1),
  (0x1EFA7337FCCADBB9, 0x1C736C8B43958106, 0x4330000000000000, 0x0010000000000000, 0x223A7337FCCADBB9, 0x1FB36C8B43958106, 0x1BBA7337FCCADBB9, 0x19336C8B43958106),
  (0xA081BD1840DC8046, 0x55409FBE76C8B439, 0x3FE0000000000000, 0x2A40000000000000, 0xBF909FBE76C8B439, 0x55309FBE76C8B439, 0x3FB09FBE76C8B439, 0x55509FBE76C8B439),
  (0x4AED2F1A9FBE76C8, 0x7B174E0ABE2A9579, 0x7090000000000000, 0x0350000000000000, 0x7B8D2F1A9FBE76C8, 0x7FF0000000000000, 0x1A4D2F1A9FBE76C8, 0x4A774E0ABE2A9579),
  (0x3243ACA5AA4FDFDB, 0x8010000000000000, 0x1D8D405596F52AC9, 0x3FE0000000000000, 0x0FE1FC040D1513B3, 0x3233ACA5AA4FDFDB, 0x1001FC040D1513B3, 0xB253ACA5AA4FDFDB),
  (0x6DB0000000000000, 0x4EAF0E5604189374, 0xCF3A8B4395810625, 0xAF7E7EF9DB22D0E6, 0xFCFA8B4395810625, 0xDDF9C4B5AFAF8594, 0xDE6349EA16877BE9, 0xBF62B6DC63D48696),
  (0x7FEFFFFFFFFFFFFF, 0x2DFF5C28F5C28F5C, 0x3CB0000000000000, 0x7FDFFFFFFFFFFFFF, 0x7CAFFFFFFFFFFFFF, 0x7FF0000000000000, 0x0000000000000001, 0xC000000000000000),
  (0x0350000000000000, 0x0000000000000080, 0x41EF70A3D70A3D70, 0xBEB7785119E46A6C, 0x054F70A3D70A3D70, 0x8217785119E469EE, 0x015048F4ED1C029B, 0x0000000000185042),
  (0x6900000000000000, 0xE076F585871D5722, 0xFFF0000000000000, 0x40A10A3D70A3D70A, 0xFFF0000000000000, 0x7FF0000000000000, 0x8000000000000000, 0x0000000000000000),
  (0x5690000000000000, 0x0010000000000000, 0x7320000000000000, 0x7F39DD31D98AC3C7, 0x7FF0000000000000, 0x7FF0000000000000, 0x0B287DFE6C80BE7C, 0x9743CBBB11501E9B),
  (0x7FDFFFFFFFFFFFFF, 0x84036DF182B7A35A, 0x0008000000000000, 0xCD55A5407D5A0DB7, 0x3FEFFFFFFFFFFFFF, 0xFFF0000000000000, 0x25217C0A7BB78A50, 0x7277A76367A223C8),
  (0x0000000000000000, 0xCA121CDFB6A3CEE0, 0xB6C271B99132F85F, 0x3AD0000000000000, 0x44F21CDFB6A3CEE0, 0x40E4E139ABAC3C34, 0xCF321CDFB6A3CEE0, 0x4B24E139ABAC3C34),
  (0x3822C5C32132F45F, 0x0370000000000000, 0x008F9830F85A246F, 0x5A80000000000000, 0x9E00000000000000, 0x52B2C5C32132F45F, 0x0000000000000000, 0x9D92C5C32132F45F),
  (0x4008000000000000, 0x7FF8000000000000, 0xE3BF78D4FDF3B646, 0x6530000000000000, 0x7FF8000000000000, 0x7FF8000000000000, 0x7FF8000000000000, 0x7FF8000000000000),
  (0x0010000000000000, 0x2330000000000000, 0x3E70000000000000, 0x7250000000000000, 0xD590000000000000, 0x3270000000000000, 0x0000000000000000, 0x8000000000000000),
  (0x8DA1768D2C29DC5A, 0x7E8D4FDF3B645A1C, 0x65E0000000000000, 0x4330000000000000, 0xFFF0000000000000, 0x7FF0000000000000, 0x35ED4FDF3B645A1C, 0x589D4FDF3B645A1C),
  (0x03570650ACA38CDC, 0xCA9B2A07D52DFD7C, 0x8D269BA5E353F7CF, 0xB6B370A3D70A3D71, 0xC1608092D6A06B46, 0x17D33105CA32072F, 0x53D65B7B628D1844, 0x2A4A003292D92F2F),
  (0xBFF6596F2FD0FAB2, 0x1540000000000000, 0x1A9A51EB851EB852, 0xE73B7B2913896D15, 0x3C8B7B2913896D15, 0x6743317A43F3A925, 0x8000000000000000, 0x98AA063FB7B63170),
  (0x6840000000000000, 0x35F0000000000000, 0x3CB0000000000000, 0x5A384DD2F1A9FBE8, 0x6500000000000000, 0x7FF0000000000000, 0x306BBCC0B5309DD3, 0xCDF511058FC1FAF1),
  (0x2290000000000000, 0x5890000000000000, 0x7FEFFFFFFFFFFFFF, 0x4330000000000000, 0x628FFFFFFFFFFFFF, 0x7FF0000000000000, 0x0000000000000000, 0x1890000000000001),
  (0x3B50000000000000, 0x3510000000000000, 0x80EC0DC7F90BCE8D, 0x3CB0000000000000, 0xB1D0000000000000, 0x3810000000000000, 0x3850000000000000, 0xBE90000000000000),
  (0x8000000000000030, 0xA1A4AC083126E979, 0x11352B020C49BA5E, 0x1E86C49BA5E353F8, 0x003D6A8FC0D2C387, 0x8000000000000000, 0xC30D0DDA387D3626, 0xB5BB032A0DA91FA3),
  (0x0010000000000000, 0x83BCE5604189374C, 0xB0E64DD2F1A9FBE8, 0x66BFF3B645A1CAC0, 0x2A8CDA47A9E2BCF9, 0x26DFF3B645A1CAC0, 0x8000000000000000, 0x8000000000000000),
  (0x186BDB22D0E56042, 0x12A9722676E0929D, 0x7C9FFFFFFFFFFFFF, 0xDAAD6047E91868ED, 0x551BDB22D0E56041, 0x4F59722676E0929C, 0x0000000000000000, 0x0000000000000000),
  (0x77A29BA5E353F7CF, 0xA6F7AF722DD0C91E, 0x7FEFFFFFFFFFFFFF, 0x54BA000000000000, 0x7FF0000000000000, 0x7FF0000000000000, 0x37A29BA5E353F7D0, 0x8C6E3CED916872B3),
  (0x7C9FFFFFFFFFFFFF, 0x5720C083126E978D, 0x392DAE147AE147AE, 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF0000000000000, 0x0000000000000000, 0x8000000000000000),
  (0x6E23825BC9ABA6DC, 0xAC9475A482A9135C, 0x52F472B020C49BA6, 0x61D0000000000000, 0x7FF0000000000000, 0x7FF0000000000000, 0x3D68EECA4BF99439, 0xCC43825BC9ABA6DC),
  (0x2537DC9C87CDD1EB, 0x3FE0000000000000, 0x128F4BCE243E2CE1, 0x0000000000000001, 0x0000000000000000, 0x127F4BCE243E2CE1, 0x5780BA51CBEEEDE1, 0x6D405C1FAFA61BBB)]
def gccCorpus32 : List (UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32) := [
  (0x80000000, 0x7F800000, 0xDE4F1C43, 0x1ECBDE6A, 0xFF800000, 0xFF800000, 0x7F800000, 0xFF800000),
  (0x00000000, 0x00000000, 0xB0F6F7E8, 0x2C4C697B, 0x80000000, 0x00000000, 0x00000000, 0x80000000),
  (0x80000000, 0x7F800000, 0x7FC00000, 0x7F800000, 0xFF800000, 0x7FC00000, 0x7FC00000, 0x7FC00000),
  (0x1A9FAE42, 0x7F800000, 0xFF800000, 0x6C8CDB4D, 0xFF800000, 0xFF800000, 0x7FC00000, 0x7FC00000),
  (0xE4398BCA, 0x7F800000, 0x7F800000, 0x80000000, 0x7FC00000, 0x7F800000, 0x7FC00000, 0x7FC00000),
  (0x83CE8648, 0x0A990B56, 0x55095499, 0xD87056F0, 0x238FAE93, 0x2025B710, 0x80000000, 0x00000000),
  (0x00000000, 0x78581C00, 0x9DD91D60, 0xFF800000, 0x7F800000, 0x7FC00000, 0x80000000, 0x00000000),
  (0x15000000, 0x00000000, 0xFF800000, 0x7F800000, 0xFF800000, 0x7F800000, 0x80000000, 0x80000000),
  (0xFF800000, 0x8085E876, 0x80000000, 0x00000000, 0x7FC00000, 0x7FC00000, 0x7F800000, 0x7F800000),
  (0x44883A6F, 0xB49BE6CA, 0x7F800000, 0xAED9A934, 0x7F800000, 0xFF800000, 0x00000000, 0x80000000),
  (0x00000000, 0x9756872B, 0x40400000, 0x00000000, 0x00000000, 0x9820E560, 0x00000000, 0x968F04C7),
  (0xF5961453, 0x00000000, 0x7F800000, 0x80000000, 0xFF800000, 0x7FC00000, 0x80000000, 0x00000000),
  (0x00000000, 0x40400000, 0x3C1933AF, 0x00000000, 0x00000000, 0x3CE5CD86, 0x00000000, 0x43A06A70),
  (0x00000000, 0x00000000, 0xFF800000, 0x80000000, 0x7FC00000, 0x7FC00000, 0x80000000, 0x00000000),
  (0xFF800000, 0x00000000, 0x7F800000, 0x7FC00000, 0xFF800000, 0x7FC00000, 0x7FC00000, 0x7FC00000),
  (0x80000000, 0x7F800000, 0x00000000, 0x0E9B5A1C, 0xFF800000, 0x7FC00000, 0x7F800000, 0x7FC00000),
  (0x80000000, 0xF2272F05, 0x00000000, 0x80000000, 0x80000000, 0x00000000, 0x7FC00000, 0xFF800000),
  (0x00F147AE, 0x00000000, 0x80000000, 0xD56A74D1, 0x00000000, 0x96DCF99F, 0x80000000, 0x00000000),
  (0xFF800000, 0x00000000, 0x09323009, 0x80000000, 0xFF800000, 0x7FC00000, 0xFF800000, 0x7FC00000),
  (0x4607B9F6, 0x7F800000, 0x7F800000, 0x7F800000, 0x7FC00000, 0x7F800000, 0x7FC00000, 0x7FC00000),
  (0x3033A15A, 0xFF800000, 0x00000000, 0x7F800000, 0x7F800000, 0x7FC00000, 0x7FC00000, 0x7FC00000),
  (0xF863E467, 0x00000000, 0x59800000, 0x00000000, 0xFF800000, 0x00000000, 0xDE63E467, 0x00000000),
  (0xE48B25E3, 0xE4C33F3E, 0x7E7643AD, 0x00000000, 0xFF800000, 0xFF800000, 0xA590A623, 0xA5CAF73F),
  (0x00000000, 0x7F800000, 0xAD8C40D7, 0x00000000, 0x7FC00000, 0xFF800000, 0x7FC00000, 0xFF800000),
  (0x00000000, 0x80000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x7FC00000, 0x7FC00000),
  (0x7F800000, 0x7F800000, 0x57C1BEE9, 0x28173B9B, 0x7FC00000, 0x7F800000, 0x7F800000, 0x7FC00000),
  (0x7F800000, 0x00000000, 0x039C63D1, 0x7F800000, 0x7FC00000, 0x7F800000, 0x7FC00000, 0x7FC00000),
  (0x00000000, 0x00000000, 0x4F7B851F, 0x80000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000),
  (0x7F800000, 0xFF800000, 0x15743D8B, 0x71FC1A9E, 0x7F800000, 0x7FC00000, 0x7FC00000, 0xFF800000),
  (0x00000000, 0x00000000, 0x7F800000, 0x7F800000, 0x7FC00000, 0x7FC00000, 0x00000000, 0x00000000),
  (0x7F800000, 0x80000000, 0x00000000, 0xCEAD2A04, 0x7FC00000, 0xFF800000, 0x7FC00000, 0x7F800000),
  (0x127FDFEA, 0xFF800000, 0x23431851, 0x00000000, 0x7FC00000, 0xFF800000, 0x7FC00000, 0xFF800000),
  (0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x7FC00000, 0x7FC00000),
  (0x00000000, 0x7FC00000, 0xFF800000, 0x2A000000, 0x7FC00000, 0x7FC00000, 0x7FC00000, 0x7FC00000),
  (0x00000000, 0x00000000, 0x33800000, 0x72800000, 0x00000000, 0x00000000, 0x00000000, 0x00000000),
  (0x80000000, 0x7F800000, 0x7F800000, 0x71479D03, 0x7FC00000, 0x7F800000, 0x7FC00000, 0x7FC00000),
  (0x00000000, 0xFF800000, 0x80000000, 0x80000000, 0x7FC00000, 0x7FC00000, 0x7FC00000, 0x7F800000),
  (0x80000000, 0x00000000, 0x58C4F9C0, 0xB8DBD949, 0x00000000, 0x00000000, 0x80000000, 0x00000000),
  (0x7F800000, 0x00000000, 0x25800000, 0x71C26E98, 0x7F800000, 0x7F800000, 0x7F800000, 0xFF800000),
  (0x00000000, 0x7F800000, 0x7F800000, 0xD5EAF877, 0x7FC00000, 0x7F800000, 0x7FC00000, 0x7FC00000),
  (0xFCEDD66E, 0x00000000, 0x80000000, 0x24000000, 0x00000000, 0xE16DD66E, 0x00000000, 0x7F800000),
  (0x80000000, 0x80000000, 0x00000000, 0x00000000, 0x00000000, 0x80000000, 0x7FC00000, 0x7FC00000),
  (0x28CD1FD9, 0x80000000, 0x80000000, 0xD973E083, 0x80000000, 0xC2C36920, 0x00000000, 0x0ED7522F),
  (0x00000000, 0x66661D8A, 0x7F800000, 0x80000000, 0x7FC00000, 0x7F800000, 0x00000000, 0x00000000),
  (0x7F800000, 0x80000000, 0x7F800000, 0x00000000, 0x7F800000, 0x7FC00000, 0x7FC00000, 0x7FC00000),
  (0x326D1B34, 0x7F800000, 0x096D70A4, 0x7F800000, 0xFF800000, 0x7F800000, 0x7FC00000, 0x7FC00000),
  (0xA39AB9F6, 0x80000000, 0x7F800000, 0x7F800000, 0xFF800000, 0xFF800000, 0x80000000, 0x00000000),
  (0x1A5919E2, 0x3F000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x7F800000, 0x7F800000)]
-- END GCC CORPUS

def corpusChecks : List String :=
  let c64 := gccCorpus64.flatMap fun (a, b, c, d, mx, my, dx, dy) =>
    let (a, b, c, d) := (a.toBitVec, b.toBitVec, c.toBitVec, d.toBitVec)
    [check s!"gcc {repr a} {repr b} {repr c} {repr d} *" .f64 (cmul .f64 a b c d)
        (.binary64 mx.toBitVec, .binary64 my.toBitVec),
     check s!"gcc {repr a} {repr b} {repr c} {repr d} /" .f64 (cdiv .f64 a b c d)
        (.binary64 dx.toBitVec, .binary64 dy.toBitVec)]
  let c32 := gccCorpus32.flatMap fun (a, b, c, d, mx, my, dx, dy) =>
    let (a, b, c, d) := (a.toBitVec, b.toBitVec, c.toBitVec, d.toBitVec)
    [check s!"gcc {repr a} {repr b} {repr c} {repr d} f*" .f32 (cmul .f32 a b c d)
        (.binary32 mx.toBitVec, .binary32 my.toBitVec),
     check s!"gcc {repr a} {repr b} {repr c} {repr d} f/" .f32 (cdiv .f32 a b c d)
        (.binary32 dx.toBitVec, .binary32 dy.toBitVec)]
  (c64 ++ c32).filterMap id

/-- **The x86 run of `cmul` and `cdiv` is GCC's** on the corpus above,
every NaN counting as one value (`same`), as `profile.c` compares: the
compiler's own bits checked against the semantics' computation directly,
not through the interpreter or the C restatement of the profile. -/
theorem gcc_corpus : True := by
  run_tac expectNone corpusChecks
  trivial

end Differential

/-! ### Bit patterns -/

def z64 : BitVec 64 := 0
def nz64 : BitVec 64 := 0x8000000000000000
def one64 : BitVec 64 := 0x3FF0000000000000
def two64 : BitVec 64 := 0x4000000000000000
def three64 : BitVec 64 := 0x4008000000000000
def four64 : BitVec 64 := 0x4010000000000000
def six64 : BitVec 64 := 0x4018000000000000
def negOne64 : BitVec 64 := 0xBFF0000000000000
def negTwo64 : BitVec 64 := 0xC000000000000000
def inf64 : BitVec 64 := 0x7FF0000000000000
def qnan64 : BitVec 64 := 0x7FF8000000000000
def negQnan64 : BitVec 64 := 0xFFF8000000000000
def twoPt5 : BitVec 64 := 0x4004000000000000
def seven64 : BitVec 64 := 0x401C000000000000
def threeE9 : BitVec 64 := 0x41E65A0BC0000000  -- 3e9
def tenth64 : BitVec 64 := 0x3FB999999999999A  -- 0.1
def tenth32 : BitVec 32 := 0x3DCCCCCD          -- 0.1f
def one32 : BitVec 32 := 0x3F800000
def two32 : BitVec 32 := 0x40000000
def nz32 : BitVec 32 := 0x80000000

/-! ### Types (C11 6.2.5p11–p13) -/

/-- `float _Complex` is 8 bytes aligned to 4, `double _Complex` 16 aligned
to 8, each with its chunk of two parts; `long double _Complex` has no
values (no size, alignment or chunk here). -/
theorem layout :
    sizeOf T #[] (.complex .float) = some 8 ∧ alignOf T #[] (.complex .float) = some 4 ∧
      sizeOf T #[] (.complex .double) = some 16 ∧ alignOf T #[] (.complex .double) = some 8 ∧
      chunkOf T #[] (.complex .float) = some (.cplx .f32) ∧ chunkOf T #[] (.complex .double) = some (.cplx .f64) ∧
      (Chunk.cplx .f32).size = 8 ∧ (Chunk.cplx .f64).size = 16 ∧
      sizeOf T #[] (.complex .longDouble) = none ∧ chunkOf T #[] (.complex .longDouble) = none := by
  decide

/-- Where `long double` has the format of a `double`
(`x86_64_linux_ldbl64`), `long double _Complex` still has no values:
no part format, no chunk, no scalar size. -/
theorem layout_ldbl64 :
    cplxFmt LeanCFrontend.Target.x86_64_linux_ldbl64 .longDouble = none ∧
      chunkOf LeanCFrontend.Target.x86_64_linux_ldbl64 #[] (.complex .longDouble) = none ∧
      scalarSize LeanCFrontend.Target.x86_64_linux_ldbl64 #[] (.complex .longDouble) = none ∧
      cplxFmt LeanCFrontend.Target.x86_64_linux_ldbl64 .double = some .f64 := by
  decide

/-- Two complex types are compatible only when their real types are
(6.2.7): `float _Complex` is not `double _Complex`. -/
theorem compat :
    tyCompat (.complex .double) (.complex .double) = true ∧
      tyCompat (.complex .float) (.complex .double) = false ∧
      tyCompat (.complex .double) (.float .double) = false := by
  decide

/-! ### Representation (6.2.5p13, 6.2.6.1) -/

/-- A `double _Complex` is stored as its two parts' little-endian bit
patterns, the real part first. -/
theorem encode_parts :
    Mem.encode (.cplx .f64) (.c64 one64 two64) =
      some (([0, 0, 0, 0, 0, 0, 0xF0, 0x3F, 0, 0, 0, 0, 0, 0, 0, 0x40] : List (BitVec 8)).map .int) ∧
      Mem.encode (.cplx .f32) (.c32 one32 nz32) =
        some (([0, 0, 0x80, 0x3F, 0, 0, 0, 0x80] : List (BitVec 8)).map .int) ∧
      Mem.encode (.cplx .f32) (.c64 one64 two64) = none := by
  decide

/-- A load decodes the bytes as the two parts, real first, through the
decoding rule (`Decode.cplx`): the bytes of `1 + 2i` read back as it. -/
theorem decode_parts (m m' : Mem) (v : Val)
    (h : Mem.Decode m (.cplx .f64) (([0, 0, 0, 0, 0, 0, 0xF0, 0x3F, 0, 0, 0, 0, 0, 0, 0, 0x40] :
      List (BitVec 8)).map .int) m' v) :
    v = .c64 one64 two64 := by
  have e : ∀ m'' : Mem, Mem.intBytes m'' (([0, 0, 0, 0, 0, 0, 0xF0, 0x3F, 0, 0, 0, 0, 0, 0, 0, 0x40] :
      List (BitVec 8)).map .int) = some [0, 0, 0, 0, 0, 0, 0xF0, 0x3F, 0, 0, 0, 0, 0, 0, 0, 0x40] :=
    fun _ => rfl
  cases h with
  | cplx _ hi => rw [e] at hi; cases hi; decide
  | indet _ _ _ hi => rw [e] at hi; cases hi

/-- And a `float _Complex`'s bytes read back as its parts, NaN bits
included. -/
theorem decode_float_parts :
    cplxOfBytes .f32 [0x01, 0, 0xC0, 0xFF, 0, 0, 0x80, 0x3F] = .c32 0xFFC00001 one32 := by
  decide

/-! ### Values -/

/-- `__real__` and `__imag__` of a value are its parts; a value of
another type has none. -/
theorem parts :
    cplxRe (.c64 one64 two64) = some (.f64 one64) ∧ cplxIm (.c64 one64 two64) = some (.f64 two64) ∧
      cplxRe (.c32 one32 two32) = some (.f32 one32) ∧ cplxIm (.c32 one32 two32) = some (.f32 two32) ∧
      cplxIm (.f64 one64) = none := by
  decide

/-- `__builtin_complex` pairs two values of one format, real first; two
formats have no pair. -/
theorem ofParts :
    cplxOfParts (.f64 one64) (.f64 two64) = some (.c64 one64 two64) ∧
      cplxOfParts (.f32 one32) (.f32 two32) = some (.c32 one32 two32) ∧
      cplxOfParts (.f32 one32) (.f64 two64) = none := by
  decide

/-- A complex constant's parts are the frontend's patterns in the part
format; patterns of another format have no value. -/
theorem constant :
    cplxConst .f64 (.binary64 one64) (.binary64 two64) = some (.c64 one64 two64) ∧
      cplxConst .f32 (.binary32 one32) (.binary32 two32) = some (.c32 one32 two32) ∧
      cplxConst .f64 (.binary32 one32) (.binary32 two32) = none := by
  decide

/-- Unary minus negates both parts, each a sign flip: `-(0 + 0i)` is `-0
- 0i` (G.5.1 is silent; GCC flips both signs), and a NaN part keeps its
payload. -/
theorem neg :
    cplxNeg (.c64 z64 z64) = some (.c64 nz64 nz64) ∧
      cplxNeg (.c64 one64 qnan64) = some (.c64 negOne64 negQnan64) ∧
      cplxNeg (.c32 one32 0) = some (.c32 0xBF800000 nz32) := by
  decide +kernel

/-- A complex value is true when either part is nonzero (6.3.1.2): `0 +
1i` and `NaN + 0i` are true, `-0 - 0i` is false. -/
theorem truth_values (m : Mem) :
    truth m (.c64 z64 one64) = some true ∧ truth m (.c64 qnan64 z64) = some true ∧
      truth m (.c64 nz64 nz64) = some false ∧ truth m (.c32 0 one32) = some true ∧
      truth m (.c32 nz32 0) = some false := by
  simp only [truth]; decide +kernel

/-- Equality is of both parts (6.5.9p4): `-0 + 0i == 0 - 0i`, `1 +
2i != 1 + 1i`, and a NaN part is unequal to itself. -/
theorem eq_values :
    cplxEq .f64 (.c64 nz64 z64) (.c64 z64 nz64) = some true ∧
      cplxEq .f64 (.c64 one64 two64) (.c64 one64 one64) = some false ∧
      cplxEq .f64 (.c64 one64 two64) (.c64 two64 two64) = some false ∧
      cplxEq .f64 (.c64 one64 qnan64) (.c64 one64 qnan64) = some false ∧
      cplxEq .f32 (.c32 one32 two32) (.c32 one32 two32) = some true ∧
      cplxEq .f32 (.c64 one64 two64) (.c64 one64 two64) = none := by
  decide +kernel

/-! ### Conversions (C11 6.3.1.6, 6.3.1.7) -/

/-- An integer converts to a complex type as to the real type, with an
imaginary part of `+0` (6.3.1.7p1): `3` to `double _Complex` is `3 + 0i`,
`1u` to `float _Complex` `1 + 0i`. -/
theorem int_to_cplx (m : Mem) :
    Conv T Pu m .usualArith (.int .int) (.complex .double) (.int 3) m (.c64 three64 z64) ∧
      Conv T Pu m .cast (.int .uint) (.complex .float) (.int 1) m (.c32 one32 0) :=
  ⟨.intToCplx (.inl rfl) rfl (by decide) rfl rfl rfl (by decide +kernel),
   .intToCplx (.inr (.inr rfl)) rfl (by decide) rfl rfl rfl (by decide +kernel)⟩

/-- An integer of more than 64 bits converts as to the real type
(6.3.1.7p1, `wideIntToFlt`), with an imaginary part of `+0`:
`(double _Complex)(__int128)2^100` is `2^100 + 0i`, and `(float
_Complex)UINT128_MAX` is `+inf + 0i` (rounded to nearest, F.3, as GCC's
`__floatuntisf`). -/
theorem wide_to_cplx (m : Mem) :
    Conv T Pu m .cast (.int .int128) (.complex .double) (.int (2 ^ 100)) m (.c64 0x4630000000000000 z64) ∧
      Conv T Pu m .assign (.int .uint128) (.complex .float) (.int (2 ^ 128 - 1)) m
        (.c32 SemTestsFloat.inf32 0) :=
  ⟨.wideToCplx (re := .f64 0x4630000000000000) (.inr (.inr rfl)) rfl (by decide) rfl rfl (by decide +kernel) rfl,
   .wideToCplx (re := .f32 SemTestsFloat.inf32) (.inr (.inl rfl)) rfl (by decide) rfl rfl (by decide +kernel) rfl⟩

/-- ... by `wideToCplx`, not by the 64-bit conversion (`intToCplx`):
`(double _Complex)(__int128)2^64` is never `0 + 0i` (its low 64 bits). -/
theorem int128_toCplx_not_low64 (m m' : Mem) :
    ¬ Conv T Pu m .cast (.int .int128) (.complex .double) (.int (2 ^ 64)) m' (.c64 0 0) := by
  intro h
  cases h with
  | intToCplx _ hs hw => cases hs; exact absurd hw (by decide)
  | wideToCplx _ hs _ hd hf hre hr =>
    cases hs; cases hd
    have e : cplxFmt T .double = some .f64 := rfl
    rw [e] at hf; cases hf; subst hre
    exact absurd hr (by decide +kernel)
  | _ => first | contradiction | (rename_i hi; exact (pend_kid_false (by simp [RExpr.done]) hi).elim) | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- A complex value converts to an integer of more than 64 bits by its
real part (6.3.1.7p2, 6.3.1.4p1): `(unsigned __int128)(0x1p127 + 1i)` is
`2^127`, and `(__int128)(1e300 + 0i)` is out of range, so it has no
conversion: undefined. -/
theorem cplx_to_wide (m m' : Mem) (r : Val) :
    Conv T Pu m .cast (.complex .double) (.int .uint128) (.c64 0x47E0000000000000 one64) m (.int (2 ^ 127)) ∧
      ¬ Conv T Pu m .cast (.complex .double) (.int .int128) (.c64 SemTestsFloat.e300 z64) m' r := by
  refine ⟨.cplxToWide (.inr rfl) rfl rfl rfl (by decide) rfl (by decide +kernel), fun h => ?_⟩
  cases h with
  | cplxToInt _ _ _ hd _ hw => cases hd; exact absurd hw (by decide)
  | cplxToWide _ hs hf hd _ hr hi =>
    cases hs; cases hd
    have e : cplxFmt T .double = some .f64 := rfl
    rw [e] at hf; cases hf
    simp only [cplxRe, Option.some.injEq] at hr; subst hr
    rw [show fltToInt T .int128 .f64 (.f64 SemTestsFloat.e300) = none by decide +kernel] at hi; cases hi
  | _ => first | contradiction | (rename_i hi; exact (pend_kid_false (by simp [RExpr.done]) hi).elim) | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- Both directions are in the slice, as for the real floating types. -/
theorem wide_cplx_inSlice :
    ConvInSlice T #[] .usualArith (.int .int128) (.complex .float) ∧
      ConvInSlice T #[] .assign (.complex .double) (.int .uint128) := by
  simp [ConvInSlice, CplxConvInSlice, IsCplx, cplxFmt, IsFlt, IsInt64, IsWideInt, CastSame, fltFmt, intKindIn, IsBoolEnum] <;> decide

/-- A real floating value converts with an imaginary part of `+0`:
`(double _Complex)1.0f` is `1 + 0i`, and `-0.0` stays `-0 + 0i`. -/
theorem flt_to_cplx (m : Mem) :
    Conv T Pu m .usualArith (.float .float) (.complex .double) (.f32 one32) m (.c64 one64 z64) ∧
      Conv T Pu m .assign (.float .double) (.complex .double) (.f64 nz64) m (.c64 nz64 z64) :=
  ⟨.fltToCplx (.inl rfl) rfl rfl rfl rfl (.f32f64 (by decide +kernel)) rfl,
   .fltToCplx (.inr (.inl rfl)) rfl rfl rfl rfl (.f64f64 (by simp only [IEEEFloat.C.ConvertPermitted, IEEEFloat.C.ConvertPermittedBy, ↓reduceDIte]; rfl)) rfl⟩

/-- Between the complex types each part converts (6.3.1.6): `(float
_Complex)(0.1 + 1i)` is `0.1f + 1i`, the real part rounded. -/
theorem cplx_to_cplx (m : Mem) :
    Conv T Pu m .cast (.complex .double) (.complex .float) (.c64 tenth64 one64) m (.c32 tenth32 one32) :=
  .cplxToCplx (.inr (.inr rfl)) rfl rfl rfl rfl rfl rfl (.f64f32 (by decide +kernel))
    (.f64f32 (by decide +kernel)) rfl

/-- To a real type the imaginary part is discarded (6.3.1.7p2):
`(double)(1 + 2i)` is `1`, `(int)(2.5 + 7i)` is `2`. -/
theorem cplx_to_real (m : Mem) :
    Conv T Pu m .cast (.complex .double) (.float .double) (.c64 one64 two64) m (.f64 one64) ∧
      Conv T Pu m .assign (.complex .double) (.int .int) (.c64 twoPt5 seven64) m (.int 2) :=
  ⟨.cplxToFlt (.inr rfl) rfl rfl rfl rfl rfl (.f64f64 (by simp only [IEEEFloat.C.ConvertPermitted, IEEEFloat.C.ConvertPermittedBy, ↓reduceDIte]; rfl)),
   .cplxToInt (.inl rfl) rfl rfl rfl (by decide) (by decide) rfl (by decide +kernel)⟩

/-- `(int)(3e9 + 0i)` has no conversion: the real part is out of range,
undefined (6.3.1.4p1). -/
theorem cplx_to_int_ub (m m' : Mem) (v : Val) :
    ¬ Conv T Pu m .cast (.complex .double) (.int .int) (.c64 threeE9 z64) m' v := by
  intro h
  cases h with
  | cplxToInt _ hs hf hd _ _ hr hi =>
    cases hs; cases hd
    have e : cplxFmt T .double = some .f64 := rfl
    rw [e] at hf; cases hf
    simp only [cplxRe, Option.some.injEq] at hr; subst hr
    rw [show fltToInt T .int .f64 (.f64 threeE9) = none by decide +kernel] at hi; cases hi
  | cplxToWide _ _ _ hd hw => cases hd; exact absurd hw (by decide)
  | _ => first | contradiction | (rename_i hi; exact (pend_kid_false (by simp [RExpr.done]) hi).elim) | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- To `_Bool` a complex value is not truncated: `(_Bool)(0 + 1i)` is not
`0` by a conversion of the real part; it is `1` by `toBool` (6.3.1.2:
either part nonzero), the frontend's conversion for it. -/
theorem cplx_to_bool (m m' : Mem) :
    ¬ Conv T Pu m .cast (.complex .double) (.int .bool) (.c64 z64 one64) m' (.int 0) ∧
      Conv T Pu m .toBool (.complex .double) (.int .bool) (.c64 z64 one64) m (.int 1) := by
  refine ⟨fun h => ?_, .toBool (t := true) (by simp only [truth]; decide +kernel)⟩
  cases h with
  | cplxToInt _ _ _ hd hb => cases hd; exact hb rfl
  | cplxToWide _ _ _ hd hw => cases hd; exact absurd hw (by decide)
  | _ => first | contradiction | (rename_i hi; exact (pend_kid_false (by simp [RExpr.done]) hi).elim) | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- The usual arithmetic conversions keep the domain (6.3.1.8p1): they
never convert a complex operand to a real type. -/
theorem usualArith_keeps_domain (m m' : Mem) (v : Val) :
    ¬ Conv T Pu m .usualArith (.complex .double) (.float .double) (.c64 one64 z64) m' v := by
  intro h
  cases h with
  | cplxToFlt hk => rcases hk with h | h <;> cases h
  | _ => first | contradiction | (rename_i hi; exact (pend_kid_false (by simp [RExpr.done]) hi).elim) | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- The conversions of the slice: to a complex type from an integer, real
or complex type by the usual arithmetic conversions, assignment or a
cast; from one to a real or integer type by assignment or a cast; to
`_Bool` by `toBool`. A complex value is not promoted as a variadic
argument (6.5.2.2p6 promotes only `float`), and the frontend gives
`(_Bool)z` as `toBool`, not a cast. -/
theorem slice_convs :
    ConvInSlice T #[] .usualArith (.int .int) (.complex .float) ∧
      ConvInSlice T #[] .assign (.complex .float) (.float .double) ∧
      ConvInSlice T #[] .toBool (.complex .double) (.int .bool) ∧
      ¬ ConvInSlice T #[] .defaultArgPromotion (.complex .float) (.complex .double) ∧
      ¬ ConvInSlice T #[] .cast (.complex .double) (.int .bool) ∧
      ¬ ConvInSlice T #[] .usualArith (.complex .double) (.float .double) ∧
      ¬ ConvInSlice T #[] .cast (.complex .longDouble) (.complex .double) := by
  simp [ConvInSlice, CplxConvInSlice, IsCplx, cplxFmt, IsFlt, IsInt64, IsWideInt, CastSame, IsScalar, fltFmt, intKindIn, IsBoolEnum] <;> decide

/-! ### Evaluation -/

def cdTy : QualType := .mk (.complex .double) {} none
def cfTy : QualType := .mk (.complex .float) {} none
def dblTy : QualType := .mk (.float .double) {} none
def intQT : QualType := .mk (.int .int) {} none

theorem noConflict_nil : NoConflict [[], []] := by
  intro i j f g _ hi _ hc
  obtain ⟨x, hx, -⟩ := hc
  have : f = [] := by rcases i with _ | _ | i <;> simp at hi <;> exact hi
  subst this; cases hx

/-- A complex constant is the frontend's two patterns in the type's
format (`Red.complexConst`): `1 + 2i` as a `double _Complex`; binary32
patterns under `double _Complex` have no rule. -/
theorem complexConst_double (X : Ctx) (hX : X.L.target = T) (c : ValueCat) (l : SrcPos) (m m' : Mem)
    (r : RExpr) :
    Red X (.src (.mk (.complexConst (.binary64 one64) (.binary64 two64)) cdTy c l)) m (.val (.c64 one64 two64) []) m ∧
      ¬ Red X (.src (.mk (.complexConst (.binary32 one32) (.binary32 two32)) cdTy c l)) m r m' := by
  have e : cplxFmt X.L.target .double = some .f64 := by rw [hX]; rfl
  refine ⟨.complexConst rfl e (by decide), fun h => ?_⟩
  cases h with
  | complexConst hty hf hv =>
    cases hty
    rw [e] at hf; cases hf
    rw [show cplxConst .f64 (.binary32 one32) (.binary32 two32) = none from rfl] at hv; cases hv
  | unfold hk => simp [kidsOf] at hk
  | vmUnfold hk => cases hk

/-- The parts of a complex rvalue (`Red.complexPartVal`): `__imag__ (1 +
2i)` is `2`, `__real__` is `1`. -/
theorem complexPart_rvalue (X : Ctx) (e : Ast.Expr) (m : Mem) :
    Red X (.op (.complexPart true e) dblTy [.val (.c64 one64 two64) []]) m (.val (.f64 two64) []) m ∧
      Red X (.op (.complexPart false e) dblTy [.val (.c64 one64 two64) []]) m (.val (.f64 one64) []) m :=
  ⟨.complexPartVal rfl, .complexPartVal rfl⟩

def ex (n : ExprNode) (ty : QualType) : Ast.Expr := .mk n ty .lvalue default

def zLv : Ast.Expr := ex (.var (.local "z")) cdTy

/-- A block of `size` bytes, aligned to 8, of declared type `ty`. -/
def cObj (ty : DeclTy) (size : Nat) : Mem := mem1 (blk0 ty size 8 (.object true) .unit none false)

/-- `__imag__ z` of a `double _Complex` object is the object at offset 8
(C11 6.2.5p13: the second element; `Red.complexPartLoc`), `__real__ z`
the one at offset 0. -/
theorem complexPart_lvalue (X : Ctx) (hX : X.L.target = T) :
    Red X (.op (.complexPart true zLv) dblTy [.loc (.blk 0 0 .whole) []]) (cObj (fixTy cdTy) 16)
      (.loc (.blk 0 8 .whole) []) ((cObj (fixTy cdTy) 16).commitAdd (.blk 0 0 .whole) 16) ∧
      Red X (.op (.complexPart false zLv) dblTy [.loc (.blk 0 0 .whole) []]) (cObj (fixTy cdTy) 16)
        (.loc (.blk 0 0 .whole) []) ((cObj (fixTy cdTy) 16).commitAdd (.blk 0 0 .whole) 16) := by
  have e : cplxFmt X.L.target .double = some .f64 := by rw [hX]; rfl
  have hs : scalarSize X.L.target (X.L.enums X.act.unit) zLv.ty.ty = some 16 := by rw [hX]; rfl
  have ha : scalarAlign X.L.target (X.L.enums X.act.unit) zLv.ty.ty = some 8 := by rw [hX]; rfl
  have hal : (cObj (fixTy cdTy) 16).Aligned ((cObj (fixTy cdTy) 16).norm (.blk 0 0 .whole)) 8 := fun pl hc => by
    have h := (hc.1.1 0 _ rfl).1
    simp only [Mem.norm, Ptr.loc, Mem.locOf, Nat.add_zero]
    simpa [blk0] using h
  exact ⟨.complexPartLoc (f := .f64) rfl e hs (.blk (off := 0) rfl rfl rfl (by decide) (by decide) (by decide))
      ha (.inl hal) (.blk (k := 8) (off := 0) rfl rfl rfl (by decide) (by decide) (by decide)),
    .complexPartLoc (f := .f64) rfl e hs (.blk (off := 0) rfl rfl rfl (by decide) (by decide) (by decide))
      ha (.inl hal) (.blk (k := 0) (off := 0) rfl rfl rfl (by decide) (by decide) (by decide))⟩

def wLv : Ast.Expr := ex (.var (.local "w")) cfTy
def fltQT : QualType := .mk (.float .float) {} none

/-- `__imag__ w` of a `float _Complex` object is the object at offset 4,
the size of `float` (C11 6.2.5p13: the second element), not 8 as for
`double _Complex`; `__real__ w` is at offset 0. -/
theorem complexPart_lvalue_f32 (X : Ctx) (hX : X.L.target = T) :
    Red X (.op (.complexPart true wLv) fltQT [.loc (.blk 0 0 .whole) []]) (cObj (fixTy cfTy) 8)
      (.loc (.blk 0 4 .whole) []) ((cObj (fixTy cfTy) 8).commitAdd (.blk 0 0 .whole) 8) ∧
      Red X (.op (.complexPart false wLv) fltQT [.loc (.blk 0 0 .whole) []]) (cObj (fixTy cfTy) 8)
        (.loc (.blk 0 0 .whole) []) ((cObj (fixTy cfTy) 8).commitAdd (.blk 0 0 .whole) 8) := by
  have e : cplxFmt X.L.target .float = some .f32 := by rw [hX]; rfl
  have hs : scalarSize X.L.target (X.L.enums X.act.unit) wLv.ty.ty = some 8 := by rw [hX]; rfl
  have ha : scalarAlign X.L.target (X.L.enums X.act.unit) wLv.ty.ty = some 4 := by rw [hX]; rfl
  have hal : (cObj (fixTy cfTy) 8).Aligned ((cObj (fixTy cfTy) 8).norm (.blk 0 0 .whole)) 4 := fun pl hc => by
    have h := (hc.1.1 0 _ rfl).1
    simp only [Mem.norm, Ptr.loc, Mem.locOf, Nat.add_zero]
    simp [blk0] at h
    omega
  have hq : (cObj (fixTy cfTy) 8).PtrAdd ((cObj (fixTy cfTy) 8).norm (.blk 0 0 .whole)) 8 (.blk 0 8 .whole) :=
    .blk (off := 0) rfl rfl rfl (by decide) (by decide) (by decide)
  exact ⟨.complexPartLoc (f := .f32) rfl e hs hq ha (.inl hal)
      (.blk (k := 4) (off := 0) rfl rfl rfl (by decide) (by decide) (by decide)),
    .complexPartLoc (f := .f32) rfl e hs hq ha (.inl hal)
      (.blk (k := 0) (off := 0) rfl rfl rfl (by decide) (by decide) (by decide))⟩

/-- `&__real__ *p` with `p` at offset 4 of a 24-byte object aligned to 8
(a `double _Complex *` not aligned for its type) is undefined, though
the whole complex object would fit and no access follows. -/
theorem complexPart_misaligned_ub (X : Ctx) (hX : X.L.target = T) (r : RExpr) (m' : Mem) :
    ¬ Red X (.op (.complexPart false zLv) dblTy [.loc (.blk 0 4 .whole) []]) (cObj (fixTy (fxArr dblTy 3)) 24) r m' := by
  intro h
  cases h with
  | complexPartLoc _ _ _ _ hal ha =>
    rcases ha with ha | hm
    case inr => exact absurd hm (by decide)
    rw [hX] at hal
    have e : ∀ es, scalarAlign T es zLv.ty.ty = some 8 := fun _ => rfl
    rw [e _] at hal; cases hal
    have hc := SemTests.placement_one (blk0 (fixTy (fxArr dblTy 3)) 24 8 (.object true) .unit none false) 8 (by decide) (by decide)
      (by decide) (by simp [blk0])
    exact absurd (ha _ hc) (by simp [Mem.locOf, Mem.norm])
  | _ => first | contradiction | (rename_i hi; exact (pend_kid_false (by simp [RExpr.done]) hi).elim) | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- `struct __attribute__((packed)) { char c; double _Complex z; }`,
entry 0 of its table, and `s`'s declared type. -/
def pkComp : Composite :=
  { tag := none, isUnion := false, size := 17, align := 1, complete := true, hasFlexibleArray := false, packed := true,
    members := #[{ name := some "c", type := .mk (.int .char) {} none, offset := 0, align := 1 },
      { name := some "z", type := cdTy, offset := 1, align := 1 }] }
def pkTy : DeclTy :=
  .declared { target := .x86_64_linux, unit := 0, comps := #[pkComp], enums := #[], type := .mk (.composite 0) {} none }

/-- `s.z`, a `double _Complex` member at offset 1 of a GNU packed
structure (`struct __attribute__((packed)) { char c; double _Complex z;
} s`): `&__real__ s.z` is its address, at offset 1, though it is not
aligned for the complex type (GCC 14 returns it): a member operand is
not checked for alignment, as `Red.member` checks none. -/
theorem complexPart_packed_member (X : Ctx) (hX : X.L.target = T) :
    Red X (.op (.complexPart false (ex (.member (ex (.var (.local "s")) cdTy) 0 1) cdTy)) dblTy
        [.loc (.blk 0 1 .whole) []]) (cObj pkTy 17)
      (.loc (.blk 0 1 .whole) []) ((cObj pkTy 17).commitAdd (.blk 0 1 .whole) 16) := by
  have e : cplxFmt X.L.target .double = some .f64 := by rw [hX]; rfl
  have hs : scalarSize X.L.target (X.L.enums X.act.unit) cdTy.ty = some 16 := by rw [hX]; rfl
  have ha : scalarAlign X.L.target (X.L.enums X.act.unit) cdTy.ty = some 8 := by rw [hX]; rfl
  exact .complexPartLoc (f := .f64) rfl e hs (.blk (off := 1) rfl rfl rfl (by decide) (by decide) (by decide)) ha
    (.inr rfl) (.blk (k := 0) (off := 1) rfl rfl rfl (by decide) (by decide) (by decide))

/-- `(const double _Complex *)&s.z` of that packed member is defined
though the result is not aligned for `const double _Complex`: it only
adds a qualifier (C11 6.3.2.3p2; `Conv.ptrToPtr`, `addsQuals`). -/
theorem packed_qualcast_ok :
    Conv T Pu (cObj pkTy 17) .pointerToPointer (.pointer cdTy) (.pointer (.mk (.complex .double) { const := true } none))
      (.ptr (.blk 0 1 .whole)) (cObj pkTy 17) (.ptr (.blk 0 1 .whole)) :=
  .ptrToPtr rfl (.inr (.inl rfl))

/-- ... but `(const double _Complex *)((char *)&s + 1)` is undefined at
the conversion (C11 6.3.2.3p7: a different object type, not correctly
aligned). -/
theorem packed_charcast_ub (m' : Mem) (v : Val) :
    ¬ Conv T Pu (cObj pkTy 17) .pointerToPointer (.pointer SemTestsR1.charQT)
      (.pointer (.mk (.complex .double) { const := true } none)) (.ptr (.blk 0 1 .whole)) m' v := by
  intro h
  cases h with
  | ptrToPtr hq ha =>
    cases hq
    rcases ha with ha | ha | ha
    · cases ha
    · exact absurd ha (by decide)
    · have hc := SemTests.placement_one (blk0 pkTy 17 8 (.object true) .unit none false) 8 (by decide) (by decide)
        (by decide) (by simp [blk0])
      have e : ptrAlign T Pu (.mk (.complex .double) { const := true } none) = 8 := rfl
      rw [e] at ha
      exact absurd (ha _ hc) (by simp [Mem.locOf, Mem.norm])
  | _ => first | contradiction | simp_all

/-- `&__real__ ({ s.z; })`, the packed member of `complexPart_packed_member`
through an lvalue statement expression, is its address too, as GCC 14
gives it (`isMemberLv`). -/
theorem complexPart_packed_stmtExpr (X : Ctx) (hX : X.L.target = T) (loc : LeanCFrontend.SrcPos) :
    Red X (.op (.complexPart false (.mk (.stmtExpr #[] #[] (some (ex (.member (ex (.var (.local "s")) cdTy) 0 1) cdTy)))
        cdTy .lvalue loc)) dblTy [.loc (.blk 0 1 .whole) []]) (cObj pkTy 17)
      (.loc (.blk 0 1 .whole) []) ((cObj pkTy 17).commitAdd (.blk 0 1 .whole) 16) := by
  have e : cplxFmt X.L.target .double = some .f64 := by rw [hX]; rfl
  have hs : scalarSize X.L.target (X.L.enums X.act.unit) cdTy.ty = some 16 := by rw [hX]; rfl
  have ha : scalarAlign X.L.target (X.L.enums X.act.unit) cdTy.ty = some 8 := by rw [hX]; rfl
  exact .complexPartLoc (f := .f64) rfl e hs (.blk (off := 1) rfl rfl rfl (by decide) (by decide) (by decide)) ha
    (.inr rfl) (.blk (k := 0) (off := 1) rfl rfl rfl (by decide) (by decide) (by decide))

/-- `&__real__ *&s.z`, the packed member of `complexPart_packed_member`
through `*&`, is its address too, as GCC 14 gives it (`isMemberLv`; C11
6.5.3.2p4 and its footnote: `*&E` is `E`). -/
theorem complexPart_packed_derefAddr (X : Ctx) (hX : X.L.target = T) :
    Red X (.op (.complexPart false (ex (.deref (ex (.addrOf (ex (.member (ex (.var (.local "s")) cdTy) 0 1) cdTy))
        (.mk (.pointer cdTy) {} none)) false) cdTy)) dblTy [.loc (.blk 0 1 .whole) []]) (cObj pkTy 17)
      (.loc (.blk 0 1 .whole) []) ((cObj pkTy 17).commitAdd (.blk 0 1 .whole) 16) := by
  have e : cplxFmt X.L.target .double = some .f64 := by rw [hX]; rfl
  have hs : scalarSize X.L.target (X.L.enums X.act.unit) cdTy.ty = some 16 := by rw [hX]; rfl
  have ha : scalarAlign X.L.target (X.L.enums X.act.unit) cdTy.ty = some 8 := by rw [hX]; rfl
  exact .complexPartLoc (f := .f64) rfl e hs (.blk (off := 1) rfl rfl rfl (by decide) (by decide) (by decide)) ha
    (.inr rfl) (.blk (k := 0) (off := 1) rfl rfl rfl (by decide) (by decide) (by decide))

/-- `__real__ *p` with `p` pointing to an 8-byte object (too small for a
`double _Complex`) is undefined, though the real part would fit: `*p`
designates no complex object. -/
theorem complexPart_small_ub (X : Ctx) (hX : X.L.target = T) (r : RExpr) (m' : Mem) :
    ¬ Red X (.op (.complexPart false zLv) dblTy [.loc (.blk 0 0 .whole) []]) (cObj (fixTy cfTy) 8) r m' := by
  intro h
  cases h with
  | complexPartLoc _ _ hsz hp =>
    rw [hX] at hsz
    have e : ∀ es, scalarSize T es zLv.ty.ty = some 16 := fun _ => rfl
    rw [e _] at hsz; cases hsz
    cases hp with
    | blk hb _ _ _ _ h₂ =>
      simp only [cObj, mem1, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      simp [blk0] at h₂
  | _ => first | contradiction | (rename_i hi; exact (pend_kid_false (by simp [RExpr.done]) hi).elim) | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- `__builtin_complex(1.0, 2.0)` is `1 + 2i`, without arithmetic
(`Red.builtinComplex`). -/
theorem builtinComplex_pair (X : Ctx) (args : Array Ast.Expr) (nm : String) (m : Mem) :
    Red X (.op (.builtin .complex args nm false) cdTy [.val (.f64 one64) [], .val (.f64 qnan64) []]) m
      (.val (.c64 one64 qnan64) []) m :=
  .builtinComplex noConflict_nil rfl

/-- An unsequenced write and read of one object in its two operands are
undefined (6.5p2). -/
theorem builtinComplex_conflict_ub (X : Ctx) (args : Array Ast.Expr) (nm : String) (m : Mem) :
    ¬ ∃ r' m', Red X (.op (.builtin .complex args nm false) cdTy
      [.val (.f64 one64) [⟨true, 0, 0, 8, false, false, false, .plain⟩], .val (.f64 one64) [⟨false, 0, 0, 8, false, false, false, .plain⟩]]) m r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | builtinComplex hnc _ =>
    exact hnc 0 1 _ _ (by decide) rfl rfl (by unfold Conflict Touch.Same; decide)
  | _ => first | contradiction | (rename_i hi; exact (pend_kid_false (by simp [RExpr.done]) hi).elim) | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- The operands' accesses are settled when `__builtin_complex`
returns, as a call's arguments' are (`Footprint.settleCall`, as for the
other builtins): in `x += __real__ __builtin_complex(x = 3.0, 0.0)` the
argument's write of `x` comes back settled by the call (`byCall`), so
the compound assignment's read of `x` is after it. -/
theorem builtinComplex_args_settled (X : Ctx) (args : Array Ast.Expr) (nm : String) (m : Mem) :
    Red X (.op (.builtin .complex args nm false) cdTy
        [.val (.f64 three64) [⟨true, 0, 0, 8, false, false, false, .plain⟩], .val (.f64 z64) []]) m
      (.val (.c64 three64 z64) [⟨true, 0, 0, 8, true, true, false, .plain⟩]) m :=
  .builtinComplex (fun i j f g hij hi hj hc => by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp at hi hj hij <;> subst hi hj <;>
      simp [Conflict] at hc) rfl

/-- `__builtin_complex` is sequenced as the other builtins are (GCC
documents it as a built-in function; *Builtins*, `RExpr.isBuiltin`): in
`(x = 3.0, __builtin_complex(1.0, NaN))`, after the comma's first
operand, the constructor's value settles the write of `x` as a call's
return does (`PlugRet`, `byCall`), as `__builtin_popcount`'s does. -/
theorem builtinComplex_settles (L : Linked) (E : EnvSpec) (log : List Event) (args : Array Ast.Expr)
    (nm : String) (c : ExprCont) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) :
    Step L E log (.expr (.seqd (.comma (ex (.intConst 0) cdTy) (ex (.intConst 0) cdTy)) cdTy [⟨true, 0, 0, 8, true, false, false, .plain⟩]
        (.op (.builtin .complex args nm false) cdTy [.val (.f64 one64) [], .val (.f64 qnan64) []])) c k a stk m) none
      (.expr (.seqd (.comma (ex (.intConst 0) cdTy) (ex (.intConst 0) cdTy)) cdTy [⟨true, 0, 0, 8, true, true, false, .plain⟩]
        (.val (.c64 one64 qnan64) [])) c k a stk m) := by
  refine .exprStep ?_ (by simp only [PlugRed, RExpr.isBuiltin]; exact .seqd .here) (builtinComplex_pair _ _ _ _)
  rintro ⟨n', ty', kids', r', e', hp, hk⟩
  cases hp with
  | seqd hp => exact SemTestsR1.noExprConflict_vals _ _ _ (by simp) ⟨_, _, _, _, _, hp, hk⟩

/-! ### Arithmetic (C11 6.5.5, 6.5.6, G.5.1, G.5.2) -/

/-- `x op y` with every floating operation's x86 result (a result the
semantics permits, `cplxArith_run`). -/
def cplxArithRun (f : FFmt) (o : ArithOp) (x y : Val) : Option Val :=
  match COperand.of f x, COperand.of f y with
  | some ox, some oy => (cplxArithComp f o ox oy).map fun c => f.cplx c.runX86.1 c.runX86.2
  | _, _ => none

theorem cplxArith_run {f o x y r} (h : cplxArithRun f o x y = some r) : CplxArith f o x y r := by
  unfold cplxArithRun at h
  split at h
  · rename_i ox oy hx hy
    cases hc : cplxArithComp f o ox oy with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.map_some, Option.some.injEq] at h
      exact ⟨ox, oy, c, _, hx, hy, hc, runX86_results c, h.symm⟩
  · simp at h

/-- `(1 + 2i) + (3 + 4i)` is `4 + 6i` through the expression rule
(`Red.carith`). -/
theorem carith_add (X : Ctx) (hX : X.L.target = T) (a b : Ast.Expr) (m : Mem) :
    Red X (.op (.arith .add .complexDouble a b false) cdTy [.val (.c64 one64 two64) [], .val (.c64 three64 four64) []]) m
      (.val (.c64 four64 six64) []) m := by
  have e : cplxArithOf X.L.target .complexDouble = some .f64 := by rw [hX]; rfl
  exact .carith e noConflict_nil (fun h => nomatch h) (cplxArith_run (by decide +kernel))

/-- Where no operand is a signalling NaN, no `fmin`/`fmax` tie arises and
the reference result is not a NaN, the C view permits exactly the
reference result. -/
theorem permitted_det {o : IEEEFloat.C.BinOp} {a b r : Bits FFmt.f64.format}
    (hs : (IEEEFloat.Bits.isSNaN (f := Format.binary64) a ||
      IEEEFloat.Bits.isSNaN (f := Format.binary64) b) = false)
    (hz : o.zeroTie (f := Format.binary64) a b = false)
    (hx : IEEEFloat.Bits.isNaN (f := Format.binary64) (IEEEFloat.C.BinOp.ref Format.binary64 o a b) = false) :
    IEEEFloat.C.BinOp.Permitted (f := Format.binary64) o a b r ↔ r = IEEEFloat.C.BinOp.ref Format.binary64 o a b := by
  simp only [IEEEFloat.C.BinOp.Permitted, IEEEFloat.C.BinOp.PermittedBy, hs, hz,
    Bool.false_eq_true, ↓reduceIte, IEEEFloat.C.QuietRel, hx, forall_const]
  constructor
  · exact fun h => h.1
  · intro h; exact ⟨h, fun h' => absurd h' (by simp)⟩

/-- ... and nothing else: the sum's parts are each one correctly rounded
addition, not chosen. -/
theorem carith_add_only (X : Ctx) (hX : X.L.target = T) (a b : Ast.Expr) (m m' : Mem) (r : RExpr)
    (h : Red X (.op (.arith .add .complexDouble a b false) cdTy
      [.val (.c64 one64 two64) [], .val (.c64 three64 four64) []]) m r m') :
    r = .val (.c64 four64 six64) [] := by
  have h₁ : IEEEFloat.C.BinOp.ref .binary64 .add one64 three64 = four64 := BitVec.eq_of_toNat_eq (by decide +kernel)
  have h₂ : IEEEFloat.C.BinOp.ref .binary64 .add two64 four64 = six64 := BitVec.eq_of_toNat_eq (by decide +kernel)
  cases h with
  | carith hk _ _ ha =>
    rw [hX] at hk
    have e : cplxArithOf T .complexDouble = some .f64 := rfl
    rw [e] at hk; cases hk
    obtain ⟨ox, oy, c, p, hx, hy, hc, hr, rfl⟩ := ha
    simp only [COperand.of, FFmt.partsOf, Option.some.injEq] at hx hy; subst hx; subst hy
    simp only [cplxArithComp, Option.some.injEq] at hc; subst hc
    obtain ⟨x, hpx, y, hpy, rfl⟩ := hr
    have ex := (permitted_det (o := .add) (a := one64) (b := three64) (by decide +kernel) (by decide)
      (by rw [h₁]; decide +kernel)).1 hpx
    have ey := (permitted_det (o := .add) (a := two64) (b := four64) (by decide +kernel) (by decide)
      (by rw [h₂]; decide +kernel)).1 hpy
    rw [h₁] at ex; rw [h₂] at ey
    subst ex; subst ey; rfl
  | _ => first | contradiction | (rename_i hi; exact (pend_kid_false (by simp [RExpr.done]) hi).elim) | simp_all [cplxArithOf, cmpCplxOf, fltFmt, arithFltOf, arithIntOf]

/-- The kind is the format: a `float _Complex` sum of `double _Complex`
values has no step. -/
theorem carith_mismatch (X : Ctx) (hX : X.L.target = T) (a b : Ast.Expr) (m m' : Mem) (r : RExpr) :
    ¬ Red X (.op (.arith .add .complexFloat a b false) cfTy
      [.val (.c64 one64 two64) [], .val (.c64 three64 four64) []]) m r m' := by
  intro h
  cases h with
  | carith hk _ _ ha =>
    rw [hX] at hk
    have e : cplxArithOf T .complexFloat = some .f32 := rfl
    rw [e] at hk; cases hk
    obtain ⟨ox, oy, c, p, hx, _⟩ := ha
    simp [COperand.of, FFmt.partsOf, FFmt.bitsOf] at hx
  | _ => first | contradiction | (rename_i hi; exact (pend_kid_false (by simp [RExpr.done]) hi).elim) | simp_all [cplxArithOf, cmpCplxOf, fltFmt, arithFltOf, arithIntOf]

/-- An unsequenced write and read of one object in the operands of a
complex `*` are undefined (6.5p2). -/
theorem carith_conflict_ub (X : Ctx) (a b : Ast.Expr) (m : Mem) :
    ¬ ∃ r' m', Red X (.op (.arith .mul .complexDouble a b false) cdTy
      [.val (.c64 one64 one64) [⟨true, 0, 0, 16, false, false, false, .whole⟩], .val (.c64 one64 one64) [⟨false, 0, 0, 16, false, false, false, .whole⟩]]) m r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | carith _ hnc _ _ =>
    exact hnc 0 1 _ _ (by decide) rfl rfl (by unfold Conflict Touch.Same; decide)
  | _ => first | contradiction | (rename_i hi; exact (pend_kid_false (by simp [RExpr.done]) hi).elim) | simp_all [cplxArithOf, cmpCplxOf, fltFmt, arithFltOf, arithIntOf]

/-- A real operand takes part as a real value, not as a complex value
with a zero imaginary part (G.5.1, G.5.2; lean-c-frontend `docs/AST.md`,
*Complex arithmetic*): `1.0 + (2 - 0i)` keeps the imaginary part `-0`,
where `(1 + 0i) + (2 - 0i)` has `+0`; `1.0 - (2 + 0i)` has `-0`
(`-b`); `(2 + 0i) - 1.0` keeps `+0`; `x * z` and `z / x` are part by
part; `x / z` is `(x + 0i) / z`. -/
theorem mixed_table :
    cplxArithRun .f64 .add (.f64 one64) (.c64 two64 nz64) = some (.c64 three64 nz64) ∧
      cplxArithRun .f64 .add (.c64 one64 z64) (.c64 two64 nz64) = some (.c64 three64 z64) ∧
      cplxArithRun .f64 .add (.c64 two64 nz64) (.f64 one64) = some (.c64 three64 nz64) ∧
      cplxArithRun .f64 .sub (.f64 one64) (.c64 two64 z64) = some (.c64 negOne64 nz64) ∧
      cplxArithRun .f64 .sub (.c64 two64 z64) (.f64 one64) = some (.c64 one64 z64) ∧
      cplxArithRun .f64 .mul (.f64 two64) (.c64 one64 three64) = some (.c64 two64 six64) ∧
      cplxArithRun .f64 .mul (.c64 one64 three64) (.f64 two64) = some (.c64 two64 six64) ∧
      cplxArithRun .f64 .div (.c64 two64 six64) (.f64 two64) = some (.c64 one64 three64) ∧
      cplxArithRun .f64 .div (.f64 one64) (.c64 z64 z64) = some (.c64 inf64 negQnan64) ∧
      cplxArithRun .f64 .add (.f64 one64) (.f64 two64) = none ∧
      cplxArithRun .f64 .rem (.c64 one64 z64) (.c64 one64 z64) = none := by
  decide +kernel

/-- A signalling NaN with a payload, and its negation. -/
def snan64 : BitVec 64 := 0x7FF0000000000123
def negSnan64 : BitVec 64 := 0xFFF0000000000123

/-- Two complex operands subtract part by part: `(4 + 6i) - (1 + 2i)` is
`3 + 4i`. The imaginary part of `z + x` and `z - x` (`x` real) is `z`'s
own, bit for bit, and that of `x - z` is its negation (the sign bit
flipped, 6.5.3.3p3, F.3), so a signalling NaN keeps its payload and is not
quieted: `(1 + sNaN i) + 1.0` is `2 + sNaN i`, `(1 + sNaN i) - 1.0` is
`0 + sNaN i`, and `1.0 - (1 + sNaN i)` is `0 - sNaN i`. -/
theorem sub_copy_table :
    cplxArithRun .f64 .sub (.c64 four64 six64) (.c64 one64 two64) = some (.c64 three64 four64) ∧
      cplxArithRun .f64 .add (.c64 one64 snan64) (.f64 one64) = some (.c64 two64 snan64) ∧
      cplxArithRun .f64 .sub (.c64 one64 snan64) (.f64 one64) = some (.c64 z64 snan64) ∧
      cplxArithRun .f64 .sub (.f64 one64) (.c64 one64 snan64) = some (.c64 z64 negSnan64) := by
  decide +kernel

/-- The product and quotient of two complex values (GCC's algorithms,
lean-c-frontend `docs/INTERP.md`), on the values where they differ from
the textbook formulas:
* `(1 + 2i)(3 + 4i) = -5 + 10i`, `(1 + 2i)/(3 + 4i) = 0.44 + 0.08i`;
* `(∞ + NaN i)(1 + 0i)` is infinite (G.5.1 Example 1's recovery of an
  infinite factor), not `NaN + NaN i`;
* `(NaN + 10^300 i)(10^300 + 10^300 i)` is `-∞ + ∞i` (the recovery of an
  overflowed product);
* `(1 + 1i)/(0 + 0i)` is `∞ + ∞i` (G.5.1 Example 2: a nonzero over zero);
* `(∞ + 1i)/(1 + 1i)` is `∞ - ∞i` (an infinite dividend);
* `(DBL_MAX + DBL_MAX i)/(DBL_MAX + DBL_MAX i)` is `1 + 0i`, by the
  scaling (without it, the denominator overflows and the result is NaN);
* `(FLT_MAX + FLT_MAX i)/(FLT_MAX + FLT_MAX i)` is `1 + 0i`, computed in
  binary64. -/
theorem muldiv :
    cplxArithRun .f64 .mul (.c64 one64 two64) (.c64 three64 four64) =
        some (.c64 0xC014000000000000 0x4024000000000000) ∧
      cplxArithRun .f64 .div (.c64 one64 two64) (.c64 three64 four64) =
        some (.c64 0x3FDC28F5C28F5C29 0x3FB47AE147AE147B) ∧
      cplxArithRun .f64 .mul (.c64 inf64 qnan64) (.c64 one64 z64) = some (.c64 inf64 negQnan64) ∧
      cplxArithRun .f64 .mul (.c64 qnan64 0x7E37E43C8800759C) (.c64 0x7E37E43C8800759C 0x7E37E43C8800759C) =
        some (.c64 0xFFF0000000000000 inf64) ∧
      cplxArithRun .f64 .div (.c64 one64 one64) (.c64 z64 z64) = some (.c64 inf64 inf64) ∧
      cplxArithRun .f64 .div (.c64 inf64 one64) (.c64 one64 one64) = some (.c64 inf64 0xFFF0000000000000) ∧
      cplxArithRun .f64 .div (.c64 0x7FEFFFFFFFFFFFFF 0x7FEFFFFFFFFFFFFF) (.c64 0x7FEFFFFFFFFFFFFF 0x7FEFFFFFFFFFFFFF) =
        some (.c64 one64 z64) ∧
      cplxArithRun .f32 .div (.c32 0x7F7FFFFF 0x7F7FFFFF) (.c32 0x7F7FFFFF 0x7F7FFFFF) = some (.c32 one32 0) := by
  decide +kernel

/-- A real operand takes part as a real value, not as a complex one
with a `+0` imaginary part (Annex G.5.1, as GCC computes it): `(∞ + 1i)
· 2.0` is `∞ + 2i`, while `(∞ + 1i) · (2 + 0i)` is `∞ + NaN i` (`∞·0`
in the imaginary part), the bits GCC 14 gives at `-O0` on x86-64
(`tests/complex-gcc/profile.c` checks both, and the mixed operations on
its random operands). -/
theorem mixed_vs_complex :
    cplxArithRun .f64 .mul (.c64 inf64 one64) (.f64 two64) = some (.c64 inf64 two64) ∧
      cplxArithRun .f64 .mul (.c64 inf64 one64) (.c64 two64 z64) = some (.c64 inf64 0xFFF8000000000000) := by
  decide +kernel

/-- Where GCC's `float _Complex` division differs from Annex G:
`(FLT_MAX + FLT_MAX i)/(∞ + ∞i)` is `NaN + 0i`, as GCC 14 computes it
(`-nan 0x0p+0` at `-O0` on x86-64), though G.5.1p4 asks for a complex
zero for a finite dividend over a complex infinity: with the infinite
parts boxed to `1`, the recovery's real part is `0·(FLT_MAX + FLT_MAX)`
in binary32, whose sum overflows to `∞` first (`cdivRecover`). The
`double _Complex` quotient of the same values is `0 + 0i`. -/
theorem annexG_f32_overflow :
    cplxArithRun .f32 .div (.c32 0x7F7FFFFF 0x7F7FFFFF) (.c32 0x7F800000 0x7F800000) = some (.c32 0xFFC00000 0) ∧
      cplxArithRun .f64 .div (.c64 0x7FEFFFFFFFFFFFFF 0x7FEFFFFFFFFFFFFF) (.c64 inf64 inf64) = some (.c64 z64 z64) := by
  decide +kernel

/-- `double _Complex` division at the boundaries where lean-c-frontend's
profile entry is not GCC's, with the bits GCC 14 gives at `-O0` on
x86-64 (`tests/complex-gcc/profile.c` checks the whole profile against
the compiler):
* `(0 + DBL_MAX i)/(DBL_TRUE_MIN + DBL_EPSILON i)` is `∞ + ∞i`: the ratio
  is exactly `DBL_MIN`, which takes the alternative formula; so does
  `(DBL_MAX + 0i)/(DBL_EPSILON + DBL_TRUE_MIN i)` in the other branch
  (`|c| ≥ |d|`), `∞ - ∞i`;
* `(DBL_MIN + DBL_MIN i)/(0.5 + 0x1.0000000000001p-2 i)` is not scaled
  (no dividend part is below `DBL_MIN`);
* `(DBL_TRUE_MIN + 2^-52 i)/(NaN + ∞i)` is `+0 - 0i`: with `|c| < |d|`
  false, the NaN `c` is the divisor's larger part, so nothing is
  halved. -/
theorem gcc_boundaries :
    cplxArithRun .f64 .div (.c64 0 0x7FEFFFFFFFFFFFFF) (.c64 1 0x3CB0000000000000) = some (.c64 inf64 inf64) ∧
      cplxArithRun .f64 .div (.c64 0x7FEFFFFFFFFFFFFF 0) (.c64 0x3CB0000000000000 1) =
        some (.c64 inf64 0xFFF0000000000000) ∧
      cplxArithRun .f64 .div (.c64 0x0010000000000000 0x0010000000000000) (.c64 0x3FE0000000000000 0x3FD0000000000001) =
        some (.c64 0x0023333333333333 0x000CCCCCCCCCCCCD) ∧
      cplxArithRun .f64 .div (.c64 1 0x3CB0000000000000) (.c64 qnan64 inf64) = some (.c64 z64 nz64) := by
  decide +kernel

/-! ### The NaN choice rule in a computation -/

/-- Each operation of a computation may give any result its operation
permits: `∞·0` (in `(∞ + NaN i)(1 + 0i)`'s imaginary part) any quiet NaN
of either sign, and no number. -/
theorem results_nan :
    (FComp.op .f64 .mul inf64 z64).Results qnan64 ∧ (FComp.op .f64 .mul inf64 z64).Results negQnan64 ∧
      ¬ (FComp.op .f64 .mul inf64 z64).Results z64 := by
  refine ⟨⟨_, show X86Float.C.Double.BinPermitted .mul (.ofBits inf64) (.ofBits z64) (.ofBits qnan64) by decide +kernel, rfl⟩,
    ⟨_, show X86Float.C.Double.BinPermitted .mul (.ofBits inf64) (.ofBits z64) (.ofBits negQnan64) by decide +kernel, rfl⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  exact absurd (show X86Float.C.Double.BinPermitted .mul (.ofBits inf64) (.ofBits z64) (.ofBits z64) from hx) (by decide +kernel)

/-- The conversions' permitted results are decidable on register bit patterns
(the library's instances are stated on `Bits f`, which a `BitVec` literal
does not unify with at instance transparency). -/
private instance decConvert32to64 (a : BitVec 32) (r : BitVec 64) :
    Decidable (IEEEFloat.C.ConvertPermitted .binary32 .binary64 a r) :=
  IEEEFloat.C.decConvertPermitted _ _ _ _
private instance decConvert64to32 (a : BitVec 64) (r : BitVec 32) :
    Decidable (IEEEFloat.C.ConvertPermitted .binary64 .binary32 a r) :=
  IEEEFloat.C.decConvertPermitted _ _ _ _

/-- A widening of a quiet NaN may give a quiet NaN of either sign. -/
theorem results_widen :
    (FComp.widen (0x7FC00000 : BitVec 32) .ret).Results negQnan64 ∧
      ¬ (FComp.widen (0x7FC00000 : BitVec 32) .ret).Results one64 := by
  refine ⟨⟨_, by decide +kernel, rfl⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  exact absurd hx (by decide +kernel)

/-- A narrowing of `1.0` gives `1.0f` exactly, and not `+0.0f`
(binary32 division's intermediate results, `cdiv32`). -/
theorem results_narrow :
    (FComp.narrow one64 .ret).Results (0x3F800000 : BitVec 32) ∧
      ¬ (FComp.narrow one64 .ret).Results (0 : BitVec 32) := by
  refine ⟨⟨_, by decide +kernel, rfl⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  exact absurd hx (by decide +kernel)

/-- The scaling of `double _Complex` division keeps a NaN part's sign
(`cscale`), and the recovery reads it: `(-0 + 1i)/(∞ + NaN i)` is `+0 +
0i` for a positive NaN and `-0 + 0i` for a negative one; the scaling
of these parts has a positive NaN as its last part in every permitted
run, not a NaN of the other sign. -/
theorem nan_sign_scaled :
    cplxArithRun .f64 .div (.c64 nz64 one64) (.c64 inf64 qnan64) = some (.c64 z64 z64) ∧
      cplxArithRun .f64 .div (.c64 nz64 one64) (.c64 inf64 negQnan64) = some (.c64 nz64 z64) ∧
      ∀ r, (cscale dHalf nz64 one64 inf64 qnan64).Results r → r.2.2.2 = qnan64 := by
  refine ⟨by decide +kernel, by decide +kernel, fun r h => ?_⟩
  have hn : ∀ v : FFmt.f64.Bits, v = nz64 ∨ v = one64 ∨ v = inf64 → v.isNaN = false := by
    rintro v (rfl | rfl | rfl) <;> decide
  have hq : ∀ v : FFmt.f64.Bits, v = qnan64 → v.isNaN = true := by rintro v rfl; decide
  simp only [cscale, bind, pure, FComp.op] at h
  simp only [hn _ (.inl rfl), hn _ (.inr (.inl rfl)), hn _ (.inr (.inr rfl)), hq _ rfl, ↓reduceIte] at h
  obtain ⟨_, -, _, -, _, -, rfl⟩ := h
  rfl

/-! ### Negation and comparison -/

/-- `-(0 + 0i)` is `-0 - 0i` through the expression rule (`Red.cneg`). -/
theorem cneg_zero (X : Ctx) (hX : X.L.target = T) (e : Ast.Expr) (m : Mem) :
    Red X (.op (.unary .neg .complexDouble e) cdTy [.val (.c64 z64 z64) []]) m (.val (.c64 nz64 nz64) []) m := by
  have e' : cplxArithOf X.L.target .complexDouble = some .f64 := by rw [hX]; rfl
  exact .cneg e' (by decide) (by decide +kernel)

/-- A `float _Complex` minus has no step on a `double _Complex` value. -/
theorem cneg_mismatch (X : Ctx) (hX : X.L.target = T) (e : Ast.Expr) (m m' : Mem) (r : RExpr) :
    ¬ Red X (.op (.unary .neg .complexFloat e) cfTy [.val (.c64 z64 z64) []]) m r m' := by
  intro h
  cases h with
  | cneg hk hp _ =>
    rw [hX] at hk
    have e : cplxArithOf T .complexFloat = some .f32 := rfl
    rw [e] at hk; cases hk
    exact hp rfl
  | _ => first | contradiction | (rename_i hi; exact (pend_kid_false (by simp [RExpr.done]) hi).elim) | simp_all [cplxArithOf, cmpCplxOf, fltFmt, arithFltOf, arithIntOf]

/-- `(1 + NaN i) == (1 + NaN i)` is `0`, and `!=` is `1`
(`Red.cmpCplx`). -/
theorem cmpCplx_nan (X : Ctx) (hX : X.L.target = T) (a b : Ast.Expr) (m : Mem) :
    Red X (.op (.cmp .eq .complexDouble a b false) intQT [.val (.c64 one64 qnan64) [], .val (.c64 one64 qnan64) []]) m
        (.val (.int 0) []) m ∧
      Red X (.op (.cmp .ne .complexDouble a b false) intQT [.val (.c64 one64 qnan64) [], .val (.c64 one64 qnan64) []]) m
        (.val (.int 1) []) m := by
  have e : cmpCplxOf X.L.target .complexDouble = some .f64 := by rw [hX]; rfl
  exact ⟨.cmpCplx (t := false) (.inl rfl) e noConflict_nil (by decide +kernel),
    .cmpCplx (t := false) (.inr rfl) e noConflict_nil (by decide +kernel)⟩

/-- `(-0 + 0i) == (0 - 0i)` is `1`. -/
theorem cmpCplx_zero (X : Ctx) (hX : X.L.target = T) (a b : Ast.Expr) (m : Mem) :
    Red X (.op (.cmp .eq .complexDouble a b false) intQT [.val (.c64 nz64 z64) [], .val (.c64 z64 nz64) []]) m
      (.val (.int 1) []) m := by
  have e : cmpCplxOf X.L.target .complexDouble = some .f64 := by rw [hX]; rfl
  exact .cmpCplx (t := true) (.inl rfl) e noConflict_nil (by decide +kernel)

/-! ### The slice -/

def vcdTy : QualType := .mk (.complex .double) { volatile := true } none

/-- The complex operations of the slice: the four arithmetic operators,
unary minus, `==` and `!=`, the parts, `__builtin_complex`. Not `%`, `~`
(GCC's conjugation, which the frontend refuses), the ordered comparisons
(constraints, 6.5.8p2), and not compound assignment, `++` and `--` (the
frontend gives no `++` on a complex lvalue; a complex compound assignment
is outside the domain, stuck, with a complex destination, `z += 2.0`, or
a real one whose complex result is converted back, `d += z`). -/
theorem slice_nodes (a b : Ast.Expr) (ty : QualType) (args : Array Ast.Expr) (nm : String) :
    NodeInSlice T #[] (.arith .mul .complexDouble a b false) ty ∧
      NodeInSlice T #[] (.arith .div .complexFloat a b false) ty ∧
      NodeInSlice T #[] (.unary .neg .complexDouble a) ty ∧
      NodeInSlice T #[] (.cmp .ne .complexFloat a b false) ty ∧
      NodeInSlice T #[] (.complexPart true zLv) ty ∧
      NodeInSlice T #[] (.builtin .complex args nm false) ty ∧
      ¬ NodeInSlice T #[] (.arith .rem .complexDouble a b false) ty ∧
      ¬ NodeInSlice T #[] (.unary .bitNot .complexDouble a) ty ∧
      ¬ NodeInSlice T #[] (.cmp .lt .complexDouble a b false) ty ∧
      ¬ NodeInSlice T #[] (.compoundAssign .add .complexDouble zLv b cdTy .usualArith .assign false) ty ∧
      ¬ NodeInSlice T #[] (.compoundAssign .add .complexDouble (ex (.var (.local "d")) dblTy) b cdTy .usualArith
        .assign false) ty := by
  have hd : fltFmt T .double = some .f64 := rfl
  have hf : fltFmt T .float = some .f32 := rfl
  have hz : zLv.ty.ty = .complex .double := rfl
  simp [NodeInSlice, arithIntOf, fltBinOp, arithFltOf, cplxArithOf, cmpCplxOf, cmpFltOf, cmpIsInt, hd, hf,
    IsCplx, cplxFmt, hz, FltCompoundInSlice, CplxOpOk, T]

/-- A `double _Complex` quotient by a complex value is in the slice on
x86-64 only (`CplxOpOk`): on AArch64 GCC fuses the multiply-adds of
Smith's algorithm, which `CplxArith` does not model, so there it is
outside the slice (stuck). A quotient by a real value (two divisions),
a `float _Complex` quotient (computed in binary64 on both targets) and
a `double _Complex` product stay in it. That the product's computation
(`CplxArith`: the four products each rounded, then the recovery of
C11 G.5.1 Example 1) is GCC's on AArch64 too rests on lean-c-frontend's
black-box profile (`docs/INTERP.md`, *Complex arithmetic*, GCC 15 on
AArch64), not on this theorem, which shows only that the operation is
admitted; no AArch64 result is checked here, the recovery path's
included. -/
theorem cplx_div_target (a : Ast.Expr) (ty : QualType) :
    NodeInSlice T #[] (.arith .div .complexDouble a zLv false) ty ∧
      ¬ NodeInSlice LeanCFrontend.Target.aarch64_linux #[] (.arith .div .complexDouble a zLv false) ty ∧
      NodeInSlice LeanCFrontend.Target.aarch64_linux #[] (.arith .div .complexDouble a (ex (.var (.local "d")) dblTy) false) ty ∧
      NodeInSlice LeanCFrontend.Target.aarch64_linux #[] (.arith .div .complexFloat a wLv false) ty ∧
      NodeInSlice LeanCFrontend.Target.aarch64_linux #[] (.arith .mul .complexDouble a zLv false) ty := by
  have hz : zLv.ty.ty = .complex .double := rfl
  have hw : wLv.ty.ty = .complex .float := rfl
  have hd : (ex (.var (.local "d")) dblTy).ty.ty = .float .double := rfl
  simp [NodeInSlice, arithIntOf, fltBinOp, arithFltOf, cplxArithOf, CplxOpOk, T, fltFmt, hz, hw, hd,
    LeanCFrontend.Target.aarch64_linux, LeanCFrontend.Target.x86_64_linux]

/-- At reduction: on AArch64, `(1 + 2i) / (3 + 4i)` in `double _Complex`
has no step (`Red.carith` asks `CplxOpOk`), while the quotient by a real
`double` is not excluded by it. -/
theorem carith_div_aarch64 (X : Ctx) (hX : X.L.target = LeanCFrontend.Target.aarch64_linux) (a : Ast.Expr)
    (m : Mem) (r' : RExpr) (m' : Mem) :
    ¬ Red X (.op (.arith .div .complexDouble a zLv false) cdTy
        [.val (.c64 one64 two64) [], .val (.c64 three64 four64) []]) m r' m' ∧
      CplxOpOk X.L.target .div .complexDouble (.float .double) := by
  refine ⟨fun h => ?_, fun _ _ ⟨_, h⟩ => nomatch h⟩
  cases h with
  | carith _ _ hok _ =>
    rw [hX] at hok
    exact absurd (hok rfl rfl ⟨_, rfl⟩) (by decide)
  | _ => first | contradiction | (rename_i hi; exact (pend_kid_false (by simp [RExpr.done]) hi).elim) | simp_all [cplxArithOf, cmpCplxOf, fltFmt, arithIntOf, arithFltOf]

/-- ... and on AArch64 the quotient by a real `double` steps:
`(1 + 2i) / 2.0` is `0.5 + 1i` (`Red.carith`, its `CplxOpOk` holding for
a real divisor), so the restriction is to complex divisors only. -/
theorem carith_div_real_aarch64 (X : Ctx) (hX : X.L.target = LeanCFrontend.Target.aarch64_linux) (a : Ast.Expr)
    (m : Mem) :
    Red X (.op (.arith .div .complexDouble a (ex (.var (.local "d")) dblTy) false) cdTy
        [.val (.c64 one64 two64) [], .val (.f64 two64) []]) m (.val (.c64 0x3FE0000000000000 one64) []) m := by
  have e : cplxArithOf X.L.target .complexDouble = some .f64 := by rw [hX]; rfl
  exact .carith e noConflict_nil (fun _ _ ⟨_, h⟩ => nomatch h) (cplxArith_run (by decide +kernel))

/-- ... and on AArch64 a `float _Complex` quotient by a `float _Complex`
divisor (`wLv`, as the frontend types `w / w`) steps too: `(2 + 4i) /
(1 + 1i)` is `3 + 1i` (`Red.carith`, `CplxOpOk` holding for the
`complexFloat` kind). -/
theorem carith_div_float_aarch64 (X : Ctx) (hX : X.L.target = LeanCFrontend.Target.aarch64_linux) (a : Ast.Expr)
    (m : Mem) :
    Red X (.op (.arith .div .complexFloat a wLv false) cfTy
        [.val (.c32 two32 0x40800000) [], .val (.c32 one32 one32) []]) m (.val (.c32 0x40400000 one32) []) m := by
  have e : cplxArithOf X.L.target .complexFloat = some .f32 := by rw [hX]; rfl
  exact .carith e noConflict_nil (fun _ h _ => nomatch h) (cplxArith_run (by decide +kernel))

/-- The operands of a part and of `__builtin_complex` are evaluated first
(`Plug` unfolds them). -/
theorem kids (a b : Ast.Expr) : kidsOf (.complexPart true a) = some [a] ∧
    kidsOf (.builtin .complex #[a, b] "__builtin_complex" false) = some [a, b] := ⟨rfl, rfl⟩

/-- A volatile access of a complex object has no event yet: it is no
volatile redex (so not undefined by `Step.volUB`), and not a redex of the
slice (so not undefined by `Step.exprUB`): outside the domain. A
volatile `double`'s is a volatile redex. -/
theorem vol_cplx_outside (p : Ptr) (fp : Footprint) :
    ¬ VolRedex T #[] (.op (.conv .lvalue (ex (.var (.local "z")) vcdTy) false false []) dblTy [.loc p fp]) ∧
      ¬ RedInSlice T #[] (.op (.conv .lvalue (ex (.var (.local "z")) vcdTy) false false []) cdTy [.loc p fp]) ∧
      VolRedex T #[] (.op (.conv .lvalue (ex (.var (.local "d")) (.mk (.float .double) { volatile := true } none))
        false false []) dblTy [.loc p fp]) := by
  refine ⟨fun h => h.2.2 rfl, fun h => ?_, ⟨rfl, rfl, fun h => h⟩⟩
  exact absurd h.2.1 (by decide)

/-! ### Unsequenced accesses of a complex object and its parts -/

/-- An unsequenced read of a whole `double _Complex` (16 bytes) and a
write of its real part (8 bytes at its start), as in `z + (__real__ z =
3.0)`, conflict (C11 6.5p2: the part is a location of the object), and
so do a write of the whole and a read of the imaginary part; the two
parts do not conflict with each other. -/
theorem part_conflicts :
    Conflict [⟨false, 0, 0, 16, false, false, false, .whole⟩] [⟨true, 0, 0, 8, false, false, true, .part⟩] ∧
      Conflict [⟨true, 0, 0, 16, false, false, false, .whole⟩] [⟨false, 0, 8, 8, false, false, true, .part⟩] ∧
      Conflict [⟨true, 0, 8, 8, false, false, true, .part⟩] [⟨false, 0, 0, 16, false, false, false, .whole⟩] ∧
      ¬ Conflict [⟨true, 0, 0, 8, false, false, true, .part⟩] [⟨true, 0, 8, 8, false, false, true, .part⟩] := by
  refine ⟨⟨_, List.mem_singleton_self _, _, List.mem_singleton_self _, by unfold Touch.Same; decide, by decide⟩,
    ⟨_, List.mem_singleton_self _, _, List.mem_singleton_self _, by unfold Touch.Same; decide, by decide⟩,
    ⟨_, List.mem_singleton_self _, _, List.mem_singleton_self _, by unfold Touch.Same; decide, by decide⟩, ?_⟩
  rintro ⟨x, hx, y, hy, hs, -⟩
  simp only [List.mem_singleton] at hx hy; subst hx; subst hy
  exact absurd hs (by unfold Touch.Same; decide)

/-- The read of `*(const double *)&__real__ z` is a part access
(`isPartLv` through the qualifier-only cast), so with an unsequenced
write of the whole `z` it conflicts, as `__real__ z` does: `(z = w) +
*(const double *)&__real__ z` is undefined (6.5p2), as is
`carith_part_conflict_ub`'s sum. -/
theorem qualcast_part_conflict :
    let e : Ast.Expr := ex (.deref (ex (.conv .pointerToPointer (ex (.addrOf (ex (.complexPart false zLv) dblTy))
      (.mk (.pointer dblTy) {} none)) false false []) (.mk (.pointer (.mk (.float .double) { const := true } none)) {} none))
      false) (.mk (.float .double) { const := true } none)
    touchKind (.flt .f64) e = .part ∧
      Conflict [⟨true, 0, 0, 16, false, false, false, .whole⟩]
        [⟨false, 0, 0, 8, false, false, lvRepr e, touchKind (.flt .f64) e⟩] := by
  intro e
  have hk : touchKind (.flt .f64) e = .part := by decide
  refine ⟨hk, ⟨_, List.mem_singleton_self _, _, List.mem_singleton_self _, ?_, by decide⟩⟩
  rw [hk]; unfold Touch.Same; decide

/-- So `z + (__real__ z = 3.0)` has no step: the sum's operands
conflict. -/
theorem carith_part_conflict_ub (X : Ctx) (a b : Ast.Expr) (m : Mem) :
    ¬ ∃ r' m', Red X (.op (.arith .add .complexDouble a b false) cdTy
      [.val (.c64 one64 one64) [⟨false, 0, 0, 16, false, false, false, .whole⟩], .val (.f64 three64) [⟨true, 0, 0, 8, false, false, true, .part⟩]]) m r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | carith _ hnc _ _ => exact hnc 0 1 _ _ (by decide) rfl rfl part_conflicts.1
  | _ => first | contradiction | (rename_i hi; exact (pend_kid_false (by simp [RExpr.done]) hi).elim) | simp_all [cplxArithOf, cmpCplxOf, fltFmt, arithFltOf, arithIntOf]

/-- And `(z = w) + __real__ z` has none: the write of the whole `z` and
the read of its real part conflict (`whole` and `part`). -/
theorem carith_whole_part_ub (X : Ctx) (a b : Ast.Expr) (m : Mem) :
    ¬ ∃ r' m', Red X (.op (.arith .add .complexDouble a b false) cdTy
      [.val (.c64 one64 one64) [⟨true, 0, 0, 16, false, false, false, .whole⟩], .val (.f64 three64) [⟨false, 0, 0, 8, false, false, true, .part⟩]]) m r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | carith _ hnc _ _ =>
    exact hnc 0 1 _ _ (by decide) rfl rfl
      ⟨_, List.mem_singleton_self _, _, List.mem_singleton_self _, by unfold Touch.Same; decide, by decide⟩
  | _ => first | contradiction | (rename_i hi; exact (pend_kid_false (by simp [RExpr.done]) hi).elim) | simp_all [cplxArithOf, cmpCplxOf, fltFmt, arithFltOf, arithIntOf]

/-- Overlapping union members of other types are different objects for
6.5p2: in `((u.l = 0x100000000L) != 0) + u.a[1]`, for `union { long l;
int a[2]; } u`, the write of `u.l` (8 bytes) and the unsequenced read
of `u.a[1]` (4 bytes at offset 4) do not conflict, and the sum is
computed. So are a `double _Complex` member and an overlapping one of
another type: in `((u.z = 2.0) == 2.0) + (u.bits != 0)`, for `union {
double _Complex z; unsigned long bits; } u`, the write of the whole
`u.z` (16 bytes) and the read of `u.bits` (8 bytes at offset 0) do not
conflict, nor do it and a read of a `double d` member. A write of a
whole `float _Complex` object with the bytes of `u.l` and a read of its
imaginary part, `__imag__` (`part`), do conflict. -/
theorem union_members_defined (m : Mem) :
    ¬ Conflict [⟨true, 0, 0, 8, false, false, false, .plain⟩] [⟨false, 0, 4, 4, false, false, false, .plain⟩] ∧
      Red SemTests.ctxA (.op SemTests.plusNode SemTests.intTy
          [.val (.int 1) [⟨true, 0, 0, 8, false, false, false, .plain⟩], .val (.int 2) [⟨false, 0, 4, 4, false, false, false, .plain⟩]]) m
        (.val (.int 3) [⟨true, 0, 0, 8, false, false, false, .plain⟩, ⟨false, 0, 4, 4, false, false, false, .plain⟩]) m ∧
      ¬ Conflict [⟨true, 0, 0, 16, false, false, false, .whole⟩] [⟨false, 0, 0, 8, false, false, false, .plain⟩] ∧
      Conflict [⟨true, 0, 0, 8, false, false, false, .whole⟩] [⟨false, 0, 4, 4, false, false, true, .part⟩] := by
  have hn : ¬ Conflict [⟨true, 0, 0, 8, false, false, false, .plain⟩] [⟨false, 0, 4, 4, false, false, false, .plain⟩] := by
    rintro ⟨x, hx, y, hy, hs, -⟩
    simp only [List.mem_singleton] at hx hy; subst hx; subst hy
    exact absurd hs (by unfold Touch.Same; decide)
  have hz : ¬ Conflict [⟨true, 0, 0, 16, false, false, false, .whole⟩] [⟨false, 0, 0, 8, false, false, false, .plain⟩] := by
    rintro ⟨x, hx, y, hy, hs, -⟩
    simp only [List.mem_singleton] at hx hy; subst hx; subst hy
    exact absurd hs (by unfold Touch.Same; decide)
  refine ⟨hn, .arith rfl ?_ (by decide), hz,
    ⟨_, List.mem_singleton_self _, _, List.mem_singleton_self _, by unfold Touch.Same; decide, by decide⟩⟩
  rintro i j f g hij hf hg hc
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp at hf hg hij <;> subst hf <;> subst hg
  · exact hn hc
  · obtain ⟨x, hx, y, hy, hs, -⟩ := hc
    simp only [List.mem_singleton] at hx hy; subst hx; subst hy
    exact absurd hs (by unfold Touch.Same; decide)

/-- Two complex members of a union, `union { double _Complex d; float
_Complex f; } u;`: `u.d` (16 bytes at 0) and a part of `u.f` (4 bytes at
0 or 4) are different scalar objects (6.5.2.3p3), so `((u.d = 2.0) !=
0.0) + (__imag__ u.f != 0.0f)` has no conflict: only a part at one of
`u.d`'s own parts' places (8 bytes at 0 or 8) is one of its parts. So
are `u.f` (8 bytes at 0) and `__real__ u.d` (the same 8 bytes): `(u.f =
1.0f) + __real__ u.d` has no conflict either, nor, for `union { float
_Complex z; unsigned long bits; }`, does `((u.z = 2.0f) != 0.0f) +
(u.bits != 0)`, of the same 8 bytes. Two whole accesses of the same
bytes, and a part and a plain access of the same bytes, are to the same
object (identity by bytes, as for plain members). -/
theorem union_cplx_members_defined :
    (¬ Touch.Same ⟨true, 0, 0, 16, false, false, false, .whole⟩ ⟨false, 0, 4, 4, false, false, true, .part⟩ ∧
      ¬ Touch.Same ⟨false, 0, 4, 4, false, false, true, .part⟩ ⟨true, 0, 0, 16, false, false, false, .whole⟩ ∧
      ¬ Touch.Same ⟨true, 0, 0, 16, false, false, false, .whole⟩ ⟨false, 0, 0, 4, false, false, true, .part⟩ ∧
      ¬ Touch.Same ⟨false, 0, 0, 4, false, false, true, .part⟩ ⟨true, 0, 0, 16, false, false, false, .whole⟩ ∧
      ¬ Touch.Same ⟨true, 0, 0, 8, false, false, false, .whole⟩ ⟨false, 0, 0, 8, false, false, true, .part⟩ ∧
      ¬ Touch.Same ⟨false, 0, 0, 8, false, false, true, .part⟩ ⟨true, 0, 0, 8, false, false, false, .whole⟩ ∧
      ¬ Touch.Same ⟨true, 0, 0, 8, false, false, false, .whole⟩ ⟨false, 0, 0, 8, false, false, false, .plain⟩ ∧
      ¬ Touch.Same ⟨false, 0, 0, 8, false, false, false, .plain⟩ ⟨true, 0, 0, 8, false, false, false, .whole⟩ ∧
      Touch.Same ⟨true, 0, 0, 8, false, false, false, .whole⟩ ⟨false, 0, 0, 8, false, false, false, .whole⟩ ∧
      Touch.Same ⟨true, 0, 0, 8, false, false, true, .part⟩ ⟨false, 0, 0, 8, false, false, false, .plain⟩) ∧
      ¬ Conflict [⟨true, 0, 0, 16, false, false, false, .whole⟩] [⟨false, 0, 4, 4, false, false, true, .part⟩] ∧
      Conflict [⟨true, 0, 0, 16, false, false, false, .whole⟩] [⟨false, 0, 8, 8, false, false, true, .part⟩] := by
  refine ⟨by simp [Touch.Same], ?_,
    ⟨_, List.mem_singleton_self _, _, List.mem_singleton_self _, by unfold Touch.Same; decide, by decide⟩⟩
  rintro ⟨x, hx, y, hy, hs, -⟩
  simp only [List.mem_singleton] at hx hy; subst hx; subst hy
  exact absurd hs (by unfold Touch.Same; decide)

/-- A memory of two adjacent live objects, block 0 of 16 bytes and block
1 of 16, and an ambiguous pointer `amb 0 1 0` (one past block 0, or the
start of block 1) whose choice is not made yet. -/
def ambMem : Mem :=
  { blocks := fun b => if b = 0 ∨ b = 1 then some (blk0 (fixTy cdTy) 16 8 (.object true) .unit none false) else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- `__real__ *p` with `p` ambiguous commits it to the object after it,
the only one that holds a whole `double _Complex` from `p`: later
arithmetic on `&__real__ *p` cannot pick the object before it. -/
theorem complexPart_amb_commits (X : Ctx) (hX : X.L.target = T) (r : RExpr) (m' : Mem)
    (h : Red X (.op (.complexPart false zLv) dblTy [.loc (.amb 0 1 0 .whole) []]) ambMem r m') :
    m'.ambChoice 0 = some true := by
  cases h with
  | complexPartLoc _ _ hsz =>
    rw [hX] at hsz
    have e : ∀ es, scalarSize T es zLv.ty.ty = some 16 := fun _ => rfl
    rw [e _] at hsz; cases hsz
    simp [Mem.commitAdd, Mem.commit, Mem.choiceOf, ambMem]
  | _ => first | contradiction | (rename_i hi; exact (pend_kid_false (by simp [RExpr.done]) hi).elim) | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- ... and `__real__ *p` with `p` ambiguous does step
(`Red.complexPartLoc`), to the start of block 1, the object after it. -/
theorem complexPart_amb_steps (X : Ctx) (hX : X.L.target = T) :
    ∃ p', Red X (.op (.complexPart false zLv) dblTy [.loc (.amb 0 1 0 .whole) []]) ambMem (.loc p' [])
      (ambMem.commitAdd (.amb 0 1 0 .whole) 16) ∧ (ambMem.commitAdd (.amb 0 1 0 .whole) 16).norm p' = .blk 1 0 .whole := by
  have hf : cplxFmt X.L.target .double = some .f64 := by rw [hX]; rfl
  have hsz : scalarSize X.L.target (X.L.enums X.act.unit) zLv.ty.ty = some 16 := by rw [hX]; rfl
  have hal : scalarAlign X.L.target (X.L.enums X.act.unit) zLv.ty.ty = some 8 := by rw [hX]; rfl
  refine ⟨.amb 0 1 0 .whole, .complexPartLoc (q := .blk 1 16 .whole) rfl hf hsz ?_ hal ?_ ?_, ?_⟩
  · have hn : ambMem.norm (.amb 0 1 0 .whole) = .amb 0 1 0 .whole := by simp [Mem.norm, Mem.choiceOf, ambMem, Mem.aliveB, blk0]
    rw [hn]
    exact .ambUp (blk := blk0 (fixTy cdTy) 16 8 (.object true) .unit none false) (by simp [ambMem]) (by simp [blk0])
      (by decide) (by simp [blk0])
  · exact .inl fun pl hc => by
      have hb : ambMem.blocks 1 = some (blk0 (fixTy cdTy) 16 8 (.object true) .unit none false) := by simp [ambMem]
      have h := (hc.1.1 1 _ hb).1
      have hn : ambMem.norm (.amb 0 1 0 .whole) = .amb 0 1 0 .whole := by simp [Mem.norm, Mem.choiceOf, ambMem, Mem.aliveB, blk0]
      rw [hn]; simpa [Mem.locOf, blk0] using h
  · have hn : ambMem.norm (.amb 0 1 0 .whole) = .amb 0 1 0 .whole := by simp [Mem.norm, Mem.choiceOf, ambMem, Mem.aliveB, blk0]
    rw [hn]
    exact .ambZero (by simp [Mem.isAlive, ambMem, blk0])
  · simp [Mem.norm, Mem.choiceOf, Mem.commitAdd, Mem.commit, ambMem]

/-- Invalid volatile accesses of a complex object stay undefined
(`RedUB.volCplxLoad`, `volCplxStore`, through `Step.exprUBSome`): a
read of `*(volatile double _Complex *)0`, and a store of `1 + 2i` to it,
which no load or store can make (C11 6.5.3.2p4). A valid one has no
event yet and is outside the domain (`vol_cplx_outside`). -/
theorem vol_cplx_null_ub (L : Linked) (E : EnvSpec) (log : List Event) (hT : L.target = T)
    (c : ExprCont) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) (r : Ast.Expr) :
    Step L E log (.expr (.op (.conv .lvalue (ex (.var (.local "z")) vcdTy) false false []) cdTy
      [.loc (.addr 0) []]) c k a stk m) none .wrong ∧
      Step L E log (.expr (.op (.assign (ex (.var (.local "z")) vcdTy) r) cdTy
        [.loc (.addr 0) [], .val (.c64 one64 two64) []]) c k a stk m) none .wrong := by
  have hc : IsCplx L.target (ex (.var (.local "z")) vcdTy).ty.ty := by rw [hT]; exact rfl
  have hacc : accessOf L.target (L.enums a.unit) (ex (.var (.local "z")) vcdTy).ty = some (.cplx .f64, 8) := by rw [hT]; rfl
  refine ⟨.exprUBSome (r' := .hole []) .here (.volCplxLoad rfl hc hacc .refl ?_),
    .exprUBSome (r' := .hole []) .here (.volCplxStore rfl hc hacc .refl ?_)⟩
  · rintro ⟨_, _, _, _, ⟨hr, _, _⟩, -⟩; cases hr
  · rintro ⟨_, _, _, -, -, ⟨hr, _, _, _⟩, -⟩; cases hr

def vzLv : Ast.Expr := ex (.var (.local "z")) vcdTy

/-- A volatile `double _Complex` read of an indeterminate value (an
uninitialised object, C11 6.3.2.1p2), and a volatile store of an
indeterminate value to a valid object, are undefined
(`RedUB.volCplxLoad`, `volCplxStore`), as a volatile scalar's are. -/
theorem vol_cplx_indet_ub (L : Linked) (E : EnvSpec) (log : List Event) (hT : L.target = T)
    (c : ExprCont) (k : Cont) (a : Act) (stk : List Frame) (r : Ast.Expr) :
    Step L E log (.expr (.op (.conv .lvalue vzLv false false []) cdTy [.loc (.blk 0 0 .whole) []]) c k a stk
      (mem1 (blk0 (fixTy vcdTy) 16 8 (.object true) .unit none false .undef))) none .wrong ∧
      Step L E log (.expr (.op (.assign vzLv r) cdTy [.loc (.blk 0 0 .whole) [], .val (.mixed (List.replicate 16 .undef)) []])
        c k a stk (cObj (fixTy vcdTy) 16)) none .wrong := by
  have hc : IsCplx L.target vzLv.ty.ty := by rw [hT]; exact rfl
  have hacc : accessOf L.target (L.enums a.unit) vzLv.ty = some (.cplx .f64, 8) := by rw [hT]; rfl
  refine ⟨.exprUBSome (r' := .hole []) .here (.volCplxLoad rfl hc hacc .refl ?_),
    .exprUBSome (r' := .hole []) .here (.volCplxStore rfl hc hacc .refl ?_)⟩
  · rintro ⟨_, _, _, v, ⟨_, hb, hd⟩, hni⟩
    simp only [mem1, Mem.commit] at hb hd
    split at hb
    · cases hb
      cases hd with
      | cplx _ hi =>
        rw [show (Chunk.cplx FFmt.f64).size = 16 from rfl] at hi
        simp [Mem.getBytes, List.range_succ_eq_map, Mem.intBytes, Mem.intByte, blk0] at hi
      | indet => exact hni.1 (by simp [Val.Indet, Chunk.isByte, Chunk.size, FFmt.bytes])
    · cases hb
  · rintro ⟨_, _, _, h, -⟩
    exact h trivial

/-- A volatile read of a complex object whose designator's evaluation
has an unsettled write of it (C17 6.5p2, as for `Red.load`) is
undefined (`RedUB.volCplxLoad`), though the object is valid. -/
theorem vol_cplx_load_clash_ub (L : Linked) (hT : L.target = T) (a : Act) :
    RedUB ⟨L, a⟩ (.op (.conv .lvalue vzLv false false []) cdTy
      [.loc (.blk 0 0 .whole) [⟨true, 0, 0, 16, false, false, false, .whole⟩]]) (cObj (fixTy vcdTy) 16) := by
  have hc : IsCplx L.target vzLv.ty.ty := by rw [hT]; exact rfl
  have hacc : accessOf L.target (L.enums a.unit) vzLv.ty = some (.cplx .f64, 8) := by rw [hT]; rfl
  refine .volCplxLoad rfl hc hacc .refl ?_
  rintro ⟨b, off, m', v, hl, -, hnc⟩
  cases hl with
  | mk hr _ _ =>
    cases hr with
    | blk _ =>
      rw [hacc] at *
      exact hnc ⟨_, List.mem_singleton_self _, rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, Iff.rfl⟩⟩

/-- A volatile store of a determinate value to a valid complex object
whose designator's evaluation has an unsettled write of one of its parts
(the imaginary part, `__imag__ vz = 1.0` in the destination; C17 6.5p2,
as for `Red.assign`) is undefined (`RedUB.volCplxStore`'s `WriteClash`):
the store itself could be made, as `vol_cplx_valid_stuck`'s is. -/
theorem vol_cplx_store_clash_ub (L : Linked) (hT : L.target = T) (a : Act) (r : Ast.Expr) :
    RedUB ⟨L, a⟩ (.op (.assign vzLv r) cdTy
      [.loc (.blk 0 0 .whole) [⟨true, 0, 8, 8, false, false, true, .part⟩], .val (.c64 one64 three64) []]) (cObj (fixTy vcdTy) 16) := by
  have hc : IsCplx L.target vzLv.ty.ty := by rw [hT]; exact rfl
  have hacc : accessOf L.target (L.enums a.unit) vzLv.ty = some (.cplx .f64, 8) := by rw [hT]; rfl
  refine .volCplxStore rfl hc hacc .refl ?_
  rintro ⟨b, off, m', -, -, hs, hnc⟩
  cases hs with
  | mk hr _ _ _ =>
    cases hr with
    | blk _ =>
      rw [hacc] at *
      exact hnc ⟨_, List.mem_singleton_self _, rfl, rfl, rfl, rfl, rfl,
        .inr (.inr (.inr (.inr ⟨rfl, rfl, rfl, .inr rfl⟩)))⟩

/-- The bytes of a `volatile double _Complex z` whose imaginary part
holds `nanPat` (`SemTestsVolatile.vol_read_double`'s pattern), at
offsets 8 to 15. -/
def imagNan : Nat → AByte := fun i => if 8 ≤ i then SemTestsVolatile.nanD (i - 8) else .int 0

/-- **A volatile read of a part is a volatile scalar access**: `__imag__
z` for a `volatile double _Complex z` is an lvalue of type `volatile
double` (the part has the operand's qualifiers), so reading it is one
`VolStep.load` with an event of the 64 bits at the imaginary part's
address (16 + 8), and a `part` touch of its 8 bytes. Only the access of
the whole object has no event (`vol_cplx_outside`). -/
theorem vol_imag_read {a : Act} :
    VolStep SemTestsVolatile.L a (.op (.conv .lvalue (ex (.complexPart true vzLv) SemTestsVolatile.vdblTy) false false [])
        dblTy [.loc (.blk 0 8 .whole) []]) (SemTestsVolatile.mem 16 imagNan (fixTy vcdTy))
      (.vol false 24 (.mk 64 SemTestsVolatile.nanPat))
      (.val (.f64 SemTestsVolatile.nanPat) [⟨false, 0, 8, 8, false, false, true, .part⟩])
      (SemTestsVolatile.mem 16 imagNan (fixTy vcdTy)) := by
  have hb : Mem.getBytes (SemTestsVolatile.blk 16 imagNan (fixTy vcdTy)) 8 8 = SemTestsVolatile.nanBytes.map .int := rfl
  have hv : fltOfBytes .f64 SemTestsVolatile.nanBytes = .f64 SemTestsVolatile.nanPat := by decide
  have hd : Mem.Decode ((SemTestsVolatile.mem 16 imagNan (fixTy vcdTy)).commit (.blk 0 8 .whole) true) (.flt .f64)
      (Mem.getBytes (SemTestsVolatile.blk 16 imagNan (fixTy vcdTy)) 8 8) (SemTestsVolatile.mem 16 imagNan (fixTy vcdTy))
      (.f64 SemTestsVolatile.nanPat) := by
    rw [hb, ← hv]; exact .flt (SemTestsVolatile.exposeInts _ SemTestsVolatile.nanBytes) rfl
  exact .load (c := .flt .f64) (al := 8) (b := 0) (off := 8) (base := 16) rfl rfl
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (SemTestsVolatile.aligned0 rfl rfl (by decide))) rfl hd) (by simp)) (by simp [WriteClash])
    (SemTestsVolatile.reveal16 (off := 8)) (.f64 rfl)

/-- ... and a volatile store of `__imag__ z = 1.0` is one `VolStep.store`
with an event of the 64 bits of `1.0` at the imaginary part's address,
and a `part` touch. -/
theorem vol_imag_store {a : Act} (r : Ast.Expr) : ∃ m',
    VolStep SemTestsVolatile.L a (.op (.assign (ex (.complexPart true vzLv) SemTestsVolatile.vdblTy) r) dblTy
        [.loc (.blk 0 8 .whole) [], .val (.f64 one64) []]) (SemTestsVolatile.mem 16 imagNan (fixTy vcdTy))
      (.vol true 24 (.mk 64 one64))
      (.val (.f64 one64) [⟨true, 0, 8, 8, false, false, true, .part⟩]) m' := by
  refine ⟨_, .store (c := .flt .f64) (al := 8) (b := 0) (off := 8) (base := 16) rfl rfl noConflict_nil
    (.mk (.blk rfl rfl rfl (by decide) (SemTestsVolatile.aligned0 rfl rfl (by decide))) rfl (by writable_bytes) rfl)
    (by simp [WriteClash]) (.known rfl rfl rfl) (.f64 rfl)⟩

/-- Revealing addresses in a one-block memory only fixes that block's
address. -/
theorem revealMore_one {blk : Block} {m₁ : Mem} (h : Mem.RevealMore (mem1 blk) m₁) :
    ∃ o, m₁ = mem1 { blk with addr := o } := by
  generalize hm : mem1 blk = m at h
  induction h generalizing blk with
  | refl => subst hm; exact ⟨blk.addr, rfl⟩
  | @step m m₁ m₂ b a hr _ ih =>
    subst hm
    cases hr with
    | known => exact ih rfl
    | fresh hb _ _ _ =>
      by_cases h0 : b = 0
      · subst h0
        simp only [mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
        obtain ⟨o, rfl⟩ := ih (blk := { blk with addr := some a }) (by
          simp only [mem1, Mem.update, Mem.mk.injEq, and_true]; funext b'; split <;> simp_all)
        exact ⟨o, rfl⟩
      · simp [mem1, h0] at hb
  | dead hr _ ih =>
    subst hm
    cases hr with
    | @fresh b _ _ _ a hb _ _ _ =>
      by_cases h0 : b = 0
      · subst h0
        simp only [mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
        obtain ⟨o, rfl⟩ := ih (blk := { blk with addr := some a }) (by
          simp only [mem1, Mem.update, Mem.mk.injEq, and_true]; funext b'; split <;> simp_all)
        exact ⟨o, rfl⟩
      · simp [mem1, h0] at hb
    | _ => exact ih rfl

/-- In every such memory, the 16 bytes of block 0 (zero bytes, an
8-aligned writable object with no `const` part) can be loaded and stored
as a `double _Complex`. -/
theorem cplx_access_one (ty : DeclTy) (o : Option Nat)
    (hc : (blk0 ty 16 8 (.object true) .unit none false).constFree = true := by decide +kernel) :
    let m := mem1 { blk0 ty 16 8 (.object true) .unit none false with addr := o }
    (∃ m' v, m.Load (.cplx .f64) 8 (.blk 0 0 .whole) 0 0 m' v ∧ ¬ v.Indet) ∧
      ∃ m', m.Store (.cplx .f64) 8 (.blk 0 0 .whole) (.c64 one64 two64) 0 0 m' := by
  intro m
  have hres : Mem.Resolve m (m.norm (.blk 0 0 .whole)) (Chunk.cplx .f64).size 8 0 0 :=
    .blk rfl rfl rfl (Nat.le_refl 16) fun pl hc => by
      have h := (hc.1.1 0 _ rfl).1
      simp only [Ptr.loc, Mem.locOf, Nat.add_zero]
      simpa [blk0] using h
  have hx : ∀ (l : List Nat), Mem.ExposeFrags m (l.map fun _ => .int 0) m := by
    intro l
    induction l with
    | nil => exact .nil
    | cons _ l ih => exact .other (fun _ _ h => by cases h) ih
  exact ⟨⟨_, _, .mk hres rfl (.cplx (hx (List.range 16)) rfl), by simp [cplxOfBytes, Val.Indet]⟩,
    ⟨_, .mk hres rfl (Block.writableBytes_of_constFree rfl hc _ _) rfl⟩⟩

/-- **A valid volatile complex access is stuck, not undefined**: a read
of a volatile `double _Complex` object, and a store of `1 + 2i` to it,
have no step to `.wrong` (no event yet: outside the domain,
`vol_cplx_outside`; not `RedUB.volCplxLoad`, `volCplxStore`, as a load
and a store exist once any addresses are revealed), outside an `asm`
operand, whose conflicts with the operands evaluated before are
undefined (`Step.asmConflictUB`). -/
theorem vol_cplx_valid_stuck (L : Linked) (E : EnvSpec) (log : List Event) (hT : L.target = T)
    (c : ExprCont) (hasm : ∀ info outs ins res i, c ≠ .asmOp info outs ins res i) (hac : ∀ fp, ¬ c.asmConflict fp) (k : Cont) (a : Act)
    (stk : List Frame) (r : Ast.Expr) :
    ¬ Step L E log (.expr (.op (.conv .lvalue (ex (.var (.local "z")) vcdTy) false false []) cdTy
      [.loc (.blk 0 0 .whole) []]) c k a stk (cObj (fixTy vcdTy) 16)) none .wrong ∧
      ¬ Step L E log (.expr (.op (.assign (ex (.var (.local "z")) vcdTy) r) cdTy
        [.loc (.blk 0 0 .whole) [], .val (.c64 one64 two64) []]) c k a stk (cObj (fixTy vcdTy) 16)) none .wrong := by
  let ks : List RExpr := [.loc (.blk 0 0 .whole) [], .val (.c64 one64 two64) []]
  have mem : ∀ {i : Nat} {q : RExpr} {l : List RExpr}, l[i]? = some q → q ∈ l := fun h =>
    List.mem_of_getElem? h
  have kid : ∀ (q : RExpr) r r' e', q ∈ ks → Plug q r r' e' →
      ¬ RedInSlice L.target (L.enums a.unit) r ∧ ¬ RedUB ⟨L, a⟩ r (cObj (fixTy vcdTy) 16) ∧ ¬ VolRedex L.target (L.enums a.unit) r := by
    intro q r r' e' hq hp
    simp only [ks, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> cases hp <;>
      exact ⟨id, (fun h => by
        cases h with
        | placed _ hin _ => exact hin
        | picked _ _ _ hin _ => exact hin
        | nullptrAccess hn => exact hn
        | bitField _ hb _ => cases hb
        | volObj ha => simp [accessed] at ha
        | volBitField ha => simp [bfAccessed] at ha
        | volVa ha => simp [vaAccessed] at ha
        | volAgg ha => simp [accessed] at ha), id⟩
  have kidOp : ∀ (q : RExpr) n ty kids r' e', q ∈ ks → ¬ Plug q (.op n ty kids) r' e' := by
    intro q n ty kids r' e' hq hp
    simp only [ks, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> cases hp
  have nc : ∀ l : List RExpr, (∀ q ∈ l, q ∈ ks) → ¬ KidsConflict l := by
    rintro l hl ⟨_, _, ki, _, -, hi, -, x, hx, -⟩
    have := hl ki (mem hi)
    simp only [ks, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl <;> cases hx
  have sub1 : ∀ q ∈ [RExpr.loc (.blk 0 0 .whole) []], q ∈ ks := by simp [ks]
  have sub2 : ∀ q ∈ ks, q ∈ ks := fun _ h => h
  have hc : IsCplx L.target vcdTy.ty := by rw [hT]; exact rfl
  have hacc : accessOf L.target (L.enums a.unit) vcdTy = some (.cplx .f64, 8) := by rw [hT]; rfl
  refine ⟨SemTestsFloat.fltCallOut_no_ub L E log (fun _ _ h => by cases h) hasm hac (fun r r' e' hp => ?_)
      (fun n ty kids r' e' hp => ?_)
      (fun n ty kids r' e' hp hn => by
        cases hp with
        | here => first | exact absurd hn.1 (by decide) | (obtain ⟨⟨_, h⟩, -⟩ := hn; cases h)
        | kid hi hp =>
          have h := List.mem_of_getElem? hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl <;> cases hp)
      (fun _ _ _ _ _ _ r' e' hp => ?_) (fun _ _ _ _ _ _ _ _ hp => by
      cases hp with | kid hi hp =>
        have h := List.mem_of_getElem? hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> cases hp) (fun _ _ _ _ _ _ _ _ hp => by
      cases hp with | kid hi hp =>
        have h := List.mem_of_getElem? hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> cases hp)
      (fun r r' e' hp => by
        cases hp with
        | here => exact ⟨fun h => by simp [AtomicRedex, AtomicNodeIn] at h, fun h => by cases h⟩
        | kid hi hp =>
          have h := List.mem_of_getElem? hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          first
            | (rcases h with rfl | rfl <;> cases hp <;> exact ⟨fun h => by simp [AtomicRedex] at h, fun h => by cases h⟩)
            | (subst h; cases hp <;> exact ⟨fun h => by simp [AtomicRedex] at h, fun h => by cases h⟩)),
    SemTestsFloat.fltCallOut_no_ub L E log (fun _ _ h => by cases h) hasm hac (fun r r' e' hp => ?_)
      (fun n ty kids r' e' hp => ?_)
      (fun n ty kids r' e' hp hn => by
        cases hp with
        | here => first | exact absurd hn.1 (by decide) | (obtain ⟨⟨_, h⟩, -⟩ := hn; cases h)
        | kid hi hp =>
          have h := List.mem_of_getElem? hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl <;> cases hp)
      (fun _ _ _ _ _ _ r' e' hp => ?_) (fun _ _ _ _ _ _ _ _ hp => by
      cases hp with | kid hi hp =>
        have h := List.mem_of_getElem? hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> cases hp) (fun _ _ _ _ _ _ _ _ hp => by
      cases hp with | kid hi hp =>
        have h := List.mem_of_getElem? hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> cases hp)
      (fun r r' e' hp => by
        cases hp with
        | here => exact ⟨fun h => by simp [AtomicRedex, AtomicNodeIn] at h, fun h => by cases h⟩
        | kid hi hp =>
          have h := List.mem_of_getElem? hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          first
            | (rcases h with rfl | rfl <;> cases hp <;> exact ⟨fun h => by simp [AtomicRedex] at h, fun h => by cases h⟩)
            | (subst h; cases hp <;> exact ⟨fun h => by simp [AtomicRedex] at h, fun h => by cases h⟩))⟩
  · cases hp with
    | here =>
      refine ⟨fun h => absurd h.2.1 (by decide), fun h => ?_, fun h => h.2.2 hc⟩
      cases h with
      | placed _ hin _ => exact absurd hin.2.1 (by decide)
      | picked _ _ _ hin _ => exact absurd hin.2.1 (by decide)
      | nullptrAccess hn => exact absurd hn.1 (by decide)
      | bitField _ hb _ => cases hb
      | volObj ha hv => simp only [accessed, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨-, rfl, -⟩ := ha; exact absurd hv (by decide)
      | volBitField ha => simp [bfAccessed] at ha
      | volVa ha => simp [vaAccessed] at ha
      | volAgg ha hv => simp only [accessed, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨-, rfl, -⟩ := ha; exact absurd hv (by decide)
      | volCplxLoad _ _ ha hm hno =>
        cases hacc.symm.trans ha
        obtain ⟨o, rfl⟩ := revealMore_one hm
        obtain ⟨m', v, hl, hni⟩ := (cplx_access_one (fixTy vcdTy) o).1
        exact hno ⟨0, 0, m', v, hl, hni, fun ⟨_, h, _⟩ => by cases h⟩
    | kid hi hp => exact kid _ _ _ _ (sub1 _ (mem hi)) hp
  · cases hp with
    | here => exact nc _ sub1
    | kid hi hp => exact absurd hp (kidOp _ _ _ _ _ _ (sub1 _ (mem hi)))
  · cases hp with
    | kid hi hp => exact absurd hp (kidOp _ _ _ _ _ _ (sub1 _ (mem hi)))
  · cases hp with
    | here =>
      refine ⟨fun h => absurd h.2.1 (by decide), fun h => ?_, fun h => h.2.2 hc⟩
      cases h with
      | placed _ hin _ => exact absurd hin.2.1 (by decide)
      | picked _ _ _ hin _ => exact absurd hin.2.1 (by decide)
      | nullptrAccess hn => exact absurd hn.1 (by decide)
      | bitField _ hb _ => cases hb
      | earlyRead hc => simp [compoundLhs] at hc
      | earlyVolObj hc => simp [compoundLhs] at hc
      | volObj ha hv => simp only [accessed, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨-, rfl, -⟩ := ha; exact absurd hv (by decide)
      | volBitField ha => simp [bfAccessed] at ha
      | volVa ha => simp [vaAccessed] at ha
      | volAgg ha hv => simp only [accessed, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨-, rfl, -⟩ := ha; exact absurd hv (by decide)
      | volCplxStore _ _ ha hm hno =>
        cases hacc.symm.trans ha
        obtain ⟨o, rfl⟩ := revealMore_one hm
        obtain ⟨m', hs⟩ := (cplx_access_one (fixTy vcdTy) o).2
        exact hno ⟨0, 0, m', by simp [Val.Indet], noConflict_nil, hs, fun ⟨_, h, _⟩ => by cases h⟩
    | kid hi hp => exact kid _ _ _ _ (mem hi) hp
  · cases hp with
    | here => exact nc _ sub2
    | kid hi hp => exact absurd hp (kidOp _ _ _ _ _ _ (mem hi))
  · cases hp with
    | kid hi hp => exact absurd hp (kidOp _ _ _ _ _ _ (mem hi))

/-- **A valid volatile complex access makes no step**: a read of a
volatile `double _Complex` object, and a store of `1 + 2i` to it, have
no step at all, with or without an event (no event yet: `VolAbi` has
no complex case, and `Red.load`, `Red.assign` take non-volatile
lvalues); with `vol_cplx_valid_stuck`, they are stuck. -/
theorem vol_cplx_no_step (L : Linked) (E : EnvSpec) (log : List Event) (hT : L.target = T)
    (c : ExprCont) (hasm : ∀ info outs ins res i, c ≠ .asmOp info outs ins res i) (hac : ∀ fp, ¬ c.asmConflict fp) (k : Cont) (a : Act)
    (stk : List Frame) (r : Ast.Expr) :
    (¬ ∃ ev s, Step L E log (.expr (.op (.conv .lvalue (ex (.var (.local "z")) vcdTy) false false []) cdTy
      [.loc (.blk 0 0 .whole) []]) c k a stk (cObj (fixTy vcdTy) 16)) ev s) ∧
      ¬ ∃ ev s, Step L E log (.expr (.op (.assign (ex (.var (.local "z")) vcdTy) r) cdTy
        [.loc (.blk 0 0 .whole) [], .val (.c64 one64 two64) []]) c k a stk (cObj (fixTy vcdTy) 16)) ev s := by
  have hc : IsCplx L.target vcdTy.ty := by rw [hT]; exact rfl
  have hva : ∀ m v m' av, ¬ VolAbi L.target (L.enums a.unit) m (.complex .double) v m' av := by
    intro m v m' av h; cases h
  have kidl : ∀ (l : List RExpr) i q, (∀ x ∈ l, ∃ p fp, x = RExpr.loc p fp ∨ ∃ v, x = RExpr.val v fp) → l[i]? = some q →
      ∃ p fp, q = RExpr.loc p fp ∨ ∃ v, q = RExpr.val v fp := fun l i q hl h => hl q (List.mem_of_getElem? h)
  have hl1 : ∀ x ∈ [RExpr.loc (.blk 0 0 .whole) []], ∃ p fp, x = .loc p fp ∨ ∃ v, x = .val v fp := by simp
  have hl2 : ∀ x ∈ [RExpr.loc (.blk 0 0 .whole) [], .val (.c64 one64 two64) []],
      ∃ p fp, x = .loc p fp ∨ ∃ v, x = .val v fp := by simp
  refine ⟨?_, ?_⟩ <;> rintro ⟨ev, s, h⟩
  · have hw := (vol_cplx_valid_stuck L E log hT c hasm hac k a stk r).1
    rcases Classical.em (ev = none ∧ s = .wrong) with ⟨rfl, rfl⟩ | hne
    · exact hw h
    cases h with
    | exprStep _ hp hr =>
      obtain ⟨_, hp⟩ := hp.plug
      cases hp with
      | here =>
        cases hr with
        | load hv | loadNullptr hv | loadAgg hv => exact absurd hv (by decide)
        | defer hs => simp [storeLhs] at hs
        | pendLift _ hi => exact (pend_kid_false (by simp [RExpr.done]) hi).elim
      | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl1 hi <;> cases hp <;> cases hr
    | vol _ hp hv =>
      cases hp with
      | here => cases hv with | load _ _ _ _ _ hab => exact hva _ _ _ _ hab
      | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl1 hi <;> cases hp <;> cases hv
    | call _ hcs =>
      have noCall : ∀ fn args fty gen ty kids r' e', ¬ Plug (.op (.conv .lvalue (ex (.var (.local "z")) vcdTy) false false [])
          cdTy [.loc (.blk 0 0 .whole) []]) (.op (.call fn args fty gen) ty kids) r' e' := by
        intro fn args fty gen ty kids r' e' hp
        cases hp with | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl1 hi <;> cases hp
      cases hcs <;> exact noCall _ _ _ _ _ _ _ _ ‹_›
    | trap _ hp => cases hp with | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl1 hi <;> cases hp
    | volRMW _ hp hv =>
      cases hp with
      | here => cases hv
      | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl1 hi <;> cases hp <;> cases hv
    | volRMWReadConflictUB _ hp hv =>
      cases hp with
      | here => cases hv
      | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl1 hi <;> cases hp <;> cases hv
    | volRMWUB _ hp hv =>
      cases hp with
      | here => exact hv
      | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl1 hi <;> cases hp <;> exact hv
    | asmNext | asmEnter | asmUB | asmVolRMWConflictUB => exact hasm _ _ _ _ _ rfl
    | asmVolRMWConflictTmpsUB _ _ _ hx => exact hac _ hx
    | stmtExprS _ hp _ => cases hp with | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl1 hi <;> cases hp
    | atomic _ hp _ hs =>
      cases hp with
      | here => cases hs
      | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl1 hi <;> cases hp <;> cases hs
    | atomicVol _ hp hs =>
      cases hp with
      | here => cases hs
      | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl1 hi <;> cases hp <;> cases hs
    | alloca _ _ _ hp _ =>
      obtain ⟨_, hp⟩ := plugRet_plug hp
      cases hp with | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl1 hi <;> cases hp
    | allocaUB _ hp _ _ _ =>
      cases hp with | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl1 hi <;> cases hp
    | tmpsEnd h => simp [RExpr.done] at h
    | _ => exact hne ⟨rfl, rfl⟩
  · have hw := (vol_cplx_valid_stuck L E log hT c hasm hac k a stk r).2
    rcases Classical.em (ev = none ∧ s = .wrong) with ⟨rfl, rfl⟩ | hne
    · exact hw h
    cases h with
    | exprStep _ hp hr =>
      obtain ⟨_, hp⟩ := hp.plug
      cases hp with
      | here =>
        cases hr with
        | defer _ _ hi => cases hi <;> exact absurd ‹(ex _ vcdTy).ty.quals.volatile = false› (by decide)
        | pendLift _ hi => exact (pend_kid_false (by simp [RExpr.done]) hi).elim
        | compoundRead hc => simp [compoundLhs] at hc
        | _ => exact absurd ‹(ex _ vcdTy).ty.quals.volatile = false› (by decide)
      | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl2 hi <;> cases hp <;> cases hr
    | vol _ hp hv =>
      cases hp with
      | here => cases hv with | store _ _ _ _ _ _ hab => exact hva _ _ _ _ hab
      | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl2 hi <;> cases hp <;> cases hv
    | call _ hcs =>
      have noCall : ∀ fn args fty gen ty kids r' e', ¬ Plug (.op (.assign (ex (.var (.local "z")) vcdTy) r)
          cdTy [.loc (.blk 0 0 .whole) [], .val (.c64 one64 two64) []]) (.op (.call fn args fty gen) ty kids) r' e' := by
        intro fn args fty gen ty kids r' e' hp
        cases hp with | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl2 hi <;> cases hp
      cases hcs <;> exact noCall _ _ _ _ _ _ _ _ ‹_›
    | trap _ hp => cases hp with | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl2 hi <;> cases hp
    | volRMW _ hp hv =>
      cases hp with
      | here => cases hv
      | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl2 hi <;> cases hp <;> cases hv
    | volRMWReadConflictUB _ hp hv =>
      cases hp with
      | here => cases hv
      | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl2 hi <;> cases hp <;> cases hv
    | volRMWUB _ hp hv =>
      cases hp with
      | here => exact hv
      | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl2 hi <;> cases hp <;> exact hv
    | asmNext | asmEnter | asmUB | asmVolRMWConflictUB => exact hasm _ _ _ _ _ rfl
    | asmVolRMWConflictTmpsUB _ _ _ hx => exact hac _ hx
    | stmtExprS _ hp _ => cases hp with | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl2 hi <;> cases hp
    | atomic _ hp _ hs =>
      cases hp with
      | here => cases hs
      | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl2 hi <;> cases hp <;> cases hs
    | atomicVol _ hp hs =>
      cases hp with
      | here => cases hs
      | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl2 hi <;> cases hp <;> cases hs
    | alloca _ _ _ hp _ =>
      obtain ⟨_, hp⟩ := plugRet_plug hp
      cases hp with | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl2 hi <;> cases hp
    | allocaUB _ hp _ _ _ =>
      cases hp with | kid hi hp => obtain ⟨_, _, rfl | ⟨_, rfl⟩⟩ := kidl _ _ _ hl2 hi <;> cases hp
    | tmpsEnd h => simp [RExpr.done] at h
    | _ => exact hne ⟨rfl, rfl⟩
/-- A read of a whole `double _Complex` object records an access of the
whole object (`TouchKind.whole`), which conflicts with an access of a part
(`part_conflicts`). -/
theorem cplx_load_touch (X : Ctx) (hX : X.L.target = T) :
    ∃ v m', Red X (.op (.conv .lvalue zLv false false []) cdTy [.loc (.blk 0 0 .whole) []]) (cObj (fixTy cdTy) 16)
      (.val v [⟨false, 0, 0, 16, false, false, false, .whole⟩]) m' := by
  have ha : accessOf X.L.target (X.L.enums X.act.unit) zLv.ty = some (.cplx .f64, 8) := by rw [hX]; rfl
  obtain ⟨m', v, hl, hni⟩ := (cplx_access_one (fixTy cdTy) none).1
  exact ⟨v, m', .load rfl ha (.other (by simp) hl fun _ hi => absurd hi hni)
    (fun ⟨_, h, _⟩ => by cases h)⟩

/-- A read of `__real__ z` records an access of a part (`part`), which
conflicts with an access of the whole object (`part_conflicts`) and not
with one of another union member (`union_members_defined`). -/
theorem cplx_part_touch (X : Ctx) (hX : X.L.target = T) :
    ∃ v m', Red X (.op (.conv .lvalue (ex (.complexPart false zLv) dblTy) false false []) dblTy
      [.loc (.blk 0 0 .whole) []]) (cObj (fixTy cdTy) 16) (.val v [⟨false, 0, 0, 8, false, false, true, .part⟩]) m' := by
  have ha : accessOf X.L.target (X.L.enums X.act.unit) (ex (.complexPart false zLv) dblTy).ty = some (.flt .f64, 8) := by rw [hX]; rfl
  have hres : Mem.Resolve (cObj (fixTy cdTy) 16) ((cObj (fixTy cdTy) 16).norm (.blk 0 0 .whole)) (Chunk.flt .f64).size 8 0 0 :=
    .blk rfl rfl rfl (by decide) fun pl hc => by
      have h := (hc.1.1 0 _ rfl).1
      simp only [Ptr.loc, Mem.locOf, Nat.add_zero]
      simpa [blk0] using h
  have hx : ∀ (l : List Nat), Mem.ExposeFrags (cObj (fixTy cdTy) 16) (l.map fun _ => .int 0) (cObj (fixTy cdTy) 16) := by
    intro l
    induction l with
    | nil => exact .nil
    | cons _ l ih => exact .other (fun _ _ h => by cases h) ih
  exact ⟨_, _, .load rfl ha (SemTestsFltCompound.ldv (by simp) (.mk hres rfl (.flt (hx (List.range 8)) rfl))) (fun ⟨_, h, _⟩ => by cases h)⟩

/-- A store to a whole `double _Complex` records a write of the whole
object, and a store to `__real__ z` a write of a part: the footprints
`carith_whole_part_ub` and `carith_part_conflict_ub` start from are the
assignments' own, so `(z = w) + __real__ z` and `z + (__real__ z = 3.0)`
are undefined. -/
theorem cplx_store_touches (X : Ctx) (hX : X.L.target = T) (r : Ast.Expr) :
    (∃ m', Red X (.op (.assign zLv r) cdTy [.loc (.blk 0 0 .whole) [], .val (.c64 one64 two64) []]) (cObj (fixTy cdTy) 16)
      (.val (.c64 one64 two64) ([] ++ [] ++ [⟨true, 0, 0, 16, false, false, false, .whole⟩])) m') ∧
    ∃ m', Red X (.op (.assign (ex (.complexPart false zLv) dblTy) r) dblTy [.loc (.blk 0 0 .whole) [], .val (.f64 three64) []])
      (cObj (fixTy cdTy) 16) (.val (.f64 three64) ([] ++ [] ++ [⟨true, 0, 0, 8, false, false, true, .part⟩])) m' := by
  have ha : accessOf X.L.target (X.L.enums X.act.unit) zLv.ty = some (.cplx .f64, 8) := by rw [hX]; rfl
  have hp : accessOf X.L.target (X.L.enums X.act.unit) (ex (.complexPart false zLv) dblTy).ty = some (.flt .f64, 8) := by rw [hX]; rfl
  have nc : ∀ t : Touch, ¬ WriteClash ([] ++ []) t := by rintro t ⟨x, hx, -⟩; simp at hx
  obtain ⟨m', hs⟩ := (cplx_access_one (fixTy cdTy) none).2
  have hres : Mem.Resolve (cObj (fixTy cdTy) 16) ((cObj (fixTy cdTy) 16).norm (.blk 0 0 .whole)) (Chunk.flt .f64).size 8 0 0 :=
    .blk rfl rfl rfl (by decide) fun pl hc => by
      have h := (hc.1.1 0 _ rfl).1
      simp only [Ptr.loc, Mem.locOf, Nat.add_zero]
      simpa [blk0] using h
  exact ⟨⟨m', .assign rfl ha noConflict_nil hs (nc _)⟩,
    ⟨_, .assign rfl hp noConflict_nil (.mk hres rfl (by writable_bytes) rfl) (nc _)⟩⟩

/-- `__real__ z += 1.5` and `(__imag__ z)++` (a part of `double` format
holding `+0.0`, at offset 0 of block 0): the floating compound
assignment and `++` read and write the part as `part` touches
(`Red.fcompound`, `Red.fincDec` with `touchKind`), so `z + (__real__ z
+= 1.5)` and `z + (__imag__ z)++` conflict as `part_conflicts` shows. -/
theorem cplx_part_update_touches :
    (∃ m', Red SemTests.ctxA (.op (.compoundAssign .add .double (ex (.complexPart false zLv) dblTy)
        (SemTestsFltCompound.rvy dblTy) dblTy .usualArith .assign false) dblTy
        [.loc (.blk 0 0 .whole) [], .val (.f64 SemTestsFltCompound.onePt5d) []]) SemTestsFltCompound.dObj
      (.val (.f64 SemTestsFltCompound.onePt5d)
        ([] ++ [] ++ [⟨false, 0, 0, 8, false, false, true, .part⟩, ⟨true, 0, 0, 8, false, false, true, .part⟩])) m') ∧
    ∃ m', Red SemTests.ctxA (.op (.incDec false true (ex (.complexPart true zLv) dblTy) .double dblTy false) dblTy
        [.loc (.blk 0 0 .whole) []]) SemTestsFltCompound.dObj
      (.val (.f64 0) ([] ++ [⟨false, 0, 0, 8, false, false, true, .part⟩, ⟨true, 0, 0, 8, false, false, true, .part⟩])) m' := by
  have nc : ∀ (f : Footprint) (t : Touch), f = [] → ¬ WriteClash f t := by
    rintro f t rfl ⟨x, hx, -⟩; cases hx
  obtain ⟨m', hs⟩ := SemTestsFltCompound.store_d SemTestsFltCompound.onePt5d
  obtain ⟨m'', hs'⟩ := SemTestsFltCompound.store_d SemTestsFltCompound.one64
  exact ⟨⟨m', .fcompound (a := .f64 0) (z := .f64 SemTestsFltCompound.onePt5d) rfl rfl
      (SemTestsFltCompound.compoundNC_nil _ _) (SemTestsFltCompound.ldv (by simp) SemTestsFltCompound.load_d)
      (.fltToFlt (.inl rfl) rfl rfl rfl rfl (.f64f64 (IEEEFloat.C.convertPermitted_self _))) rfl
      (.f64 rfl (by decide +kernel))
      (.fltToFlt (.inr (.inl rfl)) rfl rfl rfl rfl (.f64f64 (IEEEFloat.C.convertPermitted_self _))) hs
      (nc _ _ rfl)⟩,
    ⟨m'', .fincDec (r := .f64 SemTestsFltCompound.one64) rfl rfl rfl (SemTestsFltCompound.ldv (by simp) SemTestsFltCompound.load_d)
      (.f64 rfl (by decide +kernel)) hs' (nc _ _ rfl)⟩⟩

/-- `__imag__ z = 3.0` (or the store of `(__imag__ z)++`, `Red.fincDec`) on
a `double _Complex z` holding `1 + 2i`: `__imag__ z` is the `double` at
offset 8 (`complexPart_lvalue`), and storing `3.0` there leaves the real
part, so `z` reads back as `1 + 3i`. -/
theorem cplx_imag_store_keeps_real :
    ∃ m₁ m₂ m₃, (cObj (fixTy cdTy) 16).Store (.cplx .f64) 8 (.blk 0 0 .whole) (.c64 one64 two64) 0 0 m₁ ∧
      m₁.Store (.flt .f64) 8 (.blk 0 8 .whole) (.f64 three64) 0 8 m₂ ∧
      ∃ v, m₂.Load (.cplx .f64) 8 (.blk 0 0 .whole) 0 0 m₃ v ∧ v = .c64 one64 three64 := by
  have hnf : ∀ (bs : List AByte) (m : Mem), (∀ b ∈ bs, ∃ v, b = .int v) → Mem.ExposeFrags m bs m := by
    intro bs m h
    induction bs with
    | nil => exact .nil
    | cons b bs ih =>
      obtain ⟨v, rfl⟩ := h b (List.mem_cons_self ..)
      exact .other (fun _ _ h => by cases h) (ih fun b' hb => h b' (List.mem_cons_of_mem _ hb))
  refine ⟨_, _, _, .mk (.blk rfl rfl rfl (by decide) (SemTestsR1.aligned_of _ 0 _ 0 8 rfl (by decide) (by decide)))
      rfl (by writable_bytes) rfl,
    .mk (.blk rfl rfl rfl (by decide) (SemTestsR1.aligned_of _ 0 _ 8 8 rfl (by decide) (by decide))) rfl (by writable_bytes) rfl,
    _, .mk (.blk rfl rfl rfl (by decide) (SemTestsR1.aligned_of _ 0 _ 0 8 rfl (by decide) (by decide))) rfl
      (.cplx (hnf _ _ (by decide +kernel)) rfl), by decide +kernel⟩

/-- At the environment boundary a complex value is as a floating one
(`noAbiTy`, `SemTestsFloat`): returning `1 + 2i` from a function with a
`double _Complex` result to the environment has no step to `.wrong`,
and a call to the environment with a complex argument is a call outside
the domain (`FltCallOut`: stuck, `fltCallOut_no_ub`), unless an argument
cannot be passed (an indeterminate complex value, which stays
undefined). -/
theorem cplx_boundary (L : Linked) (E : EnvSpec) (log : List Event) (u₀ : Nat) (m : Mem) (x : Ast.Expr)
    (hx : x.ty.ty = .complex .double) (fty : FunType) (k : Cont) (a : Act)
    (ha : a.fn.type.ret.ty = .complex .float) (hnr : ¬ L.NoreturnFn a.fn) (hd : a.resDest = none)
    {kids p vs fps b blk} (hk : valsOf kids = some (.ptr p :: vs, fps)) (hnc : NoConflict fps)
    (hn : m.norm p = .blk b 0 .whole) (hb : m.blocks b = some blk) (hal : blk.alive = true)
    (hpass : ∀ v ∈ vs, Passable m v ∧ v ≠ .void)
    (hkd : blk.kind = .function none "f") {h t knr} (hok : ExtCallOK L E m u₀ "f" fty [x.ty.ty] vs h t knr)
    (hpre : ExtPreOK L E log u₀ "f" m [x.ty.ty] vs) {kids' fps'}
    (hk' : valsOf kids' = some ([.ptr p, .mixed (List.replicate 16 .undef)], fps')) :
    ¬ Step L E log (.ret (.c32 one32 two32) k a [] m) none .wrong ∧
      FltCallOut L E log u₀ m #[x] fty kids ∧
      ¬ FltCallOut L E log u₀ m #[x] fty kids' :=
  ⟨SemTestsFloat.retOut_flt_no_ub L E log (by rw [ha]; rfl) (by simp [Passable, Val.Indet]) hnr hd,
    SemTestsFloat.fltCallOut_ext_arg L E log u₀ m x (by rw [hx]; rfl) fty hk hnc hn hb hal hpass hkd hok hpre,
    SemTestsFloat.not_fltCallOut_indet L E log u₀ m #[x] fty hk' ⟨_, List.mem_singleton_self _, by
      simp [Passable, Val.Indet]⟩⟩


/-- **A call in to a function with a complex parameter is outside the
ABI relation's domain**, as one with a `long double` parameter
(`SemTestsFloat.callIn_flt_uncovered`; `DefCovered`: a complex type is
no `abiScalar` until its SysV classes come): its event is
`callInUncovered`, the environment's violation, with operations it
keeps; a `callIn` there is impossible, of any arguments (`CallInShape`),
and no step takes one. The target is asked for in each memory it is
judged in (`CallInMem`, issue #487). -/
theorem callIn_cplx_uncovered (L : Linked) (hT : L.target = T) (E : EnvSpec) (log : List Event)
    {stk m m₁ f ops u d body q} (hops : m.EnvOps (E.area log) ops m₁)
    (ht : ∀ m', CallInMem (E.area log) m ops m' → CallInTarget L m' f u d body)
    (huniq : ∀ m', CallInMem (E.area log) m ops m' →
      ∀ u' d' body', CallInTarget L m' f u' d' body' → u' = u ∧ body' = body)
    (hq : q ∈ body.params.toList) (hl : q.incoming.ty = .complex .double) (args : List AbiVal) (lo top : Nat) :
    EnvViolation L E log stk m (.callInUncovered f ops) ∧ ¬ EnvViolation L E log stk m (.callIn f args ops lo top) ∧
      ∀ s, ¬ Step L E log (.wait stk m) (some (.callIn f args ops lo top)) s := by
  have hnc : ∀ m', CallInMem (E.area log) m ops m' → ∀ u' d' body', CallInTarget L m' f u' d' body' →
      DefCovered L.target (L.comps u') (L.enums u') d'.type body' = false := by
    intro m' hm' u' d' body' h
    obtain ⟨rfl, rfl⟩ := huniq m' hm' u' d' body' h
    simp only [DefCovered, Bool.and_eq_false_iff, List.all_eq_false]
    exact .inr ⟨q, hq, by rw [hl, hT]; simp [show abiScalar T (L.enums u') (.complex .double) = false from rfl]⟩
  have hns : ∀ m', CallInMem (E.area log) m ops m' → ¬ CallInShape L m' f args := by
    rintro m' hm' (hn | ⟨u', d', body', h, hc, -⟩)
    · exact hn ⟨_, _, _, ht m' hm'⟩
    · rw [hnc m' hm' _ _ _ h] at hc; cases hc
  have hnv : ¬ EnvViolation L E log stk m (.callIn f args ops lo top) := by
    rintro (⟨h, -⟩ | ⟨m', h', h, -⟩)
    · exact hns m (.inl rfl) h
    · exact hns m' (.inr h') h
  refine ⟨.inr ⟨m₁, hops, u, d, body, ht m₁ (.inr hops), hnc m₁ (.inr hops) _ _ _ (ht m₁ (.inr hops))⟩, hnv,
    fun s h => ?_⟩
  cases h with
  | callIn _ h hc hops' => rw [hnc _ (.inr hops') _ _ _ h] at hc; cases hc
  | callInVol _ h hc hops' => rw [hnc _ (.inr hops') _ _ _ h] at hc; cases hc
  | callInUB _ h hc hops' => rw [hnc _ (.inr hops') _ _ _ h] at hc; cases hc
  | envBad h => exact hnv h
  | asmBad h => cases h
  | envPlaceUB _ _ hr => obtain ⟨_, _, _, h, hc, -⟩ := hr; rw [hnc _ (.inl rfl) _ _ _ h] at hc; cases hc

/-- A complex argument, parameter or result is passed as any scalar is:
it is passable (`Passable`, which calls and returns require, unless
indeterminate), and its bytes, stored by the parameter's initialisation
or a store (`Mem.encode`), read back as the same value through the
decoding rule (`Decode.cplx`), a NaN part's sign and payload included. -/
theorem cplx_round_trip (m : Mem) :
    Passable m (.c64 one64 0xFFF8000000000001) ∧
      Mem.encode (.cplx .f64) (.c64 one64 0xFFF8000000000001) =
        some ((bytesOfInt 8 one64.toNat ++ bytesOfInt 8 (0xFFF8000000000001 : BitVec 64).toNat).map .int) ∧
      Mem.Decode m (.cplx .f64)
        ((bytesOfInt 8 one64.toNat ++ bytesOfInt 8 (0xFFF8000000000001 : BitVec 64).toNat).map .int) m
        (.c64 one64 0xFFF8000000000001) := by
  refine ⟨by simp [Passable, Val.Indet], rfl, ?_⟩
  have hv : cplxOfBytes .f64 (bytesOfInt 8 one64.toNat ++ bytesOfInt 8 (0xFFF8000000000001 : BitVec 64).toNat) =
      .c64 one64 0xFFF8000000000001 := by decide
  have hx : ∀ (ns : List (BitVec 8)), Mem.ExposeFrags m (ns.map .int) m := by
    intro ns
    induction ns with
    | nil => exact .nil
    | cons n ns ih => exact .other (b := .int n) (fun _ _ h => by cases h) ih
  rw [← hv]
  exact .cplx (hx _) rfl

/-- The calls and returns that pass a complex value to or from the
environment are outside the domain, as a `long double` one's are
(`noAbiTy`; docs/C-SEMANTICS.md, *Complex types*); a `double` one's are
not. The complex types are floating types for `isFltTy`. -/
theorem noAbiTy_complex :
    noAbiTy T (.complex .double) = true ∧ noAbiTy T (.complex .float) = true ∧
      noAbiTy T (.float .double) = false ∧ isFltTy (.complex .double) = true ∧ isFltTy (.complex .float) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The initialisation of a volatile `double _Complex` is not undefined
for want of an event (`Step.initVolUB` does not apply: outside the
domain): its only undefined behaviour is a value that cannot be stored
(`Step.initUB`) or an indeterminate one (`Step.initVolCplxUB`). -/
theorem initVol_cplx_not_ub (L : Linked) (E : EnvSpec) (log : List Event) (hT : L.target = T)
    {v fp b off k a stk m} (h : Step L E log (.expr (.val v fp) (.init b off vcdTy) k a stk m) none .wrong) :
    (¬ ∃ m', m.Initialise (.cplx .f64) 8 (.blk b off .whole) v b off m') ∨ v.Indet := by
  have hacc : accessOf L.target (L.enums a.unit) vcdTy = some (.cplx .f64, 8) := by rw [hT]; rfl
  cases h with
  | initUB ha hi => rw [hacc] at ha; cases ha; exact .inl hi
  | initVolUB _ _ hc _ => exact absurd (by rw [hT]; exact rfl) hc
  | initVolCplxUB _ _ _ hi => exact .inr hi
  | initNullptrUB _ h _ => exact absurd h (by decide)
  | initAggUB h => exact nomatch h
  | exprUBSome hp hu =>
    cases hp
    cases hu with
    | placed _ hin _ => simp [RedInSlice] at hin
    | picked _ _ _ hin _ => simp [RedInSlice] at hin
    | nullptrAccess hn => exact hn.elim
    | bitField _ hb _ => cases hb
    | volObj ha => simp [accessed] at ha
    | volBitField ha => simp [bfAccessed] at ha
    | volVa ha => simp [vaAccessed] at ha
    | volAgg ha => simp [accessed] at ha
  | atomicUB hp hr => cases hp; simp [AtomicRedex] at hr
  | atomicVolUB hp hr => cases hp; simp [AtomicRedex] at hr
  | atomicHitUB hp hr => cases hp; simp [AtomicRedex] at hr
  | atomicUBSome hp hu => cases hp; cases hu
  | exprConflictUB hx => obtain ⟨_, _, _, _, _, hp, -⟩ := hx; cases hp
  | allocaUB _ hp _ _ _ => cases hp
  | _ => first
    | (simp_all; done)
    | (cases ‹Plug (.val v fp) _ _ _› <;> first | (simp_all [RedInSlice, VolRedex]; done) | (cases ‹RedUB _ _ _› <;> first | exact absurd ‹RedInSlice _ (.val v fp)› (by simp [RedInSlice]) | exact ‹NullptrRedex _›))
    | cases ‹CallStep _ _ _ _ _ _ _ _ _ _ _›

/-- `double _Complex x; volatile double _Complex y = *&x;`: initialising a
volatile complex object with an indeterminate value (`.undef`, or the
`.mixed` bytes of an uninitialised object) is undefined
(`Step.initVolCplxUB`), as a volatile complex store of one is
(`vol_cplx_indet_ub`). -/
theorem vol_cplx_init_indet_ub (L : Linked) (E : EnvSpec) (log : List Event) (hT : L.target = T)
    {fp b off k a stk m bs} :
    Step L E log (.expr (.val .undef fp) (.init b off vcdTy) k a stk m) none .wrong ∧
      Step L E log (.expr (.val (.mixed bs) fp) (.init b off vcdTy) k a stk m) none .wrong :=
  have hacc : accessOf L.target (L.enums a.unit) vcdTy = some (.cplx .f64, 8) := by rw [hT]; rfl
  have hc : IsCplx L.target vcdTy.ty := by rw [hT]; exact rfl
  ⟨.initVolCplxUB hacc rfl hc trivial, .initVolCplxUB hacc rfl hc trivial⟩

/-- The implicit zero of a volatile `double _Complex` (`volatile double
_Complex z = {};`'s) has no event (`Step.initZeroVol` does not apply). -/
theorem initZeroVol_cplx_none (L : Linked) (E : EnvSpec) (log : List Event) (hT : L.target = T)
    {b k a stk m ev s} :
    ¬ Step L E log (.stmt .null (.initRest b vcdTy [.zero #[]] k) a stk m) (some ev) s := by
  intro h
  cases h with
  | initZeroVol hsub _ hc =>
    simp only [subobject, Option.some.injEq, Prod.mk.injEq] at hsub
    obtain ⟨-, rfl⟩ := hsub
    exact hc (by rw [hT]; exact rfl)
  | _ => first | contradiction | simp_all

/-! ### The frontend's complex expressions -/

section Frontend

open Lean Elab Tactic

/-- Parse and elaborate a C source: its program, or the identifiers of
its error diagnostics. -/
def parse (src : String) : Except (List String) Ast.Program :=
  let opts : LeanCFrontend.Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

def tyName : Ast.CType → String
  | .float .float => "float"
  | .float .double => "double"
  | .complex .float => "cfloat"
  | .complex .double => "cdouble"
  | .int .int => "int"
  | .int .bool => "_Bool"
  | _ => "?"

/-- The last component of a qualified name. -/
def short (s : String) : String := (s.splitOn ".").getLast!

def fbits : FloatBits → String
  | .binary32 b => s!"f{b.toNat}"
  | .binary64 b => s!"d{b.toNat}"
  | _ => "?"

/-- The shape of an expression: its operators with their kinds, its
conversions with their result types, its constants and parts, and its
variables' reads (`x`). -/
partial def shape (e : Ast.Expr) : String :=
  match e.node with
  | .var _ => "x"
  | .intConst v => s!"{v}"
  | .floatConst b => fbits b
  | .complexConst re im => s!"c({fbits re}, {fbits im})"
  | .complexPart imag x => s!"{if imag then "im" else "re"}({shape x}):{tyName e.ty.ty}"
  | .builtin .complex args _ _ => s!"cmplx({", ".intercalate (args.toList.map shape)})"
  | .conv .lvalue x _ _ _ => s!"lv({shape x})"
  | .conv k x _ _ _ => s!"{short (reprStr k)}({shape x}):{tyName e.ty.ty}"
  | .unary op k a => s!"{short (reprStr op)}.{short (reprStr k)}({shape a})"
  | .logNot a => s!"not({shape a})"
  | .arith op k a b _ => s!"{short (reprStr op)}.{short (reprStr k)}({shape a}, {shape b})"
  | .cmp op k a b _ => s!"{short (reprStr op)}.{short (reprStr k)}({shape a}, {shape b})"
  | .cond c a b => s!"cond({shape c}, {shape a}, {shape b}):{tyName e.ty.ty}"
  | _ => "?"

/-- The shape of the expression `f` returns. -/
def retShape (src : String) : Except String String :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      match ss.toList.findSome? fun | .ret (some e) => some e | _ => none with
      | some e => .ok (shape e)
      | none => .error "no return"
    | _ => .error "no function f with a block body"

def expectShape (src want : String) : TacticM Unit :=
  match retShape src with
  | .ok s => unless s == want do throwError m!"got {s}, want {want}"
  | .error e => throwError m!"{e}"

def expectRejected (src : String) : TacticM Unit :=
  match parse src with
  | .ok _ => throwError m!"accepted"
  | .error _ => pure ()

/-- The usual arithmetic conversions keep each operand's domain (C11
6.3.1.8p1): in `x + z` (`float x`, `double _Complex z`) `x` becomes a
`double`, not a complex value, and the sum is a `complexDouble` one with
a real operand (`mixed_table`); `i * z` (`int i`, `float _Complex z`)
converts `i` to `float` (`int_to_cplx` has the conversion to a complex
type); `w - d` (`float _Complex w`, `double d`) converts `w` to `double
_Complex` (`cplx_to_cplx`). -/
theorem frontend_mixed : True := by
  run_tac do
    expectShape "double _Complex f(float x, double _Complex z) { return x + z; }"
      "add.complexDouble(usualArith(lv(x)):double, lv(x))"
    expectShape "float _Complex f(int i, float _Complex z) { return i * z; }"
      "mul.complexFloat(usualArith(lv(x)):float, lv(x))"
    expectShape "double _Complex f(float _Complex w, double d) { return w - d; }"
      "sub.complexDouble(usualArith(lv(x)):cdouble, lv(x))"
    expectShape "double _Complex f(double x, double _Complex z) { return x / z; }"
      "div.complexDouble(lv(x), lv(x))"
  trivial

/-- `z == 1` converts `1` to `double _Complex` (6.5.9p4: both operands
complex in a comparison; `cmpCplx_zero`), `-z` is a complex negation
(`cneg_zero`), `!z` takes the truth value of `z` (`truth_values`), and
`c ? z : x` (`double x`) converts `x` to `double _Complex`, the type of
the result (6.5.15p5). -/
theorem frontend_ops : True := by
  run_tac do
    expectShape "int f(double _Complex z) { return z == 1; }" "eq.complexDouble(lv(x), usualArith(1):cdouble)"
    expectShape "double _Complex f(double _Complex z) { return -z; }" "neg.complexDouble(lv(x))"
    expectShape "int f(double _Complex z) { return !z; }" "not(lv(x))"
    expectShape "double _Complex f(int c, double _Complex z, double x) { return c ? z : x; }"
      "cond(lv(x), lv(x), usualArith(lv(x)):cdouble):cdouble"
  trivial

/-- `__imag__ z` is an lvalue of type `double`, read by an lvalue
conversion (`complexPart_lvalue`); `2.0i` and `1.5if` are complex
constants with a `+0` real part (`complexConst_double`);
`__builtin_complex(x, y)` pairs its operands (`builtinComplex_pair`). -/
theorem frontend_parts : True := by
  run_tac do
    expectShape "double f(double _Complex z) { return __imag__ z; }" "lv(im(x):double)"
    expectShape "double _Complex f(void) { return 2.0i; }" "c(d0, d4611686018427387904)"
    expectShape "float _Complex f(void) { return 1.5if; }" "c(f0, f1069547520)"
    expectShape "double _Complex f(double x, double y) { return __builtin_complex(x, y); }"
      "cmplx(lv(x), lv(x))"
  trivial

/-- The conversions: a `return` converts as by assignment (`cplx_to_cplx`;
a real value to a complex type, `flt_to_cplx`),
`(double)z` is a cast (`cplx_to_real`), and `(_Bool)z` a `toBool`
(`cplx_to_bool`). -/
theorem frontend_convs : True := by
  run_tac do
    expectShape "float _Complex f(double _Complex z) { return z; }" "assign(lv(x)):cfloat"
    expectShape "double _Complex f(double x) { return x; }" "assign(lv(x)):cdouble"
    expectShape "double f(double _Complex z) { return (double)z; }" "cast(lv(x)):double"
    expectShape "_Bool f(double _Complex z) { return (_Bool)z; }" "toBool(lv(x)):_Bool"
  trivial

/-- The frontend refuses `~z` (GCC's conjugation), `z++`, the ordered
comparisons and `long double _Complex` values. -/
theorem frontend_refused : True := by
  run_tac do
    expectRejected "double _Complex f(double _Complex z) { return ~z; }"
    expectRejected "double _Complex f(double _Complex z) { return z++; }"
    expectRejected "int f(double _Complex z) { return z < z; }"
    expectRejected "long double _Complex f(long double _Complex z) { return z; }"
  trivial

/-- The flat initialiser of the global `x`. -/
def flatOf (src : String) : Except String (List DataItem) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.globals.toList.find? (·.name == "x") with
    | some { init := some i, .. } => .ok i.flat.toList
    | _ => .error "no initialised x"

/-- **`static double _Complex x = 1.0 + 2.0i;` is the two parts' items**,
real first (`init_complex_bytes` has its startup bytes, which a load
reads back as `1 + 2i`, `decode_parts`). -/
theorem frontend_static : True := by
  run_tac do
    match flatOf "static double _Complex x = 1.0 + 2.0i; int f(void) { return 0; }" with
    | .ok items => unless items == [.float64 0x3FF0000000000000, .float64 0x4000000000000000] do
        throwError m!"items {repr items}"
    | .error e => throwError m!"{e}"
  trivial

/-- Whether the right operand of the first assignment statement of `f`,
to a bit-field, takes `bfFromFloat`'s width check. -/
def bfAssignCheck (src : String) : Except String Bool :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      match ss.toList.findSome? fun
          | .expr (.mk (.assign (.mk (.bitField ..) _ _ _) r) _ _ _) => some r
          | _ => none with
      | some r => .ok (bfFromFloat r)
      | none => .error "no assignment to a bit-field"
    | _ => .error "no function f with a block body"

/-- From C source, the conversion `bf_from_cplx` checks: the frontend
gives `s.a = z` (`unsigned a : 3`, `double _Complex z`) the implicit
conversion to the field, whose truncated real part must fit its width
(`bfFromFloat` true: with `z` of real part `8.0` the store is undefined,
6.3.1.4p1, 6.7.2.1p10), and `s.a = (unsigned)z` the explicit cast, after
which the store reduces modulo `2 ^ 3` (`bfFromFloat` false: it stores
0). -/
theorem frontend_bf_from_cplx : True := by
  run_tac do
    let pre := "struct S { unsigned a : 3; } s; "
    match bfAssignCheck (pre ++ "void f(double _Complex z) { s.a = z; }") with
    | .ok true => pure ()
    | r => throwError m!"implicit: {repr r}"
    match bfAssignCheck (pre ++ "void f(double _Complex z) { s.a = (unsigned)z; }") with
    | .ok false => pure ()
    | r => throwError m!"cast: {repr r}"
  trivial

/-- The pinned frontend folds `__builtin_complex` of two constants into a
complex constant, with no builtin left, and keeps the builtin when an
operand is not constant: so `x += (x = 3.0, __real__
__builtin_complex(2.0, 0.0))` has no call's sequencing and is undefined
(C17 6.5.16p3: the operands of `+=` are unsequenced; 6.5p2), while the
form with `y` is defined (`builtinComplex_settles`; docs/C-SEMANTICS.md,
*Complex types*). -/
theorem frontend_builtin_fold : True := by
  run_tac do
    expectShape "double f(void) { return __real__ __builtin_complex(2.0, 0.0); }"
      "re(c(d4611686018427387904, d0)):double"
    expectShape "double f(double y) { return __real__ __builtin_complex(y, 0.0); }"
      "re(cmplx(lv(x), d0)):double"
  trivial

/-- From C source: for `volatile double _Complex z`, the frontend gives
`__imag__ z` the part's type `volatile double` (the operand's
qualifiers), read by an lvalue conversion, so the read is the volatile
scalar access of `vol_imag_read`. -/
theorem frontend_vol_part : True := by
  run_tac do
    match parse "volatile double _Complex z; double f(void) { return __imag__ z; }" with
    | .error ids => throwError m!"rejected: {ids}"
    | .ok p => match p.functions.toList.find? (·.name == "f") with
      | some { body := some { body := .block _ ss, .. }, .. } =>
        match (ss.toList.findSome? fun | .ret (some e) => some e | _ => none : Option Ast.Expr) with
        | some (Ast.Expr.mk (.conv .lvalue (Ast.Expr.mk (.complexPart true _) pt _ _) _ _ _) _ _ _) =>
          unless pt.quals.volatile && pt.ty == .float .double do throwError m!"part type {repr pt}"
        | some e => throwError m!"shape {shape e}"
        | none => throwError m!"no return"
      | _ => throwError m!"no f"
  trivial

/-- The returned expression of `f`. -/
def retExpr (src : String) : Except String Ast.Expr :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      match ss.toList.findSome? fun | .ret (some e) => some e | _ => none with
      | some e => .ok e
      | none => .error "no return"
    | _ => .error "no function f with a block body"

/-- The operand of the first `__real__`/`__imag__` of `e`, under address
and value conversions. -/
partial def partOperand (e : Ast.Expr) : Option Ast.Expr :=
  match e.node with
  | .complexPart _ x => some x
  | .addrOf x => partOperand x
  | .conv _ x _ _ _ => partOperand x
  | _ => none

/-- The lvalue a value conversion reads, under other conversions. -/
partial def readLv (e : Ast.Expr) : Option Ast.Expr :=
  match e.node with
  | .conv .lvalue x _ _ _ => some x
  | .conv _ x _ _ _ => readLv x
  | _ => none

/-- From C source, the forms `isMemberLv` and `isPartLv` recognise
(`lvThrough`) as the frontend gives them: for a packed `s` with `double
_Complex z` at offset 1, the operand of `&__imag__ s.z`, `&__imag__
*&s.z`, `&__imag__ *(&s.z + 0)`, `&__imag__ *((&s.z + 0) + 0)` and
`&__imag__` of `s.z`'s address cast to its own type, `const` or not, is
a member (`complexPart_packed_member`), and the lvalue read by the same
forms of `__real__ z`, and by `(&__real__ z)[0]`, is a part (6.5.3.2p4,
6.5.6p8, 6.3.2.3p2: each designates what `s.z` or `__real__ z` does), as
is `*` of a comma expression whose right operand is such an address and
of a conditional both of whose arms are (`*(c ? &__real__ z : &__imag__
z)`), and of an assignment of such an address (`*(p = &s.z)`, `*(q =
&__real__ z)`: its value is the pointer stored, not a read of `p`).
Through a pointer object (`*p`), a conditional with one arm that is
not (`*(c ? &__real__ z : q)`), or a conversion to another pointed-to
type (`*(long *)&__real__ z`), neither is. -/
theorem frontend_member_part_forms : True := by
  run_tac do
    let pre := "struct __attribute__((packed)) S { char c; double _Complex z; double _Complex w[2]; } s; "
    for (body, want) in [("&__imag__ s.z", true), ("&__imag__ *&s.z", true), ("&__imag__ *(&s.z + 0)", true),
        ("&__imag__ s.w[1]", true), ("&__imag__ s.w[0]", true), ("&__imag__ *(s.w + 1)", true),
        ("&__imag__ ({ &s.z; })[0]", true), ("&__imag__ ({ p; })[0]", false),
        ("&__imag__ *((&s.z + 0) + 0)", true), ("&__imag__ *(const double _Complex *)&s.z", true),
        ("&__imag__ *(double _Complex *)&s.z", true), ("&__imag__ *p", false),
        ("&__imag__ *(p = &s.z)", true), ("&__imag__ *(p = p)", false)] do
      match retExpr (pre ++ s!"const double *f(double _Complex *p) \{ return {body}; }") with
      | .ok e => match partOperand e with
        | some x => unless isMemberLv x == want do throwError m!"{body}: isMemberLv {!want}"
        | none => throwError m!"{body}: no part"
      | .error err => throwError m!"{body}: {err}"
    for (body, want) in [("__real__ z", true), ("*&__real__ z", true), ("*(&__real__ z + 0)", true),
        ("*((&__real__ z + 0) + 0)", true), ("*(const double *)&__real__ z", true), ("*(double *)&__real__ z", true),
        ("(&__real__ z)[0]", true), ("*((void)0, &__real__ z)", true), ("*(c ? &__real__ z : &__imag__ z)", true),
        ("*(c ? &__real__ z : q)", false), ("*(c ? q : &__real__ z)", false), ("*(long *)&__real__ z", false), ("*q", false),
        ("*({ &__real__ z; })", true), ("*({ q; })", false), ("*(q = &__real__ z)", true), ("*(q = q)", false)] do
      match retExpr s!"double f(double _Complex z, double *q, int c) \{ return {body}; }" with
      | .ok e => match readLv e with
        | some x => unless isPartLv x == want do throwError m!"{body}: isPartLv {!want}"
        | none => throwError m!"{body}: no read"
      | .error err => throwError m!"{body}: {err}"
  trivial

end Frontend

/-- The startup bytes of `static double _Complex x = 1.0 + 2.0i;`: the
bytes `decode_parts` reads as `1 + 2i`. -/
theorem init_complex_bytes (L : Linked) (u : Nat) :
    (initItemBytes L u (.float64 one64)).bind (fun a => (initItemBytes L u (.float64 two64)).map (a ++ ·)) =
      some (([0, 0, 0, 0, 0, 0, 0xF0, 0x3F, 0, 0, 0, 0, 0, 0, 0, 0x40] : List (BitVec 8)).map .int) := by
  simp only [initItemBytes]; decide

/-- A `double _Complex` parameter is bound as any scalar is
(`BindParams`): 16 bytes, its chunk, aligned to 8, the argument
unchanged. -/
theorem bind_complex_param (v : Val) :
    sizeOf T #[] cdTy.ty = some 16 ∧ accessOf T #[] cdTy = some (.cplx .f64, 8) ∧
      entryVal T #[] cdTy.ty cdTy.ty v = v := by
  refine ⟨rfl, rfl, ?_⟩
  cases v <;> rfl

def Lx : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [] }

def pCd : Param := { var := { name := "z", type := cdTy, align := 8, loc := default }, incoming := cdTy }

/-- **A complex argument through an internal call**: binding `double
_Complex z` of a callee to `1 + 2i` (`BindParams`, as `CallStep.internal`
does) allocates its object (block 0) and stores both parts; reading `z`
there (`Mem.Load`) gives `1 + 2i` back, each part where it was; and
returning `1 + 2i` from a function whose result is not returned in
memory to an
internal caller (`Step.retInternal`) plugs it
into the caller's hole unchanged. -/
theorem cplx_param_call (d : FunctionDecl) (body : FunctionBody) (E : EnvSpec) (log : List Event)
    (k : Cont) (a : Act) (c : ExprCont) (k' : Cont) (a' : Act) (stk : List Frame) (m : Mem)
    (hrm : retInMem Lx.target (Lx.comps a.unit) (Lx.enums a.unit) a.fn.type.ret.ty = false) :
    (∃ a₁ m₁, BindParams Lx (Act.start 0 d body) Mem.empty [pCd] [.c64 one64 two64] a₁ m₁ [0] ∧
      m₁.Load (.cplx .f64) 8 (.blk 0 0 .whole) 0 0 m₁ (.c64 one64 two64)) ∧
      Step Lx E log (.ret (.c64 one64 two64) k a (.internal (.hole []) c k' a' :: stk) m) none
        (.expr (.val (.c64 one64 two64) []) c k' a' stk (m.freeAll k.scopes)) := by
  refine ⟨?_, .retInternal hrm (by simp [Passable, Val.Indet]) .here⟩
  have hc : Mem.Consistent (Mem.empty.alloc 16 8 (Lx.declTy 0 cdTy) (.object true) .unit false).1 (fun _ => 16) := by
    refine ⟨fun b bk hb => ?_, fun b b' bk bk' hne hb hb' _ _ => ?_, fun c hc => by
      simp [Mem.alloc, Mem.update, Mem.empty] at hc⟩
    · by_cases h0 : b = 0
      · subst h0
        simp only [Mem.alloc, Mem.update, Mem.empty, ↓reduceIte, Option.some.injEq] at hb; subst hb
        exact ⟨by decide, by decide, by decide, fun a ha => by cases ha⟩
      · simp [Mem.alloc, Mem.update, Mem.empty, h0] at hb
    · by_cases h0 : b = 0
      · by_cases h1 : b' = 0
        · exact absurd (h0.trans h1.symm) hne
        · simp [Mem.alloc, Mem.update, Mem.empty, h1] at hb'
      · simp [Mem.alloc, Mem.update, Mem.empty, h0] at hb
  refine ⟨_, _, .cons rfl rfl ⟨_, hc⟩ (.mk (.blk rfl rfl rfl (Nat.le_of_ble_eq_true rfl) ?al) rfl rfl) .nil, ?_⟩
  case al => intro pl hc; exact (hc.1.1 0 _ rfl).1
  have hx : ∀ (m : Mem) (ns : List (BitVec 8)), Mem.ExposeFrags m (ns.map .int) m := by
    intro m ns
    induction ns with
    | nil => exact .nil
    | cons n ns ih => exact .other (b := .int n) (fun _ _ h => by cases h) ih
  have hv : cplxOfBytes .f64 (bytesOfInt 8 one64.toNat ++ bytesOfInt 8 two64.toNat) = .c64 one64 two64 := by
    decide
  refine .mk (.blk rfl rfl rfl (Nat.le_of_ble_eq_true rfl) fun pl hc => (hc.1.1 0 _ rfl).1) rfl ?_
  rw [← hv]
  exact .cplx (by exact hx _ (bytesOfInt 8 one64.toNat ++ bytesOfInt 8 two64.toNat)) rfl

/-- `double _Complex cid(double _Complex z) { ... }`, the only function
of the only unit, as block 0. -/
def cdFnTy : FunType := .mk cdTy [cdTy] false true

def cidBody : FunctionBody := { params := #[pCd], locals := #[], body := .ret none }

def cidFd : FunctionDecl :=
  { name := "cid", symbol := "cid", type := cdFnTy, linkage := .external, definition := .external,
    isInline := false, noreturn := false, body := some cidBody, loc := default }

def unitC : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[cidFd]

def LC : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitC] }

def actC : Act := Act.start 0 cidFd cidBody

def mF : Mem :=
  { blocks := fun b => if b = 0 then some (blk0 .untyped 1 1 (.function (some 0) "cid") .unit none false) else none,
    next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

def callC : ExprNode :=
  .call (ex (.var (.global "cid")) (.mk (.function cdFnTy) {} none)) #[ex (.var (.local "w")) cdTy] cdFnTy false

/-- **Variadic definitions of the units** (`CallStep.internalVa`): a
complex result is allowed (its premise excludes only structure and union
results, and `vaLayout` places an empty list of variadic arguments), so
`double _Complex f(int n, ...)` called as `f(0)` enters and returns as a
non-variadic call does on x86-64; a complex argument is not, named or
variadic: neither `vaFixed` (for a named one) nor `vaLayout` (for a
variadic one; the case this theorem checks) has a place for it
(`vaClass`), so `CallStep.internalVa` does not step, and `VaCallOut` (outside the
domain, not `Step.callUB`) covers `f(0, z)` whether or not `f` reads
it. -/
theorem cplx_va_paths (u gp fo o : Nat) (v : Val) :
    (∀ c, (CType.complex .double) ≠ .composite c) ∧ vaLayout T gp fo o (vaArgsOf u [] []) = some ([], o) ∧
      vaClass T (.complex .double) = none ∧ vaLayout T gp fo o (vaArgsOf u [.complex .double] [v]) = none :=
  ⟨(fun _ h => nomatch h), rfl, rfl, rfl⟩

namespace VaCplx
open SemTestsVarargs

/-- `double _Complex f(int n, ...) { return; }`, SemTestsVarargs' `f`
with a complex result. -/
def fVC : FunType := .mk cdTy [intTy] true true
def fdVC : FunctionDecl := { fdV with type := fVC }
def LVC : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ unitV with functions := #[fdVC] }] }
def callFC (a : Ast.Expr) : ExprNode := .call (exI (.var (.global "f"))) #[exI (.intConst 1), a] fVC false

/-- **A variadic definition returning a complex value is entered** on
x86-64 (`CallStep.internalVa`, as `SemTestsVarargs.call_va_enters`):
`f(1, 5)` steps into `f`'s body with the frame and the `int` 5 laid out. -/
theorem cplx_va_ret_enters (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ∃ s k' a' stk', CallStep LVC E log (.op (callFC (exI (.intConst 5))) cdTy
        [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 1) [], .val (.int 5) []]) c k actNo stk SemTestsVarargs.mF none
        (.stmt s k' a' stk' SemTestsVarargs.mE) ∧ a'.va = some ⟨2, 3, 8, vaGpEnd, 0⟩ := by
  have hout : ∀ (m : Mem), m = (SemTestsVarargs.mF.alloc 4 4 (LVC.declTy 0 intTy) (.object true) .unit false).1 ∨ m = ((SemTestsVarargs.mN.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc 1 16 .untyped (.object true) .unit false).1 →
      ∀ b, 4 ≤ b → m.blocks b = none := by
    rintro m (rfl | rfl) b hb <;>
    · have h₀ : b ≠ 0 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 0 by omega) b hb
      have h₁ : b ≠ 1 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 1 by omega) b hb
      have h₂ : b ≠ 2 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 2 by omega) b hb
      have h₃ : b ≠ 3 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 3 by omega) b hb
      simp [Mem.alloc, Mem.update, SemTestsVarargs.mN, SemTestsVarargs.mF, Mem.commit, h₀, h₁, h₂, h₃]
  refine ⟨_, _, _, _, .internalVa (p := .blk 0 0 .whole) (b := 0) (u := 0) (sym := "f") (d := fdVC) (body := bodyV)
    (gp := 8) (o := 0) (lay := layF) (osz := 0) (m' := SemTestsVarargs.mN)
    .here rfl (noConflict_nil3) rfl rfl rfl rfl rfl rfl (fun _ h => nomatch h) (Linked.compatTy_none (by decide))
    (.cons (.inl (Linked.compatTy_none rfl)) (.extra rfl)) (by simp [Passable, Val.Indet])
    (.cons (v := .int 1) rfl rfl ⟨_, consistent_fin _ 4 (by decide) rfl (hout _ (.inl rfl)) (by decide)⟩
      (.mk (.blk rfl rfl rfl (by decide) (aligned_of rfl (by decide) (by decide))) rfl rfl) .nil)
    rfl rfl ⟨_, consistent_fin _ 4 (by decide) rfl (hout _ (.inr rfl)) (by decide)⟩ rfl, rfl⟩

/-- The activation of the variadic `f` above, entered (`cplx_va_ret_enters`). -/
def actVC : Act := { SemTestsVarargs.actNo with fn := fdVC, va := some ⟨2, 3, 8, vaGpEnd, 0⟩ }

/-- **A complex result of a variadic definition reaches its caller**:
`return z;` in `f`'s activation, with `z` equal to `1 + 2i`, returns the
value (`Step.retV`: not `.void`), and the return into an internal caller
(`Step.retInternal`) fills the caller's hole with `1 + 2i`, both parts
unchanged, the activation's blocks (the variadic areas among them) ending
(`freeAll`). -/
theorem cplx_va_ret (E : EnvSpec) (log : List Event) (k : Cont) (c : ExprCont) (k' : Cont) (a' : Act)
    (stk : List Frame) (m : Mem) :
    Step LVC E log (.expr (.val (.c64 one64 two64) []) .ret k actVC (.internal (.hole []) c k' a' :: stk) m) none
        (.ret (.c64 one64 two64) k actVC (.internal (.hole []) c k' a' :: stk) m) ∧
      Step LVC E log (.ret (.c64 one64 two64) k actVC (.internal (.hole []) c k' a' :: stk) m) none
        (.expr (.val (.c64 one64 two64) []) c k' a' stk (m.freeAll k.scopes)) :=
  ⟨.retV (fun h => nomatch h), .retInternal rfl (by simp [Passable, Val.Indet]) .here⟩

/-- The returned expression of `double _Complex f(int n, ...) { return
__builtin_complex(1.0, 2.0); }`, as the frontend gives it, folded to a
complex constant (`frontend_va_cplx_ret`, `frontend_builtin_fold`). -/
def cRet : Ast.Expr := .mk (.complexConst (.binary64 one64) (.binary64 two64)) cdTy .rvalue default

open Lean Elab Tactic in
/-- **The frontend's variadic definition returning a complex value**:
`double _Complex f(int n, ...) { return __builtin_complex(1.0, 2.0); }`
is variadic, of result type `double _Complex`, and its body returns the
complex constant `cRet` (the folded builtin). -/
theorem frontend_va_cplx_ret : True := by
  run_tac do
    let src := "double _Complex f(int n, ...) { return __builtin_complex(1.0, 2.0); }"
    match parse src with
    | .error ids => throwError m!"rejected: {ids}"
    | .ok p => match p.functions.toList.find? (·.name == "f") with
      | some d => unless d.type.variadic && d.type.ret.ty == .complex .double do throwError m!"f: type"
      | none => throwError "no f"
    match retExpr src with
    | .ok e => unless e.node == cRet.node && e.ty.ty == cRet.ty.ty do throwError m!"return: not the constant 1 + 2i"
    | .error err => throwError m!"{err}"
  trivial

/-- **From `return __builtin_complex(1.0, 2.0);` to the caller**: in the variadic `f`'s
activation, the `return` evaluates its expression (`Step.retSome`), the
constant to `1 + 2i` (`Red.complexConst`), which is returned (`Step.retV`)
and fills the internal caller's hole with both parts unchanged, the
activation's blocks, its variadic areas among them, ending
(`Step.retInternal`, `freeAll`). -/
theorem cplx_va_ret_parsed (E : EnvSpec) (log : List Event) (k : Cont) (c : ExprCont) (k' : Cont) (a' : Act)
    (stk : List Frame) (m : Mem) :
    let st := Frame.internal (.hole []) c k' a' :: stk
    Step LVC E log (.stmt (.ret (some cRet)) k actVC st m) none (.expr (.src cRet) .ret k actVC st m) ∧
      Step LVC E log (.expr (.src cRet) .ret k actVC st m) none (.expr (.val (.c64 one64 two64) []) .ret k actVC st m) ∧
      Step LVC E log (.expr (.val (.c64 one64 two64) []) .ret k actVC st m) none (.ret (.c64 one64 two64) k actVC st m) ∧
      Step LVC E log (.ret (.c64 one64 two64) k actVC st m) none
        (.expr (.val (.c64 one64 two64) []) c k' a' stk (m.freeAll k.scopes)) :=
  ⟨.retSome,
    .exprStep (by rintro ⟨_, _, _, _, _, hp, _⟩; cases hp) (by simp only [PlugRed, RExpr.isBuiltin]; exact .here)
      (.complexConst rfl rfl (by decide)),
    .retV (fun h => nomatch h), .retInternal rfl (by simp [Passable, Val.Indet]) .here⟩

/-- **A complex variadic argument is outside the domain, not undefined**
(`VaCallOut`, so `Step.callUB` does not apply; `vaCallOut_no_ub`):
`f(1, z)` would enter `f` (which may well not read it) but for the
complex value, which has no layout (`vaClass`), as for the `long double`
of `call_va_long_double_out`. -/
theorem cplx_va_arg_out :
    VaCallOut LV 0 SemTestsVarargs.mF #[exI (.intConst 1), .mk (.intConst 0) cdTy .rvalue default] fV
      [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 1) [], .val (.c64 one64 two64) []] :=
  ⟨_, _, _, _, _, _, 0, "f", fdV, bodyV, rfl, noConflict_nil3, rfl, rfl, rfl, by simp [Passable, Val.Indet], rfl, rfl,
    rfl, Linked.compatTy_none (by decide), .cons (.inl (Linked.compatTy_none rfl)) (.extra rfl),
    let ⟨a', bs, h⟩ := bind_n; ⟨a', SemTestsVarargs.mN, bs, h⟩, .inr (.inr (.inl (by decide)))⟩

end VaCplx

/-- **An internal call with a complex signature**: `cid(w)`, with `w`
equal to `1 + 2i`, steps silently into `cid`'s body (`CallStep.internal`):
the call's type is compatible with the definition's (`Linked.CompatTy`,
`tyCompatIn` on `double _Complex`), the argument with the parameter's
type (`ArgsOK`), and the parameter `z` is allocated (block 1) and bound
to `1 + 2i`. -/
theorem cplx_call_enters (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ∃ a' m', Step LC E log (.expr (.op callC cdTy [.val (.ptr (.blk 0 0 .whole)) [], .val (.c64 one64 two64) []])
        c k actC stk mF) none (.stmt cidBody.body (.endBlock [1] .stop) a' (.internal (.hole []) c k actC :: stk) m') ∧
      a'.locals "z" = some 1 := by
  have hc : Mem.Consistent (mF.alloc 16 8 (LC.declTy 0 cdTy) (.object true) .unit false).1 (fun b => if b = 0 then 8 else 16) := by
    refine ⟨fun b bk hb => ?_, fun b b' bk bk' hne hb hb' _ _ => ?_, fun c hc => by
      simp [Mem.alloc, Mem.update, mF] at hc⟩
    · by_cases h0 : b = 0
      · subst h0
        simp only [Mem.alloc, Mem.update, mF, show (0 : Nat) ≠ 1 by decide, ↓reduceIte, Option.some.injEq] at hb
        subst hb
        exact ⟨by decide, by decide, by decide, fun a ha => by cases ha⟩
      · by_cases h1 : b = 1
        · subst h1
          simp only [Mem.alloc, Mem.update, mF, ↓reduceIte, Option.some.injEq] at hb
          subst hb
          exact ⟨by decide, by decide, by decide, fun a ha => by cases ha⟩
        · simp [Mem.alloc, Mem.update, mF, h0, h1] at hb
    · have hb0 : ∀ x bk, (mF.alloc 16 8 (LC.declTy 0 cdTy) (.object true) .unit false).1.blocks x = some bk → x = 0 ∨ x = 1 := by
        intro x bk h
        by_cases h0 : x = 0
        · exact .inl h0
        · by_cases h1 : x = 1
          · exact .inr h1
          · simp [Mem.alloc, Mem.update, mF, h0, h1] at h
      rcases hb0 _ _ hb with rfl | rfl <;> rcases hb0 _ _ hb' with rfl | rfl
      · exact absurd rfl hne
      · left
        simp only [Mem.alloc, Mem.update, mF, show (0 : Nat) ≠ 1 by decide, ↓reduceIte, Option.some.injEq] at hb
        subst hb; decide
      · right
        simp only [Mem.alloc, Mem.update, mF, show (0 : Nat) ≠ 1 by decide, ↓reduceIte, Option.some.injEq] at hb'
        subst hb'; decide
      · exact absurd rfl hne
  have hal : ((mF.alloc 16 8 (LC.declTy 0 cdTy) (.object true) .unit false).1).Aligned (.blk 1 0 .whole) 8 := fun pl hc' => by
    have h := (hc'.1.1 1 _ rfl).1
    simpa [Mem.locOf] using h
  refine ⟨_, _, .call (by first | exact SemTestsR1.noExprConflict_vals _ _ _ (by simp) | trivial)
    (.internal (p := .blk 0 0 .whole) (b := 0) (u := 0) (sym := "cid") .here rfl noConflict_nil rfl rfl rfl rfl rfl rfl
      (Linked.compatTy_none (by decide))
      (.cons (.inl (Linked.compatTy_none rfl)) .nil) (by simp [Passable, Val.Indet]) rfl rfl
      (.cons (v := .c64 one64 two64) rfl rfl ⟨_, hc⟩ (.mk (.blk rfl rfl rfl (by decide) hal) rfl rfl) .nil))
    (by simp [RExpr.rmwOpen, rmwOpenList, heldRead]), rfl⟩

/-- A compound literal's store into a complex subobject is a write of a
whole complex object (`Red.litStore`, `touchKind`), so it meets an
unsequenced access of a part of the object (`Touch.Same`). -/
theorem lit_cplx_store_whole :
    ∃ m', Red (SemTestsCompLit.XL cdTy)
      (.op (SemTestsCompLit.litN #[.store #[] SemTestsCompLit.seven]) cdTy [.val .void [], .val (.c64 three64 z64) []])
      (SemTestsCompLit.litMem cdTy 16)
      (.op (SemTestsCompLit.litN ⟨[]⟩) cdTy [.val .void [⟨true, 0, 0, 16, true, false, false, .whole⟩]]) m' :=
  ⟨_, .litStore (c := .cplx .f64) (al := 8) rfl rfl rfl rfl rfl rfl rfl
    (.mk (.blk rfl rfl rfl (by decide) (SemTestsR1.aligned_of _ 0 _ 0 8 rfl (by decide) (by decide))) rfl rfl)
    SemTestsCompLit.slots_nil⟩

/-- A compound literal's zero step over a complex subobject (the GNU
empty initialiser `(float _Complex){}`; C17 6.7.9p11 asks a scalar's
initialiser for one expression, and the frontend gives a zero step for
it) is one write of the whole complex object
(`Red.litZero`, `zeroWrites`), as its store would be, not one per byte:
so for `union U { float _Complex z; unsigned long bits; }` it is not to
the same object as a read of `bits` over the same bytes (`Touch.Same`),
as `(u.z = 0) + u.bits` is not. -/
theorem lit_cplx_zero_whole :
    Red (SemTestsCompLit.XL cfTy) (.op (SemTestsCompLit.litN #[.zero #[]]) cfTy
        [.val .void [], SemTestsCompLit.op1 cfTy])
        (SemTestsCompLit.litMem cfTy 8)
        (.op (SemTestsCompLit.litN ⟨[]⟩) cfTy [.val .void [⟨true, 0, 0, 8, true, false, false, .whole⟩]])
        ((SemTestsCompLit.litMem cfTy 8).update 0
          (Mem.setBytes (SemTestsCompLit.litBlk cfTy 8 (fun _ => .undef)) 0 (List.replicate 8 (.int 0)))) ∧
      ¬ Touch.Same ⟨true, 0, 0, 8, true, false, false, .whole⟩ ⟨false, 0, 0, 8, false, false, false, .plain⟩ :=
  ⟨.litZero (n := 8) (off := 0) (sty := cfTy) (fp := []) (b := 0) (blk := SemTestsCompLit.litBlk cfTy 8 (fun _ => .undef))
      rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl
      ⟨4, rfl, SemTestsR1.aligned_of _ 0 _ _ _ rfl (by decide) (by decide)⟩ SemTestsCompLit.slots_nil,
    by unfold Touch.Same; decide⟩

/-- The zero step over a nested array of complex objects, a `float
_Complex [2][2]` at offset 8 (32 bytes), writes each of its four
complex objects whole, at their 8-byte stride (`zeroWrites`,
`cplxElemSize`). -/
theorem lit_cplx_zero_nested :
    zeroWrites T (.array (.mk (.array cfTy (.fixed 2)) {} none) (.fixed 2)) 0 8 32 =
      [⟨true, 0, 8, 8, true, false, false, .whole⟩, ⟨true, 0, 16, 8, true, false, false, .whole⟩,
        ⟨true, 0, 24, 8, true, false, false, .whole⟩, ⟨true, 0, 32, 8, true, false, false, .whole⟩] := by
  decide

/-- An lvalue statement expression whose value is `__real__ z` is an
access of a part (`touchKind`, `isPartLv`), as `__real__ z` is: so `(z
= w) + ({ __real__ z; })` is undefined (6.5p2) as `(z = w) + __real__ z`
is. -/
theorem stmtExpr_part_touch (loc : LeanCFrontend.SrcPos) :
    touchKind (.flt .f64) (.mk (.stmtExpr #[] #[] (some (ex (.complexPart false zLv) dblTy))) dblTy .lvalue loc)
      = .part := rfl

/-- `*&__real__ z` is an access of a part too (`isPartLv`; `*&E` is `E`,
C11 6.5.3.2p4 and its footnote), so `(z = w) + *&__real__ z` is undefined
(6.5p2) as `(z = w) + __real__ z` is. -/
theorem derefAddr_part_touch :
    touchKind (.flt .f64) (ex (.deref (ex (.addrOf (ex (.complexPart false zLv) dblTy)) (.mk (.pointer dblTy) {} none))
      false) dblTy) = .part := rfl

/-- The implicit conversion of a complex value to a bit-field's declared
type (the frontend's `.assign` conversion, of `u.a = z` or an
initialiser, for `unsigned a : 3`) converts its real part as a real
floating value would be (C17 6.3.1.7p2), to the field itself (6.7.2.1p10):
it is undefined unless the truncated real part fits (6.3.1.4p1;
`bfFromFloat`, so `Red.bfAssign` and `Step.initBFV` check it). An explicit
cast (`(unsigned)z`) converts to its own type first, and then reduces
modulo `2 ^ width`. -/
theorem bf_from_cplx :
    bfFromFloat (ex (.conv .assign zLv false false []) (.mk (.int .uint) {} none)) = true ∧
      bfFromFloat (ex (.conv .cast zLv false false []) (.mk (.int .uint) {} none)) = false := ⟨rfl, rfl⟩

/-- **The store of a complex value to a bit-field checks the width**
(`bf_from_cplx` at the store): for `int a : 3` (`SemTestsBitfields`'
`s.a`), `s.a = z` with `z` of real part `8.0` (the operand converted to
`int` by the implicit `.assign` conversion, so `8`) is undefined
(6.3.1.4p1, 6.7.2.1p10: the field is the conversion's type), while `s.a
= (int)z` (an explicit cast to `int` first) stores 8 modulo `2 ^ 3`, so
`0` (`Red.bfAssign`). The run-time initialisation takes the same check,
`Step.initBF` carrying `bfFromFloat` of the initialiser to
`Step.initBFV`. -/
theorem bf_assign_cplx :
    RedUB SemTestsBitfields.X (.op (.assign (SemTestsBitfields.fE 0 0 SemTests.intTy)
        (ex (.conv .assign zLv false false []) SemTests.intTy)) SemTests.intTy
        [SemTestsBitfields.bfL 0 0 SemTests.intTy (.blk 0 0 .whole), .val (.int 8) []]) (SemTestsBitfields.memB SemTestsBitfields.gccS1) ∧
      ∃ m', Red SemTestsBitfields.X (.op (.assign (SemTestsBitfields.fE 0 0 SemTests.intTy)
        (ex (.conv .cast zLv false false []) SemTests.intTy)) SemTests.intTy
        [SemTestsBitfields.bfL 0 0 SemTests.intTy (.blk 0 0 .whole), .val (.int 8) []]) (SemTestsBitfields.memB SemTestsBitfields.gccS1)
        (.val (.int 0) (bfFoot SemTestsBitfields.bfA true 0 0)) m' := by
  refine ⟨.bitField .refl (.assign rfl rfl) ?_, ⟨_, Red.bfAssign (bty := SemTests.intTy)
    (blk := SemTestsBitfields.blkB SemTestsBitfields.gccS1) rfl
    (SemTestsBitfields.bfAt 0 0 SemTestsBitfields.bfA SemTestsBitfields.s1Members[0]! .int SemTestsBitfields.gccS1 true
      rfl rfl rfl rfl)
    rfl (by bf_writable) (fun h => nomatch h) noConflict_nil
    (Mem.BFWrite.mk (fill := [0]) rfl (SemTestsBitfields.exposeFrags_ints _ _ rfl) rfl rfl) (by decide)⟩⟩
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => have hm := List.mem_of_getElem? hi; simp [SemTestsBitfields.bfL] at hm
  | bfAssign _ hat _ _ hf =>
    obtain ⟨mb, _, _, hm, hbf, _, _, hr⟩ := hat
    cases hr
    have e : memberOf (SemTestsBitfields.X.L.comps SemTestsBitfields.X.act.unit) 0 0 =
      some SemTestsBitfields.s1Members[0]! := rfl
    rw [e] at hm; cases hm; cases hbf
    exact absurd (hf rfl) (by decide)
  | bfAssignIndet _ _ _ _ hi => simp [bfIndetVal] at hi

/-- The initialiser `z` of `int a:3` (`double _Complex z = 8 + 1i`),
converted implicitly to the field's declared type, and `(int)z`, the
cast first. -/
def czA : Ast.Expr := ex (.conv .assign zLv false false []) SemTests.intTy
def czC : Ast.Expr := ex (.conv .cast zLv false false []) SemTests.intTy

/-- **A complex initialiser of a declared bit-field must fit the field**
(6.3.1.7p2, 6.3.1.4p1; `Step.initStoreBF`, `initBFV`, `initBFUB`): `struct
S1 s = { .a = z };` with `z = 8 + 1i` evaluates `z` for a write that must
fit `int a:3`, where 8 does not: undefined. With the cast first, `{ .a =
(int)z }`, the converted 8 is stored reduced modulo 8, as 0. -/
theorem init_bf_cplx (E : EnvSpec) (log : List Event) (k : Cont) :
    Step SemTestsBitfields.X.L E log
        (.stmt .null (.initRest 0 SemTestsBitfields.s1Ty [.store #[.member 0 0] czA] k) SemTestsBitfields.actS []
          (SemTestsBitfields.memB []))
        none (.expr (.src czA) (.initBF 0 0 SemTestsBitfields.bfA true) (.initRest 0 SemTestsBitfields.s1Ty [] k)
          SemTestsBitfields.actS [] (SemTestsBitfields.memB [])) ∧
      Step SemTestsBitfields.X.L E log (.expr (.val (.int 8) []) (.initBF 0 0 SemTestsBitfields.bfA true) k
        SemTestsBitfields.actS [] (SemTestsBitfields.memB [])) none .wrong ∧
      Step SemTestsBitfields.X.L E log
        (.stmt .null (.initRest 0 SemTestsBitfields.s1Ty [.store #[.member 0 0] czC] k) SemTestsBitfields.actS []
          (SemTestsBitfields.memB []))
        none (.expr (.src czC) (.initBF 0 0 SemTestsBitfields.bfA false) (.initRest 0 SemTestsBitfields.s1Ty [] k)
          SemTestsBitfields.actS [] (SemTestsBitfields.memB [])) ∧
      Step SemTestsBitfields.X.L E log (.expr (.val (.int 8) []) (.initBF 0 0 SemTestsBitfields.bfA false) k
        SemTestsBitfields.actS [] (SemTestsBitfields.memB [])) none
        (.stmt .null k SemTestsBitfields.actS [] (SemTestsBitfields.afterStore [] SemTestsBitfields.bfA 8 [0])) :=
  ⟨.initStoreBF rfl, (SemTestsBitfields.bf_init_float E log k).2.1, .initStoreBF rfl,
    (SemTestsBitfields.bf_init_float E log k).2.2.2⟩

/-- **A complex initialiser of a compound literal's bit-field must fit
the field** (`Red.litStoreBF`, `RedUB.litStoreBFUB`): `(struct bfs){.a =
z}` with `z = 8 + 1i` has no write (8 does not fit `int a:3`), while
`(struct bfs){.a = (int)z}` stores 8 reduced modulo 8, as 0. -/
theorem lit_bf_cplx :
    RedUB (SemTestsCompLit.XV SemTestsCompLit.bfsTy)
        (.op (SemTestsCompLit.litN #[.store #[.member 5 0] czA]) SemTestsCompLit.bfsTy [.val .void [], .val (.int 8) []])
        (SemTestsBitfields.memB []) ∧
      ¬ (∃ r' m', Red (SemTestsCompLit.XV SemTestsCompLit.bfsTy)
        (.op (SemTestsCompLit.litN #[.store #[.member 5 0] czA]) SemTestsCompLit.bfsTy [.val .void [], .val (.int 8) []])
        (SemTestsBitfields.memB []) r' m') ∧
      ∃ m', Red (SemTestsCompLit.XV SemTestsCompLit.bfsTy)
        (.op (SemTestsCompLit.litN #[.store #[.member 5 0] czC]) SemTestsCompLit.bfsTy [.val .void [], .val (.int 8) []])
        (SemTestsBitfields.memB [])
        (.op (SemTestsCompLit.litN ⟨[]⟩) SemTestsCompLit.bfsTy [.val .void SemTestsCompLitBF.wA]) m' ∧
        Mem.BFRead m' SemTestsBitfields.bfA 0 0 m' (.int 0) :=
  ⟨.litStoreBFUB rfl rfl rfl SemTestsCompLitBF.bfs_a
      (fun ⟨_, _, h, _, hf, _⟩ => by cases h; exact absurd (hf rfl) (by decide)) (fun h => by cases h)
      SemTestsCompLit.slots_nil,
    SemTestsCompLitBF.bf_store_none _ _ _ (fun _ _ _ h _ hf _ => by cases h; exact absurd (hf rfl) (by decide)) rfl,
    _, .litStoreBF (z := 8) rfl rfl rfl SemTestsCompLitBF.bfs_a ⟨_, rfl, rfl, rfl, by decide⟩ (by decide)
      (.mk (fill := [0]) rfl (SemTestsBitfields.exposeFrags_ints _ _ rfl) rfl rfl) SemTestsCompLit.slots_nil,
    SemTestsBitfields.bfRead_ints rfl rfl (by decide)⟩

/-- A byte access through a declared `char` member over a complex member
of a union is to another object (`repr` false: `Touch.Same` does not
relate it to the complex object's whole access), while a byte access
through a `char` pointer to the complex object is to its representation
(`repr` true), the same object: for `union { double _Complex z; char c;
} u`, `(u.z = w) + u.c` is defined and `(u.z = w) + *(char *)&u.z` is
not. -/
theorem cplx_char_member_vs_repr :
    ¬ Touch.Same ⟨true, 0, 0, 16, false, false, false, .whole⟩ ⟨false, 0, 0, 1, false, false, false, .plain⟩ ∧
      Touch.Same ⟨true, 0, 0, 16, false, false, false, .whole⟩ ⟨false, 0, 0, 1, false, false, true, .plain⟩ := by
  unfold Touch.Same; decide

/-! ### Enumerated types and the complex types -/

namespace EnumCplx

abbrev ctxE : Ctx := VerifiedCC.C.SemTestsEnumConv.ctxE
abbrev cv : ConvKind → Ast.CType → Ast.CType → Val → RExpr := VerifiedCC.C.SemTestsEnumConv.cv

def twoPt9 : BitVec 64 := VerifiedCC.C.SemTestsEnumConv.twoPt9

/-- `(double _Complex)e` for an `enum U` `e` holding `2` (compatible with
`unsigned int`): `2 + 0i`, by `Conv.intToCplx` at the compatible type (an
enumerated type is an integer type, C17 6.2.5p17; 6.3.1.7p1;
`intKindIn`). -/
theorem enum_to_cplx (m : Mem) :
    Red ctxE (cv .cast (.enum 0) (.complex .double) (.int 2)) m (.val (.c64 two64 z64) []) m :=
  .conv (.intToCplx (.inr (.inr rfl)) rfl (by decide) rfl rfl rfl (by decide +kernel))

/-- `float _Complex w = e;` for an `enum S` `e` holding `-1` (compatible
with `int`): `-1 + 0i`. -/
theorem senum_to_cplx (m : Mem) :
    Red ctxE (cv .assign (.enum 1) (.complex .float) (.int (-1))) m (.val (.c32 0xBF800000 0) []) m :=
  .conv (.intToCplx (.inr (.inl rfl)) rfl (by decide) rfl rfl rfl (by decide +kernel))

/-- `(enum U)z` for `z = 2.9 + 1i`: the imaginary part discarded and the
real part truncated toward zero at the compatible type, `2` (6.3.1.7p2,
6.3.1.4p1; `Conv.cplxToInt`). -/
theorem cplx_to_enum (m : Mem) :
    Red ctxE (cv .cast (.complex .double) (.enum 0) (.c64 twoPt9 one64)) m (.val (.int 2) []) m :=
  .conv (.cplxToInt (.inr rfl) rfl rfl rfl (by decide) (by decide) rfl (by decide +kernel))

/-- The real part is truncated toward zero before the range check of
the compatible type `unsigned int` (6.3.1.7p2, 6.3.1.4p1; `fltToInt`):
`(enum U)(-0.5 + 1i)` is `0`, not undefined. -/
theorem cplx_to_enum_neg_half (m : Mem) :
    Red ctxE (cv .cast (.complex .double) (.enum 0) (.c64 0xBFE0000000000000 one64)) m (.val (.int 0) []) m :=
  .conv (.cplxToInt (.inr rfl) rfl rfl rfl (by decide) (by decide) rfl (by decide +kernel))

/-- A complex-to-enumerated conversion of `x` with no conversion of its
real part at the compatible type `unsigned int` (`enum U`) has no step. -/
theorem cplx_to_enum_no_step {k : ConvKind} {x : Val} {m : Mem} (hk : k = .assign ∨ k = .cast)
    (hn : ∀ re, cplxRe x = some re → fltToInt T .uint .f64 re = none) :
    ¬ ∃ r' m', Red ctxE (cv k (.complex .double) (.enum 0) x) m r' m' := by
  refine VerifiedCC.C.SemTestsEnumConv.cv_no_step (by rcases hk with rfl | rfl <;> decide) (by simp)
    fun m' v' hc => ?_
  rcases hk with rfl | rfl <;>
  · cases hc with
    | cplxToInt _ hs hf hd _ _ hre hr =>
      cases hs
      rw [show cplxFmt ctxE.L.target .double = some .f64 from rfl] at hf; cases hf
      simp only [show intKindIn (ctxE.L.prog ctxE.act.unit).enums (.enum 0) = some .uint from rfl,
        Option.some.injEq] at hd
      subst hd
      have h2 : fltToInt ctxE.L.target .uint .f64 _ = none := hn _ hre
      rw [h2] at hr; cases hr
    | cplxToWide _ hs _ hd hw' =>
      simp only [show intKindIn (ctxE.L.prog ctxE.act.unit).enums (.enum 0) = some .uint from rfl,
        Option.some.injEq] at hd
      subst hd; exact absurd hw' (by decide)
    | toBoolEnum _ _ hd he => cases hd; cases he
    | _ => simp_all [intKindIn]

/-- `(enum U)(-1 + 0i)` and `(enum U)(NaN + 1i)`: the real part is out of
`unsigned int`'s range, or a NaN, so the conversion is undefined, as
`(enum U)-1.0` is (6.3.1.4p1; `RedUB.placed`). -/
theorem cplx_to_enum_ub (m : Mem) :
    RedUB ctxE (cv .cast (.complex .double) (.enum 0) (.c64 negOne64 z64)) m ∧
      RedUB ctxE (cv .cast (.complex .double) (.enum 0) (.c64 qnan64 one64)) m := by
  have hs : ConvInSlice T VerifiedCC.C.SemTestsEnumConv.unitE.enums .cast (.complex .double) (.enum 0) := by
    simp [ConvInSlice, CplxConvInSlice, IsCplx, cplxFmt, IsFlt, IsInt64, IsWideInt, IsBoolEnum, CastSame, fltFmt,
      intKindIn, enumKind, VerifiedCC.C.SemTestsEnumConv.unitE, VerifiedCC.C.SemTestsEnumConv.eU] <;> decide
  refine ⟨VerifiedCC.C.SemTestsEnumConv.cv_ub hs (cplx_to_enum_no_step (.inr rfl) ?_),
    VerifiedCC.C.SemTestsEnumConv.cv_ub hs (cplx_to_enum_no_step (.inr rfl) ?_)⟩ <;>
  · intro re hre; cases hre; decide +kernel

/-- The frontend's conversions between an enumerated type and a complex
type are these direct ones: `(enum E)z` and a return of `e` from a
`double _Complex` function. -/
theorem frontend_enum_cplx_conv : True := by
  run_tac do
    VerifiedCC.C.SemTestsEnumConv.expectConv "enum E { A, B }; enum E f(double _Complex z) { return (enum E)z; }"
      .cast (.complex .double) (.enum 0)
    VerifiedCC.C.SemTestsEnumConv.expectConv "enum E { A, B }; double _Complex f(enum E e) { return e; }"
      .assign (.enum 0) (.complex .double)
  trivial

end EnumCplx

/-! ### Atomic complex parameters

A parameter of atomic complex type has no rule to bind it (atomic
complex objects are outside the semantics), so a call into such a
function that could be made is outside the domain, not undefined
(`AtomicCplxParams`, `IntAtomicCplx`, `CallUBGuard`). -/

/-- An `_Atomic double _Complex` object has no chunk, so no access
(`accessOf`), and `BindParams` cannot store an argument in it. -/
theorem atomic_cplx_no_chunk (sz al : Nat) : chunkOf T #[] (.atomic (.complex .double) sz al) = none := rfl

/-- **A ready call into a definition with an atomic complex parameter
is not undefined**: `f(1.0)` into `int f(_Atomic(double _Complex) z)`
(an `IntAtomicCplx` call, `frontend_atomic_cplx_param`) that `CallReady`
admits fails the guard of `Step.callUB`, as no rule binds the
parameter: outside the domain. -/
theorem atomic_cplx_call_not_ub (L : Linked) (E : EnvSpec) (log : List Event) {u₀ m args fty kids}
    (hx : IntAtomicCplx L m kids) (hr : CallReady L E log u₀ m args fty kids) :
    ¬ CallUBGuard L E log u₀ m args fty kids := by
  rintro ⟨⟨-, -, -, h⟩ | h, -⟩
  · exact h hx
  · exact h hr

open Lean Elab Tactic in
/-- The frontend's `int f(_Atomic(double _Complex) z) { return 1; }`
has a body whose parameter is of atomic complex type
(`AtomicCplxParams`), and `f(1.0)` converts its argument to
`double _Complex`, the parameter's non-atomic type (6.5.2.2p7). -/
theorem frontend_atomic_cplx_param : True := by
  run_tac do
    let src := "int f(_Atomic(double _Complex) z) { return 1; }\nint g(void) { return f(1.0); }"
    match parse src with
    | .error ids => throwError m!"rejected: {ids}"
    | .ok p =>
      match p.functions.toList.find? (·.name == "f") with
      | some { body := some b, .. } =>
        unless b.params.toList.any (fun q => match q.var.type.ty with
            | .atomic (.complex .double) _ _ => true | _ => false) do
          throwError "f: no atomic complex parameter"
      | _ => throwError "no f with a body"
      match p.functions.toList.find? (·.name == "g") with
      | some { body := some { body := .block _ ss, .. }, .. } =>
        match (ss.toList.findSome? fun | .ret (some e) => some e | _ => none : Option Ast.Expr) with
        | some (.mk (.call _ args _ _) _ _ _) =>
          unless args.size == 1 && args[0]!.ty.ty == .complex .double do
            throwError "f(1.0): the argument is not converted to double _Complex"
        | _ => throwError "g: no call returned"
      | _ => throwError "no g with a block body"
  trivial

/-! ### Evaluation orders (docs/C-SEMANTICS.md, *Deferred stores and early reads*) -/

/-- A pending store passes a part (`liftThrough`, `Red.pendLift`): in
`u.d = __real__ (u.z = 2.0) + 1.0` the store to `u.z` may come after
`__real__` gives its value, as no sequence point is in between (C17
6.5p1, 6.5.16p3). -/
theorem pend_lift_part (X : Ctx) (imag : Bool) (e : Ast.Expr) (ty : QualType) (st : PendStore) (k : RExpr)
    (m : Mem) :
    Red X (.op (.complexPart imag e) ty [.pend st k]) m (.pend st (.op (.complexPart imag e) ty [k])) m :=
  .pendLift (i := 0) rfl rfl

/-- A complex constant has no effect, so it does not hold back a
compound assignment's early read (`exprEarlyOk`, `Red.compoundRead`):
the right operand `(u.z = 2.0, (double)1.0i)` of `u.d += (u.z = 2.0,
(double)1.0i)` admits the read of `u.d` before the store to `u.z`, so
`u.d` may become `1.0` as well as `2.0` (6.5.16.2p3). Nor does a part,
`__real__ z`, of an operand that has none. -/
theorem early_ok_cplx_const :
    exprEarlyOk false (ex (.comma (ex (.assign zLv (ex (.floatConst (.binary64 two64)) dblTy)) cdTy)
      (ex (.conv .cast (ex (.complexConst (.binary64 0) (.binary64 one64)) cdTy) false false []) dblTy)) dblTy) = true ∧
    exprEarlyOk false (ex (.complexPart false zLv) dblTy) = true := ⟨rfl, rfl⟩

/-- `__builtin_complex`, sequenced as a builtin (`builtinComplex_settles`),
holds back both orders as the other builtins do: no pending store is
lifted past it (`liftThrough`), and an operand with one admits no early
compound read (`exprEarlyOk`), so `x += (x = 3.0, __real__
__builtin_complex(y, 0.0))` reads `x` after the store, as its
settling requires. -/
theorem builtin_complex_holds_order :
    liftThrough (.builtin .complex #[zLv, zLv] "__builtin_complex" false) = false ∧
    exprEarlyOk true (ex (.complexPart false (ex (.builtin .complex #[zLv, zLv] "__builtin_complex" false) cdTy))
      dblTy) = false := ⟨rfl, rfl⟩

/-! ### A complex member of a structure value -/

namespace MemberCplx

/-- `struct dz { double d; double _Complex z; }`: `z` at offset 8. -/
def dzComp : Composite :=
  { tag := some "dz", isUnion := false,
    members := #[{ name := some "d", type := dblTy, offset := 0, align := 8 },
      { name := some "z", type := cdTy, offset := 8, align := 8 }],
    size := 24, align := 8, complete := true, hasFlexibleArray := false, packed := false }

def P : Program where
  target := "x86_64-linux"
  composites := #[dzComp]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[]

def L : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [P] }

def X : Ctx := { L, act := { unit := 0, fn := default, body := default, locals := fun _ => none, va := none } }

/-- A call `make()` returning `struct dz`. -/
def mk : Ast.Expr := .mk (.var (.local "make")) (.mk (.composite 0) {} none) .rvalue default

/-- The bytes of `{ 3.0, 1 + 2i }`. -/
def dzBytes : List AByte :=
  (([0, 0, 0, 0, 0, 0, 8, 0x40, 0, 0, 0, 0, 0, 0, 0xF0, 0x3F, 0, 0, 0, 0, 0, 0, 0, 0x40] : List (BitVec 8))).map .int

/-- **A complex member of a structure value** (C17 6.5.2.3p3,
`Red.memberVal`, the complex chunk): `make().z` is the bytes at offset 8
read as `1 + 2i`, and `__imag__ make().z` is `2` (`Red.complexPartVal`):
the member's bytes, not the structure's first ones, and its imaginary
part, not its real one. -/
theorem member_val_cplx (m : Mem) :
    Red X (.op (.member mk 0 1) cdTy [.val (.agg dzBytes) []]) m (.val (.c64 one64 two64) []) m ∧
      Red X (.op (.complexPart true (ex (.member mk 0 1) cdTy)) dblTy [.val (.c64 one64 two64) []]) m
        (.val (.f64 two64) []) m := by
  refine ⟨?_, .complexPartVal rfl⟩
  have hb : (dzBytes.drop 8).take (Chunk.cplx .f64).size =
      (([0, 0, 0, 0, 0, 0, 0xF0, 0x3F, 0, 0, 0, 0, 0, 0, 0, 0x40] : List (BitVec 8))).map .int := by decide
  have hx : ∀ (ns : List (BitVec 8)), Mem.ExposeFrags m (ns.map .int) m := by
    intro ns
    induction ns with
    | nil => exact .nil
    | cons n ns ih => exact .other (b := .int n) (fun _ _ h => by cases h) ih
  have hv : cplxOfBytes .f64 [0, 0, 0, 0, 0, 0, 0xF0, 0x3F, 0, 0, 0, 0, 0, 0, 0, 0x40] = .c64 one64 two64 := by decide
  refine .memberVal (mb := { name := some "z", type := cdTy, offset := 8, align := 8 }) (ch := .cplx .f64) (al := 8)
    rfl rfl rfl (by decide) ?_
  rw [hb, ← hv]
  exact .cplx (hx _) rfl

end MemberCplx

end VerifiedCC.C.SemTestsComplex
