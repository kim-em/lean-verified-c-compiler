/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsR3

/-!
# Regression tests of the C semantics: `int main(int argc, char *argv[])`

Definitions-only tests, like the earlier `SemTests*.lean` (whose fixtures
they reuse), of the program's arguments at closing (C17 5.1.2.2.1;
`VerifiedCCSpec/C/Args.lean`, `CStep.boot`); `scripts/mutation_check.py`
checks that they reject their mutations. The fixture is
`int main(int argc, char **argv) { return 0; }` (`LAV`), started with the
arguments `"a"` and `"xy"` (`args2`), the environment placing the strings
and the array `argv` at `0x2000`, `0x3000` and `0x4000`:

* startup: `args2_initial` (the start is an initial state, `closedInit`),
  `boot_argv` (the boot step binds `argc` to 2 and `argv` to the
  array's first element, the parameters being blocks 4 and 5),
  `void_main_boot_defined` (`int main(void)` is never undefined at
  startup when its static initialisers are defined), `argv_main_booted`
  and `void_main_booted` (`MainDef`: both hosted forms), `void_main_boots`
  (`int main(void)` started with arguments boots);
* reads: `argv_reads` (`argv[0]` and `argv[1]` point to the strings,
  `argv[1][1]` is `'y'`, `argv[0][1]` and `argv[1][2]` the terminating
  null characters), `argv_null_end` (`argv[argc]` is a null pointer);
* writes: `argv_str_writable` (a store into `argv[1][0]`, and into the
  null character), `argv_array_writable` (a store into `argv[0]`);
* undefined reads: `argv_str_oob_ub` (`argv[0][2]`, past the string's
  object: no load, and the redex is in the slice), `argv_array_oob_ub`
  (`argv[argc + 1]`, past the array: on Linux the first `envp` pointer,
  here undefined);
* the arguments the host supplies: `args_ok` (`"a"`, `"xy"`; none;
  `argv[0]` empty), `args_nul_not_ok` (a string with a null character in
  it), `args_argc_range` (`argc` beyond `INT_MAX`), `nul_arg_not_initial`
  and `huge_arg_not_initial` (no initial state has arguments that are not
  strings or do not fit in the address space), `args2_mem` (the objects of
  `"a"` and `"xy"` and the array, of 2, 3 and 24 bytes), `argStrs_shared` (the first string and the array are the
  environment's, shared, exposed and at their addresses: `Mem.allocArg`), `args_untyped` (with no declared type
  and no effective-type tags);
* `CStep.bootParamsUB`: `params_unfit_ub`;
* `mFill` (see its blocks), beside which
  `SemTestsDeep.params_place_beyond` places a four-byte block (issue
  #309; the full boot is #350);
* `volatile int argc`: `vol_argc_booted` (booted, the parameter written
  by a volatile write first, `volEntry`);
* no arguments: `boot_no_args` (from an initial state of the closed
  program, `closedInit`, with the startup memory `startup_mem` of the
  linking units `LAV_wf`: `argc` is 0 and `argv[0]` a null pointer);
* refused forms: `envp_main_not_booted` (a third parameter `char **envp`),
  `const_argv_not_booted` (`const char **argv`), `long_argc_not_booted`
  (`long argc`).
-/

namespace VerifiedCC.C.SemTestsMainArgv

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1

/-! ### The fixture -/

def charTy : QualType := .mk (.int .char) {} none
def charPtrTy : QualType := .mk (.pointer charTy) {} none
def argvTy : QualType := .mk (.pointer charPtrTy) {} none
def avTy : FunType := .mk intTy [intTy, argvTy] false true

def pArgc (t : QualType := intTy) : Param := ⟨{ name := "argc", type := t, align := 4, loc := default }, t, false, none⟩
def pArgv (t : QualType := argvTy) : Param := ⟨{ name := "argv", type := t, align := 8, loc := default }, t, false, none⟩

/-- `int main(int argc, char **argv) { return 0; }`, with the parameters
`ps`. -/
def avBody (ps : Array Param := #[pArgc, pArgv]) : FunctionBody :=
  { params := ps, locals := #[], body := .ret (some (ex (.intConst 0))) }

/-- The definition, of type `int (ps…)`. -/
def avMain (ps : Array Param := #[pArgc, pArgv]) : FunctionDecl :=
  { fd "main" .external .external (some (avBody ps)) with
    type := .mk intTy (ps.toList.map fun p => p.incoming.unqual) false true }

def unitAV (ps : Array Param := #[pArgc, pArgv]) : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[avMain ps]

def LAV (ps : Array Param := #[pArgc, pArgv]) : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitAV ps] }

def volIntTy : QualType := .mk (.int .int) { volatile := true } none

/-- `main`'s function block. -/
def mainBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := some 4096, exposed := true, born := 0,
    died := none, shared := true, kind := .function (some 0) "main", owner := .unit, ty := .untyped }

/-- The startup memory: `main`'s function block (block 0), shared with
the environment and at `0x1000`, as `main` has external linkage
(`InitMem`, `startup_mem`). -/
def m₀₀ : Mem := { blocks := fun b => if b = 0 then some mainBlk else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- `m₀₀` with its own shared view as the one view at a handoff
(`InitMem.handoffViews`, #699). -/
def m₀ : Mem := { m₀₀ with handoffViews := [m₀₀.sharedView] }

/-- The arguments `"a"` and `"xy"`. -/
def args2 : ProgArgs := [[0x61], [0x78, 0x79]]

/-- The strings at `0x2000` and `0x3000` (blocks 1 and 2), the array at
`0x4000` (block 3). -/
def mS1 : Mem := (m₀.allocArg 2 1 (argStrBytes [0x61]) 0x2000).1
def mS2 : Mem := (mS1.allocArg 3 1 (argStrBytes [0x78, 0x79]) 0x3000).1
def mA : Mem := (mS2.allocArg 24 8 (argvBytes [1, 2]) 0x4000).1

/-- A memory whose blocks fit a grid of pages: block `b` at
`0x1000 * (b + 1)`, each smaller than a page and aligned for it, with no
recorded comparison, has that placement. -/
theorem grid_bound (b s : Nat) (h1 : b < 1000) (h : s ≤ 4096) : 4096 * (b + 1) + s ≤ Mem.addrBound := by
  simp only [Mem.addrBound]; omega
theorem grid_disj (b b' s s' : Nat) (hne : b ≠ b') (h : s ≤ 4096) (h' : s' ≤ 4096) :
    4096 * (b + 1) + s ≤ 4096 * (b' + 1) ∨ 4096 * (b' + 1) + s' ≤ 4096 * (b + 1) := by omega
/-- See `grid_bound`. -/
theorem consistent_grid (m : Mem)
    (h : ∀ b blk, m.blocks b = some blk → b < 1000 ∧ blk.size ≤ 4096 ∧ 4096 % blk.align = 0 ∧
      ∀ a, blk.addr = some a → a = 4096 * (b + 1))
    (hc : m.constraints = []) : Mem.Consistent m (fun b => 4096 * (b + 1)) := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, by simp [hc]⟩ <;> simp only []
  · obtain ⟨h1, h2, h3, h4⟩ := h b blk hb
    exact Block.placed_of_le
      (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h3) (Nat.dvd_mul_right _ _)))
      (Nat.mul_pos (by decide) (Nat.succ_pos _)) (grid_bound b _ h1 h2) fun a ha => (h4 a ha).symm
  · exact grid_disj b b' _ _ hne (h b blk hb).2.1 (h b' blk' hb').2.1

/-! ### Startup -/

/-- An integer byte. -/
def isIntByte : AByte → Bool
  | .int _ => true
  | _ => false

/-- Integer bytes expose nothing. -/
theorem exposeFrags_ints (m : Mem) (bs : List AByte) (h : bs.all isIntByte = true) : Mem.ExposeFrags m bs m := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact .other (fun p i hb => by subst hb; simp [isIntByte] at h) (ih h.2)

/-- A load of integer bytes. -/
theorem load_int {m : Mem} {b off n al : Nat} {s : Bool} {blk : Block} {ints : List (BitVec 8)} {x : Int}
    (hb : m.blocks b = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) (hsz : off + n ≤ blk.size)
    (hal : Mem.Aligned m (.blk b off .whole) al) (hall : (Mem.getBytes blk off n).all isIntByte = true)
    (hi : Mem.intBytes m (Mem.getBytes blk off n) = some ints) (hx : intOfBytes s ints = x) :
    m.Load (.int n s) al (.blk b off .whole) b off m (.int x) := by
  subst hx; exact .mk (.blk hb ha ho hsz hal) hb (.int (exposeFrags_ints _ _ hall) hi)

/-- A load of a pointer stored whole. -/
theorem load_ptr {m : Mem} {b off al : Nat} {blk : Block} {p : Ptr}
    (hb : m.blocks b = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) (hsz : off + 8 ≤ blk.size)
    (hal : Mem.Aligned m (.blk b off .whole) al) (hw : Mem.wholePtr (Mem.getBytes blk off 8) = some p) :
    m.Load .ptr al (.blk b off .whole) b off m (.ptr p) :=
  .mk (.blk hb ha ho hsz hal) hb (.ptrWhole hw)

theorem objDefs_LAV (ps : Array Param) (s : Sym) : (LAV ps).objDefs s = [] := by
  rcases s with ⟨_ | u, n⟩
  · simp [Linked.objDefs, Linked.objDecls, Linked.unitsOf, LAV, unitAV]
  · simp only [Linked.objDefs, Linked.objDecls, Linked.unitsOf, LAV]
    cases u <;> simp [unitAV]

/-- With no static object, the static initialisers are defined. -/
theorem startupOK_LAV (ps : Array Param) (m : Mem) : StartupOK (LAV ps) m :=
  ⟨fun s _ d hd => by simp [objDefs_LAV] at hd, fun s _ d hd => by simp [objDefs_LAV] at hd⟩

theorem blockOf_main (ps : Array Param) : (LAV ps).blockOf ⟨none, "main"⟩ = some 0 := by
  rfl

/-- `int main(int argc, char **argv)` is booted (`MainDef`, `ArgvParams`). -/
theorem argv_main_booted : MainDef (LAV) m₀ 0 (avMain) (avBody) :=
  ⟨0, _, blockOf_main _, rfl, rfl, rfl, .inr ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- `int main(void)` still is, and gets no arguments (`mainArgs`). -/
theorem void_main_booted : MainDef (LAV #[]) m₀ 0 (avMain #[]) (avBody #[]) ∧ mainArgs (avBody #[]) args2 3 = [] :=
  ⟨⟨0, _, blockOf_main _, rfl, rfl, rfl, .inl rfl, rfl, rfl⟩, rfl⟩

/-- The blocks of `m` fit the grid of `consistent_grid`. -/
def Grid (m : Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → b < 1000 ∧ blk.size ≤ 4096 ∧ 4096 % blk.align = 0 ∧
    ∀ a, blk.addr = some a → a = 4096 * (b + 1)

/-- See `Mem.keepsBound_of_bounded`. -/
theorem keeps_grid (m₀ m : Mem) (h : Grid m) (hc : m.constraints = []) : m₀.KeepsBound m :=
  Mem.keepsBound_of_bounded ⟨_, consistent_grid m h hc, fun b blk hb => by
    obtain ⟨h1, h2, -⟩ := h b blk hb
    show 4096 * (b + 1) + blk.size ≤ Mem.addrBound
    exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 4096 (Nat.succ_le_of_lt h1)) h2) (by decide)⟩

theorem grid_alloc (m : Mem) (n al : Nat) {ty : DeclTy} (k : BlockKind) (h : Grid m) (hn : m.next < 1000)
    (hs : n ≤ 4096) (ha : 4096 % al = 0) : Grid (m.alloc n al ty k .unit false).1 := by
  intro b blk hb
  simp only [Mem.alloc, Mem.update] at hb
  by_cases hb' : b = m.next
  · subst hb'; simp only [↓reduceIte] at hb; cases hb; simp [hn, hs, ha]
  · simp only [hb', ↓reduceIte] at hb; exact h b blk hb

theorem grid_update (m : Mem) (b : BlockId) (blk blk' : Block) (h : Grid m) (hb : m.blocks b = some blk)
    (hs : blk'.size = blk.size) (ha : blk'.align = blk.align) (hd : blk'.addr = blk.addr) :
    Grid (m.update b blk') := by
  intro b' x hx
  simp only [Mem.update] at hx
  by_cases he : b' = b
  · subst he; simp only [↓reduceIte] at hx; cases hx; rw [hs, ha, hd]; exact h _ _ hb
  · simp only [he, ↓reduceIte] at hx; exact h b' x hx

theorem mA_grid' : Grid mA := by
  intro b blk hb
  rcases b with _ | _ | _ | _ | b <;>
    simp [mA, mS2, mS1, m₀, m₀₀, mainBlk, Mem.allocArg, Mem.update] at hb <;> subst hb <;> simp

theorem mA_grid : Mem.Consistent mA (fun b => 4096 * (b + 1)) := consistent_grid _ mA_grid' rfl

-- The arguments in memory: blocks 1 and 2 the strings, block 3 `argv`.
theorem args2_mem : ArgsMem m₀ args2 mA 3 := .mk (.cons (.cons .nil)) ⟨_, mA_grid⟩ (keeps_grid _ _ mA_grid' rfl)

/-- **Startup with arguments**: the boot step allocates the arguments
(`ArgsMem`) and binds `argc` (block 4) to 2 and `argv` (block 5) to a
pointer to the array's first element (block 3), freed when `main`
returns (`.endBlock [4, 5]`). -/
theorem boot_argv (E : EnvSpec) :
    ∃ a m₂, CStep (LAV) E (.start m₀ args2) none (.run (.stmt (avBody).body (.endBlock [4, 5] .stop) a [] m₂) []) ∧
      a.locals "argc" = some 4 ∧ a.locals "argv" = some 5 ∧
      m₂.Load (.int 4 true) 4 (.blk 4 0 .whole) 4 0 m₂ (.int 2) ∧ m₂.Load .ptr 8 (.blk 5 0 .whole) 5 0 m₂ (.ptr (.blk 3 0 .whole)) := by
  have g1 : Grid (mA.alloc 4 4 (LAV.declTy 0 pArgc.var.type) (.object true) .unit false).1 := grid_alloc _ _ _ _ mA_grid' (by decide) (by decide) (by decide)
  refine ⟨_, _, .boot args2_mem (startupOK_LAV _ _) argv_main_booted
    (.cons rfl rfl ⟨_, consistent_grid _ g1 rfl⟩
      (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (by decide) (Nat.dvd_zero 4))) rfl rfl)
      (.cons rfl rfl ⟨_, consistent_grid _ (grid_alloc _ _ _ _ (grid_update _ _ _ _ g1 rfl rfl rfl rfl)
          (by decide) (by decide) (by decide)) rfl⟩
        (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (by decide) (Nat.dvd_zero 8))) rfl rfl) .nil)),
    rfl, rfl, load_int rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (by decide) (Nat.dvd_zero 4)) (by decide)
      rfl (by decide),
    (load_ptr rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (by decide) (Nat.dvd_zero 8)) rfl)⟩

/-- `int main(void)` started with the arguments boots: its body runs,
with no parameter bound, in the memory with the arguments. -/
theorem void_main_boots (E : EnvSpec) :
    CStep (LAV #[]) E (.start m₀ args2) none (.run (.stmt (avBody #[]).body (.endBlock [] .stop)
      (Act.start 0 (avMain #[]) (avBody #[])) [] mA) []) :=
  .boot args2_mem (startupOK_LAV _ _) void_main_booted.1 .nil

/-- `int main(void)` started with arguments is not undefined at startup:
its (no) parameters are always placed, so `CStep.bootParamsUB` does not
apply, and its static initialisers are defined. -/
theorem void_main_boot_defined (E : EnvSpec) : ¬ CStep (LAV #[]) E (.start m₀ args2) none (.run .wrong []) := by
  intro h
  cases h with
  | @bootParamsUB _ _ u d body _ _ _ _ hmd hn =>
    obtain ⟨-, -, -, -, -, hdef, -⟩ := hmd
    match u, hdef with
    | 0, hdef =>
      simp only [Linked.funDefIn, LAV, unitAV] at hdef
      cases hdef
      exact hn ⟨_, _, _, .nil⟩
  | bootUB _ hs => exact hs (startupOK_LAV _ _)

/-- `int main(volatile int argc, char **argv)` is booted (the parameter's
qualifier does not change `main`'s type, 6.7.6.3p15): its parameter is
initialised by a volatile write before the body (`volEntry`). -/
theorem vol_main_def : MainDef (LAV #[pArgc volIntTy, pArgv]) m₀ 0 (avMain #[pArgc volIntTy, pArgv])
    (avBody #[pArgc volIntTy, pArgv]) :=
  ⟨0, _, blockOf_main _, rfl, rfl, rfl, .inr ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem vol_argc_booted (E : EnvSpec) :
    ∃ a m₂, CStep (LAV #[pArgc volIntTy, pArgv]) E (.start m₀ args2) none
      (.run (.stmt (volEntry (avBody #[pArgc volIntTy, pArgv])) (.endBlock [4, 5] .stop) a [] m₂) []) := by
  have g1 : Grid (mA.alloc 4 4 ((LAV #[pArgc volIntTy, pArgv]).declTy 0 (pArgc volIntTy).var.type) (.object true) .unit false).1 := grid_alloc _ _ _ _ mA_grid' (by decide) (by decide) (by decide)
  exact ⟨_, _, .boot args2_mem (startupOK_LAV _ _) vol_main_def
    (.cons rfl rfl ⟨_, consistent_grid _ g1 rfl⟩
      (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (by decide) (Nat.dvd_zero 4))) rfl rfl)
      (.cons rfl rfl ⟨_, consistent_grid _ (grid_alloc _ _ _ _ (grid_update _ _ _ _ g1 rfl rfl rfl rfl)
          (by decide) (by decide) (by decide)) rfl⟩
        (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (by decide) (Nat.dvd_zero 8))) rfl rfl) .nil))⟩

/-! ### No arguments, from an initial state of the closed program -/

/-- The units link. -/
theorem LAV_wf : (LAV).WF := by
  have hs : (LAV).syms = [⟨none, "main"⟩] := rfl
  have ho : (LAV).objDecls ⟨none, "main"⟩ = [] := rfl
  have hod : (LAV).objDefs ⟨none, "main"⟩ = [] := rfl
  have hf : (LAV).funDecls ⟨none, "main"⟩ = [(0, avMain)] := rfl
  have hfd : (LAV).funDefs ⟨none, "main"⟩ = [(0, avMain, avBody)] := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, fun _ _ _ _ => rfl⟩
  case refine_13 =>
    intro u P hP g hg
    rcases u with _ | u <;> simp [LAV] at hP
    subst hP; simp [unitAV] at hg
  · intro P hP; simp only [LAV, List.mem_singleton] at hP; subst hP; rfl
  all_goals intro s hs'; rw [hs, List.mem_singleton] at hs'; subst hs'
  all_goals simp only [ho, hod, hf, hfd, List.mem_singleton, List.not_mem_nil, forall_eq, false_implies,
    implies_true, List.length_nil, List.length_singleton]
  all_goals first | decide | trivial | exact Linked.compatTy_none (by decide) | (intro h; exact absurd h (by decide))

/-- `m₀` is a startup memory of the program (`InitMem`). -/
theorem startup_mem : InitMem (LAV) m₀ := by
  have hs : (LAV).syms = [⟨none, "main"⟩] := rfl
  have hg : Grid m₀ := by
    intro b blk hb
    rcases b with _ | b <;> simp [m₀, m₀₀, mainBlk] at hb <;> subst hb <;> simp
  have hst : (LAV).strs = [] := rfl
  refine ⟨by rw [hs, hst]; decide, rfl, ?_, fun i x h => by simp [hst] at h, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl,
    ⟨_, consistent_grid _ hg rfl⟩, fun _ _ => rfl, fun _ _ => rfl,
    fun b blk hb => by
    revert hb; simp only [m₀, m₀₀, mainBlk]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; rfl) | simp at hb,
    fun b blk hb => by
    revert hb; simp only [m₀, m₀₀, mainBlk]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; rfl) | simp at hb,
    fun b blk hb => by
    revert hb; simp only [m₀, m₀₀, mainBlk]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; exact (Linked.loaderDataOf_nil rfl _).symm) | simp at hb,
    rfl, rfl, fun b blk hb _ _ => by
    revert hb; simp only [m₀, m₀₀, mainBlk]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; exact trivial) | simp at hb,
    fun b blk hb => by
    first | rfl | (revert hb; simp only [m₀, m₀₀, mainBlk]; intro hb; repeat' split at hb
                   all_goals first | (injection hb with hb; subst hb; rfl) | simp at hb)⟩
  · intro b s h
    rw [hs] at h
    rcases b with _ | b
    · cases h; exact ⟨_, rfl, .fnUnit rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl⟩
    · simp at h
  · intro b h1 h2; rw [hs, hst] at h1; rcases b with _ | b <;> simp [m₀, m₀₀] at h1 h2
  · intro b h; rcases b with _ | b <;> simp [m₀, m₀₀] at h ⊢
  · intro b blk h; rcases b with _ | b <;> simp [m₀, m₀₀, mainBlk] at h <;> subst h <;> simp
  · intro b blk h
    rcases b with _ | b <;> simp [m₀, m₀₀, mainBlk] at h
    subst h; simp only [true_iff]; exact .sym (s := ⟨none, "main"⟩) (by rw [hs]; rfl) rfl (Linked.loaderDataOf_nil rfl _)
  · intro b blk h; rcases b with _ | b <;> simp [m₀, m₀₀, mainBlk] at h <;> subst h <;> rfl
  · intro b blk h; rcases b with _ | b <;> simp [m₀, m₀₀, mainBlk] at h <;> subst h <;> rfl

/-- The array `argv` with no arguments: block 1, at `0x2000`. -/
def mZ : Mem := (m₀.allocArg 8 8 (argvBytes []) 0x2000).1

theorem mZ_grid : Grid mZ := by
  intro b blk hb
  rcases b with _ | _ | b <;> simp [mZ, m₀, m₀₀, mainBlk, Mem.allocArg, Mem.update] at hb <;> subst hb <;> simp

/-- **`argc = 0`** (5.1.2.2.1p2 allows it): the start with no arguments
is an initial state of the closed program, and its boot binds `argc` to
0 and `argv` to the array, whose only element `argv[0]` is a null
pointer. -/
theorem boot_no_args (E : EnvSpec) :
    closedInit (LAV) (.start m₀ []) ∧
    ∃ a m₂, CStep (LAV) E (.start m₀ []) none (.run (.stmt (avBody).body (.endBlock [2, 3] .stop) a [] m₂) []) ∧
      m₂.Load (.int 4 true) 4 (.blk 2 0 .whole) 2 0 m₂ (.int 0) ∧ m₂.Load .ptr 8 (.blk 3 0 .whole) 3 0 m₂ (.ptr (.blk 1 0 .whole)) ∧
      m₂.Load .ptr 8 (.blk 1 0 .whole) 1 0 m₂ (.ptr (.addr 0)) := by
  have hm : ArgsMem m₀ [] mZ 1 := .mk .nil ⟨_, consistent_grid _ mZ_grid rfl⟩ (keeps_grid _ _ mZ_grid rfl)
  have g1 : Grid (mZ.alloc 4 4 (LAV.declTy 0 pArgc.var.type) (.object true) .unit false).1 := grid_alloc _ _ _ _ mZ_grid (by decide) (by decide) (by decide)
  refine ⟨⟨LAV_wf, m₀, [], startup_mem, by unfold ProgArgs.OK; decide, ⟨_, _, hm⟩, rfl⟩, _, _,
    .boot hm (startupOK_LAV _ _) argv_main_booted
    (.cons rfl rfl ⟨_, consistent_grid _ g1 rfl⟩
      (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (by decide) (Nat.dvd_zero 4))) rfl rfl)
      (.cons rfl rfl ⟨_, consistent_grid _ (grid_alloc _ _ _ _ (grid_update _ _ _ _ g1 rfl rfl rfl rfl)
          (by decide) (by decide) (by decide)) rfl⟩
        (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (by decide) (Nat.dvd_zero 8))) rfl rfl) .nil)),
    load_int rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (by decide) (Nat.dvd_zero 4)) (by decide)
      rfl (by decide),
    (load_ptr rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (by decide) (Nat.dvd_zero 8)) rfl),
    (load_ptr rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (by decide) (Nat.dvd_zero 8)) rfl)⟩

/-- The start with the arguments `"a"` and `"xy"` is an initial state of
the closed program (`startup_mem`, `LAV_wf`). -/
theorem args2_initial : closedInit (LAV) (.start m₀ args2) :=
  ⟨LAV_wf, m₀, args2, startup_mem, by unfold ProgArgs.OK args2; decide, ⟨_, _, args2_mem⟩, rfl⟩

/-! ### Arguments that fill the space below the bound

Used by `SemTestsDeep.params_place_beyond` (issue #309; the full boot is
#350). -/

/-- `main`'s block at address 1. -/
def mainBlk1 : Block := { mainBlk with addr := some 1 }

def mF0 : Mem := { blocks := fun b => if b = 0 then some mainBlk1 else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- A string of `2 ^ 47 - 19` characters at 2 and `argv` at `2 ^ 47 - 16`
fill the address space beside `main`'s block at 1. -/
def mFill (s : List (BitVec 8)) : Mem :=
  ((mF0.allocArg (s.length + 1) 1 (argStrBytes s) 2).1.allocArg (8 * ([s].length + 1)) 8
    (argvBytes [(mF0.allocArg (s.length + 1) 1 (argStrBytes s) 2).2]) (2 ^ 47 - 16)).1

def plFill (b : BlockId) : Nat := if b = 0 then 1 else if b = 1 then 2 else 2 ^ 47 - 16

theorem mFill_consistent (s : List (BitVec 8)) (hs : s.length = 2 ^ 47 - 19) :
    Mem.Consistent (mFill s) plFill := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, by simp [mFill, Mem.allocArg, Mem.update, mF0]⟩
  · rcases b with _ | _ | _ | b <;> simp [mFill, Mem.allocArg, Mem.update, mF0, mainBlk1, mainBlk] at hb <;>
      subst hb <;> simp [plFill, hs, Mem.addrBound, Block.Fits]
  · rcases b with _ | _ | _ | b <;> rcases b' with _ | _ | _ | b' <;>
      simp [mFill, Mem.allocArg, Mem.update, mF0, mainBlk1, mainBlk] at hb hb' hne <;>
      subst hb hb' <;> simp [plFill, hs]

/-- The startup memory of `SemTestsR2.LPA` (`int a[2]; int *p = a + 3;`,
whose initialiser is undefined, 6.5.6p8, 6.6p9), and the same with the
arguments placed (none: only `argv`, block 1, at `0x2000`). -/
def mPA : Mem := mem1 (blk0 (fxInts 2) 8 4 (.object true) .unit none false)
def mPZ : Mem := (mPA.allocArg 8 8 (argvBytes []) 0x2000).1

theorem mPZ_grid : Grid mPZ := by
  intro b blk hb
  rcases b with _ | _ | b <;> simp [mPZ, mPA, mem1, blk0, Mem.allocArg, Mem.update] at hb <;> subst hb <;> simp

/-- **Undefined static initialisers** with the arguments placed: the
start is undefined (`CStep.bootUB`), checked in the memory with the
arguments, `mPZ`. -/
theorem static_init_ub_at_boot (E : EnvSpec) : CStep SemTestsR2.LPA E (.start mPA []) none (.run .wrong []) :=
  .bootUB (.mk .nil ⟨_, consistent_grid _ mPZ_grid rfl⟩ (keeps_grid _ _ mPZ_grid rfl)) (fun h => SemTestsR2.static_init_ops_ub mPZ rfl h.2)

/-- The synthetic `Param` used by `params_unfit_ub`: `argc` with
alignment 0 (see `Block.Fits`). -/
def pArgc0 : Param := ⟨{ name := "argc", type := intTy, align := 0, loc := default }, intTy, false, none⟩

/-- See `Block.Fits`. -/
theorem align_zero_unplaceable (m : Mem) (n : Nat) {ty : DeclTy} (k : BlockKind) :
    ¬ ∃ pl, Mem.Consistent (m.alloc n 0 ty k .unit false).1 pl := by
  rintro ⟨pl, hc⟩
  have := (hc.1 m.next _ (by simp only [Mem.alloc, Mem.update, ↓reduceIte]; rfl)).2.2.1.1
  exact absurd this (by simp)

/-- See `CStep.bootParamsUB` and `SemTestsRestriction1.pending`. -/
theorem params_unfit_ub (E : EnvSpec) : CStep (LAV #[pArgc0, pArgv]) E (.start m₀ args2) none (.run .wrong []) := by
  have hd : MainDef (LAV #[pArgc0, pArgv]) m₀ 0 (avMain #[pArgc0, pArgv]) (avBody #[pArgc0, pArgv]) :=
    ⟨0, _, blockOf_main _, rfl, rfl, rfl, .inr ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  refine .bootParamsUB args2_mem (startupOK_LAV _ _) hd ?_
  rintro ⟨a, m₂, bs, h⟩
  cases h with
  | cons _ _ hpl => exact align_zero_unplaceable _ _ _ hpl
  | consFlt _ _ hpl => exact align_zero_unplaceable _ _ _ hpl

/-! ### Reads -/

theorem aligned_one (m : Mem) (p : Ptr) : Mem.Aligned m p 1 := fun _ _ => Nat.mod_one _

/-- `argv[0]` and `argv[1]` point to the strings' first characters;
`argv[0][0]` is `'a'`, `argv[1][1]` is `'y'`, and `argv[0][1]` and
`argv[1][2]` are the terminating null characters (5.1.2.2.1p2: the
arguments are strings). -/
theorem argv_reads :
    mA.Load .ptr 8 (.blk 3 0 .whole) 3 0 mA (.ptr (.blk 1 0 .whole)) ∧ mA.Load .ptr 8 (.blk 3 8 .whole) 3 8 mA (.ptr (.blk 2 0 .whole)) ∧
      mA.Load (.int 1 true) 1 (.blk 1 0 .whole) 1 0 mA (.int 0x61) ∧ mA.Load (.int 1 true) 1 (.blk 2 1 .whole) 2 1 mA (.int 0x79) ∧
      mA.Load (.int 1 true) 1 (.blk 1 1 .whole) 1 1 mA (.int 0) ∧ mA.Load (.int 1 true) 1 (.blk 2 2 .whole) 2 2 mA (.int 0) :=
  ⟨load_ptr rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (by decide) (Nat.dvd_zero 8)) rfl,
   (load_ptr rfl rfl rfl (by decide) (aligned_of _ _ _ 8 8 rfl (by decide) (Nat.dvd_refl 8)) rfl),
   (load_int rfl rfl rfl (by decide) (aligned_one _ _) (by decide) rfl (by decide)),
   (load_int rfl rfl rfl (by decide) (aligned_one _ _) (by decide) rfl (by decide)),
   (load_int rfl rfl rfl (by decide) (aligned_one _ _) (by decide) rfl (by decide)),
   (load_int rfl rfl rfl (by decide) (aligned_one _ _) (by decide) rfl (by decide))⟩

/-- `argv[argc]` is a null pointer (5.1.2.2.1p2), and compares equal to
one. -/
theorem argv_null_end :
    mA.Load .ptr 8 (.blk 3 16 .whole) 3 16 mA (.ptr (.addr 0)) ∧ Mem.PtrEq mA (.addr 0) (.addr 0) true :=
  ⟨load_ptr rfl rfl rfl (by decide) (aligned_of _ _ _ 16 8 rfl (by decide) (by decide)) rfl,
   .known (m := mA) (p := .addr 0) (q := .addr 0) (a₁ := 0) (a₂ := 0) trivial trivial
     (fun _ _ _ _ _ h => by cases h.1) rfl rfl⟩

/-! ### Writes -/

/-- The strings are modifiable (5.1.2.2.1p2): a store into `argv[1][0]`,
and one into the null character of `argv[0]`. -/
theorem argv_str_writable :
    (∃ m', mA.Store (.int 1 true) 1 (.blk 2 0 .whole) (.int 0x7a) 2 0 m') ∧
      ∃ m', mA.Store (.int 1 true) 1 (.blk 1 1 .whole) (.int 0x62) 1 1 m' :=
  ⟨⟨_, .mk (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl (by writable_bytes) rfl⟩,
   ⟨_, .mk (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl (by writable_bytes) rfl⟩⟩

/-- So is the array (a model choice: the standard names only the
parameters and the strings; on Linux the array is in writable stack
memory): a store into `argv[0]`. -/
theorem argv_array_writable : ∃ m', mA.Store .ptr 8 (.blk 3 0 .whole) (.ptr (.blk 2 0 .whole)) 3 0 m' :=
  ⟨_, .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (by decide) (Nat.dvd_zero 8))) rfl (by writable_bytes) rfl⟩

/-- A modified argument string keeps its last-stored value past the end
of `main`'s parameter objects (5.1.2.2.1p2): after the boot, a store of
`'z'` into `argv[1][0]` and the release of the parameter blocks `argc`
and `argv` (the blocks the body's `.endBlock` frees, 6.2.4p2), the string
is alive and reads back `'z'`, as an `atexit` handler during `exit`
would see it. -/
theorem argv_str_survives (E : EnvSpec) :
    ∃ a m₂ m₃ m₄, CStep (LAV) E (.start m₀ args2) none
        (.run (.stmt (avBody).body (.endBlock [4, 5] .stop) a [] m₂) []) ∧
      m₂.Store (.int 1 true) 1 (.blk 2 0 .whole) (.int 0x7a) 2 0 m₃ ∧
      (m₃.freeAll [4, 5]).Load (.int 1 true) 1 (.blk 2 0 .whole) 2 0 m₄ (.int 0x7a) := by
  have g1 : Grid (mA.alloc 4 4 (LAV.declTy 0 pArgc.var.type) (.object true) .unit false).1 := grid_alloc _ _ _ _ mA_grid' (by decide) (by decide) (by decide)
  refine ⟨_, _, _, _, .boot args2_mem (startupOK_LAV _ _) argv_main_booted
    (.cons rfl rfl ⟨_, consistent_grid _ g1 rfl⟩
      (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (by decide) (Nat.dvd_zero 4))) rfl rfl)
      (.cons rfl rfl ⟨_, consistent_grid _ (grid_alloc _ _ _ _ (grid_update _ _ _ _ g1 rfl rfl rfl rfl)
          (by decide) (by decide) (by decide)) rfl⟩
        (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (by decide) (Nat.dvd_zero 8))) rfl rfl) .nil)),
    (.mk (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl (by writable_bytes) rfl),
    (load_int rfl rfl rfl (by decide) (aligned_one _ _) (by decide) rfl (by decide))⟩

/-! ### Undefined reads -/

def argvAct : Act := Act.start 0 avMain avBody

/-- `*e` of type `char`, the operand of an lvalue conversion. -/
def charLv : Ast.Expr := .mk (.deref (ex (.intConst 0)) false) charTy .lvalue default

/-- The lvalue conversion of `argv[0][2]`, past the object of the string
`"a"` (its two bytes: `'a'` and the null character). -/
def oobRead : RExpr := .op (.conv .lvalue charLv false false []) charTy [.loc (.blk 1 2 .whole) []]

/-- Reading `argv[0][2]` is undefined (C17 6.5.6p8, 6.5.3.2p4): the load
has no step, and the redex is in the slice (`Step.exprUB`). -/
theorem argv_str_oob_ub :
    RedInSlice T #[] oobRead ∧ ¬ ∃ r' m', Red ⟨LAV, argvAct⟩ oobRead mA r' m' := by
  refine ⟨⟨by simp [RExpr.done], rfl, rfl⟩, ?_⟩
  rintro ⟨_, _, h₀⟩
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _ h₀
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hacc hl =>
    have h1 : accessOf T (LAV.enums argvAct.unit) charLv.ty = some (.int 1 true, 1) := by decide
    rw [show (⟨LAV, argvAct⟩ : Ctx).L.target = T from rfl, h1] at hacc
    cases hacc
    obtain ⟨_, _, hl⟩ := hl.toLoad
    cases hl with
    | mk hr =>
      cases hr with
      | blk hb _ _ hsz => simp [mA, mS2, mS1, m₀, m₀₀, Mem.allocArg, Mem.update] at hb; subst hb; simp [Chunk.size] at hsz
  | loadNullptr _ hty => cases hty
  | loadAgg _ _ hc => exact nomatch hc

/-- Reading `argv[argc + 1]`, past the array, is undefined (on Linux it is
the first pointer of `envp`). -/
theorem argv_array_oob_ub : ¬ ∃ b off m' v, mA.Load .ptr 8 (.blk 3 24 .whole) b off m' v := by
  rintro ⟨b, off, m', v, h⟩
  cases h with
  | mk hr =>
    cases hr with
    | blk hb _ _ hsz => simp [mA, mS2, mS1, m₀, m₀₀, Mem.allocArg, Mem.update] at hb; subst hb; simp [Chunk.size] at hsz

/-! ### The arguments the host supplies -/

/-- `"a", "xy"`, no arguments at all (`argc = 0`), and an empty
`argv[0]` (the program name unavailable) are arguments a host can supply. -/
theorem args_ok : args2.OK ∧ ProgArgs.OK [] ∧ ProgArgs.OK [[]] := by
  unfold ProgArgs.OK args2; decide

/-- A string with a null character in it is not an argument. -/
theorem args_nul_not_ok : ¬ ProgArgs.OK [[0x61, 0, 0x62]] := by
  unfold ProgArgs.OK; decide

/-- `argc` must be representable in `int`: `2 ^ 31` arguments or more
are not. -/
theorem args_argc_range (args : ProgArgs) (h : 2 ^ 31 ≤ args.length) : ¬ args.OK :=
  fun hok => absurd hok.1 (Nat.not_lt.mpr h)

/-- Nor is it an initial state of the closed program. -/
theorem nul_arg_not_initial (L : Linked) (m : Mem) : ¬ closedInit L (.start m [[0x61, 0, 0x62]]) := by
  rintro ⟨-, m', args, -, hok, -, he⟩
  cases he
  exact args_nul_not_ok hok

/-- An argument of `2 ^ 47` bytes or more does not fit in the address
space (`Mem.addrBound`), so no initial state has it. -/
theorem huge_arg_not_initial (L : Linked) (m : Mem) (s : List (BitVec 8)) (hs : 2 ^ 47 ≤ s.length) :
    ¬ closedInit L (.start m [s]) := by
  rintro ⟨-, m', args, -, -, ⟨m₁, argv, hm⟩, he⟩
  cases he
  rcases hm with ⟨hs', ⟨pl, hc⟩⟩
  rcases hs' with _ | ⟨hs'⟩
  cases hs'
  have h := hc.1 m.next
  simp [Mem.allocArg, Mem.update, Mem.addrBound, Block.Fits] at h
  omega

/-- The strings and the array are the environment's storage, shared with
it, exposed, at the addresses it chose, and writable objects
(`Mem.allocArg`): the first string (block 1, at 0x2000) and `argv`
(block 3, at 0x4000). -/
theorem argStrs_shared :
    (∃ blk, mA.blocks 1 = some blk ∧ blk.owner = .env ∧ blk.shared = true ∧
      blk.exposed = true ∧ blk.addr = some 0x2000 ∧ blk.kind = .object true ∧ blk.alive = true ∧ blk.died = none) ∧
    ∃ blk, mA.blocks 3 = some blk ∧ blk.owner = .env ∧ blk.shared = true ∧
      blk.exposed = true ∧ blk.addr = some 0x4000 ∧ blk.kind = .object true ∧ blk.alive = true ∧ blk.died = none :=
  ⟨⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **The arguments' storage has no declared type and no effective-type
tags**, in any memory `ArgsMem` gives for `"a", "xy"`: the first
string's block (block 1) and the `argv` block are `.untyped`, with every
tag empty (`Mem.allocArg`, a model choice: C17 5.1.2.2.1p2, 6.5p6). -/
theorem args_untyped {m' : Mem} {b : BlockId} (h : ArgsMem m₀ args2 m' b) :
    (m'.blocks b).map Block.ty = some .untyped ∧ (∀ i, (m'.blocks b).map (·.eff i) = some none) ∧
      (m'.blocks 1).map Block.ty = some .untyped ∧ ∀ i, (m'.blocks 1).map (·.eff i) = some none := by
  rcases h with ⟨hs, -, -⟩
  simp only [args2] at hs
  rcases hs with _ | ⟨hs⟩
  rcases hs with _ | ⟨hs⟩
  rcases hs with _ | _
  simp [Mem.allocArg, Mem.update, m₀, m₀₀]

/-! ### Refused forms of `main` -/

def envpParam : Param := ⟨{ name := "envp", type := argvTy, align := 8, loc := default }, argvTy, false, none⟩
def constCharPtrTy : QualType := .mk (.pointer (.mk (.int .char) { const := true } none)) {} none
def constArgvTy : QualType := .mk (.pointer constCharPtrTy) {} none
def longTy : QualType := .mk (.int .long) {} none

theorem not_booted_of (ps : Array Param) (h : ¬ ps = #[] ∧ ¬ ArgvParams ps) (m : Mem) (u : Nat) (d : FunctionDecl)
    (body : FunctionBody) : ¬ MainDef (LAV ps) m u d body := by
  rintro ⟨-, -, -, -, -, hdef, hp, -⟩
  match u, hdef with
  | 0, hdef =>
    simp only [Linked.funDefIn, LAV, unitAV] at hdef
    cases hdef
    rcases hp with hp | hp
    · exact h.1 hp
    · exact h.2 hp

/-- `int main(int argc, char **argv, char **envp)` (a common extension,
J.5.1) is not booted. -/
theorem envp_main_not_booted (m : Mem) (u : Nat) (d : FunctionDecl) (body : FunctionBody) :
    ¬ MainDef (LAV #[pArgc, pArgv, envpParam]) m u d body := by
  exact not_booted_of _ ⟨by decide, fun ⟨_, _, _, _, h, _⟩ => by simp at h⟩ m u d body

/-- `int main(int argc, const char **argv)` is not booted: another type. -/
theorem const_argv_not_booted (m : Mem) (u : Nat) (d : FunctionDecl) (body : FunctionBody) :
    ¬ MainDef (LAV #[pArgc, pArgv constArgvTy]) m u d body := by
  refine not_booted_of _ ⟨by decide, ?_⟩ m u d body
  rintro ⟨pc, pv, q, q', h, -, hv, hq, -, hq', hq''⟩
  simp only [List.toArray, Array.mk.injEq, List.cons.injEq, and_true] at h
  obtain ⟨-, rfl⟩ := h
  cases hv; cases hq; cases hq''

/-- `int main(long argc, char **argv)` is not booted. -/
theorem long_argc_not_booted (m : Mem) (u : Nat) (d : FunctionDecl) (body : FunctionBody) :
    ¬ MainDef (LAV #[pArgc longTy, pArgv]) m u d body := by
  refine not_booted_of _ ⟨by decide, ?_⟩ m u d body
  rintro ⟨pc, pv, q, q', h, hc, -⟩
  simp only [List.toArray, Array.mk.injEq, List.cons.injEq, and_true] at h
  obtain ⟨rfl, -⟩ := h
  cases hc

/-- **`main`'s argument blocks have no volatile bits**: `Mem.allocArg`,
which makes `argv` and each of its strings (`ArgsMem`), gives them no
declared type, so no bit is volatile. -/
theorem allocArg_not_volatile (m : Mem) (size align : Nat) (contents : Nat → AByte) (a : Nat) :
    ((m.allocArg size align contents a).1.blocks (m.allocArg size align contents a).2).map (·.ty) = some .untyped := by
  simp [Mem.allocArg, Mem.update]

end VerifiedCC.C.SemTestsMainArgv
