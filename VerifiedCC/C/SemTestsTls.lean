/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCCSpec.C.Step
import VerifiedCCSpec.C.Tls
import VerifiedCCSpec.C.Closed
import VerifiedCCSpec.Frontend.Slice
import LeanCFrontend.Frontend
import Lean.Elab.Tactic
import VerifiedCC.C.SemTestsTlsTactics
import VerifiedCC.C.RevealSharedFacts

/-!
# Thread-local storage in the C semantics

Regression tests of thread storage duration (C11 6.2.4p4;
docs/C-SEMANTICS.md, *Thread-local storage*), from the definitions only,
and at the frontend boundary (`run_tac`, on C source run through the
pinned frontend):

* linking: thread-local and non-thread-local declarations of one symbol
  do not link, a definition against a reference (`tls_mismatch_unlinkable`)
  or two references (`tls_refs_mismatch_unlinkable`); agreeing ones do
  (`tls_agree_ok`); a static initialiser taking the address of a
  thread-local object does not link (`tls_addr_const_unlinkable`,
  refused by that condition alone, `LP_wf_but_noAddr`), nor
  one whose typed form names one (`tls_typed_ref_unlinkable`, refused by
  that condition alone, `LB_wf_but_noRef`), also nested in an aggregate
  (`tls_nested_ref_unlinkable`; by that condition alone,
  `lArr_wf_but_noRef`, `lStr_wf_but_noRef`, `lUni_wf_but_noRef`), and a
  thread-local object's initialiser may take a static object's address
  (`tls_init_static_addr_ok`); a block-scope `static _Thread_local`
  object is its unit's own (`tls_block_static_distinct`);
* a well-formed program with thread-local objects (a definition and a
  declaration of one, and one initialised with a static object's
  address) and a startup state for it, from which it boots
  (`LV_wf`, `LV_initMem`, `LV_starts`, `LV_initExprs`, `LV_boots`);
* the main thread's instances: the startup block of a thread-local
  object is an instance of it for the thread started at time 0
  (`main_instances`, `main_instance_init`), holding its initialiser, and every fresh
  instance is a copy of that startup block (`fresh_instance_init`); exported thread-local objects are
  shared with the environment at startup (`exported_tls_shared`), and no
  foreign object's startup bytes point to one (`env_startup_no_tls_ptr`,
  and for one the environment defines, `env_startup_no_env_tls_ptr`),
  though they may hold an integer equal to an exposed instance's
  address, which designates it when read as a pointer
  (`env_startup_tls_addr_int`);
* designation: `x` designates the main thread's instance
  (`tls_var_main_instance`, `tls_var_only_main_instance`), which a read
  sees (`tls_read_main_instance`), also from a unit that only declares
  it (`f_reads_x`); another thread's instances are other
  blocks (`resolveIn_other_thread`), read through a pointer as ordinary
  memory while they live (`other_thread_read`) and not after their
  thread's end, when the read is undefined (`other_thread_read_after_exit`,
  `other_thread_read_after_exit_ub`); two threads' instances are distinct
  and one's end leaves the other's (`two_threads_exit_one`);
* allocation: a thread's start allocates fresh instances, all born at
  its start (`allocTls_fresh`, `allocTls_twice`, `threadStart_LV`), of
  thread-local objects only (`allocTls_not_tls`); for when a thread
  starts, see `ThreadStart` (`threadStart_placed`,
  `threadStart_room_beyond`, issue #309; `threadStart_tick_used`,
  `threadStart_cursor_used`); unshared even for an
  exported object (`threadStart_exported_unshared`), holding
  the initialiser whatever the main thread's instance now holds
  (`threadStart_after_change`);
* lifetime: the end of a thread kills exactly its instances, the units'
  blocks born at its start, all at the same time and whatever their order
  (`tls_exit_dead`, `tls_exit_det`, `mV2_exitBlock`, `threadStart_exit`),
  of the units' own thread-local objects (`threadStart_foreign`),
  never a static object (`tls_exit_keeps_static`), and not for the main
  thread (`tls_exit_not_main`), whose instances outlive the return from
  `main` (`main_return_keeps_tls`, also when the return frees an
  automatic object, `main_return_frees_local_keeps_tls`), so that an `atexit` handler reads
  what `main` left there (`atexit_reads_main_tls`, closed), and every
  return's snapshot holds the low byte of the shared instance of `x`
  (`main_return_snapshot`, `Mem.SnapOK`, at the open `Step`); they must
  be alive (`tls_exit_needs_alive`);
* the environment: a thread start is a contract violation
  (`thread_start_bad`, `thread_start_after_ops_bad`,
  `thread_start_not_permitted`, `thread_start_envWrong`,
  `thread_start_callIn_envWrong`); an unannounced success is one too
  under a contract that requires the announcement
  (`thread_create_unannounced_envWrong`), but not under `EnvSpec.any`
  (`thread_create_unannounced_any`); and so is ending the main thread
  before the process (`thread_exit_envWrong`), also during an `asm`
  block (`asm_thread_envWrong`);
* the frontend: which declarations are thread-local
  (`frontend_thread_local_flags`), two block-scope objects of one name
  in one unit (`frontend_block_tls_distinct`), a bare thread-local
  definition, zero (`frontend_bare_tls_zero`), `sizeof` of one is a constant
  that names nothing (`frontend_sizeof_tls_links`), as is an unselected
  conditional arm (`frontend_unselected_tls_links`), and the constraints it diagnoses
  (`frontend_tls_constraints`); the intake still refuses thread-local
  objects (`intake_refuses_tls`).
-/

namespace VerifiedCC.C.SemTestsTls

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

abbrev T : Target := Target.x86_64_linux

variable (log : List Event)

def intTy : QualType := .mk (.int .int) {} none
def intPtrTy : QualType := .mk (.pointer intTy) {} none
def mainTy : FunType := .mk intTy [] false true

def ex (n : ExprNode) : Ast.Expr := .mk n intTy .lvalue default

/-- An `int` object `n`, thread-local if `tl`. -/
def gv (n : String) (l : Linkage) (st : DefStatus) (tl : Bool) (init : Option GlobalInit := none) : GlobalVar :=
  { name := n, symbol := n, type := intTy, linkage := l, status := st, threadLocal := tl, align := 4,
    init, loc := default }

/-- The initialiser `= 3` of an `int`. -/
def init3 : GlobalInit := { typed := .scalar (ex (.intConst 3)), flat := #[.int 4 3] }

/-- The value of the global `x`: the lvalue conversion of its designator. -/
def readG (x : String) : Ast.Expr := ex (.conv .lvalue (ex (.var (.global x))) false false [])

/-- A function `n` returning the value of the global `x`. -/
def useFd (n x : String) : FunctionDecl :=
  { name := n, symbol := n, type := mainTy, linkage := .external, definition := .external, isInline := false,
    noreturn := false, body := some { params := #[], locals := #[], body := .ret (some (readG x)) },
    loc := default }

def unitOf (gs : Array GlobalVar) (fs : Array FunctionDecl) : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := gs
  functions := fs

/-! ### Linking -/

/-- `_Thread_local int x = 3;` in unit 0; in unit 1 a declaration of
`int x` without a definition, and `int main(void) { return x; }`. -/
def LM : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitOf #[gv "x" .external .definition true init3] #[],
      unitOf #[gv "x" .external .declaration false] #[useFd "main" "x"]] }

/-- **A thread-local definition does not link with a non-thread-local
reference** (C11 6.7.1p3; `ld`: "TLS definition ... mismatches non-TLS
reference"). -/
theorem tls_mismatch_unlinkable : ¬ LM.WF := by
  intro h
  have hd : LM.objDecls ⟨none, "x"⟩ =
      [(0, gv "x" .external .definition true init3), (1, gv "x" .external .declaration false)] := rfl
  have := h.tlsAgree ⟨none, "x"⟩ (by decide) _ (by rw [hd]; exact List.mem_cons_self) _
    (by rw [hd]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  cases this

/-- A declaration of `_Thread_local int x` used in unit 0, one of `int x`
used in unit 1, neither defining it. -/
def LR : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitOf #[gv "x" .external .declaration true] #[useFd "f" "x"],
      unitOf #[gv "x" .external .declaration false] #[useFd "main" "x"]] }

/-- **Two references that disagree do not link either** (6.7.1p3: every
declaration; `ld`: "TLS reference ... mismatches non-TLS reference"),
whatever the environment defines. -/
theorem tls_refs_mismatch_unlinkable : ¬ LR.WF := by
  intro h
  have hd : LR.objDecls ⟨none, "x"⟩ =
      [(0, gv "x" .external .declaration true), (1, gv "x" .external .declaration false)] := rfl
  have := h.tlsAgree ⟨none, "x"⟩ (by decide) _ (by rw [hd]; exact List.mem_cons_self) _
    (by rw [hd]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  cases this

/-- `_Thread_local int x = 3;` in unit 0, and in unit 1 a
declaration of `_Thread_local int x`, `int main(void) { return x; }` and a
plain `int g;`. -/
def LA : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitOf #[gv "x" .external .definition true init3] #[],
      unitOf #[gv "x" .external .declaration true, gv "g" .external .tentative false] #[useFd "main" "x"]] }

theorem LA_syms : LA.syms = [⟨none, "x"⟩, ⟨none, "g"⟩, ⟨none, "main"⟩] := by decide

/-- **Declarations that agree link** as far as thread storage goes
(`tlsAgree`). -/
theorem tls_agree_ok :
    ∀ s ∈ LA.syms, ∀ d ∈ LA.objDecls s, ∀ d' ∈ LA.objDecls s, d.2.threadLocal = d'.2.threadLocal := by
  intro s h
  rw [LA_syms] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · have : LA.objDecls ⟨none, "x"⟩ =
        [(0, gv "x" .external .definition true init3), (1, gv "x" .external .declaration true)] := rfl
    rw [this]; intro d hd d' hd'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd hd'
    rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl <;> rfl
  · have : LA.objDecls ⟨none, "g"⟩ = [(1, gv "g" .external .tentative false)] := rfl
    rw [this]; intro d hd d' hd'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd hd'
    subst hd; subst hd'; rfl
  · have : LA.objDecls ⟨none, "main"⟩ = [] := rfl
    rw [this]; simp

/-- `_Thread_local int t; int *p = &t;` (the frontend refuses it:
`frontend_tls_constraints`), as a `Linked` program may give it with the
relocation in the flattened form only: the typed form names nothing
(`.zero`), so `tlsNoRef` holds and only `tlsNoAddr` refuses it
(`LP_wf_but_noAddr`). -/
def pAddrT : GlobalVar :=
  { gv "p" .external .definition false (some { typed := .zero, flat := #[.addr "t" 0] })
    with type := intPtrTy, align := 8 }

def LP : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitOf #[gv "t" .external .tentative true, pAddrT] #[]] }

/-- **A static initialiser may not take a thread-local object's address**
(C11 6.6p9: an address constant designates an object of static storage
duration; 6.7.9p4): the units do not link. -/
theorem tls_addr_const_unlinkable : ¬ LP.WF := by
  intro h
  have hdef : LP.objDefs ⟨none, "p"⟩ = [(0, pAddrT)] := rfl
  have hdt : LP.objDecls ⟨none, "t"⟩ = [(0, gv "t" .external .tentative true)] := rfl
  have := h.tlsNoAddr ⟨none, "p"⟩ (by decide) (0, pAddrT) (by rw [hdef]; exact List.mem_cons_self) _ rfl
    "t" 0 List.mem_cons_self 0 ⟨none, "t"⟩ (by decide) (by decide) _ (by rw [hdt]; exact List.mem_cons_self)
  cases this

/-- **Only `tlsNoAddr` refuses it**: were the relocation allowed, the
units would link (every other condition of `Linked.WF` holds of `LP`). -/
theorem LP_wf_but_noAddr
    (h : ∀ s ∈ LP.syms, ∀ d ∈ LP.objDefs s, ∀ i, d.2.init = some i →
      ∀ sym off, DataItem.addr sym off ∈ i.flat.toList → ∀ b s', LP.resolve d.1 sym = some b →
        LP.syms[b]? = some s' → ∀ d' ∈ LP.objDecls s', d'.2.threadLocal = false) :
    LP.WF := by
  have hs : LP.syms = [⟨none, "t"⟩, ⟨none, "p"⟩] := by decide
  have hot : LP.objDecls ⟨none, "t"⟩ = [(0, gv "t" .external .tentative true)] := rfl
  have hop : LP.objDecls ⟨none, "p"⟩ = [(0, pAddrT)] := rfl
  have hdt : LP.objDefs ⟨none, "t"⟩ = [(0, gv "t" .external .tentative true)] := rfl
  have hdp : LP.objDefs ⟨none, "p"⟩ = [(0, pAddrT)] := rfl
  have hft : LP.funDecls ⟨none, "t"⟩ = [] := rfl
  have hfp : LP.funDecls ⟨none, "p"⟩ = [] := rfl
  have hfdt : LP.funDefs ⟨none, "t"⟩ = [] := rfl
  have hfdp : LP.funDefs ⟨none, "p"⟩ = [] := rfl
  have hr : ∀ (u : Nat) (P : Program), LP.units[u]? = some P → ∀ g ∈ P.globals.toList, ∀ i, g.init = some i →
      ∀ sym ∈ staticInitRefs i.typed, ∀ g' ∈ P.globals.toList, g'.symbol = sym → g'.threadLocal = false := by
    intro u P hP g hg i hi sym hsym
    rcases u with _ | u <;> simp [LP] at hP
    subst hP
    simp only [unitOf, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · simp [gv] at hi
    · simp only [pAddrT, gv, Option.some.injEq] at hi; subst hi; simp [staticInitRefs] at hsym
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, fun _ _ _ _ => rfl⟩
  · intro P hP; simp only [LP, List.mem_singleton] at hP; subst hP; rfl
  all_goals intro s hs'; rw [hs] at hs'
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
  all_goals rcases hs' with rfl | rfl
  all_goals simp only [hot, hop, hdt, hdp, hft, hfp, hfdt, hfdp, List.mem_singleton, List.not_mem_nil,
    forall_eq, false_implies, implies_true, List.length_nil, List.length_singleton]
  all_goals first
    | decide | trivial | rfl
    | exact Linked.compatTy_none (by decide)
    | exact ⟨rfl, Linked.compatTy_none (by decide)⟩
    | exact fun n n' h h' => by injection h.symm.trans h'
    | (intro h; exact absurd h (by decide))
    | exact ⟨trivial, Linked.compatTy_none (by decide)⟩
    | exact fun _ => rfl
    | (intro i hi; simp [gv] at hi; done)
    | (intro i hi sym off hm; simp [gv] at hi; done)
    | skip

/-- `_Thread_local int t;` only declared, and `_Bool b = (_Bool)&t;`, as a `Linked`
program may give it: the typed initialiser names `t`, and its flattened
form is an integer (no relocation), so `tlsNoAddr` cannot see it. The
typed initialiser's reference makes `t` a symbol of the program
(`usedSyms` counts it, #922). -/
def boolTy : QualType := .mk (.int .bool) {} none

def bRefT : GlobalVar :=
  { gv "b" .external .definition false
      (some { typed := .scalar (.mk (.conv .toBool (ex (.addrOf (ex (.var (.global "t"))))) false false [])
                boolTy .rvalue default),
              flat := #[.int 1 1] })
    with type := boolTy, align := 1 }

def LB : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitOf #[gv "t" .external .declaration true, bRefT] #[]] }

/-- **Nor may the typed form of a static initialiser name a thread-local
object** (6.6p7, p9): the units do not link. -/
theorem tls_typed_ref_unlinkable : LB.syms = [⟨none, "t"⟩, ⟨none, "b"⟩] ∧ ¬ LB.WF := by
  refine ⟨by decide, fun h => ?_⟩
  have := h.tlsNoRef 0 _ rfl bRefT (by simp [LB, unitOf]) _ rfl "t"
    (by simp [bRefT, gv, staticInitRefs, exprRefs, nodeRefs, ex]) (gv "t" .external .declaration true)
    (by simp [LB, unitOf]) rfl
  cases this

/-- **Only `tlsNoRef` refuses it**: were its typed initialiser allowed to
name `t`, the units would link (every other condition of `Linked.WF`
holds of `LB`). -/
theorem LB_wf_but_noRef
    (h : ∀ (u : Nat) (P : Program), LB.units[u]? = some P → ∀ g ∈ P.globals.toList, ∀ i, g.init = some i →
      ∀ sym ∈ staticInitRefs i.typed, ∀ g' ∈ P.globals.toList, g'.symbol = sym → g'.threadLocal = false) :
    LB.WF := by
  have hs : LB.syms = [⟨none, "t"⟩, ⟨none, "b"⟩] := by decide
  have ho : LB.objDecls ⟨none, "b"⟩ = [(0, bRefT)] := rfl
  have hod : LB.objDefs ⟨none, "b"⟩ = [(0, bRefT)] := rfl
  have hf : LB.funDecls ⟨none, "b"⟩ = [] := rfl
  have hfd : LB.funDefs ⟨none, "b"⟩ = [] := rfl
  have hot : LB.objDecls ⟨none, "t"⟩ = [(0, gv "t" .external .declaration true)] := rfl
  have hodt : LB.objDefs ⟨none, "t"⟩ = [] := rfl
  have hft : LB.funDecls ⟨none, "t"⟩ = [] := rfl
  have hfdt : LB.funDefs ⟨none, "t"⟩ = [] := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, fun _ _ _ _ => rfl⟩
  · intro P hP; simp only [LB, List.mem_singleton] at hP; subst hP; rfl
  all_goals intro s hs'; rw [hs] at hs'
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
  all_goals rcases hs' with rfl | rfl
  all_goals simp only [ho, hod, hf, hfd, hot, hodt, hft, hfdt, List.mem_singleton, List.not_mem_nil, forall_eq,
    false_implies, implies_true, List.length_nil, List.length_singleton]
  all_goals first
    | decide | trivial | rfl
    | exact Linked.compatTy_none (by decide)
    | exact ⟨rfl, Linked.compatTy_none (by decide)⟩
    | exact fun n n' h h' => by injection h.symm.trans h'
    | (intro h; exact absurd h (by decide))
    | (intro i hi sym off hm; simp only [bRefT, gv, Option.some.injEq] at hi; subst hi; simp at hm)
    | exact ⟨trivial, Linked.compatTy_none (by decide)⟩
    | exact fun _ => rfl

/-- `(_Bool)&t`, a scalar that names the thread-local `t`. -/
def tRefE : StaticInit :=
  .scalar (.mk (.conv .toBool (ex (.addrOf (ex (.var (.global "t"))))) false false []) boolTy .rvalue default)

/-- `struct { _Bool a, b; }` (composite 0) and `union { _Bool c; }`
(composite 1). -/
def aggComps : Array Composite :=
  #[{ tag := some "S", isUnion := false, members := #[{ name := some "a", type := boolTy, offset := 0 }, { name := some "b", type := boolTy, offset := 1 }],
      size := 2, align := 1, complete := true, hasFlexibleArray := false, packed := false },
    { tag := some "U", isUnion := true, members := #[{ name := some "c", type := boolTy, offset := 0 }],
      size := 1, align := 1, complete := true, hasFlexibleArray := false, packed := false }]

/-- `b` of type `ty`, with the typed initialiser `typed` and the
integer-only flattened form `flat` (no relocation). -/
def bAgg (ty : QualType) (typed : StaticInit) (flat : Array DataItem) : GlobalVar :=
  { gv "b" .external .definition false (some { typed, flat }) with type := ty, align := 1 }

/-- The units `_Thread_local int t;` and that `b`. -/
def LAgg (ty : QualType) (typed : StaticInit) (flat : Array DataItem) : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ unitOf #[gv "t" .external .declaration true, bAgg ty typed flat] #[] with
      composites := aggComps }] }

theorem lAgg_unlinkable (ty : QualType) (typed : StaticInit) (flat : Array DataItem)
    (hr : "t" ∈ staticInitRefs typed) : ¬ (LAgg ty typed flat).WF :=
  fun h => by
    have := h.tlsNoRef 0 _ rfl (bAgg ty typed flat) (by simp [unitOf]) _ rfl "t" hr
      (gv "t" .external .declaration true) (by simp [unitOf]) rfl
    cases this

/-- `_Bool b[2] = {0, (_Bool)&t};`, `struct S b = {0, (_Bool)&t};` and
`union U b = {(_Bool)&t};`, each with its type's flattened bytes. -/
def boolArr2 : QualType := .mk (.array boolTy (.fixed 2)) {} none
def sTy : QualType := .mk (.composite 0) {} none
def uTy : QualType := .mk (.composite 1) {} none
def LArr : Linked := LAgg boolArr2 (.array #[.zero, tRefE]) #[.int 1 0, .int 1 1]
def LStr : Linked := LAgg sTy (.struct #[.zero, tRefE]) #[.int 1 0, .int 1 1]
def LUni : Linked := LAgg uTy (.union 0 tRefE) #[.int 1 1]

/-- **A reference nested in an aggregate initialiser is refused too**
(`staticInitRefs` walks arrays, structures and unions), with no
relocation for `tlsNoAddr` to see. -/
theorem tls_nested_ref_unlinkable : ¬ LArr.WF ∧ ¬ LStr.WF ∧ ¬ LUni.WF := by
  refine ⟨lAgg_unlinkable _ _ _ ?_, lAgg_unlinkable _ _ _ ?_, lAgg_unlinkable _ _ _ ?_⟩ <;>
    simp [tRefE, staticInitRefs, staticArrRefs, staticListRefs, exprRefs, nodeRefs, ex]

/-- The hypothesis that `tlsNoRef` holds of `L`. -/
def NoRefOf (L : Linked) : Prop :=
  ∀ (u : Nat) (P : Program), L.units[u]? = some P → ∀ g ∈ P.globals.toList, ∀ i, g.init = some i →
    ∀ sym ∈ staticInitRefs i.typed, ∀ g' ∈ P.globals.toList, g'.symbol = sym → g'.threadLocal = false

/-- **Only `tlsNoRef` refuses them**: each is correctly sized and laid
out, and every other condition of `Linked.WF` holds. -/
theorem lArr_wf_but_noRef (h : NoRefOf LArr) : LArr.WF := by
  have hs : LArr.syms = [⟨none, "t"⟩, ⟨none, "b"⟩] := by decide
  have hot : LArr.objDecls ⟨none, "t"⟩ = [(0, gv "t" .external .declaration true)] := rfl
  have hodt : LArr.objDefs ⟨none, "t"⟩ = [] := rfl
  have hft : LArr.funDecls ⟨none, "t"⟩ = [] := rfl
  have hfdt : LArr.funDefs ⟨none, "t"⟩ = [] := rfl
  have ho : LArr.objDecls ⟨none, "b"⟩ = [(0, bAgg boolArr2 (.array #[.zero, tRefE]) #[.int 1 0, .int 1 1])] := rfl
  have hod : LArr.objDefs ⟨none, "b"⟩ = [(0, bAgg boolArr2 (.array #[.zero, tRefE]) #[.int 1 0, .int 1 1])] := rfl
  have hf : LArr.funDecls ⟨none, "b"⟩ = [] := rfl
  have hfd : LArr.funDefs ⟨none, "b"⟩ = [] := rfl
  agg_wf_tac

theorem lStr_wf_but_noRef (h : NoRefOf LStr) : LStr.WF := by
  have hs : LStr.syms = [⟨none, "t"⟩, ⟨none, "b"⟩] := by decide
  have hot : LStr.objDecls ⟨none, "t"⟩ = [(0, gv "t" .external .declaration true)] := rfl
  have hodt : LStr.objDefs ⟨none, "t"⟩ = [] := rfl
  have hft : LStr.funDecls ⟨none, "t"⟩ = [] := rfl
  have hfdt : LStr.funDefs ⟨none, "t"⟩ = [] := rfl
  have ho : LStr.objDecls ⟨none, "b"⟩ = [(0, bAgg sTy (.struct #[.zero, tRefE]) #[.int 1 0, .int 1 1])] := rfl
  have hod : LStr.objDefs ⟨none, "b"⟩ = [(0, bAgg sTy (.struct #[.zero, tRefE]) #[.int 1 0, .int 1 1])] := rfl
  have hf : LStr.funDecls ⟨none, "b"⟩ = [] := rfl
  have hfd : LStr.funDefs ⟨none, "b"⟩ = [] := rfl
  agg_wf_tac

theorem lUni_wf_but_noRef (h : NoRefOf LUni) : LUni.WF := by
  have hs : LUni.syms = [⟨none, "t"⟩, ⟨none, "b"⟩] := by decide
  have hot : LUni.objDecls ⟨none, "t"⟩ = [(0, gv "t" .external .declaration true)] := rfl
  have hodt : LUni.objDefs ⟨none, "t"⟩ = [] := rfl
  have hft : LUni.funDecls ⟨none, "t"⟩ = [] := rfl
  have hfdt : LUni.funDefs ⟨none, "t"⟩ = [] := rfl
  have ho : LUni.objDecls ⟨none, "b"⟩ = [(0, bAgg uTy (.union 0 tRefE) #[.int 1 1])] := rfl
  have hod : LUni.objDefs ⟨none, "b"⟩ = [(0, bAgg uTy (.union 0 tRefE) #[.int 1 1])] := rfl
  have hf : LUni.funDecls ⟨none, "b"⟩ = [] := rfl
  have hfd : LUni.funDefs ⟨none, "b"⟩ = [] := rfl
  agg_wf_tac

/-- `&g`, as the frontend gives it: an rvalue of type `int *`. -/
def addrG : Ast.Expr := .mk (.addrOf (ex (.var (.global "g")))) intPtrTy .rvalue default

/-- `int g; _Thread_local int *q = &g;`, which GCC accepts. -/
def qAddrG : GlobalVar :=
  { gv "q" .external .definition true
      (some { typed := .scalar addrG, flat := #[.addr "g" 0] })
    with type := intPtrTy, align := 8 }

def LQ : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitOf #[gv "g" .external .tentative false, qAddrG] #[]] }

/-- **A thread-local object's initialiser may take the address of a
static object** (an address constant, 6.6p9): `tlsNoAddr` holds. -/
theorem tls_init_static_addr_ok :
    ∀ s ∈ LQ.syms, ∀ d ∈ LQ.objDefs s, ∀ i, d.2.init = some i →
      ∀ sym off, DataItem.addr sym off ∈ i.flat.toList → ∀ b s', LQ.resolve d.1 sym = some b →
        LQ.syms[b]? = some s' → ∀ d' ∈ LQ.objDecls s', d'.2.threadLocal = false := by
  have hs : LQ.syms = [⟨none, "g"⟩, ⟨none, "q"⟩] := by decide
  intro s h
  rw [hs] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · have : LQ.objDefs ⟨none, "g"⟩ = [(0, gv "g" .external .tentative false)] := rfl
    rw [this]; intro d hd i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; cases hi
  · have : LQ.objDefs ⟨none, "q"⟩ = [(0, qAddrG)] := rfl
    rw [this]; intro d hd i hi sym off hm b s' hr hb d' hd'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; cases hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, DataItem.addr.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    have hr' : LQ.resolve 0 "g" = some 0 := by decide
    rw [hr'] at hr; cases hr
    rw [hs] at hb; cases hb
    have : LQ.objDecls ⟨none, "g"⟩ = [(0, gv "g" .external .tentative false)] := rfl
    rw [this] at hd'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
    subst hd'; rfl

/-- Two units, each with a function-scope `static _Thread_local int d;`
(no linkage, lifted to a global of its unit). -/
def LS : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitOf #[gv "d" .none .tentative true] #[useFd "f" "d"],
      unitOf #[gv "d" .none .tentative true] #[useFd "main" "d"]] }

/-- **A block-scope thread-local object is its unit's own** (6.2.2p6):
two blocks, so two main-thread instances. -/
theorem tls_block_static_distinct : LS.resolve 0 "d" = some 0 ∧ LS.resolve 1 "d" = some 2 := by decide

/-! ### A valid program links and starts

Unit 0: `_Thread_local int x = 3; int g; _Thread_local int *q = &g;`;
unit 1: a declaration of `_Thread_local int x` and `int f(void) { return
x; }`. Strict C17 accepts both units. -/

def unitV0 : Program := unitOf #[gv "x" .external .definition true init3, gv "g" .external .tentative false, qAddrG] #[]
def unitV1 : Program := unitOf #[gv "x" .external .declaration true] #[useFd "f" "x"]

def LV : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitV0, unitV1] }

theorem LV_syms : LV.syms = [⟨none, "x"⟩, ⟨none, "g"⟩, ⟨none, "q"⟩, ⟨none, "f"⟩] := by decide

theorem LV_objDecls_x : LV.objDecls ⟨none, "x"⟩ =
    [(0, gv "x" .external .definition true init3), (1, gv "x" .external .declaration true)] := rfl
theorem LV_objDecls_g : LV.objDecls ⟨none, "g"⟩ = [(0, gv "g" .external .tentative false)] := rfl
theorem LV_objDecls_q : LV.objDecls ⟨none, "q"⟩ = [(0, qAddrG)] := rfl
theorem LV_objDecls_f : LV.objDecls ⟨none, "f"⟩ = [] := rfl
theorem LV_objDefs_x : LV.objDefs ⟨none, "x"⟩ = [(0, gv "x" .external .definition true init3)] := rfl
theorem LV_objDefs_g : LV.objDefs ⟨none, "g"⟩ = [(0, gv "g" .external .tentative false)] := rfl
theorem LV_objDefs_q : LV.objDefs ⟨none, "q"⟩ = [(0, qAddrG)] := rfl
theorem LV_objDefs_f : LV.objDefs ⟨none, "f"⟩ = [] := rfl
theorem LV_funDecls_obj (n : String) (h : n = "x" ∨ n = "g" ∨ n = "q") : LV.funDecls ⟨none, n⟩ = [] := by
  rcases h with rfl | rfl | rfl <;> rfl
theorem LV_funDecls_f : LV.funDecls ⟨none, "f"⟩ = [(1, useFd "f" "x")] := rfl
theorem LV_funDefs_f : LV.funDefs ⟨none, "f"⟩ =
    [(1, useFd "f" "x", { params := #[], locals := #[], body := .ret (some (readG "x")) })] := rfl

/-- `g`, which `q`'s initialiser names, is not thread-local. -/
theorem LV_g_not_tls : ∀ b s', LV.resolve 0 "g" = some b → LV.syms[b]? = some s' →
    ∀ d' ∈ LV.objDecls s', d'.2.threadLocal = false := by
  intro b s' hr hb d' hd'
  have hr' : LV.resolve 0 "g" = some 1 := by decide
  rw [hr'] at hr; cases hr
  rw [LV_syms] at hb; cases hb
  rw [LV_objDecls_g] at hd'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
  subst hd'; rfl

/-- **The program links** (`Linked.WF`, every condition, the thread-local
ones included). -/
theorem LV_wf : LV.WF := by
  have hr : ∀ (u : Nat) (P : Program), LV.units[u]? = some P → ∀ g ∈ P.globals.toList, ∀ i, g.init = some i →
      ∀ sym ∈ staticInitRefs i.typed, ∀ g' ∈ P.globals.toList, g'.symbol = sym → g'.threadLocal = false := by
    intro u P hP g hg i hi sym hsym g' hg' he
    rcases u with _ | _ | u <;> simp [LV] at hP <;> subst hP
    · simp only [unitV0, unitOf, List.mem_cons, List.not_mem_nil, or_false] at hg hg'
      rcases hg with rfl | rfl | rfl
      · simp only [gv, Option.some.injEq] at hi; subst hi
        simp [init3, staticInitRefs, exprRefs, nodeRefs, ex] at hsym
      · simp [gv] at hi
      · simp only [qAddrG, gv, Option.some.injEq] at hi; subst hi
        simp [staticInitRefs, exprRefs, nodeRefs, ex, addrG] at hsym; subst hsym
        rcases hg' with rfl | rfl | rfl <;> simp_all [gv, qAddrG]
    · simp only [unitV1, unitOf, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; simp [gv] at hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, fun _ _ _ _ => rfl⟩
  · intro P hP
    simp only [LV, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;> rfl
  all_goals intro s hs; rw [LV_syms] at hs
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  all_goals rcases hs with rfl | rfl | rfl | rfl
  all_goals simp only [LV_objDecls_x, LV_objDecls_g, LV_objDecls_q, LV_objDecls_f, LV_objDefs_x, LV_objDefs_g,
    LV_objDefs_q, LV_objDefs_f, LV_funDecls_obj "x" (by simp), LV_funDecls_obj "g" (by simp),
    LV_funDecls_obj "q" (by simp), LV_funDecls_f, LV_funDefs_f, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, false_implies, implies_true, List.length_nil, List.length_cons,
    and_true, true_and]
  all_goals first
    | decide
    | trivial
    | exact Linked.compatTy_none (by decide)
    | exact ⟨Linked.compatTy_none (by decide), Linked.compatTy_none (by decide)⟩
    | (intro h; exact absurd h (by decide))
    | (refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> first | rfl | exact Linked.compatTy_none (by decide))
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact fun _ => rfl
    | exact fun n n' h h' => by injection h.symm.trans (Eq.trans (by decide) h')
    | (refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> exact fun n n' h h' => by injection h.symm.trans (Eq.trans (by decide) h'))
    | (intro i hi; simp [gv] at hi; done)
    | (intro i hi sym off hm; simp only [gv, Option.some.injEq] at hi; subst hi; simp [init3] at hm)
    | skip
  -- `q = &g`: `g` is not thread-local.
  · intro i hi sym off hm
    cases hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, DataItem.addr.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact LV_g_not_tls

/-! ### The main thread's instances -/

/-- `_Thread_local int x = 3; int g; int main(void) { return x; }`. -/
def LT : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitOf #[gv "x" .external .definition true init3, gv "g" .external .tentative false]
      #[useFd "main" "x"]] }

/-- The bytes of `x`'s initialiser. -/
def bytes3 : List AByte := [.int 3, .int 0, .int 0, .int 0]

theorem x_isTls : LT.IsTls ⟨none, "x"⟩ := ⟨_, List.mem_cons_self, rfl⟩

/-- The startup block of `x`, of any thread: its initialiser's bytes. -/
theorem x_block_bytes {blk : Block} (h : InitBlock LT ⟨none, "x"⟩ blk) :
    blk.size = 4 ∧ ∀ i, blk.contents i = bytes3.getD i .undef := by
  have hdef : LT.objDefs ⟨none, "x"⟩ = [(0, gv "x" .external .definition true init3)] := rfl
  cases h with
  | fnUnit hd => have : LT.funDefs ⟨none, "x"⟩ = [] := rfl; rw [this] at hd; cases hd
  | fnEnv hd => exact absurd hd (by decide)
  | objUnit hd hs hb hsz _ _ _ hc =>
    rw [hdef] at hd; cases hd
    have hs' : objSize LT.target (LT.comps 0) (LT.enums 0) (gv "x" .external .definition true init3).type.ty = some 4 := rfl
    rw [hs'] at hs; cases hs
    have : initBytes LT 0 (gv "x" .external .definition true init3) 4 = some bytes3 := by decide
    rw [this] at hb; cases hb
    exact ⟨hsz, hc⟩
  | objEnv _ hd => rw [hdef] at hd; cases hd

/-- **The main thread's instances at startup**: in every startup memory,
the block of a thread-local symbol is an instance of it for a thread
started at time 0, the main thread's. -/
theorem main_instances {L : Linked} {m : Mem} (hm : InitMem L m) {b : BlockId} {s : Sym}
    (hs : L.syms[b]? = some s) (ht : L.IsTls s) :
    ∃ blk, L.mainTls b = some b ∧ m.blocks b = some blk ∧ TlsInstance L m b 0 blk := by
  obtain ⟨blk, hb, -, ha, hborn, hd⟩ := hm.blocks b s hs
  obtain ⟨d, hd', htl⟩ := ht
  have htls : L.tlsBlock b = true := by
    simp only [Linked.tlsBlock, hs, List.any_eq_true]; exact ⟨d, hd', htl⟩
  exact ⟨blk, rfl, hb, htls, ⟨blk, hb, by simp⟩, ha, hborn, hd, hm.notRegLike _ _ hb⟩

/-- **The main thread's instance of `x` is its startup block**, an
instance for the thread started at time 0, holding `3` (6.2.4p4:
initialised when the thread starts, as a static object is, 6.7.9p10). -/
theorem main_instance_init (m : Mem) (hm : InitMem LT m) :
    ∃ blk, LT.mainTls 0 = some 0 ∧ m.blocks 0 = some blk ∧ TlsInstance LT m 0 0 blk ∧
      ∀ i, blk.contents i = bytes3.getD i .undef := by
  obtain ⟨blk, h0, hb, hi⟩ := main_instances hm (b := 0) (by decide) x_isTls
  obtain ⟨blk', hb', hinit, -⟩ := hm.blocks 0 ⟨none, "x"⟩ (by decide)
  rw [hb] at hb'; cases hb'
  exact ⟨blk, h0, hb, hi, (x_block_bytes hinit).2⟩

/-- **A fresh instance** (of a thread started later, at time `t`) holds
the initialiser too, as the startup block held it, not another thread's
current value, and lives from `t`. -/
theorem fresh_instance_init (m₀ : Mem) (hm : InitMem LT m₀) (t : Nat) (blk : Block)
    (h : TlsInstance LT m₀ 0 t blk) : blk.contents 0 = .int 3 ∧ blk.born = t ∧ blk.alive = true := by
  obtain ⟨blk₀, hb₀, -, -, -, -, hc, -⟩ := h.image
  obtain ⟨blk', hb', hinit, -⟩ := hm.blocks 0 ⟨none, "x"⟩ (by decide)
  rw [hb₀] at hb'; cases hb'
  exact ⟨by rw [hc]; exact (x_block_bytes hinit).2 0, h.born, h.alive⟩

/-- **The block `Linked.tlsBlockOf` gives is the startup block's**
(`InitBlock`), for a thread-local object a unit defines, alive from the
thread's start. -/
theorem tlsBlockOf_init {L : Linked} {s : Sym} {t : Nat} {blk : Block} (h : L.tlsBlockOf s t = some blk) :
    (L.objDecls s).any (·.2.threadLocal) = true ∧ (∃ u g, L.objDefs s = [(u, g)]) ∧
      InitBlock L s blk ∧ blk.alive = true ∧ blk.born = t ∧ blk.died = none ∧ blk.regLike = false ∧
      blk.eff = fun _ => none := by
  unfold Linked.tlsBlockOf at h
  split at h
  · cases h
  rename_i htl
  split at h
  · rename_i u g hd
    split at h
    · rename_i n hn
      obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨by simpa using htl, ⟨u, g, hd⟩, .objUnit hd hn hbs rfl rfl rfl rfl (fun _ => rfl) rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  · cases h

/-- In a program that links, the startup block of an object a unit
defines is determined by the definition (`InitBlock.objUnit`). -/
theorem objUnit_eq {L : Linked} {s : Sym} {u : Nat} {g : GlobalVar} {blk : Block} (hw : L.WF) (hsym : s ∈ L.syms)
    (hd : L.objDefs s = [(u, g)]) (h : InitBlock L s blk) :
    ∃ n bs, objSize L.target (L.comps u) (L.enums u) g.type.ty = some n ∧ initBytes L u g n = some bs ∧ blk.size = n ∧
      blk.align = g.align ∧ blk.kind = .object true ∧ blk.owner = .unit ∧ (∀ i, blk.contents i = bs.getD i .undef) ∧
      blk.ty = L.declTy u g.type := by
  have hne : L.objDecls s ≠ [] := fun h0 => by simp [Linked.objDefs, h0] at hd
  have hf : L.funDecls s = [] := (hw.oneKind s hsym).resolve_left hne
  cases h with
  | objUnit hd' hn hb hs ha hk ho hc hty => rw [hd] at hd'; cases hd'; exact ⟨_, _, hn, hb, hs, ha, hk, ho, hc, hty⟩
  | objEnv _ hd' => rw [hd] at hd'; cases hd'
  | fnUnit hd' => simp [Linked.funDefs, hf] at hd'
  | fnEnv hd' => exact absurd hf hd'

/-- **An allocated instance is an instance** (`TlsInstance`) for a thread
started now (`m.clock`), a copy of the startup block `b₀` of a program
that links, at the next block; the allocation moves on to the block
after it, keeping every other block, and leaves the clock for the
thread's start to advance once (`Mem.threadStart`). -/
theorem allocTls_instance {L : Linked} {m₀ m m' : Mem} {s : Sym} {b₀ b : Nat} (hw : L.WF) (hm₀ : InitMem L m₀)
    (hs : L.syms[b₀]? = some s) (h : m.allocTls L s = some (m', b)) :
    b = m.next ∧ m'.next = m.next + 1 ∧ m'.clock = m.clock ∧
      (∀ b', b' ≠ b → m'.blocks b' = m.blocks b') ∧ ∃ blk, m'.blocks b = some blk ∧ TlsInstance L m₀ b₀ m.clock blk := by
  unfold Mem.allocTls at h
  obtain ⟨blk, hb, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  obtain ⟨htl, ⟨u, g, hd⟩, hi, ha, hborn, hdied, hrl, heff⟩ := tlsBlockOf_init hb
  obtain ⟨blk₀, hb₀, hi₀, -⟩ := hm₀.blocks b₀ s hs
  have hsym : s ∈ L.syms := List.mem_of_getElem? hs
  obtain ⟨n, bs, hn, hbs, h1, h2, h3, h4, h5, h7⟩ := objUnit_eq hw hsym hd hi
  obtain ⟨n', bs', hn', hbs', h1', h2', h3', h4', h5', h7'⟩ := objUnit_eq hw hsym hd hi₀
  rw [hn] at hn'; cases hn'; rw [hbs] at hbs'; cases hbs'
  have htls : L.tlsBlock b₀ = true := by simp only [Linked.tlsBlock, hs]; exact htl
  refine ⟨rfl, rfl, rfl, fun b' hb' => by simp [Mem.update, hb'], blk, by simp [Mem.update], htls,
    ⟨blk₀, hb₀, by rw [h1, h1'], by rw [h2, h2'], by rw [h3, h3'], by rw [h4, h4'],
      funext fun i => by rw [h5, h5'], by rw [h7, h7'], by rw [heff, hm₀.noEff b₀ blk₀ hb₀]⟩, ha, hborn, hdied, hrl⟩

/-! #### A startup memory of the valid program `LV` -/

def bytesG : List AByte := List.replicate 4 (.int 0)
def bytesQ : List AByte := (List.range 8).map fun i => .frag (.blk 1 0 .whole) i

/-- A block of `LV`'s startup memory: shared, exposed, revealed at `a`. -/
def vBlk (size align a : Nat) (contents : Nat → AByte) (kind : BlockKind) (ty : DeclTy) : Block :=
  { size, align, contents, alive := true, addr := some a, exposed := true, born := 0, died := none,
    shared := true, kind, owner := .unit, ty }

def mV₀ : Mem where
  blocks := fun b =>
    if b = 0 then some (vBlk 4 4 16 (fun i => bytes3.getD i .undef) (.object true) (LV.declTy 0 (gv "x" .external .definition true init3).type))
    else if b = 1 then some (vBlk 4 4 32 (fun i => bytesG.getD i .undef) (.object true) (LV.declTy 0 (gv "g" .external .tentative false).type))
    else if b = 2 then some (vBlk 8 8 48 (fun i => bytesQ.getD i .undef) (.object true) (LV.declTy 0 qAddrG.type))
    else if b = 3 then some (vBlk 1 1 64 (fun _ => .undef) (.function (some 1) "f") .untyped)
    else none
  next := 4
  clock := 1
  ambRep := id
  vaSlots := fun _ _ => none
  vaLive := fun _ _ => false
  retMasks := []
  handoffViews := []

/-- `mV₀` with its own shared view as the one view at a handoff
(`InitMem.handoffViews`, #699). -/
def mV : Mem := { mV₀ with handoffViews := [mV₀.sharedView] }

theorem mV_blocks (b : Nat) (blk : Block) (h : mV.blocks b = some blk) :
    b < 4 ∧ blk.addr = some (16 * (b + 1)) ∧ blk.shared = true ∧ blk.exposed = true ∧ blk.owner = .unit ∧
      blk.size ≤ 8 ∧ blk.align ∣ 16 ∧ blk.alive = true ∧ blk.died = none := by
  simp only [mV, mV₀] at h
  split at h; · cases h; subst_vars; decide
  split at h; · cases h; subst_vars; decide
  split at h; · cases h; subst_vars; decide
  split at h; · cases h; subst_vars; decide
  cases h

/-- **The valid program has a startup memory**: `mV` is one (`InitMem`),
with the main thread's instance of `x` holding 3 and that of `q` the
whole pointer `&g`. -/
theorem LV_initMem : InitMem LV mV := by
  have hstr : LV.strs = [] := by decide
  refine ⟨(by decide), rfl, ?_, (fun i x h => by rw [hstr] at h; cases h), ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl,
    ⟨fun b => 16 * (b + 1), ?_, ?_, ?_⟩, fun _ _ => rfl, fun _ _ => rfl,
    fun b blk hb => by
    revert hb; simp only [mV, mV₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; rfl) | simp at hb,
    fun b blk hb => by
    revert hb; simp only [mV, mV₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; rfl) | simp at hb,
    fun b blk hb => by
    revert hb; simp only [mV, mV₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; exact (Linked.loaderDataOf_nil rfl _).symm) | simp at hb,
    rfl, rfl, fun b blk hb ho _ => by
    revert hb; simp only [mV, mV₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; first | (simp [vBlk, Block.isObject] at ho; done) | exact trivial) | simp at hb,
    fun b blk hb => by
    first | rfl | (revert hb; simp only [mV, mV₀]; intro hb; repeat' split at hb
                   all_goals first | (injection hb with hb; subst hb; rfl) | simp at hb)⟩
  · intro b s hs
    rw [LV_syms] at hs
    match b, hs with
    | 0, hs =>
      cases hs
      exact ⟨_, rfl, .objUnit LV_objDefs_x rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl, rfl, rfl, rfl⟩
    | 1, hs =>
      cases hs
      exact ⟨_, rfl, .objUnit LV_objDefs_g rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl, rfl, rfl, rfl⟩
    | 2, hs =>
      cases hs
      exact ⟨_, rfl, .objUnit LV_objDefs_q rfl (by decide) rfl rfl rfl rfl (fun _ => rfl) rfl, rfl, rfl, rfl⟩
    | 3, hs =>
      cases hs
      exact ⟨_, rfl, .fnUnit LV_funDefs_f rfl rfl rfl rfl rfl, rfl, rfl, rfl⟩
  · intro b h1 h2; rw [LV_syms, hstr] at h1; simp only [mV, mV₀, List.length_cons, List.length_nil] at h1 h2; omega
  · intro b h
    have : b ≠ 0 ∧ b ≠ 1 ∧ b ≠ 2 ∧ b ≠ 3 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd h (by decide))
    simp [mV, mV₀, this]
  · intro b blk hb ho
    rw [(mV_blocks b blk hb).2.2.2.2.1] at ho; cases ho
  · intro b blk hb
    obtain ⟨hlt, -, hsh, -⟩ := mV_blocks b blk hb
    rw [hsh]
    refine ⟨fun _ => .sym (s := ⟨none, ["x", "g", "q", "f"][b]'(by simpa using hlt)⟩) ?_ rfl (Linked.loaderDataOf_nil rfl _), fun _ => rfl⟩
    rw [LV_syms]
    match b, hlt with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · intro b blk hb; obtain ⟨-, -, hsh, hex, -⟩ := mV_blocks b blk hb; rw [hsh, hex]
  · intro b blk hb; obtain ⟨-, ha, hsh, -⟩ := mV_blocks b blk hb; rw [hsh, ha]; rfl
  · intro b blk hb
    obtain ⟨hlt, ha, -, -, -, hsz, hal, -⟩ := mV_blocks b blk hb
    dsimp only
    refine Block.placed_of_le (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hal ⟨b + 1, rfl⟩)) (by omega)
      (by unfold Mem.addrBound; omega) fun a h => by rw [ha] at h; cases h; rfl
  · intro b b' blk blk' hne hb hb' _ _
    obtain ⟨-, -, -, -, -, hsz, -⟩ := mV_blocks b blk hb
    obtain ⟨-, -, -, -, -, hsz', -⟩ := mV_blocks b' blk' hb'
    dsimp only
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · left; omega
    · right; omega
  · intro c hc; cases hc

/-- **No startup block is `register`-like** (`InitMem.notRegLike`, C17
6.3.2.1p2's `register` case being of automatic storage only): `mV` with
every block marked `register`-like is not a startup memory of `LV`. -/
theorem regLike_not_init :
    ¬ InitMem LV { mV with blocks := fun b => (mV.blocks b).map fun blk => { blk with regLike := true } } :=
  fun h => by
    have := h.notRegLike 0 _ rfl
    simp at this

/-- **A character read of a never-written byte of a startup block picks
it** (`Mem.LoadChar.pick`): the block has static or thread storage
duration, so it is not `register`-like (`InitMem.notRegLike`), as when
`__builtin_memcpy` copies an uninitialised local's bytes into a static. -/
theorem init_read_picks {L : Linked} {m m' : Mem} {s : Bool} {al : Nat} {p : Ptr} {b off : Nat} {blk : Block}
    (hm : InitMem L m) (hl : m.Load (.int 1 s) al p b off m' .undef) (hb : m.blocks b = some blk)
    (hu : blk.contents off = .undef) (x : BitVec 8) :
    m.LoadChar s al p b off (m'.update b (Mem.setBytes blk off [.int x])) (.int (intOfBytes s [x])) :=
  .pick hl hb (hm.notRegLike _ _ hb) hu

/-- **...and after a copy of an indeterminate byte into it**, from any
startup memory (`__builtin_memcpy(&s, &c, 1)` with `s` a static and `c`
a never-written local, C17 7.24.2.1p2): the startup block's byte is now
`.undef`, and the next character read of it picks, since the copy keeps
the block's `regLike = false` (`InitMem.notRegLike`; C17 6.7.9p10 gives
the static its zero before the copy). -/
theorem init_copy_read_picks {L : Linked} {m m' : Mem} {s : Bool} {al : Nat} {p : Ptr} {b off : Nat} {blk : Block}
    (hm : InitMem L m) (hb : m.blocks b = some blk) (x : BitVec 8)
    (hl : (m.update b (Mem.setBytes blk off [.undef])).Load (.int 1 s) al p b off m' .undef) :
    (m.update b (Mem.setBytes blk off [.undef])).LoadChar s al p b off
      (m'.update b (Mem.setBytes (Mem.setBytes blk off [.undef]) off [.int x])) (.int (intOfBytes s [x])) :=
  .pick hl (by simp [Mem.update]) (by simpa [Mem.setBytes] using hm.notRegLike _ _ hb) (by simp [Mem.setBytes])

/-- A never-written automatic `unsigned char c` (block 4), addressed, so
not `register`-like, beside `LV`'s startup memory `mV`. -/
def cLocal : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 1,
    died := none, shared := false, kind := .object true, owner := .unit,
    ty := LV.declTy 0 (.mk (.int .uchar) {} none) }
def mC : Mem := { mV with blocks := fun b => if b = 4 then some cLocal else mV.blocks b, next := 5 }
/-- `mC` after `__builtin_memcpy(&g, &c, 1)`: `g`'s byte 0 is now `.undef`. -/
def gBlk : Block := vBlk 4 4 32 (fun i => bytesG.getD i .undef) (.object true) (LV.declTy 0 (gv "g" .external .tentative false).type)
def mC' : Mem := mC.update 1 (Mem.setBytes gBlk 0 [.undef])

/-- **The startup scenario `init_read_picks` names, from a startup
memory**: from `mV` (a startup memory of `LV`, `LV_initMem`) with a
never-written local `c` beside it, `__builtin_memcpy(&g, &c, 1)` copies
`c`'s indeterminate byte into the static `g` (C17 7.24.2.1p2), and the
next character read of `g`'s byte picks (`Mem.LoadChar.pick`): `g` is no
`register`-like object, as `InitMem.notRegLike` has it for every startup
block, so `static unsigned char s; unsigned char c;
__builtin_memcpy(&s, &c, 1); return s + 1;` is defined. -/
theorem memcpy_then_read_picks (X : Ctx) (ty : QualType) (x : BitVec 8) :
    Red X (.op (.builtin .memcpy ⟨[]⟩ "__builtin_memcpy" false) ty
        [.val (.ptr (.blk 1 0 .whole)) [], .val (.ptr (.blk 4 0 .whole)) [], .val (.int 1) []]) mC
      (.val (.ptr (.blk 1 0 .whole)) []) mC' ∧
    mC'.LoadV (.int 1 false) 1 (.blk 1 0 .whole) 1 0 (mC'.update 1 (Mem.setBytes (Mem.setBytes gBlk 0 [.undef]) 0 [.int x]))
      (.int (intOfBytes false [x])) := by
  have hg : mV.blocks 1 = some gBlk := rfl
  have hrl : gBlk.regLike = false := LV_initMem.notRegLike 1 _ hg
  refine ⟨?_, .char (.pick (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
    (.indet (by simp) (by simp)
      (.other (fun _ _ h => by simp [Mem.setBytes] at h) .nil) rfl)) rfl hrl
    (by simp [Mem.setBytes]))⟩
  have h := Red.memcpy (X := X) (args := ⟨[]⟩) (nm := "__builtin_memcpy") (fe := false) (ty := ty)
    (d := .blk 1 0 .whole) (s := .blk 4 0 .whole) (n := 1) (fd := []) (fs := []) (fn := []) (m := mC) (bd := 1) (od := 0)
    (bs := 4) (os := 0) (blkd := gBlk) (blks := cLocal)
    (by
      intro i j f g' _ hf _ hc
      obtain ⟨y, hy, _⟩ := hc
      have hf' := List.mem_of_getElem? hf
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hf'
      subst hf'; cases hy)
    (by decide) (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _))
    (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl (.inl (by decide))
  simpa [Mem.commit, Mem.getBytes, cLocal, mC', mC, Footprint.settleCall] using h

/-- **No later thread's instance is `register`-like** (`TlsInstance.regLike`):
a block marked so is no instance of `x`, whatever else it holds. -/
theorem regLike_not_instance (t : Nat) (blk : Block) :
    ¬ TlsInstance LV mV 0 t { blk with regLike := true } :=
  fun h => by
    have := h.regLike
    simp at this

/-- **`LV` links, `mV` is a startup memory of it, and its static
initialisers' addresses are within their objects** (`InitAddrsOK`; the
typed initialisers: `LV_initExprs`, and so `LV_boots`). -/
theorem LV_starts : LV.WF ∧ InitMem LV mV ∧ InitAddrsOK LV mV := by
  refine ⟨LV_wf, LV_initMem, ?_⟩
  intro s hs d hd i hi sym off hm
  rw [LV_syms] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · rw [LV_objDefs_x] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd
    simp only [gv, Option.some.injEq] at hi; subst hi; simp [init3] at hm
  · rw [LV_objDefs_g] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd
    simp [gv] at hi
  · rw [LV_objDefs_q] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd
    simp only [qAddrG, gv, Option.some.injEq] at hi; subst hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, DataItem.addr.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨1, _, by decide, rfl, by decide, by decide⟩
  · rw [LV_objDefs_f] at hd; cases hd

/-! The typed initialisers of `LV` are defined too (`InitExprsOK`):
every evaluation of `3` and of `&g` stays among the expressions `LVS`,
none of which is undefined. -/

/-- The expressions an evaluation of `LV`'s typed initialisers reaches. -/
inductive LVS : RExpr → Prop
  | three : LVS (.src (ex (.intConst 3)))
  | addr : LVS (.src addrG)
  | var : LVS (.src (ex (.var (.global "g"))))
  | opSrc : LVS (.op (.addrOf (ex (.var (.global "g")))) intPtrTy [.src (ex (.var (.global "g")))])
  | opLoc (p fp) : LVS (.op (.addrOf (ex (.var (.global "g")))) intPtrTy [.loc p fp])
  | val (v fp) : LVS (.val v fp)
  | loc (p fp) : LVS (.loc p fp)

theorem lvs_red {X : Ctx} {r r' : RExpr} {m m₁ : Mem} (h : LVS r) (hr : Red X r m r' m₁) : LVS r' := by
  cases h <;> cases hr
  all_goals first
    | exact absurd ‹storeLhs _ = some _› (by simp [storeLhs])
    | exact .val _ _ | exact .loc _ _
    | (rename_i hk; simp only [kidsOf, Option.some.injEq] at hk; subst hk; exact .opSrc)
    | (rename_i hk; cases hk)
    | exact absurd (List.mem_of_getElem? ‹_ = some (RExpr.pend _ _)›) (by simp)

theorem lvs_plug {e r r' e₁ : RExpr} (h : LVS e) (hp : Plug e r r' e₁) :
    LVS r ∧ (∀ X m m₁, Red X r m r' m₁ → LVS e₁) := by
  cases h <;> cases hp
  case opSrc.kid i k k' hi hk =>
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
      cases hk
      refine ⟨.var, fun X m m₁ hr => ?_⟩
      cases hr with
      | globalVar => exact .opLoc _ _
      | unfold hk => cases hk
      | vmUnfold hk => cases hk
    · simp at hi
  case opLoc.kid i k k' hi hk =>
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
      cases hk
      exact ⟨.loc _ _, fun X m m₁ hr => by cases hr⟩
    · simp at hi
  all_goals exact ⟨by constructor, fun _ _ _ hr => lvs_red (by constructor) hr⟩

theorem lvs_star {X : Ctx} {e e₁ : RExpr} {m m₁ : Mem} (hs : RedStar X e m e₁ m₁) (h : LVS e) : LVS e₁ := by
  induction hs with
  | refl => exact h
  | step hp hr _ ih => exact ih ((lvs_plug h hp).2 _ _ _ hr)

theorem lvs_not_wrong {X : Ctx} {r : RExpr} {m : Mem} (h : LVS r) : ¬ RedWrong X r m := by
  rintro (⟨hin, hno⟩ | hub)
  · cases h <;> simp [RedInSlice, RExpr.done] at hin
    exact hno ⟨_, _, .addrOf⟩
  · cases hub with
    | ptrToIntRange => cases h
    | picked _ hr => cases h <;> simp [RedReadsPick, readTarget] at hr
    | fcompoundBack => cases h
    | nullptrAccess hn _ _ => cases h <;> cases hn
    | bfFcompoundBack => cases h
    | bitField _ hbf _ => cases h <;> cases hbf
    | held => cases h
    | earlyRead => cases h
    | earlyVolObj => cases h
    | bitFieldAt => cases h
    | litStoreUB => cases h
    | litStoreBFUB => cases h
    | litZeroBFUB => cases h
    | volCplxLoad => cases h
    | volCplxStore => cases h
    | sqrtOperand => cases h
    | placed _ hin hno =>
      cases h <;> simp [RedInSlice, RExpr.done] at hin
      exact hno ⟨_, _, .addrOf⟩
    | volObj ha => cases h <;> cases ha
    | volCopy => cases h
    | volBitField ha => cases h <;> cases ha
    | volVa ha => cases h <;> cases ha
    | volVaArg => cases h
    | vaArgBad => cases h
    | volAgg ha => cases h <;> cases ha

theorem LV_initExprs : InitExprsOK LV mV := by
  intro s hs d hd i hi e he ⟨e₁, m₁, r, r', e₂, hst, hp, hw⟩
  have h0 : LVS (.src e) := by
    rw [LV_syms] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · rw [LV_objDefs_x] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd
      simp only [gv, Option.some.injEq] at hi; subst hi
      simp [init3, staticScalars] at he; subst he; exact .three
    · rw [LV_objDefs_g] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd
      simp [gv] at hi
    · rw [LV_objDefs_q] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd
      simp only [qAddrG, gv, Option.some.injEq] at hi; subst hi
      simp [staticScalars] at he; subst he; exact .addr
    · rw [LV_objDefs_f] at hd; cases hd
  exact lvs_not_wrong ((lvs_plug (lvs_star hst h0) hp).1) hw

/-- **`LV` boots**: the open semantics starts from `mV` with the
environment in control, not in `.wrong` (`openInit`: the units link, the
startup memory is `mV`, and its static initialisers are defined, as
flattened and as typed). -/
theorem LV_boots : openInit LV (.wait [] mV, []) :=
  ⟨LV_wf, rfl, mV, LV_initMem, .inl ⟨⟨LV_starts.2.2, LV_initExprs⟩, rfl⟩⟩

/-- **A thread's start allocates its instance** (`Mem.allocTls`, the
function a multi-threaded semantics calls at each thread's start): the
next block, an instance of `x` for a thread started now, a copy of the
startup block holding `x`'s initialiser, whatever the main thread's
instance now holds. -/
theorem allocTls_fresh (m : Mem) :
    (m.allocTls LV ⟨none, "x"⟩).isSome ∧ ∀ m' b, m.allocTls LV ⟨none, "x"⟩ = some (m', b) →
      b = m.next ∧ ∃ blk, m'.blocks b = some blk ∧ TlsInstance LV mV 0 m.clock blk ∧ blk.contents 0 = .int 3 := by
  refine ⟨rfl, fun m' b h => ?_⟩
  obtain ⟨hb, -, -, -, blk, hblk, hi⟩ := allocTls_instance LV_wf LV_initMem (b₀ := 0) (by decide) h
  obtain ⟨blk₀, hb₀, -, -, -, -, hc, -⟩ := hi.image
  cases hb₀
  exact ⟨hb, blk, hblk, hi, by rw [hc]; rfl⟩

/-- **Two allocations are two instances**: allocating twice for one
thread (as for two thread-local objects, here `x` twice) gives two
distinct blocks, the first kept intact by the second, both born at the
same time, the thread's start. -/
theorem allocTls_twice (m m₁ m₂ : Mem) (b₁ b₂ : Nat) (h₁ : m.allocTls LV ⟨none, "x"⟩ = some (m₁, b₁))
    (h₂ : m₁.allocTls LV ⟨none, "x"⟩ = some (m₂, b₂)) :
    b₁ ≠ b₂ ∧ m₂.blocks b₁ = m₁.blocks b₁ ∧ ∃ blk₁ blk₂, m₂.blocks b₁ = some blk₁ ∧ m₂.blocks b₂ = some blk₂ ∧
      blk₁.born = m.clock ∧ blk₂.born = m.clock := by
  obtain ⟨e₁, n₁, c₁, -, blk₁, hb₁, hi₁⟩ := allocTls_instance LV_wf LV_initMem (b₀ := 0) (by decide) h₁
  obtain ⟨e₂, -, -, keep, blk₂, hb₂, hi₂⟩ := allocTls_instance LV_wf LV_initMem (b₀ := 0) (by decide) h₂
  have hne : b₁ ≠ b₂ := by rw [e₁, e₂, n₁]; omega
  have hk := keep b₁ hne
  exact ⟨hne, hk, blk₁, blk₂, by rw [hk, hb₁], hb₂, hi₁.born, by rw [hi₂.born, c₁]⟩

/-- **Only thread-local objects get instances**: the ordinary `g` has no
`Mem.allocTls`. -/
theorem allocTls_not_tls (m : Mem) : m.allocTls LV ⟨none, "g"⟩ = none := rfl

/-- **An exported thread-local object is shared with the environment at
startup** (`ExportReach.sym`): the environment, on the main thread, reads
and writes the main thread's instance as any exported object. -/
theorem exported_tls_shared (m : Mem) (hm : InitMem LT m) :
    ∃ blk, m.blocks 0 = some blk ∧ blk.shared = true ∧ blk.exposed = true ∧ blk.addr.isSome := by
  obtain ⟨blk, hb, -⟩ := hm.blocks 0 ⟨none, "x"⟩ (by decide)
  have hs : blk.shared = true := (hm.sharedIff 0 blk hb).2 (.sym (s := ⟨none, "x"⟩) (by decide) rfl (Linked.loaderDataOf_nil rfl _))
  exact ⟨blk, hb, hs, by rw [hm.exposedShared 0 blk hb, hs], by rw [hm.revealed 0 blk hb, hs]⟩

/-- An object of the environment holding a whole pointer to block `b`. -/
def envPtrBlk (b : Nat) : Block :=
  { size := 8, align := 8, contents := fun i => .frag (.blk b 0 .whole) i, alive := true, addr := none,
    exposed := false, born := 0, died := none, shared := false, kind := .object true, owner := .env, ty := .unknown }

/-- **No startup pointer to an instance** (`EnvBytes`; C11 6.6p9,
6.7.9p4): a foreign object's startup bytes cannot hold the address of
the exported thread-local `x` (no static initialiser gives it), and can
hold that of the ordinary exported `g`. -/
theorem env_startup_no_tls_ptr (m : Mem) (blk : Block) (hg : m.blocks 1 = some blk)
    (hgo : blk.isObject = true) :
    ¬ EnvBytes LT m (envPtrBlk 0) ∧ EnvBytes LT m (envPtrBlk 1) := by
  have hs : LT.syms = [⟨none, "x"⟩, ⟨none, "g"⟩, ⟨none, "main"⟩] := by decide
  refine ⟨fun he => ?_, fun i hi => .inr ⟨0, 1, 0, blk, Nat.zero_le _, by simp [envPtrBlk] at hi; omega,
    by decide, by simp [Mem.getBytes, envPtrBlk], hg, .inl ⟨_, by rw [hs]; rfl, rfl⟩,
    by simp [hgo], fun s h d hd => ?_⟩⟩
  · rcases he 0 (by decide) with ⟨v, hv⟩ | ⟨j, b, off, tb, hj, -, -, hb, -, -, -, hn⟩
    · cases hv
    · have hj0 : j = 0 := by omega
      subst hj0
      have hb0 : b = 0 := by
        have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
        simp only [Mem.getBytes, hr, List.map] at hb
        simp [envPtrBlk] at hb
        exact hb.1.symm
      subst hb0
      have hx : LT.objDecls ⟨none, "x"⟩ = [(0, gv "x" .external .definition true init3)] := rfl
      have := hn ⟨none, "x"⟩ (by rw [hs]; rfl) _ (by rw [hx]; exact List.mem_singleton_self _)
      cases this
  · rw [hs] at h; cases h
    have hx : LT.objDecls ⟨none, "g"⟩ = [(0, gv "g" .external .tentative false)] := rfl
    rw [hx] at hd; rw [List.mem_singleton] at hd; subst hd; rfl

/-! ### Designation: the current thread's instance -/

def xVar : Ast.Expr := ex (.var (.global "x"))

/-- **`x` designates the main thread's instance**: `Red.globalVar` gives
the block that `Linked.resolveIn` gives for the main thread's instances.
`&x` is that pointer (`Red.addrOf`). -/
theorem tls_var_main_instance (a : Act) (ha : a.unit = 0) (m : Mem) :
    Red ⟨LT, a⟩ (.src xVar) m (.loc (.blk 0 0 .whole) []) m ∧ LT.resolveIn LT.mainTls 0 "x" = some 0 :=
  ⟨.globalVar (show LT.resolve a.unit "x" = some 0 by rw [ha]; decide), by decide⟩

/-- **And nothing else**: every step of `x` designates the main thread's
instance. -/
theorem tls_var_only_main_instance (a : Act) (ha : a.unit = 0) (m m' : Mem) (r : RExpr)
    (h : Red ⟨LT, a⟩ (.src xVar) m r m') :
    ∃ b, LT.resolveIn LT.mainTls 0 "x" = some b ∧ r = .loc (.blk b 0 .whole) [] ∧ m' = m := by
  cases h with
  | globalVar hr =>
    rw [ha] at hr
    exact ⟨_, by rw [Linked.resolveIn_main]; exact hr, rfl, rfl⟩
  | unfold hk => cases hk
  | vmUnfold hk => cases hk

/-- **Another thread's instances are other blocks**: for a thread whose
instance of `x` is block 7, `x` designates block 7, and the non-thread-local
`g` is still its one block. -/
theorem resolveIn_other_thread :
    LT.resolveIn (fun _ => some 7) 0 "x" = some 7 ∧ LT.resolveIn (fun _ => some 7) 0 "g" = some 1 ∧
      LT.resolveIn LT.mainTls 0 "g" = some 1 := by decide

/-- The main thread's instance of `x`, holding 3, revealed at 16. -/
def xBlk : Block :=
  { size := 4, align := 4, contents := fun i => bytes3.getD i .undef, alive := true, addr := some 16,
    exposed := true, born := 0, died := none, shared := true, kind := .object true, owner := .unit,
    ty := LT.declTy 0 (gv "x" .external .definition true init3).type }

def mX : Mem := { blocks := fun b => if b = 0 then some xBlk else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem bytes_x : Mem.getBytes xBlk 0 4 = ([3, 0, 0, 0] : List (BitVec 8)).map .int := rfl

/-- Integer bytes expose nothing. -/
theorem exposeInts (m : Mem) : ∀ l : List (BitVec 8), Mem.ExposeFrags m (l.map .int) m
  | [] => .nil
  | _ :: l => .other (fun _ _ h => by cases h) (exposeInts m l)

/-- Integer bytes reveal nothing. -/
theorem revealInts (m : Mem) : ∀ l : List (BitVec 8), Mem.RevealFrags m (l.map .int) m
  | [] => .nil
  | _ :: l => .other (fun _ _ h => by cases h) (revealInts m l)

/-- An object of the environment holding the integer 16, the address of
the main thread's instance of `x` in `mX`. -/
def envIntBlk : Block :=
  { size := 8, align := 8, contents := fun i => if i = 0 then .int 16 else .int 0, alive := true, addr := none,
    exposed := false, born := 0, died := none, shared := false, kind := .object true, owner := .env, ty := .unknown }

/-- **A startup integer may equal an instance's address** (`EnvBytes`
refuses only pointer fragments to an instance; C11 6.6p9 allows an
integer constant converted to a pointer, `docs/C-SEMANTICS.md`,
*Thread-local storage*): a foreign object's bytes holding 16, the
address of the exposed `x`, are startup bytes, and read as a pointer
they designate the main thread's instance (`Mem.Decode.ptrInts`,
`IntToPtr.one`). -/
theorem env_startup_tls_addr_int :
    EnvBytes LT mX envIntBlk ∧
      Mem.Decode mX .ptr (Mem.getBytes envIntBlk 0 8) mX.bumpAmb (.ptr (.blk 0 0 .whole)) := by
  have hbs : Mem.getBytes envIntBlk 0 8 = ([16, 0, 0, 0, 0, 0, 0, 0] : List (BitVec 8)).map .int := rfl
  refine ⟨fun i _ => .inl ⟨if i = 0 then 16 else 0, by simp only [envIntBlk]; split <;> rfl⟩, ?_⟩
  rw [hbs]
  refine .ptrInts rfl (revealInts _ _) rfl
    (.one (b := 0) (blk := xBlk) (a := 16) ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
      fun b' blk' a' ⟨hb, _⟩ => ?_)
  simp only [mX] at hb
  split at hb
  · assumption
  · cases hb

/-- **A read of `x` sees the main thread's instance**: the lvalue
conversion of `x`, designating block 0, reads 3. -/
theorem tls_read_main_instance (a : Act) :
    Red ⟨LT, a⟩ (.op (.conv .lvalue xVar false false []) intTy [.loc (.blk 0 0 .whole) []]) mX
      (.val (.int 3) [⟨false, 0, 0, 4, false, false, false, .plain⟩]) mX := by
  refine .load (c := .int 4 true) (al := 4) (b := 0) (off := 0) rfl rfl
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) fun pl hc => ?_) rfl ?_) (by simp)) (by simp [WriteClash])
  · simp only [Mem.locOf, Ptr.loc, (hc.1.1 0 xBlk rfl).2.2.2 16 rfl]
  · rw [show (Chunk.int 4 true).size = 4 from rfl, bytes_x]; exact .int (exposeInts _ [3, 0, 0, 0]) rfl

/-- The activation of `f`, in `LV`'s unit 1, which declares `x`. -/
def actF : Act :=
  { unit := 1, fn := useFd "f" "x", body := { params := #[], locals := #[], body := .ret (some (readG "x")) },
    locals := fun _ => none, va := none }

/-- **A read across units sees the defining unit's instance**: `f`'s
return expression `x`, in unit 1, which only declares `x`, evaluates in
the startup memory `mV` to `3`, the initialiser unit 0 gives it, read
from the main thread's instance (block 0), as a call of `f` returns it. -/
theorem f_reads_x :
    RedStar ⟨LV, actF⟩ (.src (readG "x")) mV (.val (.int 3) [⟨false, 0, 0, 4, false, false, false, .plain⟩]) mV := by
  refine .step .here (.unfold rfl) ?_
  refine .step (.kid (i := 0) rfl .here) (.globalVar (b := 0) (by decide)) ?_
  refine .step .here ?_ .refl
  refine .load (c := .int 4 true) (al := 4) (b := 0) (off := 0) rfl rfl
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) fun pl hc => ?_) rfl ?_) (by simp)) (by simp [WriteClash])
  · simp only [Mem.locOf, Ptr.loc, (hc.1.1 0 _ rfl).2.2.2 16 rfl]
  · rw [show (Chunk.int 4 true).size = 4 from rfl,
      show Mem.getBytes (vBlk 4 4 16 (fun i => bytes3.getD i .undef) (.object true) (LV.declTy 0 (gv "x" .external .definition true init3).type)) 0 4 =
        ([3, 0, 0, 0] : List (BitVec 8)).map .int from rfl]
    exact .int (exposeInts _ [3, 0, 0, 0]) rfl

/-! ### Lifetime -/

/-- A memory all of whose blocks have addresses has its shared bytes'
fragments resolved (`Mem.SharedResolved`: there are none to resolve). -/
private theorem sharedResolved_of_allAlive {m : Mem} (h : ∀ b blk, m.blocks b = some blk → blk.addr.isSome = true) :
    m.SharedResolved := fun _ _ b _ _ blk _ hb => h b blk hb

/-- A memory whose shared blocks hold no fragment is resolved. -/
private theorem sharedResolved_of_sharedNoFrag {m : Mem}
    (h : ∀ b blk, m.blocks b = some blk → blk.shared = true → ∀ i p j, blk.contents i ≠ .frag p j) :
    m.SharedResolved :=
  Mem.sharedResolved_of_noFrag fun _ ⟨_, b, blk, _, _, ⟨hb, _, _, hs, _⟩, hc⟩ => h b blk hb hs _ _ _ hc

private theorem mX_resolved : mX.SharedResolved :=
  sharedResolved_of_allAlive fun b blk hb => by
    simp only [mX] at hb; split at hb
    · cases hb; rfl
    · cases hb

/-- **Returning from `main` leaves the main thread's instances alive**:
the step that returns `main`'s value to the environment (`Step.retOut`;
`CStep.mainRet` then calls `exit` from the memory it gives) frees only
`main`'s own blocks, so the `atexit` handlers that `exit` runs (calls
into the units, with `exit` pending) still read `x`'s instance, holding
what `main` left in it (here `3`), alive. -/
theorem main_return_keeps_tls (E : EnvSpec) (a : Act) (r : Option AbiVal) (sn : Snapshot) (m : Mem)
    (h : Step LT E log (.ret (.int 0) .stop a [] mX) (some (.retOut r sn)) (.wait [] m)) :
    m.blocks 0 = some xBlk := by
  cases h with
  | retOutMem _ _ hv => cases hv
  | retOut _ _ hr hc hrs _ =>
    have hm₁ : ∀ cs es t m₁ r', ToAbiRet LT cs es mX t (.int 0) m₁ r' → m₁ = mX := by
      intro cs es t m₁ r' h'
      cases h' with
      | void => rfl
      | val ha => cases ha with
        | int _ => rfl
        | enum _ _ h => cases h with
          | int _ => rfl
    rw [hm₁ _ _ _ _ _ hr] at hc
    cases hc with
    | done _ => obtain rfl := hrs.eq_of_resolved mX_resolved; rfl
    | step hs _ =>
      rcases hs with ⟨-, hb, hsh, -⟩
      simp only [Cont.scopes, Mem.freeAll, mX] at hb
      split at hb
      · cases hb; simp [xBlk] at hsh
      · cases hb

/-- **The snapshot at the return holds the shared byte** (`Mem.SnapOK`,
#36's snapshot part): returning from `main` with the main thread's
instance of `x` (at 16) already shared and holding `3`, every return's
snapshot maps 16, its low byte, to `3`. -/
theorem main_return_snapshot (E : EnvSpec) (a : Act) (r : Option AbiVal) (sn : Snapshot) (s' : State)
    (h : Step LT E log (.ret (.int 0) .stop a [] mX) (some (.retOut r sn)) s') : sn 16 = some 3 := by
  cases h with
  | retOutMem _ _ hv => cases hv
  | retOut _ _ hr hc hrs hsn =>
    have hm₁ : ∀ cs es t m₁ r', ToAbiRet LT cs es mX t (.int 0) m₁ r' → m₁ = mX := by
      intro cs es t m₁ r' h'
      cases h' with
      | void => rfl
      | val ha => cases ha with
        | int _ => rfl
        | enum _ _ h => cases h with
          | int _ => rfl
    rw [hm₁ _ _ _ _ _ hr] at hc
    cases hc with
    | done _ =>
      obtain rfl := hrs.eq_of_resolved mX_resolved
      obtain ⟨v, hv, hw⟩ := hsn 16 0 xBlk 16 ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
      rw [hv, hw 3 rfl]
    | step hs _ =>
      rcases hs with ⟨-, hb, hsh, -⟩
      simp only [Cont.scopes, Mem.freeAll, mX] at hb
      split at hb
      · cases hb; simp [xBlk] at hsh
      · cases hb


/-- An automatic `int` of `main`, block 1, born at its block's entry. -/
def locBlk : Block :=
  { size := 4, align := 4, contents := fun _ => .undef, alive := true, addr := none,
    exposed := false, born := 1, died := none, shared := false, kind := .object true, owner := .unit,
    ty := LT.declTy 0 intTy }

/-- `mX` with `main`'s automatic object alive. -/
def mXL : Mem :=
  { blocks := fun b => if b = 0 then some xBlk else if b = 1 then some locBlk else none, next := 2, clock := 2, retMasks := [], handoffViews := [],
    vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

private theorem mXL_free_resolved : (mXL.free 1 locBlk).SharedResolved :=
  sharedResolved_of_sharedNoFrag fun b blk hb hs i p j => by
    simp only [Mem.free, Mem.update, mXL] at hb
    split at hb
    · cases hb; cases hs
    · split at hb
      · cases hb
        simp only [xBlk, bytes3]
        rcases i with _ | _ | _ | _ | i <;> simp
      · cases hb

/-- **`main`'s return ends its automatic objects, not its thread's
instances** (6.2.4p4, p5): returning from inside a block of `main` that
holds an automatic object (block 1, `Cont.endBlock`) frees that object
(`Mem.freeAll`), and the main thread's instance of `x` (block 0) is
unchanged, so a read of `x` after the return, as by an `atexit` handler,
still gives `3`. -/
theorem main_return_frees_local_keeps_tls (E : EnvSpec) (a a' : Act) (r : Option AbiVal) (sn : Snapshot)
    (m : Mem) (h : Step LT E log (.ret (.int 0) (.endBlock [1] .stop) a [] mXL) (some (.retOut r sn)) (.wait [] m)) :
    m.blocks 0 = some xBlk ∧ (∃ blk, m.blocks 1 = some blk ∧ blk.alive = false) ∧
      Red ⟨LT, a'⟩ (.op (.conv .lvalue xVar false false []) intTy [.loc (.blk 0 0 .whole) []]) m
        (.val (.int 3) [⟨false, 0, 0, 4, false, false, false, .plain⟩]) m := by
  have hfree : mXL.freeAll [1] = mXL.free 1 locBlk := rfl
  have hm : m = (mXL.free 1 locBlk).recordRet := by
    cases h with
    | retOutMem _ _ hv => cases hv
    | retOut _ _ hr hc hrs _ =>
      have hm₁ : ∀ cs es t m₁ r', ToAbiRet LT cs es mXL t (.int 0) m₁ r' → m₁ = mXL := by
        intro cs es t m₁ r' h'
        cases h' with
        | void => rfl
        | val ha => cases ha with
          | int _ => rfl
          | enum _ _ h => cases h with
            | int _ => rfl
      simp only [Cont.scopes, List.append_nil] at hr hc
      rw [hm₁ _ _ _ _ _ hr, hfree] at hc
      cases hc with
      | done _ => obtain rfl := hrs.eq_of_resolved mXL_free_resolved; rfl
      | step hs _ =>
        cases hs with
        | @mk b _ _ hreach hb hsh _ =>
        obtain ⟨⟨blk', hb', hal⟩, -⟩ := hreach
        by_cases h1 : b = 1
        · subst h1
          have : blk' = { locBlk with alive := false, died := some 2 } := by
            simpa [Mem.free, Mem.update, mXL] using hb'.symm
          subst this; cases hal
        · by_cases h0 : b = 0
          · subst h0
            have : _ = xBlk := Option.some.inj (hb.symm.trans rfl)
            subst this; simp [xBlk] at hsh
          · simp [Mem.free, Mem.update, mXL, h0, h1] at hb
  subst hm
  have h0 : (mXL.free 1 locBlk).recordRet.blocks 0 = some xBlk := rfl
  refine ⟨h0, ⟨_, rfl, rfl⟩, ?_⟩
  refine .load (c := .int 4 true) (al := 4) (b := 0) (off := 0) rfl rfl
    (.ofLoad (.mk (.blk h0 rfl rfl (by decide) fun pl hc => ?_) h0 ?_) (by simp)) (by simp [WriteClash])
  · simp only [Mem.locOf, Ptr.loc, (hc.1.1 0 xBlk h0).2.2.2 16 rfl]
  · rw [show (Chunk.int 4 true).size = 4 from rfl, bytes_x]; exact .int (exposeInts _ [3, 0, 0, 0]) rfl

/-! #### `atexit`: a handler reads what `main` left in a thread-local object -/

/-- `void (void)`, the type of an `atexit` handler (7.22.4.2p1). -/
def voidFnTy : FunType := .mk voidTy [] false true

def voidFnPtrTy : QualType := .mk (.pointer (.mk (.function voidFnTy) {} none)) {} none

/-- `void h(void) { x; }`: the handler reads `x`. -/
def hBody : FunctionBody := { params := #[], locals := #[], body := .expr (readG "x") }

def hFd : FunctionDecl := { useFd "h" "x" with type := voidFnTy, body := some hBody }

/-- `int atexit(void (*)(void));`, declared. -/
def atexitFd : FunctionDecl :=
  { useFd "atexit" "x" with type := .mk intTy [voidFnPtrTy] false true, body := none }

/-- `x = 7;`, `atexit(h);`, `return 0;`. -/
def assign7 : Ast.Expr := ex (.assign xVar (ex (.intConst 7)))

/-- A function designator, decayed to a pointer (6.3.2.1p4). -/
def fnPtr (n : String) (ft : FunType) : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global n)) (.mk (.function ft) {} none) .lvalue default) false false [])
    (.mk (.pointer (.mk (.function ft) {} none)) {} none) .rvalue default

def atexitCall : Ast.Expr :=
  ex (.call (fnPtr "atexit" atexitFd.type) #[fnPtr "h" voidFnTy] atexitFd.type false)

def mainHBody : FunctionBody :=
  { params := #[], locals := #[], body := .block #[] #[.expr assign7, .expr atexitCall, .ret (some (ex (.intConst 0)))] }

def mainHFd : FunctionDecl := { useFd "main" "x" with body := some mainHBody }

/-- `_Thread_local int x = 3; int g; int main(void) { x = 7; atexit(h);
return 0; }`, with the handler `h`. -/
def LH : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitOf #[gv "x" .external .definition true init3, gv "g" .external .tentative false]
      #[mainHFd, hFd, atexitFd]] }

def aMain : Act := { unit := 0, fn := mainHFd, body := mainHBody, locals := fun _ => none, va := none }

/-- `h`'s function block, shared (its address, 64, passed to `atexit`). -/
def hBlk : Block := vBlk 1 1 64 (fun _ => .undef) (.function (some 0) "h") .untyped

/-- The memory before `x = 7;`: the main thread's instance of `x`
holding its initialiser, and `h`'s block. -/
def mH3 : Mem :=
  { blocks := fun b => if b = 0 then some xBlk else if b = 3 then some hBlk else none, next := 4, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

def bytes7 : List AByte := [.int 7, .int 0, .int 0, .int 0]

def xBlk7 : Block := Mem.setBytes xBlk 0 bytes7

/-- The memory after `x = 7;` (the store, `Mem.Store`). -/
def mH7 : Mem := mH3.update 0 xBlk7

/-- `mH7` after `main`'s return calls `exit` (`CStep.mainRet`): the call
pushes the memory's view as `exit`'s own. -/
def mH7x : Mem := { mH7 with handoffViews := mH7.sharedView :: mH7.sharedView :: mH7.handoffViews.tail }

/-- A snapshot for `mH7` at `main`'s return (a witness of `Mem.SnapOK`):
`x`'s instance, `7, 0, 0, 0` at 16, and nothing elsewhere, in particular
at 64, `h`'s function block, shared but no object. -/
def snap7 : Snapshot := fun y => if y = 16 then some 7 else if 17 ≤ y ∧ y < 20 then some 0 else none

/-- **`main` returns to the environment with `x`'s bytes**: the sparse
`snap7` is the snapshot, `h`'s function block needing no byte. -/
theorem main_ret_step7 (E : EnvSpec) (log : List Event) :
    Step LH E log (.ret (.int 0) .stop aMain [] mH7) (some (.retOut (some (.mk 32 0)) snap7)) (.wait [] mH7.recordRet) := by
  refine .retOut (s := snap7) (fun _ _ _ _ _ h => by cases h) rfl (.val (.int rfl)) (.done fun b blk _ hb' => ?_)
    (.done (sharedResolved_of_allAlive fun b blk hb => ?_)) ?_
  · simp only [Cont.scopes, Mem.freeAll, mH7, mH3, Mem.update] at hb'
    split at hb'
    · cases hb'; rfl
    · split at hb'
      · cases hb'; rfl
      · cases hb'
  · simp only [Cont.scopes, Mem.freeAll, mH7, mH3, Mem.update] at hb
    split at hb
    · cases hb; rfl
    · split at hb
      · cases hb; rfl
      · cases hb
  · rintro y b blk base ⟨hb, -, hobj, -, had, hge, hlt⟩
    simp only [mH7, mH3, Mem.update] at hb
    split at hb
    · cases hb
      simp only [xBlk7, xBlk, Mem.setBytes, Option.some.injEq] at had hlt
      subst had
      have : y = 16 ∨ y = 17 ∨ y = 18 ∨ y = 19 := by omega
      rcases this with rfl | rfl | rfl | rfl <;>
        exact ⟨_, rfl, fun w hw => by simp [xBlk7, xBlk, Mem.setBytes, bytes7, Mem.intByte] at hw; simp [hw]⟩
    · split at hb
      · cases hb; simp [hBlk, vBlk, Block.isObject] at hobj
      · cases hb

/-- An `exit` whose precondition never holds. -/
def noExitE : EnvSpec :=
  { contract := fun f => if f = "exit" then { pre := fun _ _ _ _ => False } else Contract.any }

/-- **With shared memory, a failing `exit` precondition at `main`'s
return is undefined** (`CStep.mainRetUB`), the snapshot holding `x`'s
bytes. -/
theorem main_ret_pre_ub_shared (log : List Event) :
    CStep LH noExitE (.run (.ret (.int 0) .stop aMain [] mH7) log) none (.run .wrong log) :=
  .mainRetUB (main_ret_step7 _ _) (by simp [noExitE])

/-- A call `atexit(&h)` and its successful return, `0` (7.22.4.2p3). -/
def regH : List Event := [.extCall "atexit" [.mk 64 64] 0, .extRet (some (.mk 32 0)) []]

/-- `exit` calls the handler at 64 only if `atexit` registered it, a
call returning `0` (7.22.4.4p2, 7.22.4.2p2, p3). -/
def exitE : EnvSpec :=
  { contract := fun f => if f = "exit" then
      { allowed := fun _ log _ _ _ _ ev => ev = .callIn 64 [] [] 0 0 → regH <:+: log }
    else Contract.any }

/-- The registration is not in a trace with no `atexit` call. -/
theorem regH_not_exit : ¬ regH <:+: [.extCall "exit" [.mk 32 0] 0] := fun hi => by
  have := hi.length_le; simp [regH] at this

/-- The registration is not in a trace whose `atexit` call failed. -/
theorem regH_not_failed :
    ¬ regH <:+: [.extCall "atexit" [.mk 64 64] 0, .extRet (some (.mk 32 1)) [], .extCall "exit" [.mk 32 0] 0] := by
  rintro ⟨s, t, h⟩
  match s, h with
  | [], h => simp [regH] at h
  | [_], h => simp [regH] at h
  | _ :: _ :: s', h => have := congrArg List.length h; simp [regH] at this; omega

/-- The trace after `atexit(h)` returned `0`. -/
def logH : List Event := regH

/-- **An `atexit` handler reads what `main` left in a thread-local
object** (6.2.4p4: the main thread's instance lives until the main
thread ends, and `exit` runs the handlers, 7.22.4.4p2), in the closed
semantics: `main`'s `x = 7;` stores `7` in the main thread's instance;
after `atexit(h)` (the trace `logH`), `return 0;` calls `exit`
(`CStep.mainRet`) with the instance alive and unchanged; `exit` calls
the registered `void` handler `h` (`Step.callIn`, a `CStep.step` while
`exit` is pending), which its contract allows only after the
registration (a call of `atexit` that returned `0`: neither no call nor a
failed one, returning nonzero, allows it); and in the handler's state,
under its activation, the read of `x` gets `7`. Each step is shown on its own, and the effect of
`atexit(h)` enters as the trace `logH`: a run composed from
`closedInit` is a deliberate omission, left to the executable stepper. -/
theorem atexit_reads_main_tls :
    Red ⟨LH, aMain⟩ (.op (.assign xVar (ex (.intConst 7))) intTy [.loc (.blk 0 0 .whole) [], .val (.int 7) []]) mH3
        (.val (.int 7) [⟨true, 0, 0, 4, false, false, false, .plain⟩]) mH7 ∧
      CStep LH exitE (.run (.ret (.int 0) .stop aMain [] mH7) logH) (some (.extCall "exit" [.mk 32 0] 0))
        (.run (.wait [exitFrame (.mk 32 0) aMain] mH7x) (logH ++ [.extCall "exit" [.mk 32 0] 0])) ∧
      (∃ a', CStep LH exitE (.run (.wait [exitFrame (.mk 32 0) aMain] mH7x) (logH ++ [.extCall "exit" [.mk 32 0] 0]))
          (some (.callIn 64 [] [] 0 0))
          (.run (.stmt hBody.body (.endBlock [] .stop) a' (recordEv [exitFrame (.mk 32 0) aMain] (.callIn 64 [] [] 0 0)) mH7x)
            (logH ++ [.extCall "exit" [.mk 32 0] 0] ++ [.callIn 64 [] [] 0 0])) ∧
        Red ⟨LH, a'⟩ (.op (.conv .lvalue xVar false false []) intTy [.loc (.blk 0 0 .whole) []]) mH7x
          (.val (.int 7) [⟨false, 0, 0, 4, false, false, false, .plain⟩]) mH7x) ∧
      ¬ ContractOK LH exitE [.extCall "exit" [.mk 32 0] 0] mH7x [exitFrame (.mk 32 0) aMain] (.callIn 64 [] [] 0 0) ∧
      ¬ ContractOK LH exitE [.extCall "atexit" [.mk 64 64] 0, .extRet (some (.mk 32 1)) [], .extCall "exit" [.mk 32 0] 0]
        mH7x [exitFrame (.mk 32 0) aMain] (.callIn 64 [] [] 0 0) := by
  have hb : mH7x.blocks 0 = some xBlk7 := rfl
  have hh : mH7x.blocks 3 = some hBlk := rfl
  have hnc : NoConflict [([] : Footprint), []] := by
    rintro i j f g - hf - ⟨x, hx, -⟩
    have : f = [] := by
      rcases i with _ | _ | i <;> simp at hf <;> exact hf
    subst this; cases hx
  refine ⟨.assign (c := .int 4 true) (al := 4) (b := 0) (off := 0) rfl rfl hnc
      (.mk (.blk rfl rfl rfl (by decide) fun pl hc => ?_) rfl (by writable_bytes) rfl)
      ?_, .mainRet (main_ret_step7 _ _) trivial,
    ⟨_, .step (.callIn (u := 0) (d := hFd) (body := hBody)
        (show ContractOK LH exitE (logH ++ [.extCall "exit" [.mk 32 0] 0]) mH7x [exitFrame (.mk 32 0) aMain] (.callIn 64 [] [] 0 0) from
          fun _ => ⟨[], [.extCall "exit" [.mk 32 0] 0], rfl⟩)
        ⟨3, hBlk, "h", hh, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl .nil (.scalar rfl .nil) rfl .nil (Mem.not_envMeets_zero _ _))
      (by simp) (fun _ _ _ _ _ _ _ h' => by cases h') (fun _ _ _ _ _ _ _ _ _ _ _ h' => by cases h')
      (fun _ _ _ h' => by cases h') (fun _ _ _ _ h' => by cases h'), ?_⟩, fun h => absurd (h rfl) regH_not_exit,
      fun h => absurd (h rfl) regH_not_failed⟩
  · simp only [Mem.locOf, Ptr.loc, (hc.1.1 0 xBlk rfl).2.2.2 16 rfl]
  · unfold WriteClash Touch.Same; decide
  · refine .load (c := .int 4 true) (al := 4) (b := 0) (off := 0) rfl rfl
      (.ofLoad (.mk (.blk hb rfl rfl (by decide) fun pl hc => ?_) hb ?_) (by simp)) (by simp [WriteClash])
    · simp only [Mem.locOf, Ptr.loc, (hc.1.1 0 xBlk7 hb).2.2.2 16 rfl]
    · rw [show (Chunk.int 4 true).size = 4 from rfl,
        show Mem.getBytes xBlk7 0 4 = ([7, 0, 0, 0] : List (BitVec 8)).map .int from rfl]
      exact .int (exposeInts _ [7, 0, 0, 0]) rfl

/-- The instance `blk` as the end of its thread leaves it: dead since `d`. -/
def killed (d : Nat) (blk : Block) : Block := { blk with alive := false, died := some d }

theorem tlsKill_blocks {d : Nat} {m m' : Mem} {bs : List BlockId} (h : TlsKill d m bs m') (b : BlockId) :
    m'.blocks b = if b ∈ bs then (m.blocks b).map (killed d) else m.blocks b := by
  induction h with
  | nil => simp
  | @cons m b₀ blk bs m' hb _ _ ih =>
    rw [ih]
    by_cases h₀ : b = b₀
    · subst h₀; simp [Mem.update, hb, killed]
    · simp [Mem.update, h₀]

theorem tlsKill_clock {d : Nat} {m m' : Mem} {bs : List BlockId} (h : TlsKill d m bs m') :
    m'.clock = m.clock := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => rw [ih]; rfl

theorem tlsKill_alive {d : Nat} {m m' : Mem} {bs : List BlockId} (h : TlsKill d m bs m') {b : BlockId}
    (hb : b ∈ bs) : ∃ blk, m.blocks b = some blk ∧ blk.alive = true := by
  induction h with
  | nil => cases hb
  | @cons m b₀ blk bs m' hb₀ ha _ ih =>
    by_cases h₀ : b = b₀
    · subst h₀; exact ⟨blk, hb₀, ha⟩
    · have hb' : b ∈ bs := by simpa [h₀] using hb
      obtain ⟨blk', h', ha'⟩ := ih hb'
      exact ⟨blk', by simpa [Mem.update, h₀] using h', ha'⟩

/-- The blocks the end of the thread started at `t` kills: the units'
blocks born at `t` after startup. -/
def ExitBlock (L : Linked) (t : Nat) (m : Mem) (b : Nat) : Prop :=
  L.syms.length ≤ b ∧ ∃ blk, m.blocks b = some blk ∧ blk.born = t ∧ blk.owner = .unit

/-- **The end of a thread ends exactly its instances' lifetimes**
(6.2.4p4), every one at the same moment, the thread's end `m.clock`; every
other block (the static objects, the environment's blocks, other
threads' instances) is unchanged; the clock then advances once, past the
thread's end. -/
theorem tls_exit_dead (L : Linked) (t : Nat) (m m' : Mem) (h : TlsExit L t m m') :
    (∀ b, ExitBlock L t m b → m'.blocks b = (m.blocks b).map (killed m.clock)) ∧
      (∀ b, ¬ ExitBlock L t m b → m'.blocks b = m.blocks b) ∧ m'.clock = m.clock + 1 := by
  cases h with
  | @mk bs _ _ hbs hk =>
    refine ⟨fun b hb => ?_, fun b hb => ?_, rfl⟩
    · show _ = _; rw [tlsKill_blocks hk b]; simp [(hbs b).2 hb]
    · have hn : b ∉ bs := fun h => hb ((hbs b).1 h)
      show _ = _; rw [tlsKill_blocks hk b]; simp [hn]

/-- **The static objects outlive every thread but the main one**: the
end of a thread leaves the startup blocks alone. -/
theorem tls_exit_keeps_static (L : Linked) (t : Nat) (m m' : Mem) (h : TlsExit L t m m') (b : Nat)
    (hb : b < L.syms.length) : m'.blocks b = m.blocks b :=
  (tls_exit_dead L t m m' h).2.1 b fun ⟨h', _⟩ => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h' hb)

/-- **The main thread does not end this way** (time 0): it ends only
with the process. -/
theorem tls_exit_not_main (L : Linked) (m m' : Mem) : ¬ TlsExit L 0 m m' := by
  rintro ⟨h, -, -⟩; cases h

/-- **The end of a thread is determined**: whatever order its instances
are listed in, the memory after it is the same. -/
theorem tls_exit_det (L : Linked) (t : Nat) (m m₁ m₂ : Mem) (h₁ : TlsExit L t m m₁)
    (h₂ : TlsExit L t m m₂) : (∀ b, m₁.blocks b = m₂.blocks b) ∧ m₁.clock = m₂.clock := by
  obtain ⟨a₁, b₁, c₁⟩ := tls_exit_dead L t m m₁ h₁
  obtain ⟨a₂, b₂, c₂⟩ := tls_exit_dead L t m m₂ h₂
  refine ⟨fun b => ?_, by rw [c₁, c₂]⟩
  by_cases hb : ExitBlock L t m b
  · rw [a₁ b hb, a₂ b hb]
  · rw [b₁ b hb, b₂ b hb]

/-- **An ending thread's instances must be alive**: a thread cannot end
twice. -/
theorem tls_exit_needs_alive (t : Nat) (m m' : Mem) (blk : Block) (hb : m.blocks 3 = some blk)
    (hborn : blk.born = t) (ho : blk.owner = .unit) (hd : blk.alive = false) : ¬ TlsExit LT t m m' := by
  rintro ⟨-, hbs, hk⟩
  obtain ⟨blk', hb', ha⟩ := tlsKill_alive hk ((hbs 3).2 ⟨by decide, blk, hb, hborn, ho⟩)
  rw [hb] at hb'; cases hb'; rw [hd] at ha; cases ha

/-! #### A thread's start and end, on `LV` -/

theorem startTls_out (L : Linked) (bs : List (BlockId × Sym)) (m : Mem) :
    m.next ≤ (Mem.startTls L m bs).1.next ∧
      ∀ b : Nat, b < m.next ∨ (Mem.startTls L m bs).1.next ≤ b → (Mem.startTls L m bs).1.blocks b = m.blocks b := by
  induction bs generalizing m with
  | nil => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | cons p bs ih =>
    obtain ⟨b₀, s⟩ := p
    simp only [Mem.startTls]
    split
    · rename_i m₁ b ha
      unfold Mem.allocTls at ha
      obtain ⟨blk, -, he⟩ := Option.map_eq_some_iff.mp ha
      have hn1 : m₁.next = m.next + 1 := by cases he; rfl
      have hb1 : ∀ b' : Nat, b' ≠ m.next → m₁.blocks b' = m.blocks b' := by
        cases he; intro b' h'; simp [Mem.update, h']
      obtain ⟨hn, hb⟩ := ih m₁
      have hlt : (m.next : Nat) < m₁.next := by rw [hn1]; exact Nat.lt_succ_self _
      dsimp only
      refine ⟨Nat.le_trans (Nat.le_of_lt hlt) hn, fun b' hb' => ?_⟩
      have hne : b' ≠ m.next := by
        rcases hb' with h' | h'
        · exact Nat.ne_of_lt h'
        · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt (Nat.le_trans hn h'))
      rw [hb b' (hb'.imp_left fun h' => Nat.lt_trans h' hlt), hb1 b' hne]
    · exact ih m

/-- The memory after the start of a second thread of `LV`, from `mV`. -/
def mV2 : Mem := (mV.threadStart LV).1

/-- **A thread's start** (`Mem.threadStart`) from `mV`, at time 1: the
instances of `x` and `q` are the fresh blocks 4 and 5, born at 1, holding
their initialisers (`3`, and `q`'s pointer to `g`, block 1), and `g` has
none; the clock advances once. -/
theorem threadStart_LV :
    (mV.threadStart LV).2.1 = 1 ∧ (mV.threadStart LV).2.2 0 = some 4 ∧ (mV.threadStart LV).2.2 2 = some 5 ∧
      (mV.threadStart LV).2.2 1 = none ∧ mV2.next = 6 ∧ mV2.clock = 2 ∧
      (mV2.blocks 4).map (fun b => (b.born, b.alive, b.contents 0)) = some (1, true, .int 3) ∧
      (mV2.blocks 5).map (fun b => (b.born, b.alive, b.contents 0)) = some (1, true, .frag (.blk 1 0 .whole) 0) := by
  decide

theorem mV2_exitBlock (b : Nat) : ExitBlock LV 1 mV2 b ↔ b = 4 ∨ b = 5 := by
  have hout := (startTls_out LV LV.tlsSyms mV).2
  constructor
  · rintro ⟨hge, blk, hb, hborn, -⟩
    by_cases h6 : 6 ≤ b
    · have h0 : mV2.blocks b = mV.blocks b := hout b (.inr h6)
      rw [h0] at hb
      have : mV.blocks b = none := by
        have h0 : b ≠ 0 := by omega
        have h1 : b ≠ 1 := by omega
        have h2 : b ≠ 2 := by omega
        have h3 : b ≠ 3 := by omega
        simp only [mV, mV₀, h0, h1, h2, h3, ite_false]
      rw [this] at hb; cases hb
    · have hl : LV.syms.length = 4 := by decide
      rw [hl] at hge
      omega
  · rintro (rfl | rfl)
    · refine ⟨by decide, ?_⟩
      have h := threadStart_LV.2.2.2.2.2.2.1
      obtain ⟨blk, hb, he⟩ := Option.map_eq_some_iff.mp h
      have ho : (mV2.blocks 4).map (·.owner) = some .unit := by decide
      rw [hb] at ho
      exact ⟨blk, hb, (Prod.mk.inj he).1, Option.some.inj ho⟩
    · refine ⟨by decide, ?_⟩
      have h := threadStart_LV.2.2.2.2.2.2.2
      obtain ⟨blk, hb, he⟩ := Option.map_eq_some_iff.mp h
      have ho : (mV2.blocks 5).map (·.owner) = some .unit := by decide
      rw [hb] at ho
      exact ⟨blk, hb, (Prod.mk.inj he).1, Option.some.inj ho⟩

/-- **A new thread's instance of an exported object is not shared at
its start** (a prerequisite the concurrency milestone must discharge):
`x` has external linkage, so foreign code on the new thread may name
it, but its instance (block 4) is unshared and unrevealed, so
`Mem.EnvOps` cannot reach it by its symbol until the units pass a
pointer; the main thread's instance is shared from startup
(`exported_tls_shared`). -/
theorem threadStart_exported_unshared :
    (mV2.blocks 4).map (fun b => (b.shared, b.exposed, b.addr)) = some (false, false, none) ∧
      (mV2.blocks 0).map (·.shared) = some true := by
  decide

theorem mV2_blocks (b : Nat) (blk : Block) (h : mV2.blocks b = some blk) :
    b < 6 ∧ blk.size ≤ 8 ∧ blk.align ∣ 16 ∧ ∀ a, blk.addr = some a → a = 16 * (b + 1) := by
  have hout := (startTls_out LV LV.tlsSyms mV).2
  by_cases h4 : b < 4
  · have h0 : mV2.blocks b = mV.blocks b := hout b (.inl h4)
    rw [h0] at h
    obtain ⟨hlt, ha, -, -, -, hsz, hal, -⟩ := mV_blocks b blk h
    exact ⟨by omega, hsz, hal, fun a h' => by rw [ha] at h'; exact (Option.some.inj h').symm⟩
  · by_cases h6 : 6 ≤ b
    · have h0 : mV2.blocks b = mV.blocks b := hout b (.inr h6)
      rw [h0] at h
      exact absurd (mV_blocks b blk h).1 (by omega)
    · have hb : b = 4 ∨ b = 5 := by omega
      have h45 : ∀ b', b' = 4 ∨ b' = 5 →
          (mV2.blocks b').map (fun k => (decide (k.size ≤ 8), decide (k.align ∣ 16), k.addr)) =
            some (true, true, none) := by
        rintro _ (rfl | rfl) <;> decide
      have := h45 b hb
      rw [h] at this
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at this
      obtain ⟨hs, ha, hn⟩ := this
      exact ⟨by omega, hs, ha, fun a h' => by rw [hn] at h'; cases h'⟩

/-- **The memory can hold the second thread's instances** (`ThreadStart`):
the placement of `mV`'s blocks at `16 * (b + 1)` extends to the new
blocks 4 and 5. -/
theorem threadStart_placed : ThreadStart LV mV mV2 1 (mV.threadStart LV).2.2 := by
  refine .mk (by decide) (by decide) (fun b hb => ?_) (fun b blk hb => ?_) ⟨fun b => 16 * (b + 1), ?_, ?_, ?_⟩
  · have hb4 : 4 ≤ b := hb
    have h0 : b ≠ 0 := fun h => by subst h; exact absurd hb4 (by decide)
    have h1 : b ≠ 1 := fun h => by subst h; exact absurd hb4 (by decide)
    have h2 : b ≠ 2 := fun h => by subst h; exact absurd hb4 (by decide)
    have h3 : b ≠ 3 := fun h => by subst h; exact absurd hb4 (by decide)
    simp [mV, mV₀, h0, h1, h2, h3]
  · simp only [mV, mV₀] at hb
    repeat (first | (split at hb; · cases hb; decide) | cases hb)
  · intro b blk hb
    obtain ⟨hlt, hsz, hal, ha⟩ := mV2_blocks b blk hb
    dsimp only
    refine Block.placed_of_le (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hal ⟨b + 1, rfl⟩)) (by omega)
      (by unfold Mem.addrBound; omega) fun a h => (ha a h).symm
  · intro b b' blk blk' hne hb hb' _ _
    obtain ⟨-, hsz, -⟩ := mV2_blocks b blk hb
    obtain ⟨-, hsz', -⟩ := mV2_blocks b' blk' hb'
    dsimp only
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · left; omega
    · right; omega
  · intro c hc
    have : (Mem.threadStart LV mV).1.constraints = [] := by decide
    rw [this] at hc; cases hc

/-- `mV` after the main thread stored `7` in its instance of `x`. -/
def mV7 : Mem :=
  { mV with blocks := fun b =>
      if b = 0 then some (vBlk 4 4 16 (fun i => ([.int 7, .int 0, .int 0, .int 0] : List AByte).getD i .undef)
        (.object true) (LV.declTy 0 (gv "x" .external .definition true init3).type))
      else mV.blocks b }

/-- **A new thread's instance holds the initialiser, not the main
thread's current value** (6.2.4p4: "initialized when the thread is
started"): after the main thread changed `x` to `7`, a thread's start
gives its instance `3`, and the main thread's keeps `7`. -/
theorem threadStart_after_change :
    ((mV7.threadStart LV).1.blocks 4).map (·.contents 0) = some (.int 3) ∧
      ((mV7.threadStart LV).1.blocks 0).map (·.contents 0) = some (.int 7) := by
  decide

/-- A memory whose one block, the environment's, fills the whole address
space but its first byte. -/
def fullBlk : Block :=
  { size := Mem.addrBound - 1, align := 1, contents := fun _ => .undef, alive := true, addr := some 1,
    exposed := true, born := 0, died := none, shared := true, kind := .object true, owner := .env, ty := .unknown }

/-- A memory that meets every other premise of `ThreadStart` for `LV`
(time 1, its next block past `LV`'s four startup blocks, no block born
now; `mFull_premises`) but whose one block fills the address space. -/
def mFull : Mem := { blocks := fun b => if b = 0 then some fullBlk else none, next := 4, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem mFull_premises : 0 < mFull.clock ∧ LV.syms.length + LV.strs.length ≤ mFull.next ∧
    (∀ b, mFull.next ≤ b → mFull.blocks b = none) ∧
    ∀ b blk, mFull.blocks b = some blk → blk.born < mFull.clock := by
  refine ⟨by decide, by decide, fun b hb => ?_, fun b blk hb => ?_⟩
  · have hb4 : 4 ≤ b := hb
    have h0 : b ≠ 0 := fun h => by subst h; exact absurd hb4 (by decide)
    simp [mFull, h0]
  simp only [mFull] at hb; split at hb
  · cases hb; decide
  · cases hb

/-- See `Mem.threadStart`. -/
theorem mFull_start_blocks (b : Nat) (blk : Block) (h : (mFull.threadStart LV).1.blocks b = some blk) :
    (b = 0 ∧ blk = fullBlk) ∨ ((b = 4 ∨ b = 5) ∧ blk.size ≤ 8 ∧ blk.align ∣ 16 ∧ blk.addr = none) := by
  have hout := (startTls_out LV LV.tlsSyms mFull).2
  by_cases h4 : b < 4
  · have h0 : (mFull.threadStart LV).1.blocks b = mFull.blocks b := hout b (.inl h4)
    rw [h0] at h
    simp only [mFull] at h
    split at h
    · cases h; left; exact ⟨by assumption, rfl⟩
    · cases h
  · by_cases h6 : 6 ≤ b
    · have h0 : (mFull.threadStart LV).1.blocks b = mFull.blocks b := hout b (.inr h6)
      rw [h0] at h
      have hb0 : b ≠ 0 := by omega
      simp [mFull, hb0] at h
    · have hb : b = 4 ∨ b = 5 := by omega
      have h45 : ∀ b', b' = 4 ∨ b' = 5 →
          ((mFull.threadStart LV).1.blocks b').map (fun k => (decide (k.size ≤ 8), decide (k.align ∣ 16), k.addr)) =
            some (true, true, none) := by
        rintro _ (rfl | rfl) <;> decide
      have := h45 b hb
      rw [h] at this
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at this
      obtain ⟨hs, ha, hn⟩ := this
      exact .inr ⟨hb, hs, ha, hn⟩

/-- **In `mFull`, a thread of `LV` starts** (issue #309; see
`ThreadStart`, `Mem.Consistent`). -/
theorem threadStart_room_beyond : ThreadStart LV mFull (mFull.threadStart LV).1 (mFull.threadStart LV).2.1
    (mFull.threadStart LV).2.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := mFull_premises
  refine .mk h1 h2 h3 h4 ⟨fun b => if b = 0 then 1 else 2 ^ 47 + 16 * (b + 1), ?_, ?_, ?_⟩
  · intro b blk hb
    rcases mFull_start_blocks b blk hb with ⟨rfl, rfl⟩ | ⟨hb45, hsz, hal, ha⟩
    · exact Block.placed_of_le (by decide) (by decide) (by simp [fullBlk, Mem.addrBound])
        (fun a h => Option.some.inj h)
    · have hb0 : b ≠ 0 := by rcases hb45 with rfl | rfl <;> decide
      have hal0 : 0 < blk.align := Nat.pos_of_dvd_of_pos hal (by decide)
      have hal16 : blk.align ≤ 16 := Nat.le_of_dvd (by decide) hal
      dsimp only
      rw [ite_eq_right hb0]
      refine ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans hal (by decide))
        (Nat.dvd_trans hal ⟨b + 1, rfl⟩)), by omega,
        ⟨hal0, by unfold Mem.addrBound; omega, fun a h => by rw [ha] at h; cases h⟩,
        fun a h => by rw [ha] at h; cases h⟩
  · intro b b' blk blk' hne hb hb' _ _
    rcases mFull_start_blocks b blk hb with ⟨rfl, rfl⟩ | ⟨hb45, hsz, -⟩ <;>
      rcases mFull_start_blocks b' blk' hb' with ⟨rfl, rfl⟩ | ⟨hb45', hsz', -⟩
    · exact absurd rfl hne
    · have h' : b' ≠ 0 := by rcases hb45' with rfl | rfl <;> decide
      dsimp only; rw [ite_eq_right h', ite_eq_left rfl]; simp only [fullBlk, Mem.addrBound]; omega
    · have h' : b ≠ 0 := by rcases hb45 with rfl | rfl <;> decide
      dsimp only; rw [ite_eq_right h', ite_eq_left rfl]; simp only [fullBlk, Mem.addrBound]; omega
    · have h' : b ≠ 0 := by rcases hb45 with rfl | rfl <;> decide
      have h'' : b' ≠ 0 := by rcases hb45' with rfl | rfl <;> decide
      dsimp only; rw [ite_eq_right h', ite_eq_right h'']
      rcases hb45 with rfl | rfl <;> rcases hb45' with rfl | rfl <;> first | exact absurd rfl hne | omega
  · intro c hc
    have : (mFull.threadStart LV).1.constraints = [] := by decide
    rw [this] at hc; cases hc

/-- `_Thread_local char big[1UL << 47]`, the one object of a program, with a
synthetic initialiser used only to test its size and placement: one
typed item and no flat items, which the frontend would not produce for
`= { 0 }`. Its bytes are not materialised (`initBytes` is `some []`, and
every byte reads as `undef`). -/
def bigTls : GlobalVar :=
  { gv "big" .external .definition true with
    type := .mk (.array (.mk (.int .char) {} none) (.fixed (2 ^ 47))) {} none, align := 1,
    init := some { typed := .scalar (ex (.intConst 0)), flat := #[] } }
def LBig : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitOf #[bigTls] #[]] }

/-- A memory with no block, at time 1. -/
def mT0 : Mem := { blocks := fun _ => none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- **A thread of `LBig` does not start, though the memory before it has
a placement** (`2 ^ 47` bytes; see `ThreadStart`, `Block.Fits`). -/
theorem threadStart_huge_none (m' : Mem) (t : Nat) (τ : TlsMap) : ¬ ThreadStart LBig mT0 m' t τ := by
  rintro ⟨-, -, -, -, ⟨pl, hc⟩⟩
  have hs : LBig.tlsSyms = [(0, ⟨none, "big"⟩)] := by decide
  have e1 : (LBig.objDecls ⟨none, "big"⟩).any (·.2.threadLocal) = true := by decide
  have e2 : LBig.objDefs ⟨none, "big"⟩ = [(0, bigTls)] := rfl
  have e3 : objSize LBig.target (LBig.comps 0) (LBig.enums 0) bigTls.type.ty = some (2 ^ 47) := rfl
  have e4 : initBytes LBig 0 bigTls (2 ^ 47) = some [] := rfl
  have hb : ∃ blk, (mT0.threadStart LBig).1.blocks 1 = some blk ∧ blk.size = 2 ^ 47 ∧ blk.align = 1 := by
    simp only [Mem.threadStart, hs, Mem.startTls, Mem.allocTls, Linked.tlsBlockOf, e1, e2, e3, e4]
    simp [Mem.update, mT0, bigTls, gv]
  obtain ⟨blk, hb, hsz, hal⟩ := hb
  have := (hc.1 1 blk hb).2.2.1.2.1
  rw [hsz, hal] at this
  simp [Mem.addrBound] at this

/-- `mV` after a stray `Mem.allocTls` of `x`, outside a thread's start:
block 4, born at the current time `1`. -/
def mVStray : Mem := ((mV.allocTls LV ⟨none, "x"⟩).map (·.1)).getD mV

/-- **A thread does not start in a tick already used** (`ThreadStart`):
after the stray allocation, a block is born at the current time, so a
start then is not a step, and `TlsExit` at that time could not tell the
thread's instances from the stray block. -/
theorem threadStart_tick_used (m' : Mem) (t : Nat) (inst : TlsMap) : ¬ ThreadStart LV mVStray m' t inst := by
  rintro ⟨-, -, -, hf, -⟩
  have h4 : (mVStray.blocks 4).map (·.born) = some 1 := by decide
  obtain ⟨blk, hb, he⟩ := Option.map_eq_some_iff.mp h4
  have := hf 4 blk hb
  have hc : mVStray.clock = 1 := by decide
  omega

/-- `mV` with an object of the environment at its next block, 4, born at
startup: a memory no allocation keeps (`InitMem.noOther`). -/
def mVOcc : Mem :=
  { mV with blocks := fun b => if b = 4 then some (vBlk 4 4 80 (fun _ => .undef) (.object true) .unknown) else mV.blocks b }

/-- **A thread's start overwrites no block** (`ThreadStart`): in `mVOcc`
the next block is taken, so `Mem.allocTls` would replace it with the new
instance of `x`; the start is not a step, though the time, the startup
bound and the birth times allow it. -/
theorem threadStart_cursor_used (m' : Mem) (t : Nat) (inst : TlsMap) :
    0 < mVOcc.clock ∧ LV.syms.length + LV.strs.length ≤ mVOcc.next ∧
      (∀ b blk, mVOcc.blocks b = some blk → blk.born < mVOcc.clock) ∧
      ¬ ThreadStart LV mVOcc m' t inst := by
  refine ⟨by decide, by decide, fun b blk hb => ?_, ?_⟩
  · simp only [mVOcc, mV, mV₀] at hb
    repeat (first | (split at hb; · cases hb; decide) | cases hb)
  · rintro ⟨-, -, hn, -⟩
    exact absurd (hn 4 (by decide)) (by simp [mVOcc])

/-- **A thread's instances are never startup blocks**: from a memory
whose next block is below `LT`'s startup blocks (here the empty memory
at time 1), `ThreadStart` does not hold, so it cannot map `x` to block
0, which `TlsExit` would never end. -/
theorem threadStart_below_startup (m' : Mem) (t : Nat) (inst : TlsMap) :
    ¬ ThreadStart LT { Mem.empty with clock := 1 } m' t inst := by
  rintro ⟨-, h, -⟩
  exact absurd h (by decide)

/-- **No thread starts at time zero**, the main thread's start: from
the empty memory of the empty program, where the other premises hold
vacuously, `ThreadStart` does not hold (such a thread could not end,
`tls_exit_not_main`). -/
theorem threadStart_not_at_zero (m' : Mem) (t : Nat) (inst : TlsMap) :
    ¬ ThreadStart { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [] } Mem.empty m' t inst := by
  rintro ⟨h, -⟩
  exact absurd h (by decide)

/-- `mV2` after a second thread's start, at time 2. -/
def mV3 : Mem := (mV2.threadStart LV).1

/-- **Two threads, two instances; one's end leaves the other's**: the
thread started at 1 and the one started at 2 give `x` (in unit 1) the
blocks 4 and 6 (`Linked.resolveIn` with each start's map), and the end of
the first (`TlsExit` at 1) kills its instance and leaves the second's
alive, holding `3`. -/
theorem two_threads_exit_one :
    LV.resolveIn (mV.threadStart LV).2.2 1 "x" = some 4 ∧ LV.resolveIn (mV2.threadStart LV).2.2 1 "x" = some 6 ∧
      ∀ m', TlsExit LV 1 mV3 m' →
        (m'.blocks 4).map (·.alive) = some false ∧
          (m'.blocks 6).map (fun b => (b.born, b.alive, b.contents 0)) = some (2, true, .int 3) := by
  refine ⟨by decide, by decide, fun m' hx => ?_⟩
  obtain ⟨hin, hout, -⟩ := tls_exit_dead LV 1 mV3 m' hx
  have h4 : (mV3.blocks 4).map (fun b => (b.born, b.owner)) = some (1, .unit) := by decide
  obtain ⟨blk₄, hb₄, he₄⟩ := Option.map_eq_some_iff.mp h4
  simp only [Prod.mk.injEq] at he₄
  have h6 : (mV3.blocks 6).map (fun b => (b.born, b.alive, b.contents 0)) = some (2, true, .int 3) := by decide
  obtain ⟨blk₆, hb₆, he₆⟩ := Option.map_eq_some_iff.mp h6
  simp only [Prod.mk.injEq] at he₆
  refine ⟨?_, ?_⟩
  · rw [hin 4 ⟨by decide, blk₄, hb₄, he₄.1, he₄.2⟩, hb₄]; rfl
  · rw [hout 6 fun ⟨_, blk, hb, hborn, _⟩ => by rw [hb₆] at hb; cases hb; omega, hb₆]
    simp [he₆]

/-- **That thread's end kills exactly its two instances**, together, and
leaves the static objects (the main thread's instances and `g`) alone. -/
theorem threadStart_exit :
    ∃ m', TlsExit LV 1 mV2 m' ∧ (∀ b : Nat, b < 4 → m'.blocks b = mV.blocks b) ∧
      (m'.blocks 4).map (·.died) = some (some 2) ∧ (m'.blocks 5).map (·.died) = some (some 2) := by
  have h4 := threadStart_LV.2.2.2.2.2.2.1
  have h5 := threadStart_LV.2.2.2.2.2.2.2
  obtain ⟨blk₄, hb₄, he₄⟩ := Option.map_eq_some_iff.mp h4
  obtain ⟨blk₅, hb₅, he₅⟩ := Option.map_eq_some_iff.mp h5
  have a₄ : blk₄.alive = true := (Prod.mk.inj (Prod.mk.inj he₄).2).1
  have a₅ : blk₅.alive = true := (Prod.mk.inj (Prod.mk.inj he₅).2).1
  have hx : TlsExit LV 1 mV2 _ :=
    .mk (bs := [4, 5]) (by decide) (fun b => by
      show _ ↔ ExitBlock LV 1 mV2 b
      rw [mV2_exitBlock]; simp)
      (.cons hb₄ a₄ (.cons (by simpa [Mem.update] using hb₅) a₅ .nil))
  obtain ⟨hin, hout, -⟩ := tls_exit_dead LV 1 mV2 _ hx
  refine ⟨_, hx, fun b hb => ?_, ?_, ?_⟩
  · rw [hout b fun h => by rcases (mV2_exitBlock b).1 h with rfl | rfl <;> omega]
    exact (startTls_out LV LV.tlsSyms mV).2 b (.inl hb)
  · rw [hin 4 ((mV2_exitBlock 4).2 (.inl rfl)), hb₄]; rfl
  · rw [hin 5 ((mV2_exitBlock 5).2 (.inr rfl)), hb₅]; rfl

/-- The read of `x` through a pointer to block `b` (its lvalue
conversion, the designator evaluated to `.blk b 0 .whole`). -/
def readAt (b : BlockId) : RExpr :=
  .op (.conv .lvalue (ex (.var (.global "x"))) false false []) intTy [.loc (.blk b 0 .whole) []]

theorem mV2_block4 :
    (mV2.blocks 4).map (fun b => (Mem.getBytes b 0 4, b.align, b.size, b.alive, b.kind)) =
      some (([3, 0, 0, 0] : List (BitVec 8)).map .int, 4, 4, true, .object true) := by
  decide

/-- **Another thread's instance is ordinary memory while it lives**
(6.2.4p4: implementation-defined, an ordinary access with GCC and
glibc): the main thread reads the second thread's instance of `x`
(block 4) through a pointer to it, and sees `3`. -/
theorem other_thread_read :
    Red ⟨LV, actF⟩ (readAt 4) mV2 (.val (.int 3) [⟨false, 4, 0, 4, false, false, false, .plain⟩]) mV2 := by
  obtain ⟨blk, hb, he⟩ := Option.map_eq_some_iff.mp mV2_block4
  simp only [Prod.mk.injEq] at he
  obtain ⟨hbytes, hal, hsz, hal', hk⟩ := he
  refine .load (c := .int 4 true) (al := 4) (b := 4) (off := 0) rfl rfl
    (.ofLoad (.mk (.blk hb hal' (by simp [Block.isObject, hk]) (by rw [hsz]; decide) fun pl hc => ?_) hb ?_) (by simp)) (by simp [WriteClash])
  · have := (hc.1.1 4 blk hb).1
    rw [hal] at this
    simpa [Mem.locOf] using this
  · rw [show (Chunk.int 4 true).size = 4 from rfl, hbytes]; exact .int (exposeInts _ [3, 0, 0, 0]) rfl

/-- **... and dead once its thread has ended** (6.2.4p2, p4): after the
second thread's end, the same read has no step. -/
theorem other_thread_read_after_exit (m' : Mem) (hx : TlsExit LV 1 mV2 m') :
    ¬ ∃ r m'', Red ⟨LV, actF⟩ (readAt 4) m' r m'' := by
  obtain ⟨hin, -, -⟩ := tls_exit_dead LV 1 mV2 m' hx
  obtain ⟨blk, hb, -⟩ := Option.map_eq_some_iff.mp mV2_block4
  have h4 : m'.blocks 4 = some (killed 2 blk) := by
    rw [hin 4 ((mV2_exitBlock 4).2 (.inl rfl)), hb]; rfl
  rintro ⟨r, m'', hr⟩
  cases hr with
  | defer hs => cases hs
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ _ hl =>
    obtain ⟨_, _, hres, -, -⟩ := hl.toLoad
    cases hres with
    | blk hb' ha _ _ _ => rw [h4] at hb'; cases hb'; cases ha
  | loadNullptr _ hty _ => cases hty
  | loadAgg _ _ hty _ => cases hty

/-- **... so that read is undefined** (6.2.4p2: the object's lifetime has
ended): the redex is in the slice and has no step, which `Step.exprUB`
takes to `.wrong`. -/
theorem other_thread_read_after_exit_ub (E : EnvSpec) (m' : Mem) (hx : TlsExit LV 1 mV2 m')
    (c : ExprCont) (k : Cont) (stk : List Frame) :
    Step LV E log (.expr (readAt 4) c k actF stk m') none .wrong :=
  .exprUB (r' := readAt 4) (e' := readAt 4) .here ⟨by simp [RExpr.done], rfl, rfl⟩
    (other_thread_read_after_exit m' hx)

/-- A thread-local `int e` that the unit only declares, defined by the environment, used by `f`. -/
def LE : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitOf #[gv "e" .external .declaration true] #[useFd "f" "e"]] }

/-- **Nor to the environment's own thread-local objects**: `e` is only
declared, so the environment owns its startup block, and still no
foreign object's startup bytes may point to it (`EnvBytes`, whose
`tb.owner = .env` branch admits other environment blocks). -/
theorem env_startup_no_env_tls_ptr (m : Mem) : ¬ EnvBytes LE m (envPtrBlk 0) := by
  have hs : LE.syms = [⟨none, "e"⟩, ⟨none, "f"⟩] := by decide
  intro he
  rcases he 0 (by decide) with ⟨v, hv⟩ | ⟨j, b, off, tb, hj, -, -, hb, -, -, -, hn⟩
  · cases hv
  · have hj0 : j = 0 := by omega
    subst hj0
    have hb0 : b = 0 := by
      have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
      simp only [Mem.getBytes, hr, List.map] at hb
      simp [envPtrBlk] at hb
      exact hb.1.symm
    subst hb0
    have hx : LE.objDecls ⟨none, "e"⟩ = [(0, gv "e" .external .declaration true)] := rfl
    have := hn ⟨none, "e"⟩ (by rw [hs]; rfl) _ (by rw [hx]; exact List.mem_singleton_self _)
    cases this

/-- **A thread's start covers the units' own thread-local objects only**:
for one the environment defines, it allocates nothing and maps nothing,
so neither its instance nor its end is the units' business; the
concurrency milestone adds those to the environment's contract (and the
environment may not start a thread now). -/
theorem threadStart_foreign (m : Mem) :
    LE.tlsBlock 0 = true ∧ (m.threadStart LE).2.2 0 = none ∧ (m.threadStart LE).1.next = m.next := by
  refine ⟨by decide, ?_, ?_⟩ <;> rfl

/-! ### The environment may not start a thread -/

/-- **A thread start is a contract violation**, alone or after
operations that are permitted. -/
theorem thread_start_bad (A : Nat → Prop) (m : Mem) (ops : List EnvOp) :
    m.EnvBadOps A (.threadStart :: ops) := .threadStart

theorem thread_start_after_ops_bad (A : Nat → Prop) (m : Mem) :
    m.EnvBadOps A [.output 1 65, .threadStart] := .output .threadStart

/-- **It is never a permitted operation.** -/
theorem thread_start_not_permitted (A : Nat → Prop) (m m' : Mem) (ops : List EnvOp) :
    ¬ m.EnvOps A (.threadStart :: ops) m' := by
  intro h; cases h

/-- **A response that starts a thread leads to `envWrong`**: the return
of an external call (`pthread_create` returning after starting one) ... -/
theorem thread_start_envWrong (L : Linked) (E : EnvSpec) (stk : List Frame) (m : Mem) (v : Option AbiVal)
    (hv : RetShape L stk v) : Step L E log (.wait stk m) (some (.extRet v [.threadStart])) .envWrong :=
  .envBad ⟨hv, Or.inl .threadStart⟩

/-- ... and a call into the units made after starting one (a call from
another thread is indistinguishable from it). -/
theorem thread_start_callIn_envWrong (L : Linked) (E : EnvSpec) (stk : List Frame) (m : Mem) (fa : Nat)
    (args : List AbiVal) (ha : CallInShape L m fa args) :
    Step L E log (.wait stk m) (some (.callIn fa args [.threadStart] 0 0)) .envWrong :=
  .envBad (.inl ⟨ha, .threadStart⟩)

/-- **The refusal rests on the announcement.** A contract for a
thread-creating function that requires the announcement in its success
response (here `pthread_create` returning `0`), as the boundary asks of
the environment's specification, makes an unannounced success a contract
violation as well. -/
def createContract : Contract :=
  { allowed := fun _ _ _ _ _ _ ev => ∀ ops, ev = .extRet (some (.mk 32 0)) ops → EnvOp.threadStart ∈ ops }

def EC : EnvSpec := { contract := fun f => if f = "pthread_create" then createContract else Contract.any }

theorem thread_create_unannounced_envWrong (L : Linked) (args : List AbiVal) (hist : List Event)
    (rt : QualType) (e : RExpr) (c : ExprCont) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
    (hv : RetShape L (.pending "pthread_create" args hist rt e c k a :: stk) (some (.mk 32 0))) :
    Step L EC log (.wait (.pending "pthread_create" args hist rt e c k a :: stk) m)
      (some (.extRet (some (.mk 32 0)) [])) .envWrong :=
  .envBad ⟨hv, Or.inr ⟨m, .nil, Or.inr (Or.inl fun h => by simpa using h [] rfl)⟩⟩

/-- ... while under the most general specification (`EnvSpec.any`) the
same unannounced success is an ordinary return (`Step.extRet`): the
caller resumes with `0`, single-threaded. There the refusal rests on the
environment's executions being labelled faithfully. -/
theorem thread_create_unannounced_any (args : List AbiVal) (hist : List Event)
    (k : Cont) (a : Act) (m : Mem) (hbr : ¬ RetBreach log m) :
    Step LV EnvSpec.any log (.wait [.pending "pthread_create" args hist intTy (.hole []) .discard k a] m)
      (some (.extRet (some (.mk 32 0)) []))
        (.expr (.val (.int 0) (Footprint.settleCall [])) .discard k { a with outDest := none } []
          (m.endEnvWrite a.outDest).popView) :=
  .extRet trivial .nil (OfAbiRet.val (.int (k := .int) (n := 4) (by decide) rfl rfl)) .here hbr

/-- **Ending the main thread before the process** (`thrd_exit` from
`main`, C17 7.26.5.5p5) is a contract violation too: the semantics' main
thread lives as long as the process. -/
theorem thread_exit_envWrong (L : Linked) (E : EnvSpec) (stk : List Frame) (m : Mem) :
    m.EnvBadOps (E.area log) [.threadExit] ∧ (∀ m', ¬ m.EnvOps (E.area log) [.threadExit] m') ∧
      Step L E log (.wait stk m) (some (.envStep [.threadExit])) .envWrong :=
  ⟨.threadExit, fun _ h => (by cases h), .envBad (Or.inl .threadExit)⟩

/-- **A thread announced during an `asm` block** is a contract violation
too, as during an external call: whatever the block's clobbers and
contract, an `asmStep` or an `asmRet` that starts a thread or ends the
main thread has no step but `envWrong` (`Mem.AsmBadOps.threadStart`,
`Mem.AsmBadOps.threadExit`; `Mem.AsmOps` has no rule for either). -/
theorem asm_thread_envWrong (L : Linked) (E : EnvSpec) (info : LeanCFrontend.Ast.AsmInfo)
    (ins : List (Option AbiVal)) (hist : List Event) (rs : List AsmRegion) (ds : List (Ptr × QualType))
    (k : Cont) (a : Act) (stk : List Frame) (m : Mem) (outs : List AbiVal) (s' : State)
    (op : EnvOp) (hop : op = .threadStart ∨ op = .threadExit) (houts : ∀ v ∈ outs, v.isUnread = false) :
    (∀ m', ¬ m.AsmOps (E.area log) (asmMemory info) rs [op] m') ∧
      Step L E log (.wait (.asm info ins hist rs ds k a :: stk) m) (some (.asmStep [op])) .envWrong ∧
      Step L E log (.wait (.asm info ins hist rs ds k a :: stk) m) (some (.asmRet outs [op] none)) .envWrong ∧
      (Step L E log (.wait (.asm info ins hist rs ds k a :: stk) m) (some (.asmStep [op])) s' →
        s' = .envWrong) := by
  have hbad : m.AsmBadOps (E.area log) (asmMemory info) rs [op] := by
    rcases hop with rfl | rfl
    · exact .threadStart
    · exact .threadExit
  have hok : ∀ m', ¬ m.AsmOps (E.area log) (asmMemory info) rs [op] m' := by
    rcases hop with rfl | rfl <;> intro _ h <;> cases h
  refine ⟨hok, Step.asmBad (Or.inl hbad), Step.asmBad ⟨houts, Or.inl hbad⟩, fun h => ?_⟩
  cases h with
  | asmStep _ h => exact (hok _ h).elim
  | asmBad | envBad => rfl
  | envPlaceUB h => cases h

/-! ### At the frontend boundary -/

/-- Parse and elaborate a C source: its program, or the identifiers of
its error diagnostics. -/
def parse (src : String) : Except (List String) Ast.Program :=
  let opts : LeanCFrontend.Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

/-- The thread-local flag and linkage of each global, by name. -/
def flags (src : String) : Except String (List (String × Bool × Linkage)) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => .ok (p.globals.toList.map fun g => (g.name, g.threadLocal, g.linkage))

/-- **The frontend's `threadLocal`**: `_Thread_local` and `__thread` at
file scope, and a function-scope `static __thread` object (no linkage),
are thread-local; a plain object is not. -/
theorem frontend_thread_local_flags : True := by
  run_tac do
    match flags "_Thread_local int a; __thread int b = 1; static _Thread_local int c; int e;
        int f(void) { static __thread int d; return a + b + c + d + e; }" with
    | .error e => throwError m!"{e}"
    | .ok fs =>
      for (n, tl, l) in [("a", true, Linkage.external), ("b", true, .external), ("c", true, .internal),
          ("e", false, .external)] do
        unless fs.contains (n, tl, l) do throwError m!"{n}: {repr fs}"
      unless fs.any (fun (n, tl, l) => n.startsWith "d" && tl && l == .none) do throwError m!"d: {repr fs}"
  trivial

/-- The symbols of the global variables that the statement `st` names. -/
def stmtGlobals (st : Stmt) : List String :=
  let r := toString (repr st)
  -- The frontend's `VarRef.global` names, read off the printed statement.
  (r.splitOn "VarRef.global \"").drop 1 |>.map fun t => (t.splitOn "\"").headD ""

/-- **Two block-scope `static _Thread_local` objects of one name, in two
functions of one translation unit** (strict C17), are two objects
(6.2.2p6: no linkage, 6.2.1p4: block scope), so two thread-local blocks,
and each function's `x` designates its own. -/
theorem frontend_block_tls_distinct : True := by
  run_tac do
    let opts : LeanCFrontend.Options := { dialect := ⟨.c17, false⟩ }
    let src := "int f(void) { static _Thread_local int x; return x; }
        int g(void) { static _Thread_local int x = 1; return x; }"
    let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
    if ds.any (·.severity == .error) then throwError m!"parse: {(ds.map (·.id)).toList}"
    let (p, ds) := Elab.elaborate opts sys tu
    if ds.any (·.severity == .error) then throwError m!"elaborate: {(ds.map (·.id)).toList}"
    let tls := p.globals.toList.filter (·.threadLocal)
    unless tls.length == 2 && tls.all (·.linkage == .none) do throwError m!"globals: {repr p.globals}"
    let L : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [p] }
    let refOf (fn : String) : MetaM String := do
      let some f := p.functions.toList.find? (·.name == fn) | throwError m!"no {fn}"
      let some b := f.body | throwError m!"{fn}: no body"
      match (stmtGlobals b.body).filter (fun n => tls.any (·.symbol == n)) with
      | [n] => pure n
      | ns => throwError m!"{fn}: {ns}"
    let nf ← refOf "f"
    let ng ← refOf "g"
    match L.resolve 0 nf, L.resolve 0 ng with
    | some bf, some bg => unless bf != bg do throwError m!"one block {bf} for {nf} and {ng}"
    | rf, rg => throwError m!"unresolved: {rf} {rg}"
  trivial

/-- **A bare file-scope `_Thread_local int a;` is a definition** (GCC's
convention, `.tbss`; C17 6.9.2p2 makes no tentative definition of it),
with value zero (C17 6.7.9p10, once it is a definition): the frontend gives it no
initialiser and does not mark it a declaration, so the unit defines it,
and its block, for the main thread as for any other, holds four zero
bytes (`Linked.tlsBlockOf`, which is the startup block's,
`tlsBlockOf_init`). -/
theorem frontend_bare_tls_zero : True := by
  run_tac do
    match parse "_Thread_local int a;" with
    | .error ids => throwError m!"rejected: {ids}"
    | .ok p =>
      let some g := p.globals.toList.find? (·.name == "a") | throwError "no a"
      unless g.threadLocal && g.status != .declaration && g.init.isNone do
        throwError m!"a: {repr g.status}"
      let L : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [p] }
      unless (L.objDefs ⟨none, g.symbol⟩).length == 1 do throwError "a is not defined once"
      match L.tlsBlockOf ⟨none, g.symbol⟩ 0 with
      | some blk =>
        unless blk.size == 4 && ((List.range 4).map blk.contents == List.replicate 4 (.int 0)) do
          throwError m!"a's block: size {blk.size}"
      | none => throwError "no block for a"
  trivial

/-- **`sizeof` of a thread-local object is a constant** (6.6p6, its
operand not evaluated, 6.5.3.4p2): `int n = sizeof t;` for a declared
`_Thread_local int t` (only declared) parses, the frontend folds it, so its typed
initialiser names no symbol (`tlsNoRef` holds) and `t` is not a symbol
of the program, and `n` holds `4`. -/
theorem frontend_sizeof_tls_links : True := by
  run_tac do
    match parse (("ext" ++ "ern") ++ " _Thread_local int t; int n = sizeof t;") with
    | .error ids => throwError m!"rejected: {ids}"
    | .ok p =>
      let some n := p.globals.toList.find? (·.name == "n") | throwError "no n"
      let some i := n.init | throwError "n: no initialiser"
      unless (staticInitRefs i.typed).isEmpty do throwError m!"n refers to {staticInitRefs i.typed}"
      unless i.flat == #[.int 4 4] do throwError m!"n: {repr i.flat}"
      let L : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [p] }
      unless L.syms.all (·.name != "t") do throwError "t is a symbol"
  trivial

/-- **An unselected arm is not evaluated** (6.6p7, 6.5.15p4):
`int *p = 1 ? &g : &t;` for a static `g` and a thread-local `t` is the
address constant `&g` (GCC and Clang accept it in strict C17), and the
frontend drops the arm `&t`, so the typed initialiser names only `g`
(`tlsNoRef` holds) and the flattened form is `g`'s relocation. -/
theorem frontend_unselected_tls_links : True := by
  run_tac do
    match parse ("_Thread_local int t; int g; int *p = 1 ? &g : &t;") with
    | .error ids => throwError m!"rejected: {ids}"
    | .ok p =>
      let some q := p.globals.toList.find? (·.name == "p") | throwError "no p"
      let some i := q.init | throwError "p: no initialiser"
      unless !(staticInitRefs i.typed).contains "t" do throwError m!"p refers to {staticInitRefs i.typed}"
      unless i.flat == #[.addr "g" 0] do throwError m!"p: {repr i.flat}"
  trivial

/-- The source is rejected with the diagnostic `id`. -/
def expectRejected (src id : String) : TacticM Unit :=
  match parse src with
  | .error ids => unless ids.contains id do throwError m!"{src}: {ids}"
  | .ok _ => throwError m!"{src}: accepted"

/-- **The constraints the frontend diagnoses**, which `Linked.WF` states
across units: one unit's declarations that disagree on thread storage
(6.7.1p3), a block-scope thread-local object without `static` or
a storage-class specifier for linkage (6.7.1p3), and a static initialiser taking a thread-local
object's address (6.6p9, 6.7.9p4); a thread-local object's initialiser
taking a static object's address is accepted. -/
theorem frontend_tls_constraints : True := by
  run_tac do
    expectRejected "int x; _Thread_local int x;" "decl.thread-local-mismatch"
    expectRejected "int f(void) { _Thread_local int x; return x; }" "decl.thread-local-block"
    match parse "_Thread_local int t; int *p = &t;" with
    | .error _ => pure ()
    | .ok _ => throwError "int *p = &t accepted"
    match parse "_Thread_local int t; _Thread_local int *p = &t;" with
    | .error _ => pure ()
    | .ok _ => throwError "_Thread_local int *p = &t accepted"
    match parse "int g; _Thread_local int *q = &g;" with
    | .error ids => throwError m!"&g rejected: {ids}"
    | .ok p => match p.globals.toList.find? (·.name == "q") with
      | some { init := some i, threadLocal := true, .. } =>
        unless i.flat == #[.addr "g" 0] do throwError m!"q: {repr i.flat}"
      | _ => throwError "no thread-local q"
  trivial

/-- **The intake still refuses thread-local objects** (`slice.global`):
the compiler has no thread-local storage yet. -/
theorem intake_refuses_tls : True := by
  run_tac do
    match parse "_Thread_local int x = 3; int main(void) { return x; }" with
    | .error ids => throwError m!"rejected: {ids}"
    | .ok p =>
      unless (VerifiedCC.Frontend.Slice.check p).any (·.id == "slice.global") do
        throwError "the intake accepts a thread-local object"
  trivial

end VerifiedCC.C.SemTestsTls
