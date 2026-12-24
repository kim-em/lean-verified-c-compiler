/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsR3
import VerifiedCC.C.RevealSharedFacts

/-!
# Regression tests of the C semantics: the fourth review of PR 10

Definitions-only tests, like the earlier `SemTests*.lean` (whose fixtures
they reuse), one or more per finding of the review and of the requests
of the bridge lanes; `scripts/mutation-check.sh` checks that each
rejects its mutation (docs/design/MUTATIONS.md, *PR 10 review 4, C
semantics*):

* whole pointers in foreign static initialisers: `foreign_fnptr_bytes`
  (`EnvBytes`), and function pointers from integer bytes:
  `env_callback_bytes` (`Decode.fnInts`, `chunkOf`);
* one definition per external function: `ext_def_fixed`
  (`ExtDefAgrees`), `ext_call_recorded` (`CallStep.external`);
* preconditions with the trace: `second_call_pre_ub` (`Contract.pre`,
  `CallStep.external`);
* the precondition of `exit` when `main` returns: `main_ret_pre_checked`
  (`CStep.mainRet`), `main_ret_pre_ub` (`CStep.mainRetUB`);
* nothing after a conflict: `conflict_only_ub` (`Step.exprStep`,
  `Step.call`, `ExprConflict`);
* character aliases of a scalar: `char_alias_conflicts`,
  `elements_independent` (`Touch.Same`);
* writability from qualifiers: `tentative_const_readonly`
  (`InitBlock.objUnit`), `extern_const_readonly` (`InitBlock.objEnv`);
* `void *` round trips: `void_ptr_round_trip` (`Conv.ptrToPtr`);
* qualification conversions of a foreign pointer:
  `qual_conv_misaligned_ok`, `qual_conv_other_type_ub`,
  `qual_conv_drop_ub`, `qual_conv_align_ub` (`Conv.ptrToPtr`, `addsQuals`);
* alignment across declarations: `env_obj_align_all_decls`
  (`InitBlock.objEnv`), `def_align_unlinkable` (`Linked.WF.alignDef`);
* forbidden silent divergence: `forbidden_idle_immediate_return`
  (`Step.envIdle`: no contract violation at a pending call, the
  environment that returns at once continues the execution);
* call-ins by address: `callIn_by_address` (`CallInTarget`);
* the environment's allocations over the units' objects:
  `env_alloc_over_unit_bad` (`Mem.EnvBadOps.allocBad`, `Mem.ValidAddr`);
* the environment's allocations over the image's area (lane C4):
  `env_alloc_over_unrevealed_bad`, `env_alloc_over_stack_bad`
  (`EnvSpec.imageArea`, `Mem.EnvOps.alloc`, `Mem.EnvBadOps.allocBad`),
  `env_alloc_area_violation` (`EnvViolation`),
  `env_alloc_outside_area_ok`, and `env_alloc_over_unrevealed_any` (the
  allocation the area rules out, which the semantics accepts without
  it);
* contracts do not see the record of the external calls (lane A7):
  `env_view_ignores_extCalls` (`Mem.sharedView`), `ext_pre_blind`
  (`CallStep.external`), `main_ret_pre_blind` (`CStep.mainRet`).
-/

namespace VerifiedCC.C.SemTestsR4

variable {P : LeanCFrontend.Ast.Program}

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsR2 VerifiedCC.C.SemTestsR3

variable (log : List Event)

/-! ### Whole pointers in foreign static initialisers: `int (*p)(void) = f;` -/

/-- The unit defines `int f(void)` and declares (without defining) `int (*p)(void)`. -/
def fnQT : QualType := .mk (.pointer (.mk (.function voidFty) {} none)) {} none

def gFP : GlobalVar := { gv "p" .external .declaration with type := fnQT, align := 8 }

def unitFP : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[gFP]
  functions := #[{ fd "f" .external .external (some mainRet0) with type := voidFty }]

def LFP : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitFP] }

/-- The foreign `p` (block 1; unused by the unit, so the environment's
own storage) holds the eight fragments of a pointer to `f` (block 0). -/
def pBlk : Block :=
  { blk0 .unknown 8 8 (.object true) .env none false with contents := fun i => .frag (.blk 0 0 .whole) i }

def fBlk : Block := blk0 .untyped 1 1 (.function (some 0) "f") .unit none false

def mFP : Mem :=
  { blocks := fun b => if b = 0 then some fBlk else if b = 1 then some pBlk else none, next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- The environment's `p` may hold `f`'s address as a whole pointer, with
its provenance: a load of `p` then gives a pointer to `f`'s block, which
the unit can call. -/
theorem foreign_fnptr_bytes :
    EnvBytes LFP mFP pBlk ∧ Mem.Decode mFP .fnPtr (Mem.getBytes pBlk 0 8) mFP (.ptr (.blk 0 0 .whole)) := by
  have hs : LFP.syms = [⟨none, "f"⟩] := by decide
  have hg : Mem.getBytes pBlk 0 8 = (List.range 8).map (fun k => (.frag (.blk 0 0 .whole) k : AByte)) := by
    simp [Mem.getBytes, pBlk]
  refine ⟨fun i hi => .inr ⟨0, 0, 0, fBlk, Nat.zero_le _, by simp [pBlk, blk0] at hi; omega, by decide, hg, rfl,
    .inl ⟨_, by rw [hs]; rfl, rfl⟩, by decide, fun s h d hd => ?_⟩, .fnWhole (by rw [hg]; decide)⟩
  rw [hs] at h; cases h
  have : LFP.objDecls ⟨none, "f"⟩ = [] := by decide
  rw [this] at hd; cases hd

/-- `p` holding the fragments of a pointer to `f` with subobject metadata `s`. -/
def pBlkS (s : PtrSub) : Block := { pBlk with contents := fun i => .frag (.blk 0 0 s) i }

def mFPS (s : PtrSub) : Mem :=
  { mFP with blocks := fun b => if b = 0 then some fBlk else if b = 1 then some (pBlkS s) else none }

/-- **Foreign startup pointers carry no subobject metadata** (`EnvBytes`,
docs/design/SUBOBJECT-PTR.md §11): the fragments of a pointer to the
same location as `foreign_fnptr_bytes`'s, but with a sub other than
`PtrSub.whole`, are no startup bytes of the environment. -/
theorem foreign_sub_bytes_excluded (s : PtrSub) (hs : s ≠ .whole) : ¬ EnvBytes LFP (mFPS s) (pBlkS s) := by
  intro h
  rcases h 0 (by show 0 < 8; decide) with ⟨v, hv⟩ | ⟨j, b, off, tb, hj, -, -, hg, -⟩
  · simp [pBlkS] at hv
  · obtain rfl : j = 0 := by omega
    have := congrArg (·[0]?) hg
    simp [Mem.getBytes, pBlkS] at this
    exact hs this.2.2

theorem foreign_bound_bytes_excluded : ¬ EnvBytes LFP (mFPS ⟨some ⟨0, 8⟩, none, none⟩) (pBlkS ⟨some ⟨0, 8⟩, none, none⟩) :=
  foreign_sub_bytes_excluded _ (by simp [PtrSub.whole])

theorem foreign_des_bytes_excluded : ¬ EnvBytes LFP (mFPS ⟨none, some default, none⟩) (pBlkS ⟨none, some default, none⟩) :=
  foreign_sub_bytes_excluded _ (by simp [PtrSub.whole])

theorem foreign_ev_bytes_excluded : ¬ EnvBytes LFP (mFPS ⟨none, none, some default⟩) (pBlkS ⟨none, none, some default⟩) :=
  foreign_sub_bytes_excluded _ (by simp [PtrSub.whole])

/-! #### Startup slots an `asm` contract sees (`InitMem.fragsWhole`)

`Mem.envView` keeps every slot of every block, so an operandless `asm`
(`Step.asmS0`, `Step.asmS0UB`) has a precondition that can read a
function's block and an environment object's slots past its end, which
`EnvBytes` leaves open. `preWhole b i` asks that slot `i` of block `b`
be no fragment of a pointer with a sub. -/

def preWhole (b i : Nat) : AsmContract :=
  { pre := fun _ _ m => ∀ blk, m.blocks b = some blk → (blk.contents i).Whole }

/-- Every startup memory meets `preWhole` at a function's block and at
any slot of an object of the environment. -/
theorem startup_preWhole {L : Linked} {m : Mem} (hm : InitMem L m) {b : Nat} {blk : Block}
    (hb : m.blocks b = some blk) (hk : blk.owner = .env ∨ blk.isObject = false) (i : Nat) (log : List Event) :
    (preWhole b i).pre log [] m.envView := by
  intro blk' h
  simp only [Mem.envView, hb, Option.map_some, Option.some.injEq] at h
  subst h
  exact hm.fragsWhole b blk hb hk i

/-- Block 0 with slot `i` holding the first fragment of a pointer to
block 1 with sub `s`. -/
def slotBlk (base : Block) (i : Nat) (s : PtrSub) : Block :=
  { base with contents := fun j => if j = i then .frag (.blk 1 0 s) 0 else .undef }
def slotMem (blk : Block) : Mem := { mFP with blocks := fun b => if b = 0 then some blk else none }

-- The three routes: a unit's function, a foreign function, and a
-- foreign object of 8 bytes at slot 8, one past its end.
def fnUnitBlk : Block := blk0 .untyped 1 1 (.function (some 0) "main") .unit none false
def fnEnvBlk : Block := blk0 .untyped 1 1 (.function none "f") .env none false
def envObjBlk : Block := blk0 .unknown 8 8 (.object true) .env none false

theorem slot_pre_iff (base : Block) (i : Nat) (s : PtrSub) :
    (preWhole 0 i).pre [] [] (slotMem (slotBlk base i s)).envView ↔ s = .whole := by
  constructor
  · intro h
    have := h _ rfl
    simpa [slotBlk, AByte.Whole] using this
  · intro hs blk h
    simp only [Mem.envView, slotMem, ↓reduceIte, Option.map_some, Option.some.injEq] at h
    subst h
    simp [slotBlk, AByte.Whole, hs]

/-- A sub other than `.whole` in any of the three routes fails the
contract, so no startup memory holds it; with `.whole` the contract
holds (the positive control). -/
theorem startup_slot_sub_excluded (L : Linked) (s : PtrSub) (hs : s ≠ .whole) :
    ¬ InitMem L (slotMem (slotBlk fnUnitBlk 0 s)) ∧ ¬ InitMem L (slotMem (slotBlk fnEnvBlk 0 s)) ∧
      ¬ InitMem L (slotMem (slotBlk envObjBlk 8 s)) :=
  ⟨fun hm => hs ((slot_pre_iff _ _ _).1 (startup_preWhole hm rfl (.inr rfl) 0 [])),
   fun hm => hs ((slot_pre_iff _ _ _).1 (startup_preWhole hm rfl (.inl rfl) 0 [])),
   fun hm => hs ((slot_pre_iff _ _ _).1 (startup_preWhole hm rfl (.inl rfl) 8 []))⟩

theorem startup_slot_whole_pre :
    (preWhole 0 0).pre [] [] (slotMem (slotBlk fnUnitBlk 0 .whole)).envView ∧
      (preWhole 0 0).pre [] [] (slotMem (slotBlk fnEnvBlk 0 .whole)).envView ∧
      (preWhole 0 8).pre [] [] (slotMem (slotBlk envObjBlk 8 .whole)).envView :=
  ⟨(slot_pre_iff _ _ _).2 rfl, (slot_pre_iff _ _ _).2 rfl, (slot_pre_iff _ _ _).2 rfl⟩

/-- Slot 0 of a foreign function's block holding a fragment of an
ambiguous pointer with sub `s`: `AByte.Whole`'s `.amb` case. -/
def ambBlk (s : PtrSub) : Block :=
  { fnEnvBlk with contents := fun j => if j = 0 then .frag (.amb 1 2 0 s) 0 else .undef }

theorem startup_amb_sub_excluded (L : Linked) (s : PtrSub) (hs : s ≠ .whole) : ¬ InitMem L (slotMem (ambBlk s)) := by
  intro hm
  have := startup_preWhole (b := 0) (blk := ambBlk s) hm rfl (.inl rfl) 0 [] _ rfl
  exact hs (by simpa [ambBlk, AByte.Whole] using this)

theorem startup_amb_whole_pre : (preWhole 0 0).pre [] [] (slotMem (ambBlk .whole)).envView := by
  intro blk h
  simp only [Mem.envView, slotMem, ↓reduceIte, Option.map_some, Option.some.injEq] at h
  subst h
  simp [ambBlk, AByte.Whole]

theorem startup_amb_sub_pre_fails :
    ¬ (preWhole 0 0).pre [] [] (slotMem (ambBlk ⟨some ⟨0, 8⟩, none, none⟩)).envView := fun h => by
  have := h _ rfl
  simp [ambBlk, AByte.Whole, PtrSub.whole] at this

theorem startup_slot_sub_pre_fails :
    ¬ (preWhole 0 8).pre [] [] (slotMem (slotBlk envObjBlk 8 ⟨some ⟨0, 8⟩, none, none⟩)).envView :=
  fun h => by simpa [PtrSub.whole] using (slot_pre_iff _ _ _).1 h

/-- Integer bytes as a list of abstract bytes reveal nothing. -/
theorem revealFrags_ints (m : Mem) : ∀ ws : List (BitVec 8), Mem.RevealFrags m (ws.map .int) m
  | [] => .nil
  | _ :: ws => .other (fun _ _ h => by cases h) (revealFrags_ints m ws)

/-- `f` exposed at 4096, as after its address escaped. -/
def fExp : Mem := mem1 (blk0 .untyped 1 1 (.function (some 0) "f") .unit (some 4096) true)

/-- The environment wrote the integer bytes of `f`'s address into memory
(`EnvOp.write` writes integers): read through a function pointer type,
they designate `f` (C11 6.3.2.3p5, `Mem.IntToFunPtr`), so the callback
can be called. -/
theorem env_callback_bytes :
    chunkOf T #[] fnQT.ty = some .fnPtr ∧
      Mem.Decode fExp .fnPtr ((bytesOfInt 8 4096).map .int) fExp (.ptr (.blk 0 0 .whole)) := by
  refine ⟨rfl, ?_⟩
  have hd := Mem.Decode.fnInts (m := fExp) (bs := (bytesOfInt 8 4096).map .int) (ints := bytesOfInt 8 4096)
    (p := .blk 0 0 .whole) (by decide) (revealFrags_ints _ _) (by simp [Mem.intBytes, List.mapM_map]; rfl)
    (.one ⟨_, rfl, rfl, rfl, rfl, by decide⟩ fun b' ⟨blk', hb, _⟩ => by
      by_cases h : b' = 0
      · exact h
      · simp [fExp, mem1, h] at hb)
  exact hd

/-! ### One definition per external function: `int f();` called as `f()`, then `f(1)` -/

/-- A prototyped function type compatible with one that is not variadic
is not variadic (C17 6.7.6.3p15; as `SemTestsFnPtr.compat_fun_not_variadic`,
restated here so that this file does not import that one's tests). -/
theorem compat_fun_not_variadic {L : Linked} {u₁ u₂ : Nat} {f g : FunType}
    (h : L.CompatTy u₁ u₂ (.function f) (.function g)) (hf : f.variadic = false) (hg : g.prototyped = true) :
    g.variadic = false := by
  obtain ⟨R, -, -, h⟩ := h
  simp only [tyCompatIn] at h
  obtain ⟨r, ps, v, p⟩ := f
  obtain ⟨r', ps', v', p'⟩ := g
  simp only [FunType.prototyped, FunType.variadic] at hf hg ⊢
  subst hf hg
  cases p <;> simp_all [funCompatIn]

/-- The memory after the call `f()` through `int f();`, home 0. -/
def mF0 : Mem := Mem.empty.recordExt "f" 0 ⟨0, noProtoTy, [], []⟩

/-- After the call `f()` through `int f();`, a call `f(1)` is undefined
(C17 6.5.2.2p6): the definition must match both calls (`ExtDefAgrees`),
and with no ellipsis allowed (6.7.6.3p15, `int f();` is not variadic)
no parameter list takes both no arguments and one. -/
theorem ext_def_fixed (h : Nat) (t : FunType) (knr : Bool) :
    ¬ ExtCallOK LNP EnvSpec.any mF0 0 "f" noProtoTy [intTy.ty] [.int 1] h t knr := by
  rintro ⟨⟨-, hpro, -, -, hdecl⟩, hag, -, hargs⟩
  obtain ⟨rfl, hcs⟩ := hag _ (by simp [mF0, Mem.recordExt]; rfl)
  have hv : t.variadic = false :=
    compat_fun_not_variadic
      (hdecl (0, { fd "f" .external .none none with type := noProtoTy })
        (by rw [show LNP.funDecls ⟨none, "f"⟩ = [(0, { fd "f" .external .none none with type := noProtoTy })] from rfl]; simp))
      rfl hpro
  have h1 := (hcs ⟨0, noProtoTy, [], []⟩ (by simp)).2 hpro
  have h2 := hargs hpro
  generalize t.params.map (·.ty.nonAtomic) = ps at h1 h2
  cases h1 with
  | nil => cases h2 with | extra hv' => simp [hv] at hv'
  | extra hv' => simp [hv] at hv'

/-- `f()` itself is defined there, so the record of the first call is
what rules `f(1)` out: with the definition `int f(void)`, home 0. -/
example : ExtCallOK LNP EnvSpec.any Mem.empty 0 "f" noProtoTy [] [] 0 voidFty false := by
  refine ⟨⟨by decide, rfl, by decide, by simp [EnvSpec.any, Contract.any], ?_⟩, by simp [ExtDefAgrees, Mem.empty], ?_, fun _ => ?_⟩
  · intro d hd
    have : LNP.funDecls ⟨none, "f"⟩ = [(0, { fd "f" .external .none none with type := noProtoTy })] := rfl
    rw [this] at hd; simp at hd; subst hd
    exact Linked.compatTy_none (by decide)
  · exact Linked.compatTy_none (by decide)
  · exact .nil

/-- A call to the environment records itself (`Mem.recordExt`), so later
calls are checked against it. -/
theorem ext_call_recorded (L : Linked) (E : EnvSpec) (e : RExpr) (c : ExprCont) (k : Cont) (a : Act)
    (stk : List Frame) (m : Mem) (sym : String) (abis : List AbiVal) (stk' : List Frame) (m' : Mem)
    (sp : Nat) (h : CallStep L E log e c k a stk m (some (.extCall sym abis sp)) (.wait stk' m')) :
    ∃ d, m'.extCalls sym = some d := by
  cases h with
  | external | externalMem => exact ⟨_, show (if sym = sym then _ else _) = _ from ite_eq_left rfl⟩

/-! ### Preconditions with the trace: a second call -/

/-- `int f(void);` -/
def unitO : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[{ fd "f" .external .none none with type := voidFty }]

def LO : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitO] }

/-- `f` may be called once (as `exit`, C11 7.22.4.4p2). -/
def onceSpec : EnvSpec :=
  { contract := fun g => if g = "f" then { pre := fun _ log _ _ => Event.extCall "f" [] 0 ∉ log } else Contract.any }

/-- After a first call, the precondition, which sees the trace, rejects a
second one: undefined behaviour of the units, not a response the
environment must refuse. -/
theorem second_call_pre_ub (c : ExprCont) (k : Cont) (a : Act) (stk : List Frame) (l : Option Event) (s' : State) :
    ¬ CallStep LO onceSpec [.extCall "f" [] 0x7f08] (.op callF intTy [.val (.ptr (.blk 0 0 .whole)) []]) c k a stk fMem l s' := by
  intro h
  cases h with
  | internal hp _ _ _ hb _ hk | internalVol hp _ _ _ hb _ hk | internalVa hp _ _ _ hb _ hk
  | internalMem hp _ _ _ hb _ hk | internalMemVol hp _ _ _ hb _ hk =>
    cases hp with
    | here =>
      simp only [fMem, mem1] at hb
      split at hb
      · cases hb; cases hk
      · cases hb
    | kid hi hp' =>
      rename_i i _ _
      match i, hi with
      | 0, hi => cases hi; cases hp'
  | external hp hv _ hn hb _ hk _ _ _ hpre | externalMem hp hv _ hn hb _ hk _ _ _ hpre
  | placeMemRefused hp hv _ hn hb _ hk _ _ _ hpre =>
    cases hp with
    | here =>
      simp only [valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hv
      simp only [Mem.norm, VerifiedCC.C.Ptr.blk.injEq] at hn
      obtain ⟨rfl, -⟩ := hn
      simp only [fMem, mem1, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      cases hk
      simp [onceSpec, Mem.histView, histViewOf] at hpre
    | kid hi hp' =>
      rename_i i _ _
      match i, hi with
      | 0, hi => cases hi; cases hp'
  | placeRefused hp hv _ hn hb _ hk _ _ _ _ hno =>
    cases hp with
    | here =>
      simp only [valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hv
      -- `fMem`'s only block is shared and holds no fragment: the closure
      -- shares nothing and the memory is resolved.
      have hres : fMem.SharedResolved := Mem.sharedResolved_of_noFrag fun p ⟨_, b', blk', _, _, ⟨hb', _⟩, hc⟩ => by
        simp only [fMem, mem1] at hb'
        split at hb'
        · cases hb'; simp [blk0] at hc
        · cases hb'
      refine hno ⟨fMem, [], fMem, fMem, by rw [List.zip_nil_right]; exact .nil, rfl, .done fun b' blk' _ hb' => ?_, .done hres⟩
      simp only [fMem, mem1] at hb'
      split at hb'
      · cases hb'; rfl
      · cases hb'
    | kid hi hp' =>
      rename_i i _ _
      match i, hi with
      | 0, hi => cases hi; cases hp'

/-! ### The precondition of `exit` when `main` returns -/

/-- `exit` may not be called with status 0. -/
def noZeroExit : EnvSpec :=
  { contract := fun f => if f = "exit" then { pre := fun _ _ vs _ => vs ≠ [.int 0] } else Contract.any }

/-- Returning 0 from `main` calls `exit(0)`, whose precondition fails:
undefined, as the explicit call is. -/
theorem main_ret_pre_ub :
    CStep L2 noZeroExit (.run (.ret (.int 0) .stop actA [] Mem.empty) log) none (.run .wrong log) :=
  .mainRetUB (r := .mk 32 0) (.retOut (s := fun _ => none) (fun _ _ _ _ _ h => by cases h) rfl (.val (.int rfl))
    (.done fun _ _ _ hb => by simp [Cont.scopes, Mem.freeAll, Mem.empty] at hb)
    (.done (Mem.sharedResolved_of_noShared fun _ _ hb => by simp [Cont.scopes, Mem.freeAll, Mem.empty] at hb))
    fun _ _ _ _ ⟨hb, _⟩ => by simp [Cont.scopes, Mem.freeAll, Mem.empty] at hb) (by simp [noZeroExit, Mem.argView])

/-- ... and it does not terminate normally through that `exit`. -/
theorem main_ret_pre_checked (sp : Nat) (s' : CState) :
    ¬ CStep L2 noZeroExit (.run (.ret (.int 0) .stop actA [] Mem.empty) log) (some (.extCall "exit" [.mk 32 0] sp)) s' := by
  intro h
  cases h with
  | step hs => cases hs
  | mainRet _ hpre => simp [noZeroExit, Mem.argView] at hpre

/-! ### Nothing after a conflict: `(i++, f()) + (i++, f())` once both increments are made -/

def confE : RExpr :=
  .op plusNode intTy [.seqd commaNode intTy [wI] (.src callE), .seqd commaNode intTy [wI] (.src callE)]

/-- Once the conflict is there, the only step is to undefined behaviour:
no call is made, so none can end the process normally (C11 6.5p2). -/
theorem conflict_only_ub (E : EnvSpec) (c : ExprCont) (k : Cont) (stk : List Frame) (m : Mem) (l : Option Event)
    (s' : State) (h : Step L2 E log (.expr confE c k actA stk m) l s') : s' = .wrong := by
  have hc : ExprConflict confE := ⟨_, _, _, .hole [], _, .here, ⟨0, 1, _, _, by decide, rfl, rfl,
    ⟨wI, by simp [RExpr.touched], wI, by simp [RExpr.touched], by unfold Touch.Same; decide, .inl rfl⟩⟩⟩
  cases h with
  | exprStep hn => exact absurd hc hn
  | call hn => exact absurd hc hn
  | vol hn => exact absurd hc hn
  | trap hn => exact absurd hc hn
  | stmtExprS hn => exact absurd hc hn
  | asmNext hd => cases hd
  | asmEnter hd => cases hd
  | volRMW hn | volRMWUB hn | volRMWReadConflictUB hn | asmVolRMWConflictUB hn | asmVolRMWConflictTmpsUB hn =>
    exact absurd hc hn
  | alloca hn => exact absurd hc hn
  | atomic hn => exact absurd hc hn
  | atomicVol hn => exact absurd hc hn
  | tmpsEnd hd => simp [confE, RExpr.done] at hd
  | _ => rfl

/-! ### Character aliases of a scalar: `(x = 1) + (*(unsigned char *)&x = 2)` -/

/-- The write of `int x` and a write of one of its bytes are to the same
scalar object (C11 6.5p2). -/
theorem char_alias_conflicts : Conflict [⟨true, 0, 0, 4, false, false, false, .plain⟩] [⟨true, 0, 1, 1, false, false, true, .plain⟩] := by
  unfold Conflict Touch.Same; decide

/-- Distinct elements of an array, and a byte of another element, are
not. -/
theorem elements_independent :
    ¬ Conflict [⟨true, 0, 0, 4, false, false, false, .plain⟩] [⟨true, 0, 4, 4, false, false, false, .plain⟩, ⟨true, 0, 5, 1, false, false, true, .plain⟩] := by
  rintro ⟨x, hx, y, hy, hs, -⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  subst hx
  rcases hy with rfl | rfl <;> simp [Touch.Same] at hs

/-! ### Writability from qualifiers: `const int x;` and a declared `const int y` -/

def gTC : GlobalVar := { gv "x" .external .tentative with type := constInt }

def unitTC : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[gTC]
  functions := #[]

def LTC : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitTC] }

/-- The tentative definition `const int x;` (which the frontend does not
mark read-only) is read-only (C11 6.7.3p6): its block, of kind `object
true` as every object a unit defines, has every bit of its 4 bytes
`const` by its declared type (`Block.ConstAt`), so no store of any byte
of it is allowed (`Block.WritableBytes`). -/
theorem tentative_const_readonly (blk : Block) (h : InitBlock LTC ⟨none, "x"⟩ blk) :
    blk.kind = .object true ∧ ∀ j k, j < 4 → k < 8 → blk.ConstAt j k := by
  have hd : LTC.objDefs ⟨none, "x"⟩ = [(0, gTC)] := rfl
  have hf : LTC.funDefs ⟨none, "x"⟩ = [] := rfl
  have hfd : LTC.funDecls ⟨none, "x"⟩ = [] := rfl
  cases h with
  | fnUnit h => rw [hf] at h; cases h
  | fnEnv hne => exact absurd hfd hne
  | objUnit hdef hn _ hs _ hk _ _ hty =>
    rw [hd] at hdef
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hdef
    obtain ⟨rfl, rfl⟩ := hdef
    rw [show objSize LTC.target (LTC.comps 0) (LTC.enums 0) gTC.type.ty = some 4 by decide +kernel] at hn
    cases hn
    refine ⟨hk, fun j k hj hk' => Block.constAt_scalar hty (by intro c h; cases h) (by intro e l h; cases h)
      (s := 4) (by decide +kernel) rfl hj (by rw [hs]; exact hj) hk'⟩
  | objEnv _ hnd => rw [hd] at hnd; cases hnd

def gEC : GlobalVar := { gv "y" .external .declaration with type := constInt }

def unitEC : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[gEC]
  functions := #[]

def LEC : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitEC] }

/-- The environment's `y`, declared (not defined) as `const int y`, is read-only. -/
theorem extern_const_readonly (blk : Block) (h : InitBlock LEC ⟨none, "y"⟩ blk) : blk.isWritable = false := by
  have hd : LEC.objDecls ⟨none, "y"⟩ = [(0, gEC)] := rfl
  have hd0 : LEC.objDefs ⟨none, "y"⟩ = [] := rfl
  have hf : LEC.funDefs ⟨none, "y"⟩ = [] := rfl
  have hfd : LEC.funDecls ⟨none, "y"⟩ = [] := rfl
  cases h with
  | fnUnit h => rw [hf] at h; cases h
  | fnEnv hne => exact absurd hfd hne
  | objUnit hdef => rw [hd0] at hdef; cases hdef
  | objEnv hmem _ _ _ _ hk =>
    rw [hd, List.mem_singleton] at hmem
    simp only [Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    rw [hd] at hk
    simp [Block.isWritable, hk, constObj, gEC, constInt]

/-! ### `void *` round trips: `int *p = (int *)1; void *v = p; (int *)v` -/

def voidQT : QualType := .mk .void {} none

/-- The conversion back from `void *` steps in the model, though the
pointer is not aligned for `int`: the model's exemption (`fromVoidPtr`),
more defined than C17, where 6.3.2.3p7 makes the misaligned result
undefined (docs/C-SEMANTICS.md `c17-4`). -/
theorem void_ptr_round_trip :
    Conv T P Mem.empty .pointerToPointer (.pointer voidQT) (.pointer intTy) (.ptr (.addr 1)) Mem.empty (.ptr (.addr 1)) :=
  .ptrToPtr rfl (.inl rfl)

/-! ### Qualification conversions of a foreign pointer: `int *raw(void);` returning address 1 -/

def cIntQT : QualType := .mk (.int .int) { const := true } none
def cUIntQT : QualType := .mk (.int .uint) { const := true } none
/-- `const A` for `typedef int A __attribute__((aligned(16)))`. -/
def cA16QT : QualType := .mk (.int .int) { const := true, align := 16 } none

/-- The environment's `int *` at address 1 (`OfAbi.ptr` does not check
alignment; a C producer can make one, C11 6.3.2.3p5) converts to
`const int *` (6.3.2.3p2). -/
theorem qual_conv_misaligned_ok :
    OfAbi T #[] #[] Mem.empty (.pointer intTy) (.mk 64 1) Mem.empty.bumpAmb (.ptr (.addr 1)) ∧
      Conv T P Mem.empty.bumpAmb .pointerToPointer (.pointer intTy) (.pointer cIntQT) (.ptr (.addr 1))
        Mem.empty.bumpAmb (.ptr (.addr 1)) :=
  ⟨.ptr (fun _ h => nomatch h) (.none fun _ _ _ h => nomatch h.1), .ptrToPtr rfl (.inr (.inl rfl))⟩

/-- ... but not to `const unsigned *`, a different object type (6.3.2.3p7). -/
theorem qual_conv_other_type_ub (m' : Mem) (v : Val) :
    ¬ Conv T P Mem.empty.bumpAmb .pointerToPointer (.pointer intTy) (.pointer cUIntQT) (.ptr (.addr 1)) m' v := by
  intro h
  cases h with
  | ptrToPtr hdst hal =>
    cases hdst
    rcases hal with hv | hv | hal
    · cases hv
    · exact absurd hv (by decide)
    have := hal (fun _ => 8) ⟨⟨fun _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h), fun _ h => (nomatch h)⟩,
      fun _ _ _ h => (nomatch h)⟩
    simp only [ptrAlign, rowAlign, objAlign, scalarAlign, cUIntQT, QualType.ty, QualType.quals, Option.orElse, Option.getD] at this
    exact absurd this (by decide)
  | fltToInt _ hsrc => cases hsrc
  | fltToFlt _ hsrc => cases hsrc
  | fltToWide hk => rcases hk with h | h <;> cases h
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- ... nor from `const int *` to `int *`, which removes a qualifier
(6.3.2.3p2 does not cover it). -/
theorem qual_conv_drop_ub (m' : Mem) (v : Val) :
    ¬ Conv T P Mem.empty.bumpAmb .pointerToPointer (.pointer cIntQT) (.pointer intTy) (.ptr (.addr 1)) m' v := by
  intro h
  cases h with
  | ptrToPtr hdst hal =>
    cases hdst
    rcases hal with hv | hv | hal
    · cases hv
    · exact absurd hv (by decide)
    have := hal (fun _ => 8) ⟨⟨fun _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h), fun _ h => (nomatch h)⟩,
      fun _ _ _ h => (nomatch h)⟩
    simp only [ptrAlign, rowAlign, objAlign, scalarAlign, intTy, QualType.ty, QualType.quals, Option.orElse, Option.getD] at this
    exact absurd this (by decide)
  | fltToInt _ hsrc => cases hsrc
  | fltToFlt _ hsrc => cases hsrc
  | fltToWide hk => rcases hk with h | h <;> cases h
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- ... nor from `int *` to `const A *` for `typedef int A
__attribute__((aligned(16)))`, another GNU alignment. -/
theorem qual_conv_align_ub (m' : Mem) (v : Val) :
    ¬ Conv T P Mem.empty.bumpAmb .pointerToPointer (.pointer intTy) (.pointer cA16QT) (.ptr (.addr 1)) m' v := by
  intro h
  cases h with
  | ptrToPtr hdst hal =>
    cases hdst
    rcases hal with hv | hv | hal
    · cases hv
    · exact absurd hv (by decide)
    have := hal (fun _ => 8) ⟨⟨fun _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h), fun _ h => (nomatch h)⟩,
      fun _ _ _ h => (nomatch h)⟩
    simp only [ptrAlign, rowAlign, objAlign, scalarAlign, cA16QT, QualType.ty, QualType.quals, Option.orElse, Option.getD] at this
    exact absurd this (by decide)
  | fltToInt _ hsrc => cases hsrc
  | fltToFlt _ hsrc => cases hsrc
  | fltToWide hk => rcases hk with h | h <;> cases h
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-! ### Alignment across declarations: declarations `_Alignas(32) int x` and `int x` -/

def gX32 : GlobalVar := { gv "x" .external .declaration with align := 32 }

def unitX32 : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[gX32]
  functions := #[]

def unitX4 : Program := { unitX32 with globals := #[gv "x" .external .declaration] }

def LX : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitX32, unitX4] }

/-- The environment's definition honours the alignment of every
declaration (C11 6.7.5p7), whichever supplies the witness. -/
theorem env_obj_align_all_decls (blk : Block) (h : InitBlock LX ⟨none, "x"⟩ blk) : 32 ∣ blk.align := by
  have hd : LX.objDecls ⟨none, "x"⟩ = [(0, gX32), (1, gv "x" .external .declaration)] := rfl
  have hd0 : LX.objDefs ⟨none, "x"⟩ = [] := rfl
  have hf : LX.funDefs ⟨none, "x"⟩ = [] := rfl
  have hfd : LX.funDecls ⟨none, "x"⟩ = [] := rfl
  cases h with
  | fnUnit h => rw [hf] at h; cases h
  | fnEnv hne => exact absurd hfd hne
  | objUnit hdef => rw [hd0] at hdef; cases hdef
  | objEnv _ _ _ _ hdiv => exact hdiv (0, gX32) (by rw [hd]; exact List.mem_cons_self ..)

def unitD : Program := { unitX32 with globals := #[gv "x" .external .tentative] }

def LDA : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitD, unitX32] }

/-- A definition `int x;` with a declaration of `_Alignas(32) int x`
in another unit (C11 6.7.5p7) does not link. -/
theorem def_align_unlinkable : ¬ LDA.WF := by
  intro hwf
  have hs : (⟨none, "x"⟩ : Sym) ∈ LDA.syms := by decide
  have hd : LDA.objDefs ⟨none, "x"⟩ = [(0, gv "x" .external .tentative)] := rfl
  have hdl : LDA.objDecls ⟨none, "x"⟩ = [(0, gv "x" .external .tentative), (1, gX32)] := rfl
  have := hwf.alignDef _ hs _ (by rw [hd]; exact List.mem_singleton_self _) (1, gX32) (by rw [hdl]; simp)
  exact absurd this (by decide)

/-! ### Forbidden silent divergence -/

/-- `putchar('A')` must return (`diverge` is false): its contract
forbids computing for ever. -/
def putcharMustSpec : EnvSpec :=
  { contract := fun f => if f = "putchar" then
      { allowed := fun _ _ _ _ _ _ ev => ev = .extRet (some (.mk 32 65)) [.output 1 65], diverge := fun _ _ _ _ => False }
      else Contract.any }

/-- A silent step of the environment during an external call at the
head of the stack keeps the call pending, whatever its contract
(`Step.envIdle`, the only one; with an `asm` block at the head, the
silent steps are `Step.asmIdle`, and `Step.asmTrap` when
`AsmContract.trap` permits it). -/
theorem pending_silent_step {E : EnvSpec} {log : List Event} {fr : Frame} {stk : List Frame} {m : Mem} {s' : State}
    (hp : ∃ f args hist rt e c k a, fr = .pending f args hist rt e c k a)
    (h : Step L2 E log (.wait (fr :: stk) m) none s') : s' = .wait (fr :: stk) m := by
  obtain ⟨f, args, hist, rt, e, c, k, a, rfl⟩ := hp
  cases h with
  | envIdle => rfl

/-- Silent executions of the open semantics from a pending external call
at the head of the stack stay there. -/
theorem pending_silent_star {E : EnvSpec} {fr : Frame} {stk : List Frame} {m : Mem}
    (hp : ∃ f args hist rt e c k a, fr = .pending f args hist rt e c k a) :
    ∀ {c tr c'}, Sem.Star (openLTS L2 E) c tr c' → tr = [] → c.1 = .wait (fr :: stk) m → c' = c := by
  intro c tr c' hst
  induction hst with
  | refl => intro _ _; rfl
  | @step s s₁ s₂ l tr hs _ ih =>
    intro htr hc
    obtain ⟨hl, rfl⟩ : l = none ∧ tr = [] := by cases l <;> simp_all
    subst hl
    obtain ⟨hs, h2⟩ := hs
    rw [hc] at hs
    have h1 := pending_silent_step hp hs
    have he : s₁ = s := by
      rcases s with ⟨x, y⟩; rcases s₁ with ⟨x₁, y₁⟩
      simp only at hc h1 h2; subst hc h1; simp [h2]
    subst he
    exact ih rfl hc

/-- **A forbidden divergence excuses nothing after a return** (PR 21's
second review). `putchar` must return (its contract forbids divergence);
during the call the source has no environment contract violation at the
call's trace (no `Beh.envBad []`: the environment's silent steps keep the
call pending, `pending_silent_star`), so no target continuation is
excused there, and the environment that returns at once, as the contract
asks, continues the source execution. -/
theorem forbidden_idle_immediate_return (k : Cont) (m : Mem) (log : List Event) (hbr : ¬ RetBreach log m) :
    ¬ Sem.Behaves (openLTS L2 putcharMustSpec) (.wait [putcharFrame k] m, log) (.envBad []) ∧
    ∃ s', Step L2 putcharMustSpec log (.wait [putcharFrame k] m) (some (.extRet (some (.mk 32 65)) [.output 1 65])) s' ∧
      s' ≠ .envWrong := by
  refine ⟨fun h => ?_, ⟨_, .extRet (by simp [putcharMustSpec]) (.output .nil) (.val (.int (k := .int) (n := 4)
    (by decide) rfl rfl)) .here hbr, fun h => by cases h⟩⟩
  cases h with
  | envBad hst hb =>
    have := pending_silent_star (stk := []) (m := m) ⟨_, _, _, _, _, _, _, _, rfl⟩ hst rfl rfl
    subst this
    exact hb

/-! ### Call-ins by address: two units' `static void f(void)` -/

def sF : FunctionDecl := { fd "f" .internal .external (some mainRet0) with type := voidFty }

def unitS : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[sF]

def LS : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitS, unitS] }

/-- Unit 0's `f` at 64, unit 1's at 128, both escaped. -/
def mS : Mem :=
  { blocks := fun b => if b = 0 then some (blk0 .untyped 1 1 (.function (some 0) "f") .unit (some 64) true)
      else if b = 1 then some (blk0 .untyped 1 1 (.function (some 1) "f") .unit (some 128) true) else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- A call-in at 128 is unit 1's `f`, not unit 0's. -/
theorem callIn_by_address (u : Nat) (d : FunctionDecl) (body : FunctionBody) (h : CallInTarget LS mS 128 u d body) :
    u = 1 := by
  obtain ⟨b, blk, f, hb, -, -, ha, hk, -⟩ := h
  by_cases h0 : b = 0
  · subst h0; simp only [mS, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [blk0] at ha
  · by_cases h1 : b = 1
    · subst h1; simp only [mS, h0, ↓reduceIte, Option.some.injEq] at hb; subst hb
      simp only [blk0, BlockKind.function.injEq, Option.some.injEq] at hk
      exact hk.1.symm
    · simp [mS, h0, h1] at hb

/-! ### The environment's allocations over the units' objects -/

/-- An allocation of the environment at an address that overlaps a live
block already placed there (an object of the units, revealed at `base`)
is a contract violation (`envBad`): no valid address (`Mem.ValidAddr`) is
disjoint from it. (A block not revealed yet has no address to overlap:
the allocation then constrains its placement, `Mem.Consistent`.) -/
theorem env_alloc_over_unit_bad (m : Mem) (b : BlockId) (ub : Block) (base a n : Nat) (ops : List EnvOp)
    (hb : m.blocks b = some ub) (hne : b ≠ m.next) (hlive : ub.died = none) (ha : ub.addr = some base)
    (hov : a < base + ub.size ∧ base < a + n) : Mem.EnvBadOps EnvSpec.any.imageArea m (.alloc a n :: ops) := by
  refine .allocBad (.inr (.inr fun blk hblk hv => ?_))
  have hsz : blk.size = n := by
    simp only [Mem.alloc, Mem.update, ↓reduceIte, Option.some.injEq] at hblk; rw [← hblk]
  have hb' : (m.alloc n 1 .unknown (.object true) .envHeap false).1.blocks b = some ub := by
    simp [Mem.alloc, Mem.update, hne, hb]
  rcases hv.1.2.2.2.1 b ub base hne hb' ha (by simp [Mem.lifetimesOverlap, hlive]) with h | h <;> omega

/-! ### The environment's allocations over the image's area -/

/-- An unrevealed object of the units, of 4 bytes: the compiled program
has it at 16, but the semantics has not revealed its address. -/
def unrevUnitObj : Mem := mem1 (blk0 fxInt 4 4 (.object true) .unit none false)

/-- An environment whose image's area is the units' object at 16 and a
stack `[4096, 8192)`. -/
def areaSpec : EnvSpec := { imageArea := fun x => (16 ≤ x ∧ x < 20) ∨ (4096 ≤ x ∧ x < 8192) }

/-- A placement of `unrevUnitObj` and an allocation of `n` bytes after
it, the object at `a₀` and the allocation at `a₁`. -/
theorem consistent_unrev_alloc (n a₀ a₁ : Nat) (h₀ : a₀ % 4 = 0) (h₀' : 0 < a₀) (h₀'' : a₀ + 4 ≤ Mem.addrBound)
    (h₁ : 0 < a₁) (h₁' : a₁ + n ≤ Mem.addrBound) (hd : a₀ + 4 ≤ a₁ ∨ a₁ + n ≤ a₀) :
    Mem.Consistent (unrevUnitObj.alloc n 1 .unknown (.object true) .envHeap false).1 (fun b => if b = 0 then a₀ else a₁) := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by
    simp [unrevUnitObj, mem1, Mem.alloc, Mem.update] at hc⟩
  · by_cases e1 : b = 1
    · subst e1
      simp only [unrevUnitObj, mem1, Mem.alloc, Mem.update, ↓reduceIte, Option.some.injEq] at hb; subst hb
      simp only [Nat.one_ne_zero, ↓reduceIte, Nat.mod_one, true_and]
      exact ⟨h₁, Block.fits_of_le (Nat.mod_one _) h₁ h₁' (fun _ h => by cases h), fun _ h => by cases h⟩
    · by_cases e0 : b = 0
      · subst e0
        simp only [unrevUnitObj, mem1, Mem.alloc, Mem.update, Nat.zero_ne_one, ↓reduceIte,
          Option.some.injEq] at hb; subst hb
        exact Block.placed_of_le h₀ h₀' h₀'' (fun _ h => by cases h)
      · simp [unrevUnitObj, mem1, Mem.alloc, Mem.update, e0, e1] at hb
  · have hb₀ : ∀ c blk, (unrevUnitObj.alloc n 1 .unknown (.object true) .envHeap false).1.blocks c = some blk → c = 0 ∨ c = 1 :=
      fun c blk h => by
        by_cases e1 : c = 1
        · exact .inr e1
        · by_cases e0 : c = 0
          · exact .inl e0
          · simp [unrevUnitObj, mem1, Mem.alloc, Mem.update, e0, e1] at h
    have hsz : ∀ c blk, (unrevUnitObj.alloc n 1 .unknown (.object true) .envHeap false).1.blocks c = some blk →
        blk.size = if c = 0 then 4 else n := fun c blk h => by
      rcases hb₀ c blk h with rfl | rfl
      · simp only [unrevUnitObj, mem1, Mem.alloc, Mem.update, Nat.zero_ne_one, ↓reduceIte,
          Option.some.injEq] at h; subst h; rfl
      · simp only [unrevUnitObj, mem1, Mem.alloc, Mem.update, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
    have e := hsz b blk hb; have e' := hsz b' blk' hb'
    rcases hb₀ b blk hb with rfl | rfl <;> rcases hb₀ b' blk' hb' with rfl | rfl
    · exact absurd rfl hne
    · simp only [↓reduceIte, Nat.one_ne_zero] at e e' ⊢; omega
    · simp only [↓reduceIte, Nat.one_ne_zero] at e e' ⊢; omega
    · exact absurd rfl hne

/-- `consistent_unrev_alloc`'s placement is bounded. -/
theorem bounded_unrev_alloc (n a₀ a₁ : Nat) (h₀'' : a₀ + 4 ≤ Mem.addrBound) (h₁' : a₁ + n ≤ Mem.addrBound) :
    Mem.Bounded (unrevUnitObj.alloc n 1 .unknown (.object true) .envHeap false).1 (fun b => if b = 0 then a₀ else a₁) :=
  fun b blk hb => by
    by_cases e1 : b = 1
    · subst e1
      simp only [unrevUnitObj, mem1, Mem.alloc, Mem.update, ↓reduceIte, Option.some.injEq] at hb; subst hb
      simpa using h₁'
    · by_cases e0 : b = 0
      · subst e0
        simp only [unrevUnitObj, mem1, Mem.alloc, Mem.update, Nat.zero_ne_one, ↓reduceIte,
          Option.some.injEq] at hb; subst hb
        simpa [blk0] using h₀''
      · simp [unrevUnitObj, mem1, Mem.alloc, Mem.update, e0, e1] at hb

/-- `consistent_unrev_alloc`'s placement (see `Mem.placement_of_bounded`). -/
theorem placement_unrev_alloc (n a₀ a₁ : Nat) (h₀ : a₀ % 4 = 0) (h₀' : 0 < a₀) (h₀'' : a₀ + 4 ≤ Mem.addrBound)
    (h₁ : 0 < a₁) (h₁' : a₁ + n ≤ Mem.addrBound) (hd : a₀ + 4 ≤ a₁ ∨ a₁ + n ≤ a₀) :
    Mem.Placement (unrevUnitObj.alloc n 1 .unknown (.object true) .envHeap false).1 (fun b => if b = 0 then a₀ else a₁) :=
  Mem.placement_of_bounded (consistent_unrev_alloc n a₀ a₁ h₀ h₀' h₀'' h₁ h₁' hd) (bounded_unrev_alloc n a₀ a₁ h₀'' h₁')

/-- Revealing block `b` at its position in a bounded consistent
placement keeps that placement bounded and consistent, so the result has
a bounded placement (`Mem.KeepsBound` from any memory). Proved here from
the definitions, so that the tests import no proof module. -/
theorem keeps_of_reveal {m m₀ : Mem} {pl : BlockId → Nat} {b : BlockId} {blk : Block} {a : Nat} {e s : Bool}
    (hb : m₀.blocks b = some blk) (hc : Mem.Consistent m₀ pl) (hbd : Mem.Bounded m₀ pl) (hpl : pl b = a) :
    Mem.KeepsBound m (m₀.update b { blk with addr := some a, exposed := e, shared := s }) := by
  refine Mem.keepsBound_of_bounded ⟨pl, ⟨fun b' x hx => ?_, fun b₁ b₂ x₁ x₂ hne h₁ h₂ ho ho' => ?_, hc.2.2⟩,
    fun b' x hx => ?_⟩
  · by_cases hbb : b' = b
    · subst hbb; simp only [Mem.update, ↓reduceIte, Option.some.injEq] at hx; subst hx
      obtain ⟨hm, hp, hf, -⟩ := hc.1 b' blk hb
      refine ⟨hm, hp, ⟨hf.1, hf.2.1, fun a' ha' => ?_⟩, fun a' ha' => ?_⟩
      · cases ha'; rw [← hpl]; exact hbd b' blk hb
      · cases ha'; exact hpl
    · simp only [Mem.update, hbb, ↓reduceIte] at hx; exact hc.1 _ _ hx
  · have hx : ∀ c y, (m₀.update b { blk with addr := some a, exposed := e, shared := s }).blocks c = some y →
        ∃ z, m₀.blocks c = some z ∧ y.size = z.size ∧ y.born = z.born ∧ y.died = z.died := fun c y h => by
      by_cases hcb : c = b
      · subst hcb; simp only [Mem.update, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨_, hb, rfl, rfl, rfl⟩
      · simp only [Mem.update, hcb, ↓reduceIte] at h; exact ⟨_, h, rfl, rfl, rfl⟩
    obtain ⟨z₁, hz₁, s₁, bo₁, d₁⟩ := hx _ _ h₁
    obtain ⟨z₂, hz₂, s₂, bo₂, d₂⟩ := hx _ _ h₂
    rw [s₁, s₂]
    exact hc.2.1 _ _ _ _ hne hz₁ hz₂ (by unfold Mem.lifetimesOverlap at ho ⊢; rwa [← bo₁, ← d₂])
      (by unfold Mem.lifetimesOverlap at ho' ⊢; rwa [← bo₂, ← d₁])
  · by_cases hbb : b' = b
    · subst hbb; simp only [Mem.update, ↓reduceIte, Option.some.injEq] at hx; subst hx; exact hbd b' blk hb
    · simp only [Mem.update, hbb, ↓reduceIte] at hx; exact hbd _ _ hx

/-- The environment's allocation at `a₁` keeps the bound
(`Mem.KeepsBound`): the same placement, with the new block revealed at
`a₁`. -/
theorem keeps_unrev_alloc (n a₀ a₁ : Nat) (h₀ : a₀ % 4 = 0) (h₀' : 0 < a₀) (h₀'' : a₀ + 4 ≤ Mem.addrBound)
    (h₁ : 0 < a₁) (h₁' : a₁ + n ≤ Mem.addrBound) (hd : a₀ + 4 ≤ a₁ ∨ a₁ + n ≤ a₀) {blk : Block}
    (hblk : (unrevUnitObj.alloc n 1 .unknown (.object true) .envHeap false).1.blocks unrevUnitObj.next = some blk) :
    Mem.KeepsBound unrevUnitObj ((unrevUnitObj.alloc n 1 .unknown (.object true) .envHeap false).1.update unrevUnitObj.next
      { blk with addr := some a₁, exposed := true, shared := true }) :=
  keeps_of_reveal hblk (consistent_unrev_alloc n a₀ a₁ h₀ h₀' h₀'' h₁ h₁' hd) (bounded_unrev_alloc n a₀ a₁ h₀'' h₁')
    (by simp [unrevUnitObj, mem1])

/-- Without the image's area, the environment may allocate over a block
of the units whose address the semantics has not revealed: the
allocation only constrains its placement (the object then goes to 32),
although the compiled program has the object there. -/
theorem env_alloc_over_unrevealed_any : ∃ m', Mem.EnvOps EnvSpec.any.imageArea unrevUnitObj [.alloc 16 8] m' := by
  refine ⟨_, .alloc (by decide) (fun _ _ h => h) rfl ⟨Nat.mod_one _, by decide, by decide, ?_, ?_⟩
    (keeps_unrev_alloc 8 32 16 (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide)) rfl) .nil⟩
  · intro b' blk' a' hne hb' ha'
    by_cases e0 : b' = 0
    · subst e0
      simp only [unrevUnitObj, mem1, Mem.alloc, Mem.update, Nat.zero_ne_one, ↓reduceIte,
        Option.some.injEq] at hb'; subst hb'; cases ha'
    · simp only [unrevUnitObj, mem1] at hne; simp [unrevUnitObj, mem1, Mem.alloc, Mem.update, e0, hne] at hb'
  · exact ⟨_, placement_unrev_alloc 8 32 16 (by decide) (by decide) (by decide) (by decide) (by decide)
      (.inr (by decide)), by simp [unrevUnitObj, mem1]⟩

/-- **An allocation over an unrevealed object of the units is a contract
violation** when the image's area covers it (`EnvSpec.imageArea`,
`Mem.EnvBadOps.allocBad`): it is not permitted, and it is `envBad`. -/
theorem env_alloc_over_unrevealed_bad :
    (¬ ∃ m', Mem.EnvOps (areaSpec.area log) unrevUnitObj [.alloc 16 8] m') ∧
      Mem.EnvBadOps (areaSpec.area log) unrevUnitObj [.alloc 16 8] := by
  refine ⟨fun ⟨m', h⟩ => ?_, .allocBad (.inr (.inl ⟨0, by decide, .inl (.inl (by decide))⟩))⟩
  cases h with
  | alloc _ hnA _ _ _ _ => exact hnA 0 (by decide) (.inl (.inl (by decide)))

/-- **An allocation over the stack is a contract violation** when the
image's area covers the stack, although the semantics knows no stack
(no block is there). -/
theorem env_alloc_over_stack_bad :
    (¬ ∃ m', Mem.EnvOps areaSpec.imageArea Mem.empty [.alloc 8000 512] m') ∧
      Mem.EnvBadOps areaSpec.imageArea Mem.empty [.alloc 8000 512] := by
  refine ⟨fun ⟨m', h⟩ => ?_, .allocBad (.inr (.inl ⟨0, by decide, .inr (by decide)⟩))⟩
  cases h with
  | alloc _ hnA _ _ _ _ => exact hnA 0 (by decide) (.inr (by decide))

/-- **An ordinary allocation is permitted**: outside the image's area,
the environment allocates as before, with the units' object still
unrevealed. -/
theorem env_alloc_outside_area_ok : ∃ m', Mem.EnvOps areaSpec.imageArea unrevUnitObj [.alloc 64 8] m' := by
  refine ⟨_, .alloc (by decide) (fun i hi h => ?_) rfl ⟨Nat.mod_one _, by decide, by decide, ?_, ?_⟩
    (keeps_unrev_alloc 8 16 64 (by decide) (by decide) (by decide) (by decide) (by decide) (.inl (by decide)) rfl) .nil⟩
  · simp only [areaSpec] at h; omega
  · intro b' blk' a' hne hb' ha'
    by_cases e0 : b' = 0
    · subst e0
      simp only [unrevUnitObj, mem1, Mem.alloc, Mem.update, Nat.zero_ne_one, ↓reduceIte,
        Option.some.injEq] at hb'; subst hb'; cases ha'
    · simp only [unrevUnitObj, mem1] at hne; simp [unrevUnitObj, mem1, Mem.alloc, Mem.update, e0, hne] at hb'
  · exact ⟨_, placement_unrev_alloc 8 16 64 (by decide) (by decide) (by decide) (by decide) (by decide)
      (.inl (by decide)), by simp [unrevUnitObj, mem1]⟩

/-- The step relation checks the area: the environment's response with
an allocation over the units' unrevealed object is a contract violation
(`EnvViolation`, so `Step.envBad` goes to `envWrong`). -/
theorem env_alloc_area_violation :
    EnvViolation L2 areaSpec log [.pending "f" [] [] intTy (.hole []) .discard .stop actA] unrevUnitObj
      (.extRet (some (.mk 32 0)) [.alloc 16 8]) :=
  ⟨rfl, .inl (env_alloc_over_unrevealed_bad log).2⟩

/-! ### The environment does not see the record of the external calls (lane A7)

`Mem.extCalls` is the semantics' bookkeeping of the definitions of the
external functions (`ExtDefAgrees`); the compiled IRs do not keep it. A
contract that reads it would tell C and `Lc` apart, so the contracts see
memory through the shared view (`Mem.sharedView`, #237), which has no
`extCalls`, and their arguments through `Mem.argView`, which reads none. -/

/-- The view forgets the bookkeeping: changing `extCalls` does not change
what any precondition sees. -/
theorem env_view_ignores_extCalls (c : Contract) (std : Std) (vs : List Val) (m : Mem)
    (d : String → Option (Nat × List ExtCall)) :
    c.pre std log (vs.map ({ m with extCalls := d } : Mem).argView) ({ m with extCalls := d } : Mem).sharedView ↔
      c.pre std log (vs.map m.argView) m.sharedView := by
  rw [Mem.argView_extCalls, Mem.sharedView_extCalls]

/-- ... in particular the record an external call makes
(`CallStep.external`, `Mem.recordExt`) is invisible to every later
contract, as to the call's own precondition. -/
theorem ext_pre_blind (m : Mem) (sym : String) (h : Nat) (c : ExtCall) :
    (m.recordExt sym h c).sharedView = m.sharedView ∧ (m.recordExt sym h c).argView = m.argView :=
  ⟨Mem.sharedView_extCalls m _, Mem.argView_extCalls m _⟩

/-- The memory after the call `f()` was recorded. -/
def boundMem : Mem := mF0

/-- Returning 0 from `main` after a call of `f` was recorded calls `exit`,
whose precondition decides as in the memory with no record
(`CStep.mainRet`): every contract's verdict is the same. -/
theorem main_ret_pre_blind (c : Contract) (std : Std) (v : Val) :
    c.pre std log [boundMem.argView v] boundMem.sharedView ↔ c.pre std log [Mem.empty.argView v] Mem.empty.sharedView := by
  rw [boundMem, mF0, Mem.recordExt, Mem.argView_extCalls, Mem.sharedView_extCalls]

end VerifiedCC.C.SemTestsR4
