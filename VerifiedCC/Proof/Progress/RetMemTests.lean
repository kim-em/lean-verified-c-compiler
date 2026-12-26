/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Main

/-!
# Tests: the progress invariant of a result returned in memory

The facts of the progress invariant (`Progress.SInvAt`) about an
activation whose result is returned in memory (Quake Q5 C1b-ii-b 2b), on
hand-made units: the slice refuses such units until PR 4 admits them.
The fixture is a definition `f` returning `struct t { long a, b, c; }`
(24 bytes, `retInMem`) by `{ struct t x; return x; }`, scoped and typed
(`unitT_scoped`, `unitT_typed`).

* **`f`'s unit has `UnitsAt.memRes`'s predicate** (`MemResOK`,
  `unitT_memRes`): its result is laid out, with a size and an alignment,
  no non-volatile view of it has a volatile member, and it satisfies
  `Slice.copyTyOk` (`unitT_copy`). **A unit with a
  definition whose result is returned in memory and has a volatile
  member is not `UnitsAt`, through `memRes` alone** (`unitV_not_memRes`,
  `not_unitsAt_vol`), so the hypothesis does work. **A laid-out,
  non-volatile result with a `long double` member fails `memRes`
  through `Slice.copyTyOk` alone** (`unitL_old`, `unitL_not_copy`,
  `unitL_not_memRes`). **A result with a `qboolean` member has it**
  (`unitQ_copy`, `unitQ_memRes`; docs/design/ENUMS.md, E4), **one with a
  `bool`-backed enumerated member does not** (`unitP_not_copy`,
  `unitP_not_memRes`).
* **The typed `return x;` takes `RetMemE`'s first form**
  (`retE_good`, `retE_shape`, `GoodSAt.retMem`), which unfolds to the
  second (`retE_unfold`), designates `x`'s object in the third
  (`retE_var`), and loads that object's 24 bytes into the fourth
  (`xLoad`, `xLoad_form`); 23 or 25 bytes are not of the fourth form
  (`val_form_23`, `val_form_25`).
* **From the result's bytes, a step is the return or undefined
  behaviour** (`val_step`, `retMem_step`); the return is a step
  (`val_retV`), and its value has the facts of the return clause
  (`val_retMemOK`), which 23 or 25 bytes do not (`not_retMemOK_23`,
  `not_retMemOK_25`). The loaded bytes of `x` return from the state the
  load leaves (`xLoad_retV`, `xLoad_retMemOK`).
-/

namespace VerifiedCC.Proof.Progress.RetMemTests


open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.Progress

/-! ### The fixture -/

def longTy : QualType := .mk (.int .long) {} none
def vLongTy : QualType := .mk (.int .long) { volatile := true } none
def mem (n : String) (t : QualType) (off : Nat) : Member := { name := some n, type := t, offset := off, align := 8 }

/-- `struct t { long a, b, c; }`: 24 bytes. -/
def tComp : Composite :=
  { tag := some "t", isUnion := false, members := #[mem "a" longTy 0, mem "b" longTy 8, mem "c" longTy 16],
    size := 24, align := 8, complete := true, hasFlexibleArray := false, packed := false }
/-- `struct v { volatile long a, b, c; }`: 24 bytes, every member volatile. -/
def vComp : Composite :=
  { tComp with tag := some "v", members := #[mem "a" vLongTy 0, mem "b" vLongTy 8, mem "c" vLongTy 16] }

def tTy : QualType := .mk (.composite 0) {} none
def xVar : LocalVar := { name := "x", type := tTy, align := 8, loc := default }
def xE : Ast.Expr := .mk (.var (.local "x")) tTy .lvalue default
/-- `x`, converted: the operand of `return x;`. -/
def retE : Ast.Expr := .mk (.conv .lvalue xE false false []) tTy .rvalue default
/-- `{ struct t x; return x; }`: the block binds `x`. -/
def fBody : FunctionBody := { params := #[], locals := #[xVar], body := .block #["x"] #[.ret (some retE)] }
def fTy : FunType := .mk tTy [] false true
def fF : FunctionDecl :=
  { name := "f", symbol := "f", type := fTy, linkage := .external, definition := .external, isInline := false,
    noreturn := false, body := some fBody, loc := default }

def unitOf (cs : Array Composite) : Program where
  target := "x86_64-linux"
  composites := cs
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[fF]

/-- `f` returning `struct t`. -/
def unitT : Program := unitOf #[tComp]
/-- `f` returning `struct v`, whose members are volatile. -/
def unitV : Program := unitOf #[vComp]

def linkOf (P : Program) : Linked := { target := Target.x86_64_linux, profile := fun _ => Profile.base, units := [P] }

theorem retInMem_t : retInMem Target.x86_64_linux #[tComp] #[] (.composite 0) = true := by decide
theorem retInMem_v : retInMem Target.x86_64_linux #[vComp] #[] (.composite 0) = true := by decide

/-- The fixture is scoped and typed, at either flag of the floats slice
and of volatile accesses: `UnitsAt`'s other facts are those of a real
unit. -/
theorem unitT_scoped : Scoped.check unitT = true := by decide +kernel
theorem unitT_typed {fl vo : Bool} : Typed.checkAt fl unitT false vo = true := by
  cases fl <;> cases vo <;> decide +kernel

/-! ### `UnitsAt.memRes` -/

theorem longTy_notVolIn {cs : Array Composite} : ¬ VolIn cs longTy := by
  intro h
  cases h with
  | here h => cases h
  | elem h => cases h
  | member h => cases h

/-- `struct t` is of the types a structure assignment of the slice
copies (`Slice.copyTyOk`). -/
theorem unitT_copy : Slice.copyTyOk unitT.composites unitT.enums (unitT.composites.size + 1) fF.type.ret.ty = true := by
  show Slice.copyTyOk #[tComp] #[] 2 (.composite 0) = true
  simp [Slice.copyTyOk, tComp, mem, longTy, Slice.maxCopySize]
  exact ⟨⟨rfl, rfl⟩, by simp [QualType.ty, Slice.copyTyOk]⟩

/-- `memRes` of `unitT`: `struct t` is laid out, 24 bytes aligned to 8,
its members are not volatile, and it satisfies `Slice.copyTyOk`
(`unitT_copy`). -/
theorem unitT_memRes : MemResOK Target.x86_64_linux unitT := by
  intro d hd b _ _
  simp only [unitT, unitOf, List.mem_singleton] at hd
  subst hd
  have hty : ∀ mb ∈ tComp.members, mb.type = longTy := by
    intro mb hmb
    simp only [tComp, mem, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hmb
    rcases hmb with rfl | rfl | rfl <;> rfl
  refine ⟨.comp (d := tComp) rfl (fun mb hmb _ _ => ?_) (fun mb hmb _ => ?_), by decide, by decide, ?_, unitT_copy⟩
  · rw [hty mb hmb]; decide
  · rw [hty mb hmb]; exact .leaf (fun _ h => by cases h) (fun _ _ h => by cases h)
  · intro q hq hv h
    cases h with
    | here h => rw [hv] at h; cases h
    | elem h => rw [hq] at h; cases h
    | @member _ c i mb h hm hvm _ =>
      rw [hq] at h; cases h
      have hmb : mb ∈ tComp.members := by
        simp only [memberOf, unitT, unitOf, fF, fTy, tTy] at hm
        exact Array.mem_of_getElem? hm
      rw [hty mb hmb] at hvm
      exact longTy_notVolIn hvm

/-- `memRes` fails of `unitV`: the non-volatile `struct v` has volatile
members. -/
theorem unitV_not_memRes : ¬ MemResOK Target.x86_64_linux unitV := fun h =>
  (h fF (List.mem_singleton_self _) fBody rfl retInMem_v).2.2.2.1 tTy rfl rfl
    (.member (i := 0) (mb := mem "a" vLongTy 0) rfl rfl (.here rfl) (.inl rfl))

/-- **A unit with a definition whose result is returned in memory and has
a volatile member is not `UnitsAt`**, by `memRes`: the rest of
`UnitsAt` is not used. -/
theorem not_unitsAt_vol {fl vo : Bool} : ¬ UnitsAt ⟨fl, vo, false, false, false⟩ (linkOf unitV) := fun hU =>
  unitV_not_memRes (hU.memRes unitV (List.mem_singleton_self _))

/-- `struct l { long double x; long y; }`: 32 bytes aligned to 16, laid
out, with no volatile part, but with a `long double` member, which
`Slice.copyTyOk` refuses. -/
def ldTy : QualType := .mk (.float .longDouble) {} none
def lComp : Composite :=
  { tag := some "l", isUnion := false,
    members := #[{ name := some "x", type := ldTy, offset := 0, align := 16 }, mem "y" longTy 16],
    size := 32, align := 16, complete := true, hasFlexibleArray := false, packed := false }
/-- `f` returning `struct l`. -/
def unitL : Program := unitOf #[lComp]

theorem retInMem_l : retInMem Target.x86_64_linux #[lComp] #[] (.composite 0) = true := by decide

theorem ldTy_notVolIn {cs : Array Composite} : ¬ VolIn cs ldTy := by
  intro h
  cases h with
  | here h => cases h
  | elem h => cases h
  | member h => cases h

/-- `struct l` has every conjunct of `MemResOK` but the last: it is laid
out, has a size and an alignment, and no non-volatile view of it has a
volatile member. -/
theorem unitL_old : LaidOut Target.x86_64_linux unitL.composites unitL.enums fF.type.ret.ty ∧
    (objSize Target.x86_64_linux unitL.composites unitL.enums fF.type.ret.ty).isSome ∧
    (objAlign Target.x86_64_linux unitL.composites unitL.enums fF.type.ret.ty).isSome ∧
    (∀ q : QualType, q.ty = fF.type.ret.ty → q.quals.volatile = false → ¬ VolIn unitL.composites q) := by
  have hty : ∀ mb ∈ lComp.members, mb.type = ldTy ∨ mb.type = longTy := by
    intro mb hmb
    simp only [lComp, mem, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hmb
    rcases hmb with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  refine ⟨.comp (d := lComp) rfl (fun mb hmb _ _ => ?_) (fun mb hmb _ => ?_), by decide, by decide, ?_⟩
  · rcases hty mb hmb with h | h <;> rw [h] <;> decide
  · rcases hty mb hmb with h | h <;> rw [h] <;> exact .leaf (fun _ h => by cases h) (fun _ _ h => by cases h)
  · intro q hq hv h
    cases h with
    | here h => rw [hv] at h; cases h
    | elem h => rw [hq] at h; cases h
    | @member _ c i mb h hm hvm _ =>
      rw [hq] at h; cases h
      have hmb : mb ∈ lComp.members := by
        simp only [memberOf, unitL, unitOf, fF, fTy, tTy] at hm
        exact Array.mem_of_getElem? hm
      rcases hty mb hmb with h | h <;> rw [h] at hvm
      · exact ldTy_notVolIn hvm
      · exact longTy_notVolIn hvm

/-- ... and fails the last: `Slice.copyTyOk` refuses the `long double`
member. -/
theorem unitL_not_copy : Slice.copyTyOk unitL.composites unitL.enums (unitL.composites.size + 1) fF.type.ret.ty = false := by
  show Slice.copyTyOk #[lComp] #[] 2 (.composite 0) = false
  simp [Slice.copyTyOk, lComp, mem, ldTy, longTy, Slice.maxCopySize, QualType.ty]

/-- **`memRes` fails of `unitL` through `copyTyOk` alone**: the other
conjuncts hold (`unitL_old`). -/
theorem unitL_not_memRes : ¬ MemResOK Target.x86_64_linux unitL := fun h => by
  have := (h fF (List.mem_singleton_self _) fBody rfl retInMem_l).2.2.2.2
  rw [unitL_not_copy] at this
  cases this

/-! ### A result with an enumerated member (docs/design/ENUMS.md, E4) -/

/-- `typedef enum { qfalse, qtrue } qboolean;`: GCC's compatible type
`unsigned int`. -/
def eQ : EnumInfo :=
  { tag := none, compatible := .uint, fixedUnderlying := false, enumerators := #[("qfalse", 0), ("qtrue", 1)],
    complete := true }
/-- `enum __attribute__((packed)) P { PA };`: `unsigned char`, one byte. -/
def eP : EnumInfo :=
  { tag := some "P", compatible := .bool, fixedUnderlying := true, enumerators := #[("PA", 0)], complete := true }

def qbTy : QualType := .mk (.enum 0) {} none
def pTy : QualType := .mk (.enum 1) {} none

/-- `struct q { long a, b; qboolean c; }`: 24 bytes (the `qboolean` at 16,
four bytes of padding after it). -/
def qComp : Composite :=
  { tag := some "q", isUnion := false,
    members := #[mem "a" longTy 0, mem "b" longTy 8, { name := some "c", type := qbTy, offset := 16, align := 4 }],
    size := 24, align := 8, complete := true, hasFlexibleArray := false, packed := false }
/-- `struct p { long a, b; enum P c; }`: the same with C23's `enum P :
bool`. -/
def pComp : Composite :=
  { qComp with tag := some "p", members := #[mem "a" longTy 0, mem "b" longTy 8,
      { name := some "c", type := pTy, offset := 16, align := 1 }] }

/-- `f` returning `struct q` (or `struct p`), with both enumerations. -/
def unitQ : Program := { unitOf #[qComp] with enums := #[eQ, eP] }
def unitP : Program := { unitOf #[pComp] with enums := #[eQ, eP] }

theorem retInMem_q : retInMem Target.x86_64_linux #[qComp] #[eQ, eP] (.composite 0) = true := by decide

/-- **`struct q`, with a `qboolean` member, is of `Slice.copyTyOk`**
(its `.enum` arm: `qboolean` has a kind of the slice, `unsigned int`). -/
theorem unitQ_copy : Slice.copyTyOk unitQ.composites unitQ.enums (unitQ.composites.size + 1) fF.type.ret.ty = true := by
  show Slice.copyTyOk #[qComp] #[eQ, eP] 2 (.composite 0) = true
  simp [Slice.copyTyOk, qComp, mem, longTy, qbTy, Slice.maxCopySize, QualType.ty]
  all_goals decide

/-- **`memRes` of `unitQ`**: `struct q` is laid out and has no volatile
part, both through the production lemmas from `unitQ_copy`
(`Frontend.copyTyOk_laidOut`, `copyTyOk_noVol`, their enumerated cases),
is 24 bytes aligned to 8, and is of `Slice.copyTyOk`. A predicate
fixture: no admitted program returns `struct q` until Quake PR 4a. -/
theorem unitQ_memRes : MemResOK Target.x86_64_linux unitQ := by
  intro d hd b _ _
  simp only [unitQ, unitOf, List.mem_singleton] at hd
  subst hd
  exact ⟨Frontend.copyTyOk_laidOut _ _ unitQ_copy, by decide, by decide,
    fun q hq hv h => Frontend.copyTyOk_noVol h hv (hq ▸ unitQ_copy), unitQ_copy⟩

/-- **`struct p`, whose enumerated member is `bool`-backed, is not**
(`enumSliceKind?` gives `enum P` no kind), so `memRes` fails of `unitP`. -/
theorem unitP_not_copy : Slice.copyTyOk unitP.composites unitP.enums (unitP.composites.size + 1) fF.type.ret.ty = false := by
  show Slice.copyTyOk #[pComp] #[eQ, eP] 2 (.composite 0) = false
  simp [Slice.copyTyOk, pComp, qComp, mem, longTy, pTy, Slice.maxCopySize, QualType.ty]
  all_goals decide

theorem unitP_not_memRes : ¬ MemResOK Target.x86_64_linux unitP := fun h => by
  have := (h fF (List.mem_singleton_self _) fBody rfl (by decide)).2.2.2.2
  rw [unitP_not_copy] at this
  cases this

/-! ### The forms of `return x;` -/

def aT : Act := Act.startIn 0 fF fBody (some (.blk 1 0 .whole))

/-- `return x;` is good in `f`'s activation, with `x` in scope. -/
theorem retE_good {fl vo : Bool} : GoodSAt ⟨fl, vo, false, false, false⟩ unitT aT ["x"] (.ret (some retE)) := by
  refine ⟨?_, by decide +kernel, by simp [Typed.blockVars], by simp [Typed.blockVars], ?_, by simp [Typed.gotoNames]⟩
  · cases fl <;> cases vo <;> decide +kernel
  · simp [stmtRefs, optRefs, retE, xE, exprRefs, nodeRefs]

/-- Its operand is the lvalue conversion of `x`, of the result type, not
volatile (`GoodSAt.retMem`): `RetMemE.src`. -/
theorem retE_shape {fl vo : Bool} : RetMemE (linkOf unitT) aT (.src retE) := by
  obtain ⟨x, xt, xc, xl, cf, fe, rp, t, tc, tl, he, hxt, hxv, -⟩ := (retE_good (fl := fl) (vo := vo)).retMem (cc := 0) rfl
  rw [he]
  exact .src hxt hxv

/-- The first form unfolds to the second (`Red.unfold`). -/
theorem retE_unfold {m : Mem} :
    RetMemE (linkOf unitT) aT (.op (.conv .lvalue xE false false []) tTy [.src xE]) :=
  retMemE_red (m := m) (m' := m) (retE_shape (fl := false) (vo := false)) ⟨0, rfl⟩ .here
    (.unfold (es := [xE]) rfl)

/-- With `x` bound to block 2, the second designates its object
(`Red.localVar`): the third form. -/
theorem retE_var {m : Mem} :
    RetMemE (linkOf unitT) (aT.bind "x" 2) (.op (.conv .lvalue xE false false []) tTy [.loc (.blk 2 0 .whole) []]) :=
  retMemE_red (a := aT.bind "x" 2) (m := m) (m' := m) (.var rfl rfl) ⟨0, rfl⟩ (.kid (i := 0) rfl .here)
    (.localVar (by simp [Act.bind]))

/-- `x`'s object, at block 2: 24 aligned bytes, byte `i` holding `i`. -/
def xBlk : Block :=
  { size := 24, align := 8, contents := fun i => .int (BitVec.ofNat 8 i), alive := true, addr := some 4096,
    exposed := false, born := 0, died := none, shared := false, kind := .object true, owner := .unit, ty := .unknown }
def mX : Mem :=
  { blocks := fun b => if b = 2 then some xBlk else none, next := 3, clock := 1, retMasks := [],
    vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false, handoffViews := [] }
def xBytes : List AByte := (List.range 24).map fun i => .int (BitVec.ofNat 8 i)

theorem xBlk_bytes : Mem.getBytes xBlk 0 24 = xBytes := by decide

/-- The third form loads `x`'s 24 bytes (`Red.loadAgg`), as they are in
the object. -/
theorem xLoad : Red ⟨linkOf unitT, aT.bind "x" 2⟩ (.op (.conv .lvalue xE false false []) tTy [.loc (.blk 2 0 .whole) []])
    mX (.val (.agg xBytes) (aggBits 2 0 24 ++ aggTouches false 2 0 24)) (mX.commit (.blk 2 0 .whole) true) := by
  rw [← xBlk_bytes]
  refine .loadAgg (X := ⟨linkOf unitT, aT.bind "x" 2⟩) (e := xE) (fp := []) (c := 0) (n := 24) (al := 8) rfl
    ((unitT_memRes fF (List.mem_singleton_self _) fBody rfl retInMem_t).2.2.2.1 tTy rfl rfl) rfl (by decide) (by decide)
    (.mk (.blk rfl rfl rfl (by decide) fun pl hc => ?_) rfl) fun _ _ => by simp [WriteClash]
  simp only [Mem.locOf, Ptr.loc, (hc.1.1 2 xBlk rfl).2.2.2 4096 rfl]

/-- The load takes the third form to the fourth, the value of `x`'s
bytes (`retMemE_red`). -/
theorem xLoad_form :
    RetMemE (linkOf unitT) (aT.bind "x" 2) (.val (.agg xBytes) (aggBits 2 0 24 ++ aggTouches false 2 0 24)) :=
  retMemE_red (retE_var (m := mX)) ⟨0, rfl⟩ .here xLoad

/-! ### The return of the bytes -/

def bs24 : List AByte := List.replicate 24 .undef

theorem val_form : RetMemE (linkOf unitT) aT (.val (.agg bs24) []) := .val (n := 24) (by decide) rfl

/-- 23 or 25 bytes are not the fourth form: the result is 24 bytes. -/
theorem val_form_23 : ¬ RetMemE (linkOf unitT) aT (.val (.agg (List.replicate 23 .undef)) []) := by
  intro h; cases h with | val hn hl => simp only [List.length_replicate] at hl; subst hl; cases hn
theorem val_form_25 : ¬ RetMemE (linkOf unitT) aT (.val (.agg (List.replicate 25 .undef)) []) := by
  intro h; cases h with | val hn hl => simp only [List.length_replicate] at hl; subst hl; cases hn

/-- From the result's bytes, the only step is the return, of those bytes
(`Step.retV`), or undefined behaviour. -/
theorem val_step {E : EnvSpec} {log : List Event} {k : Cont} {m : Mem} {l : Option Event} {s' : State}
    (h : Step (linkOf unitT) E log (.expr (.val (.agg bs24) []) .ret k aT [] m) l s') :
    s' = .wrong ∨ s' = .ret (.agg bs24) k aT [] m := by
  rcases retMem_step val_form h with rfl | ⟨r, r', e', m', hp, hred, -⟩ | ⟨v, fp, he, rfl⟩
  · exact .inl rfl
  · obtain ⟨rfl, -⟩ := plug_val_inv (val_form.ok.plugRed hp)
    cases hred
  · cases he; exact .inr rfl

/-- The return is a step (`Step.retV`). -/
theorem val_retV {E : EnvSpec} {log : List Event} {k : Cont} {m : Mem} :
    Step (linkOf unitT) E log (.expr (.val (.agg bs24) []) .ret k aT [] m) none (.ret (.agg bs24) k aT [] m) :=
  .retV fun h => nomatch h

/-- The returned bytes have the facts of the return clause (`RetMemOK`):
24 of them, for a result laid out with size 24 and alignment 8. -/
theorem val_retMemOK : RetMemOK (linkOf unitT) aT (.agg bs24) :=
  ⟨retInMem_t, (unitT_memRes fF (List.mem_singleton_self _) fBody rfl retInMem_t).1, 24, 8, by decide, by decide,
    .inr ⟨_, rfl, rfl⟩⟩

theorem not_retMemOK_23 : ¬ RetMemOK (linkOf unitT) aT (.agg (List.replicate 23 .undef)) := by
  rintro ⟨-, -, n, al, hn, -, hv | ⟨bs, hbs, hl⟩⟩
  · cases hv
  · cases hbs; simp only [List.length_replicate] at hl; subst hl; cases hn
theorem not_retMemOK_25 : ¬ RetMemOK (linkOf unitT) aT (.agg (List.replicate 25 .undef)) := by
  rintro ⟨-, -, n, al, hn, -, hv | ⟨bs, hbs, hl⟩⟩
  · cases hv
  · cases hbs; simp only [List.length_replicate] at hl; subst hl; cases hn

/-- The bytes `xLoad` reads return, from the activation binding `x` and
the memory the load leaves (`Step.retV`). -/
theorem xLoad_retV {E : EnvSpec} {log : List Event} {k : Cont} :
    Step (linkOf unitT) E log
      (.expr (.val (.agg xBytes) (aggBits 2 0 24 ++ aggTouches false 2 0 24)) .ret k (aT.bind "x" 2) []
        (mX.commit (.blk 2 0 .whole) true)) none
      (.ret (.agg xBytes) k (aT.bind "x" 2) [] (mX.commit (.blk 2 0 .whole) true)) :=
  .retV fun h => nomatch h

/-- They have the facts of the return clause. -/
theorem xLoad_retMemOK : RetMemOK (linkOf unitT) (aT.bind "x" 2) (.agg xBytes) :=
  ⟨retInMem_t, (unitT_memRes fF (List.mem_singleton_self _) fBody rfl retInMem_t).1, 24, 8, by decide, by decide,
    .inr ⟨_, rfl, by decide⟩⟩

/-! ### A call returned in memory at statement position (`Typed`'s `mem`) -/

/-- `f`, decayed to a pointer: the callee of `f()`. -/
def fCallee : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global "f" none)) (.mk (.function fTy) {} none) .lvalue default) false false [])
    (.mk (.pointer (.mk (.function fTy) {} none)) {} none) .rvalue default
/-- `f();`, whose result `struct t` is returned in memory. -/
def fCall : Ast.Expr := .mk (.call fCallee #[] fTy false) tTy .rvalue default
/-- `void g(void) { f(); }`. -/
def gBody : FunctionBody := { params := #[], locals := #[], body := .block #[] #[.expr fCall] }
def gTy : FunType := .mk (.mk .void {} none) [] false true
def gF : FunctionDecl :=
  { name := "g", symbol := "g", type := gTy, linkage := .external, definition := .external, isInline := false,
    noreturn := false, body := some gBody, loc := default }
/-- `unitT` with `g`. -/
def unitM : Program := { unitT with functions := #[fF, gF] }

/-- **A unit with a call returned in memory at statement position is not
`Frontend.Typed`**, whose `mem` is `false`, and is typed at
`mem := true` (`Typed.memStmt`): the flag is what admits it. -/
theorem unitM_mem : ¬ Frontend.Typed unitM ∧ Typed.checkAt true unitM false true false false true = true := by
  refine ⟨fun h => ?_, by decide +kernel⟩
  have : Typed.check unitM = false := by decide +kernel
  exact absurd h (by simp [Frontend.Typed, this])

end VerifiedCC.Proof.Progress.RetMemTests
