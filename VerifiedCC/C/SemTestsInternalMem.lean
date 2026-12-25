/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsRetMemRefused

/-!
# Tests: an internal call whose result is returned in memory (Quake Q5 C2-int)

`SemTestsRetMem`'s definition `s` returns `struct t` (24 bytes) in memory
(`retInMem_t`). Called from within the units (`CallStep.internalMem`), the
call allocates the result object itself, a fresh block with no declared
type, makes it the callee's result object (`Act.resDest`), records it
as a temporary of the caller's full expression (`ExprCont.addTmp`) and
in the caller's base (`Cont.addBase`); docs/C-SEMANTICS.md, c17-1544-1.

* **The call** (`call_mem`): from `mGood` (blocks 0 and 1), the call of
  `s` allocates block 2, of 24 bytes aligned to 8, `.untyped`, alive, and
  enters `s` with block 2 as its result object; the caller's frame keeps
  `.tmps [2] c` and the base `[2]`.
* **The return with a value** (`ret_mem_stores`): the callee's return
  stores the 24 bytes into block 2 (`Step.retInternalMem`) and the
  caller receives them; the object stays alive until the full
  expression ends.
* **The return with no value** (`ret_mem_missing`): the body `return;`
  (a Lean body) gives the caller the missing value, storing nothing
  (`Step.retInternalMemMissing`).
* **The end of the full expression** (`tmps_end`): `Step.tmpsEnd` frees
  block 2 and drops it from the caller's base, restoring the
  continuation the call started from (`base_roundtrip`).
* **The whole call** (`call_ret_end`): call, `return;`, return, end of
  the full expression, in four steps, with block 2 dead at the end and
  the missing value ready to be discarded.
* **The temporary is in the caller's scopes** (`addBase_scopes`): under
  a continuation of a loop, a block and a sequence, `Cont.addBase` puts
  it among the scopes a normal return frees (`Cont.scopes`), which is
  what leaves it to the caller's return when a jump abandons the full
  expression. (No jump is taken here.)
* **The internal return exposes nothing** (`ret_mem_no_expose`): the
  returned bytes hold a pointer to an object with no address that is
  not exposed, and after the return it still has none and is still not
  exposed (a return to the environment would expose it).
* **A fragment that cannot be exposed does not stop the internal
  return** (`retPast_internal`): bytes holding a fragment of a pointer
  past its live block's end, which make the return to the environment
  undefined (`SemTestsRetMemRefused.retPast_wrong`), are stored and
  returned to the caller, and that return never refuses.
* **The dispatch is by the result type** (`ret_mem_only`): every step of
  that return that resumes the caller resumes it with the bytes, from a
  memory whose result object holds them; every other is undefined;
  never `Step.retInternal`.
-/

namespace VerifiedCC.C.SemTestsInternalMem

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTestsRetMem
open VerifiedCC.C.SemTestsRetMemRefused (bs24 padStore_bs24 objSize_t objAlign_t bsPast padStore_bsPast
  store_bsPast resDest_aS mB)

variable (E : EnvSpec) (log : List Event)

/-! ### The fixture -/

/-- The caller: an activation of unit 0 (its function is immaterial). -/
def aC : Act := Act.start 0 sF sBody

/-- `s()`. -/
def sCall : ExprNode := .call (.mk (.var (.global "s")) (.mk (.pointer (.mk (.function sTy) {} none)) {} none) .rvalue default)
  #[] sTy false

/-- The call with its callee evaluated to `s`'s block. -/
def callE : RExpr := .op sCall tTy [.val (.ptr (.blk 0 0 .whole)) []]

/-- `mGood` after the call's allocation of the result object. -/
def m₀ : Mem := (mGood.alloc 24 8 .untyped (.object true) .unit false).1

/-- The callee's activation: `s`, with block 2 as its result object. -/
def aT : Act := Act.startIn 0 sF sBody (some (.blk 2 0 .whole))

/-- The result object, as allocated. -/
def tmpBlk : Block :=
  { size := 24, align := 8, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 1,
    died := none, kind := .object true, owner := .unit, ty := .untyped, eff := fun _ => none, regLike := false }

theorem m₀_blocks2 : m₀.blocks 2 = some tmpBlk := rfl
theorem m₀_next : m₀.next = 3 := rfl

/-- The placement of `m₀`: `s` at 64, the environment's object at 4096,
the result object at 8192. -/
def pl₀ (b : BlockId) : Nat := if b = 0 then 64 else if b = 1 then 4096 else 8192

/-- **The result object has a consistent placement** (the premise of
`CallStep.internalMem`). -/
theorem m₀_consistent : Mem.Consistent m₀ pl₀ := by
  have key : ∀ x blk, m₀.blocks x = some blk →
      (x = 0 ∧ blk = sBlk) ∨ (x = 1 ∧ blk = bufBlk) ∨ (x = 2 ∧ blk = tmpBlk) := by
    intro x blk hx
    simp only [m₀, Mem.alloc, Mem.update, mGood, mem] at hx
    by_cases h2 : x = 2
    · subst h2; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx; exact .inr (.inr ⟨rfl, rfl⟩)
    · by_cases h0 : x = 0
      · subst h0; simp only [show (0 : Nat) ≠ 2 by decide, ↓reduceIte, Option.some.injEq] at hx; subst hx
        exact .inl ⟨rfl, rfl⟩
      · by_cases h1 : x = 1
        · subst h1; simp only [show (1 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 0 by decide, ↓reduceIte,
            Option.some.injEq] at hx; subst hx; exact .inr (.inl ⟨rfl, rfl⟩)
        · simp [h2, h0, h1] at hx
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, by simp [m₀, Mem.alloc, Mem.update, mGood, mem]⟩
  · rcases key b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Block.placed_of_le (by decide) (by decide) (by decide) (fun a h => by cases h; rfl)
    · exact Block.placed_of_le (by decide) (by decide) (by decide) (fun a h => by cases h; rfl)
    · exact Block.placed_of_le (by decide) (by decide) (by simp [pl₀, tmpBlk, Mem.addrBound]) (fun _ h => nomatch h)
  · rcases key b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases key b' blk' hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact absurd rfl hne | (simp [pl₀, sBlk, bufBlk, tmpBlk])

theorem ls_compat {t₁ t₂ : CType} (h : tyCompatIn SemTestsStructAbi.r00 (LS.enumRel 0 0) t₁ t₂ = true) :
    LS.CompatTy 0 0 t₁ t₂ :=
  ⟨SemTestsStructAbi.r00, fun a b hr => by
    simp [SemTestsStructAbi.r00] at hr; obtain ⟨rfl, rfl⟩ := hr
    exact ⟨tComp, tComp, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, by show _ ∧ _; decide⟩⟩,
   fun _ a b hr => by simp [SemTestsStructAbi.r00] at hr; omega, h⟩

/-! ### The call -/

/-- **The call of `s` from within the units allocates its result
object** (`CallStep.internalMem`): block 2, the next, of the result's
size and alignment, with no declared type; `s` starts with it as its
result object, and the caller's frame records it as a temporary of the
full expression and in its base. -/
theorem call_mem (c : ExprCont) (k : Cont) (stk : List Frame) :
    Step LS E log (.expr callE c k aC stk mGood) none
      (.stmt sBody.body (.endBlock [] .stop) aT (.internal (.hole []) (c.addTmp 2) (k.addBase 2) aC :: stk) m₀) :=
  .call (VerifiedCC.C.SemTestsR1.noExprConflict_vals _ _ _ (by simp))
    (.internalMem (p := .blk 0 0 .whole) (b := 0) (u := 0) (sym := "s") (bt := 2) (m₀ := m₀) .here rfl
      (VerifiedCC.C.SemTestsR1.noConflict_empty [[]] (by simp)) rfl rfl rfl rfl rfl rfl
      (ls_compat (by decide)) .nil (by simp) rfl retInMem_t rfl rfl rfl ⟨pl₀, m₀_consistent⟩ .nil) rfl

/-- The callee's result object is the fresh block. -/
theorem aT_resDest : aT.resDest = some (.blk 2 0 .whole) := rfl

/-- For a full expression with no temporaries yet, the call's frame
holds exactly the one. -/
theorem addTmp_first : ExprCont.addTmp 2 .ret = .tmps [2] .ret := rfl

/-- A second call returned in memory in the same full expression adds
its object after the first. -/
theorem addTmp_second (c : ExprCont) : (ExprCont.tmps [2] c).addTmp 3 = .tmps [2, 3] c := rfl

/-! ### The returns -/

/-- **The return with a value stores it into the result object**
(`Step.retInternalMem`): block 2 holds the 24 bytes, still alive, and
the caller receives them, its temporaries kept until the full
expression ends. -/
theorem ret_mem_stores (c : ExprCont) (k : Cont) (stk : List Frame) :
    ∃ m₂, Step LS E log (.ret (.agg bs24) (.endBlock [] .stop) aT (.internal (.hole []) (.tmps [2] c) k aC :: stk) m₀) none
        (.expr (.val (.agg bs24) []) (.tmps [2] c) k aC stk m₂) ∧
      (m₂.blocks 2).map (fun blk => (blk.alive, Mem.getBytes blk 0 24)) = some (true, bs24) := by
  refine ⟨_, .retInternalMem (p := .blk 2 0 .whole) (b := 2) (off := 0) retInMem_t rfl rfl rfl rfl padStore_bs24
    (.mk (.blk m₀_blocks2 rfl rfl (by decide)
      (SemTestsVarargs.aligned_of m₀_blocks2 (by decide) (by decide))) m₀_blocks2
      (Block.writableBytes_of_constFree rfl rfl 0 24) rfl)
    .here, ?_⟩
  decide

/-- **The return with no value stores nothing**
(`Step.retInternalMemMissing`): the caller receives the missing value. -/
theorem ret_mem_missing (c : ExprCont) (k : Cont) (stk : List Frame) :
    Step LS E log (.ret .void (.endBlock [] .stop) aT (.internal (.hole []) (.tmps [2] c) k aC :: stk) m₀) none
      (.expr (.val .void []) (.tmps [2] c) k aC stk m₀) :=
  .retInternalMemMissing (p := .blk 2 0 .whole) retInMem_t rfl .here

/-- `struct t` has no padding, so the store's bytes are the value's. -/
theorem padStore_eq {bs bs' : List AByte}
    (h : PadStore LS.target (LS.comps aT.unit) (LS.enums aT.unit) aT.fn.type.ret.ty bs bs') : bs' = bs := by
  obtain ⟨_, hlen, h⟩ := h
  apply List.ext_getElem?
  intro i
  cases h1 : bs[i]? with
  | none =>
    rw [List.getElem?_eq_none_iff] at h1 ⊢; omega
  | some b =>
    cases h2 : bs'[i]? with
    | none => rw [List.getElem?_eq_none_iff] at h2; have := (List.getElem?_eq_some_iff.mp h1).1; omega
    | some b' =>
      rcases h i b b' h1 h2 with ⟨rfl, -⟩ | ⟨hp, -⟩
      · rfl
      · exact absurd hp (SemTestsRetMemRefused.t_nopad i)

/-- **The dispatch is by the result type**: every step of `s`'s return
of the 24 bytes into a caller of the units that resumes the caller
resumes it with those bytes, from a memory whose block 2, the result
object, holds them (`Step.retInternalMem`: the store); every other step
is undefined (the return exposes nothing, so nothing refuses it). Never `Step.retInternal`, which would hand the
value over without storing it. -/
theorem ret_mem_only {c : ExprCont} {k : Cont} {stk : List Frame} {l : Option Event} {s : State}
    (hs : Step LS E log (.ret (.agg bs24) (.endBlock [] .stop) aT (.internal (.hole []) (.tmps [2] c) k aC :: stk) m₀) l s) :
    l = none ∧ (s = .wrong ∨ ∃ m₂, s = .expr (.val (.agg bs24) []) (.tmps [2] c) k aC stk m₂ ∧
      (m₂.blocks 2).map (fun blk => Mem.getBytes blk 0 24) = some bs24) := by
  cases hs with
  | retInternal h => exact absurd h (by decide)
  | retIndetUB | retNoreturnUB => exact ⟨rfl, .inl rfl⟩
  | retInternalMem _ hd hv hn _ hpad hst hp =>
    cases hv
    obtain rfl := padStore_eq hpad
    cases hp
    cases hd
    cases hn
    cases hst with
    | mk hr hb _ _ =>
      change Mem.Resolve m₀ (.blk 2 0 .whole) _ _ _ _ at hr
      cases hr with
      | blk hb' =>
        rw [m₀_blocks2] at hb'; cases hb'
        rw [m₀_blocks2] at hb; cases hb
        exact ⟨rfl, .inr ⟨_, rfl, by decide⟩⟩
  | retOut hne | retOutUB hne | retOutShareUB hne | retOutMem hne | retOutMemShareUB hne
    | retOutMemGone hne | retOutRefused hne | retOutMemRefused hne => exact absurd rfl (hne _ _ _ _ _)

/-! ### The end of the full expression -/

/-- **The end of the full expression frees the temporaries**
(`Step.tmpsEnd`) and drops them from the base. -/
theorem tmps_end (v : Val) (fp : Footprint) (c : ExprCont) (k : Cont) (stk : List Frame) (m : Mem) :
    Step LS E log (.expr (.val v fp) (.tmps [2] c) k aC stk m) none
      (.expr (.val v fp) c (k.dropBase [2]) aC stk (m.freeAll [2])) :=
  .tmpsEnd rfl

/-- Dropping the base restores the continuation the call started from. -/
theorem base_roundtrip (rest : List Stmt) :
    ((Cont.seq rest (.endBlock [] .stop)).addBase 2).dropBase [2] = .seq rest (.endBlock [] .stop) := rfl

/-- After the end of the full expression, block 2 is dead. -/
theorem freed_dead : ((m₀.freeAll [2]).blocks 2).map (·.alive) = some false := rfl

/-- **The whole call**: `s();` as an expression statement, through the
call, `s`'s `return;`, the return and the end of the full expression, to
the missing value ready to be discarded, with block 2 dead and the caller's
continuation as before the call. -/
theorem call_ret_end (stk : List Frame) :
    let k := Cont.endBlock [] .stop
    let F := Frame.internal (.hole []) (.tmps [2] .discard) (.endBlock [2] .stop) aC
    Step LS E log (.expr callE .discard k aC stk mGood) none (.stmt sBody.body k aT (F :: stk) m₀) ∧
    Step LS E log (.stmt sBody.body k aT (F :: stk) m₀) none (.ret .void k aT (F :: stk) m₀) ∧
    Step LS E log (.ret .void k aT (F :: stk) m₀) none
      (.expr (.val .void []) (.tmps [2] .discard) (.endBlock [2] .stop) aC stk m₀) ∧
    Step LS E log (.expr (.val .void []) (.tmps [2] .discard) (.endBlock [2] .stop) aC stk m₀) none
      (.expr (.val .void []) .discard k aC stk (m₀.freeAll [2])) ∧
    ((m₀.freeAll [2]).blocks 2).map (·.alive) = some false :=
  ⟨call_mem E log .discard _ stk, .retNone, ret_mem_missing E log .discard _ stk, tmps_end E log _ _ _ _ stk _, rfl⟩

/-! ### A jump abandoning the full expression -/

/-- **The temporary is among the caller's scopes**: recorded in the
base (`Cont.addBase`), it is among the scopes a normal return frees
(`Cont.scopes`), here below a loop, a block and a sequence. A jump that
abandons the full expression keeps the base (`Cont.breakOut`,
`Cont.continueAt`, `keptPart`), so the return frees the object then.
No jump is taken here. -/
theorem addBase_scopes (rest : List Stmt) (c : Ast.Expr) (body : Stmt) :
    2 ∈ ((Cont.loopWhile c body (.endBlock [5] (.seq rest (.endBlock [] .stop)))).addBase 2).scopes := by
  simp [Cont.addBase, Cont.scopes]

/-! ### No exposure at the internal return -/

/-- 24 bytes holding a whole pointer to block 2, the result object
itself, which has no address and is not exposed (`tmpBlk`), then 16
zero bytes. -/
def bsSelf : List AByte := (List.range 8).map (fun i => .frag (.blk 2 0 .whole) i) ++ List.replicate 16 (.int 0)

theorem padStore_bsSelf :
    PadStore LS.target (LS.comps aT.unit) (LS.enums aT.unit) aT.fn.type.ret.ty bsSelf bsSelf :=
  ⟨SemTestsStructAbi.laidOut_flat rfl rfl, rfl, fun i _ _ h1 h2 =>
    .inl ⟨by rw [h1] at h2; exact (Option.some.inj h2).symm, fun hp => absurd hp (SemTestsRetMemRefused.t_nopad i)⟩⟩

/-- **The internal return exposes nothing** (the model's
`Step.retInternalMem`, for the return of the value, C17 6.8.6.4p3;
docs/C-SEMANTICS.md, c17-1544-3): returning bytes that
hold a pointer to an object that has no address and is not exposed, the
caller resumes with the bytes, and the object still has no address and
is not exposed; every step of that return either does so or is
undefined. A return of those bytes to the environment would expose the
object (`Step.retOutMem`'s `Mem.ExposeFrags`, through `Mem.PtrToInt`,
which gives it an address); `IR/Lc/SemTestsRetExpose.lean` checks the
compiled return's side, where only the return to the environment
exposes (`Cfg.RetExpose`). -/
theorem ret_mem_no_expose {c : ExprCont} {k : Cont} {stk : List Frame} :
    (∃ m₂, Step LS E log (.ret (.agg bsSelf) (.endBlock [] .stop) aT (.internal (.hole []) (.tmps [2] c) k aC :: stk) m₀) none
        (.expr (.val (.agg bsSelf) []) (.tmps [2] c) k aC stk m₂)) ∧
    ∀ {l : Option Event} {s : State},
      Step LS E log (.ret (.agg bsSelf) (.endBlock [] .stop) aT (.internal (.hole []) (.tmps [2] c) k aC :: stk) m₀) l s →
      l = none ∧ (s = .wrong ∨ ∃ m₂, s = .expr (.val (.agg bsSelf) []) (.tmps [2] c) k aC stk m₂ ∧
        (m₂.blocks 2).map (fun blk => (blk.exposed, blk.addr)) = some (false, none)) := by
  refine ⟨⟨_, .retInternalMem (p := .blk 2 0 .whole) (b := 2) (off := 0) retInMem_t rfl rfl rfl rfl padStore_bsSelf
    (.mk (.blk m₀_blocks2 rfl rfl (by decide)
      (SemTestsVarargs.aligned_of m₀_blocks2 (by decide) (by decide))) m₀_blocks2
      (Block.writableBytes_of_constFree rfl rfl 0 24) rfl) .here⟩, fun hs => ?_⟩
  cases hs with
  | retInternal h => exact absurd h (by decide)
  | retIndetUB | retNoreturnUB => exact ⟨rfl, .inl rfl⟩
  | retInternalMem _ hd hv hn _ hpad hst hp =>
    cases hv
    obtain rfl := SemTestsStructAbi.padStore_noPad_eq SemTestsRetMemRefused.t_nopad hpad
    cases hp
    cases hd
    cases hn
    cases hst with
    | mk hr hb _ _ =>
      change Mem.Resolve m₀ (.blk 2 0 .whole) _ _ _ _ at hr
      cases hr with
      | blk hb' =>
        rw [m₀_blocks2] at hb'; cases hb'
        rw [m₀_blocks2] at hb; cases hb
        exact ⟨rfl, .inr ⟨_, rfl, by decide⟩⟩
  | retOut hne | retOutUB hne | retOutShareUB hne | retOutMem hne | retOutMemShareUB hne
    | retOutMemGone hne | retOutRefused hne | retOutMemRefused hne => exact absurd rfl (hne _ _ _ _ _)

/-! ### A fragment that cannot be exposed -/

/-- **A return whose bytes hold a fragment of a pointer past the end of
a live block resumes the caller** (`Step.retInternalMem`), where the
return to the environment of the same bytes is undefined
(`SemTestsRetMemRefused.retPast_wrong`, `Step.retOutMemShareUB`): the
internal return does not try to expose the fragment. It never refuses
(no rule of a return into a caller of the units does). `aS`'s result
object is block 1 of `mB`. -/
theorem retPast_internal (k : Cont) (c : ExprCont) (k' : Cont) (stk : List Frame) :
    (∃ e' m', Step LS E log (.ret (.agg bsPast) k aS (.internal (.hole []) c k' aC :: stk) mB) none
      (.expr e' c k' aC stk m')) ∧
    ∀ {l : Option Event}, ¬ Step LS E log (.ret (.agg bsPast) k aS (.internal (.hole []) c k' aC :: stk) mB) l .refused := by
  refine ⟨⟨_, _, .retInternalMem retInMem_t resDest_aS rfl objSize_t objAlign_t padStore_bsPast (store_bsPast rfl)
    .here⟩, fun h => ?_⟩
  cases h with
  | retOutRefused hne | retOutMemRefused hne => exact absurd rfl (hne _ _ _ _ _)

/-! ### An unplaceable result object -/

/-- `mGood` with a recorded comparison no placement satisfies: a location
unequal to itself. -/
def mU : Mem := { mGood with constraints := [⟨.blk 0 0, .blk 0 0, false⟩] }

/-- No memory after an allocation in `mU` has a consistent placement. -/
theorem mU_alloc_inconsistent {n al : Nat} {dt : DeclTy} {kd : BlockKind} {o : Owner} {r : Bool} :
    ¬ ∃ pl, Mem.Consistent (mU.alloc n al dt kd o r).1 pl := by
  rintro ⟨pl, -, -, h⟩
  simpa [mU, Mem.alloc, Mem.update] using h _ (List.mem_singleton_self _)

/-- **The call of `s` does not allocate a result object it cannot
place** (`CallStep.internalMem`'s placement premise): from `mU`, no call
step enters `s` with block 2 as its result object; the call is then
undefined (`Step.callUB`), as every other allocation's resource limit. -/
theorem call_mem_unplaced (st : Stmt) (k' : Cont) (a' : Act) (e' : RExpr) (k'' : Cont) (m' : Mem) :
    ¬ CallStep LS E log callE .discard (.endBlock [] .stop) aC [] mU none
      (.stmt st k' a' [.internal e' (.tmps [2] .discard) k'' aC] m') := by
  intro h
  cases h with
  | internalMem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ halloc hc
  | internalMemVol _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ halloc hc =>
    rw [← (Prod.mk.inj halloc).1] at hc
    exact mU_alloc_inconsistent hc

end VerifiedCC.C.SemTestsInternalMem
