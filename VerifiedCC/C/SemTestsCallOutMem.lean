/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsRetMem

/-!
# Tests: a call out whose result is returned in memory (Quake Q5 PR C1a-ii)

A call to the environment whose result is a structure of more than 16
bytes, on x86-64 (`retInMem`), passes the address of a temporary of the
caller's as the first argument (`CallStep.externalMem`); the pending
frame's activation keeps it (`Act.outDest`); the response gives the
address back in INTEGER bits (`RetShape`), and `Step.extRet` reads the
result from the temporary, frees it, and resumes with no temporary
(`ExtRetVal`). The fixture is `SemTestsRetMem`'s: `struct t { long a,
b, c; }`, 24 bytes, entry 0 of unit 0's table.

* **Such a call is covered** (`sig_outbound_mem`), and only out, on
  x86-64, for a result over 16 bytes (`not_sig_inbound_mem`,
  `not_sig_outbound_16`, `not_sig_outbound_aarch64`), with a prototype
  and scalar parameters (`not_sig_outbound_mem_knr`,
  `not_sig_outbound_mem_aggParam`).
* **Such a call is always the memory path** (`call_out_mem`): never
  `CallStep.external`.
* **The response is INTEGER bits** (`retShape_mem`, `not_retShape_agg`).
* **The result is read from the temporary, which is freed**
  (`extRetVal_reads`, `extRetVal_frees`).
* **A well-formed memory return is no environment violation, and
  `EnvRespOK` admits it** (`mem_ret_no_violation`, `mem_ret_respOK`).
* **The resumed activation has no temporary** (`extRet_outDest`), so a
  second call out from it with a result in registers starts from none
  and reads its result as before (`second_call_out_none`,
  `second_extRetVal_reg`).
* **A return from a `_Noreturn` such function is undefined**
  (`noreturn_mem_ret_ub`, `Step.extRetNoreturnUB` reads as `ExtRetVal`),
  and the structure's bytes are no such return (`noreturn_mem_agg_not_ub`).
* **The environment cannot free the temporary** (`temp_owner_unit`,
  `env_free_refused`): `Mem.EnvOps.free` frees only blocks the
  environment allocated (`Owner.envHeap`).
-/

namespace VerifiedCC.C.SemTestsCallOutMem

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C.SemTestsRetMem

variable (log : List Event)

/-- The temporary, at 4096: 24 bytes, aligned to 8, the unit's. -/
def tmpBlk : Block :=
  { size := 24, align := 8, contents := fun _ => .undef, alive := true, addr := some 4096, exposed := true, born := 0,
    died := none, shared := true, kind := .object true, owner := .unit, volatile := [], ty := .unknown }

/-- `s` and the temporary. -/
def mT : Mem := mem fun b => if b = 0 then some sBlk else if b = 1 then some tmpBlk else none

/-- An activation of unit 0 with the temporary pending. -/
def aT : Act := { Act.startIn 0 sF sBody none with outDest := some (.blk 1 0) }

/-! ### Coverage -/

def pTy : QualType := .mk (.composite 1) {} none

/-- **A call out to `struct t f(void)` is covered** (`SigCovered
.outbound`, through `retInMem`); a call in through the same type is not
(`DefCovered` is the gate for those), nor is a call out with a 16-byte
result, nor one on AArch64. -/
theorem sig_outbound_mem : SigCovered .outbound Target.x86_64_linux comps #[] sTy = true := by decide
theorem not_sig_inbound_mem : SigCovered .inbound Target.x86_64_linux comps #[] sTy = false := by decide
theorem not_sig_outbound_16 :
    SigCovered .outbound Target.x86_64_linux comps #[] (.mk pTy [] false true) = false := by decide
theorem not_sig_outbound_aarch64 : SigCovered .outbound Target.aarch64_linux comps #[] sTy = false := by decide
theorem not_sig_outbound_mem_knr :
    SigCovered .outbound Target.x86_64_linux comps #[] (.mk tTy [] false false) = false := by decide
theorem not_sig_outbound_mem_aggParam :
    SigCovered .outbound Target.x86_64_linux comps #[] (.mk tTy [tTy] false true) = false := by decide

/-! ### The call -/

/-- **A call out from unit 0 whose result is `struct t` is the memory
path**: the pending frame's activation has a temporary, and the first
argument is its address. -/
theorem call_out_mem {E : EnvSpec} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}
    {l : Option Event} {sym : String} {abis : List AbiVal} {hist : List Event} {rt : QualType} {e' : RExpr}
    {c' : ExprCont} {k' : Cont} {a' : Act} {stk' : List Frame} {m' : Mem} (ha : a.unit = 0) (hrt : rt.ty = .composite 0)
    (hs : CallStep LS E log e c k a stk m l (.wait (.pending sym abis hist rt e' c' k' a' :: stk') m')) :
    ∃ bt r₀ rest, a'.outDest = some (.blk bt 0) ∧ abis = r₀ :: rest := by
  cases hs with
  | external _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr =>
    rw [ha, hrt] at hr; exact absurd hr (by decide)
  | externalMem => exact ⟨_, _, _, rfl, rfl⟩

/-! ### The response -/

/-- **The response for a pending `struct t` result is INTEGER 64 bits**,
the temporary's address. -/
theorem retShape_mem (f : String) (args : List AbiVal) (e : RExpr) (c : ExprCont) (k : Cont) (stk : List Frame)
    (w : BitVec 64) : RetShape LS (.pending f args [] tTy e c k aT :: stk) (some (.mk 64 w)) := by
  simp only [RetShape]
  split
  · rfl
  · exact absurd rfl ‹_›

/-- **Not the structure's bytes.** -/
theorem not_retShape_agg (f : String) (args : List AbiVal) (e : RExpr) (c : ExprCont) (k : Cont) (stk : List Frame)
    (bs : List (BitVec 8)) : ¬ RetShape LS (.pending f args [] tTy e c k aT :: stk) (some (.agg bs)) := by
  simp only [RetShape]
  split
  · simp [AbiVal.shape]
  · exact absurd rfl ‹_›

/-! ### The result -/

theorem tmp_resolve : Mem.Resolve mT (mT.norm (.blk 1 0)) 24 8 1 0 :=
  .blk rfl rfl rfl (by decide) (SemTestsVarargs.aligned_of rfl (by decide) (by decide))

/-- **The result is read from the temporary.** -/
theorem extRetVal_reads :
    ExtRetVal LS mT aT tTy (some (.mk 64 4096)) (mT.free 1 tmpBlk) (.agg (Mem.getBytes tmpBlk 0 24)) := by
  unfold ExtRetVal
  split
  case isFalse hc => exact absurd rfl hc
  exact ⟨⟨_, rfl⟩, _, 24, 8, 1, 0, mT, _, tmpBlk, rfl, rfl, rfl, .mk tmp_resolve rfl, rfl, rfl, rfl⟩

/-- **And the temporary is freed**: whatever the result read, the block
the temporary resolves to is dead after. -/
theorem extRetVal_frees {r : Option AbiVal} {m₂ : Mem} {v : Val} (h : ExtRetVal LS mT aT tTy r m₂ v) :
    ∃ blk, m₂.blocks 1 = some blk ∧ blk.alive = false := by
  unfold ExtRetVal at h
  split at h
  case isFalse hc => exact absurd rfl hc
  obtain ⟨-, p, n, al, b, off, m', bs, blk, hp, hn, -, hl, hb, rfl, -⟩ := h
  cases hp; cases hn
  cases hl with
  | mk hr _ =>
    cases hr
    exact ⟨_, by simp [Mem.free, Mem.update]; rfl, rfl⟩

/-- With no temporary, no result is read for `struct t`. -/
theorem extRetVal_needs_temp {m : Mem} {r : Option AbiVal} {m₂ : Mem} {v : Val} :
    ¬ ExtRetVal LS m { aT with outDest := none } tTy r m₂ v := by
  unfold ExtRetVal
  split
  case isFalse hc => exact absurd rfl hc
  rintro ⟨-, _, _, _, _, _, _, _, _, hp, -⟩
  cases hp

/-- **A well-formed memory return is no violation of the environment's**:
INTEGER 64 bits, the temporary live, the contract allowing it. -/
theorem mem_ret_no_violation (e : RExpr) (c : ExprCont) (k : Cont) (hbr : ¬ RetBreach log mT) :
    ¬ EnvViolation LS EnvSpec.any log [.pending "g" [] [] tTy e c k aT] mT (.extRet (some (.mk 64 4096)) []) := by
  rintro ⟨-, hb | ⟨m₁, hops, hn | hc | ⟨f, args, hist, rt, e', c', k', a, stk', heq, hno⟩ | hbr'⟩⟩
  · cases hb
  · cases hops; exact hn _ _ _ _ _ _ _ _ _ rfl
  · cases hops; exact hc trivial
  · cases hops; cases heq; exact hno ⟨_, _, extRetVal_reads⟩
  · cases hops; exact hbr hbr'

/-- **And it is a response `EnvRespOK` admits** (the fallback when the
operations fail at placement), read in the memory before them. -/
theorem mem_ret_respOK (e : RExpr) (c : ExprCont) (k : Cont) :
    EnvRespOK LS [.pending "g" [] [] tTy e c k aT] mT (.extRet (some (.mk 64 4096)) []) :=
  ⟨retShape_mem "g" [] e c k [] 4096, _, _, _, _, _, _, _, _, _, rfl, _, _, extRetVal_reads⟩

/-! ### The resumed activation -/

/-- **A return from the environment into an expression resumes with no
temporary** (`Step.extRet` resets `Act.outDest`). -/
theorem extRet_outDest {E : EnvSpec} {f : String} {args : List AbiVal} {hist : List Event} {rt : QualType} {e : RExpr}
    {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem} {l : Option Event} {e' : RExpr} {c' : ExprCont}
    {k' : Cont} {a' : Act} {stk' : List Frame} {m' : Mem}
    (hs : Step LS E log (.wait (.pending f args hist rt e c k a :: stk) m) l (.expr e' c' k' a' stk' m')) :
    a'.outDest = none := by
  cases hs with
  | extRet => rfl

def intTyL : QualType := .mk (.int .long) {} none

/-- **A second call out from the resumed activation starts from none**:
with its result in registers, its pending frame has no temporary
(`CallStep.externalMem` needs `retInMem`) ... -/
theorem second_call_out_none {E : EnvSpec} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} {l : Option Event} {sym : String} {abis : List AbiVal} {hist : List Event} {rt : QualType} {e' : RExpr}
    {c' : ExprCont} {k' : Cont} {a' : Act} {stk' : List Frame} {m' : Mem} (hrt : rt.ty = .int .long)
    (hs : CallStep LS E log e c k { a with outDest := none } stk m l
      (.wait (.pending sym abis hist rt e' c' k' a' :: stk') m')) :
    a'.outDest = none := by
  cases hs with
  | external => rfl
  | externalMem _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr => rw [hrt] at hr; simp [retInMem] at hr

/-- ... **and reads its result as `OfAbiRet` does.** -/
theorem second_extRetVal_reg {m : Mem} {r : Option AbiVal} {m₂ : Mem} {v : Val} :
    ExtRetVal LS m { aT with outDest := none } intTyL r m₂ v ↔
      OfAbiRet LS (LS.comps 0) (LS.enums 0) m (.int .long) r m₂ v := by
  unfold ExtRetVal
  split
  · exact absurd ‹_› (by decide)
  · rfl

/-! ### A `_Noreturn` function returning in memory -/

/-- `_Noreturn struct t g(void);`, external, declared in unit 0 beside
`s`. -/
def gF : FunctionDecl :=
  { sF with name := "g", symbol := "g", linkage := .external, noreturn := true, body := none }
def LN : Linked :=
  { target := Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base,
    units := [{ unitS with functions := #[sF, gF] }] }

theorem g_noreturn : ∃ d ∈ LN.funDecls ⟨none, "g"⟩, d.2.noreturn = true := by decide +kernel

/-- **A return from `g` that `extRet` would take is undefined**
(`Step.extRetNoreturnUB`, C17 6.7.4p8): its result read from the
temporary, as `ExtRetVal` reads it. -/
theorem noreturn_mem_ret_ub (hbr : ¬ RetBreach log mT) :
    Step LN EnvSpec.any log (.wait [.pending "g" [] [] tTy (.hole []) .discard .stop aT] mT)
      (some (.extRet (some (.mk 64 4096)) [])) .wrong := by
  refine .extRetNoreturnUB (m₂ := mT.free 1 tmpBlk) (v := .agg (Mem.getBytes tmpBlk 0 24)) trivial .nil ?_ g_noreturn hbr
  unfold ExtRetVal
  split
  case isFalse hc => exact absurd rfl hc
  exact ⟨⟨_, rfl⟩, _, 24, 8, 1, 0, mT, _, tmpBlk, rfl, rfl, rfl, .mk tmp_resolve rfl, rfl, rfl, rfl⟩

/-- **A return of the structure's bytes is no return `extRet` would
take, so not undefined either**: `RetShape` rejects it. -/
theorem noreturn_mem_agg_not_ub (bs : List (BitVec 8)) :
    ¬ Step LN EnvSpec.any log (.wait [.pending "g" [] [] tTy (.hole []) .discard .stop aT] mT)
      (some (.extRet (some (.agg bs)) [])) .wrong := by
  intro h
  cases h with
  | extRetNoreturnUB _ _ hv =>
    unfold ExtRetVal at hv
    split at hv
    case isFalse hc => exact hc rfl
    obtain ⟨⟨w, hw⟩, -⟩ := hv
    cases hw
  | envPlaceUB he _ _ _ hn => simp only [envRespOps, Option.some.injEq] at he; subst he; exact hn ⟨_, .nil⟩

/-! ### The environment cannot free the temporary -/

/-- The temporary `CallStep.externalMem` allocates is the unit's. -/
theorem temp_owner_unit (m : Mem) (n al : Nat) (t : DeclTy) :
    ∃ blk, (m.alloc n al t [] (.object true) .unit false).1.blocks (m.alloc n al t [] (.object true) .unit false).2 = some blk ∧
      blk.owner = .unit := by
  simp [Mem.alloc, Mem.update]

/-- **The environment's `free` of the temporary's address is refused**:
`EnvOps.free` frees only blocks of `Owner.envHeap`, and every block of
`mT` is the unit's. -/
theorem env_free_refused (A : Nat → Prop) (ops : List EnvOp) (m' : Mem) : ¬ mT.EnvOps A (.free 4096 :: ops) m' := by
  intro h
  cases h with
  | free hb _ ho =>
    simp only [mT, mem] at hb
    split at hb
    · cases hb; cases ho
    · split at hb
      · cases hb; cases ho
      · cases hb

end VerifiedCC.C.SemTestsCallOutMem
