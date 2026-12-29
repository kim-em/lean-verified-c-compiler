/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Dynalloc
import TrackerTheorems.VCG.ItePtr
import TrackerTheorems.VCG.Examples.DynallocProgram

/-!
# nauty's `DYNALLOC1`, on `Reach`

`grow`'s body (`TrackerTheorems/VCG/Examples/DynallocProgram.lean`),
nauty 2.9.3's `DYNALLOC1(int, wp, wp_sz, n, "grow")` on the statics
`int *wp` and `size_t wp_sz`:

```c
if ((size_t)(n) > wp_sz)
{ if (wp_sz) free(wp); wp_sz = (n);
  if ((wp=(int*)malloc((size_t)(n)*(size_t)(sizeof(int)))) == NULL) {alloc_error("grow");}}
```

* The syntax: the frontend's nodes, named (`growBody`), the body of
  `program`'s `grow` (`grow_body`).
* `grow_reach`: an instance of the generic rule `reach_vcg_dynalloc`
  (`TrackerTheorems/VCG/Dynalloc.lean`), its value premises discharged
  for this unit's nodes (`pv_cond1`, `pv_asgRhs`, `argVals_malloc`,
  `abi_malloc`, `argVals_free`). From the heap mode's frame at the body's
  start, every execution whose calls return (`Reach.wait`) reaches the
  body's end, in `DynPost`: if
  `n > z` (`z` the value of `wp_sz`), `wp`'s block is freed (when
  `z ≠ 0`), `wp_sz` holds `n` and `wp` points to the start of a fresh
  live block of the environment's heap of `4 * n` bytes, live in the
  trace; otherwise the memory and the trace are as they were. The calls'
  environment premises (`ExtOK`, `free`'s ABI value) are taken at the
  memories the calls happen in: `malloc`'s at each `DynMallocSite`, the
  memory after no `free` (`z = 0`) or after a return of the body's own
  `free(wp)`, and then the size store `wp_sz = n` (so `malloc` sees
  `wp_sz = n`).
* `abi_free_blk`: `free`'s ABI premise holds, nonvacuously, of a block
  pointer.
* `if (wp)` (`reach_vcg_itePtr`, `TrackerTheorems/VCG/ItePtr.lean`):
  `wp` holding what `malloc` returned, the `then` branch; `wp` null, the
  `else` branch; `wp` holding the startup's zero bytes, the `else`
  branch (`reach_vcg_iteZeroPtr`). `wp = NULL;`
  (`reach_vcg_assignStaticPtr`). `DYNFREE(wp, wp_sz)`
  (`reach_vcg_dynfree`) on a hand-built `dynfreeS` (no recorded
  `DYNFREE` body), its syntactic premises and the values of `NULL` and
  `0` discharged; `free`'s argument values and ABI value stay premises
  (`hq`). A zero-initialised cell reads as the null pointer
  (`load_zero`). In a concrete memory the ambiguity with its lower block
  dead and its upper block live is `HeapPtr` and true; a `HeapPtr` with
  every candidate absent has no truth value. (An unresolved ambiguity
  that is `HeapPtr` of a dead upper block can still be true, through
  `Mem.norm`'s fall-back to a live lower block, so the liveness premise
  is about the block the truth is read of.)
-/

namespace VerifiedCC.Logic.VCG.Examples.Dyn

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### The syntax -/

/-- A position in `dyn.c`. -/
abbrev P (line col offset : Nat) : SrcPos := ⟨"dyn.c", line, col, offset⟩

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `size_t`. -/
abbrev tSz : QualType := .mk (.int .ulong) {} (some "size_t")
/-- `unsigned long`. -/
abbrev tUL : QualType := .mk (.int .ulong) {} none
/-- `void`. -/
abbrev tV : QualType := .mk .void {} none
/-- `void *`. -/
abbrev tPV : QualType := .mk (.pointer tV) {} none
/-- `int *`. -/
abbrev tPI : QualType := .mk (.pointer tI) {} none
/-- `char`. -/
abbrev tC : QualType := .mk (.int .char) {} none
/-- `const char *`. -/
abbrev tPCC : QualType := .mk (.pointer (.mk (.int .char) { const := true } none)) {} none

/-- `void free(void *)`. -/
abbrev freeFty : FunType := .mk tV [tPV] false true
/-- `void *malloc(size_t)`. -/
abbrev mallocFty : FunType := .mk tPV [tSz] false true
/-- `void alloc_error(const char *)`. -/
abbrev errFty : FunType := .mk tV [tPCC] false true

/-- The function `s` of type `fty`, decayed to a pointer. -/
abbrev fnD (s : String) (fty : FunType) (p : SrcPos) : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global s none)) (.mk (.function fty) {} none) .lvalue p) false false [])
    (.mk (.pointer (.mk (.function fty) {} none)) {} none) .rvalue p

/-- `n`, read. -/
abbrev rdN (p : SrcPos) : Ast.Expr := .mk (.conv .lvalue (.mk (.var (.local "n")) tI .lvalue p) false false []) tI .rvalue p
/-- `(size_t)e`. -/
abbrev castSz (e : Ast.Expr) (p : SrcPos) : Ast.Expr := .mk (.conv .cast e true false []) tSz .rvalue p
/-- `wp_sz`, the lvalue. -/
abbrev lvSz (p : SrcPos) : Ast.Expr := .mk (.var (.global "wp_sz" none)) tSz .lvalue p
/-- `wp_sz`, read. -/
abbrev rdSz (p : SrcPos) : Ast.Expr := .mk (.conv .lvalue (lvSz p) false false []) tSz .rvalue p
/-- `wp`, the lvalue. -/
abbrev lvWp (p : SrcPos) : Ast.Expr := .mk (.var (.global "wp" none)) tPI .lvalue p

/-- `(size_t)(n) > wp_sz`. -/
abbrev cond1 : Ast.Expr :=
  .mk (.cmp .gt (.unsigned 64) (castSz (rdN (P 8 16 169)) (P 8 16 169)) (rdSz (P 8 21 174)) false) tI .rvalue (P 8 19 172)

/-- `free`'s argument, `(void *)wp`. -/
abbrev freeArg : Ast.Expr :=
  .mk (.conv .pointerToPointer (.mk (.conv .lvalue (lvWp (P 9 21 201)) false false []) tPI .rvalue (P 9 21 201))
    false false []) tPV .rvalue (P 9 21 201)

/-- `free(wp)`. -/
abbrev freeCall : Ast.Expr := callGE (fnD "free" freeFty (P 9 16 196)) #[freeArg] freeFty false tV .rvalue (P 9 20 200)

/-- `wp_sz = (n)`. -/
abbrev asgSz : Ast.Expr :=
  .mk (.assign (lvSz (P 9 26 206)) (.mk (.conv .assign (rdN (P 9 35 215)) false false []) tSz .rvalue (P 9 35 215)))
    tUL .rvalue (P 9 32 212)

/-- `malloc`'s argument, `(size_t)(n)*(size_t)(sizeof(int))`. -/
abbrev mallocArg : Ast.Expr :=
  .mk (.arith .mul (.unsigned 64) (castSz (rdN (P 10 33 251)) (P 10 33 251))
    (castSz (.mk (.sizeofType tI 4 false) tUL .rvalue (P 10 45 263)) (P 10 45 263)) false) tUL .rvalue (P 10 35 253)

/-- `NULL`, converted to `int *`. -/
abbrev nullE : Ast.Expr :=
  .mk (.conv .nullToPointer (.mk (.conv .nullToPointer (.mk (.intConst 0) tI .rvalue (P 10 71 351)) true false [])
    tPV .rvalue (P 10 71 351)) false false []) tPI .rvalue (P 10 71 351)

/-- `(wp=(int*)malloc(…)) == NULL`. -/
abbrev allocCond : Ast.Expr :=
  allocNullE (lvWp (P 10 8 226)) (fnD "malloc" mallocFty (P 10 17 235)) #[mallocArg] mallocFty false tPV .rvalue
    (P 10 23 241) true false [] tPI .rvalue (P 10 23 241) tPI .rvalue (P 10 10 228) nullE false tI .rvalue (P 10 60 278)

/-- `{alloc_error("grow");}`. -/
abbrev errBlk : Stmt :=
  .block #[] #[.expr (callGE (fnD "alloc_error" errFty (P 10 70 423))
    #[.mk (.conv .pointerToPointer (.mk (.conv .arrayDecay (.mk (.stringLit ".str.0") (.mk (.array tC (.fixed 5)) {} none)
      .lvalue (P 10 82 435)) false false []) (.mk (.pointer tC) {} none) .rvalue (P 10 82 435)) false false []) tPCC
      .rvalue (P 10 82 435)] errFty false tV .rvalue (P 10 81 434))]

/-- The `if` that allocates. -/
abbrev allocIte : Stmt := .ite allocCond errBlk .null

/-- The `if` that frees. -/
abbrev freeIte : Stmt := .ite (rdSz (P 9 9 189)) (.expr freeCall) .null

/-- **`grow`'s body.** -/
abbrev growBody : Stmt := .block #[] #[.ite cond1 (.block #[] #[freeIte, .expr asgSz, allocIte]) .null]

/-- The unit's function `s`. -/
def declOf (s : String) : FunctionDecl := (program.functions.toList.find? (·.symbol == s)).get!
/-- Its body. -/
def bodyOf (s : String) : FunctionBody := (declOf s).body.get!

/-- **`grow`'s body is `growBody`.** -/
theorem grow_body : (bodyOf "grow").body = growBody := by rfl

/-! ### Values -/

section
variable {L : Linked} {A : Act} {M : Mem} {bw : BlockId}

theorem conv_ulong (hT : L.target = Target.x86_64_linux) {n : Int} (h0 : 0 ≤ n) (h1 : n < 2 ^ 64) :
    convInt L.target .ulong n = n := by
  simp [convInt, hT, Target.isSigned, Target.intWidth, wrapU]
  rw [show (Target.x86_64_linux.intLayout IntKind.ulong).size = 8 from rfl]
  exact Int.emod_eq_of_lt h0 (by omega)

theorem pv_cond1 (hT : L.target = Target.x86_64_linux) {n z : Int}
    (hn : readVal ⟨L, A⟩ M (.local "n") tI = some n)
    (hz : readVal ⟨L, A⟩ M (.global "wp_sz" none) tSz = some z) (h0 : 0 < n) (h1 : n < 2 ^ 61) :
    pureVal ⟨L, A⟩ M cond1 = some (if z < n then 1 else 0) := by
  simp only [pureVal, hn, hz]
  simp [convInt, cmpNum, intTy, cmpIsInt, Ast.Expr.ty, intConvKind, tSz, tI, hT, Target.isSigned, Target.intWidth,
    wrapU, QualType.ty, QualType.quals]
  rw [show (Target.x86_64_linux.intLayout IntKind.ulong).size = 8 from rfl, Int.emod_eq_of_lt (by omega) (by omega)]

theorem pv_asgRhs (hT : L.target = Target.x86_64_linux) {n : Int}
    (hn : readVal ⟨L, A⟩ M (.local "n") tI = some n) (h0 : 0 < n) (h1 : n < 2 ^ 61) :
    pureVal ⟨L, A⟩ M (.mk (.conv .assign (rdN (P 9 35 215)) false false []) tSz .rvalue (P 9 35 215)) = some n := by
  simp only [pureVal, hn]
  simp [intTy, Ast.Expr.ty, intConvKind, tI, QualType.ty, QualType.quals]
  exact conv_ulong hT (by omega) (by omega)

theorem pv_mallocArg (hT : L.target = Target.x86_64_linux) {n : Int}
    (hn : readVal ⟨L, A⟩ M (.local "n") tI = some n) (h0 : 0 < n) (h1 : n < 2 ^ 61) :
    pureVal ⟨L, A⟩ M mallocArg = some (n * 4) := by
  simp only [pureVal, hn]
  simp [convInt, intTy, Ast.Expr.ty, intConvKind, tSz, tI, tUL, hT, Target.isSigned, Target.intWidth,
    wrapU, QualType.ty, QualType.quals, arithIntOf, intArith]
  rw [show (Target.x86_64_linux.intLayout IntKind.ulong).size = 8 from rfl]
  have e1 : n % 2 ^ (8 * 8) = n := Int.emod_eq_of_lt (by omega) (by omega)
  rw [e1, show (4 : Int) % 2 ^ (8 * 8) = 4 from rfl]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem argVals_malloc (hT : L.target = Target.x86_64_linux) {n : Int}
    (hn : readVal ⟨L, A⟩ M (.local "n") tI = some n) (h0 : 0 < n) (h1 : n < 2 ^ 61) :
    argVals ⟨L, A⟩ M #[mallocArg].toList = some [.int (n * 4)] := by
  simp [argVals, argVal_of_pureVal (pv_mallocArg hT hn h0 h1)]

theorem abi_malloc (hT : L.target = Target.x86_64_linux) {cs : Array Composite} {es : Array EnumInfo} {m m' : Mem}
    {v : Int} {abis : List AbiVal}
    (h : ToAbiList L.target cs es m ((argTys #[mallocArg]).zip [.int v]) m' abis) :
    abis = [.mk 64 (BitVec.ofInt 64 v)] := by
  rcases h with _ | ⟨ha, hr⟩
  rcases hr with _ | ⟨_, _⟩
  rcases ha with ⟨hs⟩
  rw [hT] at hs
  simp [scalarSize] at hs
  subst hs; rfl

theorem fnG_lib {s : String} {fty : FunType} {p : SrcPos} {bg : BlockId} (hres : L.resolve A.unit s = some bg) :
    FnG ⟨L, A⟩ M bg (fnD s fty p) (.src (fnD s fty p)) :=
  .dsrc (.inl ⟨_, _, _, rfl⟩) (locVal_var hres) (.src (.inr (.inl ⟨_, _, _, rfl, by simp [refBlock, hres]⟩)))


theorem ptrAlign_void (P : Program) : ptrAlign L.target P tV = 1 := by
  simp [ptrAlign, rowAlign, objAlign, QualType.ty, QualType.quals, scalarAlign, Check.alignOfTy]

/-- **`wp` held where `free` gets it**: the start of a block `b`, as the
block pointer or as the ambiguity between an object ending at `b` and
`b`, as `malloc` returns it. -/
def HeapAt (M : Mem) (q : Ptr) (b : BlockId) : Prop :=
  HeapPtr M q b ∧ (q = .blk b 0 .whole ∨ ∃ b₁ i, q = .amb b₁ b i .whole)

theorem argVals_free (hres : L.resolve A.unit "wp" = some bw)
    (hd : declVol ⟨L, A⟩ (.global "wp" none) = false)
    (hacc : accessOf L.target (L.enums A.unit) tPI = some (.ptr, 8)) {q : Ptr} (hc : ptrCellAt M bw 0 8 = some q)
    {b : BlockId} (hq : q = .blk b 0 .whole ∨ ∃ b₁ i, q = .amb b₁ b i .whole) {n p : Nat} (hl : HeapLive M b n p) :
    argVals ⟨L, A⟩ M #[freeArg].toList = some [.ptr q] := by
  have hpv : ptrVal ⟨L, A⟩ M freeArg = some q := by
    have h₁ := ptrv_static (l := P 9 21 201) (f₁ := false) (f₂ := false) (rp := []) (t' := tPI) (c := .rvalue)
      (l' := P 9 21 201) hres (by rfl) hd hacc hc
    simp only [ptrVal] at h₁ ⊢
    erw [h₁]
    simp only [castPtr, Ast.Expr.ty, QualType.ty, tPI]
    have hadd : addsQuals (.pointer tI) tV = false := by simp [addsQuals, CType.same, QualType.ty]
    simp only [hadd, fromVoidPtr, Bool.false_eq_true, or_self, ite_false, ptrAlign_void]
    rcases hq with rfl | ⟨b₁, i, rfl⟩
    · obtain ⟨blk, hb, hal, -⟩ := hl
      simp [hb, hal, BlkAligned]
    · simp
  have hpu : pureVal ⟨L, A⟩ M freeArg = none := by simp [pureVal, intConvKind]
  simp [argVals, argVal, hpu, hpv]

theorem reveal_addr' {m m' : Mem} {b : BlockId} {a : Nat} (h : Mem.Reveal m b m' a) :
    ∃ blk : Block, m'.blocks b = some blk ∧ blk.addr = some a ∧ blk.alive = true := by
  cases h with
  | known hb hal ha => exact ⟨_, hb, ha, hal⟩
  | @fresh blk _ hb hal _ _ => exact ⟨{ blk with addr := some a }, by simp [Mem.update], rfl, hal⟩

/-- An exposed block has the exposure's address afterwards. -/
theorem expose_addr' {m m' : Mem} {b : BlockId} {a : Nat} (h : Mem.Expose m b m' a) :
    ∃ blk : Block, m'.blocks b = some blk ∧ blk.addr = some a ∧ blk.alive = true := by
  cases h with
  | mk hr hb =>
    rename_i _ blk
    obtain ⟨blk', hb', ha, hal⟩ := reveal_addr' hr
    rw [hb] at hb'; cases hb'
    exact ⟨{ blk with exposed := true }, by simp [Mem.update], ha, hal⟩

/-- **`grow_reach`'s ABI premise for `free` holds, nonvacuously**, for
`wp` holding the block pointer of a live heap block at address `x`: the
argument converts leaving the memory alone (the antecedent is
inhabited), and every such conversion gives `x`. -/
theorem abi_free_blk {cs : Array Composite} {es : Array EnumInfo} {bq : BlockId} {nq : Nat} {x : BitVec 64}
    (hl : HeapLive M bq nq x.toNat) :
    ToAbiList L.target cs es M ((argTys #[freeArg]).zip [.ptr (.blk bq 0 .whole)]) M [.mk 64 x] ∧
    ∀ abis, ToAbiList L.target cs es M ((argTys #[freeArg]).zip [.ptr (.blk bq 0 .whole)]) M abis →
      abis = [.mk 64 x] := by
  obtain ⟨blk, hb, hal, -, -, -, ha, hx, -, -⟩ := hl
  have hex : M.Expose bq M x.toNat := by
    have h := Mem.Expose.mk (blk := blk) (Mem.Reveal.known hb hal ha) hb
    rwa [update_exposed hb hx] at h
  refine ⟨.cons (.ptr (by simp [Mem.norm, Mem.LivePtr, Mem.isAlive, hb, hal]) ?_) .nil, ?_⟩
  · have h := Mem.PtrToInt.blk (s := .whole) hb (Nat.zero_le _) hex
    simpa [Mem.norm] using h
  · intro abis h
    rcases h with _ | ⟨ha', hr⟩
    rcases hr with _ | ⟨_, _⟩
    cases ha' with
    | ptr _ hp =>
    simp only [Mem.norm] at hp
    cases hp with
    | blk hb' _ hex' =>
      obtain ⟨blk', hb'', ha'', -⟩ := expose_addr' hex'
      rw [hb] at hb''; cases hb''
      rw [ha] at ha''; cases ha''
      simp


end

/-! ### The body, on `Reach` -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {A : Act} {S : List Scope} {k : Cont} {stk : List Frame} {bs bw bgf bgm : BlockId} {n : Int} {sn : Slot}

theorem layOK_tI (hT : L.target = Target.x86_64_linux) : LayOK L A tI (.int 4 true 4) :=
  ⟨rfl, by rw [hT]; rfl⟩

theorem accessOf_tSz (hT : L.target = Target.x86_64_linux) :
    accessOf L.target (L.enums A.unit) tSz = some (.int 8 false, 8) := by rw [hT]; rfl

theorem accessOf_tPI (hT : L.target = Target.x86_64_linux) :
    accessOf L.target (L.enums A.unit) tPI = some (.ptr, 8) := by rw [hT]; rfl

theorem declVol_wp_sz (hu : L.units[A.unit]? = some program) : declVol ⟨L, A⟩ (.global "wp_sz" none) = false := by
  simp only [declVol, hu]; rfl

theorem declVol_wp (hu : L.units[A.unit]? = some program) : declVol ⟨L, A⟩ (.global "wp" none) = false := by
  simp only [declVol, hu]; rfl

theorem nullE_null : NullE nullE := ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl⟩

/-- **`grow`'s body, on `Reach`** (module documentation): an instance
of `reach_vcg_dynalloc`, from the heap mode's frame at the body's start,
of memory `M` and trace `log`, `n`'s slot holding `n`
(`0 < n < 2 ^ 61`), `wp_sz` (block `bs`) holding `z`, `wp` (block `bw`)
the start (`HeapAt`) of a live block of the environment's heap `bq` at
the address `x`, live in the trace, if `z ≠ 0` and `z < n`. The calls'
premises are `reach_vcg_freeStmt`'s at `M` and
`reach_vcg_iteAllocNullStatic`'s at every memory `malloc` may be called
in (`DynMallocSite`); `I` is kept by `free`'s and `malloc`'s own events
(the calls' `hIc`/`hIr` premises), at any trace for `malloc`. Every
execution whose calls return (`Reach.wait`) reaches the body's end, in
`DynPost`, the frame holding. -/
theorem grow_reach {m₀ M : Mem} {log : List Event} (hT : L.target = Target.x86_64_linux)
    (hu : L.units[A.unit]? = some program) (hIK : IKeep I K) (hF : FrB true L m₀ A S M)
    (hl : look S "n" = some sn) (hlay : sn.lay = .int 4 true 4) (hv : sn.v = .int n) (h0 : 0 < n) (h1 : n < 2 ^ 61)
    (hrs : L.resolve A.unit "wp_sz" = some bs) (hrw : L.resolve A.unit "wp" = some bw)
    (hrf : L.resolve A.unit "free" = some bgf) (hrm : L.resolve A.unit "malloc" = some bgm)
    (hbs : bs < m₀.next) (hbw : bw < m₀.next) (hsw : bs ≠ bw) (hcs : CellAt M bs 8 8) (hcw : CellAt M bw 8 8)
    (hshw : ∀ blk, M.blocks bw = some blk → blk.shared = false)
    (hshs : ∀ blk, M.blocks bs = some blk → blk.shared = false)
    (hKs : ¬ K bs) (hKw : ¬ K bw) (hK : ∀ b, K b → b < m₀.next)
    (hKl : ∀ b blk, K b → M.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    {z : Int} (hzv : cellVal M bs 8 false 8 = some z)
    (hEf : E.contract "free" = Libc.free) (hEm : E.contract "malloc" = Libc.malloc) {bq : BlockId}
    (hfree : z ≠ 0 → z < n → ∃ q nq x, ptrCellAt M bw 0 8 = some q ∧ HeapAt M q bq ∧ HeapLive M bq nq x.toNat ∧
      Libc.mallocLive log x.toNat = true ∧ x ≠ 0 ∧ bq < m₀.next ∧ ¬ K bq ∧ HeapNonEmpty M ∧
      ExtOK L E A "free" freeFty bgf #[freeArg] [.ptr q] M ∧
      (∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M ((argTys #[freeArg]).zip [.ptr q]) M abis →
        abis = [.mk 64 x]) ∧
      (∀ s sp, I (s, log) → I (s, log ++ [.extCall "free" [.mk 64 x] sp])) ∧
      (∀ s sp, I (s, log) → I (s, log ++ freeEvs x sp)))
    (hmx : ∀ M₂, DynMallocSite A.unit freeFty #[freeArg] M bw bs z n M₂ →
      ExtOK L E A "malloc" mallocFty bgm #[mallocArg] [.int (n * 4)] M₂)
    (hIcm : ∀ s lg sp, I (s, lg) → I (s, lg ++ [.extCall "malloc" [.mk 64 (BitVec.ofInt 64 (n * 4))] sp]))
    (hIrm : ∀ M₂, DynMallocSite A.unit freeFty #[freeArg] M bw bs z n M₂ → ∀ s lg sp hh p,
      MallocAddr (BitVec.ofInt 64 (n * 4)) p →
      MallocPlaced (E.area (lg ++ [.extCall "malloc" [.mk 64 (BitVec.ofInt 64 (n * 4))] sp]))
        (callMem L A M₂ "malloc" hh mallocFty #[mallocArg] [.int (n * 4)]) (BitVec.ofInt 64 (n * 4)).toNat p.toNat →
      I (s, lg) → I (s, lg ++ mallocEvs (BitVec.ofInt 64 (n * 4)) p sp))
    (hWf : ∀ c', FreeW c' → W c') (hWm : ∀ c', MallocW c' → W c')
    (hI : I (.stmt growBody k A stk M, log))
    (hk : ∀ m₁ M' lg, FrB true L m₁ A S M' → (∀ b, K b → b < m₁.next) → DynPost m₀ M log bw bs 4 n z bq m₁ M' lg →
      I (.stmt .null k A stk M', lg) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', lg)) :
    Reach (openLTS L E) I W Q (.stmt growBody k A stk M, log) := by
  have hzr : readVal ⟨L, A⟩ M (.global "wp_sz" none) tSz = some z := by
    rw [readVal_eq rfl (declVol_wp_sz hu) hrs (accessOf_tSz hT)]; exact hzv
  have hn := hF.readVal hl hlay hv (layOK_tI hT)
  refine reach_block_nil hIK hI fun hI => ?_
  refine reach_nullSeq hIK hI fun hI => ?_
  refine reach_vcg_dynalloc (w := 4) (bq := bq) (tv := tV) hIK hF hrw hrs (declVol_wp hu) (declVol_wp_sz hu) rfl
    (accessOf_tPI hT) rfl (accessOf_tSz hT) hbw hbs (Ne.symm hsw) hcw hcs hshw hshs hKw hKs hK hKl h0 (by decide)
    (by omega) (pv_cond1 hT hn hzr h0 h1) (pv_static hrs rfl (declVol_wp_sz hu) (accessOf_tSz hT) hzv)
    (fun _ hs => pv_asgRhs hT (hF.readVal_freeSite hl hlay hv (layOK_tI hT) hs) h0 h1) rfl (fun _ => fnG_lib hrf)
    rfl rfl rfl ⟨_, rfl⟩ nullE_null (fun _ => fnG_lib hrm)
    (fun _ hs => argVals_malloc hT (hF.readVal_mallocSite hl hlay hv (layOK_tI hT) hbs hs) h0 h1)
    (fun _ _ _ h => abi_malloc hT h) hEf hEm (fun hz0 hlt => ?_) hmx hIcm hIrm hWf hWm hI
    (fun m₁ M' lg hF' hK' hP hI => ?_)
  · obtain ⟨q, nq, x, hpc, ⟨hq, hqs⟩, hlv, hml, hx0, hbq, hKq, hne, hkf, habf, hIcf, hIrf⟩ := hfree hz0 hlt
    exact ⟨q, nq, x, hpc, hq, hlv, hml, hx0, hbq, hKq, hne,
      argVals_free hrw (declVol_wp hu) (accessOf_tPI hT) hpc hqs hlv, hkf, habf, hIcf, hIrf⟩
  · refine reach_nullSeqEnd hIK hI fun hI => ?_
    exact reach_vcg_endNil hIK hI fun hI => hk m₁ M' lg hF' hK' hP hI

end

/-! ### `if (wp)` -/

/-- `wp`, read. -/
abbrev rdWp (p : SrcPos) : Ast.Expr := .mk (.conv .lvalue (lvWp p) false false []) tPI .rvalue p

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {bw : BlockId} {t e : Stmt}

/-- **`if (wp)`, `wp` holding what `malloc` returned** (`HeapPtr` of a
live block): the `then` branch. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hT : L.target = Target.x86_64_linux)
    (hu : L.units[A.unit]? = some program) (hres : L.resolve A.unit "wp" = some bw) {q : Ptr} {b : BlockId}
    (hc : ptrCellAt M bw 0 8 = some q) (hq : HeapPtr M q b) (hb : M.isAlive b)
    (hI : I (.stmt (.ite (rdWp (P 1 1 1)) t e) k A stk M, log))
    (h : FrB true L m₀ A S M → I (.stmt t k A stk M, log) → Reach (openLTS L E) I W Q (.stmt t k A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (rdWp (P 1 1 1)) t e) k A stk M, log) :=
  reach_vcg_itePtr hIK hF (ptrv_static hres rfl (declVol_wp hu) (accessOf_tPI hT) hc) (truth_heapPtr hq hb) hI h

/-- **`if (wp)`, `wp` null**: the `else` branch. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hT : L.target = Target.x86_64_linux)
    (hu : L.units[A.unit]? = some program) (hres : L.resolve A.unit "wp" = some bw)
    (hc : ptrCellAt M bw 0 8 = some (.addr 0)) (hI : I (.stmt (.ite (rdWp (P 1 1 1)) t e) k A stk M, log))
    (h : FrB true L m₀ A S M → I (.stmt e k A stk M, log) → Reach (openLTS L E) I W Q (.stmt e k A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (rdWp (P 1 1 1)) t e) k A stk M, log) :=
  reach_vcg_itePtr hIK hF (ptrv_static hres rfl (declVol_wp hu) (accessOf_tPI hT) hc) (truth_null M) hI h

/-- `NULL` (`nullE`) is the null pointer. -/
theorem ptrVal_nullE : ptrVal ⟨L, A⟩ M nullE = some (.addr 0) :=
  ptrVal_null rfl (ptrVal_null0 rfl (by simp [ptrVal]) (by simp [pureVal]))

/-- **`wp = NULL;`** (`reach_vcg_assignStaticPtr`): the frame holds after
the store, with `wp` holding the null pointer. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hT : L.target = Target.x86_64_linux)
    (hu : L.units[A.unit]? = some program) (hres : L.resolve A.unit "wp" = some bw) (hs : SlotAt M bw 0 8 8)
    (hb : bw < m₀.next) (hsh : ∀ blk, M.blocks bw = some blk → blk.shared = false) (hKb : ¬ K bw)
    (hI : I (.stmt (.expr (.mk (.assign (lvWp (P 1 1 1)) nullE) tPI .rvalue (P 1 1 1))) k A stk M, log))
    (h : FrB true L (VerifiedCC.Logic.setMem m₀ bw 0 (ptrFrags (.addr 0))) A S
        (VerifiedCC.Logic.setMem M bw 0 (ptrFrags (.addr 0))) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M bw 0 (ptrFrags (.addr 0))), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem M bw 0 (ptrFrags (.addr 0))), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign (lvWp (P 1 1 1)) nullE) tPI .rvalue (P 1 1 1))) k A stk M, log) :=
  reach_vcg_assignStaticPtr hIK hF hres (declVol_wp hu) rfl (accessOf_tPI hT) hs hb hsh hKb ptrVal_nullE hI h

/-- **`if (wp)`, `wp` holding the integer 0** (the startup's zero bytes,
`reach_vcg_iteZeroPtr`): the `else` branch, an identifier drawn. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hT : L.target = Target.x86_64_linux)
    (hu : L.units[A.unit]? = some program) (hres : L.resolve A.unit "wp" = some bw)
    (hz : cellValAt M bw 0 8 false 8 = some 0) (hI : I (.stmt (.ite (rdWp (P 1 1 1)) t e) k A stk M, log))
    (h : FrB true L m₀ A S M.bumpAmb → I (.stmt e k A stk M.bumpAmb, log) →
      Reach (openLTS L E) I W Q (.stmt e k A stk M.bumpAmb, log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (rdWp (P 1 1 1)) t e) k A stk M, log) :=
  reach_vcg_iteZeroPtr hIK hF rfl rfl (declVol_wp hu) (accessOf_tPI hT) (by simp [refBlock, hres]) hz hI h

/-- `0`, converted to `size_t`. -/
abbrev zeroSz : Ast.Expr :=
  .mk (.conv .assign (.mk (.intConst 0) tI .rvalue (P 1 1 1)) false false []) tSz .rvalue (P 1 1 1)

/-- **`DYNFREE(wp, wp_sz)`** (`reach_vcg_dynfree`), on a hand-built
`dynfreeS` with `grow`'s `free` nodes (no recorded `DYNFREE` body): its
syntactic premises and the values of `NULL` and `0` discharged; the
memory's facts, `free`'s argument values and ABI value (`hq`) left to
the caller. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hT : L.target = Target.x86_64_linux)
    (hu : L.units[A.unit]? = some program) (hres : L.resolve A.unit "wp" = some bw)
    {bs bgf : BlockId} (hrs : L.resolve A.unit "wp_sz" = some bs) (hrf : L.resolve A.unit "free" = some bgf)
    (hbp : bw < m₀.next) (hbz : bs < m₀.next) (hpz : bw ≠ bs) (hcp : CellAt M bw 8 8) (hcz : CellAt M bs 8 8)
    (hshp : ∀ blk, M.blocks bw = some blk → blk.shared = false)
    (hshz : ∀ blk, M.blocks bs = some blk → blk.shared = false)
    (hKp : ¬ K bw) (hKz : ¬ K bs) (hK : ∀ b, K b → b < m₀.next) (hEf : E.contract "free" = Libc.free)
    {fr : List BlockId}
    (hq : (ptrCellAt M bw 0 8 = some (.addr 0) ∧ fr = []) ∨ (cellValAt M bw 0 8 false 8 = some 0 ∧ fr = []) ∨
      ∃ q bq nq x, fr = [bq] ∧ ptrCellAt M bw 0 8 = some q ∧ HeapPtr M q bq ∧ HeapLive M bq nq x.toNat ∧
      Libc.mallocLive log x.toNat = true ∧ x ≠ 0 ∧ bq < m₀.next ∧ ¬ K bq ∧ HeapNonEmpty M ∧
      argVals ⟨L, A⟩ M #[freeArg].toList = some [.ptr q] ∧ ExtOK L E A "free" freeFty bgf #[freeArg] [.ptr q] M ∧
      (∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M ((argTys #[freeArg]).zip [.ptr q]) M abis →
        abis = [.mk 64 x]) ∧
      (∀ s sp, I (s, log) → I (s, log ++ [.extCall "free" [.mk 64 x] sp])) ∧
      (∀ s sp, I (s, log) → I (s, log ++ freeEvs x sp)))
    (hWf : ∀ c', FreeW c' → W c')
    (hI : I (.stmt (dynfreeS (P 1 1 1) false false [] tPI .rvalue (P 1 1 1) (fnD "free" freeFty (P 9 16 196))
      #[freeArg] freeFty false tV .rvalue (P 9 20 200) "wp" tPI (P 1 1 1) nullE tPI .rvalue (P 1 1 1) "wp_sz" tSz
      (P 1 1 1) zeroSz tUL .rvalue (P 1 1 1)) k A stk M, log))
    (hk : ∀ m₁ M' lg, FrB true L m₁ A S M' → (∀ b, K b → b < m₁.next) →
      DynFreePost m₀ M log bw bs fr m₁ M' lg →
      I (.stmt .null k A stk M', lg) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', lg)) :
    Reach (openLTS L E) I W Q
      (.stmt (dynfreeS (P 1 1 1) false false [] tPI .rvalue (P 1 1 1) (fnD "free" freeFty (P 9 16 196))
        #[freeArg] freeFty false tV .rvalue (P 9 20 200) "wp" tPI (P 1 1 1) nullE tPI .rvalue (P 1 1 1) "wp_sz" tSz
        (P 1 1 1) zeroSz tUL .rvalue (P 1 1 1)) k A stk M, log) :=
  reach_vcg_dynfree hIK hF hres hrs (declVol_wp hu) (declVol_wp_sz hu) rfl (accessOf_tPI hT) rfl (accessOf_tSz hT)
    hbp hbz hpz hcp hcz hshp hshz hKp hKz hK (fun _ => ptrVal_nullE)
    (fun _ => by simp [pureVal, intTy, Ast.Expr.ty, intConvKind, tI, QualType.ty, QualType.quals, convInt, hT,
      Target.isSigned, Target.intWidth, wrapU])
    rfl (fnG_lib hrf) hEf hq hWf hI hk

end

/-- **A zero-initialised pointer cell** (`liveZero`, 8 integer bytes 0):
it holds the integer 0, and its read as a pointer is the null pointer
with an identifier drawn (`load_zero`): `reach_vcg_iteZeroPtr`'s premise
is met by a startup-shaped memory. -/
def liveZero : Block :=
  { size := 8, align := 8, contents := fun _ => .int 0, alive := true, addr := some 4096, exposed := false,
    born := 0, died := none, kind := .object true, owner := .unit, ty := .unknown, eff := fun _ => none,
    regLike := false }

/-- Block 0 the zero-initialised cell. -/
def zeroMem : Mem := { Mem.empty with blocks := fun b => if b = 0 then some liveZero else none }

example : cellValAt zeroMem 0 0 8 false 8 = some 0 ∧
    zeroMem.Load .ptr 8 (.blk 0 0 .whole) 0 0 zeroMem.bumpAmb (.ptr (.addr 0)) := by
  have hz : cellValAt zeroMem 0 0 8 false 8 = some 0 := by decide
  have hp : AddrPos zeroMem := by
    intro b blk a hb ha
    simp only [zeroMem, Mem.empty] at hb
    split at hb
    · cases hb; simp [liveZero] at ha; omega
    · cases hb
  exact ⟨hz, load_zero hz hp⟩

/-- A live heap block of 4 bytes. -/
def liveHeap : Block :=
  { size := 4, align := 16, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := 0, died := none, kind := .object true, owner := .envHeap, ty := .unknown, eff := fun _ => none,
    regLike := false }

/-- Block 1 live, block 0 absent (dead), no choice recorded. -/
def ambMem : Mem := { Mem.empty with blocks := fun b => if b = 1 then some liveHeap else none }

/-- The ambiguity between dead block 0 and live block 1 is `HeapPtr` of
block 1, and true. -/
example : HeapPtr ambMem (.amb 0 1 0 .whole) 1 ∧ truth ambMem (.ptr (.amb 0 1 0 .whole)) = some true := by
  have hq : HeapPtr ambMem (.amb 0 1 0 .whole) 1 :=
    .inr ⟨rfl, 0, 0, by decide, rfl, by simp [ambMem, Mem.empty, Mem.choiceOf]⟩
  exact ⟨hq, truth_heapPtr hq ⟨_, rfl, rfl⟩⟩

/-- `HeapPtr` of a dead block (2, absent), its lower block dead too: no
truth value (`truth_heapPtr`'s liveness premise is needed). -/
example : HeapPtr ambMem (.amb 0 2 0 .whole) 2 ∧ truth ambMem (.ptr (.amb 0 2 0 .whole)) = none := by
  refine ⟨.inr ⟨rfl, 0, 0, by decide, rfl, by simp [ambMem, Mem.empty, Mem.choiceOf]⟩, ?_⟩
  simp [truth, Mem.norm, Mem.ptrTruth, ambMem, Mem.empty, Mem.choiceOf, Mem.aliveB, liveHeap, Mem.blockSize]

/-! ### No premise lets a lone return into the trace

`reach_vcg_dynalloc` and `reach_vcg_dynfree` ask `I` to be kept only by
`malloc`'s and `free`'s own events: a call (`extCall`) alone, or a call
with its return (`mallocEvs`, `freeEvs`). `RetsLe` holds of a trace with
no more returns than calls, so a lone return appended to a trace with as
many of each breaks it. It meets every one of those premises
(`retsLe_premises`), and not the unconditional extension the rules asked
before (`not_retsLe_ext`); `grow_reach_retsLe` and `dynfree_retsLe` run
the rules with it. -/

/-- An external return. -/
def isRet : Event → Bool
  | .extRet .. => true
  | _ => false

/-- An external call. -/
def isCall : Event → Bool
  | .extCall .. => true
  | _ => false

/-- No more returns than calls in the trace. -/
def RetsLe (c : State × List Event) : Prop := c.2.countP isRet ≤ c.2.countP isCall

/-- **`RetsLe` meets the narrowed premises**: `malloc`'s call and its
call with return, at any trace (`hIcm`, `hIrm`, `dyn_tail`'s `hIc`,
`hIr`), and `free`'s (`hfree`'s and `hq`'s). -/
theorem retsLe_premises (n x : BitVec 64) :
    (∀ s lg sp, RetsLe (s, lg) → RetsLe (s, lg ++ [.extCall "malloc" [.mk 64 n] sp])) ∧
    (∀ s lg sp p, RetsLe (s, lg) → RetsLe (s, lg ++ mallocEvs n p sp)) ∧
    (∀ s lg sp, RetsLe (s, lg) → RetsLe (s, lg ++ [.extCall "free" [.mk 64 x] sp])) ∧
    (∀ s lg sp, RetsLe (s, lg) → RetsLe (s, lg ++ freeEvs x sp)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp_all [RetsLe, List.countP_append, List.countP_cons, List.countP_nil, mallocEvs, freeEvs, isRet, isCall] <;> omega

/-- **A lone return breaks `RetsLe`**: the unconditional extension
(`∀ s lg evs, I (s, lg) → I (s, lg ++ evs)`) fails of it, at the empty
trace. -/
theorem not_retsLe_ext (s : State) (v : Option AbiVal) (ops : List EnvOp) :
    RetsLe (s, []) ∧ ¬ RetsLe (s, [] ++ [.extRet v ops]) := by
  simp [RetsLe, isRet, isCall]

/-! ### The witness through the rules

`grow_reach` (an instance of `reach_vcg_dynalloc`) and
`reach_vcg_dynfree` with `I := RetsLe`: every log premise they ask is
supplied by `retsLe_premises` (and `IKeep` holds, `RetsLe` reading only
the trace), so a rule asking `I` to be kept by any other event, a lone
return among them, would not elaborate here. -/

section
variable {L : Linked} {E : EnvSpec} {W Q : State × List Event → Prop} {K : BlockId → Prop}
  {A : Act} {S : List Scope} {k : Cont} {stk : List Frame} {bs bw bgf bgm : BlockId} {n : Int} {sn : Slot}

/-- **`grow_reach` at `I := RetsLe`.** -/
theorem grow_reach_retsLe {m₀ M : Mem} {log : List Event} (hT : L.target = Target.x86_64_linux)
    (hu : L.units[A.unit]? = some program) (hF : FrB true L m₀ A S M)
    (hl : look S "n" = some sn) (hlay : sn.lay = .int 4 true 4) (hv : sn.v = .int n) (h0 : 0 < n) (h1 : n < 2 ^ 61)
    (hrs : L.resolve A.unit "wp_sz" = some bs) (hrw : L.resolve A.unit "wp" = some bw)
    (hrf : L.resolve A.unit "free" = some bgf) (hrm : L.resolve A.unit "malloc" = some bgm)
    (hbs : bs < m₀.next) (hbw : bw < m₀.next) (hsw : bs ≠ bw) (hcs : CellAt M bs 8 8) (hcw : CellAt M bw 8 8)
    (hshw : ∀ blk, M.blocks bw = some blk → blk.shared = false)
    (hshs : ∀ blk, M.blocks bs = some blk → blk.shared = false)
    (hKs : ¬ K bs) (hKw : ¬ K bw) (hK : ∀ b, K b → b < m₀.next)
    (hKl : ∀ b blk, K b → M.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    {z : Int} (hzv : cellVal M bs 8 false 8 = some z)
    (hEf : E.contract "free" = Libc.free) (hEm : E.contract "malloc" = Libc.malloc) {bq : BlockId}
    (hfree : z ≠ 0 → z < n → ∃ q nq x, ptrCellAt M bw 0 8 = some q ∧ HeapAt M q bq ∧ HeapLive M bq nq x.toNat ∧
      Libc.mallocLive log x.toNat = true ∧ x ≠ 0 ∧ bq < m₀.next ∧ ¬ K bq ∧ HeapNonEmpty M ∧
      ExtOK L E A "free" freeFty bgf #[freeArg] [.ptr q] M ∧
      ∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M ((argTys #[freeArg]).zip [.ptr q]) M abis →
        abis = [.mk 64 x])
    (hmx : ∀ M₂, DynMallocSite A.unit freeFty #[freeArg] M bw bs z n M₂ →
      ExtOK L E A "malloc" mallocFty bgm #[mallocArg] [.int (n * 4)] M₂)
    (hWf : ∀ c', FreeW c' → W c') (hWm : ∀ c', MallocW c' → W c')
    (hI : RetsLe (.stmt growBody k A stk M, log))
    (hk : ∀ m₁ M' lg, FrB true L m₁ A S M' → (∀ b, K b → b < m₁.next) → DynPost m₀ M log bw bs 4 n z bq m₁ M' lg →
      RetsLe (.stmt .null k A stk M', lg) → Reach (openLTS L E) RetsLe W Q (.stmt .null k A stk M', lg)) :
    Reach (openLTS L E) RetsLe W Q (.stmt growBody k A stk M, log) :=
  grow_reach hT hu (fun _ _ _ _ _ _ _ _ h => h) hF hl hlay hv h0 h1 hrs hrw hrf hrm hbs hbw hsw hcs hcw hshw hshs
    hKs hKw hK hKl hzv hEf hEm
    (fun hz0 hlt => by
      obtain ⟨q, nq, x, hpc, hq, hlv, hml, hx0, hbq, hKq, hne, hkf, habf⟩ := hfree hz0 hlt
      exact ⟨q, nq, x, hpc, hq, hlv, hml, hx0, hbq, hKq, hne, hkf, habf,
        fun s sp => (retsLe_premises 0 x).2.2.1 s _ sp, fun s sp => (retsLe_premises 0 x).2.2.2 s _ sp⟩)
    hmx (retsLe_premises _ 0).1 (fun _ _ s lg sp _ p _ _ h => (retsLe_premises _ 0).2.1 s lg sp p h) hWf hWm hI hk

end

section
variable {L : Linked} {E : EnvSpec} {W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {bw : BlockId}

/-- **`reach_vcg_dynfree` at `I := RetsLe`**, on `DYNFREE(wp, wp_sz)`. -/
theorem dynfree_retsLe (hF : FrB true L m₀ A S M) (hT : L.target = Target.x86_64_linux)
    (hu : L.units[A.unit]? = some program) (hres : L.resolve A.unit "wp" = some bw)
    {bs bgf : BlockId} (hrs : L.resolve A.unit "wp_sz" = some bs) (hrf : L.resolve A.unit "free" = some bgf)
    (hbp : bw < m₀.next) (hbz : bs < m₀.next) (hpz : bw ≠ bs) (hcp : CellAt M bw 8 8) (hcz : CellAt M bs 8 8)
    (hshp : ∀ blk, M.blocks bw = some blk → blk.shared = false)
    (hshz : ∀ blk, M.blocks bs = some blk → blk.shared = false)
    (hKp : ¬ K bw) (hKz : ¬ K bs) (hK : ∀ b, K b → b < m₀.next) (hEf : E.contract "free" = Libc.free)
    {fr : List BlockId}
    (hq : (ptrCellAt M bw 0 8 = some (.addr 0) ∧ fr = []) ∨ (cellValAt M bw 0 8 false 8 = some 0 ∧ fr = []) ∨
      ∃ q bq nq x, fr = [bq] ∧ ptrCellAt M bw 0 8 = some q ∧ HeapPtr M q bq ∧ HeapLive M bq nq x.toNat ∧
      Libc.mallocLive log x.toNat = true ∧ x ≠ 0 ∧ bq < m₀.next ∧ ¬ K bq ∧ HeapNonEmpty M ∧
      argVals ⟨L, A⟩ M #[freeArg].toList = some [.ptr q] ∧ ExtOK L E A "free" freeFty bgf #[freeArg] [.ptr q] M ∧
      ∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M ((argTys #[freeArg]).zip [.ptr q]) M abis →
        abis = [.mk 64 x])
    (hWf : ∀ c', FreeW c' → W c')
    (hI : RetsLe (.stmt (dynfreeS (P 1 1 1) false false [] tPI .rvalue (P 1 1 1) (fnD "free" freeFty (P 9 16 196))
      #[freeArg] freeFty false tV .rvalue (P 9 20 200) "wp" tPI (P 1 1 1) nullE tPI .rvalue (P 1 1 1) "wp_sz" tSz
      (P 1 1 1) zeroSz tUL .rvalue (P 1 1 1)) k A stk M, log))
    (hk : ∀ m₁ M' lg, FrB true L m₁ A S M' → (∀ b, K b → b < m₁.next) →
      DynFreePost m₀ M log bw bs fr m₁ M' lg →
      RetsLe (.stmt .null k A stk M', lg) → Reach (openLTS L E) RetsLe W Q (.stmt .null k A stk M', lg)) :
    Reach (openLTS L E) RetsLe W Q
      (.stmt (dynfreeS (P 1 1 1) false false [] tPI .rvalue (P 1 1 1) (fnD "free" freeFty (P 9 16 196))
        #[freeArg] freeFty false tV .rvalue (P 9 20 200) "wp" tPI (P 1 1 1) nullE tPI .rvalue (P 1 1 1) "wp_sz" tSz
        (P 1 1 1) zeroSz tUL .rvalue (P 1 1 1)) k A stk M, log) :=
  reach_vcg_dynfree (fun _ _ _ _ _ _ _ _ h => h) hF hres hrs (declVol_wp hu) (declVol_wp_sz hu) rfl (accessOf_tPI hT)
    rfl (accessOf_tSz hT) hbp hbz hpz hcp hcz hshp hshz hKp hKz hK (fun _ => ptrVal_nullE)
    (fun _ => by simp [pureVal, intTy, Ast.Expr.ty, intConvKind, tI, QualType.ty, QualType.quals, convInt, hT,
      Target.isSigned, Target.intWidth, wrapU])
    rfl (fnG_lib hrf) hEf
    (by
      rcases hq with h | h | ⟨q, bq, nq, x, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨q, bq, nq, x, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
          fun s sp => (retsLe_premises 0 x).2.2.1 s _ sp, fun s sp => (retsLe_premises 0 x).2.2.2 s _ sp⟩))
    hWf hI hk

end

end VerifiedCC.Logic.VCG.Examples.Dyn
