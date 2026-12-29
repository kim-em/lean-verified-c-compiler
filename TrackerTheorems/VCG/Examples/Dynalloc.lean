/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.FreeFrame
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
* `grow_reach`: from the heap mode's frame at the body's start, every
  execution reaches the body's end. If `n > z` (`z` the value of
  `wp_sz`), `wp`'s block is freed (when `z ≠ 0`), `wp_sz` holds `n` and
  `wp` points to the start of a live block of the environment's heap of
  `4 * n` bytes, live in the trace (`Grown`); otherwise the memory and
  the trace are as they were (`GrowPost`). `alloc_error` is not called:
  `malloc`'s pointer is not null (`reach_vcg_iteAllocNullStatic`). The
  calls' environment premises (`ExtOK`, `free`'s ABI value) are taken at the memories the calls happen in:
  `malloc`'s at each `MallocSite`, the memory after no call (`z = 0`)
  or after a return of the body's own `free(wp)`.
* `grow_tail`: the body's last two statements, from the frame after the
  `free` (or without it).
* `allocMemOK_empty`, `allocMemOK_twoCells`: the allocator rules' memory
  premises (`AllocMemOK`) hold of concrete memories.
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

/-! ### Memory -/

section
variable {M : Mem}

theorem setMem_choiceOf (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) (i : Nat) :
    (VerifiedCC.Logic.setMem m b off bs).choiceOf i = m.choiceOf i := by
  rw [setMem_eq]; rfl

theorem setMem_ambNext (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) :
    (VerifiedCC.Logic.setMem m b off bs).ambNext = m.ambNext := by
  rw [setMem_eq]

theorem setMem_blk {m : Mem} {b x : BlockId} {off : Nat} {bs : List AByte} {blk' : Block}
    (h : (VerifiedCC.Logic.setMem m b off bs).blocks x = some blk') :
    ∃ blk, m.blocks x = some blk ∧ blk'.alive = blk.alive ∧ blk'.size = blk.size ∧ blk'.isObject = blk.isObject ∧
      blk'.exposed = blk.exposed ∧ blk'.shared = blk.shared := by
  by_cases e : x = b
  · subst e
    cases hb : m.blocks x with
    | none => simp [VerifiedCC.Logic.setMem, hb] at h
    | some blk =>
      rw [setMem_blocks_self hb] at h; cases h
      exact ⟨blk, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [setMem_blocks_ne e] at h; exact ⟨_, h, rfl, rfl, rfl, rfl, rfl⟩

theorem NoEmptyExposed.setMem (h : NoEmptyExposed M) (b : BlockId) (off : Nat) (bs : List AByte) :
    NoEmptyExposed (VerifiedCC.Logic.setMem M b off bs) := by
  intro x blk' hx hal ho he
  obtain ⟨blk, hb, e1, e2, e3, e4, -⟩ := setMem_blk hx
  rw [e2]; exact h x blk hb (e1 ▸ hal) (e3 ▸ ho) (e4 ▸ he)

theorem freeMem_choiceOf (hh : Nat) (c : ExtCall) (b : BlockId) (blk : Block) (i : Nat) :
    (freeMem M hh c b blk).choiceOf i = M.choiceOf i := rfl

theorem freeMem_ambNext (hh : Nat) (c : ExtCall) (b : BlockId) (blk : Block) :
    (freeMem M hh c b blk).ambNext = M.ambNext := rfl

end

section
variable {M M₁ : Mem} {hh : Nat} {c : ExtCall} {x : BitVec 64} {b : BlockId}

theorem FreeRet.blocks_ne (h : FreeRet M hh c x b M₁) {b' : BlockId} (hne : b' ≠ b) : M₁.blocks b' = M.blocks b' := by
  rcases h with ⟨-, e, -⟩ | ⟨-, blk, -, -, ho, -⟩
  · rw [e]
  · exact ho b' hne

theorem FreeRet.choiceOf (h : FreeRet M hh c x b M₁) (i : Nat) : M₁.choiceOf i = M.choiceOf i := by
  rcases h with ⟨-, -, rfl⟩ | ⟨-, blk, -, -, -, rfl⟩ <;> rfl

theorem FreeRet.ambNext (h : FreeRet M hh c x b M₁) : M₁.ambNext = M.ambNext := by
  rcases h with ⟨-, -, rfl⟩ | ⟨-, blk, -, -, -, rfl⟩ <;> rfl

/-- Every block of the memory after `free` is one of the memory before
it, or the dead `b`. -/
theorem FreeRet.blk (h : FreeRet M hh c x b M₁) {b' : BlockId} {blk' : Block} (hb : M₁.blocks b' = some blk') :
    M.blocks b' = some blk' ∨ (b' = b ∧ blk'.alive = false) := by
  by_cases e : b' = b
  · rcases h with ⟨-, he, -⟩ | ⟨-, blk, -, hd, -, -⟩
    · exact .inl (he ▸ hb)
    · subst e; rw [hd] at hb; cases hb; exact .inr ⟨rfl, rfl⟩
  · exact .inl ((FreeRet.blocks_ne h e).symm.trans hb)

theorem NoEmptyExposed.freeRet (hz : NoEmptyExposed M) (h : FreeRet M hh c x b M₁) : NoEmptyExposed M₁ := by
  intro b' blk' hb hal ho he
  rcases FreeRet.blk h hb with hb' | ⟨-, hd⟩
  · exact hz b' blk' hb' hal ho he
  · rw [hd] at hal; cases hal

end

/-- `Shape` of a byte write. -/
theorem shape_setMem (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) :
    Shape m (VerifiedCC.Logic.setMem m b off bs) := by
  unfold VerifiedCC.Logic.setMem
  split
  · rename_i blk hb; exact Shape.update hb rfl rfl
  · exact Shape.refl m

theorem shape_addCons (m : Mem) (cs : List PlaceCon) : Shape m (addCons m cs) :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩

theorem heapLive_eqB {m m' : Mem} {b : BlockId} {n p : Nat} (he : m'.blocks b = m.blocks b) (h : HeapLive m b n p) :
    HeapLive m' b n p := by
  unfold HeapLive at h ⊢; rw [he]; exact h

/-! ### The heap mode's `wp` and `wp_sz` after the body -/

/-- `wp_sz = n`, stored. -/
abbrev szMem (M : Mem) (bs : BlockId) (n : Int) : Mem :=
  VerifiedCC.Logic.setMem M bs 0 ((bytesOfInt 8 n).map AByte.int)

/-- **The statics grown**: `wp_sz` (block `bs`) holds `n`, `wp` (block
`bw`) points to the start of a live block of the environment's heap of
`4 * n` bytes, live in the trace `lg`. -/
def Grown (M' : Mem) (lg : List Event) (bs bw : BlockId) (n : Int) : Prop :=
  cellVal M' bs 8 false 8 = some n ∧
    ∃ q b p, ptrCellAt M' bw 0 8 = some q ∧ HeapAt M' q b ∧ HeapLive M' b (n * 4).toNat p ∧
      Libc.mallocLive lg p = true

/-- **What `grow`'s body leaves**, from the memory `M` and trace `log`
with `wp_sz` holding `z`: for `n ≤ z`, the memory and the trace as they
were; for `z < n`, the statics grown. -/
def GrowPost (M : Mem) (log : List Event) (bs bw : BlockId) (n z : Int) (M' : Mem) (lg : List Event) : Prop :=
  (n ≤ z ∧ M' = M ∧ lg = log) ∨ (z < n ∧ Grown M' lg bs bw n)

/-- **The memories `malloc` is called in**: from `M`, with `wp_sz`
(block `bs`) holding `z` and `wp` (block `bw`) the start of a live heap
block, `wp_sz` set to `n` after, for `z = 0`, nothing, and for `z ≠ 0`,
a return of the body's `free(wp)`: in unit `u`, of `wp`'s pointer `q`,
its block `bq` and that block's address `x`. -/
def MallocSite (u : Nat) (M : Mem) (bs bw : BlockId) (z n : Int) (M₂ : Mem) : Prop :=
  ∃ M₁, ((z = 0 ∧ M₁ = M) ∨ (z ≠ 0 ∧ ∃ q bq nq x hh, ptrCellAt M bw 0 8 = some q ∧ HeapAt M q bq ∧
      HeapLive M bq nq x.toNat ∧ x ≠ 0 ∧
      FreeRet M hh ⟨u, freeFty, argTys #[freeArg], [.ptr q]⟩ x bq M₁)) ∧ M₂ = szMem M₁ bs n

theorem wrapInt_ulong {n : Int} (h0 : 0 ≤ n) (h1 : n < 2 ^ 64) : wrapInt false 8 n = n := by
  simp only [wrapInt, Bool.false_eq_true, ite_false, BitVec.toNat_ofInt]
  have e : (((2 : Nat) ^ (8 * 8) : Nat) : Int) = 2 ^ 64 := rfl
  rw [e, Int.emod_eq_of_lt h0 h1, Int.toNat_of_nonneg h0]

theorem ofInt_toNat {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ 64) : (BitVec.ofInt 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_ofInt]
  have e : (((2 : Nat) ^ 64 : Nat) : Int) = 2 ^ 64 := rfl
  rw [e, Int.emod_eq_of_lt h0 h1]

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

/-- **The tail of the body**: `wp_sz = (n);` and the allocating `if`,
from a frame whose memory `M₁` has `wp_sz` and `wp` as cells below its
entry memory's `next`. -/
theorem grow_tail {m₀₁ M₁ : Mem} {log₁ : List Event} (hT : L.target = Target.x86_64_linux)
    (hu : L.units[A.unit]? = some program) (hIK : IKeep I K) (hF : FrB true L m₀₁ A S M₁)
    (hl : look S "n" = some sn) (hlay : sn.lay = .int 4 true 4) (hv : sn.v = .int n) (h0 : 0 < n) (h1 : n < 2 ^ 61)
    (hrs : L.resolve A.unit "wp_sz" = some bs) (hrw : L.resolve A.unit "wp" = some bw)
    (hrm : L.resolve A.unit "malloc" = some bgm)
    (hbs : bs < m₀₁.next) (hbw : bw < m₀₁.next) (hsw : bs ≠ bw) (hcs : CellAt M₁ bs 8 8) (hcw : CellAt M₁ bw 8 8)
    (hshw : ∀ blk, M₁.blocks bw = some blk → blk.shared = false)
    (hshs : ∀ blk, M₁.blocks bs = some blk → blk.shared = false)
    (hKs : ¬ K bs) (hKw : ¬ K bw) (hK : ∀ b, K b → b < m₀₁.next)
    (hKl : ∀ b blk, K b → M₁.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    (hfa : M₁.choiceOf M₁.ambNext = none) (hz : NoEmptyExposed M₁)
    (hE : E.contract "malloc" = Libc.malloc)
    (hx : ExtOK L E A "malloc" mallocFty bgm #[mallocArg] [.int (n * 4)] (szMem M₁ bs n))
    (hIc : ∀ s lg fn args sp, I (s, lg) → I (s, lg ++ [.extCall fn args sp]))
    (hIrm : ∀ s lg n p sp, I (s, lg) → I (s, lg ++ mallocEvs n p sp)) (hW : ∀ c', MallocW c' → W c')
    (hI : I (.stmt .null (.seq [.expr asgSz, allocIte] (.endBlock [] (.seq [] (.endBlock [] k)))) A stk M₁, log₁))
    (hk : ∀ m₀' M' lg, FrB true L m₀' A S M' → (∀ b, K b → b < m₀'.next) → Grown M' lg bs bw n →
      I (.stmt .null k A stk M', lg) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', lg)) :
    Reach (openLTS L E) I W Q
      (.stmt .null (.seq [.expr asgSz, allocIte] (.endBlock [] (.seq [] (.endBlock [] k)))) A stk M₁, log₁) := by
  have hle := hF.base.chain.next_le
  have hn₁ := hF.readVal hl hlay hv (layOK_tI hT)
  refine reach_nullSeq hIK hI fun hI => ?_
  refine reach_vcg_assignStatic hIK hF hrs (declVol_wp_sz hu) rfl (accessOf_tSz hT) (slotAt_of_cellAt hcs) hbs hshs hKs
    (pv_asgRhs hT hn₁ h0 h1) hI fun hF₂ hI => ?_
  refine reach_nullSeq hIK hI fun hI => ?_
  have hn₂ := hF₂.readVal hl hlay hv (layOK_tI hT)
  have hbwM : bw < M₁.next := Nat.lt_of_lt_of_le hbw hle
  have hbsM : bs < M₁.next := Nat.lt_of_lt_of_le hbs hle
  have hnz : BitVec.ofInt 64 (n * 4) ≠ 0 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [ofInt_toNat (by omega) (by omega)] at this
    simp at this; omega
  refine reach_vcg_iteAllocNullStatic (tv := tV) (n := BitVec.ofInt 64 (n * 4)) hF₂ hrw (declVol_wp hu) rfl
    (accessOf_tPI hT) (slotAt_setMem (slotAt_of_cellAt hcw)) (by simpa using hbw)
    (by rw [setMem_blocks_ne (Ne.symm hsw)]; exact hshw) hKw (by simpa using hK)
    (fun b blk hb hbb => by
      obtain ⟨blk₀, h₀, e1, e2, -⟩ := setMem_blk hbb
      rw [e1, e2]; exact hKl b blk₀ hb h₀)
    hE hx rfl rfl rfl ⟨_, rfl⟩ (fun _ h => abi_malloc hT h) hnz
    (by rw [setMem_choiceOf, setMem_ambNext]; exact hfa) (NoEmptyExposed.setMem hz _ _ _) hIK hI
    (fun _ _ h => hIc _ _ _ _ _ h) (fun _ _ _ _ _ _ h => hIrm _ _ _ _ _ h) hW (fnG_lib hrm)
    (argVals_malloc hT hn₂ h0 h1) nullE_null ?_
  intro sp hh p q Mr M' cs hret _ hhp hhb hM' hF' hpc hK' hI
  refine reach_nullSeqEnd hIK hI fun hI => ?_
  refine reach_vcg_endNil hIK hI fun hI => ?_
  refine reach_nullSeqEnd hIK hI fun hI => ?_
  refine reach_vcg_endNil hIK hI fun hI => hk _ M' _ hF' hK' ?_ hI
  rcases hret with ⟨h00, -⟩ | ⟨-, -, -, ⟨q', hq', -, -, hsh⟩, -, hold, -⟩
  · exact absurd h00 hnz
  cases hq'
  have hnext : (szMem M₁ bs n).next = M₁.next := by simp
  have hbr : ∀ x, x ≠ M₁.next → x ≠ bw → M'.blocks x = (szMem M₁ bs n).blocks x := by
    intro x hx hxw
    rw [hM', addCons_blocks, setMem_blocks_ne hxw]; exact hold x (by rw [hnext]; exact hx)
  refine ⟨?_, q, (szMem M₁ bs n).next, p.toNat, hpc, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [cellVal_eqB (hbr bs (Nat.ne_of_lt hbsM) hsw)]
    show cellVal (storeMem M₁ bs 8 n) bs 8 false 8 = some n
    rw [cellVal_storeMem' hcs, wrapInt_ulong (by omega) (by omega)]
  · rw [hM']; exact (hhp.shape (shape_setMem _ _ _ _)).shape (shape_addCons _ _)
  · rcases hsh with rfl | ⟨b₁, -, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨b₁, _, rfl⟩
  · have e : M'.blocks (szMem M₁ bs n).next = Mr.blocks (szMem M₁ bs n).next := by
      rw [hM', addCons_blocks, setMem_blocks_ne (by rw [hnext]; exact Ne.symm (Nat.ne_of_lt hbwM))]
    have := heapLive_eqB e hhb.1
    rwa [ofInt_toNat (by omega) (by omega)] at this
  · simp only [mallocEvs, hnz, ite_false]
    exact mallocLive_malloc _ _ _ _ _ _


/-- **`grow`'s body, on `Reach`** (module documentation): from the heap
mode's frame at the body's start, of memory `M` and trace `log`, `n`'s
slot holding `n` (`0 < n < 2 ^ 61`), `wp_sz` (block `bs`) holding `z`,
`wp` (block `bw`) the start of a live block of the environment's heap
`bq` at the address `x`, live in the trace, if `z ≠ 0`. The calls'
premises are `reach_vcg_freeStmt`'s at `M` and
`reach_vcg_iteAllocNullStatic`'s at every memory `malloc` may be called
in (`MallocSite`). `I` includes the heap invariant (`hIH`), which gives
`free`'s premises on `M` (`HeapOK`: `x` is not null and live in the
trace), and is kept by the calls' events: an `extCall`, `malloc`'s
response, and `free`'s at a memory with no live block of the
environment's heap at the address freed (`heapInv_grow`: the heap
invariant itself is such an `I`). Every execution whose calls return
reaches the body's end, in a memory and trace of `GrowPost`, the frame
holding (one may instead wait forever on a call, or end on a contract
violation of the environment's). -/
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
    (hfa : M.choiceOf M.ambNext = none) (hz : NoEmptyExposed M) {z : Int} (hzv : cellVal M bs 8 false 8 = some z)
    (hEf : E.contract "free" = Libc.free) (hEm : E.contract "malloc" = Libc.malloc)
    (hfree : z ≠ 0 → ∃ q bq nq x, ptrCellAt M bw 0 8 = some q ∧ HeapAt M q bq ∧ HeapLive M bq nq x.toNat ∧
      bq < m₀.next ∧ ¬ K bq ∧
      ExtOK L E A "free" freeFty bgf #[freeArg] [.ptr q] M ∧
      ∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M ((argTys #[freeArg]).zip [.ptr q]) M abis →
        abis = [.mk 64 x])
    (hmx : ∀ M₂, MallocSite A.unit M bs bw z n M₂ → ExtOK L E A "malloc" mallocFty bgm #[mallocArg] [.int (n * 4)] M₂)
    (hIH : ∀ c, I c → HeapInv c)
    (hIc : ∀ s lg fn args sp, I (s, lg) → I (s, lg ++ [.extCall fn args sp]))
    (hIrm : ∀ s lg n p sp, I (s, lg) → I (s, lg ++ mallocEvs n p sp))
    (hIrf : ∀ s lg x sp M', memOf s = some M' → NoHeapAt M' x.toNat → I (s, lg) → I (s, lg ++ freeEvs x sp))
    (hWf : ∀ c', FreeW c' → W c') (hWm : ∀ c', MallocW c' → W c')
    (hI : I (.stmt growBody k A stk M, log))
    (hk : ∀ m₀' M' lg, FrB true L m₀' A S M' → (∀ b, K b → b < m₀'.next) → GrowPost M log bs bw n z M' lg →
      I (.stmt .null k A stk M', lg) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', lg)) :
    Reach (openLTS L E) I W Q (.stmt growBody k A stk M, log) := by
  have hzr : readVal ⟨L, A⟩ M (.global "wp_sz" none) tSz = some z := by
    rw [readVal_eq rfl (declVol_wp_sz hu) hrs (accessOf_tSz hT)]; exact hzv
  refine reach_block_nil hIK hI fun hI => ?_
  refine reach_nullSeq hIK hI fun hI => ?_
  refine reach_ite hIK (pv_cond1 hT (hF.readVal hl hlay hv (layOK_tI hT)) hzr h0 h1) hI (fun hc hI => ?_)
    (fun hc hI => ?_)
  · have hc : z < n := by by_cases e : z < n <;> simp_all
    refine reach_block_nil hIK hI fun hI => ?_
    refine reach_nullSeq hIK hI fun hI => ?_
    have hpost : ∀ m₀' M' lg, FrB true L m₀' A S M' → (∀ b, K b → b < m₀'.next) → Grown M' lg bs bw n →
        I (.stmt .null k A stk M', lg) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', lg) :=
      fun m₀' M' lg hF' hK' hg hI => hk m₀' M' lg hF' hK' (.inr ⟨hc, hg⟩) hI
    refine reach_ite hIK (pv_static hrs rfl (declVol_wp_sz hu) (accessOf_tSz hT) hzv) hI (fun hz0 hI => ?_)
      (fun hz0 hI => ?_)
    · obtain ⟨q, bq, nq, x, hpc, ⟨hq, hqs⟩, hlv, hbq, hKq, hkf, habf⟩ := hfree hz0
      have hH : HeapOK M log := hIH _ hI M rfl
      have hx0 : x ≠ 0 := fun e => hlv.ne_zero hH (by simp [e])
      have hsq : ∀ b, (∀ blk, M.blocks b = some blk → blk.shared = false) → b ≠ bq := by
        rintro b hsh rfl
        obtain ⟨blk, hb, -, -, -, -, -, -, hs, -⟩ := hlv
        rw [hsh blk hb] at hs; cases hs
      refine reach_vcg_freeStmt hF hEf hkf rfl rfl habf hq hlv hbq hH hIK hI (fun _ _ h => hIc _ _ _ _ _ h)
        (fun _ _ _ hm hn h => hIrf _ _ _ _ _ hm hn h) hWf (fnG_lib hrf)
        (argVals_free hrw (declVol_wp hu) (accessOf_tPI hT) hpc hqs hlv) fun sp hh M₁ hret _ hF₁ hI => ?_
      have hms := hmx _ ⟨M₁, .inr ⟨hz0, q, bq, nq, x, hh, hpc, ⟨hq, hqs⟩, hlv, hx0, hret⟩, rfl⟩
      have hbs' := FreeRet.blocks_ne hret (hsq bs hshs)
      have hbw' := FreeRet.blocks_ne hret (hsq bw hshw)
      refine grow_tail hT hu hIK hF₁ hl hlay hv h0 h1 hrs hrw hrm (by simpa using hbs) (by simpa using hbw) hsw
        (cellAt_eqB hbs' hcs) (cellAt_eqB hbw' hcw) (by rw [hbw']; exact hshw) (by rw [hbs']; exact hshs) hKs hKw
        (by simpa using hK) (fun b blk hb hbb => hKl b blk hb ?_) (by rw [FreeRet.choiceOf hret, FreeRet.ambNext hret]; exact hfa)
        (NoEmptyExposed.freeRet hz hret) hEm hms hIc hIrm hWm hI hpost
      have hne : b ≠ bq := fun e => hKq (e ▸ hb)
      rwa [FreeRet.blocks_ne hret hne] at hbb
    · have hms := hmx _ ⟨M, .inl ⟨by simpa using hz0, rfl⟩, rfl⟩
      exact grow_tail hT hu hIK hF hl hlay hv h0 h1 hrs hrw hrm hbs hbw hsw hcs hcw hshw hshs hKs hKw hK hKl hfa hz
        hEm hms hIc hIrm hWm hI hpost
  · have hc : n ≤ z := by by_cases e : z < n <;> simp_all <;> omega
    refine reach_nullSeqEnd hIK hI fun hI => ?_
    exact reach_vcg_endNil hIK hI fun hI => hk m₀ M log hF hK (.inl ⟨hc, rfl, rfl⟩) hI

end

/-! ### Non-vacuity of the memory premises

`MemOK`, no recorded choice for the next ambiguity id, and
`NoEmptyExposed` (the premises `reach_vcg_iteAllocNullStatic` and
`grow_reach` take of the memory beyond the frame) hold together of the
empty memory and of one holding two unit cells of 8 bytes, as `wp` and
`wp_sz` are. -/

/-- The memory premises of the allocator rules. -/
def AllocMemOK (m : Mem) : Prop := MemOK m ∧ m.choiceOf m.ambNext = none ∧ NoEmptyExposed m

theorem allocMemOK_empty : AllocMemOK Mem.empty := by
  have hb : ∀ b, Mem.empty.blocks b = none := fun _ => rfl
  have hok : MemOK Mem.empty := by
    constructor
    · refine ⟨fun b _ => hb b, fun b blk h => by simp [hb] at h, fun _ => 1, ?_⟩
      refine ⟨fun b blk h => by simp [hb] at h, fun b _ blk _ _ h => by simp [hb] at h, fun c h => ?_⟩
      simp [Mem.empty] at h
    · intro b blk _ h; simp [hb] at h
    · intro c h; simp [Mem.empty] at h
    · intro b blk h; simp [hb] at h
    · intro b blk _ _ h; simp [hb] at h
    · intro b blk _ _ _ h; simp [hb] at h
    · have hn : ∀ b₁ b₂ j, ¬ Mem.empty.AmbAt b₁ b₂ j := by
        rintro b₁ b₂ j (⟨b, blk, i, s, k, h, -⟩ | ⟨c, hc, -⟩ | ⟨f, h, cs, hf, -⟩)
        · simp [hb] at h
        · cases hc
        · simp [Mem.empty] at hf
      exact ⟨fun k _ j hj => hj, fun b₁ b₂ j h => (hn _ _ _ h).elim, fun b₁ b₂ j _ _ _ h => (hn _ _ _ h).elim⟩
    · intro b₁ b₂ j h
      rcases h with ⟨b, blk, i, s, k, h, -⟩ | ⟨c, hc, -⟩ | ⟨f, h, cs, hf, -⟩
      · simp [hb] at h
      · cases hc
      · simp [Mem.empty] at hf
  exact ⟨hok, rfl, fun b blk h => by simp [hb] at h⟩

/-- An allocation of a unit block keeps the allocator rules' memory premises. -/
theorem AllocMemOK.alloc {m : Mem} (h : AllocMemOK m) {size align : Nat} {ty : DeclTy} {kd : BlockKind} {rl : Bool}
    (hal : 0 < align) (hfit : align + size ≤ addrBound) : AllocMemOK (m.alloc size align ty kd .unit rl).1 := by
  refine ⟨h.1.alloc hal hfit, h.2.1, fun b blk hb hl ho he => ?_⟩
  simp only [Mem.alloc, Mem.update] at hb
  split at hb
  · cases hb; cases he
  · exact h.2.2 b blk hb hl ho he

/-- **Two unit cells of 8 bytes**, as `wp` and `wp_sz`. -/
def twoCells : Mem :=
  ((Mem.empty.alloc 8 8 .unknown (.object true) .unit false).1.alloc 8 8 .unknown (.object true) .unit false).1

theorem allocMemOK_twoCells : AllocMemOK twoCells :=
  (allocMemOK_empty.alloc (by decide) (by decide)).alloc (by decide) (by decide)

theorem twoCells_blocks : twoCells.next = 2 ∧ (twoCells.blocks 0).isSome ∧ (twoCells.blocks 1).isSome := by
  simp [twoCells, Mem.alloc, Mem.update, Mem.empty]

/-! ### Non-vacuity of the heap invariant

The heap invariant (`HeapInv`) is an invariant `grow_reach` admits: it
meets every premise `grow_reach` takes of `I` (`heapInv_grow`), and the
concrete memories above have it at every trace (`heapOK_twoCells`).
`free`'s premises on the memory (`HeapOK`) are then `I`'s, not the
caller's. -/

/-- **The two cells have the heap invariant** at every trace: no block of
the environment's heap. -/
theorem heapOK_twoCells (log : List Event) : HeapOK twoCells log :=
  (NoHeap.of_same ((HeapSame.alloc (o := .unit) nofun _ _ _ _ _).trans (HeapSame.alloc (o := .unit) nofun _ _ _ _ _))
    (fun b blk hb => by rw [show Mem.empty.blocks b = none from rfl] at hb; cases hb)).ok log

/-- **The heap invariant meets `grow_reach`'s premises on `I`.** -/
theorem heapInv_grow (K : BlockId → Prop) :
    IKeep HeapInv K ∧ (∀ c, HeapInv c → HeapInv c) ∧
    (∀ s lg fn args sp, HeapInv (s, lg) → HeapInv (s, lg ++ [.extCall fn args sp])) ∧
    (∀ s lg n p sp, HeapInv (s, lg) → HeapInv (s, lg ++ mallocEvs n p sp)) ∧
    (∀ s lg x sp M', memOf s = some M' → NoHeapAt M' x.toNat → HeapInv (s, lg) →
      HeapInv (s, lg ++ freeEvs x sp)) := by
  refine ⟨IKeep.heap K, fun _ h => h, fun s lg fn args sp h M hM => ?_, fun s lg n p sp h M hM => ?_,
    fun s lg x sp M' hM' hn h M hM => ?_⟩
  · exact heapOK_append (by intro r ops t' h; cases h) (by simp [Libc.heapOps, Libc.evOps]) (h M hM)
  · exact heapOK_mallocEvs n p sp (h M hM)
  · rw [hM'] at hM; cases hM
    exact heapOK_freeEvs sp hn (h M' hM')

end VerifiedCC.Logic.VCG.Examples.Dyn
