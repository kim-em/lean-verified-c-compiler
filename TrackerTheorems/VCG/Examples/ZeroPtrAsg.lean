/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ZeroPtrAsg
import TrackerTheorems.VCG.Examples.ZeroPtr
import TrackerTheorems.NautyCanonIO.Program

/-!
# A null object pointer held as zero bytes, assigned

Regressions for `VCG/ZeroPtrAsg.lean`, on hand-built versions of the
nauty.c expressions of the frozen AST (`NautyCanon/Program.lean`): their
types are simplified (one pointer type for both sides of nauty.c:366, no
`FILE` spelling at nauty.c:393) and their source positions are default;
their correspondence to the frozen record is not checked. The
stored-`.addr 0` examples of nauty.c:393 below are the exception: they
are stated on the frontend's tree of nauty.c in
`NautyCanonIO/Program.lean`, checked by `rfl`.

* nauty.c:366, `tcp = tcnode0.next;`: `tcp` a local pointer slot,
  `tcnode0.next` member 0 of a static struct, its bytes integer zero
  bytes. The slot takes `.addr 0`, over the heap-mode frame.
* the read bumps the ambiguity counter: every outcome of the object
  pointer read of zero bytes is `.addr 0` in `M.bumpAmb`, and so is the
  read's step in the expression.
* nauty.c:393, `outfile = (options->outfile == NULL ? stdout :
  options->outfile);`: `outfile` a static, `options->outfile` member 7
  (offset 32) of `*options`. The `stdout` arm is the named premise
  `PtrArm`. The condition's premise, the `ZeroCell` of `options->outfile`,
  is discharged from a block holding the bytes of nauty's
  `DEFAULTOPTIONS_GRAPH(options)` initialiser (nauty.h:1224), whose
  `outfile` is `NULL`. The block's declared type is `unknown` here; the
  bytes and the layout are those of `optionblk` (128 bytes, alignment 8).
  A second example discharges the `stdout` arm by `PtrArm.ofVar`, with
  `stdout`'s block holding a pointer cell to a block of the frame's entry
  memory shared there with an address (carried by `ChainB.blocks_lt`): the
  arm leaves the memory as it is. A third discharges it by
  `PtrArm.ofInts`, with `stdout` holding integer bytes: the continuation
  runs, for each conversion of their value, at the memory with the arm's
  bump kept. `PtrArm.ofVar` is also shown for a null and an ambiguous
  cell.
* nauty.c:393 in the frontend's tree (`stmt393_eq`: `nauty`'s statement
  46 is `asg393N ..`, by `rfl`, for some source positions, existential
  and some shared between nodes; `optionblk_layout`: the frozen
  `optionblk`'s size, alignment, and member 7, `outfile`, at offset 32
  and alignment 8), with `options->outfile` holding the whole fragments of
  `.addr 0` (`outOptBlk`, `outOpt_cell`, the rule's `NullCell.addr`): the
  test's read is pure, so with the `stdout` arm by `PtrArm.ofVar` the
  continuation runs at exactly `setMem (M.observe …) ob 0 …`, with no
  bump from the test; with the arm by `PtrArm.ofInts`, at
  `setMem (M.observe …).bumpAmb ob 0 …`, the arm's one bump.
* at startup (`InitMem`), the block a whole-pointer `stdout` points to is
  shared with an address (`initMem_stdoutTarget`), and that fixed block's
  address is kept in every later state that carries a memory, across
  changes that keep `K` (`Kept`, `ikeep_ptrTarget`), whatever `stdout`
  later holds.
* `PtrArm` is satisfiable: `ptrArm_witness`, in a concrete link, activation
  and memory, for the read of a pointer variable `sp` whose bytes hold the
  fragments of a pointer to a block shared with an address, through
  `PtrArm.ofPtrVal` (an actual `RV`, the frame and metadata carried, the
  value's block shared). The link has no unit, so the arm is a local's
  read, not `stdout`'s.
-/

namespace VerifiedCC.Logic.VCG.Examples.ZeroPtrAsgEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run VerifiedCC.Logic.VCG.Examples.ZeroPtrEx

/-- A pointer to an object of type `p`. -/
abbrev opT (p : QualType) : QualType := .mk (.pointer p) {} none

theorem access_op {L : Linked} (hT : L.target = .x86_64_linux) (es : Array EnumInfo) (c : CompositeId) :
    accessOf L.target es (opT (.mk (.composite c) {} none)) = some (.ptr, 8) := by rw [hT]; rfl

/-! ### nauty.c:366, `tcp = tcnode0.next;` -/

/-- `tcnode0.next`: member `i` of the static struct `tcnode0` (of type `sT`),
a pointer to a structure `c`. -/
abbrev nextLv (sT : QualType) (cs : CompositeId) (i : Nat) (c : CompositeId) : Ast.Expr :=
  .mk (.member (.mk (.var (.global "tcnode0" none)) sT .lvalue default) cs i) (opT (.mk (.composite c) {} none))
    .lvalue default

/-- `tcp = tcnode0.next`. -/
abbrev asg366 (sT : QualType) (cs : CompositeId) (i : Nat) (c : CompositeId) : Ast.Expr :=
  .mk (.assign (.mk (.var (.local "tcp")) (opT (.mk (.composite c) {} none)) .lvalue default)
    (.mk (.conv .lvalue (nextLv sT cs i c) false false []) (opT (.mk (.composite c) {} none)) .rvalue default))
    (opT (.mk (.composite c) {} none)) .rvalue default

theorem good_next {X : Ctx} {m : Mem} {sT : QualType} {cs : CompositeId} {i : Nat} {c : CompositeId} {p : Ptr}
    (h : locVal X m (nextLv sT cs i c) = some p) : Good X m (nextLv sT cs i c) :=
  .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl, by simp [h]⟩))))

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {sT : QualType} {cs : CompositeId} {i : Nat} {c : CompositeId} {b off : Nat} {ps : PtrSub}

/-- **`tcp = tcnode0.next;`**, `tcnode0.next`'s bytes zero bytes: the slot
`tcp` takes the null pointer, on the heap-mode frame. -/
example (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB true L m₀ A S M) {s : Slot}
    (hl : look S "tcp" = some s) (hlay : s.lay = .ptr) (hvf : volFree ⟨L, A⟩ (nextLv sT cs i c) = true)
    (hloc : locVal ⟨L, A⟩ M (nextLv sT cs i c) = some (.blk b off ps)) (hcell : ZeroCell M b off 8)
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (asg366 sT cs i c)) k A stk M, log))
    (h : FrB true L m₀ A (upd S "tcp" (.ptr (.addr 0))) (storePtrMem M.bumpAmb s.b 0 (.addr 0)) →
      HeapFrame M (storePtrMem M.bumpAmb s.b 0 (.addr 0)) [s.b] →
      I (.stmt .null k A stk (storePtrMem M.bumpAmb s.b 0 (.addr 0)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storePtrMem M.bumpAmb s.b 0 (.addr 0)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (asg366 sT cs i c)) k A stk M, log) :=
  reach_vcg_asgZeroPtr hIK hF hl hlay ⟨rfl, access_op hT _ c⟩ rfl (access_op hT _ c) hvf (good_next hloc) hloc
    hcell hK hI h

end

/-! ### The read bumps the ambiguity counter -/

section
variable {M M' : Mem} {b off al : Nat} {ps : PtrSub}

/-- Every outcome of the object pointer read of zero bytes is the null
pointer, in the memory with `ambNext` bumped. -/
example (hc : ZeroCell M b off al) (hn : NoZeroAddr M) {b' off' : Nat} {v : Val}
    (hl : M.LoadV .ptr al (.blk b off ps) b' off' M' v) :
    M' = M.bumpAmb ∧ M'.ambNext = M.ambNext + 1 ∧ v = .ptr (.addr 0) := by
  obtain ⟨-, -, rfl, p, rfl, hp⟩ := loadV_intPtr_inv hc.intCell hl
  rw [intToPtr_zeroBytes hn hp]
  exact ⟨rfl, rfl, rfl⟩

/-- So is the read's step in the expression: `tcnode0.next`'s value. -/
example {L : Linked} {A : Act} {sT : QualType} {cs : CompositeId} {i : Nat} {c : CompositeId}
    (hz : ZPtr ⟨L, A⟩ M (nextLv sT cs i c) b off al (List.replicate 8 0)) (hn : NoZeroAddr M) {k r' : RExpr}
    (hk : PE ⟨L, A⟩ M (nextLv sT cs i c) k)
    (hr : Red ⟨L, A⟩ (.op (.conv .lvalue (nextLv sT cs i c) false false []) (opT (.mk (.composite c) {} none)) [k])
      M r' M') :
    M' = M.bumpAmb ∧ ∃ fp, r' = .val (.ptr (.addr 0)) fp :=
  let ⟨h₁, _, fp, hp, h₂, _⟩ := hz.red_node hk hr; ⟨h₁, fp, intToPtr_zeroBytes hn hp ▸ h₂⟩

end

/-! ### nauty.c:393, `outfile = (options->outfile == NULL ? stdout : options->outfile);` -/

/-- `FILE *`, the type of `outfile`, `stdout` and the conditional. -/
abbrev fileT (f : CompositeId) : QualType := opT (.mk (.composite f) {} none)

/-- `options->outfile`: member 7 of `*options` (composite `oc`, `optionblk`). -/
abbrev outLv (oT : QualType) (oc : CompositeId) (f : CompositeId) : Ast.Expr :=
  .mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var (.local "options")) (opT oT) .lvalue default) false false [])
    (opT oT) .rvalue default) false) oT .lvalue default) oc 7) (fileT f) .lvalue default

/-- `stdout`'s value. -/
abbrev stdoutE (f : CompositeId) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.global "stdout" none)) (fileT f) .lvalue default) false false []) (fileT f)
    .rvalue default

/-- `options->outfile`'s value. -/
abbrev outRd (oT : QualType) (oc f : CompositeId) : Ast.Expr :=
  .mk (.conv .lvalue (outLv oT oc f) false false []) (fileT f) .rvalue default

/-- The statement's expression. -/
abbrev asg393 (oT : QualType) (oc f : CompositeId) : Ast.Expr :=
  .mk (.assign (.mk (.var (.global "outfile" none)) (fileT f) .lvalue default)
    (.mk (.cond (zcE (outLv oT oc f) false false [] (fileT f) .rvalue default (nullE (fileT f)) false intT .rvalue
      default) (stdoutE f) (outRd oT oc f)) (fileT f) .rvalue default)) (fileT f) .rvalue default

theorem null_op {X : Ctx} {m : Mem} (f : CompositeId) : ptrVal X m (nullE (fileT f)) = some (.addr 0) :=
  pv_nullPtr rfl (pv_null rfl rfl)

theorem good_out {X : Ctx} {m : Mem} {oT : QualType} {oc f : CompositeId} {p : Ptr}
    (h : locVal X m (outLv oT oc f) = some p) : Good X m (outLv oT oc f) :=
  .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl, by simp [h]⟩))))

/-- **The bytes of `DEFAULTOPTIONS_GRAPH(options)`** (nauty.h:1224) as lvcc
lays the initialiser down: `defaultptn` (offset 16) is `TRUE`,
`linelength` (24) `CONSOLWIDTH` (78), `tc_level` (88) 100,
`maxinvarlevel` (96) 1, `dispatch` (104) the pointer `&dispatch_graph`
(the 8 fragments of `.blk bdg 0 .whole`), and every other byte, `outfile`'s
eight at offset 32 included, zero. -/
def defaultOptBytes (bdg : BlockId) (i : Nat) : AByte :=
  if i = 16 then .int 1 else if i = 24 then .int 78 else if i = 88 then .int 100 else if i = 96 then .int 1
  else if 104 ≤ i ∧ i < 112 then .frag (.blk bdg 0 .whole) (i - 104) else .int 0

/-- A live, writable, unshared block of `optionblk`'s size and alignment
holding those bytes. -/
def defaultOptBlk (bdg : BlockId) : Block where
  size := 128
  align := 8
  contents := defaultOptBytes bdg
  alive := true
  addr := none
  exposed := false
  born := 0
  died := none
  kind := .object true
  owner := .unit
  ty := .unknown

/-- **The condition's premise, discharged**: in a memory holding
`DEFAULTOPTIONS_GRAPH`'s bytes in block `bo`, `options->outfile`'s 8
bytes (offset 32, alignment 8) are integer zero bytes. -/
theorem defaultOpt_zeroCell {M : Mem} {bo bdg : BlockId} (hb : M.blocks bo = some (defaultOptBlk bdg)) :
    ZeroCell M bo 32 8 :=
  ⟨_, hb, by simp [ReadOK, defaultOptBlk, Block.isObject, BlkAligned, blockVolFree, tyVolFree], rfl⟩

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {oT : QualType} {oc f : CompositeId} {ob bo bdg : BlockId} {ps : PtrSub} {Out : Ptr → Mem → Prop}
  {bf : BlockId} {blkf : Block}

/-- **`outfile = (options->outfile == NULL ? stdout : options->outfile);`**
with `options` pointing at a block holding `DEFAULTOPTIONS_GRAPH`'s bytes:
the condition's premise is discharged from that block, so `stdout` is
evaluated (the named premise `PtrArm`, its outcomes `Out`), and `outfile`
takes the pointer the arm returns; the continuation must cover every pair
`Out` admits. -/
example (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB true L m₀ A S M)
    (hgr : refBlock ⟨L, A⟩ (.global "outfile" none) = some ob)
    (hgvf : volFree ⟨L, A⟩ (.mk (.var (.global "outfile" none)) (fileT f) .lvalue default) = true)
    (hsl : SlotAt M ob 0 8 8) (hobj : ∀ s ∈ flat S, s.b = ob → ∃ n al, s.lay = .obj n al) (hKob : ¬ K ob)
    (hvf : volFree ⟨L, A⟩ (outLv oT oc f) = true)
    (hloc : locVal ⟨L, A⟩ M (outLv oT oc f) = some (.blk bo 32 ps))
    (hbo : M.blocks bo = some (defaultOptBlk bdg))
    (hArm : PtrArm L A K S (M.bumpAmb.observe (.addr 0) (.addr 0) true) (stdoutE f) Out)
    (hI : I (.stmt (.expr (asg393 oT oc f)) k A stk M, log))
    (h : ∀ v mf, Out v mf → ∀ cs,
      FrB true L (setMem (addCons m₀ cs) ob 0 (ptrFrags v)) A S (setMem mf ob 0 (ptrFrags v)) →
      HeapFrame M (setMem mf ob 0 (ptrFrags v)) [ob] → I (.stmt .null k A stk (setMem mf ob 0 (ptrFrags v)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (setMem mf ob 0 (ptrFrags v)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (asg393 oT oc f)) k A stk M, log) :=
  reach_vcg_asgCondZeroPtr hIK hF hgr rfl hgvf (access_op hT _ f) hsl hobj hKob rfl (access_op hT _ f) hvf
    (good_out hloc) hloc (.zero (defaultOpt_zeroCell hbo)) (null_op f) rfl hArm hI h

/-- **The same statement with the `stdout` arm discharged**
(`PtrArm.ofVar`): `stdout`'s block `so` holds a pointer cell of value
`.blk bf 0 .whole`, `bf` a block of the frame's entry memory `m₀`, shared
there with an address, so in `M` (`ChainB.blocks_lt`). The arm leaves the
memory as it is, so the continuation runs at `setMem (M.bumpAmb.observe …)
ob 0 …`. -/
example (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB true L m₀ A S M)
    (hgr : refBlock ⟨L, A⟩ (.global "outfile" none) = some ob)
    (hgvf : volFree ⟨L, A⟩ (.mk (.var (.global "outfile" none)) (fileT f) .lvalue default) = true)
    (hsl : SlotAt M ob 0 8 8) (hobj : ∀ s ∈ flat S, s.b = ob → ∃ n al, s.lay = .obj n al) (hKob : ¬ K ob)
    (hvf : volFree ⟨L, A⟩ (outLv oT oc f) = true)
    (hloc : locVal ⟨L, A⟩ M (outLv oT oc f) = some (.blk bo 32 ps))
    (hbo : M.blocks bo = some (defaultOptBlk bdg)) {so : BlockId}
    (hso : refBlock ⟨L, A⟩ (.global "stdout" none) = some so) (hsv : declVol ⟨L, A⟩ (.global "stdout" none) = false)
    (hc : ptrCellAt M so 0 8 = some (.blk bf 0 .whole)) (hlt : bf < m₀.next) (hbf : m₀.blocks bf = some blkf)
    (hsh : blkf.shared = true) (hadr : blkf.addr.isSome = true)
    (hI : I (.stmt (.expr (asg393 oT oc f)) k A stk M, log))
    (h : ∀ cs, FrB true L (setMem (addCons m₀ cs) ob 0 (ptrFrags (.blk bf 0 .whole))) A S
        (setMem (M.bumpAmb.observe (.addr 0) (.addr 0) true) ob 0 (ptrFrags (.blk bf 0 .whole))) →
      HeapFrame M (setMem (M.bumpAmb.observe (.addr 0) (.addr 0) true) ob 0 (ptrFrags (.blk bf 0 .whole))) [ob] →
      I (.stmt .null k A stk (setMem (M.bumpAmb.observe (.addr 0) (.addr 0) true) ob 0
        (ptrFrags (.blk bf 0 .whole))), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (setMem (M.bumpAmb.observe (.addr 0) (.addr 0) true) ob 0
        (ptrFrags (.blk bf 0 .whole))), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (asg393 oT oc f)) k A stk M, log) :=
  reach_vcg_asgCondZeroPtr hIK hF hgr rfl hgvf (access_op hT _ f) hsl hobj hKob rfl (access_op hT _ f) hvf
    (good_out hloc) hloc (.zero (defaultOpt_zeroCell hbo)) (null_op f) rfl
    (PtrArm.ofVar hso rfl hsv (access_op hT _ f) hc fun b₀ hb => by
      rcases hb with ⟨o, s, he⟩ | ⟨_, _, _, _, he, -⟩ <;> cases he
      exact ⟨blkf, (hF.base.chain.blocks_lt hlt).trans hbf, hsh, hadr⟩) hI
    (by rintro _ _ ⟨rfl, rfl⟩; exact h)

/-- `stdout` as an lvalue. -/
abbrev stdoutLv (f : CompositeId) : Ast.Expr := .mk (.var (.global "stdout" none)) (fileT f) .lvalue default

/-- **The same statement, `stdout` holding the integer bytes `ns`**
(`PtrArm.ofInts`; the environment may start it so, `C.EnvBytes`): the
arm's outcomes are each conversion `v` of the bytes' value, in `M₁.bumpAmb`,
`M₁` the memory after the condition. The continuation runs at exactly
`setMem M₁.bumpAmb ob 0 (ptrFrags v)`: the arm's bump is kept. -/
example (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB true L m₀ A S M)
    (hgr : refBlock ⟨L, A⟩ (.global "outfile" none) = some ob)
    (hgvf : volFree ⟨L, A⟩ (.mk (.var (.global "outfile" none)) (fileT f) .lvalue default) = true)
    (hsl : SlotAt M ob 0 8 8) (hobj : ∀ s ∈ flat S, s.b = ob → ∃ n al, s.lay = .obj n al) (hKob : ¬ K ob)
    (hvf : volFree ⟨L, A⟩ (outLv oT oc f) = true)
    (hloc : locVal ⟨L, A⟩ M (outLv oT oc f) = some (.blk bo 32 ps))
    (hbo : M.blocks bo = some (defaultOptBlk bdg)) {so : BlockId} {ns : List (BitVec 8)}
    (hso : refBlock ⟨L, A⟩ (.global "stdout" none) = some so) (hsvf : volFree ⟨L, A⟩ (stdoutLv f) = true)
    (hcs : IntCell M so 0 8 ns)
    (hI : I (.stmt (.expr (asg393 oT oc f)) k A stk M, log))
    (h : ∀ v, IntToPtr (M.bumpAmb.observe (.addr 0) (.addr 0) true) (BitVec.ofNat 64 (natOfBytes ns)) v → ∀ cs,
      FrB true L (setMem (addCons m₀ cs) ob 0 (ptrFrags v)) A S
        (setMem (M.bumpAmb.observe (.addr 0) (.addr 0) true).bumpAmb ob 0 (ptrFrags v)) →
      HeapFrame M (setMem (M.bumpAmb.observe (.addr 0) (.addr 0) true).bumpAmb ob 0 (ptrFrags v)) [ob] →
      I (.stmt .null k A stk (setMem (M.bumpAmb.observe (.addr 0) (.addr 0) true).bumpAmb ob 0 (ptrFrags v)), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null k A stk (setMem (M.bumpAmb.observe (.addr 0) (.addr 0) true).bumpAmb ob 0 (ptrFrags v)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (asg393 oT oc f)) k A stk M, log) := by
  obtain ⟨_, hF₁⟩ := hF.bumpAmb.observed (Observed.observe_obsCon (p := .addr 0) (q := .addr 0)
    (by simpa using ObsCon.addr (m := M.bumpAmb) (x := 0) (y := 0)))
  have hz : ZPtr ⟨L, A⟩ (M.bumpAmb.observe (.addr 0) (.addr 0) true) (stdoutLv f) so 0 8 ns :=
    ⟨rfl, access_op hT _ f, hsvf, .inr (.inl ⟨_, _, _, rfl, by simp [hso]⟩), ⟨.whole, by simp [locVal, hso]⟩,
      hcs, hF₁.base.ok⟩
  exact reach_vcg_asgCondZeroPtr hIK hF hgr rfl hgvf (access_op hT _ f) hsl hobj hKob rfl (access_op hT _ f) hvf
    (good_out hloc) hloc (.zero (defaultOpt_zeroCell hbo)) (null_op f) rfl (PtrArm.ofInts hz) hI
    (by rintro v _ ⟨hv, rfl⟩; exact h v hv)

/-- `PtrArm.ofVar` for a cell holding the null pointer: it names no block,
and `amb` holds by default. -/
example (hT : L.target = .x86_64_linux) {M₁ : Mem} {so : BlockId}
    (hso : refBlock ⟨L, A⟩ (.global "stdout" none) = some so) (hsv : declVol ⟨L, A⟩ (.global "stdout" none) = false)
    (hc : ptrCellAt M₁ so 0 8 = some (.addr 0)) :
    PtrArm L A K S M₁ (stdoutE f) (fun p mf => p = .addr 0 ∧ mf = M₁) :=
  PtrArm.ofVar hso rfl hsv (access_op hT _ f) hc fun b₀ hb => by
    rcases hb with ⟨o, s, he⟩ | ⟨_, _, _, _, he, -⟩ <;> cases he

/-- `PtrArm.ofVar` for a cell holding an ambiguous pointer: both its
blocks shared with an address, and its join (`AmbJoin`) the caller's. -/
example (hT : L.target = .x86_64_linux) {M₁ : Mem} {so b₁ b₂ : BlockId} {j : Nat}
    (hso : refBlock ⟨L, A⟩ (.global "stdout" none) = some so) (hsv : declVol ⟨L, A⟩ (.global "stdout" none) = false)
    (hc : ptrCellAt M₁ so 0 8 = some (.amb b₁ b₂ j .whole))
    (hsh : ∀ b₀, PtrBlock (.amb b₁ b₂ j .whole) b₀ →
      ∃ blk₀, M₁.blocks b₀ = some blk₀ ∧ blk₀.shared = true ∧ blk₀.addr.isSome = true)
    (hamb : AmbJoin M₁ (BytesAmb (ptrFrags (.amb b₁ b₂ j .whole)))) :
    PtrArm L A K S M₁ (stdoutE f) (fun p mf => p = .amb b₁ b₂ j .whole ∧ mf = M₁) :=
  PtrArm.ofVar hso rfl hsv (access_op hT _ f) hc hsh hamb

/-- The condition is `==`, so its value over the null pointer is 1: the
`stdout` arm. -/
example : zcmp .eq = 1 := zcmp_eq

/-- The condition's comparison, its operands done, after the read's bump:
exactly `M.bumpAmb` with the observation recorded, `ambNext` one more than
`M`'s. -/
example {f₁ f₂ : Footprint} (h₁ : Reads f₁) (h₂ : Reads f₂) {r' : RExpr} {M' : Mem}
    (hr : Red ⟨L, A⟩ (.op (.cmp .eq .pointer (outRd oT oc f) (nullE (fileT f)) false) intT
      [.val (.ptr (.addr 0)) f₁, .val (.ptr (.addr 0)) f₂]) M.bumpAmb r' M') :
    (∃ fp, r' = .val (.int 1) fp) ∧ M' = M.bumpAmb.observe (.addr 0) (.addr 0) true ∧ M'.ambNext = M.ambNext + 1 := by
  obtain ⟨fp, rfl, -, rfl⟩ := red_zcmp (.inl rfl) (.val h₁) (.ptr (null_op f) h₂) (null_op f) hr
  exact ⟨⟨fp, rfl⟩, rfl, rfl⟩

end

/-! ### `stdout`'s target at startup, and its address kept -/

theorem wholePtr_ptrFrags (p : Ptr) : Mem.wholePtr (ptrFrags p) = some p := by
  simp [Mem.wholePtr, ptrFrags, List.range_succ]

/-- **At startup, the block a `stdout` holding a whole pointer points to
is shared with an address** (`InitMem`): `stdout`'s block `so` is the
environment's, so the environment reaches it (`ExportReach.env`) and the
block of the pointer it holds (`ExportReach.word`); that block exists
(`InitMem.envBytes`: the environment's bytes are integers or whole
pointers to blocks), is shared (`InitMem.sharedIff`), and has its address
(`InitMem.revealed`). -/
theorem initMem_stdoutTarget {L : Linked} {ms : Mem} (hI : InitMem L ms) {so bf : BlockId} {blk : Block}
    {off : Nat} (hb : ms.blocks so = some blk) (hown : blk.owner = .env) (hobj : blk.isObject = true)
    (hsz : 8 ≤ blk.size) (hc : Mem.getBytes blk 0 8 = ptrFrags (.blk bf off .whole)) :
    ∃ blk₀, ms.blocks bf = some blk₀ ∧ blk₀.shared = true ∧ blk₀.addr.isSome = true := by
  have hc0 : blk.contents 0 = .frag (.blk bf off .whole) 0 := by
    have := congrArg (fun l : List AByte => l[0]?) hc
    simpa [Mem.getBytes, ptrFrags] using this
  rcases hI.envBytes so blk hb hown hobj 0 (by omega) with ⟨v, hv⟩ | ⟨j, b, o, tb, hj, -, -, hg, htb, -⟩
  · rw [hc0] at hv; cases hv
  · obtain rfl : j = 0 := by omega
    have hb' : b = bf := by
      have := congrArg (fun l : List AByte => l[0]?) hg
      simp [Mem.getBytes, hc0] at this
      exact this.1.symm
    subst hb'
    have hr : ExportReach L ms b :=
      .word (.env hb hown) hb hsz ⟨_, by rw [hc]; exact wholePtr_ptrFrags _, .inl ⟨off, .whole, rfl⟩⟩
    have hs : tb.shared = true := (hI.sharedIff b tb htb).2 hr
    exact ⟨tb, htb, hs, by rw [hI.revealed b tb htb, hs]⟩

/-- **So the target's address holds in every state reached** from the
startup state through changes of memory that keep `K` (`ikeep_ptrTarget`),
for any `K`. Its sharing is carried within a call by the frame
(`ChainB.blocks_lt`, as in the `PtrArm.ofVar` example above). -/
example {L : Linked} {ms : Mem} (hI : InitMem L ms) {so bf : BlockId} {blk : Block} {off : Nat} {K : BlockId → Prop}
    (hb : ms.blocks so = some blk) (hown : blk.owner = .env) (hobj : blk.isObject = true) (hsz : 8 ≤ blk.size)
    (hc : Mem.getBytes blk 0 8 = ptrFrags (.blk bf off .whole)) :
    ∃ a, IKeep (fun c => ∀ m, memOf c.1 = some m → ∃ blk, m.blocks bf = some blk ∧ blk.addr = some a) K ∧
      ∀ m, memOf (.wait [] ms) = some m → ∃ blk, m.blocks bf = some blk ∧ blk.addr = some a := by
  obtain ⟨blk₀, hb₀, -, ha⟩ := initMem_stdoutTarget hI hb hown hobj hsz hc
  obtain ⟨a, ha'⟩ := Option.isSome_iff_exists.mp ha
  refine ⟨a, ikeep_ptrTarget bf a, ?_⟩
  intro m hm
  cases hm
  exact ⟨blk₀, hb₀, ha'⟩

/-! ### nauty.c:393 in the frontend's tree, `options->outfile` holding a stored `.addr 0` -/

/-- `FILE`, as the frontend spells it (composite 6). -/
abbrev fileQ : QualType := .mk (.composite 6) {} (some "FILE")

/-- `optionblk`, as the frontend spells it (composite 40). -/
abbrev optQ : QualType := .mk (.composite 40) {} (some "optionblk")

/-- A pointer to `q`. -/
abbrev pT (q : QualType) : QualType := .mk (.pointer q) {} none

/-- `options->outfile`, in the frontend's form: member 7 of `*options`. -/
abbrev outLvN (l₁ l₂ : SrcPos) : Ast.Expr :=
  .mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var (.local "options")) (pT optQ) .lvalue l₁) false false [])
    (pT optQ) .rvalue l₁) false) optQ .lvalue l₂) 40 7) (pT fileQ) .lvalue l₂

/-- `NULL` converted to `FILE *`, in the frontend's form. -/
abbrev nullN (l : SrcPos) : Ast.Expr :=
  .mk (.conv .nullToPointer (.mk (.conv .nullToPointer (.mk (.intConst 0) intT .rvalue l) true false [])
    vpT .rvalue l) false false []) (pT fileQ) .rvalue l

/-- `stdout`'s value, in the frontend's form. -/
abbrev stdoutN (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.global "stdout" none)) (pT fileQ) .lvalue l) false false []) (pT fileQ) .rvalue l

/-- `outfile = (options->outfile == NULL ? stdout : options->outfile)`, in
the frontend's form, over source positions `l₀ … l₉` (some nodes sharing
one, as the frontend gives a conversion its operand's position). -/
abbrev asg393N (l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ : SrcPos) : Ast.Expr :=
  .mk (.assign (.mk (.var (.global "outfile" none)) (pT fileQ) .lvalue l₀)
    (.mk (.cond (zcE (outLvN l₁ l₂) false false [] (pT fileQ) .rvalue l₂ (nullN l₃) false intT .rvalue l₄)
      (stdoutN l₅) (.mk (.conv .lvalue (outLvN l₆ l₇) false false []) (pT fileQ) .rvalue l₇)) (pT fileQ) .rvalue l₈))
    (pT fileQ) .rvalue l₉

/-- `nauty`'s statement 46 in the frontend's tree of nauty.c
(`TrackerTheorems.NautyCanonIO.nauty`, function 355). -/
def stmt393 : Option Stmt :=
  match TrackerTheorems.NautyCanonIO.nauty.functions[355]? with
  | some d => if d.symbol = "nauty" then
      match d.body with
      | some b => match b.body with
        | .block _ ss => ss[46]?
        | _ => none
      | none => none
    else none
  | none => none

set_option maxRecDepth 200000 in
/-- **The frontend's nauty.c:393 is `asg393N ..`**: the tree compared in
full, the expression types and composite ids included, for some source
positions (existential; some nodes share one). The composites' layout is
`optionblk_layout`'s. -/
theorem stmt393_eq : ∃ l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ : SrcPos,
    stmt393 = some (.expr (asg393N l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉)) :=
  ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩

/-- **The frozen `optionblk`'s layout** (composite 40 of the frontend's
nauty.c): 128 bytes, alignment 8, its member 7 `outfile`, of type
`FILE *`, at offset 32 and alignment 8, the cell `outOptBlk` and
`outOpt_cell` place (offset 32, alignment 8) in a block of that size and
alignment. -/
theorem optionblk_layout : ∃ d, TrackerTheorems.NautyCanonIO.nauty.composites[40]? = some d ∧
    d.size = 128 ∧ d.align = 8 ∧ ∃ mb, d.members[7]? = some mb ∧ mb.name = some "outfile" ∧
      mb.type = pT fileQ ∧ mb.offset = 32 ∧ mb.align = 8 :=
  ⟨_, rfl, rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

/-- `DEFAULTOPTIONS_GRAPH`'s bytes (`defaultOptBytes`) with `outfile`'s
eight (offset 32) the whole fragments of `.addr 0`, as a store of `NULL`
into `options->outfile` leaves them. -/
def outOptBytes (bdg : BlockId) (i : Nat) : AByte :=
  if 32 ≤ i ∧ i < 40 then .frag (.addr 0) (i - 32) else defaultOptBytes bdg i

/-- `defaultOptBlk` holding those bytes. -/
def outOptBlk (bdg : BlockId) : Block := { defaultOptBlk bdg with contents := outOptBytes bdg }

theorem getBytes_outOpt (bdg : BlockId) : Mem.getBytes (outOptBlk bdg) 32 8 = ptrFrags (.addr 0) := by
  simp [Mem.getBytes, outOptBlk, outOptBytes, ptrFrags, List.range_succ]

/-- **The condition's premise, discharged, for the stored form**: in a
memory holding `outOptBlk` in block `bo`, `options->outfile`'s cell
(offset 32, alignment 8) is the whole null pointer. -/
theorem outOpt_cell {M : Mem} {bo bdg : BlockId} (hb : M.blocks bo = some (outOptBlk bdg)) :
    ptrCellAt M bo 32 8 = some (.addr 0) := by
  have hok : ReadOK (outOptBlk bdg) 32 8 8 := by
    simp [ReadOK, outOptBlk, defaultOptBlk, Block.isObject, BlkAligned, blockVolFree, tyVolFree]
  simp only [ptrCellAt, hb, hok, ite_true, getBytes_outOpt]
  exact wholePtr_ptrFrags _

theorem access_pF {L : Linked} (hT : L.target = .x86_64_linux) (es : Array EnumInfo) :
    accessOf L.target es (pT fileQ) = some (.ptr, 8) := by rw [hT]; rfl

theorem good_outN {X : Ctx} {m : Mem} {l₁ l₂ : SrcPos} {p : Ptr} (h : locVal X m (outLvN l₁ l₂) = some p) :
    Good X m (outLvN l₁ l₂) :=
  .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl, by simp [h]⟩))))

/-- The stored form's read is pure: the memory after it is `M` itself. -/
example {M : Mem} {bo bdg : BlockId} (hb : M.blocks bo = some (outOptBlk bdg)) : NullCell M bo 32 8 M :=
  .addr (outOpt_cell hb)

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {ob bo bdg : BlockId} {ps : PtrSub} {bf : BlockId} {blkf : Block} {l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ : SrcPos}

/-- **The frontend's nauty.c:393 with `options->outfile` holding the
whole fragments of `.addr 0`** (`outOptBlk`) and the `stdout` arm
discharged by `PtrArm.ofVar` (as above): the test's read is pure, so the
arm starts from `M.observe …` and the continuation runs at exactly
`setMem (M.observe (.addr 0) (.addr 0) true) ob 0 …`, with no bump. -/
example (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB true L m₀ A S M)
    (hgr : refBlock ⟨L, A⟩ (.global "outfile" none) = some ob)
    (hgvf : volFree ⟨L, A⟩ (.mk (.var (.global "outfile" none)) (pT fileQ) .lvalue l₀) = true)
    (hsl : SlotAt M ob 0 8 8) (hobj : ∀ s ∈ flat S, s.b = ob → ∃ n al, s.lay = .obj n al) (hKob : ¬ K ob)
    (hvf : volFree ⟨L, A⟩ (outLvN l₁ l₂) = true)
    (hloc : locVal ⟨L, A⟩ M (outLvN l₁ l₂) = some (.blk bo 32 ps))
    (hbo : M.blocks bo = some (outOptBlk bdg)) {so : BlockId}
    (hso : refBlock ⟨L, A⟩ (.global "stdout" none) = some so) (hsv : declVol ⟨L, A⟩ (.global "stdout" none) = false)
    (hc : ptrCellAt M so 0 8 = some (.blk bf 0 .whole)) (hlt : bf < m₀.next) (hbf : m₀.blocks bf = some blkf)
    (hsh : blkf.shared = true) (hadr : blkf.addr.isSome = true)
    (hI : I (.stmt (.expr (asg393N l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉)) k A stk M, log))
    (h : ∀ cs, FrB true L (setMem (addCons m₀ cs) ob 0 (ptrFrags (.blk bf 0 .whole))) A S
        (setMem (M.observe (.addr 0) (.addr 0) true) ob 0 (ptrFrags (.blk bf 0 .whole))) →
      HeapFrame M (setMem (M.observe (.addr 0) (.addr 0) true) ob 0 (ptrFrags (.blk bf 0 .whole))) [ob] →
      I (.stmt .null k A stk (setMem (M.observe (.addr 0) (.addr 0) true) ob 0 (ptrFrags (.blk bf 0 .whole))), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null k A stk (setMem (M.observe (.addr 0) (.addr 0) true) ob 0 (ptrFrags (.blk bf 0 .whole))), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (asg393N l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉)) k A stk M, log) :=
  reach_vcg_asgCondZeroPtr hIK hF hgr rfl hgvf (access_pF hT _) hsl hobj hKob rfl (access_pF hT _) hvf
    (good_outN hloc) hloc (.addr (outOpt_cell hbo)) (pv_nullPtr rfl (pv_null rfl rfl)) rfl
    (PtrArm.ofVar hso rfl hsv (access_pF hT _) hc fun b₀ hb => by
      rcases hb with ⟨o, s, he⟩ | ⟨_, _, _, _, he, -⟩ <;> cases he
      exact ⟨blkf, (hF.base.chain.blocks_lt hlt).trans hbf, hsh, hadr⟩) hI
    (by rintro _ _ ⟨rfl, rfl⟩; exact h)

/-- **The same statement, `stdout` holding the integer bytes `ns`**
(`PtrArm.ofInts`): the test's read is pure and the arm's read bumps the
ambiguity counter once, so the continuation runs, for each conversion `v`
of the bytes' value, at exactly
`setMem (M.observe (.addr 0) (.addr 0) true).bumpAmb ob 0 (ptrFrags v)`. -/
example (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB true L m₀ A S M)
    (hgr : refBlock ⟨L, A⟩ (.global "outfile" none) = some ob)
    (hgvf : volFree ⟨L, A⟩ (.mk (.var (.global "outfile" none)) (pT fileQ) .lvalue l₀) = true)
    (hsl : SlotAt M ob 0 8 8) (hobj : ∀ s ∈ flat S, s.b = ob → ∃ n al, s.lay = .obj n al) (hKob : ¬ K ob)
    (hvf : volFree ⟨L, A⟩ (outLvN l₁ l₂) = true)
    (hloc : locVal ⟨L, A⟩ M (outLvN l₁ l₂) = some (.blk bo 32 ps))
    (hbo : M.blocks bo = some (outOptBlk bdg)) {so : BlockId} {ns : List (BitVec 8)}
    (hso : refBlock ⟨L, A⟩ (.global "stdout" none) = some so)
    (hsvf : volFree ⟨L, A⟩ (.mk (.var (.global "stdout" none)) (pT fileQ) .lvalue l₅) = true)
    (hcs : IntCell M so 0 8 ns)
    (hI : I (.stmt (.expr (asg393N l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉)) k A stk M, log))
    (h : ∀ v, IntToPtr (M.observe (.addr 0) (.addr 0) true) (BitVec.ofNat 64 (natOfBytes ns)) v → ∀ cs,
      FrB true L (setMem (addCons m₀ cs) ob 0 (ptrFrags v)) A S
        (setMem (M.observe (.addr 0) (.addr 0) true).bumpAmb ob 0 (ptrFrags v)) →
      HeapFrame M (setMem (M.observe (.addr 0) (.addr 0) true).bumpAmb ob 0 (ptrFrags v)) [ob] →
      I (.stmt .null k A stk (setMem (M.observe (.addr 0) (.addr 0) true).bumpAmb ob 0 (ptrFrags v)), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null k A stk (setMem (M.observe (.addr 0) (.addr 0) true).bumpAmb ob 0 (ptrFrags v)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (asg393N l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉)) k A stk M, log) := by
  obtain ⟨_, hF₁⟩ := hF.observed (Observed.observe_obsCon (p := .addr 0) (q := .addr 0)
    (by simpa using ObsCon.addr (m := M) (x := 0) (y := 0)))
  have hz : ZPtr ⟨L, A⟩ (M.observe (.addr 0) (.addr 0) true) (.mk (.var (.global "stdout" none)) (pT fileQ)
      .lvalue l₅) so 0 8 ns :=
    ⟨rfl, access_pF hT _, hsvf, .inr (.inl ⟨_, _, _, rfl, by simp [hso]⟩), ⟨.whole, by simp [locVal, hso]⟩,
      hcs, hF₁.base.ok⟩
  exact reach_vcg_asgCondZeroPtr hIK hF hgr rfl hgvf (access_pF hT _) hsl hobj hKob rfl (access_pF hT _) hvf
    (good_outN hloc) hloc (.addr (outOpt_cell hbo)) (pv_nullPtr rfl (pv_null rfl rfl)) rfl (PtrArm.ofInts hz) hI
    (by rintro v _ ⟨hv, rfl⟩; exact h v hv)

end

/-! ### `PtrArm` is satisfiable: a concrete witness -/

/-- A link with no unit. -/
def L0 : Linked := { target := .x86_64_linux, units := [], profile := fun _ => default }

/-- An activation whose local `sp` is block 0. -/
def A0 : Act where
  unit := 0
  fn := default
  body := default
  locals x := if x = "sp" then some 0 else none
  va := none

/-- Block 0: the local `sp`, 8 bytes holding the fragments of a pointer to
block 1. -/
def spBlk : Block where
  size := 8
  align := 8
  contents := fun i => .frag (.blk 1 0 .whole) i
  alive := true
  addr := none
  exposed := false
  born := 0
  died := none
  kind := .object true
  owner := .unit
  ty := .unknown

/-- Block 1: an object shared with the environment, with an address (as
glibc's `_IO_2_1_stdout_` is to a unit that names it). -/
def fileBlk : Block where
  size := 216
  align := 8
  contents := fun _ => .int 0
  alive := true
  addr := some 4096
  exposed := true
  born := 0
  died := none
  shared := true
  kind := .object true
  owner := .env
  ty := .unknown

/-- The memory with those two blocks. -/
def M0 : Mem where
  blocks := fun b => if b = 0 then some spBlk else if b = 1 then some fileBlk else none
  next := 2
  clock := 0
  ambRep := id
  vaSlots := fun _ _ => none
  vaLive := fun _ _ => false
  retMasks := []
  handoffViews := []

/-- `sp`'s value, a `FILE *` read from a pointer variable. -/
abbrev spE (f : CompositeId) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "sp")) (fileT f) .lvalue default) false false []) (fileT f) .rvalue default

theorem ptrVal_spE (f : CompositeId) : ptrVal ⟨L0, A0⟩ M0 (spE f) = some (.blk 1 0 .whole) := by
  rfl

/-- **`PtrArm` holds of a concrete arm**: the read of the pointer variable
`sp`, whose bytes hold a pointer to the shared block 1, in `M0`, its value
that pointer, the memory unchanged. -/
theorem ptrArm_witness (f : CompositeId) :
    PtrArm L0 A0 (fun _ => False) [] M0 (spE f) (fun p mf => p = .blk 1 0 .whole ∧ mf = M0) :=
  PtrArm.ofPtrVal (ptrVal_spE f) fun b₀ hb => by
    rcases hb with ⟨o, s, he⟩ | ⟨_, _, _, _, he, -⟩ <;> cases he
    exact ⟨fileBlk, rfl, rfl, rfl⟩

/-- A pure null arm is a `PtrArm`, `PtrArm.ofPtrVal`'s default discharging
`amb` for the address `.addr 0`. -/
example (f : CompositeId) :
    PtrArm L0 A0 (fun _ => False) [] M0 (nullE (fileT f)) (fun p mf => p = .addr 0 ∧ mf = M0) :=
  PtrArm.ofPtrVal (null_op f) fun b₀ hb => by rcases hb with ⟨o, s, he⟩ | ⟨_, _, _, _, he, -⟩ <;> cases he

end VerifiedCC.Logic.VCG.Examples.ZeroPtrAsgEx
