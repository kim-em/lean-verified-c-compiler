/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ZeroPtrAsg
import TrackerTheorems.VCG.Examples.ZeroPtr

/-!
# A null object pointer held as zero bytes, assigned

Regressions for `VCG/ZeroPtrAsg.lean`, on hand-built versions of the
nauty.c expressions of the frozen AST (`NautyCanon/Program.lean`): their
types are simplified (one pointer type for both sides of nauty.c:366, no
`FILE` spelling at nauty.c:393) and their source positions are default;
their correspondence to the frozen record is not checked.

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
  `stdout`'s block holding a pointer cell to a block shared with an
  address: the arm leaves the memory as it is.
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
  obtain ⟨-, -, rfl, rfl⟩ := loadV_zeroPtr_inv hc hn hl
  exact ⟨rfl, rfl, rfl⟩

/-- So is the read's step in the expression: `tcnode0.next`'s value. -/
example {L : Linked} {A : Act} {sT : QualType} {cs : CompositeId} {i : Nat} {c : CompositeId}
    (hz : ZPtr ⟨L, A⟩ M (nextLv sT cs i c) b off al) {k r' : RExpr} (hk : PE ⟨L, A⟩ M (nextLv sT cs i c) k)
    (hr : Red ⟨L, A⟩ (.op (.conv .lvalue (nextLv sT cs i c) false false []) (opT (.mk (.composite c) {} none)) [k])
      M r' M') :
    M' = M.bumpAmb ∧ ∃ fp, r' = .val (.ptr (.addr 0)) fp :=
  let ⟨h₁, fp, h₂, _⟩ := hz.red_node hk hr; ⟨h₁, fp, h₂⟩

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
  {oT : QualType} {oc f : CompositeId} {ob bo bdg : BlockId} {ps : PtrSub} {v : Ptr} {mf : Mem}
  {bf : BlockId} {blkf : Block}

/-- **`outfile = (options->outfile == NULL ? stdout : options->outfile);`**
with `options` pointing at a block holding `DEFAULTOPTIONS_GRAPH`'s bytes:
the condition's premise is discharged from that block, so `stdout` is
evaluated (the named premise `PtrArm`), and `outfile` takes its value `v`. -/
example (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB true L m₀ A S M)
    (hgr : refBlock ⟨L, A⟩ (.global "outfile" none) = some ob)
    (hgvf : volFree ⟨L, A⟩ (.mk (.var (.global "outfile" none)) (fileT f) .lvalue default) = true)
    (hsl : SlotAt M ob 0 8 8) (hobj : ∀ s ∈ flat S, s.b = ob → ∃ n al, s.lay = .obj n al) (hKob : ¬ K ob)
    (hvf : volFree ⟨L, A⟩ (outLv oT oc f) = true)
    (hloc : locVal ⟨L, A⟩ M (outLv oT oc f) = some (.blk bo 32 ps))
    (hbo : M.blocks bo = some (defaultOptBlk bdg))
    (hArm : PtrArm L A K S (M.bumpAmb.observe (.addr 0) (.addr 0) true) (stdoutE f) v mf)
    (hI : I (.stmt (.expr (asg393 oT oc f)) k A stk M, log))
    (h : ∀ cs, FrB true L (setMem (addCons m₀ cs) ob 0 (ptrFrags v)) A S (setMem mf ob 0 (ptrFrags v)) →
      HeapFrame M (setMem mf ob 0 (ptrFrags v)) [ob] → I (.stmt .null k A stk (setMem mf ob 0 (ptrFrags v)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (setMem mf ob 0 (ptrFrags v)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (asg393 oT oc f)) k A stk M, log) :=
  reach_vcg_asgCondZeroPtr hIK hF hgr rfl hgvf (access_op hT _ f) hsl hobj hKob rfl (access_op hT _ f) hvf
    (good_out hloc) hloc (defaultOpt_zeroCell hbo) (null_op f) rfl hArm hI h

/-- **The same statement with the `stdout` arm discharged**
(`PtrArm.ofVar`): `stdout`'s block `so` holds a pointer cell of value
`.blk bf 0 .whole`, `bf` shared with an address. The arm leaves the memory as it
is, so the continuation runs at `setMem (M.bumpAmb.observe …) ob 0 …`. -/
example (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB true L m₀ A S M)
    (hgr : refBlock ⟨L, A⟩ (.global "outfile" none) = some ob)
    (hgvf : volFree ⟨L, A⟩ (.mk (.var (.global "outfile" none)) (fileT f) .lvalue default) = true)
    (hsl : SlotAt M ob 0 8 8) (hobj : ∀ s ∈ flat S, s.b = ob → ∃ n al, s.lay = .obj n al) (hKob : ¬ K ob)
    (hvf : volFree ⟨L, A⟩ (outLv oT oc f) = true)
    (hloc : locVal ⟨L, A⟩ M (outLv oT oc f) = some (.blk bo 32 ps))
    (hbo : M.blocks bo = some (defaultOptBlk bdg)) {so : BlockId}
    (hso : refBlock ⟨L, A⟩ (.global "stdout" none) = some so) (hsv : declVol ⟨L, A⟩ (.global "stdout" none) = false)
    (hc : ptrCellAt M so 0 8 = some (.blk bf 0 .whole)) (hbf : M.blocks bf = some blkf) (hsh : blkf.shared = true)
    (hadr : blkf.addr.isSome = true)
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
    (good_out hloc) hloc (defaultOpt_zeroCell hbo) (null_op f) rfl
    (PtrArm.ofVar hso rfl hsv (access_op hT _ f) hc fun b₀ hb => by
      rcases hb with ⟨o, s, he⟩ | ⟨_, _, _, _, he, -⟩ <;> cases he
      exact ⟨blkf, hbf, hsh, hadr⟩) hI h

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
    PtrArm L0 A0 (fun _ => False) [] M0 (spE f) (.blk 1 0 .whole) M0 :=
  PtrArm.ofPtrVal (ptrVal_spE f) fun b₀ hb => by
    rcases hb with ⟨o, s, he⟩ | ⟨_, _, _, _, he, -⟩ <;> cases he
    exact ⟨fileBlk, rfl, rfl, rfl⟩

/-- A pure null arm is a `PtrArm`, `PtrArm.ofPtrVal`'s default discharging
`amb` for the address `.addr 0`. -/
example (f : CompositeId) : PtrArm L0 A0 (fun _ => False) [] M0 (nullE (fileT f)) (.addr 0) M0 :=
  PtrArm.ofPtrVal (null_op f) fun b₀ hb => by rcases hb with ⟨o, s, he⟩ | ⟨_, _, _, _, he, -⟩ <;> cases he

end VerifiedCC.Logic.VCG.Examples.ZeroPtrAsgEx
