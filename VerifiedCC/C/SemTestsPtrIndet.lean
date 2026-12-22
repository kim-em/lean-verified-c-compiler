/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# Regression tests of the C semantics: an object pointer holding an indeterminate byte (c17-155)

`int *q = 0; unsigned char byte; __builtin_memcpy(&q, &byte, 1); return
q == 0;`: `byte`'s address is taken, so C17 6.3.2.1p2 does not apply, and
the copy may leave `q`'s null representation (3.19.2-3, 6.2.6.1p4-5),
where 6.5.9p6 defines the comparison. These tests pin today's behaviour
(docs/C-SEMANTICS.md, `c17-155`, #839), which C17 does not have:

* `qBytes_encode`: `q`'s bytes after the copy are its initialiser's
  encoding (`Mem.encode .ptr` of the null pointer) with the first byte
  indeterminate;
* `indet_load`, `indet_load_only`: they decode at `Chunk.ptr` as `mixed`
  (`Mem.Decode.ptrIndet`), and only so, in any memory;
* `loadV_only_mixed`: so every scalar read of them (`Mem.LoadV`, the
  lvalue conversion's) gives `mixed`, in a block that is not
  `register`-like too: `Chunk.ptr` is not wide, so the read does not pick
  (`Mem.LoadV.wide`), whereas since #574 (c17-147, lifted) a multi-byte
  integer or floating read of a `.undef` byte in a block that is not
  `register`-like does. `fn_loadV_only_mixed` is the same for a function
  pointer (`Chunk.fnPtr`, `Mem.Decode.fnIndet`;
  VerifiedCC/C/SemTestsFnPtr.lean has the uses). `loadV_exists` and
  `fn_loadV_exists` show the reads are made;
* the uses of that value that C17 defines for the null pointer the bytes
  may hold have no step: `indet_eq_no_step` (`q == 0`, and `!=`),
  `indet_truth` and `indet_toBool` (`if (q)`, `!q`, `(_Bool)q`),
  `indet_addr_deref_no_step` (the `*q` of `(void)&*q`, which 6.5.3.2p3
  cancels), `indet_ptr_conv_no_step` (`(void)(void *)q`,
  `(void)(long *)q`: 6.3.2.3p4 converts the null pointer to the null
  pointer), `indet_not_passable` and `indet_ret_wrong` (an internal
  call's argument, a return into the units; 6.5.2.2p4, 6.8.6.4p3), and
  `indet_no_toAbi`, `indet_no_toAbiList`, `indet_no_toAbiRet` (a foreign
  call's argument, a return to the environment);
* `ptrCompound_no_step`, `ptrIncDec_no_step`: nor `q += n` or `q++`,
  whose read (`Mem.Load .ptr`) needs a pointer. C17 defines them for
  another value the bytes may hold: had `q` held `&a[0]` for `int a[2]`
  before the copy, the completion restoring that byte points to `a[0]`,
  and `q++` then points to `a[1]` (6.5.6p7-8: the operand and the result
  each into, or one past, the same array; 6.5.2.4p2, 6.5.16.2p3).

#839's fix changes the reads, not these facts about a `mixed` value or
about the raw `Decode`: S2 makes the lvalue read pick (flipping
`loadV_only_mixed` and `fn_loadV_only_mixed`), and S3 the read inside
`q += n` and `q++` (flipping `ptrCompound_no_step` and
`ptrIncDec_no_step`). The other theorems stay as controls.
-/

namespace VerifiedCC.C.SemTestsPtrIndet

open LeanCFrontend LeanCFrontend.Ast

/-- `q`'s bytes after the copy: the indeterminate byte, then fragments 1
to 7 of the null pointer its initialiser stored. -/
def qBytes : List AByte := .undef :: (List.range 7).map (fun i => (.frag (.addr 0) (i + 1) : AByte))

/-- **They are the initialiser's encoding with its first byte replaced**
(`Mem.encode .ptr` of the null pointer). -/
theorem qBytes_encode : (Mem.encode .ptr (.ptr (.addr 0))).map (fun bs => .undef :: bs.tail) = some qBytes := by
  decide

/-- They are no whole pointer's: the first byte is not a fragment. -/
theorem qBytes_not_whole : Mem.wholePtr qBytes = none := by decide

/-- And they have no integer value, in any memory: the indeterminate
byte has none. -/
theorem qBytes_no_ints (m : Mem) : Mem.intBytes m qBytes = none := by
  simp [qBytes, Mem.intBytes, Mem.intByte]

/-- **They decode as `mixed`** (`Mem.Decode.ptrIndet`): the null
pointer's fragments revealed (an address, nothing to reveal), and no
integer for the indeterminate byte. -/
theorem indet_load (m : Mem) : Mem.Decode m .ptr qBytes m (.mixed (qBytes.map m.intAByte)) := by
  refine Mem.Decode.ptrIndet qBytes_not_whole ?_ (qBytes_no_ints m)
  have hl : Mem.LivePtr m (m.norm (.addr 0)) := trivial
  have hr : Mem.RevealPtr m (m.norm (.addr 0)) m := .addr
  simp only [qBytes, List.range, List.range.loop, List.map]
  exact .other (by intro p i h; cases h) <| .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr <|
    .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr .nil

/-- **And only as `mixed`**, in any memory: no decode of these bytes
gives a pointer (the null pointer among them). -/
theorem indet_load_only {m m' : Mem} {v : Val} (h : Mem.Decode m .ptr qBytes m' v) :
    ∃ bs, v = .mixed bs := by
  cases h with
  | ptrWhole h => rw [qBytes_not_whole] at h; cases h
  | ptrInts _ _ hi _ => rw [qBytes_no_ints] at hi; cases hi
  | ptrIndet => exact ⟨_, rfl⟩
  | indet h => exact absurd rfl h

/-- The same bytes at `Chunk.fnPtr` decode only as `mixed`
(`Mem.Decode.fnIndet`), in any memory. -/
theorem fn_load_only {m m' : Mem} {v : Val} (h : Mem.Decode m .fnPtr qBytes m' v) :
    ∃ bs, v = .mixed bs := by
  cases h with
  | fnWhole h => rw [qBytes_not_whole] at h; cases h
  | fnInts _ _ hi _ => rw [qBytes_no_ints] at hi; cases hi
  | fnIndet => exact ⟨_, rfl⟩
  | indet _ h => exact absurd rfl h

/-- `p` designates these bytes: every object an eight-byte access through
`p` resolves to holds them where it is read. -/
def HoldsQ (m : Mem) (p : Ptr) : Prop :=
  ∀ al b off blk, m.Resolve (m.norm p) 8 al b off → m.blocks b = some blk → Mem.getBytes blk off 8 = qBytes

/-- A `Load` at a pointer chunk through a pointer that designates these
bytes gives `mixed` only. -/
theorem load_only_mixed {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (hc : c = .ptr ∨ c = .fnPtr) (hq : HoldsQ m p)
    (h : m.Load c al p b off m' v) : ∃ bs, v = .mixed bs := by
  cases h with
  | mk hr hb hd =>
    rcases hc with rfl | rfl
    · rw [show Chunk.size .ptr = 8 from rfl, hq _ _ _ _ hr hb] at hd; exact indet_load_only hd
    · rw [show Chunk.size .fnPtr = 8 from rfl, hq _ _ _ _ hr hb] at hd; exact fn_load_only hd

/-- **Every scalar read of them gives `mixed`** (`Mem.LoadV`, the lvalue
conversion's), whether or not the block is `register`-like: `Chunk.ptr`
is not wide, so the read does not pick. #839 flips this for a block that
is not `register`-like. -/
theorem loadV_only_mixed {m m' : Mem} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (hq : HoldsQ m p)
    (h : m.LoadV .ptr al p b off m' v) : ∃ bs, v = .mixed bs := by
  cases h with
  | wide hw => simp [Chunk.wide] at hw
  | other _ h _ => exact load_only_mixed (.inl rfl) hq h

/-- **The same for a function pointer** (`Chunk.fnPtr`). -/
theorem fn_loadV_only_mixed {m m' : Mem} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (hq : HoldsQ m p)
    (h : m.LoadV .fnPtr al p b off m' v) : ∃ bs, v = .mixed bs := by
  cases h with
  | wide hw => simp [Chunk.wide] at hw
  | other _ h _ => exact load_only_mixed (.inr rfl) hq h

/-- A synthetic block standing for `q`'s object (an automatic `int *`
whose address is taken): eight bytes holding `qBytes`, not
`register`-like (the field's default). It is not made by the
semantics' allocation of a local (`ty` is `.untyped`). -/
def qBlk : Block :=
  { size := 8, align := 8, contents := fun i => qBytes.getD i .undef, alive := true, addr := none,
    exposed := false, born := 0, died := none, kind := .object true, owner := .unit, ty := .untyped }

/-- The memory of the witness: `q`'s block alone. -/
def qMem : Mem :=
  { blocks := fun b => if b = 0 then some qBlk else none, next := 1, clock := 1, retMasks := [], handoffViews := [],
    ambRep := id, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- **The hypothesis is met**: `&q` designates `qBytes` in `qMem`, so
`loadV_only_mixed`, `ptrCompound_no_step` and `ptrIncDec_no_step` apply
to the witness. -/
theorem qMem_holds : HoldsQ qMem (.blk 0 0) := by
  intro al b off blk hr hb
  cases hr with
  | blk hb' _ _ _ _ =>
    simp only [qMem] at hb; cases hb
    simp [Mem.getBytes, qBlk, qBytes, List.range, List.range.loop]

/-- **And `q`'s block is not `register`-like**: the read does not pick
there because `Chunk.ptr` is not wide, not because of 6.3.2.1p2. -/
theorem qBlk_not_regLike : qBlk.regLike = false := rfl

/-- The value read, in memory `m`. -/
abbrev qVal (m : Mem) : Val := .mixed (qBytes.map m.intAByte)

theorem qBlk_bytes : Mem.getBytes qBlk 0 8 = qBytes := by
  simp [Mem.getBytes, qBlk, qBytes, List.range, List.range.loop]

/-- **And the read is made** (at alignment 1, so that no placement is
needed): `LoadV.other` serves it, with the `mixed` value, so
`loadV_only_mixed` constrains a read that exists. -/
theorem loadV_exists : qMem.LoadV .ptr 1 (.blk 0 0) 0 0 qMem (qVal qMem) := by
  refine .other (by intro s h; cases h) (.mk (.blk (blk := qBlk) rfl rfl rfl (by decide) fun _ _ => Nat.mod_one _) rfl ?_) ?_
  · show Mem.Decode qMem .ptr (Mem.getBytes qBlk 0 8) qMem (qVal qMem)
    rw [qBlk_bytes]; exact indet_load qMem
  · intro hw; simp [Chunk.wide] at hw

/-- **The same read at `Chunk.fnPtr`** (a function pointer object holding
these bytes) is made, with the `mixed` value. -/
theorem fn_loadV_exists : qMem.LoadV .fnPtr 1 (.blk 0 0) 0 0 qMem (qVal qMem) := by
  refine .other (by intro s h; cases h) (.mk (.blk (blk := qBlk) rfl rfl rfl (by decide) fun _ _ => Nat.mod_one _) rfl ?_) ?_
  · show Mem.Decode qMem .fnPtr (Mem.getBytes qBlk 0 8) qMem (qVal qMem)
    rw [qBlk_bytes]
    refine Mem.Decode.fnIndet qBytes_not_whole ?_ (qBytes_no_ints qMem)
    have hl : Mem.LivePtr qMem (qMem.norm (.addr 0)) := trivial
    have hr : Mem.RevealPtr qMem (qMem.norm (.addr 0)) qMem := .addr
    simp only [qBytes, List.range, List.range.loop, List.map]
    exact .other (by intro p i h; cases h) <| .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr <|
      .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr .nil
  · intro hw; simp [Chunk.wide] at hw

/-- **`q == 0` on it has no step** (nor `q != 0`), where C17 compares the
null pointer the copy may have left (6.5.9p6). -/
theorem indet_eq_no_step {X : Ctx} {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {f₁ f₂ : Footprint}
    {m m₀ : Mem} :
    ¬ ∃ r m', Red X (.op (.cmp o .pointer a b fe) ty [.val (qVal m₀) f₁, .val (.ptr (.addr 0)) f₂]) m r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => first | contradiction | simp_all

/-- **Nor has a truth test** (`if (q)`, `!q`, `&&`, `||`, `?:`): the
mixed value has no truth value. -/
theorem indet_truth (m m₀ : Mem) : truth m (qVal m₀) = none := rfl

/-- **Nor a conversion to `_Bool`** (`_Bool t = q`). -/
theorem indet_toBool {T : Target} {P : Ast.Program} {src dst : CType} {m m₀ m' : Mem} {v' : Val} :
    ¬ Conv T P m .toBool src dst (qVal m₀) m' v' := by
  intro h
  cases h <;> simp_all [indet_truth]

/-- **Nor `*q` in `(void)&*q`**: the dereference needs a pointer
(`Red.deref`), where C17 6.5.3.2p3 cancels `&` and `*`, so that
`(void)&*q` is `(void)q`, which discards the value. -/
theorem indet_addr_deref_no_step {X : Ctx} {e : Ast.Expr} {sb : Bool} {ty : QualType} {f : Footprint}
    {m m₀ : Mem} :
    ¬ ∃ r m', Red X (.op (.deref e sb) ty [.val (qVal m₀) f]) m r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => first | contradiction | simp_all

/-- **Nor its conversion to another pointer type** (`(void)(void *)q`,
`(void)(long *)q`, or an implicit one that only adds qualifiers): every
pointer conversion needs a pointer, where C17 converts the null pointer
the copy may have left to the null pointer (6.3.2.3p4). -/
theorem indet_ptr_conv_no_step {X : Ctx} {e : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {ty : QualType}
    {f : Footprint} {m m₀ : Mem} :
    ¬ ∃ r m', Red X (.op (.conv .pointerToPointer e cst fe rp) ty [.val (qVal m₀) f]) m r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | conv hc => cases hc <;> simp_all
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => first | contradiction | simp_all

/-- **Not passable** (`Passable`: an indeterminate value): an internal
call's argument (`ignore(q)`) or a return into the units, where C17
passes the unspecified value (6.5.2.2p4, 6.8.6.4p3). -/
theorem indet_not_passable {m m₀ : Mem} : ¬ Passable m (qVal m₀) := by
  simp [Passable, Val.Indet]

/-- **So a return of it into the units goes `wrong`** (`Step.retIndetUB`). -/
theorem indet_ret_wrong {L : Linked} {E : EnvSpec} {log : List Event} {k : Cont} {a : Act} {e : RExpr}
    {c : ExprCont} {k' : Cont} {a' : Act} {stk : List Frame} {m m₀ : Mem} :
    Step L E log (.ret (qVal m₀) k a (.internal e c k' a' :: stk) m) none .wrong :=
  Step.retIndetUB indet_not_passable

/-- **No ABI form at a pointer type** (`ToAbi.ptr` needs a pointer): a
foreign call's argument. -/
theorem indet_no_toAbi {T : Target} {cs : Array Composite} {es : Array EnumInfo} {m m₀ m' : Mem} {q : QualType}
    {a : AbiVal} : ¬ ToAbi T cs es m (.pointer q) (qVal m₀) m' a := by
  intro h
  cases h

/-- **So no ABI argument list holding it** (a fixed or a variadic
argument of a foreign call). -/
theorem indet_no_toAbiList {T : Target} {cs : Array Composite} {es : Array EnumInfo} {m m₀ m' : Mem}
    {q : QualType} {vs : List (CType × Val)} {as : List AbiVal} :
    ¬ ToAbiList T cs es m ((.pointer q, qVal m₀) :: vs) m' as := by
  intro h
  cases h with
  | cons ha _ => exact indet_no_toAbi ha

/-- **Nor a return of it to the environment** (`ToAbiRet`). -/
theorem indet_no_toAbiRet {L : Linked} {cs : Array Composite} {es : Array EnumInfo} {m m₀ m' : Mem}
    {q : QualType} {r : Option AbiVal} : ¬ ToAbiRet L cs es m (.pointer q) (qVal m₀) m' r := by
  intro h
  cases h with
  | val ha => exact indet_no_toAbi ha

/-- **Nor `q += n`** (`Red.ptrCompound`) where every object the access
may resolve to holds these bytes there: its read (`Mem.Load .ptr`) needs
a pointer. C17 defines it for a value the bytes may hold that points into
an array, with the result in it (6.5.16.2p3, 6.5.6p8). -/
theorem ptrCompound_no_step {X : Ctx} {l : Ast.Expr} {i : Ast.Expr} {sz : Nat} {sub : Bool} {ty : QualType}
    {p : Ptr} {n : Int} {f₁ f₂ : Footprint} {m : Mem}
    (hq : HoldsQ m p) :
    ¬ ∃ r m', Red X (.op (.ptrCompoundAssign l i sz sub) ty [.loc p f₁, .val (.int n) f₂]) m r m' := by
  rintro ⟨r, m', h⟩
  generalize he : RExpr.op (.ptrCompoundAssign l i sz sub) ty [.loc p f₁, .val (.int n) f₂] = e at h
  induction h with
  | ptrCompound _ _ _ hl =>
    cases he
    obtain ⟨bs, hv⟩ := load_only_mixed (.inl rfl) hq hl
    cases hv
  | defer _ _ _ _ _ _ _ _ ih => exact ih hq he
  | pendLift _ hi => cases he; exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => first | (cases he; done) | (cases he; simp_all [RExpr.done]; done) | (simp_all; done)

/-- **Nor `q++`, `++q`, `q--`, `--q`** (`Red.ptrIncDec`), likewise
(6.5.2.4, 6.5.3.1, 6.5.6p8). -/
theorem ptrIncDec_no_step {X : Ctx} {pre inc : Bool} {l : Ast.Expr} {sz : Nat} {ty : QualType}
    {p : Ptr} {fp : Footprint} {m : Mem}
    (hq : HoldsQ m p) :
    ¬ ∃ r m', Red X (.op (.ptrIncDec pre inc l sz) ty [.loc p fp]) m r m' := by
  rintro ⟨r, m', h⟩
  generalize he : RExpr.op (.ptrIncDec pre inc l sz) ty [.loc p fp] = e at h
  induction h with
  | ptrIncDec _ _ hl =>
    cases he
    obtain ⟨bs, hv⟩ := load_only_mixed (.inl rfl) hq hl
    cases hv
  | defer _ _ _ _ _ _ _ _ ih => exact ih hq he
  | pendLift _ hi => cases he; exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => first | (cases he; done) | (cases he; simp_all [RExpr.done]; done) | (simp_all; done)

end VerifiedCC.C.SemTestsPtrIndet
