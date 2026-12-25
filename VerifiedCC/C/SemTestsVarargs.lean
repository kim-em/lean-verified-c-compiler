/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCCSpec.C.Step
import VerifiedCC.C.SemTestsVarargsTactics

/-!
# Semantics tests of variadic functions

One or more tests per rule of docs/C-SEMANTICS.md, *Variadic functions*
(`vaNext`, `vaFixed`, `vaLayout`, `Mem.vaInstall`, `vaListBytes`,
`VaListGet`, `VaListGetFp`, `VaArgOK`, `Red.vaStart`, `Red.vaEnd`, `Red.vaCopy`,
`Red.vaArgReg`, `Red.vaArgOvf`, `Red.vaArgSse`, `Red.vaArgSseOvf`, `CallStep.internalVa` and the
`variadic = false` premise of `CallStep.internal`). Like `SemTests.lean`,
they import only the definitions; `SemTestsVarargsFrontend.lean` checks
the frontend's side (the `va_list` structure, the builtins' nodes, the
default argument promotions).

The fixture is the activation of `int f(int n, ...)` called as
`f(1, 5, 7L, -1, s, 9L, 11, (__int128)1 << 70)`, with `s` a `char *`
(here to block 3): the named `n` takes `rdi`, so `gp_offset` starts at 8
(`vaFixed`), and the psABI places the variadic arguments at offsets 8,
16, 24, 32 and 40 of the register save area (block 1) and at 0 and 16
(rounded up from 8 for the 16-byte `__int128`) of the overflow area
(block 2). Block 0 is the `va_list` (`ap`), block 3 a second one.
-/

namespace VerifiedCC.C.SemTestsVarargs

open LeanCFrontend LeanCFrontend.Ast

abbrev T : Target := Target.x86_64_linux

def L : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [] }

def intTy : QualType := .mk (.int .int) {} none
def uintTy : QualType := .mk (.int .uint) {} none
def longTy : QualType := .mk (.int .long) {} none
def i128Ty : QualType := .mk (.int .int128) {} none
def voidPtrTy : QualType := .mk (.pointer (.mk .void {} none)) {} none
def charPtrTy : QualType := .mk (.pointer (.mk (.int .char) {} none)) {} none
def ucharPtrTy : QualType := .mk (.pointer (.mk (.int .uchar) {} none)) {} none
def ccharPtrTy : QualType := .mk (.pointer (.mk (.int .char) { const := true } none)) {} none

/-! ### The layout (psABI §3.2.3, §3.5.7) -/

/-- The named parameters take the first registers: one `int` takes
`rdi` (8 bytes), three take 24, and past six the rest are on the stack,
so `gp_offset` stays at 48 and `overflow_arg_area` starts past them (8
bytes for a seventh `int`; 16 for a `__int128` that does not fit in the
last register, which the next `int` still takes). A `__int128` takes two
registers. A `double` or `float` takes a vector register, 16 bytes of
the area from 48, apart from the general-purpose ones; past eight, the
rest are on the stack, 8 bytes each. A `long double` has no layout. -/
theorem fixed_gp :
    vaFixed T 0 48 0 [intTy.ty] = some (8, 48, 0) ∧ vaFixed T 0 48 0 [intTy.ty, charPtrTy.ty, longTy.ty] = some (24, 48, 0) ∧
      vaFixed T 0 48 0 (List.replicate 7 intTy.ty) = some (48, 48, 8) ∧ vaFixed T 0 48 0 [i128Ty.ty, intTy.ty] = some (24, 48, 0) ∧
      vaFixed T 0 48 0 (List.replicate 5 longTy.ty ++ [i128Ty.ty, intTy.ty]) = some (48, 48, 16) ∧
      vaFixed T 0 48 0 [.float .double, intTy.ty, .float .float] = some (8, 80, 0) ∧
      vaFixed T 0 48 0 (List.replicate 9 (.float .double)) = some (0, 176, 8) ∧
      vaFixed T 0 48 0 [.float .longDouble] = none := by decide

/-- The places of a layout. -/
def places (gp : Nat) (xs : List VaArg) : Option (List VaPlace × Nat) :=
  (vaLayout T gp 48 0 xs).map fun (l, n) => (l.map (·.place), n)

def arg (t : QualType) (x : Int) : VaArg := ⟨0, t.ty, .int x⟩

/-- Past the registers, the arguments are in the overflow area, in
order, each in an eightbyte. -/
theorem layout_regs_then_stack :
    places 32 [arg longTy 1, arg longTy 2, arg intTy 3, arg longTy 4] = some ([.reg 32, .reg 40, .ovf 0, .ovf 8], 16) := by
  decide

/-- A `__int128` that does not fit in the registers left goes to the
overflow area, and a later one-eightbyte argument still takes the last
register (psABI §3.2.3: "If there are no registers available for any
eightbyte of an argument, the whole argument is passed on the stack";
the registers are not used up). -/
theorem layout_int128_then_long : places 40 [arg i128Ty 1, arg longTy 2] = some ([.ovf 0, .reg 40], 16) := by
  decide

/-- A `__int128` in the overflow area is aligned to 16. -/
theorem layout_int128_rounded : places 48 [arg intTy 1, arg i128Ty 2] = some ([.ovf 0, .ovf 16], 32) := by
  decide

/-- A `__int128` in registers takes two. -/
theorem layout_int128_regs : places 8 [arg i128Ty 1, arg intTy 2] = some ([.reg 8, .reg 24], 0) := by decide

/-- A `double` takes the next vector register, apart from the
general-purpose ones; a `long double` has no layout. -/
theorem layout_double_reg : places 8 [⟨0, .float .double, .f64 0⟩, arg intTy 1] = some ([.reg 48, .reg 8], 0) := by decide

theorem layout_long_double_none : places 8 [⟨0, .float .longDouble, .f64 0⟩] = none := by decide

/-- Nor on the profile where `long double` is binary64 (its format is a
`double`'s there, but it has no ABI format, `abiFmt`). -/
theorem layout_long_double_none_ldbl64 :
    vaClass .x86_64_linux_ldbl64 (.float .longDouble) = none ∧
      vaLayout .x86_64_linux_ldbl64 8 48 0 [⟨0, .float .longDouble, .f64 0⟩] = none ∧
      vaFixed .x86_64_linux_ldbl64 0 48 0 [.float .longDouble] = none := by decide

/-- Past the eight vector registers a `double` is in the overflow area,
in an eightbyte, in order with the INTEGER arguments there. -/
theorem layout_double_stack :
    (vaLayout T 48 160 0 [⟨0, .float .double, .f64 0⟩, ⟨0, .float .double, .f64 0⟩, arg intTy 1]).map
      (fun (l, n) => (l.map (·.place), n)) = some ([.reg 160, .ovf 0, .ovf 8], 16) := by decide

/-! ### The fixture -/

def undefs : Nat → AByte := fun _ => .undef

/-- `struct __va_list_tag`, the element of the target's `va_list`
(`__builtin_va_list`, System V AMD64 ABI §3.5.7), entry 0 of its table. -/
def vaTagComp : Composite :=
  { tag := some "__va_list_tag", isUnion := false,
    members := #[{ name := some "gp_offset", type := .mk (.int .uint) {} none, offset := 0, align := 4 },
      { name := some "fp_offset", type := .mk (.int .uint) {} none, offset := 4, align := 4 },
      { name := some "overflow_arg_area", type := .mk (.pointer (.mk .void {} none)) {} none, offset := 8, align := 8 },
      { name := some "reg_save_area", type := .mk (.pointer (.mk .void {} none)) {} none, offset := 16, align := 8 }],
    size := 24, align := 8, complete := true, hasFlexibleArray := false, packed := false }

/-- The declared type of a `va_list` object: `struct __va_list_tag[1]`. -/
def vaListTy : DeclTy :=
  .declared
    { target := T, unit := 0, comps := #[vaTagComp], enums := #[],
      type := .mk (.array (.mk (.composite 0) {} none) (.fixed 1)) {} none }

/-- A placed block of declared type `ty` (`vaListTy` for a `va_list`,
`untyped` for the register save and overflow areas, as `Mem.vaInstall`'s
callers allocate them), indeterminate. -/
def blkOf (ty : DeclTy) (size align a : Nat) : Block :=
  { size, align, contents := undefs, alive := true, addr := some a, exposed := false, born := 0,
    died := none, shared := false, kind := .object true, owner := .unit, ty }

/-- `ap` (0) at 16, the second `va_list` (3) at 48, the register save
area (1) at 128, the overflow area (2) at 512: placed, all indeterminate,
no slot. -/
def base : Mem :=
  { blocks := fun b =>
      if b = 0 then some (blkOf vaListTy 24 8 16) else if b = 1 then some (blkOf .untyped 176 16 128) else
      if b = 2 then some (blkOf .untyped 32 16 512) else if b = 3 then some (blkOf vaListTy 24 8 48) else none,
    next := 4, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

def sPtr : Ptr := .blk 3 0 .whole

/-- The variadic arguments of the call. -/
def args : List VaArg :=
  [arg intTy 5, arg longTy 7, arg intTy (-1), ⟨0, charPtrTy.ty, .ptr sPtr⟩, arg longTy 9, arg intTy 11,
    arg i128Ty (2 ^ 70)]

theorem args_layout :
    places 8 args = some ([.reg 8, .reg 16, .reg 24, .reg 32, .reg 40, .ovf 0, .ovf 16], 32) := by decide

def lay : List VaSlot :=
  match vaLayout T 8 48 0 args with
  | some (l, _) => l
  | none => []

/-- The memory once the call has installed the arguments. -/
def mVa : Mem := base.vaInstall 1 2 lay

/-- **Each slot records its argument's unit, promoted type, and the cursor
at which it is the next argument**, and only the slots do
(`Mem.vaInstall`): the `__int128` is next once `gp_offset` is 48 and
`overflow_arg_area` past the `int` 11, at 8. -/
theorem install_slots :
    mVa.vaSlots 1 8 = some (0, intTy.ty, 8, 48, 2, 0) ∧ mVa.vaSlots 1 16 = some (0, longTy.ty, 16, 48, 2, 0) ∧
      mVa.vaSlots 1 32 = some (0, charPtrTy.ty, 32, 48, 2, 0) ∧ mVa.vaSlots 2 16 = some (0, i128Ty.ty, 48, 48, 2, 8) ∧
      mVa.vaSlots 1 0 = none ∧ mVa.vaSlots 1 12 = none ∧ mVa.vaSlots 1 48 = none ∧ mVa.vaSlots 2 8 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **And the bytes of each argument are at its slot**, the rest of the
eightbyte indeterminate (psABI §3.2.3). -/
theorem install_bytes : ∃ r o, mVa.blocks 1 = some r ∧ mVa.blocks 2 = some o ∧
    Mem.getBytes r 8 8 = ([5, 0, 0, 0] : List (BitVec 8)).map .int ++ List.replicate 4 .undef ∧
    Mem.getBytes r 32 8 = ptrFrags sPtr ∧ Mem.getBytes o 0 4 = ([11, 0, 0, 0] : List (BitVec 8)).map .int ∧
    Mem.getBytes o 8 8 = List.replicate 8 .undef :=
  ⟨_, _, rfl, rfl, by decide, by decide, by decide, by decide⟩

/-! ### Lemmas about the fixture's memories -/

/-- The `n` bytes at offset `off` of block `b`. -/
def bytesAt (m : Mem) (b : BlockId) (off n : Nat) : List AByte :=
  match m.blocks b with
  | some blk => Mem.getBytes blk off n
  | none => []

theorem getBytes_at {m : Mem} {b : BlockId} {blk : Block} (h : m.blocks b = some blk) (off n : Nat) :
    Mem.getBytes blk off n = bytesAt m b off n := by simp [bytesAt, h]

theorem aligned_addr {m : Mem} {b : BlockId} {blk : Block} {off al a : Nat} (hb : m.blocks b = some blk)
    (ha : blk.addr = some a) (h : al ∣ a + off) : m.Aligned (.blk b off .whole) al := by
  intro pl ⟨hc, _⟩
  simp only [Mem.locOf, Ptr.loc]
  rw [(hc.1 b blk hb).2.2.2 a ha]
  exact Nat.mod_eq_zero_of_dvd h

theorem aligned_of {m : Mem} {b : BlockId} {blk : Block} {off al : Nat} (hb : m.blocks b = some blk)
    (h₁ : al ∣ blk.align) (h₂ : al ∣ off) : m.Aligned (.blk b off .whole) al := by
  intro pl ⟨hc, _⟩
  have h := (hc.1 b blk hb).1
  simp only [Mem.locOf]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans h₁ (Nat.dvd_of_mod_eq_zero h)) h₂)

def isFrag : AByte → Bool
  | .frag _ _ => true
  | _ => false

/-- Bytes with no pointer fragment expose nothing. -/
theorem noFrags (m : Mem) : ∀ bs : List AByte, bs.all (fun x => !isFrag x) = true → Mem.ExposeFrags m bs m
  | [], _ => .nil
  | x :: bs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact .other (fun p i e => by subst e; simp [isFrag] at h) (noFrags m bs h.2)

theorem exposeFrags_noFrag {m m' : Mem} {bs : List AByte} (h : Mem.ExposeFrags m bs m')
    (hb : bs.all (fun x => !isFrag x) = true) : m' = m := by
  induction h with
  | nil => rfl
  | fragLive => simp [isFrag] at hb
  | fragDead => simp [isFrag] at hb
  | other _ _ ih => simp only [List.all_cons, Bool.and_eq_true] at hb; exact ih hb.2

theorem intBytes_ints (m : Mem) : ∀ l : List (BitVec 8), m.intBytes (l.map .int) = some l
  | [] => rfl
  | x :: l => by
    have ih := intBytes_ints m l
    simp only [Mem.intBytes] at ih ⊢
    simp [List.mapM_cons, Mem.intByte, ih]

/-- Integer bytes decode as that integer, exposing nothing. -/
theorem decode_ints {m m' : Mem} {n : Nat} {s : Bool} {l : List (BitVec 8)} {v : Val}
    (h : Mem.Decode m (.int n s) (l.map .int) m' v) : m' = m ∧ v = .int (intOfBytes s l) := by
  have hnf : (l.map (.int : BitVec 8 → AByte)).all (fun x => !isFrag x) = true := by simp [isFrag]
  cases h with
  | int he hi =>
    cases exposeFrags_noFrag he hnf
    rw [intBytes_ints] at hi; cases hi; exact ⟨rfl, rfl⟩
  | indet _ _ he hi =>
    cases exposeFrags_noFrag he hnf
    rw [intBytes_ints] at hi; cases hi

/-- An indeterminate byte has no integer value. -/
theorem decode_undef {m m' : Mem} {n : Nat} {s : Bool} {k : Nat} {v : Val}
    (h : Mem.Decode m (.int n s) (List.replicate (k + 1) .undef) m' v) : ∀ x, v ≠ .int x := by
  cases h with
  | int _ hi => simp [Mem.intBytes, List.replicate_succ, List.mapM_cons, Mem.intByte] at hi
  | indet => intro x; split <;> simp

theorem wholePtr_frags (p : Ptr) : Mem.wholePtr (ptrFrags p) = some p := by
  simp [Mem.wholePtr, ptrFrags, List.range_succ]

/-- A pointer's fragments in order decode as the pointer. -/
theorem decode_frags {m m' : Mem} {p : Ptr} {v : Val} (h : Mem.Decode m .ptr (ptrFrags p) m' v) :
    m' = m ∧ v = .ptr p := by
  cases h with
  | ptrWhole hw => rw [wholePtr_frags] at hw; cases hw; exact ⟨rfl, rfl⟩
  | ptrInts hw => rw [wholePtr_frags] at hw; cases hw
  | ptrIndet hw => rw [wholePtr_frags] at hw; cases hw
  | indet h₁ => exact absurd rfl h₁

/-! The slots are memory's record, which nothing but `Mem.vaInstall`
changes. -/

theorem reveal_slots {m m' : Mem} {b : BlockId} {a : Nat} (h : m.Reveal b m' a) : m'.vaSlots = m.vaSlots := by
  cases h <;> rfl

theorem expose_slots {m m' : Mem} {b : BlockId} {a : Nat} (h : m.Expose b m' a) : m'.vaSlots = m.vaSlots := by
  cases h with
  | mk hr _ => have := reveal_slots hr; exact this

theorem ptrToInt_slots {m m' : Mem} {p : Ptr} {v : BitVec 64} (h : m.PtrToInt p m' v) : m'.vaSlots = m.vaSlots := by
  cases h with
  | blk _ _ he => exact expose_slots he
  | addr => rfl
  | amb he => exact expose_slots he

theorem revealDead_slots {m m' : Mem} {q : Ptr} (h : m.RevealDead q m') : m'.vaSlots = m.vaSlots := by
  cases h <;> rfl

theorem exposeFrags_slots {m m' : Mem} {bs : List AByte} (h : Mem.ExposeFrags m bs m') : m'.vaSlots = m.vaSlots := by
  induction h with
  | nil => rfl
  | fragLive _ hp _ ih => rw [ih, ptrToInt_slots hp]
  | fragDead _ hd _ ih => rw [ih, revealDead_slots hd]
  | other _ _ ih => exact ih

theorem revealPtr_slots {m m' : Mem} {q : Ptr} (h : m.RevealPtr q m') : m'.vaSlots = m.vaSlots := by
  cases h with
  | blk hr => exact reveal_slots hr
  | addr => rfl
  | amb hr => exact reveal_slots hr

theorem revealFrags_slots {m m' : Mem} {bs : List AByte} (h : Mem.RevealFrags m bs m') : m'.vaSlots = m.vaSlots := by
  induction h with
  | nil => rfl
  | fragLive _ hp _ ih => rw [ih, revealPtr_slots hp]
  | fragDead _ hd _ ih => rw [ih, revealDead_slots hd]
  | other _ _ ih => exact ih

theorem decode_slots {m m' : Mem} {c : Chunk} {bs : List AByte} {v : Val} (h : Mem.Decode m c bs m' v) :
    m'.vaSlots = m.vaSlots := by
  cases h with
  | ptrInts _ hr => have := revealFrags_slots hr; exact this
  | _ => first | rfl | exact exposeFrags_slots ‹_› | exact revealFrags_slots ‹_›

theorem commit_slots (m : Mem) (p : Ptr) (s : Bool) : (m.commit p s).vaSlots = m.vaSlots := by
  unfold Mem.commit; split
  · split <;> rfl
  · rfl

theorem commitAdd_slots (m : Mem) (p : Ptr) (k : Int) : (m.commitAdd p k).vaSlots = m.vaSlots := by
  unfold Mem.commitAdd; split
  · rfl
  · exact commit_slots _ _ _

/-- A load from the bytes at `off` of block `b`: there, keeping the
slots; of integer bytes, their value. -/
theorem load_at {M m₂ : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b bq : BlockId} {off oq : Nat} {v : Val}
    (hp : M.norm p = .blk b off .whole) (h : M.Load c al p bq oq m₂ v) :
    bq = b ∧ oq = off ∧ m₂.vaSlots = M.vaSlots ∧
      ∀ n s l, c = .int n s → bytesAt M b off c.size = l.map .int → v = .int (intOfBytes s l) := by
  cases h with
  | mk hR hb hd =>
    rw [hp] at hR
    cases hR
    refine ⟨rfl, rfl, by rw [decode_slots hd, commit_slots], fun n s l hc hl => ?_⟩
    subst hc
    rw [getBytes_at hb, hl] at hd
    exact (decode_ints hd).2

/-- A pointer member holding a pointer's fragments reads as that pointer,
with the memory unchanged. -/
theorem field_frags_eq {m m' : Mem} {p q : Ptr} (h : VaPtrField m (ptrFrags p) m' q) : m' = m ∧ q = p := by
  cases h with
  | dec h => obtain ⟨e, h'⟩ := decode_frags h; cases h'; exact ⟨e, rfl⟩
  | none h => exact (h m p (.ptrWhole (wholePtr_frags _))).elim

/-- What a `va_list` at block 0 holds, read. -/
theorem get_inv {M : Mem} {l : List (BitVec 8)} {g : Nat} {po pr : Ptr} (hl : bytesAt M 0 0 4 = l.map .int)
    (hg : (intOfBytes false l).toNat = g) (ho : bytesAt M 0 8 8 = ptrFrags po)
    (hr : bytesAt M 0 16 8 = ptrFrags pr) {b off m₁ gp ovf reg}
    (h : VaListGet M (.blk 0 0 .whole) b off m₁ gp ovf reg) :
    b = 0 ∧ off = 0 ∧ m₁ = M ∧ gp = g ∧ ovf = po ∧ reg = pr := by
  cases h with
  | mk hR hb hd₁ hd₂ hd₃ =>
    cases hR
    rw [getBytes_at hb, hl] at hd₁
    rw [getBytes_at hb, Nat.zero_add, ho] at hd₂
    rw [getBytes_at hb, Nat.zero_add, hr] at hd₃
    obtain ⟨e₁, v₁⟩ := decode_ints hd₁
    obtain ⟨e₂, rfl⟩ := field_frags_eq hd₂
    obtain ⟨e₃, rfl⟩ := field_frags_eq hd₃
    cases v₁; subst e₃; subst e₂; subst e₁
    exact ⟨rfl, rfl, rfl, hg, rfl, rfl⟩

/-- What an SSE `va_arg` reads of a `va_list` at block 0. -/
theorem getFp_inv {M : Mem} {l : List (BitVec 8)} {f : Nat} {po pr : Ptr} (hl : bytesAt M 0 4 4 = l.map .int)
    (hf : (intOfBytes false l).toNat = f) (ho : bytesAt M 0 8 8 = ptrFrags po)
    (hr : bytesAt M 0 16 8 = ptrFrags pr) {b off m₁ fo ovf reg}
    (h : VaListGetFp M (.blk 0 0 .whole) b off m₁ fo ovf reg) :
    b = 0 ∧ off = 0 ∧ m₁ = M ∧ fo = f ∧ ovf = po ∧ reg = pr := by
  cases h with
  | mk hR hb hd₁ hd₂ hd₃ =>
    cases hR
    rw [getBytes_at hb, Nat.zero_add, hl] at hd₁
    rw [getBytes_at hb, Nat.zero_add, ho] at hd₂
    rw [getBytes_at hb, Nat.zero_add, hr] at hd₃
    obtain ⟨e₁, v₁⟩ := decode_ints hd₁
    obtain ⟨e₂, rfl⟩ := field_frags_eq hd₂
    obtain ⟨e₃, rfl⟩ := field_frags_eq hd₃
    cases v₁; subst e₃; subst e₂; subst e₁
    exact ⟨rfl, rfl, rfl, hf, rfl, rfl⟩

/-- A `va_list` whose `gp_offset` is indeterminate holds nothing. -/
theorem get_undef {M : Mem} (hl : bytesAt M 0 0 4 = List.replicate 4 .undef) {b off m₁ gp ovf reg} :
    ¬ VaListGet M (.blk 0 0 .whole) b off m₁ gp ovf reg := by
  intro h
  cases h with
  | mk hR hb hd₁ =>
    cases hR
    rw [getBytes_at hb, hl] at hd₁
    exact decode_undef hd₁ _ rfl

/-- Nor, for an SSE read, one whose `fp_offset` is. -/
theorem getFp_undef {M : Mem} (hl : bytesAt M 0 4 4 = List.replicate 4 .undef) {b off m₁ fo ovf reg} :
    ¬ VaListGetFp M (.blk 0 0 .whole) b off m₁ fo ovf reg := by
  intro h
  cases h with
  | mk hR hb hd₁ =>
    cases hR
    rw [getBytes_at hb, Nat.zero_add, hl] at hd₁
    exact decode_undef hd₁ _ rfl

theorem setAt_slots (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) : (m.setAt b off bs).vaSlots = m.vaSlots := by
  unfold Mem.setAt; split <;> rfl

theorem noConflict_nil3 : NoConflict [[], [], []] := by
  rintro i j f g - hf - ⟨x, hx, -⟩
  have : f = [] := by
    match i, hf with
    | 0, hf | 1, hf | 2, hf => cases hf; rfl
  subst this; cases hx

theorem noConflict_nil2 : NoConflict [[], []] := by
  intro i j f g _ hi _ hc
  obtain ⟨x, hx, -⟩ := hc
  match i, hi with
  | 0, hi | 1, hi => cases hi; cases hx

/-! ### The type check (C11 7.16.1.1p2) -/

theorem not_compatIn {L : Linked} {u u' : Nat} {t t' : CType} (h : ∀ R, tyCompatIn R (L.enumRel u u') t t' = false) :
    ¬ L.CompatTy u u' t t' := by
  rintro ⟨R, -, -, hR⟩
  have h' : tyCompatIn R (L.enumRel u u') t t' = true := hR
  rw [h R] at h'
  cases h'

theorem not_compat {t t' : CType} (h : ∀ R, tyCompatIn R (L.enumRel 0 0) t t' = false) : ¬ L.CompatTy 0 0 t t' :=
  not_compatIn h

/-- **A compatible type is read**; **`int` and `long` are not compatible**
(distinct types, 6.2.7p1; on x86-64 `int` is 4 bytes and `long` 8), so
`va_arg(ap, long)` of an `int` argument is undefined. -/
theorem ok_compatible (v : Val) : VaArgOK L 0 intTy.ty 0 intTy.ty v := .inl (Linked.compatTy_none rfl)

theorem not_ok_int_long (v : Val) : ¬ VaArgOK L 0 intTy.ty 0 longTy.ty v := by
  rintro (hc | ⟨k, k', x, hk, hu, -⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩)
  · exact not_compat (fun _ => rfl) hc
  · rcases hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> cases h₁ <;> cases h₂ <;> cases hu
  · cases h₁
  · cases h₁

/-- **The signed/unsigned exception:** `va_arg(ap, unsigned)` of an `int`
argument is defined when the value is representable in both, and
`va_arg(ap, int)` of an `unsigned` one too. -/
theorem ok_int_as_uint : VaArgOK L 0 intTy.ty 0 uintTy.ty (.int 5) :=
  .inr (.inl ⟨.int, .uint, 5, .inl ⟨rfl, rfl⟩, rfl, rfl, by decide, by decide⟩)

theorem ok_uint_as_int : VaArgOK L 0 uintTy.ty 0 intTy.ty (.int 5) :=
  .inr (.inl ⟨.int, .uint, 5, .inr ⟨rfl, rfl⟩, rfl, rfl, by decide, by decide⟩)

/-- **But not otherwise:** an `int` argument of value -1 read as
`unsigned` reads 4294967295, which `int` cannot represent: undefined. -/
theorem not_ok_neg_as_uint : ¬ VaArgOK L 0 intTy.ty 0 uintTy.ty (.int 4294967295) := by
  rintro (hc | ⟨k, k', x, hk, hu, hv, h₁, h₂⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩)
  · exact not_compat (fun _ => rfl) hc
  · rcases hk with ⟨ht, hT⟩ | ⟨ht, hT⟩ <;> cases ht <;> cases hT
    · cases hv; revert h₁; decide
    · cases hu
  · cases h₁
  · cases h₁

/-- **The pointer exception:** `void *` and `char *` either way. -/
theorem ok_void_char (v : Val) :
    VaArgOK L 0 voidPtrTy.ty 0 charPtrTy.ty v ∧ VaArgOK L 0 charPtrTy.ty 0 voidPtrTy.ty v ∧
      VaArgOK L 0 ucharPtrTy.ty 0 voidPtrTy.ty v :=
  ⟨.inr (.inr (.inl ⟨rfl, rfl⟩)), .inr (.inr (.inr ⟨rfl, rfl⟩)), .inr (.inr (.inr ⟨rfl, rfl⟩))⟩

/-- **But only unqualified, and only with `void`** (C17 7.16.1.1p2: "a
pointer to void" and "a pointer to a character type"; C23 allows
qualified versions): `const char *` read as `void *` is undefined, and
so is `unsigned char *` read as `char *` (distinct pointed-to types). -/
theorem not_ok_cchar_void (v : Val) : ¬ VaArgOK L 0 ccharPtrTy.ty 0 voidPtrTy.ty v := by
  rintro (hc | ⟨k, k', x, hk, -⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩)
  · exact not_compat (fun _ => rfl) hc
  · rcases hk with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> cases h₁
  · cases h₁
  · cases h₁

/-- **An aligned typedef's alignment is no qualifier** for the pointer
exception: `AC *` for `typedef char AC __attribute__((aligned(8)))` read
as `void *`, and back. -/
theorem ok_aligned_char_void (v : Val) :
    VaArgOK L 0 (.pointer (.mk (.int .char) { align := 8 } (some "AC"))) 0 voidPtrTy.ty v ∧
      VaArgOK L 0 voidPtrTy.ty 0 (.pointer (.mk (.int .char) { align := 8 } (some "AC"))) v ∧
      VaArgOK L 0 (.pointer (.mk .void { align := 8 } none)) 0 charPtrTy.ty v :=
  ⟨.inr (.inr (.inr ⟨rfl, rfl⟩)), .inr (.inr (.inl ⟨rfl, rfl⟩)), .inr (.inr (.inl ⟨rfl, rfl⟩))⟩

theorem not_ok_uchar_char (v : Val) :
    ¬ VaArgOK L 0 ucharPtrTy.ty 0 charPtrTy.ty v ∧ ¬ VaArgOK L 0 charPtrTy.ty 0 ucharPtrTy.ty v := by
  constructor
  all_goals
    rintro (hc | ⟨k, k', x, hk, -⟩ | ⟨h₁, -⟩ | ⟨-, h₁⟩)
    · exact not_compat (fun _ => rfl) hc
    · rcases hk with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> cases h₁
    · cases h₁
    · cases h₁
  
/-- `enum E { A, B }`, compatible with `unsigned int` (GCC's choice for
non-negative constants), and `enum D { C }`. -/
def enumE : EnumInfo :=
  { tag := some "E", compatible := .uint, fixedUnderlying := false, enumerators := #[("A", 0), ("B", 1)],
    complete := true }
def enumD : EnumInfo := { enumE with tag := some "D", enumerators := #[("C", 0)] }

def unitEn (es : Array EnumInfo) : Program :=
  { target := "x86_64-linux", composites := #[], enums := es, strings := #[], globals := #[], functions := #[] }

/-- `enum E` is entry 0 of unit 0's table and entry 1 of unit 1's. -/
def LE : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitEn #[enumE], unitEn #[enumD, enumE]] }

def ptrTo (t : CType) : CType := .pointer (.mk t {} none)

/-- **Pointers naming an enumerated type** (C17 6.7.2.2p4, 6.2.7p1):
`enum E *` from one unit read as `enum E *` in another (the same tag and
constants, `enumMatch`), or as `unsigned *` (`enum E`'s compatible
type), is defined; read as `int *` or as `enum D *`, undefined. -/
theorem ok_enum_ptr (v : Val) :
    VaArgOK LE 0 (ptrTo (.enum 0)) 1 (ptrTo (.enum 1)) v ∧ VaArgOK LE 0 (ptrTo (.enum 0)) 1 (ptrTo (.int .uint)) v ∧
      ¬ VaArgOK LE 0 (ptrTo (.enum 0)) 1 (ptrTo (.int .int)) v ∧ ¬ VaArgOK LE 0 (ptrTo (.enum 0)) 1 (ptrTo (.enum 0)) v := by
  refine ⟨.inl (Linked.compatTy_none (by decide +kernel)), .inl (Linked.compatTy_none (by decide +kernel)), ?_, ?_⟩ <;>
  · rintro (hc | ⟨k, k', x, hk, -⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩)
    · exact not_compatIn (fun _ => rfl) hc
    · rcases hk with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> cases h₁
    · cases h₁
    · cases h₁

/-- `struct S { enum E e; }` in unit 0 and `struct S { unsigned e; }` in
unit 1 (`enum E` as in `LE`). -/
def compS (t : CType) : Composite :=
  { tag := some "S", isUnion := false, members := #[{ name := some "e", type := .mk t {} none, offset := 0 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def LS : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ unitEn #[enumE] with composites := #[compS (.enum 0)] },
    { unitEn #[] with composites := #[compS (.int .uint)] }, { unitEn #[] with composites := #[compS (.int .int)] }] }

/-- The relation of entry 0 of two units' tables. -/
def r00 : Nat → Nat → Bool := fun a b => a == 0 && b == 0

/-- **Also through a structure's members:** `struct S *` from the unit
whose member is `enum E e` read as `struct S *` in the one whose member
is `unsigned e`: the members' types are compatible (6.7.2.2p4), so the
structures are (6.2.7p1); not in the one whose member is `int e`. -/
theorem ok_struct_enum_ptr (v : Val) :
    VaArgOK LS 0 (ptrTo (.composite 0)) 1 (ptrTo (.composite 0)) v ∧
      ¬ VaArgOK LS 0 (ptrTo (.composite 0)) 2 (ptrTo (.composite 0)) v := by
  refine ⟨.inl ⟨r00, fun a b h => ?_, fun h => absurd h (by decide), by decide⟩, ?_⟩
  · simp only [r00, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, by show _ ∧ _; decide +kernel⟩⟩
  · rintro (⟨R, hR, -, hc⟩ | ⟨k, k', x, hk, -⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩)
    · simp only [ptrTo, tyCompatIn, qtCompatIn, Bool.and_eq_true] at hc
      obtain ⟨c, c', h1, h2, -, -, hm⟩ := hR 0 0 hc.2
      have e1 : (LS.comps 0)[0]? = some (compS (.enum 0)) := rfl
      have e2 : (LS.comps 2)[0]? = some (compS (.int .int)) := rfl
      rw [e1] at h1; rw [e2] at h2; cases h1; cases h2
      have := (hm rfl).2.2
      change _ ∧ _ at this
      have hx : tyCompatIn R (LS.enumRel 0 2) (.enum 0) (.int .int) = false := rfl
      simp [compS, memberMatch, qtCompatIn, hx] at this
    · rcases hk with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> cases h₁
    · cases h₁
    · cases h₁

/-- `struct A { AI x; long y; }` with `typedef int AI
__attribute__((aligned(8)))` (`al = 8`: the member's type carries the
typedef's alignment), or `struct A { int x; long y; }` (`al = 0`): one
layout, of size 16 and alignment 8. -/
def compA (al : Nat) : Composite :=
  { tag := some "A", isUnion := false,
    members := #[{ name := some "x", type := .mk (.int .int) { align := al } (if al = 0 then none else some "AI"), offset := 0 },
      { name := some "y", type := .mk (.int .long) {} none, offset := 8 }],
    size := 16, align := 8, complete := true, hasFlexibleArray := false, packed := false }

def LA : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ unitEn #[] with composites := #[compA 8] }, { unitEn #[] with composites := #[compA 0] }] }

/-- **And a member of an aligned typedef's type:** `struct A *` read in
the unit whose `struct A` spells the member `int`: the alignment is no
qualifier (`qtCompatIn` compares `Quals.cvr`), so the structures are
compatible. -/
theorem ok_struct_aligned_member_ptr (v : Val) :
    VaArgOK LA 0 (ptrTo (.composite 0)) 1 (ptrTo (.composite 0)) v := by
  refine .inl ⟨r00, fun a b h => ?_, fun h => absurd h (by decide), by decide⟩
  simp only [r00, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, by show _ ∧ _; decide +kernel⟩⟩

/-- `struct F { long n; char tag; char data[]; }` (`flex`), or with
`char data[1]` as the last member: compatible across units (C11 6.2.7p1,
6.7.6.2p6), of one layout (size 16, alignment 8). -/
def compF (flex : Bool) : Composite :=
  { tag := some "F", isUnion := false,
    members := #[{ name := some "n", type := .mk (.int .long) {} none, offset := 0 },
      { name := some "tag", type := .mk (.int .char) {} none, offset := 8 },
      { name := some "data", type := .mk (.array (.mk (.int .char) {} none) (if flex then .incomplete else .fixed 1)) {} none,
        offset := 9 }],
    size := 16, align := 8, complete := true, hasFlexibleArray := flex, packed := false }

def LF : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ unitEn #[] with composites := #[compF true] }, { unitEn #[] with composites := #[compF false] }] }

/-- **And a structure with a flexible array member:** `struct F *` from
the unit whose `struct F` ends in `char data[]`, read in the one whose
ends in `char data[1]`: compatible, the flexible-array flag taking no
part (`CompMatch`). -/
theorem ok_flexible_ptr (v : Val) :
    VaArgOK LF 0 (ptrTo (.composite 0)) 1 (ptrTo (.composite 0)) v := by
  refine .inl ⟨r00, fun a b h => ?_, fun h => absurd h (by decide), by decide⟩
  simp only [r00, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, by show _ ∧ _; decide +kernel⟩⟩

/-- `struct F { long n; char tag; unsigned char data[1]; }`: of
`compF`'s layout, but the last member's element type differs. -/
def compFU : Composite :=
  { compF false with members := (compF false).members.set! 2 (
      { name := some "data", type := .mk (.array (.mk (.int .uchar) {} none) (.fixed 1)) {} none, offset := 9 }) }

def LFU : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ unitEn #[] with composites := #[compF true] }, { unitEn #[] with composites := #[compFU] }] }

/-- **But the element types still have to be compatible:** `struct F *`
from the unit whose `struct F` ends in `char data[]`, read in one whose
ends in `unsigned char data[1]`, is undefined (6.7.6.2p6: `char` and
`unsigned char` are not compatible), the layouts being one. -/
theorem not_ok_flexible_elem_ptr (v : Val) :
    ¬ VaArgOK LFU 0 (ptrTo (.composite 0)) 1 (ptrTo (.composite 0)) v := by
  rintro (⟨R, hR, -, hc⟩ | ⟨k, k', x, hk, -⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩)
  · simp only [ptrTo, tyCompatIn, qtCompatIn, Bool.and_eq_true] at hc
    obtain ⟨c, c', h1, h2, -, -, hm⟩ := hR 0 0 hc.2
    have e1 : (LFU.comps 0)[0]? = some (compF true) := rfl
    have e2 : (LFU.comps 1)[0]? = some compFU := rfl
    rw [e1] at h1; rw [e2] at h2; cases h1; cases h2
    have := (hm rfl).2.2
    change _ ∧ _ at this
    have hx : tyCompatIn R (LFU.enumRel 0 1) (.array (.mk (.int .char) {} none) .incomplete)
        (.array (.mk (.int .uchar) {} none) (.fixed 1)) = false := rfl
    simp [compF, compFU, memberMatch, qtCompatIn, hx] at this
  · rcases hk with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> cases h₁
  · cases h₁
  · cases h₁

/-- `union U { int a; long b; }` in one unit, `union U { long b; int a; }`
in another (C11 6.2.7p1: compatible, the members in any order). -/
def unionU (swap : Bool) : Composite :=
  let a : Member := { name := some "a", type := intTy, offset := 0 }
  let b : Member := { name := some "b", type := longTy, offset := 0 }
  { tag := some "U", isUnion := true, members := if swap then #[b, a] else #[a, b], size := 8, align := 8,
    complete := true, hasFlexibleArray := false, packed := false }

def LU : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ unitEn #[] with composites := #[unionU false] }, { unitEn #[] with composites := #[unionU true] }] }

/-- **Pointers naming a union:** `union U *` from one unit read as
`union U *` in the other, which declares the members in the other order:
compatible (C17 6.2.7p1, `MembersCorrespond`), so the first case of
`VaArgOK`. -/
theorem ok_union_ptr (v : Val) :
    VaArgOK LU 0 (.pointer (.mk (.composite 0) {} none)) 1 (.pointer (.mk (.composite 0) {} none)) v := by
  refine .inl ⟨fun a b => a == 0 && b == 0, fun a b h => ?_, fun h => absurd h (by decide), by decide⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨unionU false, unionU true, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, ?_⟩⟩
  exact ⟨(unionU false).members.toList, .swap _ _ [], rfl, by decide⟩

/-- **Pointers to atomic types are compared:** `(_Atomic int *)0` passed
and read as `_Atomic int *` agrees, as the types are compatible
(`tyCompatIn`'s atomic case), while read as `int *` it does not (C17
7.16.1.1p2: `_Atomic int` and `int` are not compatible, 6.2.5p27,
6.7.3p10), so that read is undefined. -/
theorem ok_atomic_ptr (v : Val) :
    VaArgOK L 0 (.pointer (.mk (.atomic (.int .int) 4 4) {} none)) 0 (.pointer (.mk (.atomic (.int .int) 4 4) {} none)) v ∧
      ¬ VaArgOK L 0 (.pointer (.mk (.atomic (.int .int) 4 4) {} none)) 0 (.pointer intTy) v := by
  refine ⟨.inl (Linked.compatTy_none (by decide)), ?_⟩
  rintro (h | ⟨_, _, _, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
  · exact not_compat (fun _ => rfl) h
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · cases h
  · cases h

/-- `union U { int a; long c; }`: another member name than `unionU`'s. -/
def unionUC : Composite :=
  { unionU false with members := #[{ name := some "a", type := intTy, offset := 0 },
      { name := some "c", type := longTy, offset := 0 }] }

def LUC : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ unitEn #[] with composites := #[unionU false] }, { unitEn #[] with composites := #[unionUC] }] }

/-- **Pointers to incompatible unions are not read**: `union U *` read
as a `union U *` whose second member has another name is undefined (C17
6.2.7p1). -/
theorem not_ok_union_ptr (v : Val) :
    ¬ VaArgOK LUC 0 (.pointer (.mk (.composite 0) {} none)) 1 (.pointer (.mk (.composite 0) {} none)) v := by
  rintro (hc | ⟨k, k', x, hk, -⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩)
  · obtain ⟨R, hR, -, h⟩ := hc
    simp only [tyCompatIn, qtCompatIn, Bool.and_eq_true] at h
    obtain ⟨c, c', h1, h2, -, -, hm⟩ := hR 0 0 h.2
    have e1 : (LUC.comps 0)[0]? = some (unionU false) := rfl
    have e2 : (LUC.comps 1)[0]? = some unionUC := rfl
    rw [e1] at h1; rw [e2] at h2; cases h1; cases h2
    obtain ⟨-, -, hc⟩ := hm rfl
    change MembersCorrespond R _ [{ name := some "a", type := intTy, offset := 0 }, { name := some "b", type := longTy, offset := 0 }]
      [{ name := some "a", type := intTy, offset := 0 }, { name := some "c", type := longTy, offset := 0 }] at hc
    obtain ⟨σ, hp, hl, ha⟩ := hc
    match σ, hp, hl, ha with
    | [_, y], hp, _, ha =>
      have hy := hp.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_singleton_self y))
      simp only [List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> simp [memberMatch] at ha
  · rcases hk with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> cases h₁
  · cases h₁
  · cases h₁

/-- **Pointers to incompatible complex types are not read**: `double
_Complex *` read as `float _Complex *` is undefined (no case of
the types are not compatible). -/
theorem not_ok_complex_ptr (v : Val) :
    ¬ VaArgOK L 0 (.pointer (.mk (.complex .double) {} none)) 0 (.pointer (.mk (.complex .float) {} none)) v := by
  rintro (hc | ⟨k, k', x, hk, -⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩)
  · exact not_compat (fun _ => rfl) hc
  · rcases hk with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> cases h₁
  · cases h₁
  · cases h₁

/-- **Pointers to incompatible atomic types are not read**: `_Atomic int *`
read as `_Atomic long *` is undefined (6.2.5p27: `_Atomic int` and
`_Atomic long` are not compatible). -/
theorem not_ok_atomic_int_long (v : Val) :
    ¬ VaArgOK L 0 (.pointer (.mk (.atomic (.int .int) 4 4) {} none)) 0 (.pointer (.mk (.atomic (.int .long) 8 8) {} none)) v := by
  rintro (hc | ⟨k, k', x, hk, -⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩)
  · exact not_compat (fun _ => rfl) hc
  · rcases hk with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> cases h₁
  · cases h₁
  · cases h₁

/-- **And a structure with a flexible array member, held atomically:**
`_Atomic(struct F) *` from the unit with `char data[]` read as
`_Atomic(struct F) *` in the one with `char data[1]`: compatible (C17
6.7.6.2p6, 6.2.5p27). -/
theorem ok_atomic_flexible_ptr (v : Val) :
    VaArgOK LF 0 (ptrTo (.atomic (.composite 0) 16 16)) 1 (ptrTo (.atomic (.composite 0) 16 16)) v := by
  refine .inl ⟨r00, fun a b h => ?_, fun h => absurd h (by decide), by decide⟩
  simp only [r00, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, by show _ ∧ _; decide +kernel⟩⟩

/-- `int (*)(int, int (*)[k])`, for an array length `k`. -/
def fnPtrArr (k : ArrayLen) : CType :=
  .pointer (.mk (.function (.mk intTy [intTy, .mk (.pointer (.mk (.array intTy k) {} none)) {} none] false true)) {} none)

/-- **Function pointers whose array parameters have incompatible element
types are not read**: `int (*)(int, int (*)[2])` read as `int (*)(int,
long (*)[*])` is undefined (the lengths are compatible, the element
types not). -/
theorem not_ok_vla_fn_ptr (v : Val) :
    ¬ VaArgOK L 0 (fnPtrArr (.fixed 2))
      0 (.pointer (.mk (.function (.mk intTy [intTy, .mk (.pointer (.mk (.array longTy .unspecified) {} none)) {} none]
        false true)) {} none)) v := by
  rintro (hc | ⟨k, k', x, hk, -⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩)
  · exact not_compat (fun _ => rfl) hc
  · rcases hk with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> cases h₁
  · cases h₁
  · cases h₁

/-- **Pointers naming a variable length array:** `int (*)(int, int
(*)[2])` read as `int (*)(int, int (*)[*])`, compatible (C17 6.7.6.2p6,
6.7.6.3p15; `arrayLenCompat`). -/
theorem ok_vla_fn_ptr (v : Val) : VaArgOK L 0 (fnPtrArr (.fixed 2)) 0 (fnPtrArr .unspecified) v :=
  .inl (Linked.compatTy_none (by decide))

/-- **And a variable length array's pointer:** `int (*)[n]`, the decayed
`int a[2][n]`, read as `int (*)[2]`, is compatible by its type whatever
`n` holds (`arrayLenCompat`, C17 6.7.6.2p6); the lengths are compared by
value by `VaShape` (`va_shape_vla`). -/
theorem ok_vla_ptr (v : Val) :
    VaArgOK L 0 (.pointer (.mk (.array intTy (.variable "n")) {} none)) 0
      (.pointer (.mk (.array intTy (.fixed 2)) {} none)) v :=
  .inl (Linked.compatTy_none (by decide))

/-- **But not with incompatible elements:** `int (*)[n]` read as
`char (*)[2]` is undefined whatever `n` holds (7.16.1.1p2: the element
types `int` and `char` are not compatible). -/
theorem not_ok_vla_elem (v : Val) :
    ¬ VaArgOK L 0 (.pointer (.mk (.array intTy (.variable "n")) {} none)) 0
      (.pointer (.mk (.array (.mk (.int .char) {} none) (.fixed 2)) {} none)) v := by
  rintro (hc | ⟨k, k', x, hk, -⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩)
  · exact not_compat (fun _ => rfl) hc
  · rcases hk with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> cases h₁
  · cases h₁
  · cases h₁

/-- **And pointers to an aligned typedef's type:** `&x` for `AI x`, with
`typedef int AI __attribute__((aligned(8)))`, read as `int *`: compatible,
the alignment being no qualifier (`qtCompatIn` compares `Quals.cvr`);
read as `const int *`, not. -/
theorem ok_aligned_ptr (v : Val) :
    VaArgOK L 0 (.pointer (.mk (.int .int) { align := 8 } (some "AI"))) 0 (.pointer (.mk (.int .int) {} none)) v ∧
      ¬ VaArgOK L 0 (.pointer (.mk (.int .int) { align := 8 } (some "AI"))) 0
        (.pointer (.mk (.int .int) { const := true } none)) v := by
  refine ⟨.inl (Linked.compatTy_none (by decide)), ?_⟩
  rintro (hc | ⟨k, k', x, hk, -⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩)
  · exact not_compat (fun _ => rfl) hc
  · rcases hk with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> cases h₁
  · cases h₁
  · cases h₁

/-- **Pointers to complex types:** `(double _Complex *)0` passed and read
as `double _Complex *`: the same type, compatible (`Linked.CompatTy`). -/
theorem ok_complex_ptr (v : Val) :
    VaArgOK L 0 (.pointer (.mk (.complex .double) {} none)) 0 (.pointer (.mk (.complex .double) {} none)) v :=
  .inl (Linked.compatTy_none (by decide))

/-- **And pointers to atomic versions of those:** `(_Atomic(double
_Complex) *)0` passed and read as itself: the same type, compatible
(`tyCompatIn` compares atomic types by their bases, 6.2.5p27). -/
theorem ok_atomic_complex_ptr (v : Val) :
    VaArgOK L 0 (.pointer (.mk (.atomic (.complex .double) 16 16) {} none)) 0
      (.pointer (.mk (.atomic (.complex .double) 16 16) {} none)) v :=
  .inl (Linked.compatTy_none (by decide))

/-! ### The macros (`Red.vaStart` ... `Red.vaArgSseOvf`)

The activation has the frame of the call: the areas 1 and 2, and
`gp_offset` 8 past the named `int n`. `ap` is block 0, and `apAt gp o`
the memory in which it holds `gp_offset` `gp` and `overflow_arg_area`
at offset `o` of the overflow area. -/

def apTy : QualType := .mk (.pointer (.mk (.composite 0) {} none)) {} none
def voidTy : QualType := .mk .void {} none
def apE : Ast.Expr := .mk (.var (.local "ap")) apTy .rvalue default

def startR (p : Ptr) : RExpr := .op (.builtin .vaStart #[apE] "__builtin_va_start" false) voidTy [.val (.ptr p) []]
def endR (p : Ptr) : RExpr := .op (.builtin .vaEnd #[apE] "__builtin_va_end" false) voidTy [.val (.ptr p) []]
def copyR (d s : Ptr) : RExpr :=
  .op (.builtin .vaCopy #[apE, apE] "__builtin_va_copy" false) voidTy [.val (.ptr d) [], .val (.ptr s) []]
def argR (t : QualType) (p : Ptr) : RExpr := .op (.vaArg apE) t [.val (.ptr p) []]

def frame : VaFrame := ⟨1, 2, 8, vaGpEnd, 0⟩
def actVa : Act := { unit := 0, fn := default, body := default, locals := fun _ => none, va := some frame }
def actNo : Act := { actVa with va := none }
def X : Ctx := ⟨L, actVa⟩

def ap : Ptr := .blk 0 0 .whole

def apBytes (gp o : Nat) : List AByte :=
  (bytesOfInt 4 gp).map .int ++ (bytesOfInt 4 vaGpEnd).map .int ++ ptrFrags (.blk 2 o .whole) ++ ptrFrags (.blk 1 0 .whole)

def apAt (gp o : Nat) (m : Mem := mVa) : Mem := m.setAt 0 0 (apBytes gp o)

/-- `va_start` writes what the psABI's does: `apBytes 8 0`; for a frame
whose named parameters took all six registers and 8 bytes of the stack,
`gp_offset` 48 and `overflow_arg_area` past those 8 bytes. -/
theorem vaListBytes_frame : vaListBytes frame = apBytes 8 0 ∧ vaListBytes ⟨1, 2, 48, vaGpEnd, 8⟩ = apBytes 48 8 :=
  ⟨rfl, rfl⟩

/-- For a frame past a named `int` and a named `double`, `va_start`
writes `fp_offset` 64 at offset 4. -/
theorem vaListBytes_fp : vaListBytes ⟨1, 2, 8, 64, 0⟩ =
    (bytesOfInt 4 8).map .int ++ (bytesOfInt 4 64).map .int ++ ptrFrags (.blk 2 0 .whole) ++ ptrFrags (.blk 1 0 .whole) :=
  rfl

theorem resolve_of {M : Mem} {b : BlockId} {blk : Block} {off n al : Nat} (hb : M.blocks b = some blk)
    (hk : blk.alive = true ∧ blk.isObject = true) (hs : off + n ≤ blk.size) (hal : al ∣ blk.align) (ho : al ∣ off) :
    M.Resolve (.blk b off .whole) n al b off :=
  .blk hb hk.1 hk.2 hs (aligned_of hb hal ho)

/-- A pointer member holding a pointer's fragments reads as nothing else. -/
theorem field_frags {m m' : Mem} {p q : Ptr} (h : VaPtrField m (ptrFrags p) m' q) : q = p :=
  (field_frags_eq h).2

/-- Bytes never written do not read as a pointer. -/
theorem field_undef_none {m m' : Mem} {q : Ptr} (h : Mem.Decode m .ptr (List.replicate 8 .undef) m' (.ptr q)) : False := by
  cases h with
  | ptrWhole hw => simp [Mem.wholePtr, List.replicate] at hw
  | ptrInts _ _ hi => simp [Mem.intBytes, List.replicate, List.mapM_cons, Mem.intByte] at hi

/-- A pointer member never written reads as the null address. -/
theorem field_undef {m : Mem} : VaPtrField m (List.replicate 8 .undef) m (.addr 0) :=
  .none fun _ _ h => field_undef_none h

/-- **No pointer member of a `va_list` blocks a read**: whatever its
bytes, `VaPtrField` holds, a decoded pointer or, when none decodes, the
null address. -/
theorem vaPtrField_total (m : Mem) (bs : List AByte) : ∃ m' q, VaPtrField m bs m' q := by
  by_cases h : ∃ m' q, Mem.Decode m .ptr bs m' (.ptr q)
  · obtain ⟨m', q, h⟩ := h
    exact ⟨m', q, .dec h⟩
  · exact ⟨m, .addr 0, .none fun m' q h' => h ⟨m', q, h'⟩⟩

/-- **So each reading asks only for its own offset**: `VaListGet` holds
once the structure resolves and `gp_offset` decodes (it never reads
`fp_offset`), and `VaListGetFp` once `fp_offset` decodes (it never reads
`gp_offset`); neither pointer member can stop it. The INTEGER overflow
rule thus asks nothing of `fp_offset` or `reg_save_area`'s bytes, and
the SSE one nothing of `gp_offset` or `reg_save_area`'s, as GCC's
expansions load neither. -/
theorem vaListGet_of_gp {m : Mem} {p : Ptr} {b : BlockId} {off : Nat} {blk : Block} {m₁ : Mem} {g : Int}
    (hR : m.Resolve (m.norm p) vaListSize 8 b off) (hb : m.blocks b = some blk)
    (hd : Mem.Decode (m.commit p true) (.int 4 false) (Mem.getBytes blk off 4) m₁ (.int g)) :
    ∃ m₃ ovf reg, VaListGet m p b off m₃ g.toNat ovf reg := by
  obtain ⟨m₂, ovf, h₂⟩ := vaPtrField_total m₁ (Mem.getBytes blk (off + 8) 8)
  obtain ⟨m₃, reg, h₃⟩ := vaPtrField_total m₂ (Mem.getBytes blk (off + 16) 8)
  exact ⟨m₃, ovf, reg, .mk hR hb hd h₂ h₃⟩

theorem vaListGetFp_of_fp {m : Mem} {p : Ptr} {b : BlockId} {off : Nat} {blk : Block} {m₁ : Mem} {f : Int}
    (hR : m.Resolve (m.norm p) vaListSize 8 b off) (hb : m.blocks b = some blk)
    (hd : Mem.Decode (m.commit p true) (.int 4 false) (Mem.getBytes blk (off + 4) 4) m₁ (.int f)) :
    ∃ m₃ ovf reg, VaListGetFp m p b off m₃ f.toNat ovf reg := by
  obtain ⟨m₂, ovf, h₂⟩ := vaPtrField_total m₁ (Mem.getBytes blk (off + 8) 8)
  obtain ⟨m₃, reg, h₃⟩ := vaPtrField_total m₂ (Mem.getBytes blk (off + 16) 8)
  exact ⟨m₃, ovf, reg, .mk hR hb hd h₂ h₃⟩

/-- Reading a `va_list` at block 0 that holds `l`, and pointer members
that read as `po` and `pr`. -/
theorem get_fields {M : Mem} {blk : Block} (l : List (BitVec 8)) (g : Nat) (po pr : Ptr) (hb : M.blocks 0 = some blk)
    (hk : blk.alive = true ∧ blk.isObject = true) (hs : 24 ≤ blk.size) (hal : 8 ∣ blk.align)
    (hl : bytesAt M 0 0 4 = l.map .int) (hg : (intOfBytes false l).toNat = g)
    (ho : VaPtrField M (bytesAt M 0 8 8) M po) (hr : VaPtrField M (bytesAt M 0 16 8) M pr) :
    VaListGet M ap 0 0 M g po pr := by
  subst hg
  refine .mk (m₁ := M) (m₂ := M) (resolve_of hb hk hs hal (Nat.dvd_zero 8)) hb ?_ ?_ ?_
  · rw [getBytes_at hb, hl]
    exact .int (noFrags _ _ (by simp [isFrag])) (intBytes_ints _ _)
  · rw [getBytes_at hb]; exact ho
  · rw [getBytes_at hb]; exact hr

/-- Reading a `va_list` at block 0 for an SSE `va_arg` (`VaListGetFp`):
`fp_offset` holding `l`, and pointer members that read as `po` and
`pr`. -/
theorem getFp_fields {M : Mem} {blk : Block} (l : List (BitVec 8)) (f : Nat) (po pr : Ptr) (hb : M.blocks 0 = some blk)
    (hk : blk.alive = true ∧ blk.isObject = true) (hs : 24 ≤ blk.size) (hal : 8 ∣ blk.align)
    (hl : bytesAt M 0 4 4 = l.map .int) (hf : (intOfBytes false l).toNat = f)
    (ho : VaPtrField M (bytesAt M 0 8 8) M po) (hr : VaPtrField M (bytesAt M 0 16 8) M pr) :
    VaListGetFp M ap 0 0 M f po pr := by
  subst hf
  refine .mk (m₁ := M) (m₂ := M) (resolve_of hb hk hs hal (Nat.dvd_zero 8)) hb ?_ ?_ ?_
  · rw [getBytes_at hb, Nat.zero_add, hl]
    exact .int (noFrags _ _ (by simp [isFrag])) (intBytes_ints _ _)
  · rw [getBytes_at hb]; exact ho
  · rw [getBytes_at hb]; exact hr

/-- A pointer member holding a pointer's fragments reads as it. -/
theorem field_of {M : Mem} {bs : List AByte} {p : Ptr} (h : bs = ptrFrags p) : VaPtrField M bs M p := by
  subst h; exact .dec (.ptrWhole (wholePtr_frags _))

/-- Reading a `va_list` at block 0 that holds `l`, `po` and `pr`. -/
theorem get_of {M : Mem} {blk : Block} (l : List (BitVec 8)) (g : Nat) (po pr : Ptr) (hb : M.blocks 0 = some blk)
    (hk : blk.alive = true ∧ blk.isObject = true) (hs : 24 ≤ blk.size) (hal : 8 ∣ blk.align)
    (hl : bytesAt M 0 0 4 = l.map .int) (hg : (intOfBytes false l).toNat = g)
    (ho : bytesAt M 0 8 8 = ptrFrags po) (hr : bytesAt M 0 16 8 = ptrFrags pr) :
    VaListGet M ap 0 0 M g po pr :=
  get_fields l g po pr hb hk hs hal hl hg (field_of ho) (field_of hr)

/-- An integer load. -/
theorem load_of {M : Mem} {b : BlockId} {blk : Block} {off n al : Nat} {s : Bool} (l : List (BitVec 8)) (x : Int)
    (hb : M.blocks b = some blk) (hk : blk.alive = true ∧ blk.isObject = true) (hs : off + n ≤ blk.size)
    (hal : al ∣ blk.align) (ho : al ∣ off) (hl : bytesAt M b off n = l.map .int) (hx : intOfBytes s l = x) :
    M.Load (.int n s) al (.blk b off .whole) b off M (.int x) := by
  subst hx
  refine .mk (resolve_of hb hk hs hal ho) hb ?_
  rw [getBytes_at hb]
  change Mem.Decode _ _ (bytesAt M b off n) _ _
  rw [hl]
  exact .int (noFrags _ _ (by simp [isFrag])) (intBytes_ints _ _)

/-- An integer load from a block whose address makes it aligned
(`Mem.Aligned`), whatever the block's alignment. -/
theorem loadA_of {M : Mem} {b : BlockId} {blk : Block} {off n al : Nat} {s : Bool} (l : List (BitVec 8)) (x : Int)
    (hb : M.blocks b = some blk) (hk : blk.alive = true ∧ blk.isObject = true) (hs : off + n ≤ blk.size)
    (hal : M.Aligned (.blk b off .whole) al) (hl : bytesAt M b off n = l.map .int) (hx : intOfBytes s l = x) :
    M.Load (.int n s) al (.blk b off .whole) b off M (.int x) := by
  subst hx
  refine .mk (.blk hb hk.1 hk.2 hs hal) hb ?_
  rw [getBytes_at hb]
  change Mem.Decode _ _ (bytesAt M b off n) _ _
  rw [hl]
  exact .int (noFrags _ _ (by simp [isFrag])) (intBytes_ints _ _)

/-- A pointer load. -/
theorem loadPtr_of {M : Mem} {b : BlockId} {blk : Block} {off : Nat} (q : Ptr)
    (hb : M.blocks b = some blk) (hk : blk.alive = true ∧ blk.isObject = true) (hs : off + 8 ≤ blk.size)
    (hal : 8 ∣ blk.align) (ho : 8 ∣ off) (hl : bytesAt M b off 8 = ptrFrags q) :
    M.Load .ptr 8 (.blk b off .whole) b off M (.ptr q) := by
  refine .mk (resolve_of hb hk hs hal ho) hb ?_
  rw [getBytes_at hb]
  change Mem.Decode _ _ (bytesAt M b off 8) _ _
  rw [hl]
  exact .ptrWhole (wholePtr_frags _)

/-- Reading a `va_list` at block 0 for an SSE `va_arg`, with whole
pointer members. -/
theorem getFp_of {M : Mem} {blk : Block} (l : List (BitVec 8)) (f : Nat) (po pr : Ptr) (hb : M.blocks 0 = some blk)
    (hk : blk.alive = true ∧ blk.isObject = true) (hs : 24 ≤ blk.size) (hal : 8 ∣ blk.align)
    (hl : bytesAt M 0 4 4 = l.map .int) (hf : (intOfBytes false l).toNat = f)
    (ho : bytesAt M 0 8 8 = ptrFrags po) (hr : bytesAt M 0 16 8 = ptrFrags pr) :
    VaListGetFp M ap 0 0 M f po pr :=
  getFp_fields l f po pr hb hk hs hal hl hf (field_of ho) (field_of hr)

theorem ptrAdd_of {M : Mem} {b : BlockId} {blk : Block} (k : Nat) (hb : M.blocks b = some blk)
    (hk : blk.alive = true ∧ blk.isObject = true) (hs : k ≤ blk.size) : M.PtrAdd (.blk b 0 .whole) k (.blk b k .whole) := by
  have h := Mem.PtrAdd.blk (off := 0) (s := .whole) (k := k) hb hk.1 hk.2 (Nat.zero_le _) (by omega) (by omega)
  simpa using h

/-- **`va_start` sets `ap`** to the first variadic argument. -/
theorem va_start_sets :
    Red X (startR ap) mVa (.val .void []) (((mVa.commit ap true).setAt 0 0 (vaListBytes frame)).setLive 0 0 true) :=
  .vaStart rfl (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl (by writable_bytes) rfl

theorem va_start_mem : ((mVa.commit ap true).setAt 0 0 (vaListBytes frame)).setLive 0 0 true = (apAt 8 0).setLive 0 0 true :=
  rfl

/-- **And `ap` then reads as the psABI's `va_list`**: `gp_offset` 8, the
overflow area's start and the register save area's. -/
theorem va_start_reads : VaListGet (apAt 8 0) ap 0 0 (apAt 8 0) 8 (.blk 2 0 .whole) (.blk 1 0 .whole) :=
  get_of (bytesOfInt 4 8) _ _ _ rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **`va_start` outside a variadic function has no step**, so it is
undefined (C11 7.16.1.4p4: there is no rightmost parameter before a
`, ...`; not a constraint, so no diagnostic is required, though the
frontend rejects it). -/
theorem va_start_nonvariadic_no_step (r' : RExpr) (m' : Mem) : ¬ Red ⟨L, actNo⟩ (startR ap) mVa r' m' := by
  intro h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | vaStart hv => cases hv

/-- `ap` in `M`, holding `gp_offset` `gp` and `overflow_arg_area` at `o`. -/
theorem get_ap {M : Mem} (gp o : Nat) {blk : Block} (hb : M.blocks 0 = some blk)
    (hk : blk.alive = true ∧ blk.isObject = true) (hs : 24 ≤ blk.size) (hal : 8 ∣ blk.align)
    (hl : bytesAt M 0 0 4 = (bytesOfInt 4 gp).map .int) (hg : (intOfBytes false (bytesOfInt 4 gp)).toNat = gp)
    (ho : bytesAt M 0 8 8 = ptrFrags (.blk 2 o .whole)) (hr : bytesAt M 0 16 8 = ptrFrags (.blk 1 0 .whole)) :
    VaListGet M ap 0 0 M gp (.blk 2 o .whole) (.blk 1 0 .whole) :=
  get_of _ _ _ _ hb hk hs hal hl hg ho hr

/-- The memory after `va_arg` from the register save area. -/
def afterReg (M : Mem) (gp : Nat) : Mem := M.setAt 0 0 ((bytesOfInt 4 gp).map .int)

/-- `va_arg` steps only on the System V target (`Red.vaArgReg`,
`Red.vaArgOvf`, `Red.vaArgSse`, `Red.vaArgSseOvf`); stated before the tests that build its steps, so that a
change of the rules' premises fails here first. -/
theorem va_arg_sysv {X : Ctx} {t : QualType} {p : Ptr} {m r' m'} (h : Red X (argR t p) m r' m') :
    X.L.target.vaList = .sysvX86_64 := by
  cases h <;> first | assumption | (exfalso; simp_all; done) | contradiction

/-- **`va_arg(ap, int)` reads the first argument, 5, from the register
save area, and advances `gp_offset` by 8.** -/
theorem va_arg_first : Red X (argR intTy ap) (apAt 8 0) (.val (.int 5) []) (afterReg (apAt 8 0) 16) :=
  .vaArgReg (w := 1) rfl rfl (get_ap 8 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (ptrAdd_of 8 rfl ⟨rfl, rfl⟩ (by decide))
    (load_of [5, 0, 0, 0] 5 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)) (.inl ⟨.blk rfl, rfl, (ok_compatible _)⟩)
    rfl (by writable_bytes) rfl (by va_shape)

theorem va_arg_first_next : VaListGet (afterReg (apAt 8 0) 16) ap 0 0 (afterReg (apAt 8 0) 16) 16 (.blk 2 0 .whole) (.blk 1 0 .whole) := by
  ap_get 16 0

/-- **The second, a `long`, is read as `long`**, and the fourth, a
`char *`, as `void *` (the exception), with the pointer's provenance. -/
theorem va_arg_long : Red X (argR longTy ap) (apAt 16 0) (.val (.int 7) []) (afterReg (apAt 16 0) 24) :=
  .vaArgReg (w := 1) rfl rfl (get_ap 16 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (ptrAdd_of 16 rfl ⟨rfl, rfl⟩ (by decide))
    (load_of [7, 0, 0, 0, 0, 0, 0, 0] 7 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide))
    (.inl ⟨.blk rfl, rfl, (.inl (Linked.compatTy_none rfl))⟩) rfl (by writable_bytes) rfl (by va_shape)

theorem va_arg_char_as_void : Red X (argR voidPtrTy ap) (apAt 32 0) (.val (.ptr sPtr) []) (afterReg (apAt 32 0) 40) :=
  .vaArgReg (w := 1) rfl rfl (get_ap 32 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (ptrAdd_of 32 rfl ⟨rfl, rfl⟩ (by decide))
    (loadPtr_of sPtr rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide)) (.inl ⟨.blk rfl, rfl, (ok_void_char _).2.1⟩) rfl (by writable_bytes) rfl (by va_shape)

/-- **The signed/unsigned exception, in a step:** the `int` 5 read as
`unsigned`. -/
theorem va_arg_int_as_uint : Red X (argR uintTy ap) (apAt 8 0) (.val (.int 5) []) (afterReg (apAt 8 0) 16) :=
  .vaArgReg (w := 1) rfl rfl (get_ap 8 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (ptrAdd_of 8 rfl ⟨rfl, rfl⟩ (by decide))
    (load_of [5, 0, 0, 0] 5 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)) (.inl ⟨.blk rfl, rfl, ok_int_as_uint⟩)
    rfl (by writable_bytes) rfl (by va_shape)

/-- The call's one variadic argument, `(enum E *)&s` from unit 0, where
`enum E` is entry 0 of the table; the reading function is unit 1's,
where it is entry 1 (`LE`). -/
def mVaEnum : Mem :=
  base.vaInstall 1 2 (match vaLayout T 8 48 0 [⟨0, ptrTo (.enum 0), .ptr sPtr⟩] with | some (l, _) => l | none => [])

def XEnum : Ctx := ⟨LE, { actVa with unit := 1 }⟩

/-- **Across units, `va_arg(ap, enum E *)` reads the pointer**, checked
against the stored argument's type in the caller's table (`VaArgOK LE 0
_ 1 _`, `ok_enum_ptr`), and advances `gp_offset` by 8. -/
theorem va_arg_enum_ptr_cross :
    Red XEnum (argR (.mk (ptrTo (.enum 1)) {} none) ap) (apAt 8 0 mVaEnum) (.val (.ptr sPtr) [])
      (afterReg (apAt 8 0 mVaEnum) 16) :=
  .vaArgReg (w := 1) rfl rfl (get_ap 8 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (ptrAdd_of 8 rfl ⟨rfl, rfl⟩ (by decide))
    (loadPtr_of sPtr rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide)) (.inl ⟨.blk rfl, rfl, (ok_enum_ptr _).1⟩)
    rfl (by writable_bytes) rfl (by va_shape)

/-- The memory after `va_arg` from the overflow area. -/
def afterOvf (M : Mem) (o : Nat) : Mem := M.setAt 0 8 (ptrFrags (.blk 2 o .whole))

/-- **Past the registers, `va_arg` reads the overflow area**: with
`gp_offset` 48, the `int` 11 at its start, and `overflow_arg_area`
advances by 8. -/
theorem va_arg_overflow : Red X (argR intTy ap) (apAt 48 0) (.val (.int 11) []) (afterOvf (apAt 48 0) 8) :=
  .vaArgOvf (w := 1) rfl rfl (get_ap 48 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (.blk rfl) rfl (fun h => by cases h) rfl
    (load_of [11, 0, 0, 0] 11 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)) (.inl ⟨rfl, (ok_compatible _)⟩)
    rfl (by writable_bytes) rfl (by va_shape) (.inBlock rfl (by decide))

theorem va_arg_overflow_next :
    VaListGet (afterOvf (apAt 48 0) 8) ap 0 0 (afterOvf (apAt 48 0) 8) 48 (.blk 2 8 .whole) (.blk 1 0 .whole) := by
  ap_get 48 8

/-- **A 16-byte argument in the overflow area is read at the next
multiple of 16** (psABI §3.5.7, *The va_arg Macro*, step 7): with
`overflow_arg_area` at 8, the `__int128` at 16, and `overflow_arg_area`
goes to 32, one past the area's end, still a pointer into it
(`VaOvfNext.inBlock`). -/
theorem va_arg_overflow_int128 :
    Red X (argR i128Ty ap) (apAt 48 8) (.val (.int (2 ^ 70)) []) (afterOvf (apAt 48 8) 32) :=
  .vaArgOvf (w := 2) (o' := 16) rfl rfl (get_ap 48 8 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (.blk rfl) rfl (fun _ => .inl (by decide)) rfl
    (load_of (bytesOfInt 16 (2 ^ 70)) _ rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide))
    (.inl ⟨rfl, (.inl (Linked.compatTy_none rfl))⟩) rfl (by writable_bytes) rfl (by va_shape) (.inBlock rfl (by decide))

/-- The call `h(1, 2, 3, 4, 5, 6, 7, 8L, 9L)` of
`SemTestsVarargsFrontend.frontend_va_seven_named`: seven named `long`s
take the six registers and 8 bytes of the stack (`vaFixed` = (48, 48, 8)),
so the variadic `long`s 8 and 9 are in the overflow area at 8 and 16. -/
def mVa7 : Mem :=
  base.vaInstall 1 2 (match vaLayout T 48 48 8 [arg longTy 8, arg longTy 9] with | some (l, _) => l | none => [])

/-- **`va_arg(ap, long)` reads 8 and then 9** from `va_start`'s cursor
past the named stack bytes (`vaListBytes_frame`: `overflow_arg_area` at
8), each from its own slot. -/
theorem va_arg_seven_named :
    Red X (argR longTy ap) (apAt 48 8 mVa7) (.val (.int 8) []) (afterOvf (apAt 48 8 mVa7) 16) ∧
      Red X (argR longTy ap) (apAt 48 16 mVa7) (.val (.int 9) []) (afterOvf (apAt 48 16 mVa7) 24) :=
  ⟨.vaArgOvf (w := 1) (o' := 8) rfl rfl (get_ap 48 8 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)) (by decide) (.blk rfl) rfl (fun h => by cases h) rfl
    (load_of (b := 2) (off := 8) (s := true) [8, 0, 0, 0, 0, 0, 0, 0] 8 rfl ⟨rfl, rfl⟩ (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (.inl ⟨rfl, (.inl (Linked.compatTy_none rfl))⟩) rfl (by writable_bytes) rfl (by va_shape) (.inBlock rfl (by decide)),
   .vaArgOvf (w := 1) (o' := 16) rfl rfl (get_ap 48 16 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)) (by decide) (.blk rfl) rfl (fun h => by cases h) rfl
    (load_of (b := 2) (off := 16) (s := true) [9, 0, 0, 0, 0, 0, 0, 0] 9 rfl ⟨rfl, rfl⟩ (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (.inl ⟨rfl, (.inl (Linked.compatTy_none rfl))⟩) rfl (by writable_bytes) rfl (by va_shape) (.inBlock rfl (by decide))⟩

/-- `ap` holding `gp_offset` 48 and an unresolved ambiguous
`overflow_arg_area`, one past the end of block 3 and the start of the
overflow area (2). -/
def apAmbHi : Mem :=
  mVa.setAt 0 0 ((bytesOfInt 4 48).map .int ++ (bytesOfInt 4 vaGpEnd).map .int ++ ptrFrags (.amb 3 2 0 .whole) ++
    ptrFrags (.blk 1 0 .whole))

/-- **A read from the overflow area through an ambiguous pointer commits
it** to the overflow area (`Mem.commit`), as an access does: the `int`
11, and every copy of the pointer then resolves to block 2. -/
theorem va_arg_ovf_commits :
    Red X (argR intTy ap) apAmbHi (.val (.int 11) [])
      ((apAmbHi.commit (.amb 3 2 0 .whole) true).setAt 0 8 (ptrFrags (.blk 2 8 .whole))) :=
  .vaArgOvf (w := 1) (bo := 2) (oo := 0) (o' := 0) rfl rfl
    (get_of (bytesOfInt 4 48) 48 (.amb 3 2 0 .whole) (.blk 1 0 .whole) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (by decide) (.ambHi rfl) rfl (fun h => by cases h) rfl
    (load_of (b := 2) (off := 0) (s := true) [11, 0, 0, 0] 11 rfl ⟨rfl, rfl⟩ (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (.inl ⟨rfl, (ok_compatible _)⟩) rfl (by writable_bytes) rfl (by va_shape) (.inBlock rfl (by decide))

/-- `apAt 8 0` with `ap`'s structure shared with the environment, as
passing `ap` to `vprintf` shares it (`ExposeClosure`: a pointer to it is
a root of the call). -/
def apShared : Mem :=
  match (apAt 8 0).blocks 0 with
  | some blk => (apAt 8 0).update 0 { blk with shared := true }
  | none => apAt 8 0

/-- **A shared `va_list` makes both areas reachable** (`Mem.Reachable`),
through the whole pointers it holds (`reg_save_area` at 16 to `R`,
`overflow_arg_area` at 8 to `O`), so the call's sharing closure shares
them, and the environment reads the arguments from the bytes: no rule
of its own is needed to hand a `va_list` to an external function. -/
theorem va_list_shares_areas : apShared.Reachable [] 1 ∧ apShared.Reachable [] 2 :=
  ⟨⟨⟨_, rfl, rfl⟩, .inr (.inr ⟨0, _, 16, rfl, rfl, rfl, by decide, .blk 1 0 .whole, by decide, .inl ⟨0, _, rfl⟩⟩)⟩,
   ⟨⟨_, rfl, rfl⟩, .inr (.inr ⟨0, _, 8, rfl, rfl, rfl, by decide, .blk 2 0 .whole, by decide, .inl ⟨0, _, rfl⟩⟩)⟩⟩

/-- `ap` at `gp_offset` 8 over a register save area (1) that is the
environment's, holding the `int` 5 at 8 and no slot record: a `va_list`
that an external variadic function started and passed to a function of
the units (C11 7.16p3). -/
def mEnvArea : Mem :=
  ((apAt 8 0 base).update 1 { blkOf .unknown 176 16 128 with owner := .envHeap }).setAt 1 8 ((bytesOfInt 4 5).map .int)

/-- **`va_arg` reads an area of the environment's** without the record's
checks (`VaEnvArea`, a refinement): the `int` 5. -/
theorem va_arg_env_area : Red X (argR intTy ap) mEnvArea (.val (.int 5) []) (afterReg mEnvArea 16) :=
  .vaArgReg (w := 1) (u := 0) (t := intTy.ty) (sf := 0) (bo := 0) (oo := 0) rfl rfl
    (get_ap 8 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
    (ptrAdd_of 8 rfl ⟨rfl, rfl⟩ (by decide))
    (load_of [5, 0, 0, 0] 5 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide))
    (.inr ⟨_, rfl, by decide⟩) rfl (by writable_bytes) rfl (by va_shape)

/-- `mEnvArea` with `overflow_arg_area` never written: a list whose
arguments all fit in registers may leave it so (`VaPtrField`). -/
def mEnvNoOvf : Mem := mEnvArea.setAt 0 8 (List.replicate 8 .undef)

/-- **A register read from an area of the environment's does not look at
`overflow_arg_area`** (`VaCursor` is the slot check's): the `int` 5. -/
theorem va_arg_env_no_cursor : Red X (argR intTy ap) mEnvNoOvf (.val (.int 5) []) (afterReg mEnvNoOvf 16) :=
  .vaArgReg (w := 1) (u := 0) (t := intTy.ty) (sf := 0) (bo := 0) (oo := 0) rfl rfl
    (get_fields (bytesOfInt 4 8) 8 (.addr 0) (.blk 1 0 .whole) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by rw [show bytesAt mEnvNoOvf 0 8 8 = List.replicate 8 .undef by decide]; exact field_undef)
      (field_of (by decide))) (by decide)
    (ptrAdd_of 8 rfl ⟨rfl, rfl⟩ (by decide))
    (load_of [5, 0, 0, 0] 5 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide))
    (.inr ⟨_, rfl, by decide⟩) rfl (by writable_bytes) rfl (by va_shape)

/-- `ap` at `gp_offset` 48 over an overflow area (2) of the
environment's holding the `int` 11 at its start, with `reg_save_area`
never written: the psABI lets an external variadic function whose named
parameters take all the registers omit the register save area. -/
def mEnvStk : Mem :=
  ((base.update 2 { blkOf .unknown 32 16 512 with owner := .envHeap }).setAt 2 0 ((bytesOfInt 4 11).map .int)).setAt 0 0
    ((bytesOfInt 4 48).map .int ++ (bytesOfInt 4 vaGpEnd).map .int ++ ptrFrags (.blk 2 0 .whole))

/-- **A read from the overflow area of an environment's list does not
need a `reg_save_area`**: the `int` 11. -/
theorem va_arg_env_no_reg : Red X (argR intTy ap) mEnvStk (.val (.int 11) []) (afterOvf mEnvStk 8) :=
  .vaArgOvf (w := 1) (o' := 0) (u := 0) (t := intTy.ty) (sf := 0) rfl rfl
    (get_fields (bytesOfInt 4 48) 48 (.blk 2 0 .whole) (.addr 0) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (field_of (by decide))
      (by
        rw [show bytesAt mEnvStk 0 16 8 = List.replicate 8 .undef by decide]
        exact .none fun m' q h => by
          cases h with
          | ptrWhole hw => simp [Mem.wholePtr, List.replicate] at hw
          | ptrInts _ _ hi => simp [Mem.intBytes, List.replicate, List.mapM_cons, Mem.intByte] at hi))
    (by decide) (.blk rfl) rfl (fun h => by cases h) rfl
    (load_of (b := 2) (off := 0) (s := true) [11, 0, 0, 0] 11 rfl ⟨rfl, rfl⟩ (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (.inr ⟨_, rfl, by decide⟩) rfl (by writable_bytes) rfl (by va_shape) (.inBlock rfl (by decide))

/-- A unit whose enum table holds one complete enumerated type
compatible with `int` (docs/design/ENUMS.md E5), and `X` at it. -/
def unitE : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[{ (default : EnumInfo) with compatible := .int, complete := true }]
  strings := #[]
  globals := #[]
  functions := #[]
def XE : Ctx := ⟨{ L with units := [unitE] }, actVa⟩
def enumTyE : QualType := .mk (.enum 0) {} none

/-- **`va_arg` of an enumerated type reads its compatible integer type's
slot** (`vaTy`: one word, from the registers): the `int` 5 of
`va_arg_env_area`, read as `enum E`. -/
theorem va_arg_enum_env_area : Red XE (argR enumTyE ap) mEnvArea (.val (.int 5) []) (afterReg mEnvArea 16) :=
  .vaArgReg (w := 1) (u := 0) (t := intTy.ty) (sf := 0) (bo := 0) (oo := 0) rfl rfl
    (get_ap 8 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
    (ptrAdd_of 8 rfl ⟨rfl, rfl⟩ (by decide))
    (load_of [5, 0, 0, 0] 5 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide))
    (.inr ⟨_, rfl, by decide⟩) rfl (by writable_bytes) rfl (by va_shape)

/-- **And from the overflow area** once the registers are used up: the
`int` 11 of `va_arg_env_no_reg`, read as `enum E`. -/
theorem va_arg_enum_env_no_reg : Red XE (argR enumTyE ap) mEnvStk (.val (.int 11) []) (afterOvf mEnvStk 8) :=
  .vaArgOvf (w := 1) (o' := 0) (u := 0) (t := intTy.ty) (sf := 0) rfl rfl
    (get_fields (bytesOfInt 4 48) 48 (.blk 2 0 .whole) (.addr 0) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (field_of (by decide))
      (by
        rw [show bytesAt mEnvStk 0 16 8 = List.replicate 8 .undef by decide]
        exact .none fun m' q h => by
          cases h with
          | ptrWhole hw => simp [Mem.wholePtr, List.replicate] at hw
          | ptrInts _ _ hi => simp [Mem.intBytes, List.replicate, List.mapM_cons, Mem.intByte] at hi))
    (by decide) (.blk rfl) rfl (fun h => by cases h) rfl
    (load_of (b := 2) (off := 0) (s := true) [11, 0, 0, 0] 11 rfl ⟨rfl, rfl⟩ (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (.inr ⟨_, rfl, by decide⟩) rfl (by writable_bytes) rfl (by va_shape) (.inBlock rfl (by decide))

/-- `ap` at `gp_offset` 48 over an overflow area (2) that the
environment allocated (`EnvOp.alloc`: alignment 1) at address 1032,
holding the `__int128` 2^70 at offset 8, address 1040. -/
def mEnvOvf : Mem :=
  apAt 48 0 ((base.update 2 { blkOf .unknown 32 1 1032 with owner := .envHeap }).setAt 2 8 ((bytesOfInt 16 (2 ^ 70)).map .int))

/-- **A 16-byte `va_arg` from an overflow area the environment allocated
rounds the address** (`vaOvfOff`, psABI §3.5.7): 1032 to 1040, offset 8,
though the block's alignment is 1; `overflow_arg_area` goes to offset 24. -/
theorem va_arg_env_ovf_rounds :
    Red X (argR i128Ty ap) mEnvOvf (.val (.int (2 ^ 70)) []) (afterOvf mEnvOvf 24) :=
  .vaArgOvf (w := 2) (o' := 8) (u := 0) (t := i128Ty.ty) (sf := 0) rfl rfl
    (get_ap 48 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
    (.blk rfl) rfl (fun _ => .inr rfl) rfl
    (loadA_of (b := 2) (off := 8) (bytesOfInt 16 (2 ^ 70)) _ rfl ⟨rfl, rfl⟩ (by decide)
      (aligned_addr rfl rfl (by decide)) (by decide) (by decide))
    (.inr ⟨_, rfl, by decide⟩) rfl (by writable_bytes) rfl (by va_shape) (.inBlock rfl (by decide))

/-- `ap` at `gp_offset` 48 over a 12-byte overflow area (2) of the
environment's at address 0x1000, holding the `int` 7 at offset 8, with
`overflow_arg_area` at that offset. -/
def mEnvPast : Mem :=
  apAt 48 8 ((base.update 2 { blkOf .unknown 12 8 0x1000 with owner := .envHeap }).setAt 2 8 ((bytesOfInt 4 7).map .int))

/-- The memory after that `va_arg`: `overflow_arg_area` is the address
0x1010, four bytes past the area's end. -/
def mEnvPastAfter : Mem := mEnvPast.setAt 0 8 (ptrFrags (.addr 0x1010))

/-- **`overflow_arg_area` moved past the end of its area is the machine's
address** (`VaOvfNext.past`, docs/C-SEMANTICS.md, *Variadic functions*):
the `int` 7 at offset 8 of a 12-byte area at 0x1000 is read, and the
cursor becomes 0x1010, more than one past the end, so the address alone
(the area's revealed address plus 16; here the environment's area
already has one, `Mem.Reveal.known`). Within the area or one past its
end the cursor stays a pointer into it (`VaOvfNext.inBlock`:
`va_arg_overflow`, `va_arg_env_no_reg`). -/
theorem va_arg_ovf_past_end : Red X (argR intTy ap) mEnvPast (.val (.int 7) []) mEnvPastAfter :=
  .vaArgOvf (w := 1) (o' := 8) (u := 0) (t := intTy.ty) (sf := 0) rfl rfl
    (get_ap 48 8 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
    (.blk rfl) rfl (fun h => by cases h) rfl
    (load_of (b := 2) (off := 8) (s := true) [7, 0, 0, 0] 7 rfl ⟨rfl, rfl⟩ (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (.inr ⟨_, rfl, by decide⟩) rfl (by writable_bytes) rfl (by va_shape)
    (.past rfl (by decide) (.known rfl rfl rfl))

/-- The environment's 12-byte overflow area of `mEnvPast`, not yet
placed, holding the `int` 7 at offset 8. -/
def freshOvf : Block :=
  Mem.setBytes { blkOf .unknown 12 8 0 with addr := none, owner := .envHeap } 8 ((bytesOfInt 4 7).map .int)

/-- `mEnvPast` with the area (2) not yet placed. -/
def mEnvFresh : Mem := apAt 48 8 (base.update 2 freshOvf)

/-- A placement of `mEnvFresh` with the area at 0x1000. -/
def plFresh (b : BlockId) : Nat :=
  if b = 0 then 16 else if b = 1 then 128 else if b = 2 then 0x1000 else if b = 3 then 48 else 0

theorem mEnvFresh_none (b : Nat) : mEnvFresh.blocks (b + 4) = none := by
  have h1 : b + 4 ≠ 1 := by omega
  have h2 : b + 4 ≠ 2 := by omega
  have h3 : b + 4 ≠ 3 := by omega
  simp [mEnvFresh, apAt, Mem.setAt, Mem.update, base, h1, h2, h3]

theorem mEnvFresh_some {b : BlockId} {blk : Block} (hb : mEnvFresh.blocks b = some blk) :
    b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 :=
  match b, hb with
  | 0, _ => .inl rfl
  | 1, _ => .inr (.inl rfl)
  | 2, _ => .inr (.inr (.inl rfl))
  | 3, _ => .inr (.inr (.inr rfl))
  | b + 4, hb => by rw [mEnvFresh_none] at hb; cases hb

theorem mEnvFresh_valid : mEnvFresh.ValidAddr 2 freshOvf 0x1000 := by
  refine ⟨by decide, by decide, by decide, fun b' blk' a' hne hb' ha' _ => ?_, plFresh, ?_, rfl⟩
  · rcases mEnvFresh_some hb' with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne
      | (simp [mEnvFresh, apAt, Mem.setAt, Mem.update, base] at hb'; subst hb'
         simp [Mem.setBytes, blkOf] at ha'; subst ha'; right; decide)
  · refine Mem.placement_of_bounded ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by
      simp [mEnvFresh, apAt, Mem.setAt, Mem.update, base] at hc⟩ (fun b blk hb => ?_)
    · rcases mEnvFresh_some hb with rfl | rfl | rfl | rfl
      all_goals (simp [mEnvFresh, apAt, Mem.setAt, Mem.update, base] at hb; subst hb
                 simp [Mem.setBytes, blkOf, freshOvf, plFresh, Block.Fits, Mem.addrBound])
    · rcases mEnvFresh_some hb with rfl | rfl | rfl | rfl <;>
      rcases mEnvFresh_some hb' with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hne
        | (simp [mEnvFresh, apAt, Mem.setAt, Mem.update, base] at hb hb'; subst hb hb'
           simp [Mem.setBytes, blkOf, freshOvf, plFresh])
    · rcases mEnvFresh_some hb with rfl | rfl | rfl | rfl
      all_goals (simp [mEnvFresh, apAt, Mem.setAt, Mem.update, base] at hb; subst hb
                 simp [Mem.setBytes, blkOf, freshOvf, plFresh, Mem.addrBound])

/-- **The past-end cursor of an area not yet placed** (`VaOvfNext.past`
with `Mem.Reveal.fresh`): the step places the area (here at 0x1000) and
stores that address plus 16; the area stays unexposed. -/
theorem va_arg_ovf_past_end_fresh :
    Red X (argR intTy ap) mEnvFresh (.val (.int 7) [])
      ((mEnvFresh.update 2 { freshOvf with addr := some 0x1000 }).setAt 0 8 (ptrFrags (.addr 0x1010))) ∧
    (((mEnvFresh.update 2 { freshOvf with addr := some 0x1000 }).setAt 0 8 (ptrFrags (.addr 0x1010))).blocks 2).map
      (·.exposed) = some false :=
  ⟨.vaArgOvf (w := 1) (o' := 8) (u := 0) (t := intTy.ty) (sf := 0) rfl rfl
    (get_ap 48 8 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
    (.blk rfl) rfl (fun h => by cases h) rfl
    (load_of (b := 2) (off := 8) (s := true) [7, 0, 0, 0] 7 rfl ⟨rfl, rfl⟩ (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (.inr ⟨_, rfl, by decide⟩) rfl (by writable_bytes) rfl (by va_shape)
    (.past rfl (by decide) (.fresh rfl rfl rfl mEnvFresh_valid)), by decide⟩

/-- **A `va_arg` through the address-only cursor has no step**: the
address designates no object (`VaCursor` asks for a block), and
`gp_offset` 48 leaves no register. -/
theorem va_arg_after_past_end_no_step (r' : RExpr) (m' : Mem) :
    ¬ Red X (argR intTy ap) mEnvPastAfter r' m' := by
  have hn : ∀ {b off m₁ gp ovf reg}, VaListGet mEnvPastAfter ap b off m₁ gp ovf reg →
      gp = 48 ∧ ovf = .addr 0x1010 := by
    intro b off m₁ gp ovf reg h
    cases h with
    | mk hR hb hd hf₂ _ =>
      cases hR
      rw [getBytes_at hb, show bytesAt mEnvPastAfter 0 0 4 = (bytesOfInt 4 48).map .int by decide] at hd
      rw [getBytes_at hb, show bytesAt mEnvPastAfter 0 8 8 = ptrFrags (.addr 0x1010) by decide] at hf₂
      obtain ⟨-, hv⟩ := decode_ints hd
      cases hv
      exact ⟨by decide, field_frags hf₂⟩
  intro h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | vaArgReg hw _ hg hle =>
    obtain ⟨rfl, -⟩ := hn hg
    cases hw
    exact absurd hle (by decide)
  | vaArgOvf _ _ hg _ hc =>
    obtain ⟨-, rfl⟩ := hn hg
    cases hc with
    | blk h => cases h
    | ambLo h => cases h
    | ambHi h => cases h
  | vaArgSse hcl => exact absurd hcl (by decide)
  | vaArgSseOvf hcl => exact absurd hcl (by decide)

/-! #### Undefined uses of `va_arg` -/

/-- A cursor that is a resolved pointer is that pointer's block and
offset. -/
theorem cursor_blk {M : Mem} {b bo : BlockId} {o oo : Nat} (h : VaCursor M (.blk b o .whole) bo oo) : bo = b ∧ oo = o := by
  cases h with
  | blk h => cases h; exact ⟨rfl, rfl⟩
  | ambLo h => cases h
  | ambHi h => cases h

theorem commitAdd_blk (M : Mem) (b : BlockId) (o : Nat) (k : Int) : M.commitAdd (.blk b o .whole) k = M := by
  unfold Mem.commitAdd Mem.commit; split <;> rfl

/-- A block of a unit's is no area of the environment's. -/
theorem notEnv_of {M : Mem} {b : BlockId} (h : (M.blocks b).map (·.owner) = some .unit) : ¬ VaEnvArea M b := by
  rintro ⟨blk, hb, ho⟩
  rw [hb] at h
  exact ho (Option.some.inj h)

/-- In a block whose address, if any, is a multiple of 16, `vaOvfOff`
rounds the offset. -/
theorem vaOvfOff_al {blo : Block} {w o : Nat} (h : ∀ a, blo.addr = some a → 16 ∣ a) :
    vaOvfOff blo w o = if w = 2 then roundUp16 o else o := by
  unfold vaOvfOff
  split
  · cases ha : blo.addr with
    | none => rfl
    | some a =>
      obtain ⟨k, rfl⟩ := h a ha
      simp only [roundUp16]; omega
  · rfl

/-- **Every INTEGER `va_arg` step from areas the units own, on the
fixtures' shape, reads an argument of an agreeing type** (an SSE one is
excluded by `hns`; `va_arg_sse_reads_slot` is its counterpart): from
the register save area at `gp_offset` while the registers last, or from
the overflow area at `overflow_arg_area` (rounded up to 16 for a 16-byte
type), a slot whose recorded INTEGER offset and overflow cursor are the
`va_list`'s (`Mem.vaSlots`; its recorded `fp_offset` is left free, as
c17-165 reads the banks in their own orders) whose type `VaArgOK` allows
(C11 7.16.1.1p2). The tests below use it to show the undefined
cases have no step. -/
theorem va_arg_reads_slot {M : Mem} {t : QualType} {r' : RExpr} {m' : Mem} (gp o : Nat)
    (hget : ∀ {b off m₁ g ovf reg}, VaListGet M ap b off m₁ g ovf reg →
      b = 0 ∧ off = 0 ∧ m₁ = M ∧ g = gp ∧ ovf = .blk 2 o .whole ∧ reg = .blk 1 0 .whole)
    (hown : ¬ VaEnvArea M 1 ∧ ¬ VaEnvArea M 2)
    (hO : ∀ blo, M.blocks 2 = some blo → ∀ a, blo.addr = some a → 16 ∣ a)
    (h : Red X (argR t ap) M r' m') (hns : vaClass T t.ty ≠ some .sse := by decide)
    (hne : vaTy (X.L.enums X.act.unit) t.ty = t.ty := by rfl) :
    ∃ w c bq oq m₂ v u t' sf, vaWords T t.ty = some w ∧ chunkOf T #[] t.ty = some c ∧
      ((gp + 8 * w ≤ vaGpEnd ∧ M.Load c 8 (.blk 1 gp .whole) bq oq m₂ v) ∨
        (vaGpEnd < gp + 8 * w ∧ M.Load c 8 (.blk 2 (if w = 2 then roundUp16 o else o) .whole) bq oq m₂ v)) ∧
      m₂.vaSlots bq oq = some (u, t', gp, sf, 2, o) ∧ VaArgOK L u t' 0 t.ty v := by
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | vaArgReg hw hc hg hle hpa hl hs =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hget hg
    cases hpa
    rw [commitAdd_blk] at hl
    rcases hs with ⟨hn, hs, hok⟩ | he
    · obtain ⟨rfl, rfl⟩ := cursor_blk hn
      exact ⟨_, _, _, _, _, _, _, _, _, hne ▸ hw, hc, .inl ⟨hle, by simpa using hl⟩, hs, hok⟩
    · simp at hl
      obtain ⟨rfl, -⟩ := load_at rfl hl
      exact absurd he hown.1
  | vaArgOvf hw hc hg hlt hn hbo _ ho hl hs =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hget hg
    obtain ⟨rfl, rfl⟩ := cursor_blk hn
    subst ho
    rw [vaOvfOff_al (hO _ hbo)] at hl
    rcases hs with ⟨hs, hok⟩ | he
    · exact ⟨_, _, _, _, _, _, _, _, _, hne ▸ hw, hc, .inr ⟨hlt, hl⟩, hs, hok⟩
    · obtain ⟨rfl, -⟩ := load_at rfl hl
      exact absurd he hown.2
  | vaArgSse hk => exact absurd hk hns
  | vaArgSseOvf hk => exact absurd hk hns

/-- `va_arg_reads_slot` in any activation of unit 0, with the slot's
`VaShape` too. -/
theorem va_arg_reads_slot_shape {A : Act} {M : Mem} {t : QualType} {r' : RExpr} {m' : Mem}
    (gp o : Nat)
    (hget : ∀ {b off m₁ g ovf reg}, VaListGet M ap b off m₁ g ovf reg →
      b = 0 ∧ off = 0 ∧ m₁ = M ∧ g = gp ∧ ovf = .blk 2 o .whole ∧ reg = .blk 1 0 .whole)
    (hown : ¬ VaEnvArea M 1 ∧ ¬ VaEnvArea M 2)
    (hO : ∀ blo, M.blocks 2 = some blo → ∀ a, blo.addr = some a → 16 ∣ a)
    (h : Red ⟨L, A⟩ (argR t ap) M r' m') (hns : vaClass T t.ty ≠ some .sse := by decide)
    (hne : vaTy (L.enums A.unit) t.ty = t.ty := by rfl) :
    ∃ w c bq oq m₂ v u t' sf, vaWords T t.ty = some w ∧ chunkOf T #[] t.ty = some c ∧
      ((gp + 8 * w ≤ vaGpEnd ∧ M.Load c 8 (.blk 1 gp .whole) bq oq m₂ v) ∨
        (vaGpEnd < gp + 8 * w ∧ M.Load c 8 (.blk 2 (if w = 2 then roundUp16 o else o) .whole) bq oq m₂ v)) ∧
      m₂.vaSlots bq oq = some (u, t', gp, sf, 2, o) ∧
        VaShape A M t.ty t' := by
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | vaArgReg hw hc hg hle hpa hl hs _ _ _ hsh =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hget hg
    cases hpa
    rw [commitAdd_blk] at hl
    rcases hs with ⟨hn, hs, -⟩ | he
    · obtain ⟨rfl, rfl⟩ := cursor_blk hn
      exact ⟨_, _, _, _, _, _, _, _, _, hne ▸ hw, hc, .inl ⟨hle, by simpa using hl⟩, hs, hsh _ _ _ _ _ _ hs⟩
    · simp at hl
      obtain ⟨rfl, -⟩ := load_at rfl hl
      exact absurd he hown.1
  | vaArgOvf hw hc hg hlt hn hbo _ ho hl hs _ _ _ hsh =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hget hg
    obtain ⟨rfl, rfl⟩ := cursor_blk hn
    subst ho
    rw [vaOvfOff_al (hO _ hbo)] at hl
    rcases hs with ⟨hs, -⟩ | he
    · exact ⟨_, _, _, _, _, _, _, _, _, hne ▸ hw, hc, .inr ⟨hlt, hl⟩, hs, hsh _ _ _ _ _ _ hs⟩
    · obtain ⟨rfl, -⟩ := load_at rfl hl
      exact absurd he hown.2
  | vaArgSse hk => exact absurd hk hns
  | vaArgSseOvf hk => exact absurd hk hns

/-- `ap` in `apAt gp o m` reads `gp` and `o`. -/
theorem apAt_inv {gp o : Nat} {m : Mem} (hl : bytesAt (apAt gp o m) 0 0 4 = (bytesOfInt 4 gp).map .int)
    (hg : (intOfBytes false (bytesOfInt 4 gp)).toNat = gp) (ho : bytesAt (apAt gp o m) 0 8 8 = ptrFrags (.blk 2 o .whole))
    (hr : bytesAt (apAt gp o m) 0 16 8 = ptrFrags (.blk 1 0 .whole)) {b off m₁ g ovf reg}
    (h : VaListGet (apAt gp o m) ap b off m₁ g ovf reg) :
    b = 0 ∧ off = 0 ∧ m₁ = apAt gp o m ∧ g = gp ∧ ovf = .blk 2 o .whole ∧ reg = .blk 1 0 .whole :=
  get_inv hl hg ho hr h

/-- **`va_arg` of an `int` as a `long` is undefined** (C11 7.16.1.1p2:
the types are not compatible, and the paragraph's exceptions, a signed
type and its corresponding unsigned type with a value both represent,
and `void *` with a character pointer, do not apply): `va_arg(ap, long)` of the `int` 5 has no step. -/
theorem va_arg_int_as_long_no_step (r' : RExpr) (m' : Mem) : ¬ Red X (argR longTy ap) (apAt 8 0) r' m' := by
  intro h
  obtain ⟨w, c, bq, oq, m₂, v, u, t', sf, hw, hc, hl | hl, hs, hok⟩ := va_arg_reads_slot 8 0 (ap_inv) not_env ovf_al h
  · cases hw
    obtain ⟨rfl, rfl, hsl, -⟩ := load_at rfl hl.2
    rw [hsl] at hs
    cases hs
    exact not_ok_int_long v hok
  · cases hw; exact absurd hl.1 (by decide)

/-- **And it is undefined, by `RedUB.vaArgBad`** (C17 7.16.1.1p2): on the
same ordinary list, at the reflexive placement, the register read of
`va_arg(ap, long)` meets the slot of the `int` 5, whose record fails the
type check, and the list is no environment's area. -/
theorem va_arg_int_as_long_ub : RedUB X (argR longTy ap) (apAt 8 0) := by
  refine .vaArgBad .refl (.reg (w := 1) rfl rfl (get_ap 8 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (ptrAdd_of 8 rfl ⟨rfl, rfl⟩ (by decide))
    (.mk (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl
      (.indet (by decide) (by decide) (noFrags _ _ (by decide)) (by decide)))) ?_ ?_
  · rintro ⟨⟨_, _, _, _, _, _, ⟨-, -, hs, hok⟩ | he⟩, -⟩
    · rw [commit_slots, commitAdd_slots] at hs
      cases hs
      exact not_ok_int_long _ hok
    · exact (show ¬ VaEnvArea (apAt 8 0) 1 ∧ ¬ VaEnvArea (apAt 8 0) 2 from not_env).1 he
  · simp only [RedInSlice, NodeInSlice]
    exact ⟨by simp [RExpr.done], rfl, rfl, rfl⟩

/-- **Nor is the exception for a value one of the types cannot
represent:** `va_arg(ap, unsigned)` of the `int` -1 reads 4294967295, and
has no step. -/
theorem va_arg_neg_as_uint_no_step (r' : RExpr) (m' : Mem) : ¬ Red X (argR uintTy ap) (apAt 24 0) r' m' := by
  intro h
  obtain ⟨w, c, bq, oq, m₂, v, u, t', sf, hw, hc, hl | hl, hs, hok⟩ := va_arg_reads_slot 24 0 (ap_inv) not_env ovf_al h
  · cases hw; cases hc
    obtain ⟨rfl, rfl, hsl, hv⟩ := load_at rfl hl.2
    rw [hsl] at hs
    cases hs
    rw [hv 4 false [255, 255, 255, 255] rfl (by decide)] at hok
    exact not_ok_neg_as_uint hok
  · cases hw; exact absurd hl.1 (by decide)

/-- **A `char *` is not read as `unsigned char *`** (distinct pointed-to
types, and no exception), so this `va_arg` has no step. -/
theorem va_arg_char_as_uchar_no_step (r' : RExpr) (m' : Mem) : ¬ Red X (argR ucharPtrTy ap) (apAt 32 0) r' m' := by
  intro h
  obtain ⟨w, c, bq, oq, m₂, v, u, t', sf, hw, hc, hl | hl, hs, hok⟩ := va_arg_reads_slot 32 0 (ap_inv) not_env ovf_al h
  · cases hw
    obtain ⟨rfl, rfl, hsl, -⟩ := load_at rfl hl.2
    rw [hsl] at hs
    cases hs
    exact (not_ok_uchar_char v).2 hok
  · cases hw; exact absurd hl.1 (by decide)

/-- One variadic argument, the `int` 5: the register save area has one
slot, at 8. -/
def mVa1 : Mem := base.vaInstall 1 2 (match vaLayout T 8 48 0 [arg intTy 5] with | some (l, _) => l | none => [])

/-- **Reading past the last argument is undefined** (C11 7.16.1.1p2:
"if there is no actual next argument"): after the one argument,
`va_arg(ap, int)` reads a register slot that holds none, and has no
step. -/
theorem va_arg_past_last_no_step (r' : RExpr) (m' : Mem) : ¬ Red X (argR intTy ap) (apAt 16 0 mVa1) r' m' := by
  intro h
  obtain ⟨w, c, bq, oq, m₂, v, u, t', sf, hw, hc, hl | hl, hs, hok⟩ := va_arg_reads_slot 16 0 (ap_inv) not_env ovf_al h
  · cases hw
    obtain ⟨rfl, rfl, hsl, -⟩ := load_at rfl hl.2
    rw [hsl] at hs
    cases hs
  · cases hw; exact absurd hl.1 (by decide)

/-- `f(a, b, c, d, e, (__int128)1, 2L)` with five named `long`s: the
`__int128` does not fit in the last register and goes to the overflow
area, and the `long` 2 takes the last register (`layout_int128_then_long`). -/
def mVa2 : Mem :=
  base.vaInstall 1 2 (match vaLayout T 40 48 0 [arg i128Ty 1, arg longTy 2] with | some (l, _) => l | none => [])

/-- **`va_arg` reads the arguments in the call's order** (C11 7.16.1.1p2:
"the next argument"): the first `va_arg(ap, long)` would read the
register that holds the second argument, so it has no step, though GCC
would return 2: the next argument is the `__int128`. -/
theorem va_arg_out_of_order_no_step (r' : RExpr) (m' : Mem) : ¬ Red X (argR longTy ap) (apAt 40 0 mVa2) r' m' := by
  intro h
  obtain ⟨w, c, bq, oq, m₂, v, u, t', sf, hw, hc, hl | hl, hs, hok⟩ := va_arg_reads_slot 40 0 (ap_inv) not_env ovf_al h
  · cases hw
    obtain ⟨rfl, rfl, hsl, -⟩ := load_at rfl hl.2
    rw [hsl] at hs
    cases hs
  · cases hw; exact absurd hl.1 (by decide)

/-- **In order, both are read:** the `__int128` from the overflow area,
then the `long` from the last register. -/
theorem va_arg_in_order :
    Red X (argR i128Ty ap) (apAt 40 0 mVa2) (.val (.int 1) []) (afterOvf (apAt 40 0 mVa2) 16) ∧
      Red X (argR longTy ap) (apAt 40 16 mVa2) (.val (.int 2) []) (afterReg (apAt 40 16 mVa2) 48) :=
  ⟨.vaArgOvf (w := 2) (o' := 0) rfl rfl (get_ap 40 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)) (by decide) (.blk rfl) rfl (fun _ => .inl (by decide)) rfl
    (load_of (bytesOfInt 16 1) _ rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide))
    (.inl ⟨rfl, (.inl (Linked.compatTy_none rfl))⟩) rfl (by writable_bytes) rfl (by va_shape) (.inBlock rfl (by decide)),
   .vaArgReg (w := 1) rfl rfl (get_ap 40 16 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)) (by decide) (ptrAdd_of 40 rfl ⟨rfl, rfl⟩ (by decide))
    (load_of [2, 0, 0, 0, 0, 0, 0, 0] 2 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide))
    (.inl ⟨.blk rfl, rfl, (.inl (Linked.compatTy_none rfl))⟩) rfl (by writable_bytes) rfl (by va_shape)⟩

/-- `mVa2` with an overflow area (2) of 16 bytes, which the `__int128`
fills, and `ap` holding `gp_offset` 40 and the overflow pointer `po`. -/
def mVa3 : Mem :=
  ({ base with blocks := fun b => if b = 2 then some (blkOf .untyped 16 16 512) else base.blocks b }).vaInstall 1 2
    (match vaLayout T 40 48 0 [arg i128Ty 1, arg longTy 2] with | some (l, _) => l | none => [])

def apAmb (po : Ptr) : Mem :=
  mVa3.setAt 0 0 ((bytesOfInt 4 40).map .int ++ (bytesOfInt 4 vaGpEnd).map .int ++ ptrFrags po ++ ptrFrags (.blk 1 0 .whole))

/-- **An ambiguous overflow pointer is read as the overflow area's**
(`VaCursor`): a helper that took the `__int128` through a `va_list *`
and wrote `overflow_arg_area` back as an address leaves a pointer one
past the end of the overflow area (2) and at the start of another
object (3) alike, unresolved. The caller's `va_arg(ap, long)` then
reads the `long` in the last register (C11 7.16p3), the slot's cursor
naming the overflow area at its end. -/
theorem va_arg_after_ambiguous_ovf :
    Red X (argR longTy ap) (apAmb (.amb 2 3 0 .whole)) (.val (.int 2) []) ((apAmb (.amb 2 3 0 .whole)).setAt 0 0 ((bytesOfInt 4 48).map .int)) :=
  .vaArgReg (w := 1) (bo := 2) (oo := 16) rfl rfl
    (get_of (bytesOfInt 4 40) 40 (.amb 2 3 0 .whole) (.blk 1 0 .whole) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))
    (by decide) (ptrAdd_of (b := 1) 40 rfl ⟨rfl, rfl⟩ (by decide))
    (load_of (b := 1) (off := 40) (s := true) [2, 0, 0, 0, 0, 0, 0, 0] 2 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide))
    (.inl ⟨.ambLo rfl, rfl, (.inl (Linked.compatTy_none rfl))⟩) rfl (by writable_bytes) rfl (by va_shape)

/-- **Past the registers too:** with no variadic argument (`base`, whose
overflow area is larger than a call's, so that the slot check, not the
bounds, decides), `va_arg` from the overflow area has no step; nor does
one that reads the padding before the `__int128` of `mVa`. -/
theorem va_arg_ovf_past_last_no_step (r' : RExpr) (m' : Mem) :
    ¬ Red X (argR intTy ap) (apAt 48 0 base) r' m' ∧ ¬ Red X (argR intTy ap) (apAt 48 8) r' m' := by
  constructor
  all_goals
    intro h
    first
    | obtain ⟨w, c, bq, oq, m₂, v, u, t', sf, hw, hc, hl | hl, hs, hok⟩ := va_arg_reads_slot 48 0 (ap_inv) not_env ovf_al h
    | obtain ⟨w, c, bq, oq, m₂, v, u, t', sf, hw, hc, hl | hl, hs, hok⟩ := va_arg_reads_slot 48 8 (ap_inv) not_env ovf_al h
    · cases hw; exact absurd hl.1 (by decide)
    · cases hw
      obtain ⟨rfl, rfl, hsl, -⟩ := load_at rfl hl.2
      rw [hsl] at hs
      cases hs

/-- **`va_arg` on a `va_list` never set by `va_start`** (indeterminate)
is undefined: no step. -/
theorem va_arg_without_start_no_step (t : QualType) (r' : RExpr) (m' : Mem) : ¬ Red X (argR t ap) mVa r' m' := by
  intro h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | vaArgReg _ _ hg => exact get_undef (by decide) hg
  | vaArgOvf _ _ hg => exact get_undef (by decide) hg
  | vaArgSse _ _ hg => exact getFp_undef (by decide) hg
  | vaArgSseOvf _ _ hg => exact getFp_undef (by decide) hg

/-! #### `va_end` and `va_copy` -/

/-- `ap` holding `gp_offset` 0 and two null pointers, as a `static
va_list` that was never started holds them (here stored as pointers). -/
def apNull : Mem :=
  mVa.setAt 0 0 ((bytesOfInt 4 0).map .int ++ (bytesOfInt 4 0).map .int ++ ptrFrags (.addr 0) ++ ptrFrags (.addr 0))

/-- **`va_end` of a `va_list` never initialised has no step** (C11
7.16.1.3p2: `ap` must have been initialised by `va_start` or `va_copy`),
though its members all have values; so has `va_arg`. -/
theorem va_end_null_no_step (t : QualType) (r' : RExpr) (m' : Mem) :
    ¬ Red X (endR ap) apNull r' m' ∧ ¬ Red X (argR t ap) apNull r' m' := by
  have hn : ∀ {b off m₁ gp ovf reg}, VaListGet apNull (.blk 0 0 .whole) b off m₁ gp ovf reg → ovf = .addr 0 ∧ reg = .addr 0 := by
    intro b off m₁ gp ovf reg h
    cases h with
    | mk hR hb _ hf₂ hf₃ =>
      cases hR
      rw [getBytes_at hb, show bytesAt apNull 0 8 8 = ptrFrags (.addr 0) by decide] at hf₂
      rw [getBytes_at hb, show bytesAt apNull 0 16 8 = ptrFrags (.addr 0) by decide] at hf₃
      exact ⟨field_frags hf₂, field_frags hf₃⟩
  have hnF : ∀ {b off m₁ fo ovf reg}, VaListGetFp apNull (.blk 0 0 .whole) b off m₁ fo ovf reg → ovf = .addr 0 ∧ reg = .addr 0 := by
    intro b off m₁ fo ovf reg h
    cases h with
    | mk hR hb _ hf₂ hf₃ =>
      cases hR
      rw [getBytes_at hb, show bytesAt apNull 0 8 8 = ptrFrags (.addr 0) by decide] at hf₂
      rw [getBytes_at hb, show bytesAt apNull 0 16 8 = ptrFrags (.addr 0) by decide] at hf₃
      exact ⟨field_frags hf₂, field_frags hf₃⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | vaEnd hR _ _ hl =>
      cases hR
      rcases hl with hl | ⟨_, _, _, _, hg, hs⟩
      · exact absurd hl (by decide)
      · obtain ⟨rfl, rfl⟩ := hn hg
        exact hs.elim (· 0 rfl) (· 0 rfl)
  · cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | vaArgReg _ _ hg _ hpa => rw [(hn hg).2] at hpa; cases hpa
    | vaArgOvf _ _ hg _ hc =>
      obtain ⟨rfl, -⟩ := hn hg
      cases hc with
      | blk h => cases h
      | ambLo h => cases h
      | ambHi h => cases h
    | vaArgSse _ _ hg _ hpa => rw [(hnF hg).2] at hpa; cases hpa
    | vaArgSseOvf _ _ hg _ hc =>
      obtain ⟨rfl, -⟩ := hnF hg
      cases hc with
      | blk h => cases h
      | ambLo h => cases h
      | ambHi h => cases h

/-- `ap` (0) in an object of the environment's, holding `gp_offset` 48 and
`fp_offset` 176 and neither pointer: the `va_list` an external variadic
function with no variadic argument started, which the psABI lets leave
both areas out. -/
def mEnvEmpty : Mem :=
  (mVa.update 0 { blkOf .unknown 24 8 16 with owner := .envHeap }).setAt 0 0
    ((bytesOfInt 4 48).map .int ++ (bytesOfInt 4 vaGpEnd).map .int)

/-- **`va_copy` of an environment's empty `va_list` steps**, though
neither pointer is written: `va_copy` decodes no member. -/
theorem va_copy_env_empty : ∃ m', Red X (copyR (.blk 3 0 .whole) ap) mEnvEmpty (.val .void []) m' :=
  ⟨_, .vaCopy (bs := 0) (os := 0) (bd := 3) (od := 0) noConflict_nil2
    (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl
    (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl (by writable_bytes) rfl⟩

/-- `mEnvEmpty` once `va_copy(ap2, ap)` copied the environment's list
into the units' second `va_list` (3). -/
def mEC : Mem :=
  (((mEnvEmpty.commit ap true).commit (.blk 3 0 .whole) true).setAt 3 0 (bytesAt mEnvEmpty 0 0 vaListSize)).setLive 3 0 true

theorem mEC_b3 : mEC.blocks 3 = some (Mem.setBytes (blkOf vaListTy 24 8 48) 0 (bytesAt mEnvEmpty 0 0 vaListSize)) := rfl

/-- **And the copy can be copied again** (C11 7.16.1.2p2: the copy is
initialised), in the units' storage, with neither pointer written. -/
theorem va_copy_env_twice :
    Red X (copyR (.blk 3 0 .whole) ap) mEnvEmpty (.val .void []) mEC ∧
      ∃ m', Red X (copyR ap (.blk 3 0 .whole)) mEC (.val .void []) m' :=
  ⟨.vaCopy (bs := 0) (os := 0) (bd := 3) (od := 0) noConflict_nil2
    (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl
    (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl (by writable_bytes) rfl,
   _, .vaCopy (bs := 3) (os := 0) (bd := 0) (od := 0) noConflict_nil2
    (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl
    (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl (by writable_bytes) rfl⟩

/-- **But `va_copy` from it steps** (a refinement: C11 7.16.1.2p2 asks
`src` initialised, but its bytes do not tell it from a `static va_list`
an external variadic function with no variadic argument started, leaving
the null pointers, which C defines and the semantics has no record of):
`va_copy` decodes no member, and copies the bytes, as GCC's does. -/
theorem va_copy_null_copies : ∃ m', Red X (copyR (.blk 3 0 .whole) ap) apNull (.val .void []) m' :=
  ⟨_, .vaCopy (bs := 0) (os := 0) (bd := 3) (od := 0) noConflict_nil2
    (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl
    (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl (by writable_bytes) rfl⟩

/-- A `va_list` of the environment's (block 0) with both pointers null:
one never started, or one it started and then zeroed. -/
def mEnvZero : Mem :=
  (mVa.update 0 { blkOf .unknown 24 8 16 with owner := .envHeap }).setAt 0 0
    ((bytesOfInt 4 48).map .int ++ (bytesOfInt 4 vaGpEnd).map .int ++ ptrFrags (.addr 0) ++ ptrFrags (.addr 0))

/-- `mEnvZero` once `va_copy(ap2, ap)` copied it into the units' second
`va_list` (3). -/
def mEZ : Mem :=
  (((mEnvZero.commit ap true).commit (.blk 3 0 .whole) true).setAt 3 0 (bytesAt mEnvZero 0 0 vaListSize)).setLive 3 0 true

theorem mEZ_b3 : mEZ.blocks 3 = some (Mem.setBytes (blkOf vaListTy 24 8 48) 0 (bytesAt mEnvZero 0 0 vaListSize)) := rfl

/-- **`va_copy` accepts a list of the environment's whose pointers are
both null** (no `VaStarted`), **and then its copy**, in the units'
storage, with the same null pointers. -/
theorem va_copy_env_zero_twice :
    Red X (copyR (.blk 3 0 .whole) ap) mEnvZero (.val .void []) mEZ ∧
      ∃ m', Red X (copyR ap (.blk 3 0 .whole)) mEZ (.val .void []) m' :=
  ⟨.vaCopy (bs := 0) (os := 0) (bd := 3) (od := 0) noConflict_nil2
    (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl
    (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl (by writable_bytes) rfl,
   _, .vaCopy (bs := 3) (os := 0) (bd := 0) (od := 0) noConflict_nil2
    (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl
    (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl (by writable_bytes) rfl⟩

/-- An environment's `va_list` (block 0) with `gp_offset` unwritten, as
one that only `double` arguments follow may leave it (an SSE `va_arg`
does not read it, `VaListGetFp`), and `fp_offset` 48 (bytes 4 to 7):
no `VaListGet`. -/
def mEnvGpIndet : Mem :=
  (mVa.update 0 { blkOf .unknown 24 8 16 with owner := .envHeap }).setAt 0 4 ((bytesOfInt 4 48).map .int)

/-- **`va_copy` of a list whose `gp_offset` is indeterminate steps**
(#975, closed by varargs-defs PR 3: of `src`'s state C17 7.16.1.2p2 asks
only that it be initialised, and GCC's `va_copy` copies the
representation without interpreting the cursor fields), and the copy
holds the source's bytes: `gp_offset` indeterminate, `fp_offset` 48. -/
theorem va_copy_env_gp_indet :
    Red X (copyR (.blk 3 0 .whole) ap) mEnvGpIndet (.val .void [])
      ((((mEnvGpIndet.commit ap true).commit (.blk 3 0 .whole) true).setAt 3 0 (bytesAt mEnvGpIndet 0 0 vaListSize)).setLive 3 0 true)
      ∧ (bytesAt mEnvGpIndet 0 0 vaListSize).take 8 = List.replicate 4 .undef ++ (bytesOfInt 4 48).map .int :=
  ⟨.vaCopy (bs := 0) (os := 0) (bd := 3) (od := 0) noConflict_nil2
    (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl
    (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl (by writable_bytes) rfl, by decide⟩

/-- The list has no reading as a `va_list`: its `gp_offset` bytes are
indeterminate. -/
theorem mEnvGpIndet_no_get {b off m₁ gp ovf reg} : ¬ VaListGet mEnvGpIndet ap b off m₁ gp ovf reg :=
  get_undef (by decide)

/-- **`va_copy` of a list never written at all steps too** (a
refinement: C makes it undefined, 7.16.1.2p2), as GCC's copies its
bytes. -/
theorem va_copy_uninit : ∃ m', Red X (copyR (.blk 3 0 .whole) ap) (mVa.update 0 (blkOf vaListTy 24 8 16)) (.val .void []) m' := by
  -- Each premise by whichever of these proves it, so that a premise added
  -- or strengthened without effect on this list still steps here (the
  -- `va-copy-decodes` mutant must fail on the indeterminate bytes).
  exact ⟨_, by
    unfold copyR
    apply Red.vaCopy (f₁ := []) (f₂ := []) (bs := 0) (os := 0) (bd := 3) (od := 0) <;>
      first
        | exact noConflict_nil2
        | exact resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
        | rfl
        | writable_bytes
        | decide⟩

/-- `mEnvEmpty`'s bytes in a `va_list` of the units' (block 0 their
object): an external variadic function with no variadic argument
started it there, in the storage `&ap` of a caller of the units passed
it (C11 7.16p3), leaving both pointers unwritten. -/
def mUnitEmpty : Mem :=
  (mVa.update 0 (blkOf vaListTy 24 8 16)).setAt 0 0 ((bytesOfInt 4 48).map .int ++ (bytesOfInt 4 vaGpEnd).map .int)

/-- **`va_copy` of that list steps too** (C11 7.16.1.2 does not ask who
owns `src`). -/
theorem va_copy_unit_empty : ∃ m', Red X (copyR (.blk 3 0 .whole) ap) mUnitEmpty (.val .void []) m' :=
  ⟨_, .vaCopy (bs := 0) (os := 0) (bd := 3) (od := 0) noConflict_nil2
    (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl
    (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl (by writable_bytes) rfl⟩

/-- **`va_end` keeps `ap`'s bytes** (#1378, docs/C-SEMANTICS.md, anchor
`c17-1378-1`): its step clears only the mark (`Mem.vaLive`), as GCC's
`va_end` changes nothing, so a read of the bytes after it gives the
bytes from before it. -/
theorem va_end_step :
    Red X (endR ap) (apAt 8 0) (.val .void []) ((apAt 8 0).setLive 0 0 false) :=
  .vaEnd (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl (by writable_bytes)
    (.inr ⟨_, _, _, _, get_ap 8 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      .inl (fun _ h => nomatch h)⟩) rfl

/-- The memory after `va_end(ap)` (`va_end_step`). -/
def mEnded : Mem := (apAt 8 0).setLive 0 0 false

/-- **The 24 bytes after `va_end` are those from before it**, and its
`reg_save_area`, at offset 16, still loads as the pointer to the
register save area: what a foreign function that returned `ap`
(`void *echo(va_list ap) { return ap; }`) lets the caller read after
`va_end`, as GCC's code reads it (tests/run.sh, `va-echo`). -/
theorem va_end_keeps_bytes :
    bytesAt mEnded 0 0 24 = bytesAt (apAt 8 0) 0 0 24 ∧ mEnded.vaLive 0 0 = false ∧
      mEnded.Load .ptr 8 (.blk 0 16 .whole) 0 16 mEnded (.ptr (.blk 1 0 .whole)) :=
  ⟨rfl, by simp [mEnded, Mem.setLive],
    loadPtr_of _ rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide)⟩

/-- **After `va_end`, `va_arg` reads the kept bytes** (a refinement:
7.16.1.1p2 makes this undefined, GCC reads the next argument, here the
first, 5). -/
theorem va_arg_after_end : Red X (argR intTy ap) mEnded (.val (.int 5) []) (afterReg mEnded 16) :=
  .vaArgReg (w := 1) rfl rfl (get_ap 8 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (ptrAdd_of 8 rfl ⟨rfl, rfl⟩ (by decide))
    (load_of [5, 0, 0, 0] 5 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)) (.inl ⟨.blk rfl, rfl, (ok_compatible _)⟩)
    rfl (by writable_bytes) rfl (by va_shape)

/-- **`va_end` of an initialised `va_list` steps whatever its bytes hold**
(C11 7.16p3: after `ap` is passed to a function that applies `va_arg`
to it, the caller passes it to `va_end`): here a helper left its
`reg_save_area` null, so it reads as no `va_list`, but `va_start` set it
(`Mem.vaLive`). -/
theorem va_end_live :
    Red X (endR ap) (apNull.setLive 0 0 true) (.val .void [])
      (((apNull.setLive 0 0 true).commit ap true).setLive 0 0 false) :=
  .vaEnd (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl (by writable_bytes) (.inl rfl) rfl

/-- **`va_copy` of an ended list copies its kept bytes** (c17-1378-1; a
refinement, C17 7.16.1.2p2 and 7.16.1.3p2 make it undefined): from `va_end_step`'s
result, `aq` (block 3) gets `ap`'s 24 bytes and the mark. -/
theorem va_copy_after_end :
    Red X (copyR (.blk 3 0 .whole) ap) mEnded (.val .void [])
      ((((mEnded.commit ap true).commit (.blk 3 0 .whole) true).setAt 3 0 (bytesAt mEnded 0 0 vaListSize)).setLive 3 0 true)
      ∧ bytesAt mEnded 0 0 vaListSize = apBytes 8 0 :=
  ⟨.vaCopy (bs := 0) (os := 0) (bd := 3) (od := 0) noConflict_nil2
    (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl
    (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl (by writable_bytes) rfl, by decide⟩

/-- **A second `va_end` on the ended list steps** (a refinement: C17
7.16.1.3p2 makes it undefined): the mark is clear, but the kept bytes
of `va_end_step`'s result still read as a started list (`VaStarted`),
and the step leaves them, and the clear mark, as they were. -/
theorem va_end_after_end :
    Red X (endR ap) mEnded (.val .void []) (mEnded.setLive 0 0 false) ∧ mEnded.setLive 0 0 false = mEnded :=
  ⟨.vaEnd (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl (by writable_bytes)
    (.inr ⟨_, _, _, _, get_ap 8 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      .inl (fun _ h => nomatch h)⟩) rfl, by simp [mEnded, Mem.setLive]⟩

/-- The memory after that `va_end` (`va_end_live`). -/
def mNullEnded : Mem := ((apNull.setLive 0 0 true).commit ap true).setLive 0 0 false

/-- **`va_end` clears the mark**: the list of `va_end_live`, whose bytes
read as no `va_list`, cannot be ended a second time (C11 7.16.1.3p2). -/
theorem va_end_clears_mark (r' : RExpr) (m' : Mem) : ¬ Red X (endR ap) mNullEnded r' m' := by
  have hn : ∀ {b off m₁ gp ovf reg}, VaListGet mNullEnded (.blk 0 0 .whole) b off m₁ gp ovf reg →
      ovf = .addr 0 ∧ reg = .addr 0 := by
    intro b off m₁ gp ovf reg h
    cases h with
    | mk hR hb _ hf₂ hf₃ =>
      cases hR
      rw [getBytes_at hb, show bytesAt mNullEnded 0 8 8 = ptrFrags (.addr 0) by decide] at hf₂
      rw [getBytes_at hb, show bytesAt mNullEnded 0 16 8 = ptrFrags (.addr 0) by decide] at hf₃
      exact ⟨field_frags hf₂, field_frags hf₃⟩
  intro h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | vaEnd hR _ _ hl =>
    cases hR
    rcases hl with hl | ⟨_, _, _, _, hg, hs⟩
    · exact absurd hl (by simp [mNullEnded, Mem.setLive])
    · obtain ⟨rfl, rfl⟩ := hn hg
      exact hs.elim (· 0 rfl) (· 0 rfl)


/-- **`va_copy(ap2, ap)` makes `ap2` read the same arguments from the same
one on**: here `gp_offset` 16 (C11 7.16.1.2). -/
theorem va_copy_same :
    Red X (copyR (.blk 3 0 .whole) ap) (apAt 16 0) (.val .void [])
      (((((apAt 16 0).commit ap true).commit (.blk 3 0 .whole) true).setAt 3 0 (bytesAt (apAt 16 0) 0 0 vaListSize)).setLive 3 0 true)
      ∧ bytesAt (apAt 16 0) 0 0 vaListSize = apBytes 16 0 :=
  ⟨.vaCopy (bs := 0) (os := 0) (bd := 3) (od := 0) noConflict_nil2
    (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl
    (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl (by writable_bytes) rfl, by decide⟩

theorem va_copy_reads :
    ∃ b off m₁, VaListGet (((((apAt 16 0).commit ap true).commit (.blk 3 0 .whole) true).setAt 3 0 (apBytes 16 0)).setLive 3 0 true) (.blk 3 0 .whole) b off m₁ 16
      (.blk 2 0 .whole) (.blk 1 0 .whole) :=
  ⟨3, 0, _, .mk (m₁ := _) (m₂ := _) (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl
    (.int (ints := bytesOfInt 4 16) (noFrags _ _ (by decide)) (by decide)) (.dec (.ptrWhole (by decide)))
    (.dec (.ptrWhole (by decide)))⟩

/-- Reading a `va_list` at the start of block `b`. -/
theorem get_of_at {M : Mem} {blk : Block} (b : BlockId) (l : List (BitVec 8)) (g : Nat) (po pr : Ptr)
    (hb : M.blocks b = some blk) (hk : blk.alive = true ∧ blk.isObject = true) (hs : 24 ≤ blk.size)
    (hal : 8 ∣ blk.align) (hl : bytesAt M b 0 4 = l.map .int) (hg : (intOfBytes false l).toNat = g)
    (ho : bytesAt M b 8 8 = ptrFrags po) (hr : bytesAt M b 16 8 = ptrFrags pr) :
    VaListGet M (.blk b 0 .whole) b 0 M g po pr := by
  subst hg
  refine .mk (m₁ := M) (m₂ := M) (resolve_of hb hk hs hal (Nat.dvd_zero 8)) hb ?_ ?_ ?_
  · rw [getBytes_at hb, hl]
    exact .int (noFrags _ _ (by simp [isFrag])) (intBytes_ints _ _)
  · rw [getBytes_at hb]; exact field_of ho
  · rw [getBytes_at hb]; exact field_of hr

/-- The memory after `va_copy(ap2, ap)` (`va_copy_same`). -/
def mCopy : Mem := ((((apAt 16 0).commit ap true).commit (.blk 3 0 .whole) true).setAt 3 0 (apBytes 16 0)).setLive 3 0 true

/-- **Advancing a copy does not advance its source** (C11 7.16.1.2:
`va_copy` makes a copy of the state): `va_arg(ap2, long)` reads the
`long` 7 and moves `ap2`'s `gp_offset` to 24, while `ap` still reads
`gp_offset` 16. -/
theorem va_copy_independent :
    Red X (argR longTy (.blk 3 0 .whole)) mCopy (.val (.int 7) []) (mCopy.setAt 3 0 ((bytesOfInt 4 24).map .int)) ∧
      VaListGet (mCopy.setAt 3 0 ((bytesOfInt 4 24).map .int)) ap 0 0 (mCopy.setAt 3 0 ((bytesOfInt 4 24).map .int))
        16 (.blk 2 0 .whole) (.blk 1 0 .whole) :=
  ⟨.vaArgReg (w := 1) rfl rfl
    (get_of_at 3 (bytesOfInt 4 16) 16 (.blk 2 0 .whole) (.blk 1 0 .whole) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (by decide) (ptrAdd_of (b := 1) 16 rfl ⟨rfl, rfl⟩ (by decide))
    (load_of (b := 1) (off := 16) (s := true) [7, 0, 0, 0, 0, 0, 0, 0] 7 rfl ⟨rfl, rfl⟩ (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (.inl ⟨.blk rfl, rfl, (.inl (Linked.compatTy_none rfl))⟩) rfl (by writable_bytes) rfl (by va_shape),
   get_ap 16 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-! #### A `va_list`'s cursor state is its 24 bytes (#1378)

The 24 bytes hold the cursor: `va_start`, `va_arg` and `va_copy` read
and write it only through them (`VaListGet`, `VaListGetFp`, `setAt`), and the
argument slots they reach through its pointers (`Mem.vaSlots`, the
areas', by location, not the list's). `va_start` and `va_copy` also
set a separate mark, `Mem.vaLive`; of the four macros' rules only
`va_end` reads it, as one of its two ways to step
(the shared view also exposes it, `SharedView.vaLive`, and no contract
reads it). So a copy of the bytes, in storage live and aligned for a
`va_list` and while the argument areas it points into last, is a list
wherever it is, and a pointer to one, while its object lives, reaches
it from any function. Each case below is also run against GCC (tests/run.sh,
`va-state`): `f(1, 5, ...)` reads 5. -/

/-- The memory after `memcpy(aq, ap, sizeof ap)` from the started `ap`:
`aq`, block 3, holds `ap`'s 24 bytes as they are (C17 7.24.2.1p2,
`Red.memcpy` copies them), with no mark. -/
def mMemcpy : Mem := (apAt 8 0).setAt 3 0 (apBytes 8 0)

/-- **(i) `va_arg` on a byte copy reads as the original would**: 5, the
first variadic argument, as GCC's code prints. -/
theorem va_arg_memcpy_copy :
    mMemcpy.vaLive 3 0 = false ∧
      Red X (argR intTy (.blk 3 0 .whole)) mMemcpy (.val (.int 5) []) (mMemcpy.setAt 3 0 ((bytesOfInt 4 16).map .int)) :=
  ⟨rfl, .vaArgReg (w := 1) rfl rfl
    (get_of_at 3 (bytesOfInt 4 8) 8 (.blk 2 0 .whole) (.blk 1 0 .whole) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (by decide) (ptrAdd_of (b := 1) 8 rfl ⟨rfl, rfl⟩ (by decide))
    (load_of (b := 1) (off := 8) [5, 0, 0, 0] 5 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide))
    (.inl ⟨.blk rfl, rfl, (ok_compatible _)⟩) rfl (by writable_bytes) rfl (by va_shape)⟩

/-- **(ii) `va_arg` through a `va_list *` in another function** of the
unit: the activation has no variadic frame (`actNo`), and `va_arg(*pap,
int)` on the pointer to `ap` reads 5, as GCC's code prints. -/
theorem va_arg_other_function :
    Red ⟨L, actNo⟩ (argR intTy ap) (apAt 8 0) (.val (.int 5) []) (afterReg (apAt 8 0) 16) :=
  .vaArgReg (w := 1) rfl rfl (get_ap 8 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (ptrAdd_of 8 rfl ⟨rfl, rfl⟩ (by decide))
    (load_of [5, 0, 0, 0] 5 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)) (.inl ⟨.blk rfl, rfl, (ok_compatible _)⟩)
    rfl (by writable_bytes) rfl (by va_shape)

/-- **A program starts with no variadic argument slot and no initialised
`va_list`** (`InitMem`): a `static va_list` is not initialised until a
`va_start` or `va_copy` (C11 7.16.1.3p2), so `va_end` of one from
startup is undefined. -/
theorem init_no_va {L' : Linked} {m : Mem} (h : InitMem L' m) (b : BlockId) (o : Nat) :
    m.vaSlots b o = none ∧ m.vaLive b o = false :=
  ⟨h.vaSlots b o, h.vaLive b o⟩

/-! ### Entering a variadic definition (`CallStep.internalVa`) -/

theorem bindParams_act {L' : Linked} {a m ps vs a' m' bs} (h : BindParams L' a m ps vs a' m' bs) :
    a'.fn = a.fn ∧ a'.body = a.body ∧ a'.va = a.va := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ _ _ _ ih => exact ih
  | consFlt _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | consAgg => assumption

/-- **A variadic definition is entered with its frame, and only it:**
every call step into a function body gives the activation a frame
(`Act.va`) exactly when the definition is variadic (`CallStep.internal`
and `internalVol` ask a non-variadic one), with `gp_offset` past the
named parameters' general-purpose registers and `fp_offset` past their
vector registers (`vaFixed`, of their unqualified types, an enumerated one
at its compatible integer type in the table of some unit, `vaTy`: the
rule's own is the definition's), and both areas among the blocks that end when the function returns. -/
theorem call_va_frame {L' : Linked} {E : EnvSpec} {log e c k a stk m s bs k' a' stk' m'}
    (h : CallStep L' E log e c k a stk m none (.stmt s (.endBlock bs k') a' stk' m')) :
    (a'.fn.type.variadic = false ∧ a'.va = none) ∨
      (a'.fn.type.variadic = true ∧ ∃ vf, a'.va = some vf ∧
        (∃ u, vaFixed L'.target 0 vaGpEnd 0 (a'.body.params.toList.map (vaTy (L'.enums u) ·.incoming.ty.nonAtomic)) =
          some (vf.gp, vf.fp, vf.ovfOff)) ∧
        vf.reg ∈ bs ∧ vf.ovf ∈ bs) := by
  cases h
  case internal =>
    have hb := bindParams_act ‹BindParams _ _ _ _ _ _ _ _›
    exact .inl ⟨by rw [hb.1]; simp only [Act.start]; assumption, by rw [hb.2.2]; rfl⟩
  case internalVol =>
    have hb := bindParams_act ‹BindParams _ _ _ _ _ _ _ _›
    exact .inl ⟨by rw [hb.1]; simp only [Act.start]; assumption, by rw [hb.2.2]; rfl⟩
  case internalMem | internalMemVol =>
    have hb := bindParams_act ‹BindParams _ _ _ _ _ _ _ _›
    exact .inl ⟨by rw [hb.1]; simp only [Act.startIn, Act.start]; assumption, by rw [hb.2.2]; rfl⟩
  case internalVa =>
    have hb := bindParams_act ‹BindParams _ _ _ _ _ _ _ _›
    refine .inr ⟨by dsimp only; rw [hb.1]; simp only [Act.start]; assumption, _, rfl, ?_, by simp, by simp⟩
    dsimp only
    rw [hb.2.1]
    exact ⟨_, ‹vaFixed _ _ _ _ _ = _›⟩

/-- **A variadic definition returning a structure or union is not
entered** (`CallStep.internalVa` asks another result type; the call is
outside the domain instead, `call_va_struct_ret_out`): every call step
into a variadic function's body is into one with another result type. -/
theorem call_va_no_struct_ret {L' : Linked} {E : EnvSpec} {log e c k a stk m s bs k' a' stk' m'}
    (h : CallStep L' E log e c k a stk m none (.stmt s (.endBlock bs k') a' stk' m'))
    (hv : a'.fn.type.variadic = true) : ∀ c, a'.fn.type.ret.ty.nonAtomic ≠ .composite c := by
  cases h
  case internal =>
    have hb := bindParams_act ‹BindParams _ _ _ _ _ _ _ _›
    have : a'.fn.type.variadic = false := by rw [hb.1]; simp only [Act.start]; assumption
    rw [this] at hv; cases hv
  case internalVol =>
    have hb := bindParams_act ‹BindParams _ _ _ _ _ _ _ _›
    have : a'.fn.type.variadic = false := by rw [hb.1]; simp only [Act.start]; assumption
    rw [this] at hv; cases hv
  case internalMem | internalMemVol =>
    have hb := bindParams_act ‹BindParams _ _ _ _ _ _ _ _›
    have : a'.fn.type.variadic = false := by rw [hb.1]; simp only [Act.startIn, Act.start]; assumption
    rw [this] at hv; cases hv
  case internalVa =>
    have hb := bindParams_act ‹BindParams _ _ _ _ _ _ _ _›
    dsimp only
    rw [hb.1]
    simp only [Act.start]
    assumption

/-- **A call through a function type whose variadicness differs from the
definition's is undefined** (C11 6.5.2.2p9): the types are not
compatible (`funCompatIn`), so no call rule applies. -/
theorem call_variadic_mismatch :
    ¬ L.CompatTy 0 0 (.function (.mk intTy [intTy] true true)) (.function (.mk intTy [intTy] false true)) :=
  not_compat (fun _ => rfl)

/-! ### What the slice covers -/

/-- **`va_arg` at a type of the INTEGER or SSE class is of the slice**,
so one with no step is undefined (`RedInSlice`); at `long double` it is
not (no layout, `vaClass`), so it is stuck. The macros are of the
slice. -/
theorem va_inSlice :
    NodeInSlice T #[] (.vaArg apE) intTy ∧ NodeInSlice T #[] (.vaArg apE) i128Ty ∧
      NodeInSlice T #[] (.vaArg apE) charPtrTy ∧ NodeInSlice T #[] (.vaArg apE) (.mk (.float .double) {} none) ∧
      NodeInSlice T #[] (.vaArg apE) (.mk (.float .float) {} none) ∧
      ¬ NodeInSlice T #[] (.vaArg apE) (.mk (.float .longDouble) {} none) ∧
      NodeInSlice T #[] (.builtin .vaStart #[apE] "__builtin_va_start" false) voidTy :=
  by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · intro h; cases h.2.1
  · rfl

/-- **An enumerated type has no variadic class of its own, whatever the
enum table and the entry** (`vaWords` gives a class to integer and
pointer types only). So a trailing argument that still has an enumerated
type has no layout (`vaLayout`), and an otherwise valid call to a
definition in the linked units passing one is outside the domain
(`VaCallOut`'s type-only clause, `call_va_enum_out`). The layout reads no
enum table (`#[]`) on this ground: the pinned frontend converts a source
argument of enumerated type to the integer kind it computes for the
default argument promotions (C17 6.5.2.2p7 and 6.3.1.1p2;
tests/intake/accept/enum-va.c). `va_arg(ap, enum E)` and a named
parameter of a variadic definition are classed at the compatible
integer type (`vaTy`, docs/design/ENUMS.md E5): `va_arg` at an
enumerated type with no entry in the table (`#[]`, so no compatible
type) is outside the slice (`NodeInSlice`), and at a complete one
compatible with `unsigned int` it is in. -/
theorem enum_va_paths (es : Array EnumInfo) (id u gp fo o : Nat) (v : Val) :
    vaClass T (.enum id) = none ∧ vaLayout T gp fo o (vaArgsOf u [.enum id] [v]) = none ∧
      ¬ NodeInSlice T #[] (.vaArg apE) (.mk (.enum id) {} none) ∧
      NodeInSlice T #[{ (default : EnumInfo) with compatible := .uint, complete := true }] (.vaArg apE)
        (.mk (.enum 0) {} none) :=
  ⟨rfl, rfl, fun h => (by cases h.2.1), ⟨rfl, rfl, rfl⟩⟩

/-! ### A variadic call, entered

`int f(int n, ...) { return; }` (unit 0) called as `f(1, 5)`: the call
steps into `f`, with `n` bound (block 1), the register save area (block
2) holding the `int` 5 at offset 8, its slot recorded, and the frame
`va_start` reads. -/

def fV : FunType := .mk intTy [intTy] true true
def paramN : Param := ⟨{ name := "n", type := intTy, align := 4, loc := default }, intTy, false, none⟩
def bodyV : FunctionBody := { params := #[paramN], locals := #[], body := .ret none }
def fdV : FunctionDecl :=
  { name := "f", symbol := "f", type := fV, linkage := .external, definition := .external, isInline := false,
    noreturn := false, body := some bodyV, loc := default }
def unitV : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[fdV]
def LV : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitV] }

def exI (n : ExprNode) : Ast.Expr := .mk n intTy .rvalue default
def callF (a : Ast.Expr) : ExprNode := .call (exI (.var (.global "f"))) #[exI (.intConst 1), a] fV false

/-- `f`'s function block, 0, unplaced. -/
def fBlk : Block :=
  { size := 1, align := 1, contents := undefs, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .function (some 0) "f", owner := .unit, ty := .untyped }

def mF : Mem := { blocks := fun b => if b = 0 then some fBlk else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- The blocks below `N` are small, aligned to a divisor of 256 and
unplaced. -/
def fitsB (m : Mem) (N : Nat) : Bool :=
  (List.range N).all fun b => match m.blocks b with
    | some blk => decide (blk.size ≤ 256) && decide (blk.align ∣ 256) && blk.addr.isNone
    | none => true

theorem consistent_fin (m : Mem) (N : Nat) (hN : N ≤ 1024) (hc : m.constraints = [])
    (hout : ∀ b, N ≤ b → m.blocks b = none) (hin : fitsB m N = true) :
    m.Consistent (fun b => 256 * (b + 1)) := by
  have key : ∀ b blk, m.blocks b = some blk → b < N ∧ blk.size ≤ 256 ∧ blk.align ∣ 256 ∧ blk.addr = none := by
    intro b blk hb
    have hbN : b < N := by
      by_cases h : N ≤ b
      · rw [hout b h] at hb; cases hb
      · exact Nat.lt_of_not_le h
    have := List.all_eq_true.1 hin b (List.mem_range.2 hbN)
    rw [hb] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at this
    exact ⟨hbN, this.1.1, this.1.2, this.2⟩
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, by simp [hc]⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := key b blk hb
    have h0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h₃ (Nat.dvd_mul_right 256 (b + 1)))
    have hpos := (fun x : Nat => show 0 < 256 * (x + 1) by omega) b
    refine ⟨h0, hpos, Block.fits_of_le h0 hpos ?_ (by simp [h₄]), by simp [h₄]⟩
    exact (fun (x s : Nat) (_ : x < N) (_ : s ≤ 256) => show 256 * (x + 1) + s ≤ Mem.addrBound from
      Nat.le_trans (by omega : 256 * (x + 1) + s ≤ 2 ^ 20) (by decide)) b _ h₁ h₂
  · obtain ⟨-, h₂, -⟩ := key b blk hb
    obtain ⟨-, h₂', -⟩ := key b' blk' hb'
    have : ∀ x y s s' : Nat, x ≠ y → s ≤ 256 → s' ≤ 256 →
        256 * (x + 1) + s ≤ 256 * (y + 1) ∨ 256 * (y + 1) + s' ≤ 256 * (x + 1) := by intros; omega
    exact this b b' _ _ hne h₂ h₂'

/-- `n` bound. -/
def nBlk : Block :=
  { size := 4, align := 4, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 1,
    died := none, kind := .object true, owner := .unit, ty := LV.declTy 0 intTy }

def mN : Mem :=
  ((mF.alloc 4 4 (LV.declTy 0 intTy) (.object true) .unit false).1.commit (.blk 1 0 .whole) true).update 1
    (Mem.setBytes nBlk 0 ((bytesOfInt 4 (convInt T .int 1)).map .int))

def layF : List VaSlot :=
  match vaLayout T 8 48 0 (vaArgsOf 0 [intTy.ty] [.int 5]) with
  | some (l, _) => l
  | none => []

/-- The memory once `f` is entered. -/
def mE : Mem := ((mN.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc 1 16 .untyped (.object true) .unit false).1.vaInstall 2 3 layF

/-- `f`'s named `int n` bound to 1, in `mN`. -/
theorem bind_n : ∃ a' bs, BindParams LV (Act.start 0 fdV bodyV) mF bodyV.params.toList [.int 1] a' mN bs := by
  have hout : ∀ b, 4 ≤ b → (mF.alloc 4 4 (LV.declTy 0 intTy) (.object true) .unit false).1.blocks b = none := by
    intro b hb
    have h₀ : b ≠ 0 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 0 by omega) b hb
    have h₁ : b ≠ 1 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 1 by omega) b hb
    simp [Mem.alloc, Mem.update, mF, h₀, h₁]
  exact ⟨_, _, .cons (v := .int 1) rfl rfl ⟨_, consistent_fin _ 4 (by decide) rfl hout (by decide)⟩
      (.mk (.blk rfl rfl rfl (by decide) (aligned_of rfl (by decide) (by decide))) rfl rfl) .nil⟩

/-- **A variadic call enters its definition with its arguments laid
out:** `f(1, 5)` steps into `f`'s body, with the frame `⟨2, 3, 8, 48, 0⟩`
(`gp_offset` past `n`), and the `int` 5 at offset 8 of the register save
area, its slot recorded as the first variadic argument. -/
theorem call_va_enters (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ∃ s k' a' stk', CallStep LV E log (.op (callF (exI (.intConst 5))) intTy
        [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 1) [], .val (.int 5) []]) c k actNo stk mF none
        (.stmt s k' a' stk' mE) ∧
      a'.va = some ⟨2, 3, 8, vaGpEnd, 0⟩ ∧ mE.vaSlots 2 8 = some (0, intTy.ty, 8, 48, 3, 0) ∧
      bytesAt mE 2 8 4 = ([5, 0, 0, 0] : List (BitVec 8)).map .int := by
  have hout : ∀ (m : Mem), m = (mF.alloc 4 4 (LV.declTy 0 intTy) (.object true) .unit false).1 ∨ m = ((mN.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc 1 16 .untyped (.object true) .unit false).1 →
      ∀ b, 4 ≤ b → m.blocks b = none := by
    rintro m (rfl | rfl) b hb <;>
    · have h₀ : b ≠ 0 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 0 by omega) b hb
      have h₁ : b ≠ 1 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 1 by omega) b hb
      have h₂ : b ≠ 2 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 2 by omega) b hb
      have h₃ : b ≠ 3 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 3 by omega) b hb
      simp [Mem.alloc, Mem.update, mN, mF, Mem.commit, h₀, h₁, h₂, h₃]
  refine ⟨_, _, _, _, .internalVa (p := .blk 0 0 .whole) (b := 0) (u := 0) (sym := "f") (d := fdV) (body := bodyV)
    (gp := 8) (fo := 48) (o := 0) (lay := layF) (osz := 0) (m' := mN)
    .here rfl (noConflict_nil3) rfl rfl rfl rfl rfl rfl (fun _ h => nomatch h) (Linked.compatTy_none (by decide))
    (.cons (.inl (Linked.compatTy_none rfl)) (.extra rfl)) (by simp [Passable, Val.Indet])
    (.cons (v := .int 1) rfl rfl ⟨_, consistent_fin _ 4 (by decide) rfl (hout _ (.inl rfl)) (by decide)⟩
      (.mk (.blk rfl rfl rfl (by decide) (aligned_of rfl (by decide) (by decide))) rfl rfl) .nil)
    rfl rfl ⟨_, consistent_fin _ 4 (by decide) rfl (hout _ (.inr rfl)) (by decide)⟩ rfl, rfl, rfl, by decide⟩

/-- **`Step.callUB` can make a call undefined when it is not outside the
domain** (`VaCallOut`, as `FltCallOut`). `vaCallOut_no_ub` is the
negative: under its hypotheses (every redex a `VaCallOut` call, no other
undefined behaviour), there is no step to `.wrong`. -/
theorem callUB_notVa (L : Linked) (E : EnvSpec) (log : List Event) {e fn args fty gen ty kids r' e' c k a stk m}
    (hp : Plug e (.op (.call fn args fty gen) ty kids) r' e') (ho : ¬ FltCallOut L E log a.unit m args fty kids)
    (hv : ¬ VaCallOut L a.unit m args fty kids) (hg : CallUBGuard L E log a.unit m args fty kids)
    (hk : ∀ k ∈ kids, k.done.isSome) (hc : ¬ ∃ l s, CallStep L E log e c k a stk m l s)
    (hrw : e.rmwOpen = false) :
    Step L E log (.expr e c k a stk m) none .wrong :=
  .callUB hp ho hv hg hk hc (by simp [hrw])

/-- `f(1, 2.0)`: a `double` argument. -/
def dblTy : QualType := .mk (.float .double) {} none

/-- `f(1, 2.0L)`: a `long double` argument. -/
def ldblTy : QualType := .mk (.float .longDouble) {} none

/-- **A variadic call with a `long double` argument is outside the
domain, not undefined** (`VaCallOut`, so `Step.callUB` does not apply):
`f(1, 2.0L)` would enter `f` (which may well not read the argument) but
for the `long double`, which has no layout (`vaClass`; the slice's
policy, `noAbiTy`). A `double` one has one (`layout_double_reg`). -/
theorem call_va_long_double_out :
    VaCallOut LV 0 mF #[exI (.intConst 1), .mk (.intConst 0) ldblTy .rvalue default] fV
      [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 1) [], .val (.f64 0x4000000000000000) []] :=
  ⟨_, _, _, _, _, _, 0, "f", fdV, bodyV, rfl, noConflict_nil3, rfl, rfl, rfl, by simp [Passable, Val.Indet], rfl, rfl,
    rfl, Linked.compatTy_none (by decide), .cons (.inl (Linked.compatTy_none rfl)) (.extra rfl),
    let ⟨a', bs, h⟩ := bind_n; ⟨a', mN, bs, h⟩, .inr (.inr (.inl (by decide)))⟩

/-- **No undefined behaviour at a variadic call outside the domain**
(the negative of `callUB_notVa`): an expression whose redexes are all
calls outside the domain (`VaCallOut`), with no other undefined
behaviour in it, no call of `__builtin_alloca`, no statement expression
and no node on structure values, has no step to `.wrong`.
Not as an operand of an `asm` block. As `fltCallOut_no_ub`
(SemTestsFloat) for `FltCallOut`; `call_va_long_double_no_ub` is an
instance. -/
theorem vaCallOut_no_ub (L : Linked) (E : EnvSpec) (log : List Event) {e c k a stk m}
    (hv : ∀ v fp, e ≠ .val v fp) (hasm : ∀ info outs ins res i, c ≠ .asmOp info outs ins res i) (hac : ∀ fp, ¬ c.asmConflict fp)
    (hr : ∀ r r' e', Plug e r r' e' → ¬ RedInSlice L.target (L.enums a.unit) r ∧ ¬ RedUB ⟨L, a⟩ r m ∧ ¬ VolRedex L.target (L.enums a.unit) r)
    (hc : ∀ n ty kids r' e', Plug e (.op n ty kids) r' e' → ¬ KidsConflict kids)
    (hagg : ∀ n ty kids r' e', Plug e (.op n ty kids) r' e' → ¬ AggNodeIn L.target (L.comps a.unit) (L.enums a.unit) n ty kids)
    (hout : ∀ fn args fty gen ty kids r' e', Plug e (.op (.call fn args fty gen) ty kids) r' e' →
      VaCallOut L a.unit m args fty kids)
    (hal : ∀ b args nm fe ty kids r' e', Plug e (.op (.builtin b args nm fe) ty kids) r' e' → ¬ IsAlloca b)
    (hse : ∀ xs body v ty cat loc r' e', ¬ Plug e (.src (.mk (.stmtExpr xs body v) ty cat loc)) r' e')
    (hat : ∀ r r' e', Plug e r r' e' → ¬ AtomicRedex L.target (L.enums a.unit) r ∧ ¬ AtomicUBSome ⟨L, a⟩ r m) :
    ¬ Step L E log (.expr e c k a stk m) none .wrong := by
  intro h
  generalize hs : State.expr e c k a stk m = s at h
  generalize hw : State.wrong = w at h
  cases h with
  | exprUB hp hin _ => cases hs; exact (hr _ _ _ hp).1 hin
  | exprUBSome hp hu => cases hs; exact (hr _ _ _ hp).2.1 hu
  | exprConflictUB hx => cases hs; obtain ⟨_, _, _, _, _, hp, hk⟩ := hx; exact hc _ _ _ _ _ hp hk.of_unseq
  | volUB hp hvr _ _ => cases hs; exact (hr _ _ _ hp).2.2 hvr
  | callUB hp _ hnv _ => cases hs; exact hnv (hout _ _ _ _ _ _ _ _ hp)
  | callPreUB hp hk _ hn hb _ hkd | callPreCompUB hp hk _ hn hb _ hkd =>
    cases hs
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hk', -, hn', hb', -, -, hkd', -⟩ := hout _ _ _ _ _ _ _ _ hp
    rw [hk] at hk'; cases hk'
    rw [hn] at hn'; cases hn'
    rw [hb] at hb'; cases hb'
    rw [hkd] at hkd'; cases hkd'
  | stmtExprUB _ hp => cases hs; exact hse _ _ _ _ _ _ _ _ hp
  | atomicUB hp har | atomicVolUB hp har | atomicHitUB hp har => cases hs; exact (hat _ _ _ hp).1 har
  | atomicUBSome hp hu => cases hs; exact (hat _ _ _ hp).2 hu
  | call _ hcs => subst hw; cases hcs
  | asmConflictUB | asmUB | asmVolUB | asmPlaceUB => cases hs; exact absurd rfl (hasm _ _ _ _ _)
  | asmConflictTmpsUB hx => cases hs; exact hac _ hx
  | allocaUB hi hp _ _ _ => cases hs; exact hal _ _ _ _ _ _ _ _ hp hi
  | exprAggUB hp _ hn _ _ => cases hs; exact hagg _ _ _ _ _ hp hn
  | _ => first | (cases hs; done) | (cases hw; done) | (cases hs; exact hv _ _ rfl)

/-- The redexes of a node whose operands are all values: the node or
one of them. -/
theorem plug_vals {n ty kids r r' e'} (hk : ∀ k ∈ kids, ∃ v fp, k = .val v fp) (h : Plug (.op n ty kids) r r' e') :
    r = .op n ty kids ∨ ∃ v fp, r = .val v fp := by
  cases h with
  | here => exact .inl rfl
  | kid hi hp =>
    obtain ⟨v, fp, rfl⟩ := hk _ (List.mem_of_getElem? hi)
    cases hp; exact .inr ⟨_, _, rfl⟩

/-- **`f(1, 2.0L)` has no step to `.wrong`** (`vaCallOut_no_ub` on
`call_va_long_double_out`): the call is outside the domain, so
`Step.callUB` does not make it undefined. -/
theorem call_va_long_double_no_ub (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) :
    ¬ Step LV E log (.expr (.op (callF (.mk (.intConst 0) ldblTy .rvalue default)) intTy
        [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 1) [], .val (.f64 0x4000000000000000) []]) .discard k actNo stk mF)
      none .wrong := by
  have hk : ∀ k ∈ [RExpr.val (.ptr (.blk 0 0 .whole)) [], .val (.int 1) [], .val (.f64 0x4000000000000000) []],
      ∃ v fp, k = .val v fp := by simp
  refine vaCallOut_no_ub _ _ _ (fun _ _ => nofun) (fun _ _ _ _ _ => nofun) (fun _ h => h) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro r r' e' hp
    rcases plug_vals hk hp with rfl | ⟨v, fp, rfl⟩
    · refine ⟨fun h => h.2, fun h => ?_, fun h => h⟩
      cases h <;> first | (simp_all [RedInSlice, NodeInSlice, NullptrRedex, accessed, bfAccessed, callF]; done) | (rename_i hb _ _; cases hb)
    · refine ⟨fun h => h, fun h => ?_, fun h => h⟩
      cases h <;> first | (simp_all [RedInSlice, NullptrRedex, accessed, bfAccessed]; done) | (rename_i hb _ _; cases hb)
  · intro n ty kids r' e' hp
    rcases plug_vals hk hp with h | ⟨_, _, h⟩ <;> cases h
    rintro ⟨i, j, ki, kj, -, hi, -, x, hx, -⟩
    have : ki.touched = [] := by
      rcases i with _ | _ | _ | i <;> simp at hi <;> subst hi <;> rfl
    rw [this] at hx; cases hx
  · intro n ty kids r' e' hp
    rcases plug_vals hk hp with h | ⟨_, _, h⟩ <;> cases h
    exact id
  · intro fn args fty gen ty kids r' e' hp
    rcases plug_vals hk hp with h | ⟨_, _, h⟩ <;> cases h
    exact call_va_long_double_out
  · intro b args nm fe ty kids r' e' hp
    rcases plug_vals hk hp with h | ⟨_, _, h⟩ <;> cases h
  · intro xs body v ty cat loc r' e' hp
    rcases plug_vals hk hp with h | ⟨_, _, h⟩ <;> cases h
  · intro r r' e' hp
    rcases plug_vals hk hp with rfl | ⟨v, fp, rfl⟩
    · exact ⟨fun h => h.2, fun h => by cases h⟩
    · exact ⟨id, fun h => by cases h⟩

theorem noConflict_nil4 : NoConflict [[], [], [], []] := by
  rintro i j f g - hf - ⟨x, hx, -⟩
  have : f = [] := by
    match i, hf with
    | 0, hf | 1, hf | 2, hf | 3, hf => cases hf; rfl
  subst this; cases hx

/-- `f(1, 5, 2.5)`: a call passing a `double` too. -/
def callFD : ExprNode :=
  .call (exI (.var (.global "f"))) #[exI (.intConst 1), exI (.intConst 5), .mk (.intConst 0) dblTy .rvalue default] fV false

def layFD : List VaSlot :=
  match vaLayout T 8 48 0 (vaArgsOf 0 [intTy.ty, dblTy.ty] [.int 5, .f64 0x4004000000000000]) with
  | some (l, _) => l
  | none => []

/-- The memory once `f` is entered from `f(1, 5, 2.5)`. -/
def mED : Mem := ((mN.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc 1 16 .untyped (.object true) .unit false).1.vaInstall 2 3 layFD

/-- **A trailing `double` enters with the call** (`CallStep.internalVa`):
`f(1, 5, 2.5)` steps into `f`, the `double` in the first vector register
(offset 48 of the register save area) after the `int` at offset 8: the
`int`'s slot is recorded at `gp_offset` 8, the `double`'s at
`gp_offset` 16 (past the `int`) and `fp_offset` 48. -/
theorem call_va_enters_double (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ∃ s k' a' stk', CallStep LV E log (.op callFD intTy
        [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 1) [], .val (.int 5) [], .val (.f64 0x4004000000000000) []]) c k actNo stk mF none
        (.stmt s k' a' stk' mED) ∧
      a'.va = some ⟨2, 3, 8, vaGpEnd, 0⟩ ∧ mED.vaSlots 2 48 = some (0, dblTy.ty, 16, 48, 3, 0) ∧
      mED.vaSlots 2 8 = some (0, intTy.ty, 8, 48, 3, 0) := by
  have hout : ∀ (m : Mem), m = (mF.alloc 4 4 (LV.declTy 0 intTy) (.object true) .unit false).1 ∨ m = ((mN.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc 1 16 .untyped (.object true) .unit false).1 →
      ∀ b, 4 ≤ b → m.blocks b = none := by
    rintro m (rfl | rfl) b hb <;>
    · have h₀ : b ≠ 0 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 0 by omega) b hb
      have h₁ : b ≠ 1 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 1 by omega) b hb
      have h₂ : b ≠ 2 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 2 by omega) b hb
      have h₃ : b ≠ 3 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 3 by omega) b hb
      simp [Mem.alloc, Mem.update, mN, mF, Mem.commit, h₀, h₁, h₂, h₃]
  refine ⟨_, _, _, _, .internalVa (p := .blk 0 0 .whole) (b := 0) (u := 0) (sym := "f") (d := fdV) (body := bodyV)
    (gp := 8) (fo := 48) (o := 0) (lay := layFD) (osz := 0) (m' := mN)
    .here rfl (noConflict_nil4) rfl rfl rfl rfl rfl rfl (fun _ h => nomatch h) (Linked.compatTy_none (by decide))
    (.cons (.inl (Linked.compatTy_none rfl)) (.extra rfl)) (by simp [Passable, Val.Indet])
    (.cons (v := .int 1) rfl rfl ⟨_, consistent_fin _ 4 (by decide) rfl (hout _ (.inl rfl)) (by decide)⟩
      (.mk (.blk rfl rfl rfl (by decide) (aligned_of rfl (by decide) (by decide))) rfl rfl) .nil)
    rfl rfl ⟨_, consistent_fin _ 4 (by decide) rfl (hout _ (.inr rfl)) (by decide)⟩ rfl, rfl, rfl, rfl⟩

/-- `struct S f(int n, ...)`, in a unit whose table has `struct S`. -/
def fS : FunType := .mk (.mk (.composite 0) {} none) [intTy] true true
def fdS : FunctionDecl := { fdV with type := fS }
def LVS : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ unitV with composites := #[compS (.enum 0)], functions := #[fdS] }] }

theorem compat_fS : LVS.CompatTy 0 0 (.function fS) (.function fS) :=
  ⟨fun a b => a == 0 && b == 0, fun a b h => ⟨compS (.enum 0), compS (.enum 0), by
      simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, rfl⟩ := h; rfl, by
      simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, rfl⟩ := h; rfl, by
      simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl, by show _ ∧ _; decide⟩⟩⟩,
    fun _ a b h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; omega, by decide⟩

theorem bind_nS : ∃ a' m' bs, BindParams LVS (Act.start 0 fdS bodyV) mF bodyV.params.toList [.int 1] a' m' bs := by
  have hout : ∀ b, 4 ≤ b → (mF.alloc 4 4 (LVS.declTy 0 intTy) (.object true) .unit false).1.blocks b = none := by
    intro b hb
    have h₀ : b ≠ 0 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 0 by omega) b hb
    have h₁ : b ≠ 1 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 1 by omega) b hb
    simp [Mem.alloc, Mem.update, mF, h₀, h₁]
  exact ⟨_, _, _, .cons (v := .int 1) rfl rfl ⟨_, consistent_fin _ 4 (by decide) rfl hout (by decide)⟩
      (.mk (.blk rfl rfl rfl (by decide) (aligned_of rfl (by decide) (by decide))) rfl rfl) .nil⟩

/-- **A variadic definition returning a structure is outside the domain**
(`VaCallOut`): the psABI may return it through a hidden pointer in
`%rdi`, which moves every argument along, and the layout does not model
it (`CallStep.internalVa` asks another result type). Here `f(1, 5)` for
`struct S f(int n, ...)`. -/
theorem call_va_struct_ret_out :
    VaCallOut LVS 0 mF #[exI (.intConst 1), exI (.intConst 5)] fS
      [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 1) [], .val (.int 5) []] :=
  ⟨_, _, _, _, _, _, 0, "f", fdS, bodyV, rfl, noConflict_nil3, rfl, rfl, rfl, by simp [Passable, Val.Indet], rfl, rfl,
    rfl, compat_fS, .cons (.inl (Linked.compatTy_none rfl)) (.extra rfl),
    bind_nS, .inl ⟨0, rfl⟩⟩

/-- **A call is outside the domain only if its named parameters can be
bound** (`VaCallOut`): one whose named parameters cannot be placed stays
undefined (`Step.callUB`), whatever its floating arguments. -/
theorem vaCallOut_binds {L' : Linked} {u₀ : Nat} {m : Mem} {args : Array Ast.Expr} {fty : FunType} {kids : List RExpr}
    (h : VaCallOut L' u₀ m args fty kids) :
    ∃ p vs fps u sym d body, valsOf kids = some (.ptr p :: vs, fps) ∧ L'.funDefIn u sym = some (d, body) ∧
      ∃ a' m' bs, BindParams L' (Act.start u d body) m body.params.toList (vs.take body.params.size) a' m' bs :=
  let ⟨p, vs, fps, _, _, _, u, sym, d, body, hk, _, _, _, _, _, _, hd, _, _, _, hb, _⟩ := h
  ⟨p, vs, fps, u, sym, d, body, hk, hd, hb⟩

/-- **A missing value is not outside the domain** (`VaCallOut`): with
`double g(void) {}` falling off its end, `f(1, g())` passes the missing
value of `g()`, whose use is undefined (C11 6.9.1p12), so `Step.callUB`
still applies; the `double` argument type does not make it out of the
domain. -/
theorem call_va_missing_not_out :
    ¬ VaCallOut LV 0 mF #[exI (.intConst 1), .mk (.intConst 0) dblTy .rvalue default] fV
      [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 1) [], .val .void []] := by
  rintro ⟨_, vs, _, _, _, _, _, _, _, _, hk, -, -, -, -, hv, -⟩
  cases hk
  exact (hv .void (by simp)).2 rfl

/-- **Ordinary trailing arguments are not outside the domain**
(`VaCallOut`): `f(1, 5, 2.0, &x)` passes an `int`, a `double` and a
pointer, each with a class and a chunk (`vaClass`, `chunkOf`), to `int
f(int n, ...)`, whose named parameter has its registers (`vaFixed`), on
System V's `va_list`; the clause names types only, so it does not hold
whatever the values. -/
theorem call_va_scalars_not_out :
    ¬ VaCallOut LV 0 mF #[exI (.intConst 1), exI (.intConst 5), .mk (.intConst 0) dblTy .rvalue default,
        .mk (.intConst 0) (.mk (.pointer intTy) {} none) .rvalue default] fV
      [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 1) [], .val (.int 5) [], .val (.f64 0x4000000000000000) [],
        .val (.ptr (.blk 0 0 .whole)) []] := by
  rintro ⟨_, vs, _, _, _, _, _, _, d, body, hk, -, hn, hb, -, -, hkd, hd, -, -, -, -, hor⟩
  cases hk
  simp [mF, Mem.norm] at hn hb
  obtain ⟨rfl, rfl⟩ := hb
  simp [fBlk] at hkd
  obtain ⟨rfl, rfl⟩ := hkd
  have hf : LV.funDefIn 0 "f" = some (fdV, bodyV) := rfl
  rw [hf] at hd
  cases hd
  rcases hor with ⟨c, hc⟩ | hl | ht | hv
  · cases hc
  · cases hl
  · revert ht; decide
  · exact hv rfl

/-- **A trailing value that does not encode at its type's chunk is not
outside the domain** (`VaCallOut`, decision 72, #1170): `f(1, 5)` whose
trailing `int` argument holds a `double`'s value (`.f64`, a state no
well-typed program reaches) has no layout (`Mem.encode` fails), but the
clause names types only, so the call is `Step.callUB`, not out of the
domain. -/
theorem call_va_value_mismatch_not_out :
    ¬ VaCallOut LV 0 mF #[exI (.intConst 1), exI (.intConst 5)] fV
      [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 1) [], .val (.f64 0x4000000000000000) []] := by
  rintro ⟨_, vs, _, _, _, _, _, _, d, body, hk, -, hn, hb, -, -, hkd, hd, -, -, -, -, hor⟩
  cases hk
  simp [mF, Mem.norm] at hn hb
  obtain ⟨rfl, rfl⟩ := hb
  simp [fBlk] at hkd
  obtain ⟨rfl, rfl⟩ := hkd
  have hf : LV.funDefIn 0 "f" = some (fdV, bodyV) := rfl
  rw [hf] at hd
  cases hd
  rcases hor with ⟨c, hc⟩ | hl | ht | hv
  · cases hc
  · cases hl
  · revert ht; decide
  · exact hv rfl

/-- The layout of that call does fail: the trailing `int` holds no
integer (`Mem.encode` of `.f64` at an `int`'s chunk). -/
example : vaLayout LV.target 8 48 0 (vaArgsOf 0 [.int .int] [.f64 0x4000000000000000]) = none := by decide

/-! ### The target

The rules lay out System V's `va_list`, so they apply only on a target
that uses it (`Target.vaList = .sysvX86_64`; all of `Red.vaStart` ...
`Red.vaArgSseOvf`); on AAPCS64 the macros are
outside the slice and calls to variadic definitions outside the domain. -/

/-- **Entering a variadic definition needs System V's `va_list`**
(`CallStep.internalVa`). -/
theorem call_va_sysv {L' : Linked} {E : EnvSpec} {log e c k a stk m s bs k' a' stk' m'}
    (h : CallStep L' E log e c k a stk m none (.stmt s (.endBlock bs k') a' stk' m'))
    (hv : a'.fn.type.variadic = true) : L'.target.vaList = .sysvX86_64 := by
  cases h
  case internal =>
    have hb := bindParams_act ‹BindParams _ _ _ _ _ _ _ _›
    have : a'.fn.type.variadic = false := by rw [hb.1]; simp only [Act.start]; assumption
    rw [this] at hv; cases hv
  case internalVol =>
    have hb := bindParams_act ‹BindParams _ _ _ _ _ _ _ _›
    have : a'.fn.type.variadic = false := by rw [hb.1]; simp only [Act.start]; assumption
    rw [this] at hv; cases hv
  case internalMem | internalMemVol =>
    have hb := bindParams_act ‹BindParams _ _ _ _ _ _ _ _›
    have : a'.fn.type.variadic = false := by rw [hb.1]; simp only [Act.startIn, Act.start]; assumption
    rw [this] at hv; cases hv
  case internalVa => assumption

/-- **`va_start`, `va_end`, `va_copy` and `va_arg` step only on System V's
`va_list`** (`Red.vaStart`, `Red.vaEnd`, `Red.vaCopy`, `Red.vaArgReg`, `Red.vaArgOvf`):
the layout they read is that one. -/
theorem va_start_sysv {X : Ctx} {p : Ptr} {m r' m'} (h : Red X (startR p) m r' m') :
    X.L.target.vaList = .sysvX86_64 := by
  cases h <;> first | assumption | (simp_all [bitWidthOk]; done) | contradiction

theorem va_end_sysv {X : Ctx} {p : Ptr} {m r' m'} (h : Red X (endR p) m r' m') :
    X.L.target.vaList = .sysvX86_64 := by
  cases h <;> first | assumption | (simp_all [bitWidthOk]; done) | contradiction

theorem va_copy_sysv {X : Ctx} {d s : Ptr} {m r' m'} (h : Red X (copyR d s) m r' m') :
    X.L.target.vaList = .sysvX86_64 := by
  cases h <;> first | assumption | (simp_all [bitWidthOk]; done) | contradiction

/-- **On AAPCS64 the macros are outside the slice** (`NodeInSlice`): no
rule, and not undefined. -/
theorem va_out_of_slice_aapcs64 (t : QualType) :
    ¬ NodeInSlice Target.aarch64_linux #[] (.builtin .vaStart #[apE] "__builtin_va_start" false) voidTy ∧
    ¬ NodeInSlice Target.aarch64_linux #[] (.vaArg apE) t := by
  refine ⟨?_, ?_⟩ <;> simp [NodeInSlice, Target.aarch64_linux, -vaWords]

/-- `LV` (`int f(int n, ...)`) on AArch64. -/
def LVA : Linked := { target := Target.aarch64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitV] }

theorem bind_nA : ∃ a' m' bs, BindParams LVA (Act.start 0 fdV bodyV) mF bodyV.params.toList [.int 1] a' m' bs := by
  have hout : ∀ b, 4 ≤ b → (mF.alloc 4 4 (LVA.declTy 0 intTy) (.object true) .unit false).1.blocks b = none := by
    intro b hb
    have h₀ : b ≠ 0 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 0 by omega) b hb
    have h₁ : b ≠ 1 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 1 by omega) b hb
    simp [Mem.alloc, Mem.update, mF, h₀, h₁]
  exact ⟨_, _, _, .cons (v := .int 1) rfl rfl ⟨_, consistent_fin _ 4 (by decide) rfl hout (by decide)⟩
      (.mk (.blk rfl rfl rfl (by decide) (aligned_of rfl (by decide) (by decide))) rfl rfl) .nil⟩

/-- **On AAPCS64, `f(1, 5)` to a variadic definition is outside the
domain** (`VaCallOut`), not undefined, with only integer arguments. -/
theorem call_va_aapcs64_out :
    VaCallOut LVA 0 mF #[exI (.intConst 1), exI (.intConst 5)] fV
      [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 1) [], .val (.int 5) []] :=
  ⟨_, _, _, _, _, _, 0, "f", fdV, bodyV, rfl, noConflict_nil3, rfl, rfl, rfl, by simp [Passable, Val.Indet], rfl, rfl,
    rfl, Linked.compatTy_none (by decide), .cons (.inl (Linked.compatTy_none rfl)) (.extra rfl),
    bind_nA, .inr (.inr (by decide))⟩

/-- **A variadic argument with no layout puts the call outside the
domain** (`VaCallOut`), not undefined: `f(1, nullptr)` (C23 `nullptr_t`,
which `vaWords` does not lay out). -/
theorem call_va_nullptr_out :
    VaCallOut LV 0 mF #[exI (.intConst 1), .mk (.intConst 0) (.mk .nullptr {} none) .rvalue default] fV
      [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 1) [], .val (.int 0) []] :=
  ⟨_, _, _, _, _, _, 0, "f", fdV, bodyV, rfl, noConflict_nil3, rfl, rfl, rfl, by simp [Passable, Val.Indet], rfl, rfl,
    rfl, Linked.compatTy_none (by decide), .cons (.inl (Linked.compatTy_none rfl)) (.extra rfl),
    let ⟨a', bs, h⟩ := bind_n; ⟨a', mN, bs, h⟩, .inr (.inr (.inl (by decide)))⟩


/-- **So is an argument of enumerated type** (`enum_va_paths`): `f(1, x)`
with `x` of type `enum E` (entry 0) passed as is, its value an `int`, to
the synthetic definition `fdV`. The callee is compatible and its named
parameter binds, so the call is outside the domain by the argument's
type alone, not undefined. -/
theorem call_va_enum_out :
    VaCallOut LV 0 mF #[exI (.intConst 1), .mk (.intConst 0) (.mk (.enum 0) {} none) .rvalue default] fV
      [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 1) [], .val (.int 0) []] :=
  ⟨_, _, _, _, _, _, 0, "f", fdV, bodyV, rfl, noConflict_nil3, rfl, rfl, rfl, by simp [Passable, Val.Indet], rfl, rfl,
    rfl, Linked.compatTy_none (by decide), .cons (.inl (Linked.compatTy_none rfl)) (.extra rfl),
    let ⟨a', bs, h⟩ := bind_n; ⟨a', mN, bs, h⟩, .inr (.inr (.inl (by decide)))⟩

/-! ### `va_arg` of a pointer to a variable length array

`va_arg(ap, P)` with `typedef int (*P)[n]` in an activation whose bound
`n` (in block 3) holds 2, of a pointer argument recorded as `int (*)[2]`
or `int (*)[3]`, from the register save area (`gp_offset` 8) and from
the overflow area (`gp_offset` 48): the recorded type's constant length
must agree with the saved bound (`VaShape`, C17 7.16.1.1p2, 6.7.6.2p6). -/

def rowPtr (k : ArrayLen) : QualType := .mk (.pointer (.mk (.array intTy k) {} none)) {} none
def actN : Act := actVa.bind "n" 3
def XN : Ctx := ⟨L, actN⟩

/-- The call's one variadic argument, `sPtr` as `int (*)[k]`, at
`gp_offset` `g`; block 3 holds the bound 2. -/
def mRow (k : ArrayLen) (g : Nat) : Mem :=
  (base.vaInstall 1 2 (match vaLayout T g 48 0 [⟨0, (rowPtr k).ty, .ptr sPtr⟩] with
    | some (l, _) => l | none => [])).setAt 3 0 ((bytesOfInt 8 2).map .int)

theorem va_arg_vla_reg_ok :
    Red XN (argR (rowPtr (.variable "n")) ap) (apAt 8 0 (mRow (.fixed 2) 8)) (.val (.ptr sPtr) [])
      (afterReg (apAt 8 0 (mRow (.fixed 2) 8)) 16) :=
  .vaArgReg (w := 1) rfl rfl (get_ap 8 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (ptrAdd_of 8 rfl ⟨rfl, rfl⟩ (by decide))
    (loadPtr_of sPtr rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide))
    (.inl ⟨.blk rfl, rfl, .inl (Linked.compatTy_none rfl)⟩) rfl (by writable_bytes) rfl
    (fun u t g f bo oo h => by
      have h' : some (0, (rowPtr (.fixed 2)).ty, 8, 48, 2, 0) = some (u, t, g, f, bo, oo) := by rw [← h]; rfl
      cases h'
      exact ⟨fun x y hx hy => by
        rw [(actN_bound : lenVal XN.act _ (.variable "n") = some 2)] at hx; cases hx; cases hy; rfl, trivial⟩)

theorem va_arg_vla_reg_mismatch_no_step (r' : RExpr) (m' : Mem) :
    ¬ Red XN (argR (rowPtr (.variable "n")) ap) (apAt 8 0 (mRow (.fixed 3) 8)) r' m' := by
  intro h
  obtain ⟨w, c, bq, oq, m₂, v, u, t', sf, hw, hc, hl | hl, hs, hsh⟩ :=
    va_arg_reads_slot_shape (A := actN) 8 0 (ap_inv) not_env ovf_al h
  · cases hw
    obtain ⟨rfl, rfl, hsl, -⟩ := load_at rfl hl.2
    rw [hsl] at hs
    have h' : some (0, (rowPtr (.fixed 3)).ty, 8, 48, 2, 0) = some (u, t', 8, sf, 2, 0) := by rw [← hs]; rfl
    cases h'
    exact absurd (hsh.1 2 3 actN_bound rfl) (by decide)
  · cases hw; exact absurd hl.1 (by decide)

theorem va_arg_vla_ovf_ok :
    Red XN (argR (rowPtr (.variable "n")) ap) (apAt 48 0 (mRow (.fixed 2) 48)) (.val (.ptr sPtr) [])
      (afterOvf (apAt 48 0 (mRow (.fixed 2) 48)) 8) :=
  .vaArgOvf (w := 1) (o' := 0) rfl rfl (get_ap 48 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (.blk rfl) rfl (fun h => by cases h) rfl
    (loadPtr_of sPtr rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide))
    (.inl ⟨rfl, .inl (Linked.compatTy_none rfl)⟩) rfl (by writable_bytes) rfl
    (fun u t g f bo oo h => by
      have h' : some (0, (rowPtr (.fixed 2)).ty, 48, 48, 2, 0) = some (u, t, g, f, bo, oo) := by rw [← h]; rfl
      cases h'
      exact ⟨fun x y hx hy => by
        rw [(actN_bound : lenVal XN.act _ (.variable "n") = some 2)] at hx; cases hx; cases hy; rfl, trivial⟩) (.inBlock rfl (by decide))

theorem va_arg_vla_ovf_mismatch_no_step (r' : RExpr) (m' : Mem) :
    ¬ Red XN (argR (rowPtr (.variable "n")) ap) (apAt 48 0 (mRow (.fixed 3) 48)) r' m' := by
  intro h
  obtain ⟨w, c, bq, oq, m₂, v, u, t', sf, hw, hc, hl | hl, hs, hsh⟩ :=
    va_arg_reads_slot_shape (A := actN) 48 0 (ap_inv) not_env ovf_al h
  · cases hw; exact absurd hl.1 (by decide)
  · cases hw
    obtain ⟨rfl, rfl, hsl, -⟩ := load_at rfl hl.2
    rw [hsl] at hs
    have h' : some (0, (rowPtr (.fixed 3)).ty, 48, 48, 2, 0) = some (u, t', 48, sf, 2, 0) := by rw [← hs]; rfl
    cases h'
    exact absurd (hsh.1 2 3 actN_bound rfl) (by decide)

/-! ### `va_arg` of a `double` (the SSE class)

`f(1, 5, 2.5)` for `int f(int n, ...)`: the `int` 5 in the second
general-purpose register (offset 8 of the register save area), the
`double` 2.5 in the first vector register (offset 48). -/

/-- `double`. -/
def dTy : QualType := .mk (.float .double) {} none

/-- The bits of 2.5 (binary64), and its bytes. -/
def b25 : BitVec 64 := 0x4004000000000000
def l25 : List (BitVec 8) := [0, 0, 0, 0, 0, 0, 4, 64]

theorem l25_val : fltOfBytes .f64 l25 = .f64 b25 := by decide

def argsD : List VaArg := [arg intTy 5, ⟨0, dTy.ty, .f64 b25⟩]

/-- The `double` takes the first vector register, apart from the `int`'s
general-purpose one. -/
theorem argsD_layout : places 8 argsD = some ([.reg 8, .reg 48], 0) := by decide

/-- The memory once the call has installed `argsD`. -/
def mD : Mem := base.vaInstall 1 2 (match vaLayout T 8 48 0 argsD with | some (l, _) => l | none => [])

/-- **The `double`'s slot records the cursor at which it is next**:
`gp_offset` 16 (past the `int`), `fp_offset` 48; its bytes are the
value's, the vector register's upper half indeterminate. -/
theorem mD_slots : mD.vaSlots 1 48 = some (0, dTy.ty, 16, 48, 2, 0) ∧ mD.vaSlots 1 8 = some (0, intTy.ty, 8, 48, 2, 0) ∧
    bytesAt mD 1 48 16 = l25.map .int ++ List.replicate 8 .undef :=
  ⟨rfl, rfl, by decide⟩

/-- `ap` at block 0 holding `gp_offset` `gp`, `fp_offset` `fp`, and the
areas' pointers. -/
def apF (gp fp o : Nat) (m : Mem) : Mem :=
  m.setAt 0 0 ((bytesOfInt 4 gp).map .int ++ (bytesOfInt 4 fp).map .int ++ ptrFrags (.blk 2 o .whole) ++ ptrFrags (.blk 1 0 .whole))

/-- A `double` load. -/
theorem loadF_of {M : Mem} {b : BlockId} {blk : Block} {off : Nat} (l : List (BitVec 8))
    (hb : M.blocks b = some blk) (hk : blk.alive = true ∧ blk.isObject = true) (hs : off + 8 ≤ blk.size)
    (hal : 8 ∣ blk.align) (ho : 8 ∣ off) (hl : bytesAt M b off 8 = l.map .int) :
    M.Load (.flt .f64) 8 (.blk b off .whole) b off M (fltOfBytes .f64 l) := by
  refine .mk (resolve_of hb hk hs hal ho) hb ?_
  rw [getBytes_at hb]
  change Mem.Decode _ _ (bytesAt M b off 8) _ _
  rw [hl]
  exact .flt (noFrags _ _ (by simp [isFrag])) (intBytes_ints _ _)

/-- **`va_arg(ap, double)` reads the `double` from the vector registers'
part of the register save area, at `fp_offset`, and advances
`fp_offset` by 16** (`Red.vaArgSse`), here after the `int` was read. -/
theorem va_arg_double_reg :
    Red X (argR dTy ap) (apF 16 48 0 mD) (.val (fltOfBytes .f64 l25) [])
      ((apF 16 48 0 mD).setAt 0 4 ((bytesOfInt 4 64).map .int)) :=
  .vaArgSse (fo := 48) rfl rfl
    (getFp_of (bytesOfInt 4 48) 48 (.blk 2 0 .whole) (.blk 1 0 .whole) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))
    (by decide) (ptrAdd_of 48 rfl ⟨rfl, rfl⟩ (by decide))
    (loadF_of l25 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide))
    (.inl ⟨.blk rfl, rfl, .inl (Linked.compatTy_none rfl)⟩) rfl (by writable_bytes) rfl

/-- **The banks are read in their own orders** (a refinement,
docs/C-SEMANTICS.md, *Variadic functions*): `va_arg(ap, double)` before
the `int` is read reads the `double` too, its slot matched on
`fp_offset` and `overflow_arg_area` only. -/
theorem va_arg_double_skips_int :
    Red X (argR dTy ap) (apF 8 48 0 mD) (.val (fltOfBytes .f64 l25) [])
      ((apF 8 48 0 mD).setAt 0 4 ((bytesOfInt 4 64).map .int)) :=
  .vaArgSse (fo := 48) rfl rfl
    (getFp_of (bytesOfInt 4 48) 48 (.blk 2 0 .whole) (.blk 1 0 .whole) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))
    (by decide) (ptrAdd_of 48 rfl ⟨rfl, rfl⟩ (by decide))
    (loadF_of l25 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide))
    (.inl ⟨.blk rfl, rfl, .inl (Linked.compatTy_none rfl)⟩) rfl (by writable_bytes) rfl

/-- A `double` past the eight vector registers: the named parameters
took them all, so it is at the start of the overflow area. -/
def mDO : Mem := base.vaInstall 1 2 (match vaLayout T 8 176 0 [⟨0, dTy.ty, .f64 b25⟩] with | some (l, _) => l | none => [])

theorem mDO_slot : mDO.vaSlots 2 0 = some (0, dTy.ty, 8, 176, 2, 0) := rfl

/-- **With `fp_offset` 176, `va_arg(ap, double)` reads the overflow
area** and moves `overflow_arg_area` past 8 bytes (`Red.vaArgSseOvf`). -/
theorem va_arg_double_ovf :
    Red X (argR dTy ap) (apF 8 176 0 mDO) (.val (fltOfBytes .f64 l25) []) (afterOvf (apF 8 176 0 mDO) 8) :=
  .vaArgSseOvf (fo := 176) rfl rfl
    (getFp_of (bytesOfInt 4 176) 176 (.blk 2 0 .whole) (.blk 1 0 .whole) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))
    (by decide) (.blk rfl)
    (loadF_of l25 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide))
    (.inl ⟨rfl, .inl (Linked.compatTy_none rfl)⟩) rfl (by writable_bytes) rfl (.inBlock rfl (by decide))

/-- The bits of 1.5 (binary64), and its bytes. -/
def b15 : BitVec 64 := 0x3FF8000000000000
def l15 : List (BitVec 8) := [0, 0, 0, 0, 0, 0, 248, 63]

theorem l15_val : fltOfBytes .f64 l15 = .f64 b15 := by decide

/-- `f(1, 1.0, ..., 7.0, 2.5, 1.5)` for `int f(int n, double, ..., double,
...)` with seven named `double`s: `gp_offset` 8 past `n`, the first
variadic `double` in the last vector register (offset 160), the second
at the start of the overflow area. -/
def mD7 : Mem :=
  base.vaInstall 1 2 (match vaLayout T 8 160 0 [⟨0, dTy.ty, .f64 b25⟩, ⟨0, dTy.ty, .f64 b15⟩] with
    | some (l, _) => l | none => [])

theorem mD7_slots : mD7.vaSlots 1 160 = some (0, dTy.ty, 8, 160, 2, 0) ∧
    mD7.vaSlots 2 0 = some (0, dTy.ty, 8, 176, 2, 0) := ⟨rfl, rfl⟩

/-- The list once the last vector register was read. -/
def mD7a : Mem := (apF 8 160 0 mD7).setAt 0 4 ((bytesOfInt 4 176).map .int)

/-- **The last vector register is read from the register save area**
(`fp_offset` 160, `160 + 16 ≤ 176`): 2.5, and `fp_offset` becomes 176;
**from there the next `double` is read from the overflow area**
(`Red.vaArgSseOvf`): 1.5. -/
theorem va_arg_double_last_reg :
    Red X (argR dTy ap) (apF 8 160 0 mD7) (.val (fltOfBytes .f64 l25) []) mD7a ∧
    Red X (argR dTy ap) mD7a (.val (fltOfBytes .f64 l15) []) (afterOvf mD7a 8) :=
  ⟨.vaArgSse (fo := 160) rfl rfl
    (getFp_of (bytesOfInt 4 160) 160 (.blk 2 0 .whole) (.blk 1 0 .whole) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))
    (by decide) (ptrAdd_of 160 rfl ⟨rfl, rfl⟩ (by decide))
    (loadF_of l25 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide))
    (.inl ⟨.blk rfl, rfl, .inl (Linked.compatTy_none rfl)⟩) rfl (by writable_bytes) rfl,
   .vaArgSseOvf (fo := 176) rfl rfl
    (getFp_of (bytesOfInt 4 176) 176 (.blk 2 0 .whole) (.blk 1 0 .whole) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))
    (by decide) (.blk rfl)
    (loadF_of l15 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide))
    (.inl ⟨rfl, .inl (Linked.compatTy_none rfl)⟩) rfl (by writable_bytes) rfl (.inBlock rfl (by decide))⟩

/-- **An INTEGER read ignores `fp_offset`** (row c17-165): after the
`double` of `mD` was read (`fp_offset` 64), `va_arg(ap, int)` still
reads the `int` 5, whose slot recorded `fp_offset` 48. -/
theorem va_arg_int_after_double :
    Red X (argR intTy ap) (apF 8 64 0 mD) (.val (.int 5) []) (afterReg (apF 8 64 0 mD) 16) :=
  .vaArgReg (w := 1) rfl rfl
    (get_of (bytesOfInt 4 8) 8 (.blk 2 0 .whole) (.blk 1 0 .whole) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)) (by decide)
    (ptrAdd_of 8 rfl ⟨rfl, rfl⟩ (by decide))
    (load_of [5, 0, 0, 0] 5 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide))
    (.inl ⟨.blk rfl, rfl, .inl (Linked.compatTy_none rfl)⟩) rfl (by writable_bytes) rfl (by va_shape)

/-- `ap` in `apF gp fp o m` reads `fp`, `o` and the register save area. -/
theorem apF_inv {gp fp o : Nat} {m : Mem} (hl : bytesAt (apF gp fp o m) 0 4 4 = (bytesOfInt 4 fp).map .int)
    (hf : (intOfBytes false (bytesOfInt 4 fp)).toNat = fp) (ho : bytesAt (apF gp fp o m) 0 8 8 = ptrFrags (.blk 2 o .whole))
    (hr : bytesAt (apF gp fp o m) 0 16 8 = ptrFrags (.blk 1 0 .whole)) {b off m₁ f ovf reg}
    (h : VaListGetFp (apF gp fp o m) ap b off m₁ f ovf reg) :
    b = 0 ∧ off = 0 ∧ m₁ = apF gp fp o m ∧ f = fp ∧ ovf = .blk 2 o .whole ∧ reg = .blk 1 0 .whole :=
  getFp_inv hl hf ho hr h

/-- **What an SSE `va_arg` reads**, from a list at block 0 holding
`fp_offset` `fp` over areas of the units (1, 2): the slot at `fp` of the
register save area, or the overflow area's at `o`, whose record must
have `fp_offset` `fp` and `overflow_arg_area` at `o`, and the type check. -/
theorem va_arg_sse_reads_slot {M : Mem} {t : QualType} {r' : RExpr} {m' : Mem} (fp o : Nat)
    (hget : ∀ {b off m₁ f ovf reg}, VaListGetFp M ap b off m₁ f ovf reg →
      b = 0 ∧ off = 0 ∧ m₁ = M ∧ f = fp ∧ ovf = .blk 2 o .whole ∧ reg = .blk 1 0 .whole)
    (hown : ¬ VaEnvArea M 1 ∧ ¬ VaEnvArea M 2)
    (h : Red X (argR t ap) M r' m') (hnw : vaWords T (vaTy (X.L.enums X.act.unit) t.ty) = none := by decide) :
    ∃ c bq oq m₂ v u t' sg, chunkOf T #[] t.ty = some c ∧
      ((fp + 16 ≤ vaFpEnd ∧ M.Load c 8 (.blk 1 fp .whole) bq oq m₂ v) ∨
        (vaFpEnd < fp + 16 ∧ M.Load c 8 (.blk 2 o .whole) bq oq m₂ v)) ∧
      m₂.vaSlots bq oq = some (u, t', sg, fp, 2, o) ∧ VaArgOK L u t' 0 t.ty v := by
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | vaArgReg hw => exact absurd (hnw.symm.trans hw) (by simp)
  | vaArgOvf hw => exact absurd (hnw.symm.trans hw) (by simp)
  | vaArgSse hk hc hg hle hpa hl hs =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hget hg
    cases hpa
    rw [commitAdd_blk] at hl
    rcases hs with ⟨hn, hs, hok⟩ | he
    · obtain ⟨rfl, rfl⟩ := cursor_blk hn
      exact ⟨_, _, _, _, _, _, _, _, hc, .inl ⟨hle, by simpa using hl⟩, hs, hok⟩
    · simp at hl
      obtain ⟨rfl, -⟩ := load_at rfl hl
      exact absurd he hown.1
  | vaArgSseOvf hk hc hg hlt hn hl hs =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hget hg
    obtain ⟨rfl, rfl⟩ := cursor_blk hn
    rcases hs with ⟨hs, hok⟩ | he
    · exact ⟨_, _, _, _, _, _, _, _, hc, .inr ⟨hlt, hl⟩, hs, hok⟩
    · obtain ⟨rfl, -⟩ := load_at rfl hl
      exact absurd he hown.2

/-- **The register slots' check still asks the shared overflow cursor**
(docs/C-SEMANTICS.md, row c17-165): with `overflow_arg_area` moved to 8,
as an INTEGER read from the overflow area would move it, the `double`
in the first vector register, recorded at overflow offset 0, has no
step. -/
theorem va_arg_double_ovf_moved_no_step (r' : RExpr) (m' : Mem) : ¬ Red X (argR dTy ap) (apF 16 48 8 mD) r' m' := by
  intro h
  obtain ⟨c, bq, oq, m₂, v, u, t', sg, hc, hl | hl, hs, hok⟩ :=
    va_arg_sse_reads_slot 48 8 (apF_get) not_env h
  · obtain ⟨rfl, rfl, hsl, -⟩ := load_at rfl hl.2
    rw [hsl] at hs
    cases hs
  · exact absurd hl.1 (by decide)

/-- `f(1, ..., 6, 2.5, 7, 1.5)` with six named `long`s: 2.5 in the first
vector register, the `int` 7 at the start of the overflow area, 1.5 in
the second vector register (docs/C-SEMANTICS.md, row c17-165). -/
def mI : Mem :=
  base.vaInstall 1 2 (match vaLayout T 48 48 0 [⟨0, dTy.ty, .f64 b25⟩, arg intTy 7, ⟨0, dTy.ty, .f64 b15⟩] with
    | some (l, _) => l | none => [])

theorem mI_slots : mI.vaSlots 1 48 = some (0, dTy.ty, 48, 48, 2, 0) ∧
    mI.vaSlots 2 0 = some (0, intTy.ty, 48, 64, 2, 0) ∧ mI.vaSlots 1 64 = some (0, dTy.ty, 48, 64, 2, 8) :=
  ⟨rfl, rfl, rfl⟩

/-- **Reading the stack `int` first moves the shared cursor past it, and
the first `double` then has no step**: `va_arg(ap, int)` reads 7 from
the overflow area; from the list it leaves, `va_arg(ap, double)` selects
the first vector register, whose record has `overflow_arg_area` at 0,
not 8. (GCC's expansion reads both.) -/
theorem va_arg_int_then_double_no_step (r' : RExpr) (m' : Mem) :
    Red X (argR intTy ap) (apF 48 48 0 mI) (.val (.int 7) []) (afterOvf (apF 48 48 0 mI) 8) ∧
    ¬ Red X (argR dTy ap) (afterOvf (apF 48 48 0 mI) 8) r' m' := by
  refine ⟨.vaArgOvf (w := 1) rfl rfl
    (get_of (bytesOfInt 4 48) 48 (.blk 2 0 .whole) (.blk 1 0 .whole) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)) (by decide) (.blk rfl) rfl (fun h => by cases h) rfl
    (load_of [7, 0, 0, 0] 7 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide))
    (.inl ⟨rfl, .inl (Linked.compatTy_none rfl)⟩) rfl (by writable_bytes) rfl (by va_shape) (.inBlock rfl (by decide)), fun h => ?_⟩
  obtain ⟨c, bq, oq, m₂, v, u, t', sg, hc, hl | hl, hs, hok⟩ :=
    va_arg_sse_reads_slot 48 8 (fun h => getFp_inv (l := bytesOfInt 4 48) (by decide) (by decide) (by decide) (by decide) h) not_env h
  · obtain ⟨rfl, rfl, hsl, -⟩ := load_at rfl hl.2
    rw [hsl] at hs
    cases hs
  · exact absurd hl.1 (by decide)

/-- `mD` with the bytes of 2.5 in the second vector register too, which
no argument took: a slot with loadable bytes and no record. -/
def mDX : Mem := mD.setAt 1 64 (l25.map .int)

/-- **A vector register no argument took has no step**, though its bytes
load: `va_arg(ap, double)` past the last `double` (C11 7.16.1.1p2). -/
theorem va_arg_double_past_last_no_step (r' : RExpr) (m' : Mem) : ¬ Red X (argR dTy ap) (apF 16 64 0 mDX) r' m' := by
  intro h
  obtain ⟨c, bq, oq, m₂, v, u, t', sg, hc, hl | hl, hs, hok⟩ :=
    va_arg_sse_reads_slot 64 0 (apF_get) not_env h
  · obtain ⟨rfl, rfl, hsl, -⟩ := load_at rfl hl.2
    rw [hsl] at hs
    cases hs
  · exact absurd hl.1 (by decide)

/-- `float`. -/
def fTy : QualType := .mk (.float .float) {} none

theorem not_ok_double_float (v : Val) : ¬ VaArgOK L 0 dTy.ty 0 fTy.ty v := by
  rintro (hc | ⟨k, k', x, hk, -⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩)
  · exact not_compat (fun _ => rfl) hc
  · rcases hk with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> cases h₁
  · cases h₁
  · cases h₁

/-- **`va_arg(ap, float)` of a `double` argument is undefined** (the
`float` arrived promoted, C11 6.5.2.2p7, 7.16.1.1p2), from the vector
registers and from the overflow area, though the 4 bytes load: the type
check fails. -/
theorem va_arg_float_of_double_no_step (r' : RExpr) (m' : Mem) :
    ¬ Red X (argR fTy ap) (apF 16 48 0 mD) r' m' ∧ ¬ Red X (argR fTy ap) (apF 8 176 0 mDO) r' m' := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨c, bq, oq, m₂, v, u, t', sg, hc, hl | hl, hs, hok⟩ :=
      va_arg_sse_reads_slot 48 0 (apF_get) not_env h
    · obtain ⟨rfl, rfl, hsl, -⟩ := load_at rfl hl.2
      rw [hsl] at hs
      cases hs
      exact not_ok_double_float v hok
    · exact absurd hl.1 (by decide)
  · obtain ⟨c, bq, oq, m₂, v, u, t', sg, hc, hl | hl, hs, hok⟩ :=
      va_arg_sse_reads_slot 176 0 (apF_get) not_env h
    · exact absurd hl.1 (by decide)
    · obtain ⟨rfl, rfl, hsl, -⟩ := load_at rfl hl.2
      rw [hsl] at hs
      cases hs
      exact not_ok_double_float v hok

/-- `ap` at `fp_offset` 48 over a register save area (1) of the
environment's holding 2.5 at 48 and no slot record. -/
def mEnvD : Mem :=
  ((apF 8 48 0 base).update 1 { blkOf .unknown 176 16 128 with owner := .envHeap }).setAt 1 48 (l25.map .int)

/-- **An SSE read of an area of the environment's** takes the
`VaEnvArea` arm (c17-55): 2.5. -/
theorem va_arg_double_env_area :
    Red X (argR dTy ap) mEnvD (.val (fltOfBytes .f64 l25) []) (mEnvD.setAt 0 4 ((bytesOfInt 4 64).map .int)) :=
  .vaArgSse (fo := 48) (u := 0) (t := dTy.ty) (sg := 0) (bo := 0) (oo := 0) rfl rfl
    (getFp_of (bytesOfInt 4 48) 48 (.blk 2 0 .whole) (.blk 1 0 .whole) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))
    (by decide) (ptrAdd_of 48 rfl ⟨rfl, rfl⟩ (by decide))
    (loadF_of l25 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide))
    (.inr ⟨_, rfl, by decide⟩) rfl (by writable_bytes) rfl

/-- `ap` at `fp_offset` 176 over an overflow area (2) of the
environment's holding 2.5 at its start, with `reg_save_area` never
written. -/
def mEnvStkD : Mem :=
  ((base.update 2 { blkOf .unknown 32 16 512 with owner := .envHeap }).setAt 2 0 (l25.map .int)).setAt 0 0
    ((bytesOfInt 4 48).map .int ++ (bytesOfInt 4 176).map .int ++ ptrFrags (.blk 2 0 .whole))

/-- **An SSE read from an environment's overflow area needs no
`reg_save_area`**: 2.5. -/
theorem va_arg_double_env_no_reg :
    Red X (argR dTy ap) mEnvStkD (.val (fltOfBytes .f64 l25) []) (afterOvf mEnvStkD 8) :=
  .vaArgSseOvf (fo := 176) (u := 0) (t := dTy.ty) (sg := 0) rfl rfl
    (getFp_fields (bytesOfInt 4 176) 176 (.blk 2 0 .whole) (.addr 0) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (field_of (by decide))
      (by
        rw [show bytesAt mEnvStkD 0 16 8 = List.replicate 8 .undef by decide]
        exact field_undef))
    (by decide) (.blk rfl)
    (loadF_of l25 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide))
    (.inr ⟨_, rfl, by decide⟩) rfl (by writable_bytes) rfl (.inBlock rfl (by decide))

/-- `mEnvD` with `overflow_arg_area` never written. -/
def mEnvDNoOvf : Mem := mEnvD.setAt 0 8 (List.replicate 8 .undef)

/-- **An SSE register read from an area of the environment's does not
need `overflow_arg_area` to name an area or match a slot's cursor**
(the field is still decoded, `VaListGetFp`, and reads as the null
address): 2.5. -/
theorem va_arg_double_env_no_cursor :
    Red X (argR dTy ap) mEnvDNoOvf (.val (fltOfBytes .f64 l25) []) (mEnvDNoOvf.setAt 0 4 ((bytesOfInt 4 64).map .int)) :=
  .vaArgSse (fo := 48) (u := 0) (t := dTy.ty) (sg := 0) (bo := 0) (oo := 0) rfl rfl
    (getFp_fields (bytesOfInt 4 48) 48 (.addr 0) (.blk 1 0 .whole) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by rw [show bytesAt mEnvDNoOvf 0 8 8 = List.replicate 8 .undef by decide]; exact field_undef)
      (field_of (by decide)))
    (by decide) (ptrAdd_of 48 rfl ⟨rfl, rfl⟩ (by decide))
    (loadF_of l25 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide))
    (.inr ⟨_, rfl, by decide⟩) rfl (by writable_bytes) rfl

/-- A `float` load. -/
theorem loadF32_of {M : Mem} {b : BlockId} {blk : Block} {off : Nat} (l : List (BitVec 8))
    (hb : M.blocks b = some blk) (hk : blk.alive = true ∧ blk.isObject = true) (hs : off + 4 ≤ blk.size)
    (hal : 8 ∣ blk.align) (ho : 8 ∣ off) (hl : bytesAt M b off 4 = l.map .int) :
    M.Load (.flt .f32) 8 (.blk b off .whole) b off M (fltOfBytes .f32 l) := by
  refine .mk (resolve_of hb hk hs hal ho) hb ?_
  rw [getBytes_at hb]
  change Mem.Decode _ _ (bytesAt M b off 4) _ _
  rw [hl]
  exact .flt (noFrags _ _ (by simp [isFrag])) (intBytes_ints _ _)

/-- The bytes of `2.5f` (binary32 `0x40200000`). -/
def l25f : List (BitVec 8) := [0, 0, 32, 64]

/-- `ap` at `fp_offset` 48 over a register save area of the
environment's holding only the 4 bytes of `2.5f` at 48. -/
def mEnvF : Mem :=
  ((apF 8 48 0 base).update 1 { blkOf .unknown 176 16 128 with owner := .envHeap }).setAt 1 48 (l25f.map .int)

/-- **`va_arg(ap, float)` of an area of the environment's is a 4-byte
read** (c17-55; GCC's expansion traps instead): `2.5f`, and `fp_offset`
goes up by 16. -/
theorem va_arg_float_env_area :
    Red X (argR fTy ap) mEnvF (.val (fltOfBytes .f32 l25f) []) (mEnvF.setAt 0 4 ((bytesOfInt 4 64).map .int)) :=
  .vaArgSse (fo := 48) (u := 0) (t := dTy.ty) (sg := 0) (bo := 0) (oo := 0) rfl rfl
    (getFp_of (bytesOfInt 4 48) 48 (.blk 2 0 .whole) (.blk 1 0 .whole) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))
    (by decide) (ptrAdd_of 48 rfl ⟨rfl, rfl⟩ (by decide))
    (loadF32_of l25f rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide))
    (.inr ⟨_, rfl, by decide⟩) rfl (by writable_bytes) rfl

/-- `mEnvD` and `mEnvStkD` with `gp_offset` never written, as an
environment's list that only `double` arguments follow may leave it. -/
def mEnvDNoGp : Mem := mEnvD.setAt 0 0 (List.replicate 4 .undef)
def mEnvStkDNoGp : Mem := mEnvStkD.setAt 0 0 (List.replicate 4 .undef)

/-- **An SSE read does not need `gp_offset`** (`VaListGetFp`): from the
register save area and from the overflow area of an environment's list
whose `gp_offset` is indeterminate, `va_arg(ap, double)` reads 2.5. -/
theorem va_arg_double_no_gp :
    Red X (argR dTy ap) mEnvDNoGp (.val (fltOfBytes .f64 l25) []) (mEnvDNoGp.setAt 0 4 ((bytesOfInt 4 64).map .int)) ∧
    Red X (argR dTy ap) mEnvStkDNoGp (.val (fltOfBytes .f64 l25) []) (afterOvf mEnvStkDNoGp 8) :=
  ⟨.vaArgSse (fo := 48) (u := 0) (t := dTy.ty) (sg := 0) (bo := 0) (oo := 0) rfl rfl
    (getFp_of (bytesOfInt 4 48) 48 (.blk 2 0 .whole) (.blk 1 0 .whole) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))
    (by decide) (ptrAdd_of 48 rfl ⟨rfl, rfl⟩ (by decide))
    (loadF_of l25 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide))
    (.inr ⟨_, rfl, by decide⟩) rfl (by writable_bytes) rfl,
   .vaArgSseOvf (fo := 176) (u := 0) (t := dTy.ty) (sg := 0) rfl rfl
    (getFp_fields (bytesOfInt 4 176) 176 (.blk 2 0 .whole) (.addr 0) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (field_of (by decide))
      (by
        rw [show bytesAt mEnvStkDNoGp 0 16 8 = List.replicate 8 .undef by decide]
        exact field_undef))
    (by decide) (.blk rfl)
    (loadF_of l25 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide))
    (.inr ⟨_, rfl, by decide⟩) rfl (by writable_bytes) rfl (.inBlock rfl (by decide))⟩

/-- `f(1.0, ..., 8.0, 7, 2.5)` with eight named `double`s: the `int` 7 in
the first general-purpose register, 2.5 at the start of the overflow
area, its slot recorded at `gp_offset` 8. -/
def mOG : Mem :=
  base.vaInstall 1 2 (match vaLayout T 0 176 0 [arg intTy 7, ⟨0, dTy.ty, .f64 b25⟩] with
    | some (l, _) => l | none => [])

theorem mOG_slot : mOG.vaSlots 2 0 = some (0, dTy.ty, 8, 176, 2, 0) := rfl

/-- **An SSE read from the overflow area ignores `gp_offset`** (row
c17-165): with the `int` unread (`gp_offset` 0), `va_arg(ap, double)`
reads 2.5, whose record has `gp_offset` 8. -/
theorem va_arg_double_ovf_skips_int :
    Red X (argR dTy ap) (apF 0 176 0 mOG) (.val (fltOfBytes .f64 l25) []) (afterOvf (apF 0 176 0 mOG) 8) :=
  .vaArgSseOvf (fo := 176) rfl rfl
    (getFp_of (bytesOfInt 4 176) 176 (.blk 2 0 .whole) (.blk 1 0 .whole) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (by decide) (.blk rfl)
    (loadF_of l25 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide))
    (.inl ⟨rfl, .inl (Linked.compatTy_none rfl)⟩) rfl (by writable_bytes) rfl (.inBlock rfl (by decide))

/-- A list at `fp_offset` 168, written by hand, over a register save area
(1) holding 2.5 at 168 and an overflow area (2) holding 1.5, both the
environment's. -/
def mCut : Mem :=
  ((((apF 8 168 0 base).update 1 { blkOf .unknown 176 16 128 with owner := .envHeap }).update 2
    { blkOf .unknown 32 16 512 with owner := .envHeap }).setAt 1 168 (l25.map .int)).setAt 2 0 (l15.map .int)

/-- **At `fp_offset` 168 the read is from the overflow area**, the
psABI's cutoff (`168 + 16 > 176`; GCC's `fp_offset > 175` would read the
register save area): 1.5. -/
theorem va_arg_double_cutoff :
    Red X (argR dTy ap) mCut (.val (fltOfBytes .f64 l15) []) (afterOvf mCut 8) :=
  .vaArgSseOvf (fo := 168) (u := 0) (t := dTy.ty) (sg := 0) rfl rfl
    (getFp_of (bytesOfInt 4 168) 168 (.blk 2 0 .whole) (.blk 1 0 .whole) rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (by decide) (.blk rfl)
    (loadF_of l15 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide))
    (.inr ⟨_, rfl, by decide⟩) rfl (by writable_bytes) rfl (.inBlock rfl (by decide))

/-- Both banks used up, and the `long` 7 at the start of the overflow
area. -/
def mOL : Mem :=
  base.vaInstall 1 2 (match vaLayout T 48 176 0 [arg longTy 7] with | some (l, _) => l | none => [])

theorem mOL_slot : mOL.vaSlots 2 0 = some (0, longTy.ty, 48, 176, 2, 0) := rfl

theorem not_ok_long_double (v : Val) : ¬ VaArgOK L 0 longTy.ty 0 dTy.ty v := by
  rintro (hc | ⟨k, k', x, hk, -⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩)
  · exact not_compat (fun _ => rfl) hc
  · rcases hk with ⟨-, h₂⟩ | ⟨-, h₂⟩ <;> cases h₂
  · cases h₁
  · cases h₁

/-- **`va_arg(ap, double)` of an INTEGER argument in the overflow area is
undefined** (C11 7.16.1.1p2): the slot's 8 bytes load as a `double`, but
the type check against the recorded `long` fails. -/
theorem va_arg_double_of_long_ovf_no_step (r' : RExpr) (m' : Mem) :
    ¬ Red X (argR dTy ap) (apF 48 176 0 mOL) r' m' := by
  intro h
  obtain ⟨c, bq, oq, m₂, v, u, t', sg, hc, hl | hl, hs, hok⟩ :=
    va_arg_sse_reads_slot 176 0 (apF_get) not_env h
  · exact absurd hl.1 (by decide)
  · obtain ⟨rfl, rfl, hsl, -⟩ := load_at rfl hl.2
    rw [hsl] at hs
    cases hs
    exact not_ok_long_double v hok

/-! ### The environment reads the overflow area (varargs-defs, PR 1a)

The compiled code keeps a variadic activation's overflow area `O` where
the psABI puts the stack arguments: in the caller's frame, at the
caller's stack pointer of the call (docs/C-SEMANTICS.md, *Variadic
functions*; the flat bridge's `TA(O)`). The C semantics judges the
environment's accesses by sharing alone (`Mem.SharedAt`, `Mem.ReadOK`),
never by whose frame a block is in, so passing `ap` to `vsprintf` lets
the library read the stack arguments as the psABI says. -/

/-- `mVa` once `ap` has been passed to an external function: the call's
sharing closure has shared `ap`, both areas and the string `s` that a
register slot points to (`va_list_shares_areas`), here all four
blocks. -/
def mVaShared : Mem :=
  { mVa with blocks := fun b => (mVa.blocks b).map fun blk => { blk with shared := true } }

theorem mVaShared_closed : Mem.ExposeClosure [] mVaShared mVaShared :=
  .done fun b blk _ hb => by
    simp only [mVaShared, Option.map_eq_some_iff] at hb
    obtain ⟨_, _, rfl⟩ := hb
    rfl

/-- **The environment's read of a stack argument of a variadic call is
permitted, and is no contract violation**: during the pending call of
`vsprintf` that `ap` was passed to (`Frame.pending`), the library reads
the first byte of the overflow area `O` (block 2, at 512), the `int` 11
the caller passed on the stack (`install_bytes`), and gets 11
(`Mem.EnvOps`). Neither memory arm of `EnvViolation` applies (no
`EnvBadOps`), and with no contract (`EnvSpec.any`) neither does any
other: the event is not an environment violation, wherever the compiled
code keeps `O`. -/
theorem env_reads_overflow_area (log : List Event) (args : List AbiVal) (ret : QualType) (e : RExpr)
    (c : ExprCont) (k : Cont) (a : Act) (stk : List Frame) :
    Mem.EnvOps (EnvSpec.any.area log) mVaShared [.read 512 11] mVaShared ∧
      ¬ EnvViolation L EnvSpec.any log (.pending "vsprintf" args [] ret e c k a :: stk) mVaShared
        (.envStep [.read 512 11]) := by
  have hsh : Mem.SharedAt mVaShared 512 2 _ 512 := ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by decide⟩
  have hok : Mem.ReadOK mVaShared 512 11 mVaShared :=
    ⟨2, _, 512, mVaShared, hsh, noFrags _ _ (by decide), .inl (by decide), mVaShared_closed⟩
  have hops : ∀ A, Mem.EnvOps A mVaShared [.read 512 11] mVaShared := fun _ => .read hok .nil
  refine ⟨hops _, ?_⟩
  rintro (hb | ⟨m₁, -, hnp | hc⟩)
  · cases hb with
    | readBad h => exact h _ _ _ hsh
    | read _ h => cases h
  · exact hnp _ _ _ _ _ _ _ _ _ rfl
  · exact hc trivial

/-! ### Any decoding of `overflow_arg_area` serves the register rule's checks (#1491) -/

/-- An environment's `va_list` (block 0) as integer bytes but for
`reg_save_area`: `gp_offset` 0, `fp_offset` 48, `overflow_arg_area` the
address `0x1010`, and `reg_save_area` the register save area (block 1). -/
def envListBytes : List AByte :=
  (bytesOfInt 4 0).map .int ++ (bytesOfInt 4 48).map .int ++ (bytesOfInt 8 0x1010).map .int ++
    ptrFrags (.blk 1 0 .whole)

/-- Integer bytes (as `VaArgBadHarmless.IntBytes`; repeated here so that
these tests import the definitions only). -/
def IntBytes (bs : List AByte) : Prop := ∀ x ∈ bs, ∃ y, x = AByte.int y

theorem wholePtr_int {bs : List AByte} (h : IntBytes bs) : Mem.wholePtr bs = none := by
  cases bs with
  | nil => rfl
  | cons x xs => obtain ⟨y, rfl⟩ := h x List.mem_cons_self; rfl

theorem revealFrags_int {a a' : Mem} {bs : List AByte} (h : IntBytes bs) (hr : Mem.RevealFrags a bs a') :
    a' = a := by
  induction hr with
  | nil => rfl
  | fragLive => exact absurd (h _ List.mem_cons_self) (by rintro ⟨_, h⟩; cases h)
  | fragDead => exact absurd (h _ List.mem_cons_self) (by rintro ⟨_, h⟩; cases h)
  | other _ _ ih => exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem revealFrags_int_mk {a : Mem} : ∀ {bs : List AByte}, IntBytes bs → Mem.RevealFrags a bs a
  | [], _ => .nil
  | x :: xs, h => by
    obtain ⟨y, rfl⟩ := h x List.mem_cons_self
    exact .other (fun p i e => by cases e) (revealFrags_int_mk fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- The address integer bytes spell (`Decode.ptrInts`). -/
def bytesAddr (ints : List (BitVec 8)) : BitVec 64 := BitVec.ofNat 64 (natOfBytes ints)

/-- A pointer member of integer bytes: a conversion of their address
(`IntToPtr`), or, with none, the null address. -/
theorem vaPtrField_int {a a' : Mem} {bs : List AByte} {r : Ptr} {ints : List (BitVec 8)} (h : IntBytes bs)
    (hi : ∀ M : Mem, M.intBytes bs = some ints) (hf : VaPtrField a bs a' r) :
    (a' = a.bumpAmb ∧ Mem.IntToPtr a (bytesAddr ints) r) ∨
      (a' = a ∧ r = .addr 0 ∧ ∀ q, ¬ Mem.IntToPtr a (bytesAddr ints) q) := by
  cases hf with
  | dec hd =>
    cases hd with
    | ptrWhole hw => rw [wholePtr_int h] at hw; cases hw
    | ptrInts _ hr hi' hp =>
      obtain rfl := revealFrags_int h hr
      rw [hi] at hi'; cases hi'
      exact .inl ⟨rfl, hp⟩
  | none hn =>
    exact .inr ⟨rfl, rfl, fun q hq => hn _ _ (.ptrInts (wholePtr_int h) (revealFrags_int_mk h) (hi a) hq)⟩

theorem vaPtrField_of_int {a : Mem} {bs : List AByte} {r : Ptr} {ints : List (BitVec 8)} (h : IntBytes bs)
    (hi : ∀ M : Mem, M.intBytes bs = some ints) (hp : Mem.IntToPtr a (bytesAddr ints) r) :
    VaPtrField a bs a.bumpAmb r :=
  .dec (.ptrInts (wholePtr_int h) (revealFrags_int_mk h) (hi a) hp)

/-- An exposed live object of `size` bytes at `a`. -/
def exBlk (size a : Nat) : Block := { blkOf .untyped size 16 a with exposed := true }

/-- The list (0); the register save area (1), holding the `long` 7 at 0,
recorded as the next argument once `gp_offset` is 0 and
`overflow_arg_area` is at the end of block 2; and, at `0x1010`, the end
of a 16-byte object (2), the start of another (3) and a zero-size one
(4). -/
def envM : Mem :=
  { blocks := fun b =>
      if b = 0 then some { blkOf vaListTy 24 8 16 with contents := fun i => envListBytes.getD i .undef }
      else if b = 1 then some { blkOf .untyped 176 16 128 with contents := fun i => ((bytesOfInt 8 7).map .int).getD i .undef }
      else if b = 2 then some (exBlk 16 0x1000) else if b = 3 then some (exBlk 16 0x1010)
      else if b = 4 then some (exBlk 0 0x1010) else none,
    next := 5, clock := 1, retMasks := [], handoffViews := [],
    vaSlots := fun b o => if b = 1 ∧ o = 0 then some (0, longTy.ty, 0, 48, 2, 16) else none,
    ambRep := id, vaLive := fun _ _ => false }

theorem envM_ovf_ints : IntBytes ((bytesOfInt 8 0x1010).map .int) := by
  intro x hx; simp only [List.mem_map] at hx; obtain ⟨y, -, rfl⟩ := hx; exact ⟨y, rfl⟩

/-- `0x1010` decodes as the pair of the first two objects. -/
theorem envM_first_two : Mem.IntToPtr envM (bytesAddr (bytesOfInt 8 0x1010)) (.amb 2 3 0 .whole) :=
  .two (by decide) ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
    (by decide) (by decide)

/-- **And as the pair of the zero-size object and the object after it**,
whose cursors (block 4 at 0, block 3 at 0) the slot's record (block 2
at 16) does not have. -/
theorem envM_zero_pair : Mem.IntToPtr envM (bytesAddr (bytesOfInt 8 0x1010)) (.amb 4 3 0 .whole) ∧
    ∀ bo oo, VaCursor envM.bumpAmb (.amb 4 3 0 .whole) bo oo → (bo, oo) ≠ (2, 16) := by
  refine ⟨.two (by decide) ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
    ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩ (by decide) (by decide), fun bo oo h => ?_⟩
  cases h with
  | blk e => cases e
  | ambLo e => cases e; decide
  | ambHi e => cases e; decide

/-- What `va_arg` reads of `envM`'s list: the register save area, at
`gp_offset` 0, past one decoding of `overflow_arg_area`. -/
theorem envM_get {b off m₁ gp ovf reg} (h : VaListGet envM ap b off m₁ gp ovf reg) :
    b = 0 ∧ off = 0 ∧ gp = 0 ∧ m₁ = envM.bumpAmb ∧ reg = .blk 1 0 .whole := by
  cases h with
  | mk hR hb hd₁ hd₂ hd₃ =>
    cases hR
    rw [getBytes_at hb, show bytesAt envM 0 0 4 = (bytesOfInt 4 0).map .int from by decide] at hd₁
    rw [getBytes_at hb, Nat.zero_add, show bytesAt envM 0 8 8 = (bytesOfInt 8 0x1010).map .int from by decide] at hd₂
    rw [getBytes_at hb, Nat.zero_add, show bytesAt envM 0 16 8 = ptrFrags (.blk 1 0 .whole) from by decide] at hd₃
    obtain ⟨rfl, v₁⟩ := decode_ints hd₁
    simp only [Val.int.injEq] at v₁
    subst v₁
    rcases vaPtrField_int envM_ovf_ints (fun M => intBytes_ints M _) hd₂ with ⟨rfl, -⟩ | ⟨-, -, hn⟩
    · obtain ⟨rfl, rfl⟩ := field_frags_eq hd₃
      exact ⟨rfl, rfl, by decide, rfl, rfl⟩
    · exact absurd envM_first_two (hn _)

/-- The reading of `envM`'s list through the first two objects. -/
theorem envM_get_first_two : VaListGet envM ap 0 0 envM.bumpAmb 0 (.amb 2 3 0 .whole) (.blk 1 0 .whole) := by
  have hb : envM.blocks 0 = some { blkOf vaListTy 24 8 16 with contents := fun i => envListBytes.getD i .undef } := rfl
  have h := VaListGet.mk (m := envM) (p := ap) (gp := intOfBytes false (bytesOfInt 4 0)) (resolve_of hb ⟨rfl, rfl⟩ (by decide) (by decide) (Nat.dvd_zero 8)) hb
    (m₁ := envM) (by
      rw [getBytes_at hb, show bytesAt envM 0 0 4 = (bytesOfInt 4 0).map .int from by decide]
      exact .int (noFrags _ _ (by simp [isFrag])) (intBytes_ints _ _))
    (vaPtrField_of_int
      (by rw [getBytes_at hb, Nat.zero_add, show bytesAt envM 0 8 8 = (bytesOfInt 8 0x1010).map .int from by decide]; exact envM_ovf_ints)
      (fun M => by rw [getBytes_at hb, Nat.zero_add, show bytesAt envM 0 8 8 = (bytesOfInt 8 0x1010).map .int from by decide]; exact intBytes_ints M _)
      envM_first_two)
    (by rw [getBytes_at hb, Nat.zero_add, show bytesAt envM 0 16 8 = ptrFrags (.blk 1 0 .whole) from by decide]; exact field_of rfl)
  exact h

/-- **Every reading of `va_arg(ap, long)` on `envM` passes the checks**,
so `RedUB.vaArgBad` does not fire at this placement: the reading through
the zero-size object's pair (`envM_zero_pair`) has its checks hold
through the first two objects (`VaArgRead`'s `ovf'`), at the end of
block 2, as the slot's record has it. -/
theorem vaArg_amb_any_decoding (Ck : Prop) (h : VaArgRead X envM ap longTy Ck) : Ck := by
  cases h with
  | reg h1 h2 h3 h4 h5 h6 =>
    rw [show vaWords X.L.target (vaTy (X.L.enums X.act.unit) longTy.ty) = some 1 from rfl] at h1; cases h1
    rw [show chunkOf X.L.target (X.L.enums X.act.unit) longTy.ty = some (.int 8 true) from rfl] at h2; cases h2
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := envM_get h3
    cases h5 with
    | blk =>
      obtain ⟨rfl, rfl, hs, -⟩ := load_at rfl h6
      refine ⟨⟨.amb 2 3 0 .whole, 2, 16, 0, longTy.ty, 48, .inl ⟨?_, ?_, ?_, .inl (Linked.compatTy_none rfl)⟩⟩, ?_⟩
      · exact envM_get_first_two
      · exact .ambLo (b₂ := 3) (i := 0) (s := .whole) rfl
      · rw [hs]; rfl
      · va_shape
  | ovf h1 _ h3 h4 =>
    rw [show vaWords X.L.target (vaTy (X.L.enums X.act.unit) longTy.ty) = some 1 from rfl] at h1; cases h1
    obtain ⟨-, -, rfl, -⟩ := envM_get h3
    exact absurd h4 (by decide)
  | sse h1 => exact absurd h1 (by decide)
  | sseOvf h1 => exact absurd h1 (by decide)

/-- The reading of `envM`'s list through the zero-size object's pair. -/
theorem envM_get_zero_pair : VaListGet envM ap 0 0 envM.bumpAmb 0 (.amb 4 3 0 .whole) (.blk 1 0 .whole) := by
  have hb : envM.blocks 0 = some { blkOf vaListTy 24 8 16 with contents := fun i => envListBytes.getD i .undef } := rfl
  have h := VaListGet.mk (m := envM) (p := ap) (gp := intOfBytes false (bytesOfInt 4 0)) (resolve_of hb ⟨rfl, rfl⟩ (by decide) (by decide) (Nat.dvd_zero 8)) hb
    (m₁ := envM) (by
      rw [getBytes_at hb, show bytesAt envM 0 0 4 = (bytesOfInt 4 0).map .int from by decide]
      exact .int (noFrags _ _ (by simp [isFrag])) (intBytes_ints _ _))
    (vaPtrField_of_int
      (by rw [getBytes_at hb, Nat.zero_add, show bytesAt envM 0 8 8 = (bytesOfInt 8 0x1010).map .int from by decide]; exact envM_ovf_ints)
      (fun M => by rw [getBytes_at hb, Nat.zero_add, show bytesAt envM 0 8 8 = (bytesOfInt 8 0x1010).map .int from by decide]; exact intBytes_ints M _)
      envM_zero_pair.1)
    (by rw [getBytes_at hb, Nat.zero_add, show bytesAt envM 0 16 8 = ptrFrags (.blk 1 0 .whole) from by decide]; exact field_of rfl)
  exact h

/-- The `long` 7 in the first register's slot of `envM`. -/
theorem envM_load : (envM.bumpAmb.commitAdd (.blk 1 0 .whole) 0).Load (.int 8 true) 8 (.blk 1 0 .whole) 1 0
    envM.bumpAmb (.int 7) := by
  rw [commitAdd_blk]
  exact load_of (bytesOfInt 8 7) 7 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **The reading through the zero-size object's pair exists**: its
pointer member, offsets, register slot and load all decode, so
`vaArg_amb_any_decoding` covers a reading whose own cursor no record
matches (`envM_zero_pair`). -/
theorem envM_zero_reading : ∃ Ck, VaArgRead X envM ap longTy Ck :=
  ⟨_, .reg (w := 1) (ovf := .amb 4 3 0 .whole) rfl rfl envM_get_zero_pair (by decide)
    (ptrAdd_of 0 rfl ⟨rfl, rfl⟩ (by decide)) envM_load⟩

/-- **And `va_arg(ap, long)` on `envM` steps**, reading 7 through the
first two objects' decoding (`Red.vaArgReg`). -/
theorem vaArg_amb_steps : ∃ m', Red X (.op (.vaArg apE) longTy [.val (.ptr ap) []]) envM (.val (.int 7) []) m' :=
  ⟨_, .vaArgReg (w := 1) (ovf := .amb 2 3 0 .whole) rfl rfl envM_get_first_two (by decide)
    (ptrAdd_of 0 rfl ⟨rfl, rfl⟩ (by decide)) envM_load
    (.inl ⟨.ambLo (b₂ := 3) (i := 0) (s := .whole) rfl, rfl, .inl (Linked.compatTy_none rfl)⟩) rfl (by writable_bytes) rfl
    (by va_shape)⟩

/-- The SSE counterpart of `envM`: the same list (`fp_offset` 48), the
`double` 2.5 in the first vector register's slot (block 1 at 48),
recorded with `overflow_arg_area` at the end of block 2. -/
def envMF : Mem :=
  { envM with
    blocks := fun b => if b = 1 then some { blkOf .untyped 176 16 128 with
        contents := fun i => if 48 ≤ i then (l25.map .int).getD (i - 48) .undef else .undef }
      else envM.blocks b,
    vaSlots := fun b o => if b = 1 ∧ o = 48 then some (0, dTy.ty, 0, 48, 2, 16) else none }

/-- `0x1010` decodes in `envMF` as the pair of the first two objects. -/
theorem envMF_first_two : Mem.IntToPtr envMF (bytesAddr (bytesOfInt 8 0x1010)) (.amb 2 3 0 .whole) :=
  .two (by decide) ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
    (by decide) (by decide)

/-- What an SSE `va_arg` reads of `envMF`'s list: `fp_offset` 48 and the
register save area, past one decoding of `overflow_arg_area`. -/
theorem envMF_getFp {b off m₁ fo ovf reg} (h : VaListGetFp envMF ap b off m₁ fo ovf reg) :
    b = 0 ∧ off = 0 ∧ fo = 48 ∧ m₁ = envMF.bumpAmb ∧ reg = .blk 1 0 .whole := by
  cases h with
  | mk hR hb hd₁ hd₂ hd₃ =>
    cases hR
    rw [getBytes_at hb, Nat.zero_add, show bytesAt envMF 0 4 4 = (bytesOfInt 4 48).map .int from by decide] at hd₁
    rw [getBytes_at hb, Nat.zero_add, show bytesAt envMF 0 8 8 = (bytesOfInt 8 0x1010).map .int from by decide] at hd₂
    rw [getBytes_at hb, Nat.zero_add, show bytesAt envMF 0 16 8 = ptrFrags (.blk 1 0 .whole) from by decide] at hd₃
    obtain ⟨rfl, v₁⟩ := decode_ints hd₁
    simp only [Val.int.injEq] at v₁
    subst v₁
    rcases vaPtrField_int envM_ovf_ints (fun M => intBytes_ints M _) hd₂ with ⟨rfl, -⟩ | ⟨-, -, hn⟩
    · obtain ⟨rfl, rfl⟩ := field_frags_eq hd₃
      exact ⟨rfl, rfl, by decide, rfl, rfl⟩
    · exact absurd envMF_first_two (hn _)

/-- The SSE reading of `envMF`'s list through the first two objects. -/
theorem envMF_getFp_first_two :
    VaListGetFp envMF ap 0 0 envMF.bumpAmb 48 (.amb 2 3 0 .whole) (.blk 1 0 .whole) := by
  have hb : envMF.blocks 0 = some { blkOf vaListTy 24 8 16 with contents := fun i => envListBytes.getD i .undef } := rfl
  have h := VaListGetFp.mk (m := envMF) (p := ap) (fo := intOfBytes false (bytesOfInt 4 48))
    (resolve_of hb ⟨rfl, rfl⟩ (by decide) (by decide) (Nat.dvd_zero 8)) hb
    (m₁ := envMF) (by
      rw [getBytes_at hb, Nat.zero_add, show bytesAt envMF 0 4 4 = (bytesOfInt 4 48).map .int from by decide]
      exact .int (noFrags _ _ (by simp [isFrag])) (intBytes_ints _ _))
    (vaPtrField_of_int
      (by rw [getBytes_at hb, Nat.zero_add, show bytesAt envMF 0 8 8 = (bytesOfInt 8 0x1010).map .int from by decide]; exact envM_ovf_ints)
      (fun M => by rw [getBytes_at hb, Nat.zero_add, show bytesAt envMF 0 8 8 = (bytesOfInt 8 0x1010).map .int from by decide]; exact intBytes_ints M _)
      envMF_first_two)
    (by rw [getBytes_at hb, Nat.zero_add, show bytesAt envMF 0 16 8 = ptrFrags (.blk 1 0 .whole) from by decide]; exact field_of rfl)
  exact h

/-- **Every reading of `va_arg(ap, double)` on `envMF` passes the
checks** (the SSE counterpart of `vaArg_amb_any_decoding`): a reading
through the zero-size object's pair has its checks hold through the
first two objects (`VaArgRead.sse`'s `ovf'`). -/
theorem vaArg_sse_amb_any_decoding (Ck : Prop) (h : VaArgRead X envMF ap dTy Ck) : Ck := by
  cases h with
  | reg h1 => rw [show vaWords X.L.target (vaTy (X.L.enums X.act.unit) dTy.ty) = none from rfl] at h1; cases h1
  | ovf h1 => rw [show vaWords X.L.target (vaTy (X.L.enums X.act.unit) dTy.ty) = none from rfl] at h1; cases h1
  | sse h1 h2 h3 h4 h5 h6 =>
    rw [show chunkOf X.L.target (X.L.enums X.act.unit) dTy.ty = some (.flt .f64) from rfl] at h2; cases h2
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := envMF_getFp h3
    cases h5 with
    | blk =>
      obtain ⟨rfl, rfl, hs, -⟩ := load_at rfl h6
      exact ⟨.amb 2 3 0 .whole, 2, 16, 0, dTy.ty, 0, .inl ⟨envMF_getFp_first_two,
        .ambLo (b₂ := 3) (i := 0) (s := .whole) rfl, by rw [hs]; rfl, .inl (Linked.compatTy_none rfl)⟩⟩
  | sseOvf h1 h2 h3 h4 =>
    obtain ⟨-, -, rfl, -⟩ := envMF_getFp h3
    exact absurd h4 (by decide)
end VerifiedCC.C.SemTestsVarargs
