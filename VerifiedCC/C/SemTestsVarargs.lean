/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# Semantics tests of variadic functions

One or more tests per rule of docs/C-SEMANTICS.md, *Variadic functions*
(`vaNext`, `vaFixedGp`, `vaLayout`, `Mem.vaInstall`, `vaListBytes`,
`VaListGet`, `VaArgOK`, `Red.vaStart`, `Red.vaEnd`, `Red.vaCopy`,
`Red.vaArgReg`, `Red.vaArgOvf`, `CallStep.internalVa` and the
`variadic = false` premise of `CallStep.internal`). Like `SemTests.lean`,
they import only the definitions; `SemTestsVarargsFrontend.lean` checks
the frontend's side (the `va_list` structure, the builtins' nodes, the
default argument promotions).

The fixture is the activation of `int f(int n, ...)` called as
`f(1, 5, 7L, -1, s, 9L, 11, (__int128)1 << 70)`, with `s` a `char *`
(here to block 3): the named `n` takes `rdi`, so `gp_offset` starts at 8
(`vaFixedGp`), and the psABI places the variadic arguments at offsets 8,
16, 24, 32 and 40 of the register save area (block 1) and at 0 and 16
(rounded up from 8 for the 16-byte `__int128`) of the overflow area
(block 2). Block 0 is the `va_list` (`ap`), block 3 a second one.
-/

namespace VerifiedCC.C.SemTestsVarargs

open CFrontend CFrontend.Ast

abbrev T : Target := Target.x86_64_linux

def L : Linked := { target := T, units := [] }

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
so `gp_offset` stays at 48. A `__int128` takes two registers. A `double`
has no layout yet (the SSE class). -/
theorem fixed_gp :
    vaFixedGp T 0 0 [intTy.ty] = some 8 ∧ vaFixedGp T 0 0 [intTy.ty, charPtrTy.ty, longTy.ty] = some 24 ∧
      vaFixedGp T 0 0 (List.replicate 7 intTy.ty) = some 48 ∧ vaFixedGp T 0 0 [i128Ty.ty, intTy.ty] = some 24 ∧
      vaFixedGp T 0 0 [.float .double] = none := by decide

/-- The places of a layout. -/
def places (gp : Nat) (xs : List VaArg) : Option (List VaPlace × Nat) :=
  (vaLayout T gp 0 xs).map fun (l, n) => (l.map (·.1), n)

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

/-- An argument of another class has no layout: `double` (SSE). -/
theorem layout_double_none : places 8 [⟨0, .float .double, .int 0⟩] = none := by decide

/-! ### The fixture -/

def undefs : Nat → AByte := fun _ => .undef

def blkOf (size align a : Nat) : Block :=
  { size, align, contents := undefs, alive := true, addr := some a, exposed := false, born := 0,
    died := none, shared := false, kind := .object true, owner := .unit }

/-- `ap` (0) at 16, the second `va_list` (3) at 48, the register save
area (1) at 128, the overflow area (2) at 512: placed, all indeterminate,
no slot. -/
def base : Mem :=
  { blocks := fun b =>
      if b = 0 then some (blkOf 24 8 16) else if b = 1 then some (blkOf 176 16 128) else
      if b = 2 then some (blkOf 32 16 512) else if b = 3 then some (blkOf 24 8 48) else none,
    next := 4, clock := 1, vaSlots := fun _ _ => none }

def sPtr : Ptr := .blk 3 0

/-- The variadic arguments of the call. -/
def args : List VaArg :=
  [arg intTy 5, arg longTy 7, arg intTy (-1), ⟨0, charPtrTy.ty, .ptr sPtr⟩, arg longTy 9, arg intTy 11,
    arg i128Ty (2 ^ 70)]

theorem args_layout :
    places 8 args = some ([.reg 8, .reg 16, .reg 24, .reg 32, .reg 40, .ovf 0, .ovf 16], 32) := by decide

def lay : List (VaPlace × List AByte × VaArg) :=
  match vaLayout T 8 0 args with
  | some (l, _) => l
  | none => []

/-- The memory once the call has installed the arguments. -/
def mVa : Mem := base.vaInstall 1 2 lay

/-- **Each slot records its argument's unit and promoted type**, and only
the slots do (`Mem.vaInstall`). -/
theorem install_slots :
    mVa.vaSlots 1 8 = some (0, intTy.ty) ∧ mVa.vaSlots 1 16 = some (0, longTy.ty) ∧
      mVa.vaSlots 1 32 = some (0, charPtrTy.ty) ∧ mVa.vaSlots 2 16 = some (0, i128Ty.ty) ∧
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

theorem aligned_of {m : Mem} {b : BlockId} {blk : Block} {off al : Nat} (hb : m.blocks b = some blk)
    (h₁ : al ∣ blk.align) (h₂ : al ∣ off) : m.Aligned (.blk b off) al := by
  intro pl hc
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

theorem exposeFrags_slots {m m' : Mem} {bs : List AByte} (h : Mem.ExposeFrags m bs m') : m'.vaSlots = m.vaSlots := by
  induction h with
  | nil => rfl
  | fragLive _ hp _ ih => rw [ih, ptrToInt_slots hp]
  | fragDead _ _ ih => exact ih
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
  | fragDead _ _ ih => exact ih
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
    (hp : M.norm p = .blk b off) (h : M.Load c al p bq oq m₂ v) :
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

/-- What a `va_list` at block 0 holds, read. -/
theorem get_inv {M : Mem} {l : List (BitVec 8)} {g : Nat} {po pr : Ptr} (hl : bytesAt M 0 0 4 = l.map .int)
    (hg : (intOfBytes false l).toNat = g) (ho : bytesAt M 0 8 8 = ptrFrags po)
    (hr : bytesAt M 0 16 8 = ptrFrags pr) {b off m₁ gp ovf reg}
    (h : VaListGet M (.blk 0 0) b off m₁ gp ovf reg) :
    b = 0 ∧ off = 0 ∧ m₁ = M ∧ gp = g ∧ ovf = po ∧ reg = pr := by
  cases h with
  | mk hR hb hd₁ hd₂ hd₃ =>
    cases hR
    rw [getBytes_at hb, hl] at hd₁
    rw [getBytes_at hb, Nat.zero_add, ho] at hd₂
    rw [getBytes_at hb, Nat.zero_add, hr] at hd₃
    obtain ⟨e₁, v₁⟩ := decode_ints hd₁
    obtain ⟨e₂, v₂⟩ := decode_frags hd₂
    obtain ⟨e₃, v₃⟩ := decode_frags hd₃
    cases v₁; cases v₂; cases v₃; subst e₃; subst e₂; subst e₁
    exact ⟨rfl, rfl, rfl, hg, rfl, rfl⟩

/-- A `va_list` whose `gp_offset` is indeterminate holds nothing. -/
theorem get_undef {M : Mem} (hl : bytesAt M 0 0 4 = List.replicate 4 .undef) {b off m₁ gp ovf reg} :
    ¬ VaListGet M (.blk 0 0) b off m₁ gp ovf reg := by
  intro h
  cases h with
  | mk hR hb hd₁ =>
    cases hR
    rw [getBytes_at hb, hl] at hd₁
    exact decode_undef hd₁ _ rfl

theorem setAt_slots (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) : (m.setAt b off bs).vaSlots = m.vaSlots := by
  unfold Mem.setAt; split <;> rfl

theorem noConflict_nil2 : NoConflict [[], []] := by
  intro i j f g _ hi _ hc
  obtain ⟨x, hx, -⟩ := hc
  match i, hi with
  | 0, hi | 1, hi => cases hi; cases hx

/-! ### The type check (C11 7.16.1.1p2) -/

theorem not_compat {t t' : CType} (h : ∀ R, tyCompatIn R t t' = false) : ¬ L.CompatTy 0 0 t t' := by
  rintro ⟨R, -, -, hR⟩
  have h' : tyCompatIn R t t' = true := hR
  rw [h R] at h'
  cases h'

/-- **A compatible type is read**; **`int` and `long` are not compatible**
(the same size and representation on x86-64, but distinct types,
6.2.7p1), so `va_arg(ap, long)` of an `int` argument is undefined. -/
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

theorem not_ok_uchar_char (v : Val) :
    ¬ VaArgOK L 0 ucharPtrTy.ty 0 charPtrTy.ty v ∧ ¬ VaArgOK L 0 charPtrTy.ty 0 ucharPtrTy.ty v := by
  constructor
  all_goals
    rintro (hc | ⟨k, k', x, hk, -⟩ | ⟨h₁, -⟩ | ⟨-, h₁⟩)
    · exact not_compat (fun _ => rfl) hc
    · rcases hk with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> cases h₁
    · cases h₁
    · cases h₁

/-! ### The macros (`Red.vaStart` ... `Red.vaArgOvf`)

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

def frame : VaFrame := ⟨1, 2, 8, vaGpEnd⟩
def actVa : Act := { unit := 0, fn := default, body := default, locals := fun _ => none, va := some frame }
def actNo : Act := { actVa with va := none }
def X : Ctx := ⟨L, actVa⟩

def ap : Ptr := .blk 0 0

def apBytes (gp o : Nat) : List AByte :=
  (bytesOfInt 4 gp).map .int ++ (bytesOfInt 4 vaGpEnd).map .int ++ ptrFrags (.blk 2 o) ++ ptrFrags (.blk 1 0)

def apAt (gp o : Nat) (m : Mem := mVa) : Mem := m.setAt 0 0 (apBytes gp o)

/-- `va_start` writes what the psABI's does: `apBytes 8 0`. -/
theorem vaListBytes_frame : vaListBytes frame = apBytes 8 0 := rfl

theorem resolve_of {M : Mem} {b : BlockId} {blk : Block} {off n al : Nat} (hb : M.blocks b = some blk)
    (hk : blk.alive = true ∧ blk.isObject = true) (hs : off + n ≤ blk.size) (hal : al ∣ blk.align) (ho : al ∣ off) :
    M.Resolve (.blk b off) n al b off :=
  .blk hb hk.1 hk.2 hs (aligned_of hb hal ho)

/-- Reading a `va_list` at block 0 that holds `l`, `po` and `pr`. -/
theorem get_of {M : Mem} {blk : Block} (l : List (BitVec 8)) (g : Nat) (po pr : Ptr) (hb : M.blocks 0 = some blk)
    (hk : blk.alive = true ∧ blk.isObject = true) (hs : 24 ≤ blk.size) (hal : 8 ∣ blk.align)
    (hl : bytesAt M 0 0 4 = l.map .int) (hg : (intOfBytes false l).toNat = g)
    (ho : bytesAt M 0 8 8 = ptrFrags po) (hr : bytesAt M 0 16 8 = ptrFrags pr) :
    VaListGet M ap 0 0 M g po pr := by
  subst hg
  refine .mk (m₁ := M) (m₂ := M) (resolve_of hb hk hs hal (Nat.dvd_zero 8)) hb ?_ ?_ ?_
  · rw [getBytes_at hb, hl]
    exact .int (noFrags _ _ (by simp [isFrag])) (intBytes_ints _ _)
  · rw [getBytes_at hb, ho]; exact .ptrWhole (wholePtr_frags _)
  · rw [getBytes_at hb, hr]; exact .ptrWhole (wholePtr_frags _)

/-- An integer load. -/
theorem load_of {M : Mem} {b : BlockId} {blk : Block} {off n al : Nat} {s : Bool} (l : List (BitVec 8)) (x : Int)
    (hb : M.blocks b = some blk) (hk : blk.alive = true ∧ blk.isObject = true) (hs : off + n ≤ blk.size)
    (hal : al ∣ blk.align) (ho : al ∣ off) (hl : bytesAt M b off n = l.map .int) (hx : intOfBytes s l = x) :
    M.Load (.int n s) al (.blk b off) b off M (.int x) := by
  subst hx
  refine .mk (resolve_of hb hk hs hal ho) hb ?_
  rw [getBytes_at hb]
  change Mem.Decode _ _ (bytesAt M b off n) _ _
  rw [hl]
  exact .int (noFrags _ _ (by simp [isFrag])) (intBytes_ints _ _)

/-- A pointer load. -/
theorem loadPtr_of {M : Mem} {b : BlockId} {blk : Block} {off : Nat} (q : Ptr)
    (hb : M.blocks b = some blk) (hk : blk.alive = true ∧ blk.isObject = true) (hs : off + 8 ≤ blk.size)
    (hal : 8 ∣ blk.align) (ho : 8 ∣ off) (hl : bytesAt M b off 8 = ptrFrags q) :
    M.Load .ptr 8 (.blk b off) b off M (.ptr q) := by
  refine .mk (resolve_of hb hk hs hal ho) hb ?_
  rw [getBytes_at hb]
  change Mem.Decode _ _ (bytesAt M b off 8) _ _
  rw [hl]
  exact .ptrWhole (wholePtr_frags _)

theorem ptrAdd_of {M : Mem} {b : BlockId} {blk : Block} (k : Nat) (hb : M.blocks b = some blk)
    (hk : blk.alive = true ∧ blk.isObject = true) (hs : k ≤ blk.size) : M.PtrAdd (.blk b 0) k (.blk b k) := by
  have h := Mem.PtrAdd.blk (off := 0) (k := k) hb hk.1 hk.2 (Nat.zero_le _) (by omega) (by omega)
  simpa using h

/-- **`va_start` sets `ap`** to the first variadic argument. -/
theorem va_start_sets : Red X (startR ap) mVa (.val .void []) ((mVa.commit ap true).setAt 0 0 (vaListBytes frame)) :=
  .vaStart rfl (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl rfl

theorem va_start_mem : (mVa.commit ap true).setAt 0 0 (vaListBytes frame) = apAt 8 0 := rfl

/-- **And `ap` then reads as the psABI's `va_list`**: `gp_offset` 8, the
overflow area's start and the register save area's. -/
theorem va_start_reads : VaListGet (apAt 8 0) ap 0 0 (apAt 8 0) 8 (.blk 2 0) (.blk 1 0) :=
  get_of (bytesOfInt 4 8) _ _ _ rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **`va_start` outside a variadic function has no step** (C11
7.16.1.4p1: a constraint violation, which the frontend rejects), so it is
undefined. -/
theorem va_start_nonvariadic_no_step (r' : RExpr) (m' : Mem) : ¬ Red ⟨L, actNo⟩ (startR ap) mVa r' m' := by
  intro h
  cases h with
  | vaStart hv => cases hv

/-- `ap` in `M`, holding `gp_offset` `gp` and `overflow_arg_area` at `o`. -/
theorem get_ap {M : Mem} (gp o : Nat) {blk : Block} (hb : M.blocks 0 = some blk)
    (hk : blk.alive = true ∧ blk.isObject = true) (hs : 24 ≤ blk.size) (hal : 8 ∣ blk.align)
    (hl : bytesAt M 0 0 4 = (bytesOfInt 4 gp).map .int) (hg : (intOfBytes false (bytesOfInt 4 gp)).toNat = gp)
    (ho : bytesAt M 0 8 8 = ptrFrags (.blk 2 o)) (hr : bytesAt M 0 16 8 = ptrFrags (.blk 1 0)) :
    VaListGet M ap 0 0 M gp (.blk 2 o) (.blk 1 0) :=
  get_of _ _ _ _ hb hk hs hal hl hg ho hr

macro "ap_get" gp:term:max o:term:max : tactic =>
  `(tactic| exact get_ap $gp $o rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

/-- The memory after `va_arg` from the register save area. -/
def afterReg (M : Mem) (gp : Nat) : Mem := M.setAt 0 0 ((bytesOfInt 4 gp).map .int)

/-- **`va_arg(ap, int)` reads the first argument, 5, from the register
save area, and advances `gp_offset` by 8.** -/
theorem va_arg_first : Red X (argR intTy ap) (apAt 8 0) (.val (.int 5) []) (afterReg (apAt 8 0) 16) :=
  .vaArgReg (w := 1) rfl rfl (get_ap 8 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (ptrAdd_of 8 rfl ⟨rfl, rfl⟩ (by decide))
    (load_of [5, 0, 0, 0] 5 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
    (ok_compatible _) rfl rfl

theorem va_arg_first_next : VaListGet (afterReg (apAt 8 0) 16) ap 0 0 (afterReg (apAt 8 0) 16) 16 (.blk 2 0) (.blk 1 0) := by
  ap_get 16 0

/-- **The second, a `long`, is read as `long`**, and the fourth, a
`char *`, as `void *` (the exception), with the pointer's provenance. -/
theorem va_arg_long : Red X (argR longTy ap) (apAt 16 0) (.val (.int 7) []) (afterReg (apAt 16 0) 24) :=
  .vaArgReg (w := 1) rfl rfl (get_ap 16 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (ptrAdd_of 16 rfl ⟨rfl, rfl⟩ (by decide))
    (load_of [7, 0, 0, 0, 0, 0, 0, 0] 7 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide))
    rfl (.inl (Linked.compatTy_none rfl)) rfl rfl

theorem va_arg_char_as_void : Red X (argR voidPtrTy ap) (apAt 32 0) (.val (.ptr sPtr) []) (afterReg (apAt 32 0) 40) :=
  .vaArgReg (w := 1) rfl rfl (get_ap 32 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (ptrAdd_of 32 rfl ⟨rfl, rfl⟩ (by decide))
    (loadPtr_of sPtr rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide)) rfl (ok_void_char _).2.1 rfl rfl

/-- **The signed/unsigned exception, in a step:** the `int` 5 read as
`unsigned`. -/
theorem va_arg_int_as_uint : Red X (argR uintTy ap) (apAt 8 0) (.val (.int 5) []) (afterReg (apAt 8 0) 16) :=
  .vaArgReg (w := 1) rfl rfl (get_ap 8 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (ptrAdd_of 8 rfl ⟨rfl, rfl⟩ (by decide))
    (load_of [5, 0, 0, 0] 5 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
    ok_int_as_uint rfl rfl

/-- The memory after `va_arg` from the overflow area. -/
def afterOvf (M : Mem) (o : Nat) : Mem := M.setAt 0 8 (ptrFrags (.blk 2 o))

/-- **Past the registers, `va_arg` reads the overflow area**: with
`gp_offset` 48, the `int` 11 at its start, and `overflow_arg_area`
advances by 8. -/
theorem va_arg_overflow : Red X (argR intTy ap) (apAt 48 0) (.val (.int 11) []) (afterOvf (apAt 48 0) 8) :=
  .vaArgOvf (w := 1) rfl rfl (get_ap 48 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) rfl (fun h => by cases h) rfl
    (load_of [11, 0, 0, 0] 11 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
    (ok_compatible _) rfl rfl

theorem va_arg_overflow_next :
    VaListGet (afterOvf (apAt 48 0) 8) ap 0 0 (afterOvf (apAt 48 0) 8) 48 (.blk 2 8) (.blk 1 0) := by
  ap_get 48 8

/-- **A 16-byte argument in the overflow area is read at the next
multiple of 16** (psABI §3.5.7, *The va_arg Macro*, step 7): with
`overflow_arg_area` at 8, the `__int128` at 16, and `overflow_arg_area`
goes to 32. -/
theorem va_arg_overflow_int128 :
    Red X (argR i128Ty ap) (apAt 48 8) (.val (.int (2 ^ 70)) []) (afterOvf (apAt 48 8) 32) :=
  .vaArgOvf (w := 2) (o' := 16) rfl rfl (get_ap 48 8 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) rfl (fun _ => ⟨_, rfl, by decide⟩) rfl
    (load_of (bytesOfInt 16 (2 ^ 70)) _ rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide))
    rfl (.inl (Linked.compatTy_none rfl)) rfl rfl

/-! #### Undefined uses of `va_arg` -/

theorem commitAdd_blk (M : Mem) (b : BlockId) (o : Nat) (k : Int) : M.commitAdd (.blk b o) k = M := by
  unfold Mem.commitAdd Mem.commit; split <;> rfl

/-- **Every `va_arg` step reads an argument of an agreeing type**: from
the register save area at `gp_offset` while the registers last, or from
the overflow area at `overflow_arg_area` (rounded up to 16 for a 16-byte
type), a slot that holds an argument (`Mem.vaSlots`) whose type `VaArgOK`
allows (C11 7.16.1.1p2). The tests below use it to show the undefined
cases have no step. -/
theorem va_arg_reads_slot {M : Mem} {t : QualType} {r' : RExpr} {m' : Mem} (gp o : Nat)
    (hget : ∀ {b off m₁ g ovf reg}, VaListGet M ap b off m₁ g ovf reg →
      b = 0 ∧ off = 0 ∧ m₁ = M ∧ g = gp ∧ ovf = .blk 2 o ∧ reg = .blk 1 0)
    (h : Red X (argR t ap) M r' m') :
    ∃ w c bq oq m₂ v u t', vaWords T t.ty = some w ∧ chunkOf T t.ty = some c ∧
      ((gp + 8 * w ≤ vaGpEnd ∧ M.Load c 8 (.blk 1 gp) bq oq m₂ v) ∨
        (vaGpEnd < gp + 8 * w ∧ M.Load c 8 (.blk 2 (if w = 2 then roundUp16 o else o)) bq oq m₂ v)) ∧
      m₂.vaSlots bq oq = some (u, t') ∧ VaArgOK L u t' 0 t.ty v := by
  cases h with
  | vaArgReg hw hc hg hle hpa hl hs hok =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hget hg
    cases hpa
    rw [commitAdd_blk] at hl
    exact ⟨_, _, _, _, _, _, _, _, hw, hc, .inl ⟨hle, by simpa using hl⟩, hs, hok⟩
  | vaArgOvf hw hc hg hlt hn _ ho hl hs hok =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hget hg
    cases hn
    subst ho
    exact ⟨_, _, _, _, _, _, _, _, hw, hc, .inr ⟨hlt, hl⟩, hs, hok⟩

/-- `ap` in `apAt gp o m` reads `gp` and `o`. -/
theorem apAt_inv {gp o : Nat} {m : Mem} (hl : bytesAt (apAt gp o m) 0 0 4 = (bytesOfInt 4 gp).map .int)
    (hg : (intOfBytes false (bytesOfInt 4 gp)).toNat = gp) (ho : bytesAt (apAt gp o m) 0 8 8 = ptrFrags (.blk 2 o))
    (hr : bytesAt (apAt gp o m) 0 16 8 = ptrFrags (.blk 1 0)) {b off m₁ g ovf reg}
    (h : VaListGet (apAt gp o m) ap b off m₁ g ovf reg) :
    b = 0 ∧ off = 0 ∧ m₁ = apAt gp o m ∧ g = gp ∧ ovf = .blk 2 o ∧ reg = .blk 1 0 :=
  get_inv hl hg ho hr h

macro "ap_inv" : term =>
  `(fun h => apAt_inv (by decide) (by decide) (by decide) (by decide) h)

/-- **`va_arg` with an incompatible type is undefined** (C11 7.16.1.1p2):
`va_arg(ap, long)` of the `int` 5 has no step. -/
theorem va_arg_int_as_long_no_step (r' : RExpr) (m' : Mem) : ¬ Red X (argR longTy ap) (apAt 8 0) r' m' := by
  intro h
  obtain ⟨w, c, bq, oq, m₂, v, u, t', hw, hc, hl | hl, hs, hok⟩ := va_arg_reads_slot 8 0 (ap_inv) h
  · cases hw
    obtain ⟨rfl, rfl, hsl, -⟩ := load_at rfl hl.2
    rw [hsl] at hs
    cases hs
    exact not_ok_int_long v hok
  · cases hw; exact absurd hl.1 (by decide)

/-- **Nor is the exception for a value one of the types cannot
represent:** `va_arg(ap, unsigned)` of the `int` -1 reads 4294967295, and
has no step. -/
theorem va_arg_neg_as_uint_no_step (r' : RExpr) (m' : Mem) : ¬ Red X (argR uintTy ap) (apAt 24 0) r' m' := by
  intro h
  obtain ⟨w, c, bq, oq, m₂, v, u, t', hw, hc, hl | hl, hs, hok⟩ := va_arg_reads_slot 24 0 (ap_inv) h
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
  obtain ⟨w, c, bq, oq, m₂, v, u, t', hw, hc, hl | hl, hs, hok⟩ := va_arg_reads_slot 32 0 (ap_inv) h
  · cases hw
    obtain ⟨rfl, rfl, hsl, -⟩ := load_at rfl hl.2
    rw [hsl] at hs
    cases hs
    exact (not_ok_uchar_char v).2 hok
  · cases hw; exact absurd hl.1 (by decide)

/-- One variadic argument, the `int` 5: the register save area has one
slot, at 8. -/
def mVa1 : Mem := base.vaInstall 1 2 (match vaLayout T 8 0 [arg intTy 5] with | some (l, _) => l | none => [])

/-- **Reading past the last argument is undefined** (C11 7.16.1.1p2:
"if there is no actual next argument"): after the one argument,
`va_arg(ap, int)` reads a register slot that holds none, and has no
step. -/
theorem va_arg_past_last_no_step (r' : RExpr) (m' : Mem) : ¬ Red X (argR intTy ap) (apAt 16 0 mVa1) r' m' := by
  intro h
  obtain ⟨w, c, bq, oq, m₂, v, u, t', hw, hc, hl | hl, hs, hok⟩ := va_arg_reads_slot 16 0 (ap_inv) h
  · cases hw
    obtain ⟨rfl, rfl, hsl, -⟩ := load_at rfl hl.2
    rw [hsl] at hs
    cases hs
  · cases hw; exact absurd hl.1 (by decide)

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
    | obtain ⟨w, c, bq, oq, m₂, v, u, t', hw, hc, hl | hl, hs, hok⟩ := va_arg_reads_slot 48 0 (ap_inv) h
    | obtain ⟨w, c, bq, oq, m₂, v, u, t', hw, hc, hl | hl, hs, hok⟩ := va_arg_reads_slot 48 8 (ap_inv) h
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
  | vaArgReg _ _ hg => exact get_undef (by decide) hg
  | vaArgOvf _ _ hg => exact get_undef (by decide) hg

/-! #### `va_end` and `va_copy` -/

/-- **`va_end` ends `ap`**: its step makes the structure indeterminate, so a
later `va_arg` (or `va_end`) on it has no step (C11 7.16.1.3p2). -/
theorem va_end_step : Red X (endR ap) (apAt 8 0) (.val .void []) ((apAt 8 0).setAt 0 0 (List.replicate vaListSize .undef)) :=
  .vaEnd (get_ap 8 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) rfl rfl

theorem va_arg_after_end_no_step {m₁ : Mem} (h : Red X (endR ap) (apAt 8 0) (.val .void []) m₁) (t : QualType)
    (r' : RExpr) (m' : Mem) : ¬ Red X (argR t ap) m₁ r' m' ∧ ¬ Red X (endR ap) m₁ r' m' := by
  cases h with
  | vaEnd hg =>
    obtain ⟨rfl, rfl, rfl, -⟩ := apAt_inv (by decide) (by decide) (by decide) (by decide) hg
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with
      | vaArgReg _ _ hg => exact get_undef (by decide) hg
      | vaArgOvf _ _ hg => exact get_undef (by decide) hg
    · cases h with
      | vaEnd hg => exact get_undef (by decide) hg

/-- **`va_copy(ap2, ap)` makes `ap2` read the same arguments from the same
one on**: here `gp_offset` 16 (C11 7.16.1.2). -/
theorem va_copy_same :
    Red X (copyR (.blk 3 0) ap) (apAt 16 0) (.val .void [])
      (((apAt 16 0).commit (.blk 3 0) true).setAt 3 0 (apBytes 16 0)) :=
  .vaCopy (m := apAt 16 0) (m₁ := apAt 16 0) (bs := 0) (os := 0) (bd := 3) (od := 0) noConflict_nil2
    (get_ap 16 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    rfl (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl rfl

theorem va_copy_reads :
    ∃ b off m₁, VaListGet (((apAt 16 0).commit (.blk 3 0) true).setAt 3 0 (apBytes 16 0)) (.blk 3 0) b off m₁ 16
      (.blk 2 0) (.blk 1 0) :=
  ⟨3, 0, _, .mk (m₁ := _) (m₂ := _) (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl
    (.int (ints := bytesOfInt 4 16) (noFrags _ _ (by decide)) (by decide)) (.ptrWhole (by decide))
    (.ptrWhole (by decide))⟩

/-! ### Entering a variadic definition (`CallStep.internalVa`) -/

theorem bindParams_act {L' : Linked} {a m ps vs a' m' bs} (h : BindParams L' a m ps vs a' m' bs) :
    a'.fn = a.fn ∧ a'.body = a.body ∧ a'.va = a.va := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ _ _ _ ih => exact ih

/-- **A variadic definition is entered with its frame, and only it:**
every call step into a function body gives the activation a frame
(`Act.va`) exactly when the definition is variadic (`CallStep.internal`
and `internalVol` ask a non-variadic one), with `gp_offset` past the
named parameters' registers (`vaFixedGp`), `fp_offset` at the end of the
general-purpose registers (no SSE argument yet), and both areas among
the blocks that end when the function returns. -/
theorem call_va_frame {L' : Linked} {E : EnvSpec} {log e c k a stk m s bs k' a' stk' m'}
    (h : CallStep L' E log e c k a stk m none (.stmt s (.endBlock bs k') a' stk' m')) :
    (a'.fn.type.variadic = false ∧ a'.va = none) ∨
      (a'.fn.type.variadic = true ∧ ∃ vf, a'.va = some vf ∧
        vaFixedGp L'.target 0 0 (a'.body.params.toList.map (·.incoming.ty)) = some vf.gp ∧ vf.fp = vaGpEnd ∧
        vf.reg ∈ bs ∧ vf.ovf ∈ bs) := by
  cases h
  case internal =>
    have hb := bindParams_act ‹BindParams _ _ _ _ _ _ _ _›
    exact .inl ⟨by rw [hb.1]; simp only [Act.start]; assumption, by rw [hb.2.2]; rfl⟩
  case internalVol =>
    have hb := bindParams_act ‹BindParams _ _ _ _ _ _ _ _›
    exact .inl ⟨by rw [hb.1]; simp only [Act.start]; assumption, by rw [hb.2.2]; rfl⟩
  case internalVa =>
    have hb := bindParams_act ‹BindParams _ _ _ _ _ _ _ _›
    refine .inr ⟨by dsimp only; rw [hb.1]; simp only [Act.start]; assumption, _, rfl, ?_, rfl, by simp, by simp⟩
    dsimp only
    rw [hb.2.1]
    exact ‹vaFixedGp _ _ _ _ = _›

/-- **A call through a function type whose variadicness differs from the
definition's is undefined** (C11 6.5.2.2p9): the types are not
compatible (`funCompatIn`), so no call rule applies. -/
theorem call_variadic_mismatch :
    ¬ L.CompatTy 0 0 (.function (.mk intTy [intTy] true true)) (.function (.mk intTy [intTy] false true)) :=
  not_compat (fun _ => rfl)

/-! ### What the slice covers -/

/-- **`va_arg` at a type of the INTEGER class is of the slice**, so one
with no step is undefined (`RedInSlice`); at `double` it is not (a
refusal until the SSE class has a layout), so it is stuck. The macros
are of the slice. -/
theorem va_inSlice :
    NodeInSlice T (.vaArg apE) intTy ∧ NodeInSlice T (.vaArg apE) i128Ty ∧
      NodeInSlice T (.vaArg apE) charPtrTy ∧ ¬ NodeInSlice T (.vaArg apE) (.mk (.float .double) {} none) ∧
      NodeInSlice T (.builtin .vaStart #[apE] "__builtin_va_start" false) voidTy :=
  by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro h; cases h.1
  · trivial

end VerifiedCC.C.SemTestsVarargs
