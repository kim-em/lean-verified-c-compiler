/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsStructs
import VerifiedCC.C.SemTestsFloatFrontend
import VerifiedCC.C.VolChecks
import VerifiedCC.IR.Instr.LoadV

/-!
# Tests: a character read of a never-written byte (the indeterminate-read fix, C1)

docs/design/CHOICE-ORACLE.md, section 9; #267. A character read of a
never-written byte of an object that is not `register`-like picks the
byte and writes it back (`Mem.LoadChar.pick`): the read is an unspecified
value, and later reads agree. A `register`-like object's byte stored as
`.undef` still reads as `.undef` (C17 6.3.2.1p2), as does a `_Bool`'s and a
fragment of a pointer into a block that does not exist. A wider integer
read of such an object picks its never-written bytes too (`Mem.LoadV.wide`,
#574: `int_read_picks`, `int_read_is_pick`); of a `register`-like one it
still reads the partly indeterminate `.mixed`.
`RedUB.picked` makes a redex undefined when some pick of the bytes it reads
leaves it no step, and only through the bytes the redex reads.
-/

namespace VerifiedCC.C.SemTestsIndet

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTests (T intTy ctxA blk0 mem1 plusNode fixTy fxQ fxInt fxChar fxBytes)
open VerifiedCC.C.SemTestsFloatFrontend (parse)

def ucTy : QualType := .mk (.int .uchar) {} none
def scTy : QualType := .mk (.int .schar) {} none

/-- A never-written object of 4 bytes, not `register`-like (block 0). -/
def uBlk : Block := blk0 fxInt 4 4 (.object true) .unit none false .undef
def uMem : Mem := mem1 uBlk
/-- The same object, `register`-like. -/
def rBlk : Block := { uBlk with regLike := true }
def rMem : Mem := mem1 rBlk
/-- `unsigned char c`, `register`-like, never written (block 0). -/
def cBlk : Block := { blk0 (fixTy ucTy) 1 1 (.object true) .unit none false .undef with regLike := true }
def cMem : Mem := mem1 cBlk
/-- `struct S { unsigned char a, c; } s`, `register`-like, never written
(block 0): `s.c` at offset 1. -/
def sComp : Composite :=
  { tag := some "S", isUnion := false, size := 2, align := 1, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "a", type := ucTy, offset := 0, align := 1 }, { name := some "c", type := ucTy, offset := 1, align := 1 }] }
def sBlk : Block :=
  { blk0 (.declared { target := .x86_64_linux, unit := 0, comps := #[sComp], enums := #[], type := .mk (.composite 0) {} none })
      2 1 (.object true) .unit none false .undef with regLike := true }
def sMem : Mem := mem1 sBlk
/-- `uMem` once byte 0 is picked as `x`. -/
def pickMem (x : BitVec 8) : Mem := uMem.update 0 (Mem.setBytes uBlk 0 [.int x])

theorem uLoad (s : Bool) : uMem.Load (.int 1 s) 1 (.blk 0 0 .whole) 0 0 uMem .undef :=
  .mk (.blk rfl rfl rfl (by cases s <;> decide) (fun _ _ => Nat.mod_one _)) rfl
    (.indet (by simp) (by simp) (.other (fun _ _ h => by cases h) .nil) rfl)

theorem rLoad (s : Bool) : rMem.Load (.int 1 s) 1 (.blk 0 0 .whole) 0 0 rMem .undef :=
  .mk (.blk rfl rfl rfl (by cases s <;> decide) (fun _ _ => Nat.mod_one _)) rfl
    (.indet (by simp) (by simp) (.other (fun _ _ h => by cases h) .nil) rfl)

/-- `c`'s byte reads as `.undef` (as `regLike_read`, below). -/
theorem cRead : cMem.LoadV (.int 1 false) 1 (.blk 0 0 .whole) 0 0 cMem .undef :=
  .char (.regLike (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
    (.indet (by simp) (by simp) (.other (fun _ _ h => by cases h) .nil) rfl)) rfl rfl)

/-! ### The read picks, and the pick is kept -/

/-- **A character read of a never-written byte picks it**, as any `x`,
and writes it back. -/
theorem pick_read (s : Bool) (x : BitVec 8) :
    uMem.LoadV (.int 1 s) 1 (.blk 0 0 .whole) 0 0 (pickMem x) (.int (intOfBytes s [x])) :=
  .char (.pick (uLoad s) rfl rfl rfl)

/-- Every character `Load` of `uMem`'s byte 0 reads `.undef` and changes
nothing. -/
theorem uLoad_inv {s : Bool} {b off : Nat} {m' : Mem} {v : Val}
    (h : uMem.Load (.int 1 s) 1 (.blk 0 0 .whole) b off m' v) : b = 0 ∧ off = 0 ∧ m' = uMem ∧ v = .undef := by
  cases h with
  | mk hr hb hd =>
    cases hr
    simp only [uMem, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
    have hg : Mem.getBytes uBlk 0 (Chunk.int 1 s).size = [.undef] := by
      simp [Mem.getBytes, uBlk, blk0, Chunk.size]
    cases hd with
    | int _ hi => rw [hg] at hi; simp [Mem.intBytes, Mem.intByte] at hi
    | indet _ _ he _ =>
      rw [hg] at he
      cases he with
      | other _ he => cases he; exact ⟨rfl, rfl, rfl, by simp [Chunk.isByte, Chunk.size]⟩

/-- **Every character read of it is a pick**: never `.undef`. -/
theorem read_is_pick {s : Bool} {m' : Mem} {v : Val}
    (h : uMem.LoadV (.int 1 s) 1 (.blk 0 0 .whole) 0 0 m' v) : ∃ x, m' = pickMem x ∧ v = .int (intOfBytes s [x]) := by
  cases h with
  | other hc _ => exact absurd rfl (hc s)
  | wide hw => simp [Chunk.wide] at hw
  | char h =>
    cases h with
    | load hl hv => exact absurd (uLoad_inv hl).2.2.2 hv
    | regLike _ hb hr => simp only [uMem, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [uBlk, blk0] at hr
    | undef _ hb hu => simp only [uMem, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb; exact absurd rfl hu
    | pick hl hb _ _ =>
      obtain ⟨-, -, rfl, -⟩ := uLoad_inv hl
      simp only [uMem, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
      exact ⟨_, rfl, rfl⟩

/-- **The pick is kept** (`buf[0] ^ buf[0]` is 0): a second character read
of the picked byte reads the same value, and changes nothing. -/
theorem pick_stable {s : Bool} {x : BitVec 8} {b off : Nat} {m'' : Mem} {v : Val}
    (h : (pickMem x).LoadV (.int 1 s) 1 (.blk 0 0 .whole) b off m'' v) : v = .int (intOfBytes s [x]) ∧ m'' = pickMem x := by
  have hg : Mem.getBytes (Mem.setBytes uBlk 0 [.int x]) 0 (Chunk.int 1 s).size = [.int x] := by
    simp [Mem.getBytes, Mem.setBytes, Chunk.size]
  have hld : ∀ {m' v'}, (pickMem x).Load (.int 1 s) 1 (.blk 0 0 .whole) b off m' v' →
      b = 0 ∧ off = 0 ∧ m' = pickMem x ∧ v' = .int (intOfBytes s [x]) := by
    intro m' v' hl
    cases hl with
    | mk hr hb hd =>
      cases hr
      simp only [pickMem, Mem.update, uMem, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
      cases hd with
      | int he hi =>
        rw [hg] at he hi
        cases he with
        | other _ he => cases he; simp [Mem.intBytes, Mem.intByte] at hi; subst hi; exact ⟨rfl, rfl, rfl, rfl⟩
      | indet _ _ he hi =>
        rw [hg] at he hi
        cases he with
        | other _ he => cases he; simp [Mem.intBytes, Mem.intByte] at hi
  cases h with
  | other hc _ => exact absurd rfl (hc s)
  | wide hw => simp [Chunk.wide] at hw
  | char h =>
    cases h with
    | load hl _ => obtain ⟨-, -, rfl, rfl⟩ := hld hl; exact ⟨rfl, rfl⟩
    | regLike hl _ _ | undef hl _ _ | pick hl _ _ _ => cases (hld hl).2.2.2

/-- **So two reads of the byte agree**, whatever the first picked. -/
theorem reads_agree {s : Bool} {m₁ m₂ : Mem} {v₁ v₂ : Val}
    (h₁ : uMem.LoadV (.int 1 s) 1 (.blk 0 0 .whole) 0 0 m₁ v₁) (h₂ : m₁.LoadV (.int 1 s) 1 (.blk 0 0 .whole) 0 0 m₂ v₂) :
    v₁ = v₂ := by
  obtain ⟨x, rfl, rfl⟩ := read_is_pick h₁
  exact (pick_stable h₂).1.symm

/-! ### What still reads as indeterminate -/

/-- **A `register`-like object's byte reads as `.undef`** (C17 6.3.2.1p2):
the read is not a pick. -/
theorem regLike_read (s : Bool) : rMem.LoadV (.int 1 s) 1 (.blk 0 0 .whole) 0 0 rMem .undef :=
  .char (.regLike (rLoad s) rfl rfl)

theorem regLike_read_only {s : Bool} {m' : Mem} {v : Val}
    (h : rMem.LoadV (.int 1 s) 1 (.blk 0 0 .whole) 0 0 m' v) : v = .undef := by
  have hld : ∀ {m' v'}, rMem.Load (.int 1 s) 1 (.blk 0 0 .whole) 0 0 m' v' → v' = .undef := by
    intro m' v' hl
    cases hl with
    | mk hr hb hd =>
      cases hr
      simp only [rMem, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
      cases hd with
      | int _ hi => simp [Mem.getBytes, rBlk, uBlk, blk0, Mem.intBytes, Mem.intByte, Chunk.size] at hi
      | indet => simp [Chunk.isByte, Chunk.size]
  cases h with
  | other hc _ => exact absurd rfl (hc s)
  | wide hw => simp [Chunk.wide] at hw
  | char h =>
    cases h with
    | load hl hv => exact absurd (hld hl) hv
    | regLike | undef => rfl
    | pick _ hb hr _ => simp only [rMem, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [rBlk] at hr

/-- An object whose bytes are a fragment of a pointer to no live object
(block 5 does not exist). -/
def fBlk : Block := blk0 fxInt 4 4 (.object true) .unit none false (.frag (.blk 5 0 .whole) 0)
def fMem : Mem := mem1 fBlk

theorem fNotLive : ¬ Mem.LivePtr fMem (fMem.norm (.blk 5 0 .whole)) := by
  simp [Mem.LivePtr, Mem.norm, Mem.isAlive, fMem, mem1]

/-- **A fragment of a pointer into a missing block is no never-written
byte**: its character read is `Load`'s (`.undef`), not a pick. The
fixture's block 5 does not exist (a fragment of `.addr 0`, by contrast,
reads as a zero byte); a fragment of a pointer into a dead block is
`SemTestsLostFrag`'s (`Mem.intByte`, the indeterminate-read fix's C2). -/
theorem frag_read (s : Bool) : fMem.LoadV (.int 1 s) 1 (.blk 0 0 .whole) 0 0 fMem .undef :=
  .char (.undef (.mk (.blk rfl rfl rfl (by cases s <;> decide) (fun _ _ => Nat.mod_one _)) rfl
    (.indet (by simp) (by simp) (.fragDead fNotLive (.none rfl) .nil)
      (by simp [Mem.intBytes, Mem.intByte, Mem.getBytes, Mem.fragAddr, Mem.norm, fBlk, blk0, fMem, mem1, Chunk.size])))
    rfl (by simp [fBlk, blk0]))

theorem frag_read_only {s : Bool} {m' : Mem} {v : Val}
    (h : fMem.LoadV (.int 1 s) 1 (.blk 0 0 .whole) 0 0 m' v) : v = .undef := by
  have hg : Mem.getBytes fBlk 0 (Chunk.int 1 s).size = [.frag (.blk 5 0 .whole) 0] := by
    simp [Mem.getBytes, fBlk, blk0, Chunk.size]
  have hld : ∀ {m' v'}, fMem.Load (.int 1 s) 1 (.blk 0 0 .whole) 0 0 m' v' → v' = .undef := by
    intro m' v' hl
    cases hl with
    | mk hr hb hd =>
      cases hr
      simp only [fMem, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
      cases hd with
      | int he hi =>
        rw [hg] at he hi
        cases he with
        | fragLive hl => exact absurd hl fNotLive
        | fragDead _ hd he =>
          change Mem.RevealDead fMem (.blk 5 0 .whole) _ at hd
          cases hd with
          | known hb => simp [fMem, mem1] at hb
          | fresh hb => simp [fMem, mem1] at hb
          | other hne => exact absurd rfl (hne _ _ _)
          | none =>
            cases he
            simp [Mem.intBytes, Mem.intByte, Mem.fragAddr, Mem.norm, fMem, mem1] at hi
        | other hne => exact absurd rfl (hne _ _)
      | indet => simp [Chunk.isByte, Chunk.size]
  cases h with
  | other hc _ => exact absurd rfl (hc s)
  | wide hw => simp [Chunk.wide] at hw
  | char h =>
    cases h with
    | load hl hv => exact absurd (hld hl) hv
    | regLike | undef => rfl
    | pick _ hb _ hu => simp only [fMem, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [fBlk, blk0] at hu

/-- **A `_Bool`'s read is unchanged**: `.undef`, not a pick (`_Bool` has
non-value representations; its read does not pick, `Chunk.picks`). -/
theorem bool_read_undef : uMem.LoadV .bool 1 (.blk 0 0 .whole) 0 0 uMem .undef :=
  .other (by simp) (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
    (.indet (by simp) (by simp) (.other (fun _ _ h => by cases h) .nil) rfl)) (fun h => by cases h)

theorem bool_read_only {m' : Mem} {v : Val} (h : uMem.LoadV .bool 1 (.blk 0 0 .whole) 0 0 m' v) : v = .undef := by
  cases h with
  | wide hw => simp [Chunk.wide] at hw
  | other _ hl =>
    cases hl with
    | mk hr hb hd =>
      cases hr
      simp only [uMem, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
      cases hd with
      | bool _ hi => simp [Mem.getBytes, uBlk, blk0, Mem.intBytes, Mem.intByte, Chunk.size] at hi
      | indet => rfl

/-- `uMem` once the four bytes of the `int` at block 0 are picked as `xs`. -/
def pick4Mem (xs : List (BitVec 8)) : Mem :=
  uMem.update 0 (Mem.setBytes uBlk 0 (Mem.fillUndef (Mem.getBytes uBlk 0 4) xs))

theorem pick4_bytes (a b c d : BitVec 8) :
    Mem.getBytes (Mem.setBytes uBlk 0 (Mem.fillUndef (Mem.getBytes uBlk 0 4) [a, b, c, d])) 0 4 =
      [.int a, .int b, .int c, .int d] := rfl

/-- The `Load` of the never-written `int`: its bytes, `.mixed`. -/
theorem int_load_mixed :
    uMem.Load (.int 4 true) 1 (.blk 0 0 .whole) 0 0 uMem (.mixed [.undef, .undef, .undef, .undef]) :=
  .mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
    (.indet (by simp) (by simp)
      (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h)
        (.other (fun _ _ h => by cases h) .nil))))
      (by simp [Mem.intBytes, Mem.intByte, Mem.getBytes, uBlk, blk0, Chunk.size,
        show List.range 4 = [0, 1, 2, 3] from rfl]))

/-- **A wider read picks too** (#574, C17 6.2.6.1p5: `int` has no trap
representation here): an `int` of never-written bytes reads as the
integer of any four picked bytes, which are written back. -/
theorem int_read_picks (a b c d : BitVec 8) :
    uMem.LoadV (.int 4 true) 1 (.blk 0 0 .whole) 0 0 (pick4Mem [a, b, c, d]) (.int (intOfBytes true [a, b, c, d])) :=
  .wide (xs := [a, b, c, d]) rfl int_load_mixed rfl (.mk rfl rfl rfl ⟨0, by simp, rfl⟩)
    (.mk (.blk rfl rfl rfl (by simp [Mem.setBytes, uBlk, blk0, Chunk.size]) (fun _ _ => Nat.mod_one _)) rfl
      (by show Mem.Decode _ _ (Mem.getBytes (Mem.setBytes uBlk 0 (Mem.fillUndef (Mem.getBytes uBlk 0 4) [a, b, c, d])) 0 4) _ _
          rw [pick4_bytes]
          exact .int (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h)
            (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) .nil)))) rfl))

/-- ... and **every read of it is a pick**: an integer, never `.mixed`. -/
theorem int_read_is_pick {m' : Mem} {v : Val} (h : uMem.LoadV (.int 4 true) 4 (.blk 0 0 .whole) 0 0 m' v) :
    ∃ xs, xs.length = 4 ∧ m' = pick4Mem xs ∧ v = .int (intOfBytes true xs) := by
  obtain ⟨xs, hx, hl⟩ := h.wide_inv (blk := uBlk) (i := 0) rfl rfl rfl (by decide) rfl
  match xs, hx with
  | [a, b, c, d], _ =>
    refine ⟨[a, b, c, d], rfl, ?_⟩
    cases hl with
    | mk hr hb hd =>
      cases hr
      simp only [Mem.update, ↓reduceIte, Option.some.injEq] at hb; subst hb
      rw [show (Chunk.int 4 true).size = 4 from rfl, pick4_bytes] at hd
      cases hd with
      | int he hi =>
        cases he with | other _ he => cases he with | other _ he => cases he with | other _ he =>
        cases he with | other _ he =>
        cases he
        simp [Mem.intBytes, Mem.intByte] at hi; subst hi; exact ⟨rfl, rfl⟩
      | indet _ _ _ hi => simp [Mem.intBytes, Mem.intByte] at hi

/-! ### Only the redex's own read: `RedUB.picked` -/

def lc (t : QualType) : Ast.Expr := .mk (.var (.local "c")) t .lvalue default
def rvI : Ast.Expr := .mk (.intConst 0) intTy .rvalue default
def intMax : Int := 2147483647

/-- `c += INT_MAX` with `c` an `unsigned char`: `c` promotes to `int`. -/
def rvMax : Ast.Expr := .mk (.intConst intMax) intTy .rvalue default
def caN : ExprNode := .compoundAssign .add (.signed 32) (lc ucTy) rvMax intTy .usualArith .assign false
def caR : RExpr := .op caN ucTy [.loc (.blk 0 0 .whole) [], .val (.int intMax) []]

/-- With `c` picked as 1, `1 + INT_MAX` overflows `int`: no step. -/
theorem caR_no_step_at1 : ¬ ∃ r' m', Red ctxA caR (pickMem 1) r' m' := by
  rintro ⟨_, _, h₀⟩
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _ h₀
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | compound _ hacc _ hl hc₁ hk har =>
    have : accessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lc ucTy).ty = some (.int 1 false, 1) := rfl
    rw [this] at hacc; cases hacc
    obtain ⟨rfl, -⟩ := pick_stable hl
    cases hc₁ with
    | int _ _ hdst =>
      cases hdst
      simp [arithIntOf] at hk; obtain ⟨rfl, rfl⟩ := hk
      have hov : intArith .add true 32 (convInt ctxA.L.target .int (intOfBytes false [1])) intMax = none := by decide
      rw [hov] at har; cases har
    | _ => contradiction
  | fcompound _ _ _ _ _ hf => simp [arithFltOf] at hf

/-- **`c += INT_MAX` on a never-written `c` is undefined** (`RedUB.picked`):
in the execution that picks 1 the sum overflows (C17 6.5p5). -/
theorem caR_picked_ub : RedUB ctxA caR uMem :=
  .picked (xs := [1]) .refl ⟨_, _, .int 1 false, 1, rfl, rfl, rfl, rfl, .blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)⟩
    (.mk rfl rfl rfl ⟨0, by decide, rfl⟩) ⟨by simp [RExpr.done], rfl, rfl, .inl ⟨rfl, ⟨_, rfl⟩, _, rfl⟩⟩ caR_no_step_at1

theorem noConflict_nil_left (g : Footprint) : NoConflict [[], g] := by
  intro i j f g' hij hf hg ⟨x, hx, y, hy, _⟩
  match i, j with
  | 0, _ => cases hf; simp at hx
  | 1, 0 => cases hg; simp at hy
  | 1, 1 => exact hij rfl
  | _ + 2, _ => simp at hf
  | 1, _ + 2 => simp at hg

/-- **...and in the execution that picks 0 it steps**: `0 + INT_MAX`
fits `int`, and its conversion to `unsigned char` stores 255 (C17
6.3.1.3p2), so `RedUB.picked` is about the failing pick only. -/
theorem caR_steps_at0 : ∃ fp m', Red ctxA caR uMem (.val (.int 255) fp) m' ∧
    (m'.blocks 0).map (·.contents 0) = some (.int 255) := by
  refine ⟨_, _, .compound (c := .int 1 false) (al := 1) (b := 0) (off := 0) (s := true) (w := 32) (x := .int 0) (a := 0)
    (z := intMax) (z' := .int 255) (m₂ := pickMem 0) (m₃ := pickMem 0)
    rfl rfl ⟨noConflict_nil_left _, by simp [Conflict]⟩ (pick_read false 0) ?_ rfl (by decide) ?_
    (.mk (blk := Mem.setBytes uBlk 0 [.int 0]) (.blk (blk := Mem.setBytes uBlk 0 [.int 0]) ?_ rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) ?_ (by writable_bytes) rfl)
    (by simp [WriteClash]), ?_⟩
  · exact .int (k₂ := .int) (.inr (.inl rfl)) rfl rfl
  · exact .int (k₂ := .uchar) (.inr (.inr (.inr (.inl rfl)))) rfl rfl
  · rfl
  · rfl
  · simp [Mem.update, Mem.commit, Mem.setBytes, pickMem, uMem, mem1, uBlk, blk0]; decide

/-- **The byte `c += INT_MAX` reads is `c`'s own**, block 0 at offset 0:
`RedUB.picked` cannot judge it over a pick of any other byte, or of
more than its one byte. -/
theorem caR_reads_only {es : Array EnumInfo} {b off n : Nat} (h : RedReadsPick T es uMem caR b off n) : b = 0 ∧ off = 0 ∧ n = 1 := by
  obtain ⟨t, p, c, al, ht, ha, -, hn, hr⟩ := h
  simp only [readTarget, caR] at ht
  obtain ⟨rfl, rfl⟩ := ht
  have : accessOf T es (lc ucTy).ty = some (.int 1 false, 1) := rfl
  rw [this] at ha; cases ha
  cases hr with
  | blk => exact ⟨rfl, rfl, hn.symm⟩

/-- **The early read of a compound assignment does not hold a
never-written byte** (`Red.compoundRead` reads by `Mem.LoadV`, and a
pick changes the memory): in `c += r` with `r` still being evaluated,
`c` is read when the compound steps (C17 6.5.16.2p3: the read is part of
the compound's evaluation), so that a character read in `r` of the same
byte (`a[0] += INT_MAX - a[0]`) and the compound's read agree, by C1's
stable pick (`Mem.LoadChar.pick`, `c17-145`). -/
theorem early_read_not_held (r : RExpr) (bs : List AByte) (m' : Mem) :
    ¬ Red ctxA (.op caN ucTy [.loc (.blk 0 0 .whole) [], r]) uMem (.op caN ucTy [.loc (.blk 0 0 .whole) [], r, .val (.agg bs) []]) m' := by
  intro h
  cases h with
  | compoundRead hl _ ha _ _ _ hld he _ _ =>
    simp only [compoundLhs, caN, Option.some.injEq] at hl; subst hl
    have : accessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lc ucTy).ty = some (.int 1 false, 1) := rfl
    rw [this] at ha; cases ha
    cases hld with
    | other hc _ => exact hc false rfl
    | wide hw => simp [Chunk.wide] at hw
    | char hc =>
      cases hc with
      | load hl hv => exact hv (uLoad_inv hl).2.2.2
      | regLike hl hb hr =>
        obtain ⟨rfl, -⟩ := uLoad_inv hl
        simp only [uMem, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [uBlk, blk0] at hr
      | undef hl hb hu =>
        obtain ⟨rfl, rfl, -⟩ := uLoad_inv hl
        simp only [uMem, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb; exact hu rfl
      | pick hl hb _ _ =>
        obtain ⟨rfl, rfl, rfl, -⟩ := uLoad_inv hl
        simp only [uMem, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
        have := congrArg (fun m : Mem => (m.blocks 0).map (·.contents 0)) he
        simp [Mem.update, Mem.setBytes, uMem, mem1, uBlk, blk0] at this

/-- `INT_MAX + 0`, of values: it reads no object. -/
def sumR : RExpr := .op plusNode intTy [.val (.int intMax) [], .val (.int 0) []]

/-- **A pick of a byte the redex does not read makes nothing undefined**
(`uc = buf[0]; x = INT_MAX + 0;`): `RedUB.picked` asks for the redex's own
read at a chunk that picks, and `INT_MAX + 0` reads no object, whatever the memory. -/
theorem sumR_reads_no_char {es : Array EnumInfo} (m : Mem) (b off n : Nat) : ¬ RedReadsPick T es m sumR b off n := by
  rintro ⟨_, _, _, _, ht, -⟩
  cases ht

theorem sumR_not_picked (m : Mem) :
    ¬ ∃ m₀ b off xs m₁, Mem.RevealMore m m₀ ∧ RedReadsPick ctxA.L.target (ctxA.L.enums ctxA.act.unit) m₀ sumR b off (List.length xs) ∧
      Mem.PickAt m₀ b off xs m₁ :=
  fun ⟨_, _, _, _, _, _, hr, _⟩ => sumR_reads_no_char _ _ _ _ hr

/-- **So `INT_MAX + 0` is defined beside a never-written character
object**: in `uMem`, whose byte a character read would pick, no rule
makes it undefined. -/
theorem sumR_not_ub : ¬ RedUB ctxA sumR uMem := by
  intro h
  cases h with
  | picked _ hc => obtain ⟨_, _, _, _, ht, -⟩ := hc; cases ht
  | placed _ _ hn =>
    refine hn ⟨.val (.int intMax) [], _, .arith (r := intMax) rfl ?_ (by decide)⟩
    rintro i j f - - hf - ⟨x, hx, -⟩
    have hf' := List.mem_of_getElem? hf
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hf'
    subst hf'; cases hx
  | _ => (try cases ‹BFRedex _ _ _›) <;> simp_all [NullptrRedex, vaAccessed, accessed, sumR, plusNode]

/-- Revealing addresses in a one-block memory only fixes that block's
address (as `SemTestsComplex.revealMore_one`). -/
theorem revealMore_one {blk : Block} {m₁ : Mem} (h : Mem.RevealMore (mem1 blk) m₁) :
    ∃ o, m₁ = mem1 { blk with addr := o } := by
  generalize hm : mem1 blk = m at h
  induction h generalizing blk with
  | refl => subst hm; exact ⟨blk.addr, rfl⟩
  | @step m m₁ m₂ b a hr _ ih =>
    subst hm
    cases hr with
    | known => exact ih rfl
    | fresh hb _ _ _ =>
      by_cases h0 : b = 0
      · subst h0
        simp only [mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
        obtain ⟨o, rfl⟩ := ih (blk := { blk with addr := some a }) (by
          simp only [mem1, Mem.update, Mem.mk.injEq, and_true]; funext b'; split <;> simp_all)
        exact ⟨o, rfl⟩
      · simp [mem1, h0] at hb
  | dead hr _ ih =>
    subst hm
    cases hr with
    | @fresh b _ _ _ a hb _ _ _ =>
      by_cases h0 : b = 0
      · subst h0
        simp only [mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
        obtain ⟨o, rfl⟩ := ih (blk := { blk with addr := some a }) (by
          simp only [mem1, Mem.update, Mem.mk.injEq, and_true]; funext b'; split <;> simp_all)
        exact ⟨o, rfl⟩
      · simp [mem1, h0] at hb
    | _ => exact ih rfl

def boolTy : QualType := .mk (.int .bool) {} none
/-- A `_Bool` read of the never-written byte. -/
def bR : RExpr := .op (.conv .lvalue (lc boolTy) false false []) boolTy [.loc (.blk 0 0 .whole) []]

theorem bR_steps (o : Option Nat) : ∃ r' m', Red ctxA bR (mem1 { uBlk with addr := o }) r' m' :=
  ⟨_, _, .load (c := .bool) (al := 1) rfl rfl
    (.other (by intro _ h; cases h) (.mk (.blk rfl rfl rfl (by simp [uBlk, blk0, Chunk.size]) (fun _ _ => Nat.mod_one _)) rfl
      (.indet (by simp) (by simp) (.other (fun _ _ h => by cases h) .nil) rfl)) (fun h => by cases h))
    (by simp [WriteClash])⟩

/-- **A pick is of the byte the redex reads as a character**: a `_Bool`
read of the never-written byte is defined (it reads `.undef`), though
the byte picked as 2 would leave it no step (no `Decode.bool` rule):
`RedUB.picked` asks for a read at a chunk that picks (`RedReadsPick`,
`Chunk.picks`), which `_Bool`'s is not. -/
theorem bR_not_ub : ¬ RedUB ctxA bR uMem := by
  intro h
  cases h with
  | placed hm _ hn => obtain ⟨o, rfl⟩ := revealMore_one hm; exact hn (bR_steps o)
  | picked _ hc => obtain ⟨_, _, _, _, ht, ha, hpc, -⟩ := hc; cases ht; cases ha; cases hpc
  | volCplxLoad _ hc => cases hc
  | nullptrAccess hn => cases hn.2
  | volAgg ha _ _ hc => simp only [accessed, bR, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨-, rfl, -⟩ := ha; cases hc
  | volObj ha _ _ _ _ hb ht _ =>
    simp only [accessed, bR, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨-, -, rfl⟩ := ha
    simp only [uMem, mem1] at hb; split at hb <;> simp only [Option.some.injEq, reduceCtorEq] at hb; subst hb
    simp only [VolTouch, Option.bind_some, show namedObj ctxA (lc boolTy) = none from rfl] at ht
    exact absurd ht (Block.not_volBits_of_volFree (by decide) _ _ _)
  | _ => (try cases ‹BFRedex _ _ _›) <;> simp_all [vaAccessed, bR, lc, boolTy]

/-- The read of `c` itself (`uc = c`'s read): the load steps whatever the
pick, so `RedUB.picked` does not make it undefined. -/
def ldR : RExpr := .op (.conv .lvalue (lc ucTy) false false []) ucTy [.loc (.blk 0 0 .whole) []]

theorem ldR_steps (x : BitVec 8) :
    Red ctxA ldR uMem (.val (.int (intOfBytes false [x])) [⟨false, 0, 0, 1, false, false, lvRepr (lc ucTy), touchKind (.int 1 false) (lc ucTy)⟩])
      (pickMem x) :=
  .load (c := .int 1 false) (al := 1) rfl rfl (pick_read false x) (by simp [WriteClash])

/-- `ldR` steps in any memory whose block 0 is a live object with an
integer byte 0. -/
theorem ldR_steps_int {m : Mem} {blk : Block} {x : BitVec 8} (hb : m.blocks 0 = some blk) (ha : blk.alive = true)
    (ho : blk.isObject = true) (hs : 1 ≤ blk.size) (hc : blk.contents 0 = .int x) : ∃ r' m', Red ctxA ldR m r' m' := by
  have hg : Mem.getBytes blk 0 (Chunk.int 1 false).size = [.int x] := by simp [Mem.getBytes, hc, Chunk.size]
  have hd : Mem.Decode m (.int 1 false) (Mem.getBytes blk 0 (Chunk.int 1 false).size) m
      (.int (intOfBytes false [x])) := by
    rw [hg]; exact .int (.other (fun _ _ h => by cases h) .nil) rfl
  exact ⟨_, _, .load (c := .int 1 false) (al := 1) rfl rfl
    (.char (.load (.mk (.blk hb ha ho (by simpa [Chunk.size] using hs) (fun _ _ => Nat.mod_one _)) hb hd)
      (by simp)))
    (by simp [WriteClash])⟩

/-- ... and in any whose block 0 is a live object, not `register`-like,
with a never-written byte 0 (the read picks). -/
theorem ldR_steps_pick {m : Mem} {blk : Block} (hb : m.blocks 0 = some blk) (ha : blk.alive = true)
    (ho : blk.isObject = true) (hs : 1 ≤ blk.size) (hr : blk.regLike = false) (hc : blk.contents 0 = .undef) :
    ∃ r' m', Red ctxA ldR m r' m' := by
  have hg : Mem.getBytes blk 0 (Chunk.int 1 false).size = [.undef] := by simp [Mem.getBytes, hc, Chunk.size]
  have hd : Mem.Decode m (.int 1 false) (Mem.getBytes blk 0 (Chunk.int 1 false).size) m .undef := by
    rw [hg]; exact .indet (by simp) (by simp) (.other (fun _ _ h => by cases h) .nil) rfl
  exact ⟨_, _, .load (c := .int 1 false) (al := 1) rfl rfl
    (.char (.pick (x := 0) (.mk (.blk hb ha ho (by simpa [Chunk.size] using hs) (fun _ _ => Nat.mod_one _)) hb hd)
      hb hr hc))
    (by simp [WriteClash])⟩

/-- **So the read of a never-written `c` is defined**: no rule, the pick's
`RedUB.picked` included, makes it undefined. -/
theorem ldR_not_ub : ¬ RedUB ctxA ldR uMem := by
  intro h
  cases h with
  | placed hm _ hn =>
    obtain ⟨o, rfl⟩ := revealMore_one hm
    exact hn (ldR_steps_pick rfl rfl rfl (by simp [uBlk, blk0]) rfl rfl)
  | @picked _ _ _ _ _ xs _ hm hc hp _ hn =>
    obtain ⟨o, rfl⟩ := revealMore_one hm
    obtain ⟨_, _, _, _, ht, ha, -, hsz, hr⟩ := hc
    cases ht; cases ha; cases hr
    obtain ⟨y, rfl⟩ : ∃ y, xs = [y] := by
      match xs, hsz with
      | [y], _ => exact ⟨y, rfl⟩
    cases hp with
    | mk hb ha _ _ =>
      simp only [mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
      exact hn (ldR_steps_int (x := y) rfl ha rfl (by simp [Mem.setBytes, uBlk, blk0])
        (by simp [Mem.setBytes, Mem.fillUndef, Mem.getBytes, uBlk, blk0]))
  | volCplxLoad _ hc => cases hc
  | nullptrAccess hn => cases hn.2
  | volAgg ha _ _ hc => simp only [accessed, ldR, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨-, rfl, -⟩ := ha; cases hc
  | volObj ha _ _ _ _ hb ht _ =>
    simp only [accessed, ldR, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨-, -, rfl⟩ := ha
    simp only [uMem, mem1] at hb; split at hb <;> simp only [Option.some.injEq, reduceCtorEq] at hb; subst hb
    simp only [VolTouch, Option.bind_some, show namedObj ctxA (lc ucTy) = none from rfl] at ht
    exact absurd ht (Block.not_volBits_of_volFree (by decide) _ _ _)
  | _ => (try cases ‹BFRedex _ _ _›) <;> simp_all [vaAccessed, ldR, lc, ucTy]

def rvI1 : Ast.Expr := .mk (.intConst 1) intTy .rvalue default

/-- **`c += 1` on a never-written `c` steps from the picked byte**: the
read picks 5, and 6 is stored (the fused step's success path). -/
def incR : RExpr := .op (.compoundAssign .add (.signed 32) (lc ucTy) rvI1 intTy .usualArith .assign false) ucTy
  [.loc (.blk 0 0 .whole) [], .val (.int 1) []]

theorem incR_steps : ∃ fp m', Red ctxA incR uMem (.val (.int 6) fp) m' ∧
    (m'.blocks 0).map (·.contents 0) = some (.int 6) := by
  refine ⟨_, _, .compound (c := .int 1 false) (al := 1) (b := 0) (off := 0) (s := true) (w := 32) (x := .int 5) (a := 5) (z := 6) (z' := .int 6)
    (m₂ := pickMem 5) (m₃ := pickMem 5)
    rfl rfl ⟨noConflict_nil_left _, by simp [Conflict]⟩ (pick_read false 5) ?_ rfl (by decide) ?_
    (.mk (blk := Mem.setBytes uBlk 0 [.int 5]) (.blk (blk := Mem.setBytes uBlk 0 [.int 5]) ?_ rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) ?_ (by writable_bytes) rfl)
    (by simp [WriteClash]), ?_⟩
  · exact .int (k₂ := .int) (.inr (.inl rfl)) rfl rfl
  · exact .int (k₂ := .uchar) (.inr (.inr (.inr (.inl rfl)))) rfl rfl
  · rfl
  · rfl
  · simp [Mem.update, Mem.commit, Mem.setBytes, pickMem, uMem, mem1, uBlk, blk0]; decide

/-- `++c`, `c` an `unsigned char`, promoting to `int`. -/
def preIncR : RExpr := .op (.incDec true true (lc ucTy) (.signed 32) intTy false) ucTy [.loc (.blk 0 0 .whole) []]

/-- **`++c` on a never-written `c` steps from the picked byte**
(`Red.incDec` reads by `Mem.LoadV`): the read picks 255, `255 + 1` is
256 in `int`, and its conversion to `unsigned char` stores and yields 0
(C17 6.5.3.1p2, 6.3.1.3p2). -/
theorem preIncR_steps : ∃ fp m', Red ctxA preIncR uMem (.val (.int 0) fp) m' ∧
    (m'.blocks 0).map (·.contents 0) = some (.int 0) := by
  refine ⟨_, _, .incDec (pre := true) (inc := true) (l := lc ucTy) (kl := .uchar) (kc := .int) (fp := [])
    (c := .int 1 false) (al := 1) (b := 0) (off := 0) (s := true) (w := 32) (x := 255) (r := 256)
    (m₁ := pickMem 255)
    rfl rfl rfl rfl rfl (pick_read false 255) (by decide)
    (.mk (blk := Mem.setBytes uBlk 0 [.int 255]) (.blk (blk := Mem.setBytes uBlk 0 [.int 255]) ?_ rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) ?_ (by writable_bytes) rfl)
    (by simp [WriteClash]), ?_⟩
  · rfl
  · rfl
  · simp [Mem.update, Mem.commit, Mem.setBytes, pickMem, uMem, mem1, uBlk, blk0]; decide

/-- **A `register`-like object's character read steps, as `.undef`**
(`Red.load`, `LoadChar.regLike`), changing nothing, so the value can be
copied or discarded (`c17-2`): `unsigned char y = x;` reaches its store. -/
theorem regLike_load_steps :
    Red ctxA ldR cMem (.val .undef [⟨false, 0, 0, 1, false, false, lvRepr (lc ucTy), touchKind (.int 1 false) (lc ucTy)⟩])
      cMem :=
  .load (c := .int 1 false) (al := 1) rfl rfl (cRead) (by simp [WriteClash])

/-- `ldR` steps as a `register`-like read in `cMem` placed anywhere. -/
theorem ldR_steps_regLike (o : Option Nat) : ∃ r' m', Red ctxA ldR (mem1 { cBlk with addr := o }) r' m' :=
  ⟨_, _, .load (c := .int 1 false) (al := 1) rfl rfl
    (.char (.regLike (.mk (.blk rfl rfl rfl (by simp [cBlk, blk0, Chunk.size]) (fun _ _ => Nat.mod_one _)) rfl
      (.indet (by simp) (by simp) (.other (fun _ _ h => by cases h) .nil) rfl)) rfl rfl))
    (by simp [WriteClash])⟩

/-- **No rule makes the `register`-like read undefined** (`c17-2`): it
steps in every placement, and its byte is no pick (`Mem.PickAt` asks
for an object that is not `register`-like), so neither `RedUB.placed`
nor `RedUB.picked` applies, and `Step.exprUBSome` has no `RedUB` to
take. -/
theorem regLike_ldR_not_ub : ¬ RedUB ctxA ldR cMem := by
  intro h
  cases h with
  | placed hm _ hn => obtain ⟨o, rfl⟩ := revealMore_one hm; exact hn (ldR_steps_regLike o)
  | picked hm hc hp _ _ =>
    obtain ⟨o, rfl⟩ := revealMore_one hm
    obtain ⟨_, _, _, _, ht, -, -, -, hr⟩ := hc
    cases ht; cases hr
    cases hp with
    | mk hb _ hr _ =>
      simp only [mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [cBlk] at hr
  | volCplxLoad _ hc => cases hc
  | nullptrAccess hn => cases hn.2
  | volAgg ha _ _ hc => simp only [accessed, ldR, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨-, rfl, -⟩ := ha; cases hc
  | volObj ha _ _ _ _ hb ht _ =>
    simp only [accessed, ldR, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨-, -, rfl⟩ := ha
    simp only [cMem, mem1] at hb; split at hb <;> simp only [Option.some.injEq, reduceCtorEq] at hb; subst hb
    simp only [VolTouch, Option.bind_some, show namedObj ctxA (lc ucTy) = none from rfl] at ht
    exact absurd ht (Block.not_volBits_of_volFree (by decide) _ _ _)
  | _ => (try cases ‹BFRedex _ _ _›) <;> simp_all [vaAccessed, ldR, lc, ucTy]

/-- The footprint of `ldR`'s read. -/
def ldFp : Footprint := [⟨false, 0, 0, 1, false, false, lvRepr (lc ucTy), touchKind (.int 1 false) (lc ucTy)⟩]

theorem ldR_noConflict : ¬ ExprConflict ldR := by
  rintro ⟨n, ty, kids, r', e', hp, i, j, ki, kj, hij, hi, hj, -⟩
  cases hp with
  | here =>
    have hi' := unseqKids_getElem? hi
    have hj' := unseqKids_getElem? hj
    match i, j with
    | 0, 0 => exact hij rfl
    | _ + 1, _ => simp at hi'
    | 0, _ + 1 => simp at hj'
  | kid hk hp' =>
    rcases List.mem_iff_getElem?.2 ⟨_, hk⟩ with _ | ⟨_, h⟩
    · cases hp'
    · cases h

/-- **`(void)c;` on a `register`-like `c` completes** (C17 6.3.2.1p2 as
`c17-2` refines it): the read steps to `.undef`, the discarded value ends
the statement, and the memory is unchanged. -/
theorem regLike_discard_steps (E : EnvSpec) (log : List Event) (k : Cont) :
    Step SemTests.L2 E log (.expr ldR .discard k SemTests.actA [] cMem) none (.expr (.val .undef ldFp) .discard k SemTests.actA [] cMem) ∧
    Step SemTests.L2 E log (.expr (.val .undef ldFp) .discard k SemTests.actA [] cMem) none (.stmt .null k SemTests.actA [] cMem) :=
  ⟨.exprStep ldR_noConflict (.of_plug (by rfl) .here) regLike_load_steps, .discardV⟩

/-- `c` (block 0, `register`-like, never written) and `d` (block 1, a
written byte 7, as on a second pass through its declaration). -/
def dBlk : Block := blk0 (fixTy ucTy) 1 1 (.object true) .unit none false (.int 7)
def rdMem : Mem :=
  { blocks := fun b => if b = 0 then some cBlk else if b = 1 then some dBlk else none, next := 2, clock := 1, retMasks := [], handoffViews := [],
    vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- **`unsigned char d = c;` copies the `.undef` it read** (`c17-2`): the
read of the `register`-like `c` steps to `.undef` with the memory as it
is, and `Step.initV` stores it over `d`'s written 7, so `d`'s byte is
`.undef` after it (6.8p3: a declaration reached again stores its
initialiser again). -/
theorem regLike_init_steps (E : EnvSpec) (log : List Event) (k : Cont) :
    Red ctxA ldR rdMem (.val .undef ldFp) rdMem ∧
    ∃ m', Step SemTests.L2 E log (.expr (.val .undef ldFp) (.init 1 0 ucTy) k SemTests.actA [] rdMem) none
      (.stmt .null k SemTests.actA [] m') ∧ (m'.blocks 1).map (·.contents 0) = some .undef :=
  ⟨.load (c := .int 1 false) (al := 1) rfl rfl
      (.char (.regLike (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
        (.indet (by simp) (by simp) (.other (fun _ _ h => by cases h) .nil) rfl)) rfl rfl))
      (by simp [WriteClash]),
   _, .initV (c := .int 1 false) (al := 1) rfl rfl
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl rfl),
    by simp [Mem.update, Mem.commit, Mem.setBytes, rdMem, dBlk, blk0, Chunk.size]⟩

/-- **A character member of a `register`-like aggregate reads as
`.undef`** (`c17-146`, less defined than C17, kept out by `slice.init`):
the case is the block's, so `s.c` (offset 1 of `sMem`'s block, `sBlk`) is no
pick, though 6.3.2.1p2 names the member, which cannot be declared
`register`. Pinned until a whole-object versus member read distinction
lifts it. -/
theorem regLike_member_read_only {s : Bool} {m' : Mem} {v : Val}
    (h : sMem.LoadV (.int 1 s) 1 (.blk 0 1 .whole) 0 1 m' v) : v = .undef := by
  have hld : ∀ {m' v'}, sMem.Load (.int 1 s) 1 (.blk 0 1 .whole) 0 1 m' v' → v' = .undef := by
    intro m' v' hl
    cases hl with
    | mk hr hb hd =>
      cases hr
      simp only [sMem, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
      cases hd with
      | int _ hi => simp [Mem.getBytes, sBlk, blk0, Mem.intBytes, Mem.intByte, Chunk.size] at hi
      | indet => simp [Chunk.isByte, Chunk.size]
  cases h with
  | other hc _ => exact absurd rfl (hc s)
  | wide hw => simp [Chunk.wide] at hw
  | char h =>
    cases h with
    | load hl hv => exact absurd (hld hl) hv
    | regLike | undef => rfl
    | pick _ hb hr _ => simp only [sMem, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [sBlk] at hr

/-- ... and the frontend leaves such a structure `register`-like:
`struct S { unsigned char c; } s; return s.c + 1;`. -/
def memberSrc : String :=
  "int f(void) {\n  struct S { unsigned char c; } s;\n  return s.c + 1;\n}\n"

theorem frontend_regLike_member : True := by
  run_tac do
    match parse memberSrc with
    | .error ids => throwError m!"rejected: {ids}"
    | .ok p => match p.functions.toList.find? (·.name == "f") with
      | some { body := some fb, .. } =>
        match fb.locals.toList.find? (·.source == "s") with
        | some lv => unless regLikeIn fb lv do throwError m!"s: not register-like"
        | none => throwError m!"no local s"
      | _ => throwError m!"no function f with a body"
  trivial

/-- `__typeof__((0, s.b))` of a 3-bit `unsigned` bit-field `b`: a bit-field
width type (`IntKind.bits`). -/
def bitsTy : QualType := .mk (.int (.bits false 3)) {} none

/-- **A bit-field width type has no access** (`chunkOf`): its storage
chunk would be `unsigned char`'s, whose character read picks any byte,
255 included, beyond the type's 7 (C17 6.2.6.1p3, 6.7.2.1p10). -/
theorem bits_no_access : accessOf T #[] bitsTy = none := rfl

/-- ... so the lvalue conversion of `c` has no step: never the pick of
255 at a type whose values are 0 to 7. -/
theorem bits_no_load (m : Mem) :
    ∀ r' m', ¬ Red ctxA (.op (.conv .lvalue (lc bitsTy) false false []) bitsTy [.loc (.blk 0 0 .whole) []]) m r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_)
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => simp_all [accessOf, chunkOf, bitsTy, lc, Expr.ty, QualType.ty]

/-- **A `const` object's never-written byte is picked too** (`const
unsigned char c; (void)&c; return c;`): the pick writes the byte back
into a read-only block, no store, so it is not refused as a write
(C17 6.7.3p6 forbids a modification, and the read makes none). -/
def kBlk : Block := blk0 (fixTy (fxQ .uchar { const := true })) 1 1 (.object false) .unit none false .undef
def kMem : Mem := mem1 kBlk

theorem const_pick (x : BitVec 8) :
    kMem.LoadV (.int 1 false) 1 (.blk 0 0 .whole) 0 0 (kMem.update 0 (Mem.setBytes kBlk 0 [.int x]))
      (.int (intOfBytes false [x])) :=
  .char (.pick (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
    (.indet (by simp) (by simp) (.other (fun _ _ h => by cases h) .nil) rfl)) rfl rfl rfl)

/-- Two bytes: byte 0 written (7), byte 1 never written. -/
def wBlk : Block := { blk0 (fxBytes 2) 2 2 (.object true) .unit none false .undef with
  contents := fun i => if i = 0 then .int 7 else .undef }
def wMem : Mem := mem1 wBlk

theorem wLoad1 (s : Bool) : wMem.Load (.int 1 s) 1 (.blk 0 1 .whole) 0 1 wMem .undef :=
  .mk (.blk rfl rfl rfl (by cases s <;> decide) (fun _ _ => Nat.mod_one _)) rfl
    (.indet (by simp) (by simp)
      (.other (fun _ _ h => by simp [wBlk, blk0] at h) .nil) rfl)

/-- **A pick at offset 1 writes offset 1 only**: the read of byte 1 picks
`x` and writes it back there, and byte 0 keeps its 7. -/
theorem pick_off1 (s : Bool) (x : BitVec 8) :
    wMem.LoadV (.int 1 s) 1 (.blk 0 1 .whole) 0 1 (wMem.update 0 (Mem.setBytes wBlk 1 [.int x])) (.int (intOfBytes s [x])) ∧
    ((wMem.update 0 (Mem.setBytes wBlk 1 [.int x])).blocks 0).map (fun b => (b.contents 0, b.contents 1)) =
      some (.int 7, .int x) :=
  ⟨.char (.pick (wLoad1 s) rfl rfl (by simp [wBlk, blk0])),
    by simp [Mem.update, Mem.setBytes, wMem, mem1, wBlk, blk0]⟩

/-! ### Which objects are `register`-like -/

/-- **`AllocLocals` marks a local's block `register`-like as `regLikeIn`
finds it**, and its bytes never-written. -/
theorem allocLocals_regLike {L : Linked} {a a' : Act} {m m' : Mem} {x : String} {lv : LocalVar} {b : BlockId}
    (h : AllocLocals L a m [x] a' m' [b]) (hx : a.localVar x = some lv) :
    ∃ blk, m'.blocks b = some blk ∧ blk.regLike = regLikeIn a.body lv ∧ ∀ o, blk.contents o = .undef := by
  cases h with
  | cons hx' _ _ hn =>
    rw [hx] at hx'; cases hx'
    cases hn
    exact ⟨_, by simp [Mem.alloc, Mem.update]; rfl, rfl, fun _ => rfl⟩

def regSrc : String :=
  "struct s { unsigned char m[2]; unsigned char n; };\n" ++
  "int f(int p) {\n" ++
  "  unsigned char a, b, c[2], d, h, i;\n" ++
  "  _Alignas(1) unsigned char j;\n" ++
  "  struct s e, g, t;\n" ++
  "  unsigned char k = 1, l, o, *r;\n" ++
  "  unsigned char *q = &b;\n" ++
  "  l = 0; o++; t.n = 0; r = 0;\n" ++
  "  q = c;\n" ++
  "  q = &e.n;\n" ++
  "  q = g.m;\n" ++
  "  q = &({ h; });\n" ++
  "  __asm__ volatile (\"\" :: \"r\"(i));\n" ++
  "  return a + d + j + p + *q + k + l + o + t.n + (r != 0);\n" ++
  "}\n"

/-- The locals of `f` by source name, with whether each is `register`-like,
and whether it would be with the frontend's `notRegisterable` cleared (the
body's own walk alone, `Stmt.addrTaken` and `explicitAlign`). -/
def regLikes : Except String (List (String × Bool × Bool)) :=
  match parse regSrc with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some fb, .. } => .ok (fb.locals.toList.map fun lv =>
        (lv.source, regLikeIn fb lv, regLikeIn fb { lv with notRegisterable := false }))
    | _ => .error "no function f with a body"

/-- **`&b`, the decay of `c`, `&e.n`, the decay of the member `g.m` and
`&` of a statement expression's result `h` take those objects'
addresses, and the register `asm` input `i`, which reads `i`'s value, is
counted as one too (`Expr.asmBaseLocalOf`, conservatively)**, `j` is declared with an alignment
(C17 6.7.5p2), `k` and `q` with an initialiser, and `l`, `o`, `t` (by
its member) and `r` are assigned to (6.3.2.1p2: "not declared with an
initializer and no assignment to it has been performed"); only `a` and
`d` are `register`-like. (A parameter is no local here: its bytes are
written on entry.) Each holds of the body's own walk, with the frontend's
`notRegisterable` cleared, as for an AST the frontend did not mark (its
checker does not require the mark where the body takes an address), and
with the mark as the frontend gives it. -/
theorem frontend_regLike : True := by
  run_tac do
    match regLikes with
    | .error e => throwError m!"{e}"
    | .ok got =>
      let want := [("a", true), ("b", false), ("c", false), ("d", true), ("e", false), ("g", false), ("h", false), ("i", false), ("j", false),
        ("k", false), ("l", false), ("o", false), ("q", false), ("r", false), ("t", false)]
      for (n, r) in want do
        match got.find? (·.1 == n) with
        | some (_, r', w) => unless r == r' && r == w do throwError m!"{n}: got {r'} ({w} without the mark), want {r}"
        | none => throwError m!"no local {n} in {got}"
  trivial

def erasedSrc : String :=
  "int f(void) {\n" ++
  "  unsigned char s, g, h, k, a[1];\n" ++
  "  _Alignas(0) unsigned char z;\n" ++
  "  (void)sizeof(a + 0);\n" ++
  "  char b[sizeof &k];\n" ++
  "  (void)sizeof &s;\n" ++
  "  (void)_Generic(0, int: 0, default: (void *)&g);\n" ++
  "  (void)_Generic(&h, unsigned char *: 0);\n" ++
  "  b[0] = 0;\n" ++
  "  return s + g + h + k + z + b[0];\n" ++
  "}\n"

/-- The locals of `erasedSrc`'s `f` by source name, each with, in order:
whether it is `register`-like, whether the frontend marks it
`notRegisterable`, and whether it would be `register`-like with the mark
cleared (the body's walk and `explicitAlign` alone). -/
def erasedLikes : Except String (List (String × Bool × Bool × Bool)) :=
  match parse erasedSrc with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some fb, .. } => .ok (fb.locals.toList.map fun lv =>
        (lv.source, regLikeIn fb lv, lv.notRegisterable, regLikeIn fb { lv with notRegisterable := false }))
    | _ => .error "no function f with a body"

/-- **Where the frontend erases a use**: `&s` in a `sizeof` operand, `&k`
in an array bound's `sizeof`, `&g` in an unselected `_Generic`
association, `&h` in a `_Generic` controlling expression, the decay of
`a` in a `sizeof` operand (6.3.2.1p3), and the `_Alignas(0)` of `z` leave
no trace in the body the frontend builds, and none of the six could have
been declared `register` (6.5.3.2p1, 6.7.5p2): the frontend marks each
`notRegisterable`, and the mark alone takes it out of the case (the body's
walk, with the mark cleared, would take it as `register`-like). `b` is
out by the walk: its kept decay (`b[0]`, 6.3.2.1p3). -/
theorem frontend_regLike_erased : True := by
  run_tac do
    match erasedLikes with
    | .error e => throwError m!"{e}"
    | .ok got =>
      for n in ["s", "g", "h", "k", "a", "z"] do
        match got.find? (·.1 == n) with
        | some (_, r, mk, w) => unless !r && mk && w do throwError m!"{n}: register-like {r}, marked {mk}, by the walk alone {w}"
        | none => throwError m!"no local {n} in {got}"
      match got.find? (·.1 == "b") with
      | some (_, r, _, w) => unless !r && !w do throwError m!"b: register-like {r}, by the walk alone {w}"
      | none => throwError m!"no local b in {got}"
  trivial

/-- More uses the frontend erases: type names' bounds under
`_Alignof`, `_Alignas` and `__builtin_types_compatible_p`, a prototype
parameter's bound (a block-scope declaration and a `typedef`), the
operands of `__alignof__`, `__typeof__` and `__builtin_constant_p` (in
an expression and in an enumerator), and the second argument of
`__builtin_expect`; an overridden designated initialiser's expression
(an array element's and a union member's, C17 6.7.9p19); a type name's
bound under `sizeof`; and the pointer operand of
`__atomic_always_lock_free` and of a folded `__atomic_is_lock_free`; and
the third argument of a folded `__builtin_add_overflow_p` (in an
enumerator); a block-scope `_Static_assert`'s expression; and a `case`
label's constant expression. -/
def erasedSrc2 : String :=
  "int f(void) {\n" ++
  "  unsigned char a1, a2, a3, a3t, a4, a5, a6, a6e, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, n;\n" ++
  "  (void)_Alignof(int (*)[(&a1, 1)]);\n" ++
  "  _Alignas(int (*)[(&a2, 1)]) long d;\n" ++
  "  int g(int x[(&a3, 1)]);\n" ++
  "  typedef int F(int x[(&a3t, 1)]);\n" ++
  "  (void)__alignof__(&a4);\n" ++
  "  __typeof__(&a5) p;\n" ++
  "  (void)__builtin_constant_p(&a6);\n" ++
  "  enum { K = __builtin_constant_p(&a6e) };\n" ++
  "  (void)__builtin_types_compatible_p(int (*)[(&a7, 1)], int (*)[1]);\n" ++
  "  (void)__builtin_expect(0, (long)&a8);\n" ++
  "  int arr[1] = { [0] = (&a9 != 0), [0] = 1 };\n" ++
  "  union U { int x; int y; } u = { .x = (&a10 != 0), .y = 1 };\n" ++
  "  (void)sizeof(int (*)[(&a11, 1)]);\n" ++
  "  (void)__atomic_always_lock_free(1, &a12);\n" ++
  "  (void)__atomic_is_lock_free(1, &a13);\n" ++
  "  enum { E = __builtin_add_overflow_p(1, 2, (long)&a14) };\n" ++
  "  _Static_assert(sizeof &a15 > 0, \"\");\n" ++
  "  switch (n) { case sizeof &a16: break; default: break; }\n" ++
  "  (void)&n;\n" ++
  "  return a1 + a2 + a3 + a3t + a4 + a5 + a6 + a6e + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + n + arr[0] + u.y + E;\n" ++
  "}\n"

/-- The locals of `erasedSrc2`'s `f` by source name, each with, in order:
whether it is `register`-like, whether the frontend marks it
`notRegisterable`, and whether it would be `register`-like with the mark
cleared (the body's walk and `explicitAlign` alone). -/
def erasedLikes2 : Except String (List (String × Bool × Bool × Bool)) :=
  match parse erasedSrc2 with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some fb, .. } => .ok (fb.locals.toList.map fun lv =>
        (lv.source, regLikeIn fb lv, lv.notRegisterable, regLikeIn fb { lv with notRegisterable := false }))
    | _ => .error "no function f with a body"

/-- `d`'s alignment, as the frontend records it for `erasedSrc2`. -/
def erasedAlignD : Except String Bool :=
  match parse erasedSrc2 with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some fb, .. } => match fb.locals.toList.find? (·.source == "d") with
      | some lv => .ok lv.explicitAlign.isSome
      | none => .error "no local d"
    | _ => .error "no function f with a body"

/-- **The further erased uses** (round 4 of #532): each of `a1`..`a16`
has its address taken where the body keeps no trace, and none could have
been declared `register` (6.5.3.2p1): the frontend marks each
`notRegisterable`, and the mark alone takes it out of the case. `n` is out
by the walk (its kept `&n`), and `d`, never assigned, by the
`explicitAlign` test (`_Alignas` of a type name, which is checked
directly too). -/
theorem frontend_regLike_erased2 : True := by
  run_tac do
    match erasedLikes2 with
    | .error e => throwError m!"{e}"
    | .ok got =>
      for n in ["a1", "a2", "a3", "a3t", "a4", "a5", "a6", "a6e", "a7", "a8", "a9", "a10", "a11", "a12", "a13", "a14", "a15", "a16"] do
        match got.find? (·.1 == n) with
        | some (_, r, mk, w) => unless !r && mk && w do throwError m!"{n}: register-like {r}, marked {mk}, by the walk alone {w}"
        | none => throwError m!"no local {n} in {got}"
      for n in ["n", "d"] do
        match got.find? (·.1 == n) with
        | some (_, r, _, w) => unless !r && !w do throwError m!"{n}: register-like {r}, by the walk alone {w}"
        | none => throwError m!"no local {n} in {got}"
    match erasedAlignD with
    | .ok true => pure ()
    | .ok false => throwError m!"d: no explicit alignment recorded"
    | .error e => throwError m!"{e}"
  trivial

def erasedAsmSrc : String :=
  "int f(void) {\n" ++
  "  unsigned char c, d, e, g;\n" ++
  "  (void)sizeof ({ __asm__ (\"\" : \"=m\" (c)); 0; });\n" ++
  "  (void)_Generic(0, int: 0, default: ({ __asm__ (\"\" :: \"m\" (d)); 0; }));\n" ++
  "  (void)sizeof ({ __asm__ (\"\" :: \"rm\" (e)); 0; });\n" ++
  "  (void)sizeof ({ __asm__ (\"\" :: \"mi\" (g)); 0; });\n" ++
  "  return c + d + e + g;\n" ++
  "}\n"

/-- The locals of `erasedAsmSrc`'s `f` by source name, with whether each
is `register`-like and marked `notRegisterable`. -/
def erasedAsmLikes : Except String (List (String × Bool × Bool)) :=
  match parse erasedAsmSrc with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some fb, .. } => .ok (fb.locals.toList.map fun lv => (lv.source, regLikeIn fb lv, lv.notRegisterable))
    | _ => .error "no function f with a body"

/-- **An erased `asm` operand** (`c17-148`): a memory-only operand of an
`asm` in a statement expression that is not evaluated (`c` under
`sizeof`, `d` in an unselected `_Generic` association, and an input
allowing memory or an immediate and no register, `g`, `"mi"`) leaves no trace in
the body, but the frontend marks its object `notRegisterable` (since
lean-c-frontend#312, 4d074b96), so neither is taken as `register`-like,
as GCC requires a memory operand's object to have an address. An erased
operand that also allows a register (`e`, `"rm"`) sets no mark, so its
object stays `register`-like (GCC accepts a `register` object there). -/
theorem frontend_regLike_erased_asm : True := by
  run_tac do
    match erasedAsmLikes with
    | .error e => throwError m!"{e}"
    | .ok got =>
      for n in ["c", "d", "g"] do
        match got.find? (·.1 == n) with
        | some (_, r, mk) => unless !r && mk do throwError m!"{n}: register-like {r}, marked {mk}"
        | none => throwError m!"no local {n} in {got}"
      match got.find? (·.1 == "e") with
      | some (_, r, mk) => unless r && !mk do throwError m!"e: register-like {r}, marked {mk}"
      | none => throwError m!"no local e in {got}"
    -- The body walk alone, apart from the marks: no operand survives the
    -- erasure (C17 6.5.3.4p2, 6.5.1.1p3), so no local's address is taken.
    match parse erasedAsmSrc with
    | .ok p => match p.functions.toList.find? (·.name == "f") with
      | some { body := some fb, .. } =>
        unless (Stmt.addrTaken fb.body).isEmpty do
          throwError m!"an operand survives: {Stmt.addrTaken fb.body}"
      | _ => throwError "no function f with a body"
    | .error ids => throwError m!"rejected: {ids}"
  trivial

end VerifiedCC.C.SemTestsIndet
