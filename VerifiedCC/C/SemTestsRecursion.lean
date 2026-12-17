/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.Mem
import VerifiedCC.C.SemTestsCompoundCall

/-!
# Tests: unbounded recursion runs for ever (issue #309)

`unsigned f(unsigned n) { return f(n + 1u); }` (docs/design/RESOURCE-FAULT.md,
example A). In C17's abstract machine it runs for ever; before issue #309
the source semantics made it undefined once its live parameters filled
`2 ^ 47` bytes, about `2 ^ 45` frames. An unrevealed block may now be
placed above `Mem.addrBound` (`Mem.Consistent`, `Block.Fits`), so every
call's parameter has a placement (`Proof.CStep.alloc_consistent`), and
the source has an infinite silent execution from the start of any
activation of `f` whose memory satisfies `Inv`: every block below
`next`, live blocks not dead, some consistent placement
(`Proof.CStep.MInv`), no recorded comparison, `f`'s block at 0, and the
parameter's block a live four-byte object, aligned to 4, holding an
integer (`recursion_diverges`). `recursion_diverges_from_call` is that
for one synthetic activation (`mCall`), an existential witness of the
divergence; it is not an accepted environment call (`Step.callIn`
needs `f`'s block revealed and shared, `CallInTarget`, and `mCall`'s is
not revealed).

The cycle (`cycle`): `return f(n + 1u);` evaluates the function
designator, reads `n`, adds 1 (unsigned, so it wraps and is never
undefined, C17 6.2.5p9), and enters `f` (`CallStep.internal`), binding
its parameter in a new block (`BindParams`); nothing is revealed.
-/

namespace VerifiedCC.C.SemTestsRecursion

open CFrontend CFrontend.Ast VerifiedCC.Sem VerifiedCC.C.SemTests VerifiedCC.C.SemTestsCompoundCall

/-! ### The program -/

def uTy : QualType := .mk (.int .uint) {} none
def fTy : FunType := .mk uTy [uTy] false true
def fnQ : QualType := .mk (.function fTy) {} none
def fPtrQ : QualType := .mk (.pointer fnQ) {} none

/-- `n`, `n` read, `1u`, `n + 1u`. -/
def nLv : Ast.Expr := .mk (.var (.local "n")) uTy .lvalue default
def nRv : Ast.Expr := .mk (.conv .lvalue nLv false false) uTy .rvalue default
def oneE : Ast.Expr := .mk (.intConst 1) uTy .rvalue default
def succE : Ast.Expr := .mk (.arith .add (.unsigned 32) nRv oneE false) uTy .rvalue default

/-- `f`, decayed to a pointer. -/
def fVar : Ast.Expr := .mk (.var (.global "f")) fnQ .lvalue default
def fDec : Ast.Expr := .mk (.conv .functionDecay fVar false false) fPtrQ .rvalue default

/-- `f(n + 1u)`. -/
def callN : ExprNode := .call fDec #[succE] fTy
def callE : Ast.Expr := .mk callN uTy .rvalue default

def pN : Param := ⟨{ name := "n", type := uTy, align := 4, loc := default }, uTy, false⟩

/-- `unsigned f(unsigned n) { return f(n + 1u); }` -/
def fBody : FunctionBody := { params := #[pN], locals := #[], body := .ret (some callE) }

def fDecl : FunctionDecl :=
  { name := "f", symbol := "f", type := fTy, linkage := .external, definition := .external, isInline := false,
    noreturn := false, body := some fBody, loc := default }

def unitF : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[fDecl]

def LF : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitF] }

/-- `f`'s function block (block 0). -/
def fBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 0,
    died := none, volatile := [], kind := .function (some 0) "f", owner := .unit }

/-- The activation of `f` whose `n` is block `b`. -/
def actOf (b : BlockId) : Act := (Act.start 0 fDecl fBody).bind "n" b

/-- At the start of the body of an activation of `f` whose `n` is `b`. -/
def atBody (b : BlockId) (stk : List Frame) (m : Mem) : State :=
  .stmt fBody.body (.endBlock [b] .stop) (actOf b) stk m

/-- The frame of a caller waiting in `return f(n + 1u);`. -/
def waiting (b : BlockId) (fp : Footprint) : Frame := .internal (.hole fp) .ret (.endBlock [b] .stop) (actOf b)

/-! ### The invariant -/

/-- What every activation's start keeps: a memory with a placement, no
recorded comparison, `f`'s block, and `n`'s block a live four-byte
object holding an integer. -/
structure Inv (m : Mem) (b : BlockId) : Prop where
  minv : Proof.CStep.MInv m
  cons : m.constraints = []
  fblk : m.blocks 0 = some fBlk
  pblk : ∃ pb v, m.blocks b = some pb ∧ pb.alive = true ∧ pb.kind = .object true ∧ pb.size = 4 ∧ pb.align = 4 ∧
    Mem.getBytes pb 0 4 = (bytesOfInt 4 v).map .int

theorem getBytes_setBytes (blk : Block) (bs : List AByte) :
    Mem.getBytes (Mem.setBytes blk 0 bs) 0 bs.length = bs := by
  refine List.ext_getElem (by simp [Mem.getBytes]) fun i h₁ h₂ => ?_
  simp only [Mem.getBytes, List.length_map, List.length_range] at h₁
  simp [Mem.getBytes, Mem.setBytes, h₁]

theorem intBytes_ints (m : Mem) (xs : List (BitVec 8)) : m.intBytes (xs.map .int) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [Mem.intBytes, List.map_cons, List.mapM_cons] at ih ⊢; rw [ih]; rfl

theorem exposeFrags_ints (m : Mem) (xs : List (BitVec 8)) : Mem.ExposeFrags m (xs.map .int) m := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .other (fun _ _ h => by cases h) ih

/-- A block of a memory with the invariant is aligned to its alignment in
every placement that counts. -/
theorem aligned_blk {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    m.Aligned (.blk b 0) blk.align := by
  intro pl hP
  simpa [Mem.locOf] using (hP.1.1 b blk hb).1

/-! ### One call -/

def silent {s s' : State} {log : List Event} {E : EnvSpec} (h : Step LF E log s none s') :
    (openLTS LF E).step (s, log) none (s', log) := ⟨h, by simp⟩

theorem noRet {r : RExpr} (h : r.isBuiltin = false) {e r' e'} (hp : Plug e r r' e') : PlugRed e r r' e' := by
  unfold PlugRed; simp [h]; exact hp

/-- **One call**: from the start of an activation, `return f(n + 1u);`
enters a new activation, with a new block for its `n`, silently. -/
theorem cycle (E : EnvSpec) (log : List Event) {m : Mem} {b : BlockId} {stk : List Frame} (hI : Inv m b) :
    ∃ fp m', Inv m' m.next ∧
      Plus (openLTS LF E) (atBody b stk m, log) [] (atBody m.next (waiting b fp :: stk) m', log) := by
  obtain ⟨pb, v, hpb, hpa, hpk, hps, hpal, hpv⟩ := hI.pblk
  obtain ⟨pl, hc⟩ := hI.minv.consistent
  -- the new block
  let vr := volRanges LF.target (LF.comps (actOf b).unit) 4 uTy
  let m₁ := (m.alloc 4 4 vr (localKind uTy)).1
  have h0 : 0 < m.next := hI.minv.lt_next hI.fblk
  obtain ⟨pl₁, hc₁, -, -⟩ := Proof.CStep.alloc_consistent (size := 4) (align := 4) (vr := vr) (k := localKind uTy)
    (o := .unit) hc hI.minv.bounded (by decide) (by decide) (fun c h => by rw [hI.cons] at h; cases h)
  have hm₁ : m₁.blocks m.next = some (Proof.CStep.newBlock m 4 4 vr (localKind uTy) .unit) := by
    simp [m₁, Proof.CStep.alloc_blocks]
  -- the read of `n`
  have hload : Mem.Load m (.int 4 false) 4 (.blk b 0) b 0 m (.int (intOfBytes false (bytesOfInt 4 v))) :=
    have hsz : (Chunk.int 4 false).size = 4 := rfl
    .mk (.blk hpb hpa (by simp [Block.isObject, hpk]) (by simp [hsz, hps]) (hpal ▸ aligned_blk hpb)) hpb
      (.int (by rw [hsz, hpv]; exact exposeFrags_ints _ _) (by rw [hsz, hpv]; exact intBytes_ints _ _))
  let x := intOfBytes false (bytesOfInt 4 v)
  let r := wrapU 32 (x + 1)
  let w := convInt LF.target .uint r
  have hinit : m₁.Initialise (.int 4 false) 4 (.blk m.next 0) (.int w) m.next 0
      (m₁.update m.next (Mem.setBytes (Proof.CStep.newBlock m 4 4 vr (localKind uTy) .unit) 0
        ((bytesOfInt 4 w).map .int))) :=
    .mk (.blk hm₁ rfl rfl (by simp [Proof.CStep.newBlock, Chunk.size]) (aligned_blk hm₁)) hm₁ rfl
  let t : Touch := ⟨false, b, 0, (Chunk.int 4 false).size, false, false, lvRepr nLv, touchKind (Chunk.int 4 false) nLv⟩
  let m' := m₁.update m.next (Mem.setBytes (Proof.CStep.newBlock m 4 4 vr (localKind uTy) .unit) 0
    ((bytesOfInt 4 w).map .int))
  refine ⟨[[], [] ++ [t] ++ []].flatten, m', ?inv, Plus.step (silent .retSome) ?run⟩
  case run =>
    refine Star.step (silent (.exprStep (noConflict_le1 _ (by simp [RExpr.touched])) (noRet rfl .here) (.unfold rfl))) ?_
    refine Star.step (silent (.exprStep (noConflict_le1 _ (by simp [RExpr.touched, touchedList]))
      (noRet rfl (.kid (i := 0) rfl .here)) (.unfold rfl))) ?_
    refine Star.step (silent (.exprStep (noConflict_le1 _ (by simp [RExpr.touched, touchedList]))
      (noRet rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here))) (.globalVar (b := 0) rfl))) ?_
    refine Star.step (silent (.exprStep (noConflict_le1 _ (by simp [RExpr.touched, touchedList]))
      (noRet rfl (.kid (i := 0) rfl .here)) .funDecay)) ?_
    refine Star.step (silent (.exprStep (noConflict_le1 _ (by simp [RExpr.touched, touchedList]))
      (noRet rfl (.kid (i := 1) rfl .here)) (.unfold rfl))) ?_
    refine Star.step (silent (.exprStep (noConflict_le1 _ (by simp [RExpr.touched, touchedList]))
      (noRet rfl (.kid (i := 1) rfl (.kid (i := 0) rfl .here))) (.unfold rfl))) ?_
    refine Star.step (silent (.exprStep (noConflict_le1 _ (by simp [RExpr.touched, touchedList]))
      (noRet rfl (.kid (i := 1) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here))))
      (.localVar (b := b) (by simp [actOf, Act.bind])))) ?_
    refine Star.step (silent (.exprStep (noConflict_le1 _ (by simp [RExpr.touched, touchedList]))
      (noRet rfl (.kid (i := 1) rfl (.kid (i := 0) rfl .here)))
      (.load rfl rfl hload (by simp [WriteClash])))) ?_
    refine Star.step (silent (.exprStep (noConflict_le1 _ (by simp [RExpr.touched, touchedList]))
      (noRet rfl (.kid (i := 1) rfl (.kid (i := 1) rfl .here))) .intConst)) ?_
    refine Star.step (silent (.exprStep (noConflict_le1 _ (by simp [RExpr.touched, touchedList]))
      (noRet rfl (.kid (i := 1) rfl .here)) (.arith rfl ?nc rfl))) ?_
    case nc =>
      rintro (_ | _ | i) (_ | _ | j) f g hij hi hj ⟨y, hy, z, hz, -⟩ <;> simp_all
    refine Star.step (silent (.call (noConflict_le1 _ (by simp [RExpr.touched, touchedList]))
      (.internal (p := .blk 0 0) (b := 0) (u := 0) (sym := "f") (fty := fTy) (ty := uTy) (fn := fDec)
        (args := #[succE]) .here rfl ?nc2 rfl hI.fblk rfl rfl rfl rfl (Linked.compatTy_none rfl)
        (.cons (.inl (Linked.compatTy_none rfl)) .nil) (by simp [Passable, Val.Indet]) rfl
        (.cons (v := .int r) rfl rfl ⟨pl₁, hc₁⟩ hinit .nil)) rfl)) (Star.refl _)
    case nc2 =>
      rintro (_ | _ | i) (_ | _ | j) f g hij hi hj ⟨y, hy, z, hz, -⟩ <;> simp_all
  case inv =>
    have hw₁ : Proof.CStep.MInv m₁ := by
      refine ⟨fun b' hb' => ?_, fun b' blk' hb' ha => ?_, ⟨pl₁, hc₁⟩⟩
      · have h1 : m.next + 1 ≤ b' := hb'
        have hne : b' ≠ m.next := Nat.ne_of_gt (Nat.lt_of_succ_le h1)
        have hle : m.next ≤ b' := Nat.le_of_succ_le h1
        simp only [m₁, Proof.CStep.alloc_blocks, hne, ↓reduceIte]
        exact hI.minv.bounded b' hle
      · simp only [m₁, Proof.CStep.alloc_blocks] at hb'
        split at hb'
        · cases hb'; rfl
        · exact hI.minv.died b' blk' hb' ha
    have hp := Proof.CStep.pres_update (blk' := Mem.setBytes (Proof.CStep.newBlock m 4 4 vr (localKind uTy) .unit) 0
      ((bytesOfInt 4 w).map .int)) hm₁ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
    refine ⟨(hp hw₁).1, by simp [m', m₁, Mem.update, Mem.alloc, hI.cons], ?_, ?_⟩
    · rw [Proof.CStep.update_ne _ _ (Nat.ne_of_lt h0)]
      simp only [m₁, Proof.CStep.alloc_blocks, show (0 : Nat) ≠ m.next from Nat.ne_of_lt h0, ↓reduceIte]
      exact hI.fblk
    · refine ⟨_, w, Proof.CStep.update_self _ _ _, rfl, rfl, rfl, rfl, ?_⟩
      have := getBytes_setBytes (Proof.CStep.newBlock m 4 4 vr (localKind uTy) .unit) ((bytesOfInt 4 w).map .int)
      simpa [bytesOfInt] using this

/-! ### For ever -/

/-- **Unbounded recursion runs for ever** (issue #309): from the start of
any activation of `f` in a memory with the invariant, at any depth, the
source has an infinite execution with no event, so no undefined step:
the behaviour `.diverge []`. Before #309 every execution was undefined
once the live parameters filled the address space. -/
theorem recursion_diverges (E : EnvSpec) (log : List Event) {m : Mem} {b : BlockId} {stk : List Frame}
    (hI : Inv m b) : Behaves (openLTS LF E) (atBody b stk m, log) (.diverge []) :=
  Behaves.diverge_of_cycle (Star.refl _) (fun c => ∃ b stk m, Inv m b ∧ c = (atBody b stk m, log))
    ⟨b, stk, m, hI, rfl⟩ fun _ ⟨b, stk, m, hI, hc⟩ => by
      subst hc
      obtain ⟨fp, m', hI', hp⟩ := cycle E log (stk := stk) hI
      exact ⟨_, hp, _, _, _, hI', rfl⟩

/-- `n`'s block holding 0. -/
def nBlk : Block :=
  { size := 4, align := 4, contents := fun j => if j < 4 then .int 0 else .undef, alive := true, addr := none,
    exposed := false, born := 1, died := none, volatile := [] }

/-- A synthetic memory of an activation of `f(0)`: `f`'s block, not
revealed, and `n`'s. -/
def mCall : Mem :=
  { blocks := fun b => if b = 0 then some fBlk else if b = 1 then some nBlk else none, next := 2, clock := 2,
    vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

theorem mCall_inv : Inv mCall 1 := by
  refine ⟨⟨fun b hb => ?_, fun b blk hb _ => ?_, ⟨fun b => 4 * (b + 1), fun b blk hb => ?_,
    fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by simp [mCall] at hc⟩⟩, rfl, rfl, nBlk, 0, rfl, rfl, rfl, rfl,
    rfl, by decide⟩
  · rcases b with _ | _ | b
    · cases hb
    · cases hb with | step h => cases h
    · simp [mCall]
  · rcases b with _ | _ | b <;> simp [mCall] at hb <;> subst hb <;> rfl
  · rcases b with _ | _ | b <;> simp [mCall] at hb <;> subst hb <;> simp [fBlk, nBlk, Block.Fits, Mem.addrBound]
  · rcases b with _ | _ | b <;> rcases b' with _ | _ | b' <;> simp [mCall] at hb hb' hne <;> subst hb hb' <;>
      simp [fBlk, nBlk]

/-- **A divergence witness**: from a synthetic activation of `f` with
`n = 0`, in `mCall`, which satisfies `Inv`, the source runs for ever,
with no event and no undefined step (`recursion_diverges`). It is not
reached by an accepted environment call: `f`'s block in `mCall` has no
address, and `Step.callIn` needs a revealed, shared function block
(`CallInTarget`). -/
theorem recursion_diverges_from_call (E : EnvSpec) (log : List Event) (stk : List Frame) :
    Behaves (openLTS LF E) (atBody 1 stk mCall, log) (.diverge []) :=
  recursion_diverges E log mCall_inv

end VerifiedCC.C.SemTestsRecursion
