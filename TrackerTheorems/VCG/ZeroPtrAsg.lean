/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ZeroPtr
import TrackerTheorems.VCG.AmbExprS
import TrackerTheorems.VCG.EnvMem
import TrackerTheorems.VCG.HeapFrame
import TrackerTheorems.VCG.ReachStore
import TrackerTheorems.VCG.ReachPtrCompound

/-!
# An object pointer held as integer bytes, and assignments of it

nauty.c:366 is `tcp = tcnode0.next;`, the `next` member of the static
`tcnode tcnode0 = {NULL,NULL};` (nauty.c:182): integer zero bytes, as lvcc
lays down an explicit `NULL` initialiser, until nauty.c:375 stores `NULL`
into it (then the bytes are a pointer's fragments, which `ptrVal` reads; a
later execution of nauty.c:366 reads those, not integer bytes, and the
rule here covers only the initialiser's representation). nauty.c:393 is `outfile = (options->outfile == NULL ? stdout
: options->outfile);`, where `options->outfile` is `NULL` under nauty's
`DEFAULTOPTIONS_GRAPH`, declared `static` by the drivers (static storage
duration, so lvcc lays the initialiser down as bytes, its `NULL` as
integer zero bytes), or the whole fragments of `.addr 0` once a store of
`NULL` has replaced them. The rule
for nauty.c:366 covers 8 integer zero bytes, read as an object pointer;
the rule for nauty.c:393 covers either form of its test operand
(`NullCell`); the arm `stdout` at nauty.c:393
may hold any 8 integer bytes (the environment may start it so,
`C.EnvBytes`). An object pointer read of integer bytes `ns`
(`Decode.ptrInts`) gives each pointer the integer-to-pointer conversion of
their value gives (`IntToPtr`), and bumps the ambiguity counter
(`Mem.bumpAmb`), so the memory changes, and the right operand is not pure.
For zero bytes, as for a function pointer (`ZeroPtr.lean`), that pointer
is `.addr 0` (`intToPtr_zeroBytes`: no block at address 0).

* `IntCell`, `load_intPtr`, `loadV_intPtr` and their inversions: the read,
  to each conversion of the bytes' value, in `m.bumpAmb`. `IntOut`: the
  value converts in every memory with more addresses revealed (so the read
  is not stuck), in every sound memory (`IntOut.of_memOK`: `IntToPtr` is
  total under a consistent placement whose alive blocks have not died,
  `intToPtr_exists`, both of which `MemOK` gives and revealing keeps).
* `ZPtr`, `ZLP`: an object pointer lvalue designating such bytes, and the
  forms of the evaluation of its value, each with its memory.
* `RV`: the evaluation of an expression from a memory to a pointer, its
  outcomes a relation `Out` between the pointer and the final memory, as
  forms with their memories (inert, closed under steps, progressing,
  kept). `ZPtr.rv` is the read; `NullRd.rvCond` is
  `lv == q ? t : e` (`ZCP`, `CR`) for `q` a pure null pointer (`ptrVal`
  gives `.addr 0` in the starting memory): under its premises, `lv`'s read giving
  `.addr 0` (`NullRd`: zero bytes, `ZPtr`, the read bumping the ambiguity
  counter; or the whole fragments of `.addr 0`, `ZAddr`, the read leaving
  the memory as it is) and the null `q`, the condition is 1, so only `t`
  is evaluated (C17 6.5.15p4), `t`'s evaluation itself an `RV`.
* `ZAR`, `reach_assignR`, `reach_assignRStmt`: `x = rhs` for a non-volatile
  pointer variable `x` (`AsgVar`, an object or a function pointer) and
  `rhs` evaluated by an `RV`: C17 sequences the store after the value
  computations of both operands (6.5.16p3), not after `rhs`'s side
  effects; the rule's `RV` premise is what has `rhs` run to an outcome's
  memory `mf` first, and the store is made in `mf`.
* `reach_vcg_asgZeroPtr` (nauty.c:366): `p = lv;` for a pointer slot `p`,
  over the heap-mode frame (`FrB true`, `FrB.bumpAmb`); the slot takes
  `.addr 0`.
* `reach_vcg_asgCondZeroPtr` (nauty.c:393): `x = (lv == q ? t : e);` for a
  pointer variable `x` of a block the frame tracks only as an object (a
  static), over the heap-mode frame, the test operand `lv` zero bytes or
  the whole fragments of `.addr 0` (`NullCell`; the arm then starts from
  `M.bumpAmb.observe …` or `M.observe …`). The evaluation of the arm `t` is the
  named premise `PtrArm`, a relation over the arm's outcomes: for
  nauty.c:393 it is the read of glibc's `stdout`, which `PtrArm.ofVar`
  discharges where `stdout` holds the fragments of a pointer to blocks
  shared with an address (one outcome, the memory unchanged), and
  `PtrArm.ofInts` where it holds integer bytes (every conversion of their
  value, in the bumped memory). For each outcome the continuation runs at
  the exact memory after the store, over the exact entry memory, with
  `HeapFrame` from `M` (likewise in `reach_vcg_asgZeroPtr`).
* `ikeep_ptrTarget`: a block's recorded address is kept by `IKeep`, for
  any protected set (the address of `stdout`'s target, from startup).

Limits. Only `==` with `q` a pure null pointer (`lv == q`, so the arm
`t`) is covered in the conditional; `e` is never evaluated and nothing is asked of it. Only the
two representations of a null `lv` are covered (`NullCell`: 8 integer
zero bytes, or the whole fragments of `.addr 0`); a cell mixing integer
bytes and fragments is not, and neither is a non-null `lv` (a non-null
`options->outfile`, arm `e`): under nauty's `DEFAULTOPTIONS_GRAPH` `outfile` is `NULL`,
so that arm is not reached there. Only the heap-mode frame is covered (no
`FrB.bumpAmb` for the plain mode). The left operand is a variable. The
rules are not tagged `c_stmt`: `ZeroCell` or `NullCell`, the lvalue's location and, at
nauty.c:393, `PtrArm` are the caller's premises. A `stdout` cell mixing
integer bytes and pointer fragments is not covered (its read reveals
blocks, `RevealFrags`); the caller establishes the cell's representation
at the read. At startup it is the whole fragments of one pointer or eight
integer bytes (`C.EnvBytes` on an 8-byte block), and only a store into
`stdout` changes it (`StdoutKept` keeps each byte's value, not its
representation).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- An address's fragments name no ambiguity: they join any memory. -/
theorem AmbJoin.addrFrags {M : Mem} {a : BitVec 64} : AmbJoin M (BytesAmb (ptrFrags (.addr a))) :=
  AmbJoin.none fun _ _ _ ⟨_, _, hm⟩ => by
    obtain ⟨i, -, e⟩ := List.mem_map.mp hm
    cases e

/-! ### The read of integer bytes as an object pointer -/

theorem not_cand_zero {m : Mem} (hz : NoZeroAddr m) (b : BlockId) (blk : Block) (a : Nat) :
    ¬ Cand m (BitVec.ofNat 64 (natOfBytes (List.replicate 8 0))).toNat b blk a := by
  rintro ⟨hb, -, -, -, ha, hle, -⟩
  rw [natOfBytes_zero] at hle
  have : a = 0 := by simpa using hle
  subst this
  exact hz b blk hb ha

/-- **The 8 bytes at offset `off` of block `b` are the integer bytes
`ns`**, which a non-volatile read of alignment `al` may make (`ReadOK`).
`ZeroCell` is the case of zero bytes (`ZeroCell.intCell`). -/
def IntCell (m : Mem) (b : BlockId) (off al : Nat) (ns : List (BitVec 8)) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ ReadOK blk off 8 al ∧ Mem.getBytes blk off 8 = ns.map .int

theorem ZeroCell.intCell {m : Mem} {b : BlockId} {off al : Nat} (h : ZeroCell m b off al) :
    IntCell m b off al (List.replicate 8 0) := by
  obtain ⟨blk, hb, hok, hbs⟩ := h
  exact ⟨blk, hb, hok, by rw [hbs, List.map_replicate]⟩

theorem IntCell.byte {m : Mem} {b : BlockId} {off al : Nat} {ns : List (BitVec 8)} {blk : Block}
    (h : IntCell m b off al ns) (hb : m.blocks b = some blk) {i : Nat} (hi : i < 8) :
    ∃ v, blk.contents (off + i) = .int v := by
  obtain ⟨blk', hb', -, hbs⟩ := h
  rw [hb] at hb'; cases hb'
  have e := congrArg (fun l : List AByte => l[i]?) hbs
  simp only [Mem.getBytes, List.getElem?_map, List.getElem?_range hi, Option.map_some] at e
  cases hn : ns[i]? with
  | none => rw [hn] at e; cases e
  | some v => rw [hn] at e; exact ⟨v, Option.some.inj e⟩

/-- Integer bytes stay so in a memory that reads at least as `m` does
(`ShapeLE`: more addresses revealed). -/
theorem IntCell.le {m₁ m : Mem} {b : BlockId} (h : ShapeLE m₁ m b) {off al : Nat} {ns : List (BitVec 8)}
    (hz : IntCell m b off al ns) : IntCell m₁ b off al ns := by
  obtain ⟨blk, hb, hok, hbs⟩ := hz
  rcases h with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, hle⟩
  · rw [hb] at h₂; cases h₂
  · rw [hb] at h₂; cases h₂
    have hg : Mem.getBytes blk₁ off 8 = Mem.getBytes blk off 8 := by simp [Mem.getBytes, hle.2.2.2.2.1]
    exact ⟨blk₁, h₁, readOK_le hle hok, hg.trans hbs⟩

theorem IntCell.revealMore {m m₁ : Mem} (hm : Mem.RevealMore m m₁) {b : BlockId} {off al : Nat}
    {ns : List (BitVec 8)} (hz : IntCell m b off al ns) : IntCell m₁ b off al ns :=
  hz.le (shapeLE_revealMore hm b)

theorem wholePtr_ints (ns : List (BitVec 8)) : Mem.wholePtr (ns.map .int) = none := by
  cases ns <;> rfl

theorem revealFrags_ints {m m' : Mem} {ns : List (BitVec 8)} (h : RevealFrags m (ns.map .int) m') : m' = m := by
  induction ns generalizing m with
  | nil => cases h; rfl
  | cons n ns ih =>
    cases h with
    | other _ h' => exact ih h'

theorem revealFrags_ints_self (m : Mem) (ns : List (BitVec 8)) : RevealFrags m (ns.map .int) m := by
  induction ns with
  | nil => exact .nil
  | cons n ns ih => exact .other (by intros; simp) ih

theorem intBytes_ints (m : Mem) (ns : List (BitVec 8)) : Mem.intBytes m (ns.map .int) = some ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [Mem.intBytes, List.map_cons, List.mapM_cons, Mem.intByte] at ih ⊢
    rw [ih]; rfl

/-- **An object pointer read of integer bytes `ns` reads each pointer the
integer-to-pointer conversion of their value gives**, and bumps the
ambiguity counter (`Decode.ptrInts`; integer bytes reveal no block). -/
theorem load_intPtr {m : Mem} {ps : PtrSub} {b : BlockId} {off al : Nat} {ns : List (BitVec 8)}
    (h : IntCell m b off al ns) {p : Ptr} (hp : IntToPtr m (BitVec.ofNat 64 (natOfBytes ns)) p) :
    m.Load .ptr al (.blk b off ps) b off m.bumpAmb (.ptr p) := by
  obtain ⟨blk, hb, hok, hbs⟩ := h
  refine .mk (resolve_at hb hok) hb ?_
  simp only [Mem.commit, Chunk.size]
  rw [hbs]
  exact Decode.ptrInts (wholePtr_ints ns) (revealFrags_ints_self m ns) (intBytes_ints m ns) hp

/-- **The read has no other outcome.** -/
theorem load_intPtr_inv {m : Mem} {ps : PtrSub} {b : BlockId} {off al : Nat} {ns : List (BitVec 8)}
    (h : IntCell m b off al ns) {b' off' : Nat} {m' : Mem} {v' : Val}
    (hl : m.Load .ptr al (.blk b off ps) b' off' m' v') :
    b' = b ∧ off' = off ∧ m' = m.bumpAmb ∧ ∃ p, v' = .ptr p ∧ IntToPtr m (BitVec.ofNat 64 (natOfBytes ns)) p := by
  obtain ⟨blk, hb, hok, hbs⟩ := h
  cases hl with
  | mk hr hb' hd =>
    obtain ⟨rfl, rfl⟩ := resolve_at_inv hr
    rw [hb] at hb'; cases hb'
    simp only [Mem.commit, Chunk.size] at hd
    rw [hbs] at hd
    cases hd with
    | ptrWhole hw => rw [wholePtr_ints] at hw; cases hw
    | ptrInts _ hrf hi hp =>
      obtain rfl := revealFrags_ints hrf
      rw [intBytes_ints] at hi; cases hi
      exact ⟨rfl, rfl, rfl, _, rfl, hp⟩
    | ptrIndet _ hrf hi =>
      obtain rfl := revealFrags_ints hrf
      rw [intBytes_ints] at hi; cases hi
    | indet hc => exact absurd rfl hc

theorem loadV_intPtr {m : Mem} {ps : PtrSub} {b : BlockId} {off al : Nat} {ns : List (BitVec 8)}
    (h : IntCell m b off al ns) {p : Ptr} (hp : IntToPtr m (BitVec.ofNat 64 (natOfBytes ns)) p) :
    m.LoadV .ptr al (.blk b off ps) b off m.bumpAmb (.ptr p) :=
  Mem.LoadV.ofLoad (load_intPtr h hp) (by simp)

theorem loadV_intPtr_inv {m : Mem} {ps : PtrSub} {b : BlockId} {off al : Nat} {ns : List (BitVec 8)}
    (h : IntCell m b off al ns) {b' off' : Nat} {m' : Mem} {v' : Val}
    (hl : m.LoadV .ptr al (.blk b off ps) b' off' m' v') :
    b' = b ∧ off' = off ∧ m' = m.bumpAmb ∧ ∃ p, v' = .ptr p ∧ IntToPtr m (BitVec.ofNat 64 (natOfBytes ns)) p := by
  cases hl with
  | wide _ hl₁ hx hp =>
    obtain ⟨rfl, rfl, -⟩ := load_intPtr_inv h hl₁
    cases hp with
    | mk hb _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      rw [hx] at hi
      obtain ⟨w, hw⟩ := h.byte hb (by simpa [Chunk.size] using hi)
      rw [hw] at hu; cases hu
  | other _ hl => exact load_intPtr_inv h hl

/-- **Zero bytes convert to the null pointer** in a memory with no block
at address 0 (`IntToPtr.none`). -/
theorem intToPtr_zeroBytes {m : Mem} (hz : NoZeroAddr m) {p : Ptr}
    (h : IntToPtr m (BitVec.ofNat 64 (natOfBytes (List.replicate 8 0))) p) : p = .addr 0 := by
  cases h with
  | none => rw [natOfBytes_zero]; rfl
  | one hc _ => exact absurd hc (not_cand_zero hz _ _ _)
  | two _ hc _ _ _ => exact absurd hc (not_cand_zero hz _ _ _)

/-- **The integer bytes `ns` convert to some pointer in every memory with
more addresses revealed** (`Mem.RevealMore`), so their read is never stuck
(`RedUB.placed`); in a sound memory always (`IntOut.of_memOK`). -/
def IntOut (m : Mem) (ns : List (BitVec 8)) : Prop :=
  ∀ m₁, Mem.RevealMore m m₁ → ∃ p, IntToPtr m₁ (BitVec.ofNat 64 (natOfBytes ns)) p

/-- **Alive blocks have not died**, in every memory with more addresses
revealed (`MInv.died`): revealing changes only addresses. -/
theorem RevealMore.liveDied {m m₁ : Mem} (hm : Mem.RevealMore m m₁)
    (hd : ∀ b blk, m.blocks b = some blk → blk.alive = true → blk.died = none) :
    ∀ b blk, m₁.blocks b = some blk → blk.alive = true → blk.died = none := by
  have hu : ∀ {m : Mem} {b : BlockId} {blk : Block} (a : Nat), m.blocks b = some blk →
      (∀ b blk, m.blocks b = some blk → blk.alive = true → blk.died = none) →
      ∀ b' blk', (m.update b { blk with addr := some a }).blocks b' = some blk' → blk'.alive = true →
        blk'.died = none := by
    intro m b blk a hb hd b' blk' hb' ha
    simp only [Mem.update] at hb'
    split at hb'
    · cases hb'; exact hd b blk hb ha
    · exact hd b' blk' hb' ha
  induction hm with
  | refl => exact hd
  | step hr _ ih =>
    cases hr with
    | known => exact ih hd
    | fresh hb => exact ih (hu _ hb hd)
  | dead hr _ ih =>
    cases hr with
    | fresh hb => exact ih (hu _ hb hd)
    | _ => exact ih hd

/-- **Every address converts to a pointer** (`IntToPtr` is total) in a
memory with a consistent placement whose alive blocks have not died: no
candidate gives the address itself, one candidate a pointer into it, and
two distinct candidates, placed apart while both alive, are the block
ending at the address and the one starting there (`IntToPtr.two`). -/
theorem intToPtr_exists {m : Mem} {pl : BlockId → Nat} (hc : Consistent m pl)
    (hd : ∀ b blk, m.blocks b = some blk → blk.alive = true → blk.died = none) (x : BitVec 64) :
    ∃ p, IntToPtr m x p := by
  by_cases h : ∃ b blk a, Cand m x.toNat b blk a
  · obtain ⟨b, blk, a, hc₁⟩ := h
    by_cases h₂ : ∃ b' blk' a', Cand m x.toNat b' blk' a' ∧ b' ≠ b
    · obtain ⟨b', blk', a', hc₂, hne⟩ := h₂
      obtain ⟨hb, hal, -, -, ha, hle, hge⟩ := id hc₁
      obtain ⟨hb', hal', -, -, ha', hle', hge'⟩ := id hc₂
      have hp : pl b = a := (hc.1 b blk hb).2.2.2 a ha
      have hp' : pl b' = a' := (hc.1 b' blk' hb').2.2.2 a' ha'
      have hov : ∀ {B B' : Block}, B'.died = none → lifetimesOverlap B B' := by
        intro B B' h; simp [lifetimesOverlap, h]
      rcases hc.2.1 b b' blk blk' (Ne.symm hne) hb hb' (hov (hd _ _ hb' hal')) (hov (hd _ _ hb hal)) with h | h
      · rw [hp, hp'] at h
        exact ⟨_, .two (Ne.symm hne) hc₁ hc₂ (by omega) (by omega)⟩
      · rw [hp, hp'] at h
        exact ⟨_, .two hne hc₂ hc₁ (by omega) (by omega)⟩
    · exact ⟨_, .one hc₁ fun b' blk' a' h => Classical.byContradiction fun hne => h₂ ⟨b', blk', a', h, hne⟩⟩
  · exact ⟨_, .none fun b blk a h' => h ⟨b, blk, a, h'⟩⟩

/-- **In a sound memory every value converts**, also after revealing more
addresses (`consistent_revealMore`, `RevealMore.liveDied`). -/
theorem IntOut.of_memOK {m : Mem} (h : MemOK m) (ns : List (BitVec 8)) : IntOut m ns := fun _ hm => by
  obtain ⟨pl, hc⟩ := consistent_revealMore hm h.minv.consistent
  exact intToPtr_exists hc (RevealMore.liveDied hm h.minv.died) _

/-- **The blocks a converted address names are shared, with an address**
(`Cand`: exposed with an address; `ExposedShared`). -/
theorem intToPtr_shared {m : Mem} (h : MemOK m) {x : BitVec 64} {p : Ptr} (hp : IntToPtr m x p) {b₀ : BlockId}
    (hb : PtrBlock p b₀) : ∃ blk₀, m.blocks b₀ = some blk₀ ∧ blk₀.shared = true ∧ blk₀.addr.isSome = true := by
  have hc : ∀ {v b blk a}, Cand m v b blk a →
      ∃ blk₀, m.blocks b = some blk₀ ∧ blk₀.shared = true ∧ blk₀.addr.isSome = true := by
    rintro v b blk a ⟨hb, -, -, hex, ha, -⟩
    exact ⟨blk, hb, h.exposed _ _ hb hex, by simp [ha]⟩
  cases hp with
  | none => rcases hb with ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩ <;> cases h
  | one h₁ =>
    rcases hb with ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩ <;> cases h
    exact hc h₁
  | two _ h₁ h₂ =>
    rcases hb with ⟨_, _, h⟩ | ⟨_, _, _, _, h, hb⟩ <;> cases h
    rcases hb with rfl | rfl
    · exact hc h₁
    · exact hc h₂

/-! ### The operand: the value of an object pointer lvalue holding integer bytes -/

/-- **`lv` is a non-volatile lvalue of object pointer type** designating
the integer bytes `ns` at offset `off` of block `b` (`IntCell`), in a
sound memory (`MemOK`, so their value converts to a pointer, `ZPtr.out`):
`ZFn` with the chunk `.ptr` and any integer bytes. At nauty.c:366, and in
the condition at nauty.c:393 while `options->outfile` holds its
initialiser, the bytes are zero (`ZeroCell.intCell`); a stored null
pointer there is `ZAddr`'s case (`NullRd`). -/
structure ZPtr (X : Ctx) (m : Mem) (lv : Ast.Expr) (b off al : Nat) (ns : List (BitVec 8)) : Prop where
  ty : ptrTy lv.ty = true
  acc : accessOf X.L.target (X.L.enums X.act.unit) lv.ty = some (.ptr, al)
  vf : volFree X lv = true
  good : Good X m lv
  loc : ∃ ps, locVal X m lv = some (.blk b off ps)
  cell : IntCell m b off al ns
  ok : MemOK m

theorem ZPtr.out {X : Ctx} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {ns : List (BitVec 8)}
    (hz : ZPtr X m lv b off al ns) : IntOut m ns :=
  IntOut.of_memOK hz.ok ns

section
variable {X : Ctx} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {ns : List (BitVec 8)} {cst fe : Bool}
  {rp : List ConvKind} {zty : QualType}

theorem ZPtr.done_loc (hz : ZPtr X m lv b off al ns) {k : RExpr} (hk : PE X m lv k) (hd : k.done.isSome) :
    ∃ ps fp, k = .loc (.blk b off ps) fp ∧ Reads fp := by
  obtain ⟨ps, hloc⟩ := hz.loc
  obtain ⟨q, fp, hq, hf, rfl⟩ := hk.done_loc hd (by simp [hloc])
  rw [hloc] at hq; cases hq
  exact ⟨ps, fp, rfl, hf⟩

theorem ZPtr.red_exists (hz : ZPtr X m lv b off al ns) {ps : PtrSub} {fp : Footprint} (hf : Reads fp) {m₁ : Mem}
    (hc : IntCell m₁ b off al ns) {p : Ptr} (hp : IntToPtr m₁ (BitVec.ofNat 64 (natOfBytes ns)) p) :
    ∃ r' m', Red X (.op (.conv .lvalue lv cst fe rp) zty [.loc (.blk b off ps) fp]) m₁ r' m' := by
  obtain ⟨q', -, htv⟩ := ptrTy_ty hz.ty
  exact ⟨_, _, .load htv hz.acc (loadV_intPtr hc hp) (not_writeClash_reads hf _)⟩

/-- **The steps of the read**: to each conversion of the bytes' value, the
ambiguity counter bumped. -/
theorem ZPtr.red_node (hz : ZPtr X m lv b off al ns) {k : RExpr} (hk : PE X m lv k) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.conv .lvalue lv cst fe rp) zty [k]) m r' m') :
    m' = m.bumpAmb ∧ ∃ p fp, IntToPtr m (BitVec.ofNat 64 (natOfBytes ns)) p ∧ r' = .val (.ptr p) fp ∧ Reads fp := by
  obtain ⟨q', htq, htv⟩ := ptrTy_ty hz.ty
  obtain ⟨ps, hloc⟩ := hz.loc
  cases hr
  case load =>
    obtain ⟨hq, hf⟩ := hk.loc_inv (locVal_not_slit hloc)
    rw [hloc] at hq; cases hq
    have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) lv.ty = _›
    rw [hz.acc] at hacc; cases hacc
    obtain ⟨rfl, rfl, rfl, p, rfl, hp⟩ := loadV_intPtr_inv hz.cell ‹m.LoadV _ _ _ _ _ _ _›
    exact ⟨rfl, p, _, hp, rfl, reads_append hf (by intro t ht; simp at ht; subst ht; rfl)⟩
  all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
  all_goals first
    | (cases hk; done)
    | (obtain ⟨_, _, h, _⟩ := hz.done_loc hk rfl; cases h; done)
    | (rename_i h; have := getElem_singleton_pend h; subst this; exact hk.not_pend.elim)

/-- **The read is not undefined.** -/
theorem ZPtr.not_redUB_node (hz : ZPtr X m lv b off al ns) {k : RExpr} (hk : PE X m lv k) :
    ¬ RedUB X (.op (.conv .lvalue lv cst fe rp) zty [k]) m := by
  obtain ⟨q', htq, htv⟩ := ptrTy_ty hz.ty
  obtain ⟨ps₀, hloc⟩ := hz.loc
  intro hu
  cases hu with
  | placed hrm hs hn =>
    obtain ⟨ps, fp, rfl, hf⟩ := hz.done_loc hk (hs.1 _ (by simp))
    obtain ⟨p, hp⟩ := hz.out _ hrm
    exact hn (hz.red_exists hf (hz.cell.revealMore hrm) hp)
  | picked hrm hrc hpk hs hn =>
    obtain ⟨ps, fp, rfl, hf⟩ := hz.done_loc hk (hs.1 _ (by simp))
    obtain ⟨t, p, c, al', hrt, ha, -, hsz, hres⟩ := hrc
    simp only [readTarget, Option.some.injEq, Prod.mk.injEq] at hrt
    obtain ⟨rfl, rfl⟩ := hrt
    rw [hz.acc] at ha; cases ha
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    cases hpk with
    | mk hb₀ _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      obtain ⟨w, hw⟩ := (hz.cell.revealMore hrm).byte hb₀ (i := i) (by simp [Chunk.size] at hsz; omega)
      rw [hw] at hu; cases hu
  | volObj hacc htv' hen hva hres hb hvt hs =>
    cases k <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    obtain ⟨hq, -⟩ := hk.loc_inv (locVal_not_slit hloc)
    rw [hloc] at hq; cases hq
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    obtain ⟨blk, hb', hok, -⟩ := hz.cell
    rw [hb] at hb'; cases hb'
    exact not_volTouch (by simpa using namedObj_volFree hz.vf) hok.2.2.2.2.2.2.2 hvt
  | volCplxLoad hv => simp [htv] at hv
  | nullptrAccess hn => cases k <;> simp [NullptrRedex, htq] at hn
  | bitField _ hbf => cases hbf; cases hk
  | volBitField hba =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := bfAccessed_conv hba
    cases hk
  | volAgg hacc _ _ htc =>
    cases k <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    rw [htq] at htc; cases htc
  | volVa hva => cases k <;> simp [vaAccessed] at hva
end

section
variable {L : Linked} {a : Act} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {ns : List (BitVec 8)} {cst fe : Bool}
  {rp : List ConvKind} {zty : QualType}

theorem ZPtr.inert_node (hz : ZPtr ⟨L, a⟩ m lv b off al ns) {k : RExpr} (hk : PE ⟨L, a⟩ m lv k) :
    Inert L a m (.op (.conv .lvalue lv cst fe rp) zty [k]) := by
  obtain ⟨q', htq, htv⟩ := ptrTy_ty hz.ty
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv <;> simp_all
    notVolRedex := by unfold VolRedex; split <;> simp_all
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      obtain ⟨-, -, ⟨c', hc'⟩, -⟩ := hagg
      change lv.ty.ty = _ at hc'
      rw [htq] at hc'; cases hc'
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := hz.not_redUB_node hk
    slice := fun hs => by
      obtain ⟨ps, fp, rfl, hf⟩ := hz.done_loc hk (hs.1 _ (by simp))
      obtain ⟨p, hp⟩ := hz.out _ .refl
      exact hz.red_exists hf hz.cell hp }
end

/-! ### The forms of the operand's evaluation -/

/-- **The forms of the evaluation of `lv`'s value**, `lv` holding the
integer bytes `ns`, with their memories: the source and the conversion over
`lv` partly evaluated in `m`, and each conversion of the bytes' value in
`m.bumpAmb`. -/
inductive ZLP (X : Ctx) (m : Mem) (lv : Ast.Expr) (cst fe : Bool) (rp : List ConvKind) (zty : QualType)
    (zcat : ValueCat) (zloc : SrcPos) (ns : List (BitVec 8)) : RExpr → Mem → Prop
  | src : ZLP X m lv cst fe rp zty zcat zloc ns (.src (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc)) m
  | node {k} : PE X m lv k → ZLP X m lv cst fe rp zty zcat zloc ns (.op (.conv .lvalue lv cst fe rp) zty [k]) m
  | val {p fp} : IntToPtr m (BitVec.ofNat 64 (natOfBytes ns)) p → Reads fp →
      ZLP X m lv cst fe rp zty zcat zloc ns (.val (.ptr p) fp) m.bumpAmb

section
variable {X : Ctx} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {ns : List (BitVec 8)} {cst fe : Bool}
  {rp : List ConvKind} {zty : QualType} {zcat : ValueCat} {zloc : SrcPos}

theorem ZLP.reads {r : RExpr} {m₁ : Mem} (h : ZLP X m lv cst fe rp zty zcat zloc ns r m₁) : Reads r.touched := by
  cases h with
  | src => exact reads_nil
  | node hk => simpa [RExpr.touched, touchedList] using hk.reads
  | val _ hf => exact hf

theorem ZLP.not_pend {st : PendStore} {r : RExpr} {m₁ : Mem}
    (h : ZLP X m lv cst fe rp zty zcat zloc ns (.pend st r) m₁) :
    False := by
  cases h

theorem ZLP.not_loc {p : Ptr} {fp : Footprint} {m₁ : Mem} (h : ZLP X m lv cst fe rp zty zcat zloc ns (.loc p fp) m₁) :
    False := by
  cases h

theorem ZLP.done_val {r : RExpr} {m₁ : Mem} (h : ZLP X m lv cst fe rp zty zcat zloc ns r m₁) (hd : r.done.isSome) :
    m₁ = m.bumpAmb ∧ ∃ p fp, r = .val (.ptr p) fp ∧ Reads fp ∧ IntToPtr m (BitVec.ofNat 64 (natOfBytes ns)) p := by
  cases h with
  | val hp hf => exact ⟨rfl, _, _, rfl, hf, hp⟩
  | _ => simp [RExpr.done] at hd

/-- **A step at a position of the operand**: to a form, with less work. -/
theorem ZLP.plug_red (hz : ZPtr X m lv b off al ns) {r r₀ x r' : RExpr} {m₁ m' : Mem}
    (h : ZLP X m lv cst fe rp zty zcat zloc ns r m₁) (hp : Plug r r₀ x r') (hr : Red X r₀ m₁ x m') :
    ZLP X m lv cst fe rp zty zcat zloc ns r' m' ∧ zlW lv r' < zlW lv r := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hr with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node (.src hz.good), by simp [zlW]⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node k hk =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k', hp', rfl⟩
    · obtain ⟨rfl, p, fp, hpi, rfl, hf⟩ := hz.red_node hk hr
      exact ⟨.val hpi hf, by simp [zlW]⟩
    · obtain ⟨rfl, hk', hlt⟩ := pe_plug_red hk hp' hr
      exact ⟨.node hk', by simp only [zlW]; omega⟩
  | val =>
    obtain ⟨rfl, -⟩ := plug_val hp
    cases hr
end

section
variable {L : Linked} {a : Act} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {ns : List (BitVec 8)} {cst fe : Bool}
  {rp : List ConvKind} {zty : QualType} {zcat : ValueCat} {zloc : SrcPos}

theorem ZLP.inert_at (hz : ZPtr ⟨L, a⟩ m lv b off al ns) {r : RExpr} {m₁ : Mem}
    (h : ZLP ⟨L, a⟩ m lv cst fe rp zty zcat zloc ns r m₁) {r₀ x r' : RExpr} (hp : Plug r r₀ x r') :
    Inert L a m₁ r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨k', hp', -⟩
    · exact hz.inert_node hk
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' hk; exact he₀.inert
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem ZLP.inert_ret (hz : ZPtr ⟨L, a⟩ m lv b off al ns) {r : RExpr} {m₁ : Mem}
    (h : ZLP ⟨L, a⟩ m lv cst fe rp zty zcat zloc ns r m₁) {r₀ x r' : RExpr} (hp : PlugRet r r₀ x r') :
    Inert L a m₁ r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plugRet_single hp with rfl | ⟨k', hp'⟩
    · exact hz.inert_node hk
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' hk; exact he₀.inert
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

theorem ZLP.progress (hz : ZPtr ⟨L, a⟩ m lv b off al ns) {r : RExpr} {m₁ : Mem}
    (h : ZLP ⟨L, a⟩ m lv cst fe rp zty zcat zloc ns r m₁) (hd : r.done = none) :
    ∃ r₀ x r' m', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ m₁ x m' := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, rfl, .unfold rfl⟩
  | @node k hk =>
    cases hdk : k.done with
    | none =>
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red hk hdk
      exact ⟨r₀, x, _, _, .kid (i := 0) rfl hp, he₀.not_builtin, hr⟩
    | some _ =>
      obtain ⟨ps, fp, rfl, hf⟩ := hz.done_loc hk (by simp [hdk])
      obtain ⟨r', m', hr⟩ := hz.red_exists (cst := cst) (fe := fe) (rp := rp) (zty := zty) hf hz.cell
        (hz.out _ .refl).choose_spec
      exact ⟨_, _, _, _, .here, rfl, hr⟩
  | val => simp [RExpr.done] at hd
end

/-! ### A right operand that may change the memory -/

/-- **`R` is the evaluation of an expression from memory `m₀` to a pointer,
its outcomes `Out`**: the forms `R r m` of its partly evaluated trees `r`
with their memories `m`, each keeping `K` of `m₀`, its footprint a read
(`Reads r.touched`) and not a top-level pending store (`.pend`), inert at
every position, closed under the steps at a
position with less work `w`, with a step when not done, and done only as
a pointer `q` in a memory `mf` with `Out q mf`, every pair `Out` admits
keeping `K` of `m₀`. The direction is from the evaluation to `Out`: each
result reached satisfies `Out`, and `Out` may admit pairs no evaluation
reaches. -/
structure RV (L : Linked) (a : Act) (K : BlockId → Prop) (m₀ : Mem) (R : RExpr → Mem → Prop) (w : RExpr → Nat)
    (Out : Ptr → Mem → Prop) : Prop where
  kept : ∀ r m, R r m → Kept K m₀ m
  reads : ∀ r m, R r m → Reads r.touched
  not_pend : ∀ st r m, ¬ R (.pend st r) m
  inert : ∀ r m, R r m → ∀ r₀ x r', Plug r r₀ x r' → Inert L a m r₀
  inertRet : ∀ r m, R r m → ∀ r₀ x r', PlugRet r r₀ x r' → Inert L a m r₀
  step : ∀ r m r₀ x r' m', R r m → Plug r r₀ x r' → Red ⟨L, a⟩ r₀ m x m' → R r' m' ∧ w r' < w r
  progress : ∀ r m, R r m → r.done = none →
    ∃ r₀ x r' m', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ m x m'
  done : ∀ r m, R r m → r.done.isSome → ∃ q fp, r = .val (.ptr q) fp ∧ Reads fp ∧ Out q m
  kept_f : ∀ q mf, Out q mf → Kept K m₀ mf

/-- **The read of integer bytes as an object pointer** is such an
evaluation, to each conversion of the bytes' value, in `m.bumpAmb`. -/
theorem ZPtr.rv {L : Linked} {a : Act} {K : BlockId → Prop} {m : Mem} {lv : Ast.Expr} {b off al : Nat}
    {ns : List (BitVec 8)} {cst fe : Bool} {rp : List ConvKind} {zty : QualType} {zcat : ValueCat} {zloc : SrcPos}
    (hz : ZPtr ⟨L, a⟩ m lv b off al ns) :
    RV L a K m (ZLP ⟨L, a⟩ m lv cst fe rp zty zcat zloc ns) (zlW lv)
      (fun p mf => IntToPtr m (BitVec.ofNat 64 (natOfBytes ns)) p ∧ mf = m.bumpAmb) where
  kept r m' h := by
    cases h with
    | val => exact Kept.of_blocks rfl (Nat.le_refl _)
    | _ => exact Kept.refl _
  reads _ _ h := h.reads
  not_pend _ _ _ h := h.not_pend
  inert _ _ h _ _ _ hp := h.inert_at hz hp
  inertRet _ _ h _ _ _ hp := h.inert_ret hz hp
  step _ _ _ _ _ _ h hp hr := h.plug_red hz hp hr
  progress _ _ h hd := h.progress hz hd
  done _ _ h hd := by obtain ⟨rfl, p, fp, rfl, hf, hp⟩ := h.done_val hd; exact ⟨p, fp, rfl, hf, hp, rfl⟩
  kept_f := by rintro p mf ⟨-, rfl⟩; exact Kept.of_blocks rfl (Nat.le_refl _)

/-! ### `x = rhs` for a pointer variable `x` and such a right operand -/

/-- The forms of the left operand, a variable designating block `b`. -/
def VarK (lhs : Ast.Expr) (b : BlockId) (k : RExpr) : Prop := k = .src lhs ∨ k = .loc (.blk b 0 .whole) []

/-- **The forms of the evaluation of `lhs = rhs`**, `lhs` a variable of
block `b`, the right operand evaluating by `R` from `m₀` to a pointer, its
outcomes `Out`: the source, the node, and for an outcome `q` in `mf` the
pending store and the value in `mf` with `q`'s fragments written. -/
inductive ZAR (lhs rhs : Ast.Expr) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (R : RExpr → Mem → Prop)
    (m₀ : Mem) (b : BlockId) (Out : Ptr → Mem → Prop) : RExpr → Mem → Prop
  | src : ZAR lhs rhs ty cat loc R m₀ b Out (.src (.mk (.assign lhs rhs) ty cat loc)) m₀
  | node {kl kr m} : VarK lhs b kl → R kr m → ZAR lhs rhs ty cat loc R m₀ b Out (.op (.assign lhs rhs) ty [kl, kr]) m
  | pend {q mf fp} : Out q mf →
      ZAR lhs rhs ty cat loc R m₀ b Out (.pend (asgLPend b 0 (ptrFrags q)) (.val (.ptr q) fp)) mf
  | done {q mf fp} : Out q mf →
      ZAR lhs rhs ty cat loc R m₀ b Out (.val (.ptr q) fp) (VerifiedCC.Logic.setMem mf b 0 (ptrFrags q))

/-- The work left in the evaluation of the assignment. -/
def zarW (w : RExpr → Nat) (rhs : Ast.Expr) : RExpr → Nat
  | .src _ => w (.src rhs) + 4
  | .op _ _ [kl, kr] => (if kl.done.isSome then 0 else 1) + w kr + 2
  | .pend _ _ => 1
  | _ => 0

/-- **The premises on the left operand**: a non-volatile variable of
pointer type, of block `b`, accessed with chunk `c` at alignment `al`,
`c` one of the two pointer chunks: `.ptr` (an object or `void` pointer)
or `.fnPtr` (a function pointer). Both store a pointer as its 8
fragments. -/
structure AsgVar (X : Ctx) (c : Chunk) (lhs : Ast.Expr) (b al : Nat) : Prop where
  var : ∃ r t l, lhs = .mk (.var r) t .lvalue l ∧ refBlock X r = some b
  ty : ptrTy lhs.ty = true
  vf : volFree X lhs = true
  chunk : c = .ptr ∨ c = .fnPtr
  acc : accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some (c, al)

section
variable {X : Ctx} {c : Chunk} {lhs : Ast.Expr} {b al : Nat}

theorem AsgVar.pe (h : AsgVar X c lhs b al) {k : RExpr} (hk : VarK lhs b k) (m : Mem) : PE X m lhs k := by
  obtain ⟨r, t, l, rfl, hr⟩ := h.var
  rcases hk with rfl | rfl
  · exact .src (.inr (.inl ⟨r, t, l, rfl, by simp [hr]⟩))
  · exact .loc hr

theorem AsgVar.varK (h : AsgVar X c lhs b al) {m : Mem} {k : RExpr} (hk : PE X m lhs k) : VarK lhs b k := by
  obtain ⟨r, t, l, rfl, hr⟩ := h.var
  rcases hk.var_cases with rfl | ⟨b', hb', rfl⟩
  · exact .inl rfl
  · rw [hr] at hb'; cases hb'; exact .inr rfl

theorem VarK.done {k : RExpr} (hk : VarK lhs b k) (hd : k.done.isSome) : k = .loc (.blk b 0 .whole) [] := by
  rcases hk with rfl | rfl
  · simp [RExpr.done] at hd
  · rfl

theorem VarK.reads {k : RExpr} (hk : VarK lhs b k) : Reads k.touched := by
  rcases hk with rfl | rfl <;> exact reads_nil

theorem AsgVar.vol (h : AsgVar X c lhs b al) : lhs.ty.quals.volatile = false ∧ ∃ q, lhs.ty.ty = .pointer q := by
  obtain ⟨q, hq, hv⟩ := ptrTy_ty h.ty; exact ⟨hv, q, hq⟩

/-- Both pointer chunks are 8 bytes wide. -/
theorem AsgVar.size (h : AsgVar X c lhs b al) : c.size = 8 := by
  rcases h.chunk with rfl | rfl <;> rfl

/-- Both pointer chunks encode a pointer as its fragments. -/
theorem AsgVar.encode (h : AsgVar X c lhs b al) (q : Ptr) : Mem.encode c (.ptr q) = some (ptrFrags q) := by
  rcases h.chunk with rfl | rfl <;> rfl
end

section
variable {L : Linked} {a : Act} {K : BlockId → Prop} {m₀ mf : Mem} {Out : Ptr → Mem → Prop} {R : RExpr → Mem → Prop}
  {w : RExpr → Nat}
  {q : Ptr} {c : Chunk} {lhs rhs : Ast.Expr} {b al : Nat} {ty : QualType}

theorem getElem_pair_pendR (hR : RV L a K m₀ R w Out) {kl kr r : RExpr} {m : Mem} {i : Nat} {st : PendStore}
    (hl : VarK lhs b kl) (hr : R kr m) (h : [kl, kr][i]? = some (.pend st r)) : False := by
  match i, h with
  | 0, h => simp at h; subst h; rcases hl with h | h <;> cases h
  | 1, h => simp at h; subst h; exact hR.not_pend _ _ _ hr

/-- The steps of the node with its operands evaluated that make a value:
the store. -/
theorem AsgVar.red_val (h : AsgVar ⟨L, a⟩ c lhs b al) (hR : RV L a K m₀ R w Out)
    (hs : ∀ q m, Out q m → SlotAt m b 0 8 al)
    {kl kr : RExpr} {m : Mem} (hl : VarK lhs b kl) (hr : R kr m) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.op (.assign lhs rhs) ty [kl, kr]) m (.val v' fp') m') :
    ∃ q, Out q m ∧ v' = .ptr q ∧ m' = VerifiedCC.Logic.setMem m b 0 (ptrFrags q) ∧
      fp'.getLast? = some (asgLTouch m lhs b 0 c) ∧ Reads fp'.dropLast := by
  obtain ⟨htv, q₀, hq₀⟩ := h.vol
  have hpl := h.pe hl m
  have ha := h.acc
  cases hred
  all_goals first
    | (simp_all [Ast.Expr.ty]; done)
    | (cases hpl; done)
    | skip
  have hacc := ‹accessOf L.target (L.enums a.unit) _ = some _›
  have hst := ‹m.Store _ _ _ _ _ _ _›
  rw [ha] at hacc
  simp only [Option.some.injEq, Prod.mk.injEq] at hacc
  obtain ⟨rfl, rfl⟩ := hacc
  obtain ⟨q, f₂, hkr, hf₂, hq⟩ := hR.done _ _ hr (by simp [RExpr.done])
  cases hkr
  have hkl := hl.done (by simp [RExpr.done])
  cases hkl
  obtain ⟨rfl, rfl, rfl⟩ := store_slot_inv (h.size ▸ hs _ _ hq) (h.encode q) hst
  refine ⟨q, hq, rfl, rfl, ?_, ?_⟩
  · simp [asgLTouch]
  · simpa using reads_append reads_nil hf₂

/-- **The steps of the node**: the store, made or deferred. -/
theorem AsgVar.red_node (h : AsgVar ⟨L, a⟩ c lhs b al) (hR : RV L a K m₀ R w Out)
    (hs : ∀ q m, Out q m → SlotAt m b 0 8 al)
    {kl kr : RExpr} {m : Mem} (hl : VarK lhs b kl) (hr : R kr m) {r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.op (.assign lhs rhs) ty [kl, kr]) m r' m') :
    ∃ q, Out q m ∧ ((∃ fp, r' = .val (.ptr q) fp ∧ m' = VerifiedCC.Logic.setMem m b 0 (ptrFrags q)) ∨
      (∃ fp, r' = .pend (asgLPend b 0 (ptrFrags q)) (.val (.ptr q) fp) ∧ m' = m)) := by
  have hpl := h.pe hl m
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨q, hq, rfl, rfl, -⟩ := h.red_val hR hs hl hr hred
    exact ⟨q, hq, .inl ⟨fp', rfl, rfl⟩⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₁ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨q, hq, rfl, rfl, hl', -⟩ := h.red_val hR hs hl hr hin
      rw [hl'] at hlast
      cases hlast
      obtain ⟨blk, hb, -⟩ := hs _ _ hq
      have hlen : (ptrFrags q).length = 8 := by simp [ptrFrags_length]
      simp only [asgLTouch] at hb₁ hb₂ ⊢
      rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
      rw [setMem_blocks_self hb] at hb₂
      have hbe := Option.some.inj hb₂; subst hbe
      refine ⟨q, hq, .inr ⟨fp₀, ?_, ?_⟩⟩
      · have := getBytes_setBytes_at blk 0 (ptrFrags q)
        rw [hlen] at this
        simp [asgLPend, this, rmwNode, h.size]
      · have := setMem_revert (m := m) hb (bs := ptrFrags q) (off := 0) rfl
        simpa [hlen, h.size] using this
    | pendLift _ hk => exact absurd hk (fun hk => getElem_pair_pendR hR hl hr hk)
  | .src _, hred => cases hred <;> (first | (cases hpl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .loc _ _, hred => cases hred <;> (first | (cases hpl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .op _ _ _, hred => cases hred <;> (first | (cases hpl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hpl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hpl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

end

section
variable {L : Linked} {a : Act} {K : BlockId → Prop} {m₀ mf : Mem} {Out : Ptr → Mem → Prop} {R : RExpr → Mem → Prop}
  {w : RExpr → Nat}
  {q : Ptr} {c : Chunk} {lhs rhs : Ast.Expr} {b al : Nat} {ty : QualType}

/-- The node with its operands evaluated has a step, in any memory where
the variable's bytes are a slot. -/
theorem AsgVar.red_exists (h : AsgVar ⟨L, a⟩ c lhs b al) {f₂ : Footprint} (hf₂ : Reads f₂) {m₁ : Mem}
    (hs : SlotAt m₁ b 0 8 al) :
    ∃ r' m', Red ⟨L, a⟩ (.op (.assign lhs rhs) ty [.loc (.blk b 0 .whole) [], .val (.ptr q) f₂]) m₁ r' m' := by
  obtain ⟨htv, -⟩ := h.vol
  exact ⟨_, _, .assign htv h.acc (noConflict_reads (by simp [reads_nil, hf₂]))
    (store_slot (h.size ▸ hs) (h.encode q)) (not_writeClash_reads (reads_append reads_nil hf₂) _)⟩

/-- **The node is not undefined.** -/
theorem AsgVar.not_redUB (h : AsgVar ⟨L, a⟩ c lhs b al) (hR : RV L a K m₀ R w Out)
    (hs : ∀ q m, Out q m → SlotAt m b 0 8 al)
    {kl kr : RExpr} {m : Mem} (hl : VarK lhs b kl) (hr : R kr m) :
    ¬ RedUB ⟨L, a⟩ (.op (.assign lhs rhs) ty [kl, kr]) m := by
  obtain ⟨htv, q₀, hq₀⟩ := h.vol
  have hpl := h.pe hl m
  intro hu
  cases hu with
  | placed hrm hs' hn =>
    obtain ⟨q, f₂, rfl, hf₂, hq⟩ := hR.done _ _ hr (hs'.1 _ (by simp))
    obtain rfl := hl.done (hs'.1 _ (by simp))
    exact hn (h.red_exists hf₂ (slotAt_revealMore hrm (hs _ _ hq)))
  | picked _ hrc =>
    obtain ⟨_, _, _, _, hrt, -⟩ := hrc
    simp [readTarget] at hrt
  | volObj hacc htv' hen hva hres hb₁ hvt hs' =>
    obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨q, -, -, -, hq⟩ := hR.done _ _ hr (by simp [RExpr.done])
    cases hl.done (by simp [RExpr.done])
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    exact not_volTouch (by simpa using namedObj_volFree h.vf) ((hs _ _ hq).nonvol hb₁) hvt
  | volCplxStore hvol => simp [htv] at hvol
  | nullptrAccess hn =>
    cases kl <;> cases kr <;> simp only [NullptrRedex] at hn <;> simp_all
  | bitField _ hbf => cases hbf; cases hpl
  | volBitField hba =>
    cases kl <;> cases kr <;> first | (simp [bfAccessed] at hba; done) | (cases hpl <;> simp_all [bfAccessed])
  | volAgg hacc _ _ htc =>
    obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    simp_all
  | earlyRead hl' => simp [compoundLhs] at hl'
  | earlyVolObj hl' => simp [compoundLhs] at hl'
  | volVa hva => simp [vaAccessed] at hva

theorem AsgVar.inert_node (h : AsgVar ⟨L, a⟩ c lhs b al) (hR : RV L a K m₀ R w Out)
    (hs : ∀ q m, Out q m → SlotAt m b 0 8 al)
    {kl kr : RExpr} {m : Mem} (hl : VarK lhs b kl) (hr : R kr m) :
    Inert L a m (.op (.assign lhs rhs) ty [kl, kr]) := by
  obtain ⟨htv, q₀, hq₀⟩ := h.vol
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by
      intro _ _ _ _ hv
      cases hv with
      | store hvol => simp [htv] at hvol
    notVolRedex := by cases kl <;> cases kr <;> simp [VolRedex, htv]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn, *] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := h.not_redUB hR hs hl hr
    slice := fun hs' => by
      obtain ⟨q, f₂, rfl, hf₂, hq⟩ := hR.done _ _ hr (hs'.1 _ (by simp))
      obtain rfl := hl.done (hs'.1 _ (by simp))
      exact h.red_exists hf₂ (hs _ _ hq) }

theorem red_pendPtr (hs : SlotAt mf b 0 8 al) {fp : Footprint} {r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.pend (asgLPend b 0 (ptrFrags q)) (.val (.ptr q) fp)) mf r' m') :
    r' = .val (.ptr q) fp ∧ m' = VerifiedCC.Logic.setMem mf b 0 (ptrFrags q) := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', -⟩ := hs
    simp only [asgLPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [VerifiedCC.Logic.setMem, hb', asgLPend]⟩

theorem inert_pendPtr (hs : SlotAt mf b 0 8 al) {fp : Footprint} :
    Inert L a mf (.pend (asgLPend b 0 (ptrFrags q)) (.val (.ptr q) fp)) := by
  have hfire : ∀ m₁, SlotAt m₁ b 0 8 al →
      ∃ r' m', Red ⟨L, a⟩ (.pend (asgLPend b 0 (ptrFrags q)) (.val (.ptr q) fp)) m₁ r' m' := by
    intro m₁ hs
    obtain ⟨blk, hb, hok, -⟩ := hs
    exact ⟨_, _, .pendFire (by simpa [asgLPend] using hb) hok.2.1⟩
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ h; cases h
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intros; simp_all
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm _ hn => exact hn (hfire _ (slotAt_revealMore hrm hs))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ hs }

theorem not_exprConflict_nodeR (hR : RV L a K m₀ R w Out) {kl kr : RExpr} {m : Mem} (hl : VarK lhs b kl)
    (hr : R kr m) : ¬ ExprConflict (.op (.assign lhs rhs) ty [kl, kr]) :=
  not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hl.reads (hR.reads _ _ hr))

/-- **The steps of the evaluation of the assignment**: silent, each to a
form of `ZAR` with less work. -/
theorem step_AR {E : EnvSpec} {log : List Event} (h : AsgVar ⟨L, a⟩ c lhs b al) (hR : RV L a K m₀ R w Out)
    (h₀ : R (.src rhs) m₀) (hs : ∀ q m, Out q m → SlotAt m b 0 8 al) {cat : ValueCat} {loc : SrcPos} {r : RExpr}
    {m' : Mem}
    (har : ZAR lhs rhs ty cat loc R m₀ b Out r m') (hd : r.done = none) {ec : ExprCont} {k : Cont}
    {stk : List Frame} (hc : NotAsm ec) {l : Option Event} {st : State} (hst : Step L E log (.expr r ec k a stk m') l st) :
    l = none ∧ ∃ r' m'', st = .expr r' ec k a stk m'' ∧ ZAR lhs rhs ty cat loc R m₀ b Out r' m'' ∧
      zarW w rhs r' < zarW w rhs r := by
  cases har with
  | src =>
    have hin : Inert L a m₀ (.src (.mk (.assign lhs rhs) ty cat loc)) := inert_src (by intros; simp)
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plug_src hp; exact hin)
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plugRet_src hp; exact hin)
      not_exprConflict_src hd hc hst
    obtain ⟨rfl, rfl⟩ := plug_src hp
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node (.inl rfl) h₀, by simp [zarW, RExpr.done]; omega⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node kl kr _ hl hr =>
    have hpos : ∀ r₀ x r', Plug (.op (.assign lhs rhs) ty [kl, kr]) r₀ x r' → Inert L a m' r₀ := by
      intro r₀ x r' hp
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact h.inert_node hR hs hl hr
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' (h.pe hl m'); exact he₀.inert
      · exact hR.inert _ _ hr _ _ _ hp'
    have hposr : ∀ r₀ x r', PlugRet (.op (.assign lhs rhs) ty [kl, kr]) r₀ x r' → Inert L a m' r₀ := by
      intro r₀ x r' hp
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact h.inert_node hR hs hl hr
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' (h.pe hl m'); exact he₀.inert
      · exact hR.inertRet _ _ hr _ _ _ hp'
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ :=
      step_inert hpos hposr (not_exprConflict_nodeR hR hl hr) hd hc hst
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
    · obtain ⟨q, hq, ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩⟩ := h.red_node hR hs hl hr hred
      · exact ⟨.done hq, by simp [zarW]⟩
      · exact ⟨.pend hq, by simp [zarW]⟩
    · rcases hl with rfl | rfl
      · obtain ⟨rfl, hk', hlt⟩ := pe_plug_red (h.pe (.inl rfl) m') hp' hred
        rcases h.varK hk' with rfl | rfl
        · exact absurd hlt (Nat.lt_irrefl _)
        · exact ⟨.node (.inr rfl) hr, by simp [zarW, RExpr.done]⟩
      · obtain ⟨rfl, rfl⟩ := plug_loc hp'
        cases hred
    · obtain ⟨hr', hlt⟩ := hR.step _ _ _ _ _ _ hr hp' hred
      exact ⟨.node hl hr', by simp only [zarW]; omega⟩
  | @pend q mf fp hq =>
    have hpos : ∀ r₀ x r', Plug (.pend (asgLPend b 0 (ptrFrags q)) (.val (.ptr q) fp)) r₀ x r' →
        Inert L a m' r₀ := by
      intro r₀ x r' hp
      cases hp with
      | here => exact inert_pendPtr (hs _ _ hq)
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x r', PlugRet (.pend (asgLPend b 0 (ptrFrags q)) (.val (.ptr q) fp)) r₀ x r' →
        Inert L a m' r₀ := by
      intro r₀ x r' hp
      cases hp with
      | here => exact inert_pendPtr (hs _ _ hq)
      | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert hpos hposr not_exprConflict_pend hd hc hst
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_pendPtr (hs _ _ hq) hred
      exact ⟨.done hq, by simp [zarW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => simp [RExpr.done] at hd

theorem step_AR_exists {E : EnvSpec} {log : List Event} (h : AsgVar ⟨L, a⟩ c lhs b al) (hR : RV L a K m₀ R w Out)
    (hs : ∀ q m, Out q m → SlotAt m b 0 8 al) {cat : ValueCat} {loc : SrcPos} {r : RExpr} {m' : Mem}
    (har : ZAR lhs rhs ty cat loc R m₀ b Out r m') (hd : r.done = none) {ec : ExprCont} {k : Cont}
    {stk : List Frame} : ∃ st, Step L E log (.expr r ec k a stk m') none st := by
  cases har with
  | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
  | @node kl kr _ hl hr =>
    have hnc := not_exprConflict_nodeR (ty := ty) (rhs := rhs) hR hl hr
    cases hdl : kl.done with
    | none =>
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red (h.pe hl m') hdl
      exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
    | some _ =>
      cases hdr : kr.done with
      | none =>
        obtain ⟨r₀, x, r', m'', hp, hbi, hred⟩ := hR.progress _ _ hr hdr
        exact step_of_red hnc hbi (.kid (i := 1) rfl hp) hred
      | some _ =>
        obtain ⟨q, f₂, rfl, hf₂, hq⟩ := hR.done _ _ hr (by simp [hdr])
        obtain rfl := hl.done (by simp [hdl])
        obtain ⟨r', m'', hred⟩ := h.red_exists (ty := ty) (rhs := rhs) (q := q) hf₂ (hs _ _ hq)
        exact step_of_red hnc rfl .here hred
  | pend hq =>
    obtain ⟨blk, hb, hok, -⟩ := hs _ _ hq
    exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [asgLPend] using hb) hok.2.1)
  | done => simp [RExpr.done] at hd

end

/-! ### The Reach rules -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {m₀ mf : Mem} {Out : Ptr → Mem → Prop} {R : RExpr → Mem → Prop} {w : RExpr → Nat} {q : Ptr} {c : Chunk}
  {lhs rhs : Ast.Expr}
  {b al : Nat} {ty : QualType} {cat : ValueCat} {loc : SrcPos}

/-- **`lhs = rhs`, `rhs` evaluating by `R`, its outcomes `Out`**, runs
silently to the pointer `q` of whichever outcome `rhs` reaches, in its
memory `mf` with `q`'s fragments written into `lhs`'s block; the
continuation `hk` must cover every pair `Out` admits. -/
theorem reach_assignR (hIK : IKeep I K) (h : AsgVar ⟨L, a⟩ c lhs b al) (hR : RV L a K m₀ R w Out)
    (h₀ : R (.src rhs) m₀) (hs : ∀ q m, Out q m → SlotAt m b 0 8 al) (hKb : ¬ K b) {ec : ExprCont} {k : Cont}
    {stk : List Frame}
    (hc : NotAsm ec) (hI : I (.expr (.src (.mk (.assign lhs rhs) ty cat loc)) ec k a stk m₀, log))
    (hk : ∀ q mf fp, Out q mf →
      I (.expr (.val (.ptr q) fp) ec k a stk (VerifiedCC.Logic.setMem mf b 0 (ptrFrags q)), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.ptr q) fp) ec k a stk (VerifiedCC.Logic.setMem mf b 0 (ptrFrags q)), log)) :
    Reach (openLTS L E) I W Q (.expr (.src (.mk (.assign lhs rhs) ty cat loc)) ec k a stk m₀, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (.mk (.assign lhs rhs) ty cat loc)) ec k a stk m₀) rfl
    (ZAR lhs rhs ty cat loc R m₀ b Out) (zarW w rhs) ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m' har
    cases har with
    | src => exact Kept.refl _
    | node _ hr => exact hR.kept _ _ hr
    | pend hq => exact hR.kept_f _ _ hq
    | done hq => exact (hR.kept_f _ _ hq).trans (Kept.setMem hKb 0 _)
  · intro r m' har hd; exact step_AR_exists h hR hs har hd
  · intro r m' har hd l st hst; exact step_AR h hR h₀ hs har hd hc hst
  · intro r m' har hd hI'
    cases har with
    | done hq => exact hk _ _ _ hq hI'
    | node _ hr =>
      simp [RExpr.done] at hd
    | _ => simp [RExpr.done] at hd

/-- **The statement `lhs = rhs;`** (`reach_assignR`). -/
theorem reach_assignRStmt (hIK : IKeep I K) (h : AsgVar ⟨L, a⟩ c lhs b al) (hR : RV L a K m₀ R w Out)
    (h₀ : R (.src rhs) m₀) (hs : ∀ q m, Out q m → SlotAt m b 0 8 al) (hKb : ¬ K b) {k : Cont} {stk : List Frame}
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m₀, log))
    (hk : ∀ q mf, Out q mf → I (.stmt .null k a stk (VerifiedCC.Logic.setMem mf b 0 (ptrFrags q)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (VerifiedCC.Logic.setMem mf b 0 (ptrFrags q)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m₀, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_assignR hIK h hR h₀ hs hKb notAsm_discard hI₀ fun q mf _ hq hI₁ =>
      Only.reachSame hIK only_discardV rfl rfl hI₁ (hk q mf hq)

end

/-! ### `lv == q` over the object pointer read -/

theorem cellsLE_of_blocks {m₁ m : Mem} (h : m₁.blocks = m.blocks) (hc : m₁.choiceOf = m.choiceOf) :
    CellsLE m₁ m := ⟨fun b => by
  have := ShapeLE.refl m b
  unfold ShapeLE at this ⊢
  rw [h]; exact this, fun i hi => by rw [hc]; exact hi⟩

section
variable {X : Ctx} {m : Mem} {lv : Ast.Expr} {ns : List (BitVec 8)} {cst fe : Bool} {rp : List ConvKind}
  {zty : QualType} {zcat : ValueCat} {zloc : SrcPos}

theorem ZLP.toZL (hnz : NoZeroAddr m) {r : RExpr} {m₁ : Mem}
    (h : ZLP X m lv cst fe rp zty zcat zloc (List.replicate 8 0) r m₁) : ZL X m₁ lv cst fe rp zty zcat zloc r := by
  cases h with
  | src => exact .src
  | node hk => exact .node hk
  | val hp hf => rw [intToPtr_zeroBytes hnz hp]; exact .val hf

theorem ZLP.blocks {r : RExpr} {m₁ : Mem} (h : ZLP X m lv cst fe rp zty zcat zloc ns r m₁) : m₁.blocks = m.blocks := by
  cases h <;> rfl

theorem ZLP.choice {r : RExpr} {m₁ : Mem} (h : ZLP X m lv cst fe rp zty zcat zloc ns r m₁) :
    m₁.choiceOf = m.choiceOf := by
  cases h <;> rfl

theorem ZLP.next {r : RExpr} {m₁ : Mem} (h : ZLP X m lv cst fe rp zty zcat zloc ns r m₁) : m₁.next = m.next := by
  cases h <;> rfl
end

/-! ### The test operand holding the whole fragments of `.addr 0` -/

/-- **`lv` is a non-volatile lvalue of object pointer type designating
the whole fragments of the null pointer** at offset `off` of block `b`
(`ptrCellAt`, whose `ReadOK` asks the whole block to have no volatile
bit): its read (`Decode.ptrWhole`) gives `.addr 0`, the memory unchanged.
`ZPtr` with zero bytes is the other representation of a null test
operand (`NullRd`). -/
structure ZAddr (X : Ctx) (m : Mem) (lv : Ast.Expr) (b off al : Nat) : Prop where
  ty : ptrTy lv.ty = true
  acc : accessOf X.L.target (X.L.enums X.act.unit) lv.ty = some (.ptr, al)
  vf : volFree X lv = true
  good : Good X m lv
  loc : ∃ ps, locVal X m lv = some (.blk b off ps)
  cell : ptrCellAt m b off al = some (.addr 0)

section
variable {X : Ctx} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {cst fe : Bool} {rp : List ConvKind} {zty : QualType}
  {zcat : ValueCat} {zloc : SrcPos}

theorem ZAddr.done_loc (hz : ZAddr X m lv b off al) {k : RExpr} (hk : PE X m lv k) (hd : k.done.isSome) :
    ∃ ps fp, k = .loc (.blk b off ps) fp ∧ Reads fp := by
  obtain ⟨ps, hloc⟩ := hz.loc
  obtain ⟨q, fp, hq, hf, rfl⟩ := hk.done_loc hd (by simp [hloc])
  rw [hloc] at hq; cases hq
  exact ⟨ps, fp, rfl, hf⟩

theorem ZAddr.red_exists (hz : ZAddr X m lv b off al) {ps : PtrSub} {fp : Footprint} (hf : Reads fp) {m₁ : Mem}
    (hc : ptrCellAt m₁ b off al = some (.addr 0)) :
    ∃ r' m', Red X (.op (.conv .lvalue lv cst fe rp) zty [.loc (.blk b off ps) fp]) m₁ r' m' := by
  obtain ⟨q', -, htv⟩ := ptrTy_ty hz.ty
  exact ⟨_, _, .load htv hz.acc (loadV_ptrCellAt (.inl rfl) hc) (not_writeClash_reads hf _)⟩

/-- **The steps of the read**: to `.addr 0`, the memory unchanged. -/
theorem ZAddr.red_node (hz : ZAddr X m lv b off al) {k : RExpr} (hk : PE X m lv k) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.conv .lvalue lv cst fe rp) zty [k]) m r' m') :
    m' = m ∧ ∃ fp, r' = .val (.ptr (.addr 0)) fp ∧ Reads fp := by
  obtain ⟨q', htq, htv⟩ := ptrTy_ty hz.ty
  obtain ⟨ps, hloc⟩ := hz.loc
  cases hr
  case load =>
    obtain ⟨hq, hf⟩ := hk.loc_inv (locVal_not_slit hloc)
    rw [hloc] at hq; cases hq
    have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) lv.ty = _›
    rw [hz.acc] at hacc; cases hacc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_ptrCellAt_inv (.inl rfl) hz.cell ‹m.LoadV _ _ _ _ _ _ _›
    exact ⟨rfl, _, rfl, reads_append hf (by intro t ht; simp at ht; subst ht; rfl)⟩
  all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
  all_goals first
    | (cases hk; done)
    | (obtain ⟨_, _, h, _⟩ := hz.done_loc hk rfl; cases h; done)
    | (rename_i h; have := getElem_singleton_pend h; subst this; exact hk.not_pend.elim)

/-- **The read is not undefined.** -/
theorem ZAddr.not_redUB_node (hz : ZAddr X m lv b off al) {k : RExpr} (hk : PE X m lv k) :
    ¬ RedUB X (.op (.conv .lvalue lv cst fe rp) zty [k]) m := by
  obtain ⟨q', htq, htv⟩ := ptrTy_ty hz.ty
  obtain ⟨ps₀, hloc⟩ := hz.loc
  intro hu
  cases hu with
  | placed hrm hs hn =>
    obtain ⟨ps, fp, rfl, hf⟩ := hz.done_loc hk (hs.1 _ (by simp))
    exact hn (hz.red_exists hf (ptrCellAt_le (shapeLE_revealMore hrm b) hz.cell))
  | picked hrm hrc hpk hs hn =>
    obtain ⟨ps, fp, rfl, hf⟩ := hz.done_loc hk (hs.1 _ (by simp))
    obtain ⟨t, p, c, al', hrt, ha, -, hsz, hres⟩ := hrc
    simp only [readTarget, Option.some.injEq, Prod.mk.injEq] at hrt
    obtain ⟨rfl, rfl⟩ := hrt
    rw [hz.acc] at ha; cases ha
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    cases hpk with
    | mk hb₀ _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      obtain ⟨blk, hb, -, hw⟩ := ptrCellAt_some (ptrCellAt_le (shapeLE_revealMore hrm _) hz.cell)
      rw [hb₀] at hb; cases hb
      exact wholePtr_getBytes_ne_undef hw (by simp [Chunk.size] at hsz; omega) hu
  | volObj hacc htv' hen hva hres hb hvt hs =>
    cases k <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    obtain ⟨hq, -⟩ := hk.loc_inv (locVal_not_slit hloc)
    rw [hloc] at hq; cases hq
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    obtain ⟨blk, hb', hok, -⟩ := ptrCellAt_some hz.cell
    rw [hb] at hb'; cases hb'
    exact not_volTouch (by simpa using namedObj_volFree hz.vf) hok.2.2.2.2.2.2.2 hvt
  | volCplxLoad hv => simp [htv] at hv
  | nullptrAccess hn => cases k <;> simp [NullptrRedex, htq] at hn
  | bitField _ hbf => cases hbf; cases hk
  | volBitField hba =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := bfAccessed_conv hba
    cases hk
  | volAgg hacc _ _ htc =>
    cases k <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    rw [htq] at htc; cases htc
  | volVa hva => cases k <;> simp [vaAccessed] at hva

/-- **A step at a position of the operand** (`ZL`): the memory
unchanged, less work. -/
theorem ZAddr.plug_red (hz : ZAddr X m lv b off al) {r r₀ x r' : RExpr} (h : ZL X m lv cst fe rp zty zcat zloc r)
    (hp : Plug r r₀ x r') {m' : Mem} (hr : Red X r₀ m x m') :
    m' = m ∧ ZL X m lv cst fe rp zty zcat zloc r' ∧ zlW lv r' < zlW lv r := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hr with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨rfl, .node (.src hz.good), by simp [zlW]⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node k hk =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k', hp', rfl⟩
    · obtain ⟨rfl, fp, rfl, hf⟩ := hz.red_node hk hr
      exact ⟨rfl, .val hf, by simp [zlW]⟩
    · obtain ⟨rfl, hk', hlt⟩ := pe_plug_red hk hp' hr
      exact ⟨rfl, .node hk', by simp only [zlW]; omega⟩
  | val =>
    obtain ⟨rfl, -⟩ := plug_val hp
    cases hr
end

section
variable {L : Linked} {a : Act} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {cst fe : Bool} {rp : List ConvKind}
  {zty : QualType} {zcat : ValueCat} {zloc : SrcPos}

theorem ZAddr.inert_node (hz : ZAddr ⟨L, a⟩ m lv b off al) {k : RExpr} (hk : PE ⟨L, a⟩ m lv k) :
    Inert L a m (.op (.conv .lvalue lv cst fe rp) zty [k]) := by
  obtain ⟨q', htq, htv⟩ := ptrTy_ty hz.ty
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv <;> simp_all
    notVolRedex := by unfold VolRedex; split <;> simp_all
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      obtain ⟨-, -, ⟨c', hc'⟩, -⟩ := hagg
      change lv.ty.ty = _ at hc'
      rw [htq] at hc'; cases hc'
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := hz.not_redUB_node hk
    slice := fun hs => by
      obtain ⟨ps, fp, rfl, hf⟩ := hz.done_loc hk (hs.1 _ (by simp))
      exact hz.red_exists hf hz.cell }

theorem ZAddr.inert_at (hz : ZAddr ⟨L, a⟩ m lv b off al) {r : RExpr} (h : ZL ⟨L, a⟩ m lv cst fe rp zty zcat zloc r)
    {r₀ x r' : RExpr} (hp : Plug r r₀ x r') : Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨k', hp', -⟩
    · exact hz.inert_node hk
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' hk; exact he₀.inert
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem ZAddr.inert_ret (hz : ZAddr ⟨L, a⟩ m lv b off al) {r : RExpr} (h : ZL ⟨L, a⟩ m lv cst fe rp zty zcat zloc r)
    {r₀ x r' : RExpr} (hp : PlugRet r r₀ x r') : Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plugRet_single hp with rfl | ⟨k', hp'⟩
    · exact hz.inert_node hk
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' hk; exact he₀.inert
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

/-- **The operand not done has a redex with a step.** -/
theorem ZAddr.progress (hz : ZAddr ⟨L, a⟩ m lv b off al) {r : RExpr} (h : ZL ⟨L, a⟩ m lv cst fe rp zty zcat zloc r)
    (hd : r.done = none) : ∃ r₀ x r' m', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ m x m' := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, rfl, .unfold rfl⟩
  | @node k hk =>
    cases hdk : k.done with
    | none =>
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red hk hdk
      exact ⟨r₀, x, _, _, .kid (i := 0) rfl hp, he₀.not_builtin, hr⟩
    | some _ =>
      obtain ⟨ps, fp, rfl, hf⟩ := hz.done_loc hk (by simp [hdk])
      obtain ⟨r', m', hr⟩ := hz.red_exists (cst := cst) (fe := fe) (rp := rp) (zty := zty) hf hz.cell
      exact ⟨_, _, _, _, .here, rfl, hr⟩
  | val => simp [RExpr.done] at hd
end

/-- **The 8 bytes at offset `off` of block `b` read, as an object
pointer, as the null pointer `.addr 0`**, with `M₁` the memory after the
read: integer zero bytes (`ZeroCell`), whose read (`Decode.ptrInts`)
bumps the ambiguity counter and gives `.addr 0` where no block is at
address 0 (`NoZeroAddr`, which the rule takes from the frame's `MemOK`;
`intToPtr_zeroBytes`), or the whole fragments of `.addr 0`
(`ptrCellAt`), whose read (`Decode.ptrWhole`) leaves the memory as it
is. -/
inductive NullCell (m : Mem) (b : BlockId) (off al : Nat) : Mem → Prop
  | zero : ZeroCell m b off al → NullCell m b off al m.bumpAmb
  | addr : ptrCellAt m b off al = some (.addr 0) → NullCell m b off al m

/-- **An object pointer lvalue `lv` whose read gives `.addr 0`**, `M₁`
the memory after the read: `ZPtr` with zero bytes (`M₁ = m.bumpAmb`), or
`ZAddr` (`M₁ = m`). `NullRd.ofCell` builds it from `NullCell`. -/
inductive NullRd (X : Ctx) (m : Mem) (lv : Ast.Expr) (b off al : Nat) : Mem → Prop
  | zero : ZPtr X m lv b off al (List.replicate 8 0) → NullRd X m lv b off al m.bumpAmb
  | addr : ZAddr X m lv b off al → NullRd X m lv b off al m

section
variable {X : Ctx} {m M₁ : Mem} {lv : Ast.Expr} {b off al : Nat}

theorem NullRd.ofCell (hty : ptrTy lv.ty = true)
    (hacc : accessOf X.L.target (X.L.enums X.act.unit) lv.ty = some (.ptr, al))
    (hvf : volFree X lv = true) (hgood : Good X m lv) {ps : PtrSub} (hloc : locVal X m lv = some (.blk b off ps))
    (hok : MemOK m) (h : NullCell m b off al M₁) : NullRd X m lv b off al M₁ := by
  cases h with
  | zero hc => exact .zero ⟨hty, hacc, hvf, hgood, ⟨ps, hloc⟩, hc.intCell, hok⟩
  | addr hc => exact .addr ⟨hty, hacc, hvf, hgood, ⟨ps, hloc⟩, hc⟩

theorem NullRd.blocks (h : NullRd X m lv b off al M₁) : M₁.blocks = m.blocks := by
  cases h <;> rfl

theorem NullRd.next (h : NullRd X m lv b off al M₁) : M₁.next = m.next := by
  cases h <;> rfl
end

/-- **The forms of the evaluation of `lv == nb` or `lv != nb`** (`o`),
`lv`'s read giving `.addr 0` (`NullRd`), indexed by the memory `M₁` after
that read, with their memories: the source in `m`; the node with the
operands partly evaluated, `nb`'s in the memory of `lv`'s form, for zero
bytes (`ZPtr`, `ZLP`; `M₁ = m.bumpAmb`) or the whole fragments of
`.addr 0` (`ZAddr`, `ZL`; `M₁ = m`); and the value, in `M₁` with the
comparison observed. -/
inductive ZCP (X : Ctx) (m : Mem) (lv : Ast.Expr) (b off al : Nat) (cst fe : Bool) (rp : List ConvKind)
    (zty : QualType) (zcat : ValueCat) (zloc : SrcPos) (o : CmpOp) (nb : Ast.Expr) (fe₂ : Bool) (ty : QualType)
    (cat : ValueCat) (loc : SrcPos) : Mem → RExpr → Mem → Prop
  | src {M₁} : ZCP X m lv b off al cst fe rp zty zcat zloc o nb fe₂ ty cat loc M₁
      (.src (.mk (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty cat loc)) m
  | node {ka kb m₁} : ZPtr X m lv b off al (List.replicate 8 0) →
      ZLP X m lv cst fe rp zty zcat zloc (List.replicate 8 0) ka m₁ → PE X m₁ nb kb →
      ZCP X m lv b off al cst fe rp zty zcat zloc o nb fe₂ ty cat loc m.bumpAmb
        (.op (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty [ka, kb]) m₁
  | addr {ka kb} : ZAddr X m lv b off al → ZL X m lv cst fe rp zty zcat zloc ka → PE X m nb kb →
      ZCP X m lv b off al cst fe rp zty zcat zloc o nb fe₂ ty cat loc m
        (.op (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty [ka, kb]) m
  | val {M₁ fp} : Reads fp → ZCP X m lv b off al cst fe rp zty zcat zloc o nb fe₂ ty cat loc M₁
      (.val (.int (zcmp o)) fp) (M₁.observe (.addr 0) (.addr 0) true)

section
variable {L : Linked} {a : Act} {m M₁ : Mem} {lv : Ast.Expr} {b off al : Nat} {cst fe : Bool} {rp : List ConvKind}
  {zty : QualType} {zcat : ValueCat} {zloc : SrcPos} {o : CmpOp} {nb : Ast.Expr} {fe₂ : Bool} {ty : QualType}
  {cat : ValueCat} {loc : SrcPos}

theorem ZCP.blocks (hT : NullRd ⟨L, a⟩ m lv b off al M₁) {r : RExpr} {m₁ : Mem}
    (h : ZCP ⟨L, a⟩ m lv b off al cst fe rp zty zcat zloc o nb fe₂ ty cat loc M₁ r m₁) : m₁.blocks = m.blocks := by
  cases h with
  | node _ ha _ => exact ha.blocks
  | val => exact hT.blocks
  | _ => rfl

theorem ZCP.next (hT : NullRd ⟨L, a⟩ m lv b off al M₁) {r : RExpr} {m₁ : Mem}
    (h : ZCP ⟨L, a⟩ m lv b off al cst fe rp zty zcat zloc o nb fe₂ ty cat loc M₁ r m₁) : m₁.next = m.next := by
  cases h with
  | node _ ha _ => exact ha.next
  | val => exact hT.next
  | _ => rfl

theorem ZCP.reads {r : RExpr} {m₁ : Mem}
    (h : ZCP ⟨L, a⟩ m lv b off al cst fe rp zty zcat zloc o nb fe₂ ty cat loc M₁ r m₁) : Reads r.touched := by
  cases h with
  | src => exact reads_nil
  | node _ ha hb => simpa [RExpr.touched, touchedList] using reads_append ha.reads hb.reads
  | addr _ ha hb => simpa [RExpr.touched, touchedList] using reads_append ha.reads hb.reads
  | val hf => exact hf

theorem ZCP.not_pend {st : PendStore} {r : RExpr} {m₁ : Mem}
    (h : ZCP ⟨L, a⟩ m lv b off al cst fe rp zty zcat zloc o nb fe₂ ty cat loc M₁ (.pend st r) m₁) : False := by
  cases h

theorem ZCP.done {r : RExpr} {m₁ : Mem}
    (h : ZCP ⟨L, a⟩ m lv b off al cst fe rp zty zcat zloc o nb fe₂ ty cat loc M₁ r m₁) (hd : r.done.isSome) :
    m₁ = M₁.observe (.addr 0) (.addr 0) true ∧ ∃ fp, r = .val (.int (zcmp o)) fp ∧ Reads fp := by
  cases h with
  | val hf => exact ⟨rfl, _, rfl, hf⟩
  | _ => simp [RExpr.done] at hd

theorem ZCP.inert_at (ho : o = .eq ∨ o = .ne) (hnb : ptrVal ⟨L, a⟩ m nb = some (.addr 0)) {r : RExpr} {m₁ : Mem}
    (h : ZCP ⟨L, a⟩ m lv b off al cst fe rp zty zcat zloc o nb fe₂ ty cat loc M₁ r m₁) {r₀ x r' : RExpr}
    (hp : Plug r r₀ x r') : Inert L a m₁ r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hz ha hb =>
    have hnb' : ptrVal ⟨L, a⟩ _ nb = some (.addr 0) :=
      (vals_liveLE (cellsLE_of_blocks ha.blocks ha.choice).liveLE).2 _ _ hnb
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact inert_zcmp ho (ha.toZL hz.ok.noZeroAddr) hb hnb'
    · exact ha.inert_at hz hp'
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' hb; exact he₀.inert
  | addr hz ha hb =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact inert_zcmp ho ha hb hnb
    · exact hz.inert_at ha hp'
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' hb; exact he₀.inert
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem ZCP.inert_ret (ho : o = .eq ∨ o = .ne) (hnb : ptrVal ⟨L, a⟩ m nb = some (.addr 0)) {r : RExpr} {m₁ : Mem}
    (h : ZCP ⟨L, a⟩ m lv b off al cst fe rp zty zcat zloc o nb fe₂ ty cat loc M₁ r m₁) {r₀ x r' : RExpr}
    (hp : PlugRet r r₀ x r') : Inert L a m₁ r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hz ha hb =>
    have hnb' : ptrVal ⟨L, a⟩ _ nb = some (.addr 0) :=
      (vals_liveLE (cellsLE_of_blocks ha.blocks ha.choice).liveLE).2 _ _ hnb
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact inert_zcmp ho (ha.toZL hz.ok.noZeroAddr) hb hnb'
    · exact ha.inert_ret hz hp'
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' hb; exact he₀.inert
  | addr hz ha hb =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact inert_zcmp ho ha hb hnb
    · exact hz.inert_ret ha hp'
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' hb; exact he₀.inert
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

/-- **A step at a position of the comparison**: to a form, with less work;
from the source, to the node of the representation `NullRd` names. -/
theorem ZCP.plug_red (hT : NullRd ⟨L, a⟩ m lv b off al M₁) (ho : o = .eq ∨ o = .ne)
    (hnb : ptrVal ⟨L, a⟩ m nb = some (.addr 0)) {r r₀ x r' : RExpr} {m₁ m' : Mem}
    (h : ZCP ⟨L, a⟩ m lv b off al cst fe rp zty zcat zloc o nb fe₂ ty cat loc M₁ r m₁) (hp : Plug r r₀ x r')
    (hr : Red ⟨L, a⟩ r₀ m₁ x m') :
    ZCP ⟨L, a⟩ m lv b off al cst fe rp zty zcat zloc o nb fe₂ ty cat loc M₁ r' m' ∧ zcW lv nb r' < zcW lv nb r := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hr with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      cases hT with
      | zero hz => exact ⟨.node hz .src (.src (good_of_ptrVal hnb)), by simp [zcW, zlW]; omega⟩
      | addr hz => exact ⟨.addr hz .src (.src (good_of_ptrVal hnb)), by simp [zcW, zlW]; omega⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node ka kb m₁ hz ha hb =>
    have hnb' : ptrVal ⟨L, a⟩ m₁ nb = some (.addr 0) :=
      (vals_liveLE (cellsLE_of_blocks ha.blocks ha.choice).liveLE).2 _ _ hnb
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨ka', hp', rfl⟩ | ⟨kb', hp', rfl⟩
    · obtain ⟨fp, rfl, hf, rfl⟩ := red_zcmp ho (ha.toZL hz.ok.noZeroAddr) hb hnb' hr
      obtain ⟨rfl, -⟩ := ha.done_val (by
        cases ha with
        | val => rfl
        | src => cases hr <;> simp_all
        | node hk =>
          exfalso
          cases hr <;> simp_all)
      exact ⟨.val hf, by simp [zcW]⟩
    · obtain ⟨ha', hlt⟩ := ha.plug_red hz hp' hr
      have hm : m'.blocks = m₁.blocks := ha'.blocks.trans ha.blocks.symm
      exact ⟨.node hz ha' (hb.liveLE (cellsLE_of_blocks hm (ha'.choice.trans ha.choice.symm)).liveLE),
        by simp only [zcW]; omega⟩
    · obtain ⟨rfl, hb', hlt⟩ := pe_plug_red hb hp' hr
      exact ⟨.node hz ha hb', by simp only [zcW]; omega⟩
  | @addr ka kb hz ha hb =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨ka', hp', rfl⟩ | ⟨kb', hp', rfl⟩
    · obtain ⟨fp, rfl, hf, rfl⟩ := red_zcmp ho ha hb hnb hr
      exact ⟨.val hf, by simp [zcW]⟩
    · obtain ⟨rfl, ha', hlt⟩ := hz.plug_red ha hp' hr
      exact ⟨.addr hz ha' hb, by simp only [zcW]; omega⟩
    · obtain ⟨rfl, hb', hlt⟩ := pe_plug_red hb hp' hr
      exact ⟨.addr hz ha hb', by simp only [zcW]; omega⟩
  | val =>
    obtain ⟨rfl, -⟩ := plug_val hp
    cases hr

theorem ZCP.progress (ho : o = .eq ∨ o = .ne) (hnb : ptrVal ⟨L, a⟩ m nb = some (.addr 0)) {r : RExpr} {m₁ : Mem}
    (h : ZCP ⟨L, a⟩ m lv b off al cst fe rp zty zcat zloc o nb fe₂ ty cat loc M₁ r m₁) (hd : r.done = none) :
    ∃ r₀ x r' m', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ m₁ x m' := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, rfl, .unfold rfl⟩
  | @node ka kb m₁ hz ha hb =>
    have hnb' : ptrVal ⟨L, a⟩ m₁ nb = some (.addr 0) :=
      (vals_liveLE (cellsLE_of_blocks ha.blocks ha.choice).liveLE).2 _ _ hnb
    cases hda : ka.done with
    | none =>
      obtain ⟨r₀, x, r', m'', hp, hbi, hred⟩ := ha.progress hz hda
      exact ⟨r₀, x, _, _, .kid (i := 0) rfl hp, hbi, hred⟩
    | some _ =>
      cases hdb : kb.done with
      | none =>
        obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hb hdb
        exact ⟨r₀, x, _, _, .kid (i := 1) rfl hp, he₀.not_builtin, hred⟩
      | some _ =>
        obtain ⟨-, p, f₁, rfl, hf₁, hp⟩ := ha.done_val (by simp [hda])
        obtain rfl := intToPtr_zeroBytes hz.ok.noZeroAddr hp
        obtain ⟨q, f₂, hq, hf₂, rfl⟩ := hb.done_ptr (by simp [hdb]) (by simp [hnb'])
        rw [hnb'] at hq; cases hq
        obtain ⟨r', m'', hred⟩ := red_zcmp_exists (X := ⟨L, a⟩) (lv := lv) (cst := cst) (fe := fe) (rp := rp)
          (zty := zty) (zcat := zcat) (zloc := zloc) (nb := nb) (fe₂ := fe₂) (ty := ty) ho hf₁ hf₂ m₁
        exact ⟨_, _, _, _, .here, rfl, hred⟩
  | @addr ka kb hz ha hb =>
    cases hda : ka.done with
    | none =>
      obtain ⟨r₀, x, r', m'', hp, hbi, hred⟩ := hz.progress ha hda
      exact ⟨r₀, x, _, _, .kid (i := 0) rfl hp, hbi, hred⟩
    | some _ =>
      cases hdb : kb.done with
      | none =>
        obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hb hdb
        exact ⟨r₀, x, _, _, .kid (i := 1) rfl hp, he₀.not_builtin, hred⟩
      | some _ =>
        obtain ⟨f₁, rfl, hf₁⟩ := ha.done_val (by simp [hda])
        obtain ⟨q, f₂, hq, hf₂, rfl⟩ := hb.done_ptr (by simp [hdb]) (by simp [hnb])
        rw [hnb] at hq; cases hq
        obtain ⟨r', m'', hred⟩ := red_zcmp_exists (X := ⟨L, a⟩) (lv := lv) (cst := cst) (fe := fe) (rp := rp)
          (zty := zty) (zcat := zcat) (zloc := zloc) (nb := nb) (fe₂ := fe₂) (ty := ty) ho hf₁ hf₂ m
        exact ⟨_, _, _, _, .here, rfl, hred⟩
  | val => simp [RExpr.done] at hd

end

/-! ### `lv == q ? t : e` with the arm `t` evaluated by an `RV` -/

/-- The condition `lv == nb` of the conditional. -/
abbrev zcE (lv : Ast.Expr) (cst fe : Bool) (rp : List ConvKind) (zty : QualType) (zcat : ValueCat) (zloc : SrcPos)
    (nb : Ast.Expr) (fe₂ : Bool) (cty : QualType) (ccat : ValueCat) (cloc : SrcPos) : Ast.Expr :=
  .mk (.cmp .eq .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) cty ccat cloc

/-- **The forms of the evaluation of `lv == nb ? t : e`** (under the
premises of `NullRd.rvCond`, `lv`'s read giving `.addr 0` and `nb` a pure
null pointer, the condition is 1 and `t` is evaluated, C17 6.5.15p4),
the arm `t` evaluated by `Rt` from the condition's memory
`M₁.observe (.addr 0) (.addr 0) true` (`M₁` the memory after `lv`'s
read), its outcomes
`Out`: the source in `m`, the condition partly evaluated (`ZCP`), the arm
partly evaluated (`Rt`), and each outcome's pointer in its memory. -/
inductive CR (X : Ctx) (m : Mem) (lv : Ast.Expr) (b off al : Nat) (M₁ : Mem) (cst fe : Bool)
    (rp : List ConvKind) (zty : QualType) (zcat : ValueCat) (zloc : SrcPos) (nb : Ast.Expr) (fe₂ : Bool)
    (cty : QualType) (ccat : ValueCat) (cloc : SrcPos)
    (t e : Ast.Expr) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (Rt : RExpr → Mem → Prop)
    (Out : Ptr → Mem → Prop) : RExpr → Mem → Prop
  | src : CR X m lv b off al M₁ cst fe rp zty zcat zloc nb fe₂ cty ccat cloc t e ty cat loc Rt Out
      (.src (.mk (.cond (zcE lv cst fe rp zty zcat zloc nb fe₂ cty ccat cloc) t e) ty cat loc)) m
  | cnd {kc m₁} : ZCP X m lv b off al cst fe rp zty zcat zloc .eq nb fe₂ cty ccat cloc M₁ kc m₁ →
      CR X m lv b off al M₁ cst fe rp zty zcat zloc nb fe₂ cty ccat cloc t e ty cat loc Rt Out
        (.op (.cond (zcE lv cst fe rp zty zcat zloc nb fe₂ cty ccat cloc) t e) ty [kc]) m₁
  | arm {fp k m₁} : Reads fp → Rt k m₁ →
      CR X m lv b off al M₁ cst fe rp zty zcat zloc nb fe₂ cty ccat cloc t e ty cat loc Rt Out
        (.seqd (.cond (zcE lv cst fe rp zty zcat zloc nb fe₂ cty ccat cloc) t e) ty fp k) m₁
  | val {p mf fp} : Reads fp → Out p mf →
      CR X m lv b off al M₁ cst fe rp zty zcat zloc nb fe₂ cty ccat cloc t e ty cat loc Rt Out (.val (.ptr p) fp) mf

/-- The work left in the evaluation of the conditional. -/
def crW (lv nb t : Ast.Expr) (wt : RExpr → Nat) : RExpr → Nat
  | .src _ => μ (.src lv) + μ (.src nb) + 4 + wt (.src t) + 3
  | .op _ _ [k] => zcW lv nb k + wt (.src t) + 2
  | .seqd _ _ _ k => wt k + 1
  | _ => 0

theorem zcmp_eq : zcmp .eq = 1 := rfl

theorem not_arrIn_pointer {cs : Array Composite} {q : QualType} : ¬ ArrIn cs (.pointer q) := nofun

section
variable {L : Linked} {a : Act} {K : BlockId → Prop} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {cst fe : Bool}
  {rp : List ConvKind} {zty : QualType} {zcat : ValueCat} {zloc : SrcPos} {nb : Ast.Expr} {fe₂ : Bool}
  {cty : QualType} {ccat : ValueCat} {cloc : SrcPos} {t e : Ast.Expr} {ty : QualType} {cat : ValueCat}
  {loc : SrcPos} {Rt : RExpr → Mem → Prop} {wt : RExpr → Nat} {Out : Ptr → Mem → Prop}

theorem RV.not_loc {m₀ : Mem} {R : RExpr → Mem → Prop} {w : RExpr → Nat} (hR : RV L a K m₀ R w Out) {p : Ptr}
    {fp : Footprint} {m₁ : Mem} (h : R (.loc p fp) m₁) : False := by
  obtain ⟨_, _, he, -⟩ := hR.done _ _ h (by simp [RExpr.done])
  cases he

/-- **The conditional is such an evaluation**, with the arm's outcomes
`Out`, when the arm's evaluation is one from the memory after the
condition, `M₁.observe (.addr 0) (.addr 0) true` (`M₁` the memory after
`lv`'s read, `NullRd`), and the conditional's result type is a pointer type.
At nauty.c:393 the arm's pointer value comes from `PtrArm`. -/
theorem NullRd.rvCond {M₁ : Mem} (hN : NullRd ⟨L, a⟩ m lv b off al M₁)
    (hnb : ptrVal ⟨L, a⟩ m nb = some (.addr 0))
    {q : QualType} (hty : ty.ty = .pointer q)
    (hT : RV L a K (M₁.observe (.addr 0) (.addr 0) true) Rt wt Out)
    (hT₀ : Rt (.src t) (M₁.observe (.addr 0) (.addr 0) true)) :
    RV L a K m (CR ⟨L, a⟩ m lv b off al M₁ cst fe rp zty zcat zloc nb fe₂ cty ccat cloc t e ty cat loc Rt Out)
      (crW lv nb t wt) Out := by
  have ho : (CmpOp.eq) = .eq ∨ (CmpOp.eq) = .ne := .inl rfl
  have hk₁ : Kept K m (M₁.observe (.addr 0) (.addr 0) true) :=
    Kept.of_blocks hN.blocks (Nat.le_of_eq hN.next.symm)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p mf hp => hk₁.trans (hT.kept_f p mf hp)⟩
  · intro r m' h
    cases h with
    | src => exact Kept.refl _
    | cnd hc => exact Kept.of_blocks (hc.blocks hN) (Nat.le_of_eq (hc.next hN).symm)
    | arm _ hk => exact hk₁.trans (hT.kept _ _ hk)
    | val _ hp => exact hk₁.trans (hT.kept_f _ _ hp)
  · intro r m' h
    cases h with
    | src => exact reads_nil
    | cnd hc => simpa [RExpr.touched, touchedList] using hc.reads
    | arm hf hk => simpa [RExpr.touched] using reads_append hf (hT.reads _ _ hk)
    | val hf _ => exact hf
  · intro st r m' h; cases h
  · intro r m' h r₀ x r' hp
    cases h with
    | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
    | cnd hc =>
      rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
      · refine inert_cond_op (fun st r he => by subst he; exact hc.not_pend) (fun v fp he => ?_)
          (fun p fp he => by subst he; cases hc)
        subst he
        obtain ⟨-, fp', he, -⟩ := hc.done (by simp [RExpr.done])
        cases he; exact ⟨_, rfl⟩
      · exact hc.inert_at ho hnb hp'
    | arm _ hk =>
      rcases plug_seqd_inv hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
      · exact inert_cond_seqd (fun st r he => by subst he; exact hT.not_pend _ _ _ hk)
          (fun p fp he => by subst he; exact hT.not_loc hk)
      · exact hT.inert _ _ hk _ _ _ hp'
    | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val
  · intro r m' h r₀ x r' hp
    cases h with
    | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
    | cnd hc =>
      rcases plugRet_single hp with rfl | ⟨_, hp'⟩
      · refine inert_cond_op (fun st r he => by subst he; exact hc.not_pend) (fun v fp he => ?_)
          (fun p fp he => by subst he; cases hc)
        subst he
        obtain ⟨-, fp', he, -⟩ := hc.done (by simp [RExpr.done])
        cases he; exact ⟨_, rfl⟩
      · exact hc.inert_ret ho hnb hp'
    | arm _ hk =>
      rcases plugRet_seqd_inv hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
      · exact inert_cond_seqd (fun st r he => by subst he; exact hT.not_pend _ _ _ hk)
          (fun p fp he => by subst he; exact hT.not_loc hk)
      · exact hT.inertRet _ _ hk _ _ _ hp'
    | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val
  · intro r m₁ r₀ x r' m' h hp hr
    cases h with
    | src =>
      obtain ⟨rfl, rfl⟩ := plug_src hp
      obtain ⟨rfl, rfl⟩ := red_cond_src hr
      exact ⟨.cnd .src, by simp [crW, zcW]⟩
    | @cnd kc m₁ hc =>
      rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨kc', hp', rfl⟩
      · obtain ⟨v', fp, bb, rfl, hbb, rfl, rfl⟩ := red_cond_op (fun st r he => by subst he; exact hc.not_pend) hr
        obtain ⟨rfl, fp', he, hf⟩ := hc.done (by simp [RExpr.done])
        cases he
        rw [zcmp_eq] at hbb; simp [truth] at hbb; subst hbb
        refine ⟨.arm (reads_settle hf) hT₀, ?_⟩
        simp [crW, zcW]
      · obtain ⟨hc', hlt⟩ := hc.plug_red hN ho hnb hp' hr
        exact ⟨.cnd hc', by simp only [crW]; omega⟩
    | @arm fp k m₁ hf hk =>
      rcases plug_seqd_inv hp with ⟨rfl, rfl⟩ | ⟨k', hp', rfl⟩
      · obtain ⟨v', fp', g, rfl, hg, rfl, rfl⟩ := red_cond_seqd (fun st r he => by subst he; exact hT.not_pend _ _ _ hk) hr
        obtain ⟨p, fp'', he, hf', hpo⟩ := hT.done _ _ hk (by simp [RExpr.done])
        cases he
        rw [hty] at hg
        rcases hg with ⟨ha, -⟩ | ⟨-, rfl⟩
        · exact absurd ha not_arrIn_pointer
        · exact ⟨.val (by simpa using reads_append hf hf') hpo, by simp [crW]⟩
      · obtain ⟨hk', hlt⟩ := hT.step _ _ _ _ _ _ hk hp' hr
        exact ⟨.arm hf hk', by simp only [crW]; omega⟩
    | val =>
      obtain ⟨rfl, -⟩ := plug_val hp
      cases hr
  · intro r m₁ h hd
    cases h with
    | src => exact ⟨_, _, _, _, .here, rfl, .unfold rfl⟩
    | @cnd kc m₁ hc =>
      cases hdk : kc.done with
      | none =>
        obtain ⟨r₀, x, k', m', hp, hbi, hr⟩ := hc.progress ho hnb hdk
        exact ⟨r₀, x, _, _, .kid (i := 0) rfl hp, hbi, hr⟩
      | some _ =>
        obtain ⟨-, fp, rfl, -⟩ := hc.done (by simp [hdk])
        exact ⟨_, _, _, _, .here, rfl, .condL (b := true) (by rw [zcmp_eq]; simp [truth])⟩
    | @arm fp k m₁ hf hk =>
      cases hdk : k.done with
      | none =>
        obtain ⟨r₀, x, k', m', hp, hbi, hr⟩ := hT.progress _ _ hk hdk
        exact ⟨r₀, x, _, _, .seqd hp, hbi, hr⟩
      | some _ =>
        obtain ⟨-, fp', rfl, -, -⟩ := hT.done _ _ hk (by simp [hdk])
        exact ⟨_, _, _, _, .here, rfl, .valR (.inl ⟨_, t, e, rfl⟩)
          (.inr ⟨(fun ha => by rw [hty] at ha; exact not_arrIn_pointer ha), rfl⟩)⟩
    | val => simp [RExpr.done] at hd
  · intro r m₁ h hd
    cases h with
    | val hf hp => exact ⟨_, _, rfl, hf, hp⟩
    | _ => simp [RExpr.done] at hd

end

/-! ### Over the frame: `p = lv;` (nauty.c:366) -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`p = lv;` for a pointer slot `p` and an object pointer lvalue `lv`
whose bytes are zero bytes** (`tcp = tcnode0.next;`, nauty.c:366) over the
heap-mode frame: the read gives the null pointer and bumps the ambiguity
counter (`FrB.bumpAmb`), and the slot takes `.addr 0`. The continuation
runs at exactly that memory, `storePtrMem M.bumpAmb s.b 0 (.addr 0)`, with
the frame's entry memory `m₀` unchanged and only the slot's block written
(`HeapFrame`). -/
theorem reach_vcg_asgZeroPtr (hIK : IKeep I K) (hF : FrB true L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) (hlay : s.lay = .ptr) {t : QualType} {l : SrcPos} (hlo : LayOK L A t .ptr)
    {lv : Ast.Expr} {b off al : Nat} (hty : ptrTy lv.ty = true)
    (hacc : accessOf L.target (L.enums A.unit) lv.ty = some (.ptr, al)) (hvf : volFree ⟨L, A⟩ lv = true)
    (hgood : Good ⟨L, A⟩ M lv) {ps : PtrSub} (hloc : locVal ⟨L, A⟩ M lv = some (.blk b off ps))
    (hcell : ZeroCell M b off al) {cst fe : Bool} {rp : List ConvKind} {zty : QualType} {zcat : ValueCat}
    {zloc : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos} (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue l)
      (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc)) ty cat loc)) k A stk M, log))
    (h : FrB true L m₀ A (upd S x (.ptr (.addr 0))) (storePtrMem M.bumpAmb s.b 0 (.addr 0)) →
      HeapFrame M (storePtrMem M.bumpAmb s.b 0 (.addr 0)) [s.b] →
      I (.stmt .null k A stk (storePtrMem M.bumpAmb s.b 0 (.addr 0)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storePtrMem M.bumpAmb s.b 0 (.addr 0)), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue l)
        (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc)) ty cat loc)) k A stk M, log) := by
  have hnz := hF.base.ok.noZeroAddr
  have hz : ZPtr ⟨L, A⟩ M lv b off al (List.replicate 8 0) :=
    ⟨hty, hacc, hvf, hgood, ⟨ps, hloc⟩, hcell.intCell, hF.base.ok⟩
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hsl : SlotAt M s.b 0 8 8 := by
    have := hok.val; rw [hlay] at this; exact this.slotAt
  have hav : AsgVar ⟨L, A⟩ .ptr (.mk (.var (.local s.x)) t .lvalue l) s.b 8 :=
    ⟨⟨.local s.x, t, l, rfl, hok.loc⟩, hlo.1, volFree_local hok.vol, .inl rfl, hlo.2⟩
  refine reach_assignRStmt hIK hav (hz.rv (K := K) (cst := cst) (fe := fe) (rp := rp) (zty := zty) (zcat := zcat)
    (zloc := zloc)) .src (by rintro _ _ ⟨-, rfl⟩; exact hsl) (hF.notK hK hl) hI ?_
  rintro q mf ⟨hq, rfl⟩
  obtain rfl := intToPtr_zeroBytes hnz hq
  exact h (hF.bumpAmb.storePtr hl hlay (.addr 0) AmbJoin.addrFrags)
    ((HeapFrame.bumpAmb M).trans' (HeapFrame.setMem _ _ _ _) (by simp))

end

/-! ### Over the frame: `x = lv == q ? t : e;` (nauty.c:393) -/

/-- **The evaluation of the arm `t`, a pointer, from the memory `M₁` after
the condition, its outcomes `Out`, over the heap-mode frame** (the named
premise of `reach_vcg_asgCondZeroPtr`): an evaluation of `t` (`RV`) from
its source, every outcome `v` in `mf` of which has: the frame carried from
`M₁` to `mf` with the same entry memory; no block written and choices only
made `true` (`HeapFrame M₁ mf []`); every block's size, alignment,
liveness, kind, declared type and any recorded address as in `M₁`
(`SameMeta`, the facts that carry the rule's `SlotAt` to `mf`); every
block `v` names shared with an address, so `v`'s fragments pass
`StoreOK`'s sharing check even into a shared destination
(`StoreOK.encode_ptr`; the destination itself is the rule's `SlotAt`);
and `v`'s fragments may join `mf` (`AmbJoin`, as `FrB.setMemAt` asks of
the bytes stored: an ambiguous `v`'s identifier is below `mf.ambNext`,
its candidates agree with the other ambiguities of its class, and its
pair is adjacent; a block pointer or an address names no ambiguity).
For nauty.c:393 the arm is the read of glibc's `stdout`. Where `stdout`
holds the whole fragments of a pointer `v` whose blocks are shared with
an address, `PtrArm.ofVar` proves this premise, the one outcome `v` in
`M₁`. Where it holds integer bytes (as the environment may start it,
`C.EnvBytes`), `PtrArm.ofInts` proves it, the outcomes every conversion
of their value (`Decode.ptrInts`, `IntToPtr`), in `M₁.bumpAmb`. -/
structure PtrArm (L : Linked) (A : Act) (K : BlockId → Prop) (S : List Scope) (M₁ : Mem) (t : Ast.Expr)
    (Out : Ptr → Mem → Prop) : Prop where
  eval : ∃ R w, RV L A K M₁ R w Out ∧ R (.src t) M₁
  frame : ∀ v mf, Out v mf → ∀ m₀', FrB true L m₀' A S M₁ → FrB true L m₀' A S mf
  heap : ∀ v mf, Out v mf → HeapFrame M₁ mf []
  sameMeta : ∀ v mf, Out v mf → ∀ b, SameMeta M₁ mf b
  shared : ∀ v mf, Out v mf → ∀ b₀, PtrBlock v b₀ →
    ∃ blk₀, mf.blocks b₀ = some blk₀ ∧ blk₀.shared = true ∧ blk₀.addr.isSome = true
  amb : ∀ v mf, Out v mf → AmbJoin mf (BytesAmb (ptrFrags v))

/-- **A pure pointer arm is a `PtrArm`**, its one outcome its value `v`
in `M₁`: an arm `t` whose value the pure layer gives (`ptrVal`) evaluates
in place (`PE`), the memory unchanged, so the frame and the metadata are
carried as they are; `hamb` (by default discharged for an address or a
block pointer) is `PtrArm.amb`. -/
theorem PtrArm.ofPtrVal {L : Linked} {A : Act} {K : BlockId → Prop} {S : List Scope} {M₁ : Mem} {t : Ast.Expr}
    {v : Ptr} (hv : ptrVal ⟨L, A⟩ M₁ t = some v)
    (hsh : ∀ b₀, PtrBlock v b₀ → ∃ blk₀, M₁.blocks b₀ = some blk₀ ∧ blk₀.shared = true ∧ blk₀.addr.isSome = true)
    (hamb : AmbJoin M₁ (BytesAmb (ptrFrags v)) := by first | exact AmbJoin.addrFrags | amb_none) :
    PtrArm L A K S M₁ t (fun p mf => p = v ∧ mf = M₁) where
  eval := ⟨fun r m => m = M₁ ∧ PE ⟨L, A⟩ M₁ t r, μ, {
    kept := by rintro r m ⟨rfl, -⟩; exact Kept.refl _
    reads := by rintro r m ⟨-, h⟩; exact h.reads
    not_pend := by rintro st r m ⟨-, h⟩; exact h.not_pend
    inert := by
      rintro r m ⟨rfl, h⟩ r₀ x r' hp
      obtain ⟨_, he₀, -⟩ := plug_PE hp h; exact he₀.inert
    inertRet := by
      rintro r m ⟨rfl, h⟩ r₀ x r' hp
      obtain ⟨_, he₀⟩ := plugRet_PE hp h; exact he₀.inert
    step := by
      rintro r m r₀ x r' m' ⟨rfl, h⟩ hp hr
      obtain ⟨rfl, h', hlt⟩ := pe_plug_red h hp hr
      exact ⟨⟨rfl, h'⟩, hlt⟩
    progress := by
      rintro r m ⟨rfl, h⟩ hd
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red h hd
      exact ⟨r₀, x, r', _, hp, he₀.not_builtin, hr⟩
    done := by
      rintro r m ⟨rfl, h⟩ hd
      obtain ⟨q, fp, hq, hf, rfl⟩ := h.done_ptr hd (by simp [hv])
      rw [hv] at hq; cases hq
      exact ⟨_, fp, rfl, hf, rfl, rfl⟩
    kept_f := by rintro _ _ ⟨-, rfl⟩; exact Kept.refl _ }, rfl, .src (good_of_ptrVal hv)⟩
  frame := by rintro _ _ ⟨-, rfl⟩ _ hF; exact hF
  heap := by rintro _ _ ⟨-, rfl⟩; exact HeapFrame.refl _
  sameMeta := by rintro _ _ ⟨-, rfl⟩ b blk hb; exact ⟨blk, hb, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
  shared := by rintro _ _ ⟨rfl, rfl⟩; exact hsh
  amb := by rintro _ _ ⟨rfl, rfl⟩; exact hamb

/-- **The read of a non-volatile pointer variable holding a pointer cell
is a `PtrArm`** (as the read of glibc's `stdout` at nauty.c:393): the
variable `r`'s block `sb` holds a pointer cell of value `v` (`ptrCellAt`,
so whole fragments of `v`), `v`'s blocks are shared with an address, and
the read is the pure layer's (`readPtr`), so `PtrArm.ofPtrVal` applies.
Only an object (or `void`) pointer variable, accessed as `.ptr`; for an
ambiguous `v`, `hamb` is the caller's (`AmbJoin`). -/
theorem PtrArm.ofVar {L : Linked} {A : Act} {K : BlockId → Prop} {S : List Scope} {M₁ : Mem} {r : VarRef}
    {t : QualType} {l : SrcPos} {cst fe : Bool} {rp : List ConvKind} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {sb al : Nat} {v : Ptr} (hr : refBlock ⟨L, A⟩ r = some sb) (ht : ptrTy t = true)
    (hd : declVol ⟨L, A⟩ r = false) (ha : accessOf L.target (L.enums A.unit) t = some (.ptr, al))
    (hc : ptrCellAt M₁ sb 0 al = some v)
    (hsh : ∀ b₀, PtrBlock v b₀ → ∃ blk₀, M₁.blocks b₀ = some blk₀ ∧ blk₀.shared = true ∧ blk₀.addr.isSome = true)
    (hamb : AmbJoin M₁ (BytesAmb (ptrFrags v)) := by first | exact AmbJoin.addrFrags | amb_none) :
    PtrArm L A K S M₁ (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc)
      (fun p mf => p = v ∧ mf = M₁) :=
  PtrArm.ofPtrVal (by simp [ptrVal, readPtr, ht, hd, hr, ha, hc]) hsh hamb

/-- **The read of an object pointer lvalue holding integer bytes is a
`PtrArm`** (as the read of glibc's `stdout` at nauty.c:393 when the
environment started it as integer bytes, `C.EnvBytes`): `ZPtr` with the
bytes `ns` (in a sound memory). Its outcomes are every pointer `p` the
conversion of the bytes' value gives (`IntToPtr`), in `M₁.bumpAmb`
(`Decode.ptrInts`): the frame is carried by `FrB.bumpAmb`, and the blocks
`p` names are exposed with an address, so shared (`intToPtr_shared`), and
its fragments join (`ambJoin_intToPtr`: an ambiguous `p` has the fresh
identifier `M₁.ambNext`). -/
theorem PtrArm.ofInts {L : Linked} {A : Act} {K : BlockId → Prop} {S : List Scope} {M₁ : Mem} {lv : Ast.Expr}
    {b off al : Nat} {ns : List (BitVec 8)} {cst fe : Bool} {rp : List ConvKind} {zty : QualType}
    {zcat : ValueCat} {zloc : SrcPos} (hz : ZPtr ⟨L, A⟩ M₁ lv b off al ns) :
    PtrArm L A K S M₁ (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc)
      (fun p mf => IntToPtr M₁ (BitVec.ofNat 64 (natOfBytes ns)) p ∧ mf = M₁.bumpAmb) where
  eval := ⟨_, _, hz.rv, .src⟩
  frame := by rintro _ _ ⟨-, rfl⟩ _ hF; exact hF.bumpAmb
  heap := by rintro _ _ ⟨-, rfl⟩; exact HeapFrame.bumpAmb M₁
  sameMeta := by rintro _ _ ⟨-, rfl⟩ b blk hb; exact ⟨blk, hb, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
  shared := by rintro _ _ ⟨hp, rfl⟩ b₀ hb; exact intToPtr_shared hz.ok hp hb
  amb := by rintro _ _ ⟨hp, rfl⟩; exact ambJoin_intToPtr hz.ok hp

/-- **A block's recorded address is kept** (`IKeep`, for any `K`): every
change of memory that keeps `K` (`Kept`) keeps each old block, with any
address it had. The invariant names the fixed block `bf` and holds of
every state that carries a memory (`memOf`; one with none has it
vacuously). So the address of the block `stdout` pointed to at startup,
recorded then (`InitMem.revealed`), holds in every later state reached by
such changes; it tracks that block, whatever `stdout` later holds. Its sharing
is not kept by `IKeep` (`Kept` does not record it); it is carried within
a call by the frame (`ChainB.blocks_lt`, the entry memory's blocks below
its `next` as they were). -/
theorem ikeep_ptrTarget {K : BlockId → Prop} (bf : BlockId) (a : Nat) :
    IKeep (fun c => ∀ m, memOf c.1 = some m → ∃ blk, m.blocks bf = some blk ∧ blk.addr = some a) K := by
  intro s s' log m m' hs hs' hk hI m₁ hm₁
  rw [hs'] at hm₁; cases hm₁
  obtain ⟨blk, hb, ha⟩ := hI m hs
  obtain ⟨blk', hb'⟩ := hk.old bf blk hb
  refine ⟨blk', hb', ?_⟩
  rcases hk.new_or_old bf blk' hb' with ⟨-, -, h | ⟨blk₀, h₀, hn⟩⟩ | ⟨blk₀, h₀, he, -⟩
  · rw [hb] at h; cases h
  · rw [hb] at h₀; cases h₀; rw [ha] at hn; cases hn
  · rw [hb] at h₀; cases h₀; rw [he, ha]

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`x = (lv == nb ? t : e);` for a pointer variable `x` of a block no
slot of the frame tracks but as an object** (a static, `outfile` at
nauty.c:393), `lv` an object pointer lvalue whose read gives the null
pointer (`options->outfile`, NULL), `M₁` the memory after that read
(`NullCell`): integer zero bytes, whose read bumps the ambiguity counter
(`M₁ = M.bumpAmb`), or the whole fragments of `.addr 0`, whose read is
pure (`M₁ = M`); `nb` a pure pointer of value null: the
condition is 1, so the arm `t` is evaluated (C17 6.5.15p4), by the named
premise `PtrArm` from `M₁` with the comparison observed, its outcomes
`Out`, and the pointer `v` of the outcome
the arm reaches is stored into `x`. The arm `e` is never evaluated, and
nothing is asked of it. The continuation `h` must cover every pair `v`,
`mf` that `Out` admits; execution reaches it for the pair the arm
produces, at exactly the memory `setMem mf ob 0 (ptrFrags v)`, over the frame whose entry memory is
`setMem (addCons m₀ cs) ob 0 (ptrFrags v)`: `m₀` with the condition's
placement constraints `cs` added (`FrB.observed`), then the same raw
write, which leaves it as it is where it has no block `ob`; only `ob` is
written from `M` (`HeapFrame`). -/
theorem reach_vcg_asgCondZeroPtr (hIK : IKeep I K) (hF : FrB true L m₀ A S M) {gr : VarRef} {gt : QualType}
    {gl : SrcPos} {ob gal : Nat} (hgr : refBlock ⟨L, A⟩ gr = some ob) (hgty : ptrTy gt = true)
    (hgvf : volFree ⟨L, A⟩ (.mk (.var gr) gt .lvalue gl) = true)
    (hgacc : accessOf L.target (L.enums A.unit) gt = some (.ptr, gal)) (hsl : SlotAt M ob 0 8 gal)
    (hobj : ∀ s ∈ flat S, s.b = ob → ∃ n al, s.lay = .obj n al) (hKob : ¬ K ob)
    {lv : Ast.Expr} {b off al : Nat} (hty : ptrTy lv.ty = true)
    (hacc : accessOf L.target (L.enums A.unit) lv.ty = some (.ptr, al)) (hvf : volFree ⟨L, A⟩ lv = true)
    (hgood : Good ⟨L, A⟩ M lv) {ps : PtrSub} (hloc : locVal ⟨L, A⟩ M lv = some (.blk b off ps))
    {M₁ : Mem} (hcell : NullCell M b off al M₁) {nb : Ast.Expr} (hnb : ptrVal ⟨L, A⟩ M nb = some (.addr 0))
    {t e : Ast.Expr} {cty : QualType} {q : QualType} (hcty : cty.ty = .pointer q) {Out : Ptr → Mem → Prop}
    (hArm : PtrArm L A K S (M₁.observe (.addr 0) (.addr 0) true) t Out)
    {cst fe fe₂ : Bool} {rp : List ConvKind} {zty : QualType} {zcat pcat ccat : ValueCat}
    {zloc ploc cloc : SrcPos} {ccty : QualType} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var gr) gt .lvalue gl)
      (.mk (.cond (zcE lv cst fe rp zty zcat zloc nb fe₂ ccty ccat cloc) t e) cty pcat ploc)) ty cat loc))
      k A stk M, log))
    (h : ∀ v mf, Out v mf → ∀ cs,
      FrB true L (setMem (addCons m₀ cs) ob 0 (ptrFrags v)) A S (setMem mf ob 0 (ptrFrags v)) →
      HeapFrame M (setMem mf ob 0 (ptrFrags v)) [ob] → I (.stmt .null k A stk (setMem mf ob 0 (ptrFrags v)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (setMem mf ob 0 (ptrFrags v)), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var gr) gt .lvalue gl)
        (.mk (.cond (zcE lv cst fe rp zty zcat zloc nb fe₂ ccty ccat cloc) t e) cty pcat ploc)) ty cat loc))
        k A stk M, log) := by
  have hN := NullRd.ofCell hty hacc hvf hgood hloc hF.base.ok hcell
  obtain ⟨⟨R, w, hT, hT₀⟩, hfr, hhf, hmeta, hsh, hamb⟩ := hArm
  have hR := hN.rvCond (cst := cst) (fe := fe) (rp := rp) (zty := zty) (zcat := zcat) (zloc := zloc) (fe₂ := fe₂)
    (cty := ccty) (ccat := ccat) (cloc := cloc) (e := e) (cat := pcat) (loc := ploc) hnb hcty hT hT₀
  have hav : AsgVar ⟨L, A⟩ .ptr (.mk (.var gr) gt .lvalue gl) ob gal :=
    ⟨⟨gr, gt, gl, rfl, hgr⟩, hgty, hgvf, .inl rfl, hgacc⟩
  obtain ⟨hsl₁, ⟨cs, hF₁⟩, hhf₁⟩ : SlotAt (M₁.observe (.addr 0) (.addr 0) true) ob 0 8 gal ∧
      (∃ cs, FrB true L (addCons m₀ cs) A S (M₁.observe (.addr 0) (.addr 0) true)) ∧
      HeapFrame M (M₁.observe (.addr 0) (.addr 0) true) [] := by
    cases hcell with
    | zero _ =>
      exact ⟨hsl, hF.bumpAmb.observed (Observed.observe_obsCon (p := .addr 0) (q := .addr 0)
        (by simpa using ObsCon.addr (m := M.bumpAmb) (x := 0) (y := 0))),
        (HeapFrame.bumpAmb M).trans' (HeapFrame.observe _ _ _ _) (Z := []) (by simp)⟩
    | addr _ =>
      exact ⟨hsl, hF.observed (Observed.observe_obsCon (p := .addr 0) (q := .addr 0)
        (by simpa using ObsCon.addr (m := M) (x := 0) (y := 0))), HeapFrame.observe _ _ _ _⟩
  have hs : ∀ v mf, Out v mf → SlotAt mf ob 0 8 gal := fun v mf hv => hsl₁.of_sameMeta (hmeta v mf hv ob)
  refine reach_assignRStmt hIK hav hR .src hs hKob hI fun v mf hv => ?_
  have hF₃ := (hfr v mf hv _ hF₁).setMemAt (StoreOK.encode_ptr (encode_ptr v) (hsh v mf hv)) hobj 0 (hamb v mf hv)
  exact h v mf hv cs hF₃ (hhf₁.trans'
    ((hhf v mf hv).trans' (HeapFrame.setMem _ _ _ _) (Z := [ob]) (by simp)) (by simp))

end

end VerifiedCC.Logic.VCG
