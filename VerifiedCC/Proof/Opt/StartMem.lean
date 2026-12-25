/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.Pass
import VerifiedCCSpec.C.Program

/-!
# A startup memory's object bytes in range point to no block not yet allocated (#1578(i))

`noFuture_of_initMem`: a startup memory of a link (`C.InitMem`) has
`Opt.NoFuture`. Its objects' bytes below their sizes are of three kinds:
a unit's object holds its initialiser's bytes (`InitBlock.objUnit`,
`initBytes`), whose pointers are to blocks the link resolves
(`Linked.resolve`: a symbol's block or a string literal's, below
`m.next` by `InitMem.next`); a string literal holds integers
(`StrBlock`); the environment's objects hold integers and whole pointers
to existing blocks (`InitMem.envBytes`, `EnvBytes`), which are below
`m.next` (`InitMem.noOther`). Bytes past an environment object's end
and a function block's bytes are outside `NoFuture`: there
`fragsWhole` alone constrains them, and admits a fragment naming a
block not yet allocated.

`funSmall_of_initMem`: every function block of a startup memory has
size 1 (`InitBlock`'s function cases), so at most 1, as `Opt.Start`
states it. `C.InitMem` is used as it is, unchanged.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.C

theorem mapM_some_mem {α β : Type} (f : α → Option β) :
    ∀ {l : List α} {ys : List β}, l.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ l, f x = some y
  | [], ys, h, y, hy => by simp at h; subst h; cases hy
  | x :: l, ys, h, y, hy => by
    rw [List.mapM_cons] at h
    cases hfx : f x with
    | none => simp [hfx] at h
    | some y0 =>
      cases hl : l.mapM f with
      | none => simp [hfx, hl] at h
      | some ys' =>
        simp [hfx, hl] at h
        subst h
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨x, List.mem_cons_self, hfx⟩
        · obtain ⟨x', hx', he⟩ := mapM_some_mem f hl y hy
          exact ⟨x', List.mem_cons_of_mem _ hx', he⟩

/-- The blocks a link resolves a name to are its symbols' and string
literals'. -/
theorem resolve_lt {S : Linked} {u : Nat} {name : String} {b : BlockId} (h : S.resolve u name = some b) :
    b < S.syms.length + S.strs.length := by
  unfold Linked.resolve at h
  split at h
  · split at h
    · unfold Linked.blockOf at h
      split at h
      · next hm => cases h; exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm) (Nat.le_add_right _ _)
      · cases h
    · unfold Linked.strBlock at h
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Nat.add_lt_add_left (List.findIdx?_eq_some_iff_getElem.mp hj).1 _
  · cases h

/-- An initialiser's pointer fragments are to blocks the link resolves. -/
theorem initBytes_frag {S : Linked} {u : Nat} {g : LeanCFrontend.Ast.GlobalVar} {n : Nat} {bs : List AByte}
    (h : initBytes S u g n = some bs) {p : Ptr} {k : Nat} (hm : (.frag p k : AByte) ∈ bs) :
    ∃ b off name, p = .blk b off .whole ∧ S.resolve u name = some b := by
  unfold initBytes at h
  split at h
  · obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨xs, hxs, hx⟩ := List.mem_flatten.mp hm
    obtain ⟨d, -, hd⟩ := mapM_some_mem _ hl xs hxs
    cases d with
    | zeros n => simp only [initItemBytes, Option.some.injEq] at hd; subst hd; simp at hx
    | int w v => simp only [initItemBytes, Option.some.injEq] at hd; subst hd; simp at hx
    | float32 b => simp only [initItemBytes, Option.some.injEq] at hd; subst hd; simp at hx
    | float64 b => simp only [initItemBytes, Option.some.injEq] at hd; subst hd; simp at hx
    | addr sym off =>
      simp only [initItemBytes] at hd
      split at hd
      · next b hb =>
        simp only [Option.some.injEq] at hd; subst hd
        simp only [List.mem_map, List.mem_range, AByte.frag.injEq] at hx
        obtain ⟨_, -, rfl, -⟩ := hx
        exact ⟨b, _, sym, rfl, hb⟩
      · cases hd
    | _ => simp [initItemBytes] at hd
  · simp only [Option.some.injEq] at h; subst h; simp at hm

theorem getD_frag_mem {bs : List AByte} {i : Nat} {p : Ptr} {k : Nat} (h : bs.getD i .undef = .frag p k) :
    (.frag p k : AByte) ∈ bs := by
  rw [List.getD_eq_getElem?_getD] at h
  cases he : bs[i]? with
  | none => rw [he] at h; cases h
  | some x => rw [he] at h; simp only [Option.getD_some] at h; subst h; exact List.mem_of_getElem? he

theorem ptrBlock_blk {b b' off : Nat} {s : PtrSub} (h : Mem.PtrBlock (.blk b off s) b') : b' = b := by
  rcases h with ⟨_, _, h⟩ | ⟨_, _, _, _, h, -⟩
  · cases h; rfl
  · cases h

/-- **A startup memory's object bytes in range point to no block not yet
allocated.** -/
theorem noFuture_of_initMem {S : Linked} {m : Mem} (hm : InitMem S m) : NoFuture m := by
  intro b blk i p k b' hb hobj hi hc hpb
  have lt_next : ∀ {b0 tb}, m.blocks b0 = some tb → b0 < m.next := fun {b0 tb} h =>
    Nat.lt_of_not_le fun hle => by rw [hm.noOther b0 hle] at h; cases h
  by_cases hown : blk.owner = .env
  · rcases hm.envBytes b blk hb hown hobj i hi with ⟨v, hv⟩ | ⟨j, b0, off, tb, hj1, hj2, -, hget, htb, -⟩
    · rw [hc] at hv; cases hv
    · have hx := congrArg (·[i - j]?) hget
      simp only [Mem.getBytes, List.getElem?_map, List.getElem?_range (by omega : i - j < 8), Option.map_some,
        Option.some.injEq] at hx
      rw [show j + (i - j) = i by omega, hc] at hx
      cases hx
      rw [ptrBlock_blk hpb]; exact lt_next htb
  · by_cases hs : b < S.syms.length
    · obtain ⟨blk', hb', hib, -⟩ := hm.blocks b S.syms[b] (List.getElem?_eq_getElem hs)
      rw [hb] at hb'; cases hb'
      cases hib with
      | fnUnit _ hk => simp [Block.isObject, hk] at hobj
      | fnEnv _ _ _ ho => exact absurd ho hown
      | objEnv _ _ _ _ _ _ ho => exact absurd ho hown
      | objUnit _ _ hbs _ _ _ _ hcont =>
        rw [hcont] at hc
        obtain ⟨b0, off, name, rfl, hr⟩ := initBytes_frag hbs (getD_frag_mem hc)
        rw [ptrBlock_blk hpb]
        exact Nat.lt_of_lt_of_le (resolve_lt hr) hm.next
    · by_cases hs2 : b < S.syms.length + S.strs.length
      · have hj : b - S.syms.length < S.strs.length := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hs) hs2
        obtain ⟨blk', hb', hsb, -⟩ := hm.strs _ _ (List.getElem?_eq_getElem hj)
        rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hs), hb] at hb'; cases hb'
        rw [hsb.contents] at hc
        have hmem := getD_frag_mem hc
        simp [unitBytes] at hmem
      · by_cases hs3 : b < m.next
        · obtain ⟨blk', hb', he⟩ := hm.envStatic b (Nat.le_of_not_lt hs2) hs3
          rw [hb] at hb'; cases hb'
          exact absurd he.2.1 hown
        · rw [hm.noOther b (Nat.le_of_not_lt hs3)] at hb; cases hb

/-- **A startup memory's function blocks have size 1** (`C.InitBlock.fnUnit`,
`fnEnv`); every other block is an object. -/
theorem funSmall_of_initMem {S : Linked} {m : Mem} (hm : InitMem S m) :
    ∀ b blk, m.blocks b = some blk → blk.isObject = false → blk.size ≤ 1 := by
  intro b blk hb hobj
  by_cases hs : b < S.syms.length
  · obtain ⟨blk', hb', hib, -⟩ := hm.blocks b S.syms[b] (List.getElem?_eq_getElem hs)
    rw [hb] at hb'; cases hb'
    cases hib with
    | fnUnit _ _ _ hsz => exact Nat.le_of_eq hsz
    | fnEnv _ _ _ _ hsz => exact Nat.le_of_eq hsz
    | objUnit _ _ _ _ _ hk => simp [Block.isObject, hk] at hobj
    | objEnv _ _ _ _ _ hk => simp [Block.isObject, hk] at hobj
  · by_cases hs2 : b < S.syms.length + S.strs.length
    · have hj : b - S.syms.length < S.strs.length := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hs) hs2
      obtain ⟨blk', hb', hsb, -⟩ := hm.strs _ _ (List.getElem?_eq_getElem hj)
      rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hs), hb] at hb'; cases hb'
      simp [Block.isObject, hsb.kind] at hobj
    · by_cases hs3 : b < m.next
      · obtain ⟨blk', hb', he⟩ := hm.envStatic b (Nat.le_of_not_lt hs2) hs3
        rw [hb] at hb'; cases hb'
        rw [he.1] at hobj; cases hobj
      · rw [hm.noOther b (Nat.le_of_not_lt hs3)] at hb; cases hb

end VerifiedCC.Proof.Opt
