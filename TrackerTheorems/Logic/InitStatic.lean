/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Top

/-!
# A unit's statics in the startup memory

The facts a proof needs of a static object of a unit in a startup memory
(`C.InitMem L m`), for any linked program `L`, generalising those
`TrackerTheorems/Hanoi/Start.lean` shows of hanoi's two zero statics.

* `init_obj`: the block of a symbol whose one definition is the unit
  object `g` (and no function) is that object's startup block
  (`InitObj`): of its size and alignment, of its kind (`object true`:
  writable storage, a `const` object's bits read-only by its declared
  type, `Block.ConstAt`), the unit's,
  alive, never dead, with no volatile bytes when its type has none, and
  holding its initial bytes (`initBytes`: zeros for a tentative
  definition or a `DataItem.zeros`, the little-endian bytes of a
  `DataItem.int`), which it reads back (`InitObj.getBytes`).
* `init_private`: such a block of a symbol with internal linkage
  (`s.unit = some _`, a `static`) is neither shared nor exposed, provided
  no unit object's flattened initialiser holds an address
  (`noInitAddrs L = true`, which `rfl` or `decide` shows of a concrete
  unit whose statics are integers, floating values and strings): the
  environment can reach it neither by its symbol, nor as its own block,
  nor through a pointer stored whole in a block (`no_word_into`).
* `envOps_keep_private`: the environment's operations that read nothing
  (`Libc.NoReads`) keep such a block (`envOps_keep`).
* `memOK_initMem`: a startup memory, when no unit object's initialiser
  holds an address and every unit object and string literal is of some
  bytes (`objsPos L = true`, by `rfl`), is one the proofs start from
  (`MemOK`), with recorded comparisons of the image's placement facts
  that name no ambiguity (`ConsNoAmb`): a pointer stored
  whole in a startup block names a block the environment can name
  (`initMem_word`), and no startup block has died (`initMem_died`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C VerifiedCC.C.Mem LeanCFrontend LeanCFrontend.Ast

/-- An item of a flattened initialiser that holds no address. -/
def itemAddrFree : DataItem → Bool
  | .addr .. | .labelAddr .. => false
  | _ => true

/-- **No unit object's flattened initialiser holds an address**: every
startup byte of a unit's object is an integer byte (`initBytes_int`). -/
def noInitAddrs (L : Linked) : Bool :=
  L.syms.all fun s => (L.objDefs s).all fun d => match d.2.init with
    | some i => i.flat.toList.all itemAddrFree
    | none => true

/-- **The startup block of a unit's object** `g` of size `n` with initial
bytes `bs` (module documentation). -/
structure InitObj (g : GlobalVar) (n : Nat) (bs : List AByte) (blk : Block) : Prop where
  size : blk.size = n
  align : blk.align = g.align
  kind : blk.kind = .object true
  owner : blk.owner = .unit
  contents : ∀ i, blk.contents i = bs.getD i .undef
  vol : VerifiedCC.Logic.blockVolFree blk = true
  alive : blk.alive = true
  died : blk.died = none

/-- A block holding `bs` from offset 0 reads them back. -/
theorem getBytes_of_contents {blk : Block} {bs : List AByte} (h : ∀ i, blk.contents i = bs.getD i .undef) :
    Mem.getBytes blk 0 bs.length = bs := by
  apply List.ext_getElem (by simp [Mem.getBytes])
  intro i h1 h2
  simp [Mem.getBytes, h, List.getD_eq_getElem?_getD, h2]

/-- **An object's startup block holds its initial bytes.** -/
theorem InitObj.getBytes {g : GlobalVar} {n : Nat} {bs : List AByte} {blk : Block} (h : InitObj g n bs blk) :
    Mem.getBytes blk 0 bs.length = bs :=
  getBytes_of_contents h.contents

/-- A tentative definition (no initialiser) starts as `n` zero bytes
(C11 6.9.2p2, 6.7.9p10). -/
theorem initBytes_none {L : Linked} {u : Nat} {g : GlobalVar} (n : Nat) (h : g.init = none) :
    initBytes L u g n = some (List.replicate n (.int 0)) := by
  simp [initBytes, h]

/-- **No unit object's flattened initialiser holds an address**, item by
item (`noInitAddrs`). -/
theorem noInitAddrs_addr {L : Linked} (hna : noInitAddrs L = true) {s : Sym} (hs : s ∈ L.syms)
    {d : Nat × GlobalVar} (hd : d ∈ L.objDefs s) {i} (hi : d.2.init = some i) {sym off} :
    DataItem.addr sym off ∉ i.flat.toList := by
  intro hm
  have hf := (List.all_eq_true.mp ((List.all_eq_true.mp hna) s hs)) d hd
  simp only [hi] at hf
  have := List.all_eq_true.mp hf _ hm
  simp [itemAddrFree] at this

/-- The bytes of an initialiser of integer and zero items only. -/
theorem initItemBytes_zeros {L : Linked} {u n : Nat} :
    initItemBytes L u (.zeros n) = some (List.replicate n (.int 0)) := rfl

theorem initItemBytes_int {L : Linked} {u w v : Nat} :
    initItemBytes L u (.int w v) = some ((bytesOfInt w v).map .int) := rfl

theorem initItemBytes_int_mem {L : Linked} {u : Nat} {it : DataItem} (hf : itemAddrFree it = true)
    {bs : List AByte} (h : initItemBytes L u it = some bs) : ∀ x ∈ bs, ∃ v, x = .int v := by
  cases it <;> simp [itemAddrFree, initItemBytes] at hf h <;> subst h <;> simp

theorem mapM_int_mem {L : Linked} {u : Nat} :
    ∀ {its : List DataItem}, its.all itemAddrFree = true → ∀ {bss : List (List AByte)},
      its.mapM (initItemBytes L u) = some bss → ∀ x ∈ bss.flatten, ∃ v, x = .int v
  | [], _, bss, h => by simp at h; subst h; simp
  | it :: its, hf, bss, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hf
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨bs, hbs, bss', hbss', rfl⟩ := h
    intro x hx
    simp only [List.flatten_cons, List.mem_append] at hx
    rcases hx with hx | hx
    · exact initItemBytes_int_mem hf.1 hbs x hx
    · exact mapM_int_mem hf.2 hbss' x hx

/-- **The startup bytes of an object whose initialiser holds no address
are integer bytes.** -/
theorem initBytes_int {L : Linked} {u : Nat} {g : GlobalVar} {n : Nat} {bs : List AByte}
    (hf : (match g.init with | some i => i.flat.toList.all itemAddrFree | none => true) = true)
    (h : initBytes L u g n = some bs) : ∀ x ∈ bs, ∃ v, x = .int v := by
  unfold initBytes at h
  cases hi : g.init with
  | none => rw [hi] at h; simp at h; subst h; simp
  | some i =>
    rw [hi] at h hf
    obtain ⟨bss, hbss, rfl⟩ := Option.map_eq_some_iff.mp h
    exact mapM_int_mem hf hbss

/-- A fragment among an initialiser item's bytes is one of a block
pointer. -/
theorem initItemBytes_blk {L : Linked} {u : Nat} {it : DataItem} {bs : List AByte}
    (h : initItemBytes L u it = some bs) : ∀ x ∈ bs, ∀ q k, x = .frag q k → ∃ b off, q = .blk b off .whole := by
  intro x hx q k hxq
  subst hxq
  cases it with
  | addr sym off =>
    simp only [initItemBytes] at h
    split at h
    · cases h
      simp only [List.mem_map] at hx
      obtain ⟨_, -, he⟩ := hx
      injection he with he
      exact ⟨_, _, he.symm⟩
    · cases h
  | _ => simp [initItemBytes] at h <;> subst h <;> simp at hx

theorem mapM_blk {L : Linked} {u : Nat} :
    ∀ {its : List DataItem} {bss : List (List AByte)},
      its.mapM (initItemBytes L u) = some bss → ∀ x ∈ bss.flatten, ∀ q k, x = .frag q k → ∃ b off, q = .blk b off .whole
  | [], bss, h => by simp at h; subst h; simp
  | it :: its, bss, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨bs, hbs, bss', hbss', rfl⟩ := h
    intro x hx
    simp only [List.flatten_cons, List.mem_append] at hx
    rcases hx with hx | hx
    · exact initItemBytes_blk hbs x hx
    · exact mapM_blk hbss' x hx

/-- **A fragment among the startup bytes of an object is one of a block
pointer.** -/
theorem initBytes_blk {L : Linked} {u : Nat} {g : GlobalVar} {n : Nat} {bs : List AByte}
    (h : initBytes L u g n = some bs) : ∀ x ∈ bs, ∀ q k, x = .frag q k → ∃ b off, q = .blk b off .whole := by
  unfold initBytes at h
  cases hi : g.init with
  | none => rw [hi] at h; simp at h; subst h; simp
  | some i =>
    rw [hi] at h
    obtain ⟨bss, hbss, rfl⟩ := Option.map_eq_some_iff.mp h
    exact mapM_blk hbss

section
variable {L : Linked} {m : Mem}

/-- **The startup block of a unit's object**: the block of a symbol whose
one definition is the object `g` of unit `u`, which declares no
function of it. -/
theorem init_obj (hm : InitMem L m) {b : Nat} {s : Sym} {u : Nat} {g : GlobalVar} {n : Nat} {bs : List AByte}
    (hs : L.syms[b]? = some s) (hd : L.objDefs s = [(u, g)]) (hf : L.funDecls s = [])
    (hn : objSize L.target (L.comps u) (L.enums u) g.type.ty = some n) (hbs : initBytes L u g n = some bs)
    (hv : VerifiedCC.Logic.volFreeIn (L.comps u) g.type = true) :
    ∃ blk, m.blocks b = some blk ∧ InitObj g n bs blk := by
  obtain ⟨blk, hblk, hi, hal, -, hdied⟩ := hm.blocks b s hs
  refine ⟨blk, hblk, ?_⟩
  cases hi with
  | fnUnit hf' => simp [Linked.funDefs, hf] at hf'
  | fnEnv hf' => exact absurd hf hf'
  | objUnit hd' hsz hbs' hsz' hal' hk ho hc hty =>
    rw [hd] at hd'; cases hd'
    rw [hn] at hsz; cases hsz
    rw [hbs] at hbs'; cases hbs'
    exact ⟨hsz', hal', hk, ho, hc, by unfold VerifiedCC.Logic.blockVolFree; rw [hty]; exact VerifiedCC.Logic.tyVolFree_of_volFreeIn hv,
      hal, hdied⟩
  | objEnv _ hd' => rw [hd] at hd'; cases hd'

/-- **The declared type of a unit's object's startup block** (as
`init_obj`): `g`'s, of its unit. -/
theorem init_obj_ty (hm : InitMem L m) {b : Nat} {s : Sym} {u : Nat} {g : GlobalVar} {blk : Block}
    (hs : L.syms[b]? = some s) (hd : L.objDefs s = [(u, g)]) (hf : L.funDecls s = []) (hb : m.blocks b = some blk) :
    blk.ty = L.declTy u g.type := by
  obtain ⟨blk', hblk, hi, -⟩ := hm.blocks b s hs
  rw [hb] at hblk; cases hblk
  cases hi with
  | fnUnit hf' => simp [Linked.funDefs, hf] at hf'
  | fnEnv hf' => exact absurd hf hf'
  | objUnit hd' _ _ _ _ _ _ _ hty => rw [hd] at hd'; cases hd'; exact hty
  | objEnv _ hd' => rw [hd] at hd'; cases hd'

/-- The first byte of a pointer stored whole. -/
theorem wholePtr_head {blk : Block} {i : Nat} {p : Ptr} (hp : Mem.wholePtr (Mem.getBytes blk i 8) = some p) :
    blk.contents i = .frag p 0 := by
  have hg : Mem.getBytes blk i 8 = (List.range 8).map (fun k => (.frag p k : AByte)) := by
    unfold Mem.wholePtr at hp
    split at hp
    · split at hp
      · next e => cases hp; exact e
      · cases hp
    · cases hp
  have := congrArg (·[0]?) hg
  simpa [Mem.getBytes] using this

/-- **A pointer stored whole in a startup block has the provenance of
the block of a symbol with external linkage (`s.unit = none`) or of one
the environment owns** (`EnvBytes`; its offset may be one past the end,
C17 6.5.6p8), when no unit object's initialiser holds an address. That is not reachability by name: a loader data object has
external linkage and is no `ExportReach.sym` root. The units' objects and
string literals hold integer bytes, and a function's block is too small
to hold a pointer. -/
theorem initMem_word (hm : InitMem L m) (hna : noInitAddrs L = true) {b' : Nat} {blk' : Block} {i : Nat} {p : Ptr}
    (hb' : m.blocks b' = some blk') (hi : i + 8 ≤ blk'.size) (hp : Mem.wholePtr (Mem.getBytes blk' i 8) = some p)
    {b₀ : BlockId} (hpb : PtrBlock p b₀) :
    ∃ tb, m.blocks b₀ = some tb ∧ ((∃ s, L.syms[b₀]? = some s ∧ s.unit = none) ∨ tb.owner = .env) ∧
      ∃ o s, p = .blk b₀ o s := by
  have h0 := wholePtr_head hp
  -- The environment's objects: a pointer only to a block of a symbol with no unit, or to its own.
  have envCase : blk'.owner = .env → blk'.isObject = true →
      ∃ tb, m.blocks b₀ = some tb ∧ ((∃ s, L.syms[b₀]? = some s ∧ s.unit = none) ∨ tb.owner = .env) ∧
        ∃ o s, p = .blk b₀ o s := by
    intro hown hobj
    rcases hm.envBytes b' blk' hb' hown hobj i (by omega) with ⟨v, hv⟩ |
        ⟨j, b'', off, tb, hj, hij, hj8, hg', htb, hown', -⟩
    · rw [hv] at h0; cases h0
    · have hc : blk'.contents i = .frag (.blk b'' off .whole) (i - j) := by
        have := congrArg (·[i - j]?) hg'
        simp only [Mem.getBytes, List.getElem?_map, List.getElem?_range (show i - j < 8 by omega)] at this
        simpa [show j + (i - j) = i by omega] using this
      rw [hc] at h0; injection h0 with h0; subst h0
      rcases hpb with ⟨o', _, ho'⟩ | ⟨_, _, _, _, ho', _⟩ <;> cases ho'
      exact ⟨tb, htb, hown', _, _, rfl⟩
  -- Integer bytes, and `.undef` past them, are no fragment.
  have intCase : ∀ bs : List AByte, (∀ x ∈ bs, ∃ v, x = .int v) → blk'.contents i = bs.getD i .undef → False := by
    intro bs hbs hc
    rw [hc, List.getD_eq_getElem?_getD] at h0
    cases hx : bs[i]? with
    | none => rw [hx] at h0; cases h0
    | some x =>
      rw [hx] at h0
      obtain ⟨v, rfl⟩ := hbs x (List.mem_of_getElem? hx)
      cases h0
  by_cases h1 : b' < L.syms.length
  · obtain ⟨s', hs'⟩ : ∃ s', L.syms[b']? = some s' := ⟨_, List.getElem?_eq_getElem h1⟩
    obtain ⟨blk₀, hb₀, hib, -, -, -⟩ := hm.blocks b' s' hs'
    rw [hb'] at hb₀; cases hb₀
    cases hib with
    | fnUnit _ _ _ hsz => omega
    | fnEnv _ _ _ _ hsz => omega
    | @objUnit u g n bs _ hd _ hbs _ _ _ _ hc _ =>
      have hsm : s' ∈ L.syms := List.mem_of_getElem? hs'
      have hdm : (u, g) ∈ L.objDefs s' := by rw [hd]; simp
      have hf := (List.all_eq_true.mp ((List.all_eq_true.mp hna) s' hsm)) (u, g) hdm
      exact (intCase bs (initBytes_int hf hbs) (hc i)).elim
    | objEnv _ _ _ _ _ hk hown =>
      exact envCase hown (by simp [Block.isObject, hk])
  by_cases h2 : b' < L.syms.length + L.strs.length
  · obtain ⟨x, hx⟩ : ∃ x, L.strs[b' - L.syms.length]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨blk₀, hb₀, hst, -⟩ := hm.strs _ x hx
    rw [show L.syms.length + (b' - L.syms.length) = b' by omega, hb'] at hb₀; cases hb₀
    refine (intCase _ ?_ (hst.contents i)).elim
    intro y hy
    simp only [unitBytes, List.mem_flatMap, List.mem_map] at hy
    obtain ⟨_, _, v, -, rfl⟩ := hy
    exact ⟨v, rfl⟩
  have hlt : b' < m.next := Nat.lt_of_not_le fun h => by rw [hm.noOther b' h] at hb'; cases hb'
  obtain ⟨blk₀, hb₀, hst⟩ := hm.envStatic b' (by omega) hlt
  rw [hb'] at hb₀; cases hb₀
  exact envCase hst.2.1 hst.1

/-- **A fragment byte of a startup object is part of a whole pointer**
to a block the environment can name, when no unit object's initialiser
holds an address: the units' objects and string literals hold integer
bytes, and the environment's objects integers and whole pointers
(`EnvBytes`). -/
theorem initMem_frag (hm : InitMem L m) (hna : noInitAddrs L = true) {b : Nat} {blk : Block} {i : Nat} {p : Ptr}
    {k : Nat} (hb : m.blocks b = some blk) (hobj : blk.isObject = true) (hi : i < blk.size)
    (hc : blk.contents i = .frag p k) {b₀ : BlockId} (hpb : PtrBlock p b₀) :
    ∃ tb, m.blocks b₀ = some tb ∧ ((∃ s, L.syms[b₀]? = some s ∧ s.unit = none) ∨ tb.owner = .env) ∧
      ∃ j, j + 8 ≤ blk.size ∧ Mem.WordReach m (Mem.getBytes blk j 8) b₀ := by
  have envCase : blk.owner = .env →
      ∃ tb, m.blocks b₀ = some tb ∧ ((∃ s, L.syms[b₀]? = some s ∧ s.unit = none) ∨ tb.owner = .env) ∧
        ∃ j, j + 8 ≤ blk.size ∧ Mem.WordReach m (Mem.getBytes blk j 8) b₀ := by
    intro hown
    rcases hm.envBytes b blk hb hown hobj i hi with ⟨v, hv⟩ |
        ⟨j, b'', off, tb, hj, hij, hj8, hg', htb, hown', -⟩
    · rw [hv] at hc; cases hc
    · have hc' : blk.contents i = .frag (.blk b'' off .whole) (i - j) := by
        have := congrArg (·[i - j]?) hg'
        simp only [Mem.getBytes, List.getElem?_map, List.getElem?_range (show i - j < 8 by omega)] at this
        simpa [show j + (i - j) = i by omega] using this
      rw [hc'] at hc; injection hc with hc; subst hc
      rcases hpb with ⟨o', _, ho'⟩ | ⟨_, _, _, _, ho', _⟩ <;> cases ho'
      exact ⟨tb, htb, hown', j, hj8, .blk b₀ off .whole, by rw [hg']; simp [Mem.wholePtr, List.range_succ],
        .inl ⟨off, .whole, rfl⟩⟩
  have intCase : ∀ bs : List AByte, (∀ x ∈ bs, ∃ v, x = .int v) → blk.contents i = bs.getD i .undef → False := by
    intro bs hbs hc'
    rw [hc', List.getD_eq_getElem?_getD] at hc
    cases hx : bs[i]? with
    | none => rw [hx] at hc; cases hc
    | some x =>
      rw [hx] at hc
      obtain ⟨v, rfl⟩ := hbs x (List.mem_of_getElem? hx)
      cases hc
  by_cases h1 : b < L.syms.length
  · obtain ⟨s', hs'⟩ : ∃ s', L.syms[b]? = some s' := ⟨_, List.getElem?_eq_getElem h1⟩
    obtain ⟨blk₀, hb₀, hib, -, -, -⟩ := hm.blocks b s' hs'
    rw [hb] at hb₀; cases hb₀
    cases hib with
    | fnUnit _ hk => simp [Block.isObject, hk] at hobj
    | fnEnv _ _ hk => simp [Block.isObject, hk] at hobj
    | @objUnit u g n bs _ hd _ hbs _ _ _ _ hc' _ =>
      have hsm : s' ∈ L.syms := List.mem_of_getElem? hs'
      have hdm : (u, g) ∈ L.objDefs s' := by rw [hd]; simp
      have hf := (List.all_eq_true.mp ((List.all_eq_true.mp hna) s' hsm)) (u, g) hdm
      exact (intCase bs (initBytes_int hf hbs) (hc' i)).elim
    | objEnv _ _ _ _ _ _ hown => exact envCase hown
  by_cases h2 : b < L.syms.length + L.strs.length
  · obtain ⟨x, hx⟩ : ∃ x, L.strs[b - L.syms.length]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨blk₀, hb₀, hst, -⟩ := hm.strs _ x hx
    rw [show L.syms.length + (b - L.syms.length) = b by omega, hb] at hb₀; cases hb₀
    refine (intCase _ ?_ (hst.contents i)).elim
    intro y hy
    simp only [unitBytes, List.mem_flatMap, List.mem_map] at hy
    obtain ⟨_, _, v, -, rfl⟩ := hy
    exact ⟨v, rfl⟩
  have hlt : b < m.next := Nat.lt_of_not_le fun h => by rw [hm.noOther b h] at hb; cases hb
  obtain ⟨blk₀, hb₀, hst⟩ := hm.envStatic b (by omega) hlt
  rw [hb] at hb₀; cases hb₀
  exact envCase hst.2.1

/-- **A fragment byte of a startup object is one of a block pointer**
(`initMem_frag`'s cases): no startup byte holds an ambiguity. -/
theorem initMem_frag_blk (hm : InitMem L m) {b : Nat} {blk : Block} {i : Nat} {p : Ptr}
    {k : Nat} (hb : m.blocks b = some blk) (hobj : blk.isObject = true) (hi : i < blk.size)
    (hc : blk.contents i = .frag p k) : ∃ b' off, p = .blk b' off .whole := by
  have envCase : blk.owner = .env → ∃ b' off, p = .blk b' off .whole := by
    intro hown
    rcases hm.envBytes b blk hb hown hobj i hi with ⟨v, hv⟩ |
        ⟨j, b'', off, tb, hj, hij, hj8, hg', -, -, -⟩
    · rw [hv] at hc; cases hc
    · have hc' : blk.contents i = .frag (.blk b'' off .whole) (i - j) := by
        have := congrArg (·[i - j]?) hg'
        simp only [Mem.getBytes, List.getElem?_map, List.getElem?_range (show i - j < 8 by omega)] at this
        simpa [show j + (i - j) = i by omega] using this
      rw [hc'] at hc; injection hc with hc; exact ⟨b'', off, hc.symm⟩
  have intCase : ∀ bs : List AByte, (∀ x ∈ bs, ∃ v, x = .int v) → blk.contents i = bs.getD i .undef → False := by
    intro bs hbs hc'
    rw [hc', List.getD_eq_getElem?_getD] at hc
    cases hx : bs[i]? with
    | none => rw [hx] at hc; cases hc
    | some x =>
      rw [hx] at hc
      obtain ⟨v, rfl⟩ := hbs x (List.mem_of_getElem? hx)
      cases hc
  by_cases h1 : b < L.syms.length
  · obtain ⟨s', hs'⟩ : ∃ s', L.syms[b]? = some s' := ⟨_, List.getElem?_eq_getElem h1⟩
    obtain ⟨blk₀, hb₀, hib, -, -, -⟩ := hm.blocks b s' hs'
    rw [hb] at hb₀; cases hb₀
    cases hib with
    | fnUnit _ hk => simp [Block.isObject, hk] at hobj
    | fnEnv _ _ hk => simp [Block.isObject, hk] at hobj
    | @objUnit u g n bs _ _ _ hbs _ _ _ _ hc' _ =>
      rw [hc' i, List.getD_eq_getElem?_getD] at hc
      cases hx : bs[i]? with
      | none => rw [hx] at hc; cases hc
      | some x =>
        rw [hx] at hc
        exact initBytes_blk hbs x (List.mem_of_getElem? hx) p k hc
    | objEnv _ _ _ _ _ _ hown => exact envCase hown
  by_cases h2 : b < L.syms.length + L.strs.length
  · obtain ⟨x, hx⟩ : ∃ x, L.strs[b - L.syms.length]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨blk₀, hb₀, hst, -⟩ := hm.strs _ x hx
    rw [show L.syms.length + (b - L.syms.length) = b by omega, hb] at hb₀; cases hb₀
    refine (intCase _ ?_ (hst.contents i)).elim
    intro y hy
    simp only [unitBytes, List.mem_flatMap, List.mem_map] at hy
    obtain ⟨_, _, v, -, rfl⟩ := hy
    exact ⟨v, rfl⟩
  have hlt : b < m.next := Nat.lt_of_not_le fun h => by rw [hm.noOther b h] at hb; cases hb
  obtain ⟨blk₀, hb₀, hst⟩ := hm.envStatic b (by omega) hlt
  rw [hb] at hb₀; cases hb₀
  exact envCase hst.2.1

/-- **A startup memory holds no ambiguity**, with recorded comparisons
that name none (`initMem_frag_blk`, `InitMem.extCalls`). -/
theorem initMem_noAmbAt (hm : InitMem L m) {cs : List PlaceCon} (hca : ConsNoAmb cs) (b₁ b₂ : BlockId) (j : Nat) :
    ¬ ({ m with constraints := cs } : Mem).AmbAt b₁ b₂ j := by
  rintro (⟨b, blk, i, s, k, hb, -, hobj, hi, hc⟩ | ⟨c, hc, -, hp⟩ | ⟨f, h, cs', hf, -⟩)
  · obtain ⟨_, _, he⟩ := initMem_frag_blk hm hb hobj hi hc; cases he
  · rcases hp with hp | hp
    · exact (hca c hc b₁ b₂ j).1 hp
    · exact (hca c hc b₁ b₂ j).2 hp
  · have : m.extCalls f = some (h, cs') := hf
    rw [hm.extCalls f] at this; cases this

/-- **The identifiers of a startup memory are fresh**, with recorded
comparisons that name no ambiguity: no ambiguity is linked
(`InitMem.ambRepId`), none is held (`initMem_frag_blk`,
`InitMem.extCalls`), and none has a choice (`InitMem.ambFresh`). -/
theorem initMem_ambFresh (hm : InitMem L m) {cs : List PlaceCon}
    (hca : ConsNoAmb cs) :
    AmbFresh { m with constraints := cs } := by
  have hno := initMem_noAmbAt hm hca
  refine ⟨fun k _ j hj => ?_, fun b₁ b₂ j ha => (hno _ _ _ ha).elim, fun b₁ b₂ j _ _ _ ha => (hno _ _ _ ha).elim,
    fun k _ => hm.ambFresh _⟩
  show m.ambRep j ≠ m.ambRep k
  rw [hm.ambRepId, hm.ambRepId]; exact hj

/-- **Every unit object and string literal of a link is of some bytes**:
every unit object definition has a size (`objSize`), and it is positive,
as the slice's objects are (`Frontend.Typed.checkAt`, C17 6.2.6.1p2); and
every array of `L.strs`, a string literal's (C17 6.4.5p6) or a modelled
`__func__`'s (C17 6.4.2.2p1), is of at least one code unit (its
terminating null) of a positive width. -/
def objsPos (L : Linked) : Bool :=
  (L.syms.all fun s => (L.objDefs s).all fun d =>
    (objSize L.target (L.comps d.1) (L.enums d.1) d.2.type.ty).any (0 < ·)) &&
  L.strs.all fun x => decide (0 < x.2.units.size * unitSize L.target x.2.elem)

/-- **No startup object is empty**, when no unit object or string
literal is (`objsPos`): the environment's objects are of some bytes
(`InitBlock.objEnv`, `EnvStatic`), and the functions' blocks are no
objects. -/
theorem initMem_noEmptyExposed (hm : InitMem L m) (hpos : objsPos L = true) (cs : List PlaceCon) :
    NoEmptyExposed { m with constraints := cs } := by
  intro b₀ blk₀ hb₀ _ hobj₀ _
  simp only [objsPos, Bool.and_eq_true, List.all_eq_true] at hpos
  suffices key : ∀ (b : Nat) (blk : Block), m.blocks b = some blk → blk.isObject = true → 0 < blk.size from
    key b₀ blk₀ hb₀ hobj₀
  intro b blk hb hobj
  by_cases h1 : b < L.syms.length
  · obtain ⟨blk₀, hb₀, hi, -⟩ := hm.blocks b _ (List.getElem?_eq_getElem h1)
    rw [hb] at hb₀; cases hb₀
    cases hi with
    | fnUnit _ hk => simp [Block.isObject, hk] at hobj
    | fnEnv _ _ hk => simp [Block.isObject, hk] at hobj
    | objUnit hd hn _ hs =>
      have := hpos.1 _ (List.getElem_mem h1) _ (by rw [hd]; exact List.mem_singleton_self _)
      rw [hn] at this; rw [hs]; simpa using this
    | objEnv _ _ _ _ _ _ _ hz _ => exact hz
  by_cases h2 : b < L.syms.length + L.strs.length
  · have hi : b - L.syms.length < L.strs.length := by omega
    obtain ⟨blk₀, hb₀, hst, -⟩ := hm.strs (b - L.syms.length) _ (List.getElem?_eq_getElem hi)
    rw [show L.syms.length + (b - L.syms.length) = b by omega, hb] at hb₀; cases hb₀
    rw [hst.size]; simpa using hpos.2 _ (List.getElem_mem hi)
  have hlt : b < m.next := Nat.lt_of_not_le fun h => by rw [hm.noOther b h] at hb; cases hb
  obtain ⟨blk₀, hb₀, hst⟩ := hm.envStatic b (by omega) hlt
  rw [hb] at hb₀; cases hb₀
  exact hst.2.2.2.2.2.1

/-- **The candidates of a startup memory are adjacent**: it holds no
ambiguity (`initMem_noAmbAt`). -/
theorem initMem_ambAdj (hm : InitMem L m) {cs : List PlaceCon} (hca : ConsNoAmb cs) :
    AmbAdj { m with constraints := cs } := fun b₁ b₂ j ha => (initMem_noAmbAt hm hca b₁ b₂ j ha).elim

/-- **A fragment byte of a startup object names a shared block with an
address** (`initMem_frag`, `InitMem.revealed`). -/
theorem initMem_fragsShared (hm : InitMem L m) (hna : noInitAddrs L = true) : FragsShared m := by
  intro b blk i p k hb hobj hsh₀ hi hc b₀ hpb
  obtain ⟨tb, htb, -, j, hj8, hw⟩ := initMem_frag hm hna hb hobj hi hc hpb
  have hsh : tb.shared = true :=
    (hm.sharedIff _ tb htb).2 (.word ((hm.sharedIff b blk hb).1 hsh₀) hb hj8 hw)
  exact ⟨tb, htb, hsh, by rw [hm.revealed _ tb htb]; exact hsh⟩

/-- **No startup block holds a pointer stored whole to the block of a
symbol with internal linkage owned by the unit**, when no unit object's
initialiser holds an address (`initMem_word`). -/
theorem no_word_into (hm : InitMem L m) (hna : noInitAddrs L = true) {b : Nat} {s : Sym} {blk : Block}
    (hs : L.syms[b]? = some s) (hu : s.unit.isSome) (hb : m.blocks b = some blk) (ho : blk.owner = .unit)
    {b' : Nat} {blk' : Block} {i : Nat} (hb' : m.blocks b' = some blk') (hi : i + 8 ≤ blk'.size)
    (hw : Mem.WordReach m (Mem.getBytes blk' i 8) b) : False := by
  obtain ⟨p, hp, hpb⟩ := hw
  obtain ⟨tb, htb, hn, -⟩ := initMem_word hm hna hb' hi hp (ptrBlock_of_norm hpb)
  rw [hb] at htb; cases htb
  rcases hn with ⟨s', hs', hu'⟩ | ho'
  · rw [hs] at hs'; cases hs'; rw [hu'] at hu; cases hu
  · rw [ho] at ho'; cases ho'

/-- **A unit's static is private at startup**: the block of a symbol with
internal linkage that the unit owns is neither shared nor exposed (nor
revealed), when no unit object's initialiser holds an address. -/
theorem init_private (hm : InitMem L m) (hna : noInitAddrs L = true) {b : Nat} {s : Sym} {blk : Block}
    (hs : L.syms[b]? = some s) (hu : s.unit.isSome) (hb : m.blocks b = some blk) (ho : blk.owner = .unit) :
    blk.shared = false ∧ blk.exposed = false ∧ blk.addr = none := by
  have hsh : blk.shared = false := by
    cases e : blk.shared
    · rfl
    · exfalso
      cases (hm.sharedIff b blk hb).1 e with
      | sym hs' hu' _ => rw [hs] at hs'; cases hs'; rw [hu'] at hu; cases hu
      | env hb₁ ho₁ => rw [hb] at hb₁; cases hb₁; rw [ho] at ho₁; cases ho₁
      | word _ hb' hi hw => exact no_word_into hm hna hs hu hb ho hb' hi hw
  refine ⟨hsh, by rw [hm.exposedShared b blk hb, hsh], ?_⟩
  have := hm.revealed b blk hb
  rw [hsh] at this
  exact Option.not_isSome_iff_eq_none.mp (by simp [this])

/-- **The environment's operations that read nothing keep a unit's
private static** that is no loader data object (`Block.loaderData`;
`envOps_keep`). -/
theorem envOps_keep_private {A : Nat → Prop} {m₀ m' : Mem} {ops : List EnvOp} (he : m₀.EnvOps A ops m')
    (hr : Libc.NoReads ops) (hw : MInv m₀) {b : Nat} {blk : Block} (hb : m₀.blocks b = some blk)
    (hsh : blk.shared = false) (hld : blk.loaderData = none) (ho : blk.owner = .unit) : m'.blocks b = some blk :=
  (envOps_keep he hr hw).1 b blk hb (.inr ⟨hsh, hld⟩) (by rw [ho]; decide)

/-- **No startup block has died**: the symbols', the string literals'
and the environment's own static storage. -/
theorem initMem_died (hm : InitMem L m) {b : Nat} {blk : Block} (hb : m.blocks b = some blk) : blk.died = none := by
  by_cases h1 : b < L.syms.length
  · obtain ⟨blk₀, hb₀, -, -, -, hd⟩ := hm.blocks b _ (List.getElem?_eq_getElem h1)
    rw [hb] at hb₀; cases hb₀; exact hd
  by_cases h2 : b < L.syms.length + L.strs.length
  · obtain ⟨blk₀, hb₀, -, -, -, hd, -⟩ := hm.strs (b - L.syms.length) _ (List.getElem?_eq_getElem (by omega))
    rw [show L.syms.length + (b - L.syms.length) = b by omega, hb] at hb₀; cases hb₀; exact hd
  have hlt : b < m.next := Nat.lt_of_not_le fun h => by rw [hm.noOther b h] at hb; cases hb
  obtain ⟨blk₀, hb₀, hst⟩ := hm.envStatic b (by omega) hlt
  rw [hb] at hb₀; cases hb₀
  exact hst.2.2.2.2.1

/-- **A startup memory is one the proofs start from** (`MemOK`), when no
unit object's initialiser holds an address and every unit object and
string literal is of some bytes (`objsPos`, by `rfl` of a concrete link),
with recorded comparisons `cs` that name no ambiguity (`ConsNoAmb`), name
only the startup blocks of the symbols and string literals, and leave a
placement (the image's placement facts,
`Main.pin`): no block has died (`initMem_died`), every exposed block is
shared, and a pointer stored whole in a shared block points to a block of
a symbol with external linkage or of the environment (`initMem_word`),
which is shared because `ExportReach.word` reaches it from the shared
block holding the pointer. -/
theorem memOK_initMem (hm : InitMem L m) (hna : noInitAddrs L = true) {cs : List PlaceCon}
    (hcs : ∀ c ∈ cs, PtrBelow (L.syms.length + L.strs.length) c.p ∧ PtrBelow (L.syms.length + L.strs.length) c.q)
    (hca : ConsNoAmb cs)
    (hpl : ∃ pl, Consistent { m with constraints := cs } pl) (hpos : objsPos L = true := by rfl) :
    MemOK { m with constraints := cs } := by
  refine ⟨⟨hm.noOther, fun b blk hb _ => initMem_died hm hb, hpl⟩,
    fun b blk d hb hd => (by rw [initMem_died hm hb] at hd; cases hd),
    fun c hc => ⟨(hcs c hc).1.mono hm.next, (hcs c hc).2.mono hm.next⟩,
    fun b blk hb he => (by rw [← hm.exposedShared b blk hb]; exact he), ?_, ?_, initMem_ambFresh hm hca, initMem_ambAdj hm hca,
    initMem_noEmptyExposed hm hpos cs⟩
  · intro b blk i p hb hsh hi hp b₀ hpb
    obtain ⟨tb, htb, -, o, s, rfl⟩ := initMem_word hm hna hb hi hp hpb
    exact ⟨tb, htb, (hm.sharedIff _ tb htb).2
      (.word ((hm.sharedIff b blk hb).1 hsh) hb hi ⟨_, hp, .inl ⟨o, s, rfl⟩⟩)⟩
  · exact fun b blk i p k hb ho hs hi hc => initMem_fragsShared hm hna b blk i p k hb ho hs hi hc

end

/-! ### Typed static initialisers of pure scalars -/

/-- The evaluation by `Red` steps of a pure scalar expression (`PE`)
leaves the memory as it is and stays one. -/
theorem redStar_PE {X : Ctx} {e : Ast.Expr} {r r₁ : RExpr} {m m₁ : Mem} (h : RedStar X r m r₁ m₁) :
    PE X m e r → m₁ = m ∧ PE X m e r₁ := by
  induction h with
  | refl => exact fun he => ⟨rfl, he⟩
  | step hp hr _ ih =>
    intro he
    obtain ⟨e₀, he₀, back⟩ := plug_PE hp he
    obtain ⟨rfl, hx, -⟩ := red_PE he₀ hr
    exact ih (back hx)

/-- **A pure scalar initialiser is defined**: no evaluation of a constant
expression with a value (`Good`: an integer constant, among others)
reaches undefined behaviour (`StaticExprUB`, what `InitExprsOK` asks of
each scalar of a typed static initialiser). -/
theorem not_staticExprUB {L : Linked} {u : Nat} {m : Mem} {e : Ast.Expr} (hg : Good (staticCtx L u) m e) :
    ¬ StaticExprUB L u m e := by
  rintro ⟨e₁, m₁, r, r', e₂, hs, hp, hw⟩
  obtain ⟨rfl, he₁⟩ := redStar_PE hs (.src hg)
  obtain ⟨e₀, he₀, -⟩ := plug_PE hp he₁
  rcases hw with ⟨hsl, hn⟩ | hu
  · exact hn (progress_slice (cellsLE_refl _) he₀ hsl)
  · exact he₀.not_redUB hu

/-- An integer constant, the scalar form of an `int` table's
initialiser. -/
def isIntConst : Ast.Expr → Bool
  | .mk (.intConst _) _ _ _ => true
  | _ => false

/-- **An integer constant initialiser is defined.** -/
theorem not_staticExprUB_intConst {L : Linked} {u : Nat} {m : Mem} {e : Ast.Expr} (he : isIntConst e = true) :
    ¬ StaticExprUB L u m e := by
  unfold isIntConst at he
  split at he
  · exact not_staticExprUB (.inl rfl)
  · cases he

end VerifiedCC.Logic
