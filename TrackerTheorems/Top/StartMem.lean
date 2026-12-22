/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Common

/-!
# A startup memory of any link of the startup class

`Realizable` (`TrackerTheorems/Statements.lean`) asks for an initial
state of the open semantics, so for a startup memory (`C.InitMem`). For a
well-formed link of `Common.StartupClass`, `startMem L` is one
(`startMem_init`, `exists_initMem`): one block per symbol, then one per
string literal, block `b` placed at `startStride * (b + 1)`
(`gridAddr`); a symbol with external linkage has its block shared,
exposed and revealed there (`startMem_ext`), every other block is
private and unrevealed. In the class no environment object exists and
no exported initialiser holds a pointer, so the blocks the environment
reaches at startup (`C.ExportReach`) are exactly those of the symbols
with external linkage (`exportReach_iff`).
-/

namespace TrackerTheorems.Top

open VerifiedCC VerifiedCC.C LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Common

/-- The address of block `b` in the startup layout. -/
def gridAddr (b : Nat) : Nat := startStride * (b + 1)

/-- The startup block of a symbol defined as the object `g` by unit `u`,
shared (and revealed at `a`) as `sh` says. -/
def objBlock (L : Linked) (u : Nat) (g : GlobalVar) (sh : Bool) (a : Option Nat) : Block :=
  let n := (objSize L.target (L.comps u) g.type.ty).getD 0
  { size := n, align := g.align, contents := fun i => ((initBytes L u g n).getD []).getD i .undef,
    alive := true, addr := a, exposed := sh, born := 0, died := none, shared := sh, kind := .object true,
    owner := .unit, ty := L.declTy u g.type }

/-- The startup block of the function `s`: of the unit that defines it,
or of the environment. -/
def fnBlock (L : Linked) (s : Sym) (sh : Bool) (a : Option Nat) : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := a, exposed := sh, born := 0,
    died := none, shared := sh, kind := .function ((L.funDefs s).head?.map (·.1)) s.name,
    owner := if (L.funDefs s).isEmpty then .env else .unit, ty := .untyped }

/-- The startup block of the `b`-th symbol `s`. -/
def symBlock (L : Linked) (b : Nat) (s : Sym) : Block :=
  let sh := s.unit.isNone
  let a := if sh then some (gridAddr b) else none
  match L.objDefs s with
  | [(u, g)] => objBlock L u g sh a
  | _ => fnBlock L s sh a

/-- The startup block of the string literal `x` of its unit `x.1`. -/
def strBlk (L : Linked) (x : Nat × StringData) : Block :=
  { size := x.2.units.size * unitSize L.target x.2.elem, align := (L.target.intLayout x.2.elem).align,
    contents := fun i => (unitBytes (unitSize L.target x.2.elem) x.2.units.toList).getD i .undef,
    alive := true, addr := none, exposed := false, born := 0, died := none, shared := false,
    kind := .object false, owner := .unit, ty := L.declTy x.1 (strTy x.2) }

/-- The startup memory's blocks and counters, before its one handoff view. -/
def startMem₀ (L : Linked) : Mem :=
  { blocks := fun b => if b < L.syms.length then (L.syms[b]?).map (symBlock L b)
      else (L.strs[b - L.syms.length]?).map (strBlk L),
    next := L.syms.length + L.strs.length, clock := 1, ambRep := id, vaSlots := fun _ _ => none,
    vaLive := fun _ _ => false, retMasks := [], handoffViews := [] }

/-- **The startup memory of `L`**: the symbols' blocks, then the string
literals', with the one view at a handoff its own (`InitMem.handoffViews`). -/
def startMem (L : Linked) : Mem := { startMem₀ L with handoffViews := [(startMem₀ L).sharedView] }

/-! ### The layout -/

theorem consistent_stride (m : Mem)
    (h : ∀ b blk, m.blocks b = some blk → b < 2 ^ 26 ∧ blk.size ≤ startStride ∧ startStride % blk.align = 0 ∧
      ∀ a, blk.addr = some a → a = gridAddr b)
    (hc : m.constraints = []) : Mem.Consistent m gridAddr := by
  refine ⟨fun (b : Nat) blk hb => ?_, fun (b b' : Nat) blk blk' hne hb hb' _ _ => ?_, by simp [hc]⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h b blk hb
    have h1' : b < 67108864 := h1
    refine Block.placed_of_le ?_ (by simp [gridAddr, startStride]) ?_ fun a ha => (h4 a ha).symm
    · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h3) (Nat.dvd_mul_right _ _))
    · simp only [gridAddr, startStride, Mem.addrBound] at h2 ⊢; omega
  · have h1 := (h b blk hb).2.1
    have h2 := (h b' blk' hb').2.1
    have hne' : b ≠ b' := hne
    simp only [gridAddr, startStride] at h1 h2 ⊢
    omega

/-! ### The symbols -/

theorem mem_foldl_dedup {α : Type} [DecidableEq α] {x : α} :
    ∀ (l acc : List α), x ∈ l.foldl (fun acc a => if a ∈ acc then acc else acc ++ [a]) acc → x ∈ acc ∨ x ∈ l
  | [], _, h => .inl h
  | a :: l, acc, h => by
    rcases mem_foldl_dedup l _ h with h | h
    · dsimp only at h
      split at h
      · exact .inl h
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · exact .inr (by simp at h; simp [h])
    · exact .inr (List.mem_cons_of_mem _ h)

theorem mem_of_mem_dedup {α : Type} [DecidableEq α] {x : α} {l : List α} (h : x ∈ dedup l) : x ∈ l :=
  (mem_foldl_dedup l [] h).resolve_left (by simp)

/-- A symbol of the link is declared as an object or as a function. -/
theorem decls_of_mem {L : Linked} {s : Sym} (hs : s ∈ L.syms) : L.objDecls s ≠ [] ∨ L.funDecls s ≠ [] := by
  obtain ⟨⟨P, u⟩, hPu, hs⟩ := List.mem_flatMap.1 (mem_of_mem_dedup hs)
  have hP : L.units[u]? = some P := by
    obtain ⟨hlt, he⟩ := List.mem_zipIdx' hPu
    simp [he]
  have hunits : (u, P) ∈ L.unitsOf s := by
    unfold Linked.unitsOf
    cases hsu : s.unit with
    | none => simpa using ⟨P, u, hPu, rfl, rfl⟩
    | some u' =>
      have : u' = u := by
        unfold unitSyms at hs
        rcases List.mem_append.1 hs with h | h <;>
        · obtain ⟨g, -, rfl⟩ := List.mem_map.1 h
          unfold symOf at hsu; split at hsu <;> simp_all
      subst this; simp [hP]
  unfold unitSyms at hs
  rcases List.mem_append.1 hs with h | h
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
    refine .inl (List.ne_nil_of_mem (a := (u, g)) ?_)
    exact List.mem_flatMap.2 ⟨(u, P), hunits, List.mem_map.2 ⟨g, List.mem_filter.2 ⟨(List.mem_filter.1 hg).1, by simp⟩, rfl⟩⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h
    refine .inr (List.ne_nil_of_mem (a := (u, f)) ?_)
    exact List.mem_flatMap.2 ⟨(u, P), hunits, List.mem_map.2 ⟨f, List.mem_filter.2 ⟨(List.mem_filter.1 hf).1, by simp⟩, rfl⟩⟩

section
variable {L : Linked} (hwf : L.WF) (hc : StartupClass L)
include hwf hc

/-- The block of a symbol whose definition is no single object is a
function's: declared as one, defined by a unit at most once. -/
theorem fn_cases {s : Sym} (hs : s ∈ L.syms) (ho : ∀ u g, L.objDefs s ≠ [(u, g)]) :
    L.funDecls s ≠ [] ∧ (L.funDefs s = [] ∨ ∃ u f body, L.funDefs s = [(u, f, body)]) ∧ L.objDefs s = [] := by
  have hod : L.objDefs s = [] := by
    have h1 := hwf.oneDef s hs
    match h : L.objDefs s with
    | [] => rfl
    | [(u, g)] => exact absurd h (ho u g)
    | _ :: _ :: _ => rw [h] at h1; simp at h1; omega
  refine ⟨?_, ?_, hod⟩
  · rcases decls_of_mem hs with h | h
    · exact absurd hod (hc.1 s hs h)
    · exact h
  · have h1 := hwf.oneDef s hs
    rw [hod] at h1
    match h : L.funDefs s with
    | [] => exact .inl rfl
    | [(u, f, body)] => exact .inr ⟨u, f, body, rfl⟩
    | _ :: _ :: _ => rw [h] at h1; simp at h1

/-- **A symbol's startup block is its `InitBlock`.** -/
theorem symBlock_init {b : Nat} {s : Sym} (hs : s ∈ L.syms) : InitBlock L s (symBlock L b s) := by
  by_cases ho : ∃ u g, L.objDefs s = [(u, g)]
  · obtain ⟨u, g, hd⟩ := ho
    have hmem : (u, g) ∈ L.objDefs s := by rw [hd]; simp
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (hwf.defTypes s hs _ hmem)
    obtain ⟨bs, hbs, -⟩ := hwf.initOK s hs _ hmem n hn
    have hb : symBlock L b s = objBlock L u g s.unit.isNone (if s.unit.isNone then some (gridAddr b) else none) := by
      simp only [symBlock, hd]
    rw [hb]
    exact .objUnit hd hn hbs (by simp [objBlock, hn]) rfl rfl rfl (fun i => by simp [objBlock, hn, hbs]) rfl
  · have ho' : ∀ u g, L.objDefs s ≠ [(u, g)] := fun u g h => ho ⟨u, g, h⟩
    obtain ⟨hfd, hdefs, hod⟩ := fn_cases hwf hc hs ho'
    have hb : symBlock L b s = fnBlock L s s.unit.isNone (if s.unit.isNone then some (gridAddr b) else none) := by
      simp only [symBlock, hod]
    rw [hb]
    rcases hdefs with hdefs | ⟨u, f, body, hdefs⟩
    · exact .fnEnv hfd hdefs (by simp [fnBlock, hdefs]) (by simp [fnBlock, hdefs]) rfl rfl rfl
    · exact .fnUnit hdefs (by simp [fnBlock, hdefs]) (by simp [fnBlock, hdefs]) rfl rfl rfl

end

/-! ### The blocks of `startMem` -/

theorem startMem_sym {L : Linked} {b : Nat} {s : Sym} (h : L.syms[b]? = some s) :
    (startMem L).blocks b = some (symBlock L b s) := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 h
  simp [startMem, startMem₀, hlt, he]

theorem startMem_str {L : Linked} {i : Nat} {x : Nat × StringData} (h : L.strs[i]? = some x) :
    (startMem L).blocks (L.syms.length + i) = some (strBlk L x) := by
  simp [startMem, startMem₀, h]

/-- Every block of `startMem` is a symbol's or a string literal's. -/
theorem startMem_cases {L : Linked} {b : Nat} {blk : Block} (h : (startMem L).blocks b = some blk) :
    (∃ s, L.syms[b]? = some s ∧ blk = symBlock L b s) ∨
      ∃ x, b = L.syms.length + (b - L.syms.length) ∧ L.strs[b - L.syms.length]? = some x ∧ blk = strBlk L x := by
  by_cases hlt : b < L.syms.length
  · simp only [startMem, startMem₀, hlt, ↓reduceIte] at h
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inl ⟨s, hs, rfl⟩
  · simp only [startMem, startMem₀, hlt, ↓reduceIte] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨x, by omega, hx, rfl⟩

theorem symBlock_shared (L : Linked) (b : Nat) (s : Sym) : (symBlock L b s).shared = s.unit.isNone := by
  unfold symBlock; split <;> rfl

theorem symBlock_exposed (L : Linked) (b : Nat) (s : Sym) : (symBlock L b s).exposed = s.unit.isNone := by
  unfold symBlock; split <;> rfl

theorem symBlock_addr (L : Linked) (b : Nat) (s : Sym) :
    (symBlock L b s).addr = if s.unit.isNone then some (gridAddr b) else none := by
  unfold symBlock; split <;> rfl

theorem symBlock_alive (L : Linked) (b : Nat) (s : Sym) :
    (symBlock L b s).alive = true ∧ (symBlock L b s).born = 0 ∧ (symBlock L b s).died = none ∧
      (symBlock L b s).regLike = false ∧ (symBlock L b s).eff = (fun _ => none) := by
  unfold symBlock; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- An environment-owned startup block of a symbol is a function's. -/
theorem symBlock_owner_env {L : Linked} {b : Nat} {s : Sym} (h : (symBlock L b s).owner = .env) :
    (symBlock L b s).isObject = false := by
  unfold symBlock at h ⊢
  split at h
  · simp [objBlock] at h
  · rfl

/-- An environment-owned startup block of a symbol is a function's,
which no unit defines. -/
theorem symBlock_owner_env' {L : Linked} {b : Nat} {s : Sym} (h : (symBlock L b s).owner = .env) :
    L.funDefs s = [] ∧ ¬ ∃ u g, L.objDefs s = [(u, g)] := by
  unfold symBlock at h
  split at h
  · simp [objBlock] at h
  · rename_i hno
    refine ⟨?_, fun ⟨u, g, hd⟩ => hno u g hd⟩
    simp only [fnBlock] at h
    cases hf : L.funDefs s with
    | nil => rfl
    | cons _ _ => simp [hf] at h

section
variable {L : Linked} (hwf : L.WF) (hc : StartupClass L)
include hwf hc

/-- No byte of a block of `startMem` that the environment can reach
starts a pointer (a fragment). -/
theorem noFrag_ext {b : Nat} {s : Sym} (hs : L.syms[b]? = some s) (hsu : s.unit = none) (i : Nat) (p : Ptr) (k : Nat) :
    (symBlock L b s).contents i ≠ .frag p k := by
  unfold symBlock
  split
  · rename_i u g hd
    simp only [objBlock]
    intro he
    have hmem : (u, g) ∈ L.objDefs s := by rw [hd]; simp
    have hsm : s ∈ L.syms := List.mem_of_getElem? hs
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (hwf.defTypes s hsm _ hmem)
    obtain ⟨bs, hbs, -⟩ := hwf.initOK s hsm _ hmem n hn
    rw [hn, Option.getD_some, hbs, Option.getD_some] at he
    have hx : bs[i]?.getD .undef = .frag p k := he
    cases hi : bs[i]? with
    | none => rw [hi] at hx; cases hx
    | some x =>
      rw [hi] at hx; simp only [Option.getD_some] at hx; subst hx
      exact hc.2.1 s hsm hsu _ hmem n bs hn hbs _ (List.mem_of_getElem? hi) p k rfl
  · simp [fnBlock]

/-- **The blocks the environment reaches at startup** are those of the
symbols with external linkage. -/
theorem exportReach_ext {b : Nat} (h : ExportReach L (startMem L) b) : ∃ s, L.syms[b]? = some s ∧ s.unit = none := by
  induction h with
  | sym hs hu => exact ⟨_, hs, hu⟩
  | env hb ho =>
    rcases startMem_cases hb with ⟨s, hs, rfl⟩ | ⟨x, -, -, rfl⟩
    · refine ⟨s, hs, ?_⟩
      have hsm : s ∈ L.syms := List.mem_of_getElem? hs
      cases hsu : s.unit with
      | none => rfl
      | some u =>
        exfalso
        have hloc := hwf.localDef s hsm (by simp [hsu])
        obtain ⟨hf, hno⟩ := symBlock_owner_env' ho
        rw [hf, List.length_nil, Nat.add_zero] at hloc
        obtain ⟨⟨u', g⟩, hd⟩ := List.length_eq_one_iff.1 hloc
        exact hno ⟨u', g, hd⟩
    · cases ho
  | @word b b' blk' i _ hb' hsz hw ih =>
    obtain ⟨s', hs', hsu'⟩ := ih
    obtain ⟨p, hp, -⟩ := hw
    rw [startMem_sym hs'] at hb'
    cases hb'
    have h0 : (symBlock L b' s').contents (i + 0) = .frag p 0 := by
      have hg : Mem.getBytes (symBlock L b' s') i 8 = (symBlock L b' s').contents (i + 0) ::
          (List.range 7).map (fun j => (symBlock L b' s').contents (i + (j + 1))) := by
        simp only [Mem.getBytes]; rfl
      rw [hg] at hp
      unfold Mem.wholePtr at hp
      split at hp
      · rename_i q _ hq
        simp only [List.cons.injEq] at hq
        split at hp
        · cases hp; exact hq.1
        · cases hp
      · cases hp
    exact absurd h0 (noFrag_ext hwf hc hs' hsu' _ _ _)

theorem exportReach_iff {b : Nat} : ExportReach L (startMem L) b ↔ ∃ s, L.syms[b]? = some s ∧ s.unit = none :=
  ⟨exportReach_ext hwf hc, fun ⟨_, hs, hu⟩ => .sym hs hu⟩

/-- **`startMem L` is a startup memory of `L`.** -/
theorem startMem_init (hlo : L.loaderObjs = [] := by rfl) : InitMem L (startMem L) := by
  have hlen := hc.2.2.2.2
  refine ⟨Nat.le_refl _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl,
    ⟨_, consistent_stride _ ?_ rfl⟩, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, rfl⟩
  · intro b s hs
    obtain ⟨h1, h2, h3, -, -⟩ := symBlock_alive L b s
    exact ⟨_, startMem_sym hs, symBlock_init hwf hc (List.mem_of_getElem? hs), h1, h2, h3⟩
  · intro i x hx
    exact ⟨_, startMem_str hx, ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  · intro (b : Nat) h1 h2; have h2' : b < L.syms.length + L.strs.length := h2; omega
  · intro (b : Nat) hb
    have hb' : L.syms.length + L.strs.length ≤ b := hb
    simp only [startMem, startMem₀]
    have : ¬ b < L.syms.length := by omega
    simp only [this, ↓reduceIte, Option.map_eq_none_iff]
    exact List.getElem?_eq_none (by omega)
  · intro b blk hb ho hob
    rcases startMem_cases hb with ⟨s, -, rfl⟩ | ⟨x, -, -, rfl⟩
    · rw [symBlock_owner_env ho] at hob; cases hob
    · cases ho
  · intro b blk hb
    rw [exportReach_iff hwf hc]
    rcases startMem_cases hb with ⟨s, hs, rfl⟩ | ⟨x, hb', hx, rfl⟩
    · rw [symBlock_shared]
      constructor
      · intro h; exact ⟨s, hs, by simpa using h⟩
      · rintro ⟨s', hs', hu⟩; rw [hs] at hs'; cases hs'; simp [hu]
    · simp only [strBlk, Bool.false_eq_true, false_iff]
      rintro ⟨s, hs, -⟩
      have := (List.getElem?_eq_some_iff.1 hs).1
      have := (List.getElem?_eq_some_iff.1 hx).1
      omega
  · intro b blk hb
    rcases startMem_cases hb with ⟨s, -, rfl⟩ | ⟨x, -, -, rfl⟩
    · rw [symBlock_exposed, symBlock_shared]
    · rfl
  · intro b blk hb
    rcases startMem_cases hb with ⟨s, -, rfl⟩ | ⟨x, -, -, rfl⟩
    · rw [symBlock_addr, symBlock_shared]; cases s.unit <;> rfl
    · rfl
  · intro (b : Nat) blk hb
    rcases startMem_cases hb with ⟨s, hs, rfl⟩ | ⟨x, hb', hx, rfl⟩
    · have hlt := (List.getElem?_eq_some_iff.1 hs).1
      have hsm : s ∈ L.syms := List.mem_of_getElem? hs
      refine ⟨show b < 67108864 by omega, ?_, ?_, fun a ha => ?_⟩
      · unfold symBlock; split
        · rename_i u g hd
          have hmem : (u, g) ∈ L.objDefs s := by rw [hd]; simp
          obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (hwf.defTypes s hsm _ hmem)
          simp only [objBlock, hn, Option.getD_some]
          exact (hc.2.2.1 s hsm _ hmem n hn).1
        · simp [fnBlock, startStride]
      · unfold symBlock; split
        · rename_i u g hd
          have hmem : (u, g) ∈ L.objDefs s := by rw [hd]; simp
          obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (hwf.defTypes s hsm _ hmem)
          exact (hc.2.2.1 s hsm _ hmem n hn).2
        · simp [fnBlock]; rfl
      · rw [symBlock_addr] at ha; split at ha <;> simp_all
    · have hlt := (List.getElem?_eq_some_iff.1 hx).1
      have hmem := List.mem_of_getElem? hx
      exact ⟨show b < 67108864 by omega, (hc.2.2.2.1 x hmem).1, (hc.2.2.2.1 x hmem).2, fun a ha => by cases ha⟩
  · intro b blk hb
    rcases startMem_cases hb with ⟨s, -, rfl⟩ | ⟨x, -, -, rfl⟩
    · exact (symBlock_alive L b s).2.2.2.1
    · rfl
  · intro b blk hb
    rcases startMem_cases hb with ⟨s, -, rfl⟩ | ⟨x, -, -, rfl⟩
    · exact (symBlock_alive L b s).2.2.2.2
    · rfl
  · intro b blk hb
    rw [Linked.loaderDataOf_nil hlo b]
    rcases startMem_cases hb with ⟨s, -, rfl⟩ | ⟨x, -, -, rfl⟩
    · unfold symBlock; split <;> rfl
    · rfl

/-- **A link of the startup class, with no loader data objects
(`Linked.loaderObjs`), has a startup memory.** -/
theorem exists_initMem (hlo : L.loaderObjs = []) : ∃ m, InitMem L m := ⟨_, startMem_init hwf hc hlo⟩

end

/-- **The symbols with external linkage are revealed at startup**: each
has its block in `startMem L`, alive, shared and exposed, at its layout
address. -/
theorem startMem_ext {L : Linked} {b : Nat} {s : Sym} (hs : L.syms[b]? = some s) (hu : s.unit = none) :
    ∃ blk, (startMem L).blocks b = some blk ∧ blk.addr = some (gridAddr b) ∧ blk.shared = true ∧
      blk.exposed = true ∧ blk.alive = true := by
  refine ⟨_, startMem_sym hs, ?_, ?_, ?_, (symBlock_alive L b s).1⟩
  · rw [symBlock_addr]; simp [hu]
  · rw [symBlock_shared]; simp [hu]
  · rw [symBlock_exposed]; simp [hu]

theorem startMem_constraints (L : Linked) : (startMem L).constraints = [] := rfl

/-! ### A decision procedure for the class -/

/-- A byte that is no pointer fragment. -/
def notFrag : AByte → Bool
  | .frag _ _ => false
  | _ => true

/-- **`StartupClass`, computed** (`startupClass_of_check`), for rows to
decide. The sizes are checked before the initialisers are expanded, so
an object over `startStride` is refused without building its bytes. -/
def startupCheck (S : Linked) : Bool :=
  S.syms.all (fun s => (S.objDecls s).isEmpty || !(S.objDefs s).isEmpty) &&
  S.syms.all (fun s => (S.objDefs s).all fun d =>
    match objSize S.target (S.comps d.1) d.2.type.ty with
    | some n => decide (n ≤ startStride) && startStride % d.2.align == 0
    | none => true) &&
  S.syms.all (fun s => s.unit.isSome || (S.objDefs s).all fun d =>
    match objSize S.target (S.comps d.1) d.2.type.ty with
    | some n => match initBytes S d.1 d.2 n with
      | some bs => bs.all notFrag
      | none => true
    | none => true) &&
  S.strs.all (fun x => decide (x.2.units.size * unitSize S.target x.2.elem ≤ startStride) &&
    startStride % (S.target.intLayout x.2.elem).align == 0) &&
  decide (S.syms.length + S.strs.length < 2 ^ 26)

theorem startupClass_of_check {S : Linked} (h : startupCheck S = true) : StartupClass S := by
  simp only [startupCheck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h3⟩, h2⟩, h4⟩, h5⟩ := h
  refine ⟨fun s hs hne => ?_, fun s hs hu d hd n bs hn hbs x hx p i hxe => ?_, fun s hs d hd n hn => ?_,
    fun x hx => ?_, h5⟩
  · rcases h1 s hs with h | h
    · exact absurd (List.isEmpty_iff.1 h) hne
    · simpa using h
  · rcases h2 s hs with h | h
    · simp [hu] at h
    · have := h d hd
      simp only [hn, hbs] at this
      have := List.all_eq_true.1 this x hx
      rw [hxe] at this; cases this
  · have := h3 s hs d hd
    rw [hn] at this
    simpa using this
  · simpa using h4 x hx

end TrackerTheorems.Top
