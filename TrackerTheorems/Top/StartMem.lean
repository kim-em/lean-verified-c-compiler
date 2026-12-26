/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Common

/-!
# A startup memory of any link of the startup class

`Realizable` (`TrackerTheorems/Statements.lean`) asks for an initial
state of the open semantics, so for a startup memory (`C.InitMem`). For a
well-formed link of `Common.StartupClass` that lists no loader data
objects (`Linked.loaderObjs = []`), `startMem L` is one
(`startMem_init`, `exists_initMem`): one block per symbol, then one per
string literal, block `b` placed at `startStride * (b + 1)`
(`gridAddr`); a symbol with external linkage has its block shared,
exposed and revealed there (`startMem_ext`), every other block is
private and unrevealed. An object no unit defines (glibc's `stdout`) is
the environment's block, zero-filled (`envBlock`). In the class every
pointer fragment in an exported object's initial bytes is of a pointer, at
offset 0 and with no subobject, to the block of a function with external
linkage (`fnFrag_ext`), and `startMem`'s environment blocks hold no
fragment, so the blocks the environment reaches in `startMem`
(`C.ExportReach`) are exactly those of the symbols with external
linkage (`exportReach_iff`, given separately that the link lists no
loader data object, `C.Linked.loaderObjs = []`).
-/

namespace TrackerTheorems.Top

open VerifiedCC VerifiedCC.C LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Common

/-- The address of block `b` in the startup layout. -/
def gridAddr (b : Nat) : Nat := startStride * (b + 1)

/-- The startup block of a symbol defined as the object `g` by unit `u`,
shared (and revealed at `a`) as `sh` says. -/
def objBlock (L : Linked) (u : Nat) (g : GlobalVar) (sh : Bool) (a : Option Nat) : Block :=
  let n := (objSize L.target (L.comps u) (L.enums u) g.type.ty).getD 0
  { size := n, align := g.align, contents := fun i => ((initBytes L u g n).getD []).getD i .undef,
    alive := true, addr := a, exposed := sh, born := 0, died := none, shared := sh, kind := .object true,
    owner := .unit, ty := L.declTy u g.type }

/-- The startup block of the function `s`: of the unit that defines it,
or of the environment. -/
def fnBlock (L : Linked) (s : Sym) (sh : Bool) (a : Option Nat) : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := a, exposed := sh, born := 0,
    died := none, shared := sh, kind := .function ((L.funDefs s).head?.map (·.1)) s.name,
    owner := if (L.funDefs s).isEmpty then .env else .unit, ty := .untyped }

/-- The startup block of an object `s` no unit defines, the
environment's, of its declaration `d` (`StartupClass`'s first one):
of `d`'s size and alignment, holding zero bytes. -/
def envBlock (L : Linked) (s : Sym) (d : Nat × GlobalVar) (sh : Bool) (a : Option Nat) : Block :=
  { size := (objSize L.target (L.comps d.1) (L.enums d.1) d.2.type.ty).getD 0, align := d.2.align, contents := fun _ => .int 0,
    alive := true, addr := a, exposed := sh, born := 0, died := none, shared := sh,
    kind := .object ((L.objDecls s).any fun d => !constObj d.2.type), owner := .env, ty := L.declTy d.1 d.2.type }

/-- The startup block of the `b`-th symbol `s`: its definition's, an
environment object's for an object no unit defines, or a function's. -/
def symBlock (L : Linked) (b : Nat) (s : Sym) : Block :=
  let sh := s.unit.isNone
  let a := if sh then some (gridAddr b) else none
  match L.objDefs s with
  | [(u, g)] => objBlock L u g sh a
  | _ => match (L.objDecls s).head? with
    | some d => envBlock L s d sh a
    | none => fnBlock L s sh a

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

omit hc in
/-- A symbol with no single object definition has none. -/
theorem objDefs_nil {s : Sym} (hs : s ∈ L.syms) (ho : ∀ u g, L.objDefs s ≠ [(u, g)]) : L.objDefs s = [] := by
  have h1 := hwf.oneDef s hs
  match h : L.objDefs s with
  | [] => rfl
  | [(u, g)] => exact absurd h (ho u g)
  | _ :: _ :: _ => rw [h] at h1; simp at h1; omega

omit hc in
/-- The block of a symbol with no object definition or declaration is a
function's: declared as one, defined by a unit at most once. -/
theorem fn_cases {s : Sym} (hs : s ∈ L.syms) (ho : ∀ u g, L.objDefs s ≠ [(u, g)]) (hd : (L.objDecls s).head? = none) :
    L.funDecls s ≠ [] ∧ (L.funDefs s = [] ∨ ∃ u f body, L.funDefs s = [(u, f, body)]) ∧ L.objDefs s = [] := by
  have hod := objDefs_nil hwf hs ho
  refine ⟨?_, ?_, hod⟩
  · rcases decls_of_mem hs with h | h
    · exact absurd (List.head?_eq_none_iff.1 hd) h
    · exact h
  · have h1 := hwf.oneDef s hs
    rw [hod] at h1
    match h : L.funDefs s with
    | [] => exact .inl rfl
    | [(u, f, body)] => exact .inr ⟨u, f, body, rfl⟩
    | _ :: _ :: _ => rw [h] at h1; simp at h1

/-- **An object no unit defines fits the startup** (`StartupClass`'s
first clause, for its first declaration `d`). -/
theorem env_fits {s : Sym} {d : Nat × GlobalVar} (hs : s ∈ L.syms) (ho : ∀ u g, L.objDefs s ≠ [(u, g)])
    (hd : (L.objDecls s).head? = some d) : s.unit = none ∧ d ∈ L.objDecls s ∧ L.objDefs s = [] ∧
      ∃ n, objSize L.target (L.comps d.1) (L.enums d.1) d.2.type.ty = some n ∧ 0 < n ∧ n ≤ startStride ∧
        startStride % d.2.align = 0 ∧ (typedSize L.target (L.comps d.1) (L.enums d.1) d.2.type.ty).isSome ∧
        ∀ d' ∈ L.objDecls s, (∀ n', objSize L.target (L.comps d'.1) (L.enums d'.1) d'.2.type.ty = some n' → n' = n) ∧
          d'.2.align ∣ d.2.align := by
  have hod := objDefs_nil hwf hs ho
  have hmem : d ∈ L.objDecls s := List.mem_of_head? hd
  obtain ⟨hu, d₀, hd₀, hfit⟩ := hc.1 s hs (List.ne_nil_of_mem hmem) hod
  rw [hd, Option.mem_some_iff] at hd₀
  subst hd₀
  exact ⟨hu, hmem, hod, hfit⟩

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
    have hod := objDefs_nil hwf hs ho'
    cases hdh : (L.objDecls s).head? with
    | some d =>
      obtain ⟨-, hmem, -, n, hn, hpos, -, -, hty, hall⟩ := env_fits hwf hc hs ho' hdh
      have hb : symBlock L b s = envBlock L s d s.unit.isNone (if s.unit.isNone then some (gridAddr b) else none) := by
        simp only [symBlock, hod, hdh]
      rw [hb]
      refine .objEnv hmem hod (fun d' hd' n' hn' => ?_) rfl (fun d' hd' => (hall d' hd').2) rfl rfl
        (by simp [envBlock, hn, hpos]) ⟨d, hmem, rfl, hty⟩
      simp [envBlock, hn, (hall d' hd').1 n' hn']
    | none =>
      obtain ⟨hfd, hdefs, -⟩ := fn_cases hwf hs ho' hdh
      have hb : symBlock L b s = fnBlock L s s.unit.isNone (if s.unit.isNone then some (gridAddr b) else none) := by
        simp only [symBlock, hod, hdh]
      rw [hb]
      rcases hdefs with hdefs | ⟨u, f, body, hdefs⟩
      · exact .fnEnv hfd hdefs (by simp [fnBlock, hdefs]) (by simp [fnBlock, hdefs]) rfl rfl rfl
      · exact .fnUnit hdefs (by simp [fnBlock, hdefs]) (by simp [fnBlock, hdefs]) rfl rfl rfl

/-- **A symbol's startup block fits the layout's stride.** -/
theorem symBlock_bound {b : Nat} {s : Sym} (hs : s ∈ L.syms) :
    (symBlock L b s).size ≤ startStride ∧ startStride % (symBlock L b s).align = 0 := by
  by_cases ho : ∃ u g, L.objDefs s = [(u, g)]
  · obtain ⟨u, g, hd⟩ := ho
    have hmem : (u, g) ∈ L.objDefs s := by rw [hd]; simp
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (hwf.defTypes s hs _ hmem)
    have hb : symBlock L b s = objBlock L u g s.unit.isNone (if s.unit.isNone then some (gridAddr b) else none) := by
      simp only [symBlock, hd]
    rw [hb]
    have := hc.2.2.1 s hs _ hmem n hn
    simp only [objBlock, hn, Option.getD_some]
    exact this
  · have ho' : ∀ u g, L.objDefs s ≠ [(u, g)] := fun u g h => ho ⟨u, g, h⟩
    have hod := objDefs_nil hwf hs ho'
    cases hdh : (L.objDecls s).head? with
    | some d =>
      have hf := env_fits hwf hc hs ho' hdh
      have hb : symBlock L b s = envBlock L s d s.unit.isNone (if s.unit.isNone then some (gridAddr b) else none) := by
        simp only [symBlock, hod, hdh]
      rw [hb]
      obtain ⟨-, -, -, n, hn, -, hle, hal, -⟩ := hf
      simp only [envBlock, hn, Option.getD_some]
      exact ⟨hle, hal⟩
    | none =>
      have hb : symBlock L b s = fnBlock L s s.unit.isNone (if s.unit.isNone then some (gridAddr b) else none) := by
        simp only [symBlock, hod, hdh]
      rw [hb]
      simp [fnBlock, startStride]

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
  unfold symBlock; split
  · rfl
  · split <;> rfl

theorem symBlock_exposed (L : Linked) (b : Nat) (s : Sym) : (symBlock L b s).exposed = s.unit.isNone := by
  unfold symBlock; split
  · rfl
  · split <;> rfl

theorem symBlock_addr (L : Linked) (b : Nat) (s : Sym) :
    (symBlock L b s).addr = if s.unit.isNone then some (gridAddr b) else none := by
  unfold symBlock; split
  · rfl
  · split <;> rfl

theorem symBlock_alive (L : Linked) (b : Nat) (s : Sym) :
    (symBlock L b s).alive = true ∧ (symBlock L b s).born = 0 ∧ (symBlock L b s).died = none ∧
      (symBlock L b s).regLike = false ∧ (symBlock L b s).eff = (fun _ => none) := by
  unfold symBlock; split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- An environment-owned startup object of a symbol holds zero bytes. -/
theorem symBlock_owner_env {L : Linked} {b : Nat} {s : Sym} (h : (symBlock L b s).owner = .env)
    (ho : (symBlock L b s).isObject = true) (i : Nat) : (symBlock L b s).contents i = .int 0 := by
  by_cases hd : ∃ u g, L.objDefs s = [(u, g)]
  · obtain ⟨u, g, hd⟩ := hd
    simp [symBlock, hd, objBlock] at h
  · have hd' : ∀ u g, L.objDefs s ≠ [(u, g)] := fun u g e => hd ⟨u, g, e⟩
    have he : symBlock L b s = match (L.objDecls s).head? with
        | some d => envBlock L s d s.unit.isNone (if s.unit.isNone then some (gridAddr b) else none)
        | none => fnBlock L s s.unit.isNone (if s.unit.isNone then some (gridAddr b) else none) := by
      unfold symBlock; split
      · rename_i u g e; exact absurd e (hd' u g)
      · rfl
    rw [he] at h ho ⊢
    cases hh : (L.objDecls s).head? with
    | some d => rfl
    | none => rw [hh] at ho; simp [fnBlock, Block.isObject] at ho

/-- An environment-owned startup block of a symbol is a function's
which no unit defines, or an object's no unit defines, with a first
declaration. -/
theorem symBlock_owner_env' {L : Linked} {b : Nat} {s : Sym} (h : (symBlock L b s).owner = .env) :
    (¬ ∃ u g, L.objDefs s = [(u, g)]) ∧ (L.funDefs s = [] ∨ ∃ d, (L.objDecls s).head? = some d) := by
  unfold symBlock at h
  split at h
  · simp [objBlock] at h
  · rename_i hno
    refine ⟨fun ⟨u, g, hd⟩ => hno u g hd, ?_⟩
    split at h
    · rename_i d hd; exact .inr ⟨d, hd⟩
    · left
      simp only [fnBlock] at h
      cases hf : L.funDefs s with
      | nil => rfl
      | cons _ _ => simp [hf] at h

section
variable {L : Linked} (hwf : L.WF) (hc : StartupClass L)
include hwf hc

/-- Every pointer fragment in the startup block of a symbol with external
linkage is of a pointer, at offset 0 and with no subobject
(`PtrSub.whole`), to the block of a symbol with external linkage that no
unit declares as an object (a function). -/
theorem fnFrag_ext {b : Nat} {s : Sym} (hs : L.syms[b]? = some s) (hsu : s.unit = none) {i : Nat} {p : Ptr} {k : Nat}
    (he : (symBlock L b s).contents i = .frag p k) : ∃ b' s', p = .blk b' 0 .whole ∧ L.syms[b']? = some s' ∧
      s'.unit = none ∧ L.objDecls s' = [] := by
  unfold symBlock at he
  split at he
  · rename_i u g hd
    simp only [objBlock] at he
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
  · split at he
    · simp [envBlock] at he
    · simp [fnBlock] at he

/-- **The blocks the environment reaches at startup** are those of the
symbols with external linkage. -/
theorem exportReach_ext {b : Nat} (h : ExportReach L (startMem L) b) : ∃ s, L.syms[b]? = some s ∧ s.unit = none := by
  induction h with
  | sym hs hu _ => exact ⟨_, hs, hu⟩
  | env hb ho =>
    rcases startMem_cases hb with ⟨s, hs, rfl⟩ | ⟨x, -, -, rfl⟩
    · refine ⟨s, hs, ?_⟩
      have hsm : s ∈ L.syms := List.mem_of_getElem? hs
      cases hsu : s.unit with
      | none => rfl
      | some u =>
        exfalso
        obtain ⟨hno, hf | ⟨d, hd⟩⟩ := symBlock_owner_env' ho
        · have hloc := hwf.localDef s hsm (by simp [hsu])
          rw [hf, List.length_nil, Nat.add_zero] at hloc
          obtain ⟨⟨u', g⟩, hd⟩ := List.length_eq_one_iff.1 hloc
          exact hno ⟨u', g, hd⟩
        · have := (env_fits hwf hc hsm (fun u g h => hno ⟨u, g, h⟩) hd).1
          rw [hsu] at this; cases this
    · cases ho
  | @word b b' blk' i _ hb' hsz hw ih =>
    obtain ⟨s', hs', hsu'⟩ := ih
    obtain ⟨p, hp, hpb⟩ := hw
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
    obtain ⟨b'', s'', rfl, hs'', hu'', -⟩ := fnFrag_ext hwf hc hs' hsu' h0
    rcases hpb with ⟨o, sb, he⟩ | ⟨_, _, _, _, he, -⟩
    · cases he; exact ⟨s'', hs'', hu''⟩
    · cases he

/-- The blocks the environment reaches at startup, in a link that lists
no loader data object (`hlo`), are exactly those of the symbols with
external linkage. -/
theorem exportReach_iff {b : Nat} (hlo : L.loaderObjs = [] := by rfl) :
    ExportReach L (startMem L) b ↔ ∃ s, L.syms[b]? = some s ∧ s.unit = none :=
  ⟨exportReach_ext hwf hc, fun ⟨_, hs, hu⟩ => .sym hs hu (Linked.loaderDataOf_nil hlo _)⟩

/-- **`startMem L`'s blocks are on the grid**: fewer than `2 ^ 26`, each
of at most `startStride` bytes with an alignment dividing it, and a
revealed one at its `gridAddr`. -/
theorem startMem_grid : ∀ b blk, (startMem L).blocks b = some blk → b < 2 ^ 26 ∧ blk.size ≤ startStride ∧
    startStride % blk.align = 0 ∧ ∀ a, blk.addr = some a → a = gridAddr b := by
  have hlen := hc.2.2.2.2
  intro (b : Nat) blk hb
  rcases startMem_cases hb with ⟨s, hs, rfl⟩ | ⟨x, hb', hx, rfl⟩
  · have hlt := (List.getElem?_eq_some_iff.1 hs).1
    have hsm : s ∈ L.syms := List.mem_of_getElem? hs
    refine ⟨show b < 67108864 by omega, (symBlock_bound hwf hc hsm).1, (symBlock_bound hwf hc hsm).2, fun a ha => ?_⟩
    · rw [symBlock_addr] at ha; split at ha <;> simp_all
  · have hlt := (List.getElem?_eq_some_iff.1 hx).1
    have hmem := List.mem_of_getElem? hx
    exact ⟨show b < 67108864 by omega, (hc.2.2.2.1 x hmem).1, (hc.2.2.2.1 x hmem).2, fun a ha => by cases ha⟩

/-- **`startMem L` is a startup memory of `L`**, when `L` lists no loader
data objects (`hlo`; `InitMem.loaderData`, `InitMem.loaderOn`). -/
theorem startMem_init (hlo : L.loaderObjs = [] := by rfl) : InitMem L (startMem L) := by
  have hlen := hc.2.2.2.2
  refine ⟨Nat.le_refl _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl,
    ⟨_, consistent_stride _ ?_ rfl⟩, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, rfl, by rw [hlo]; rfl, ?_, ?_⟩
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
    · exact fun i _ => .inl ⟨0, symBlock_owner_env ho hob i⟩
    · cases ho
  · intro b blk hb
    rw [exportReach_iff hwf hc hlo]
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
  · exact startMem_grid hwf hc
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
    · unfold symBlock; split
      · rfl
      · split <;> rfl
    · rfl
  · intro b blk hb ho i
    rcases startMem_cases hb with ⟨s, -, rfl⟩ | ⟨x, -, -, rfl⟩
    · simp only [symBlock] at ho ⊢
      split at ho <;> (try split at ho) <;> simp_all [objBlock, envBlock, fnBlock, Block.isObject, AByte.Whole]
    · simp [strBlk, Block.isObject] at ho
  · intro b blk hb
    first
      | rfl
      | rcases startMem_cases hb with ⟨s, -, rfl⟩ | ⟨x, -, -, rfl⟩
        · unfold symBlock; split
          · rfl
          · split <;> rfl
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

/-- A byte that is no pointer fragment, or a fragment of a pointer, at
offset 0 and with no subobject (`PtrSub.whole`), to the block of a symbol
with external linkage that no unit declares as an object (`StartupClass`'s
second clause, `fnFrag_sound`). -/
def fnFrag (S : Linked) : AByte → Bool
  | .frag (.blk b off sub) _ => decide (off = 0) && decide (sub = .whole) && match S.syms[b]? with
    | some s => s.unit.isNone && (S.objDecls s).isEmpty
    | none => false
  | .frag _ _ => false
  | _ => true

theorem fnFrag_sound {S : Linked} {x : AByte} (h : fnFrag S x = true) {p : Ptr} {i : Nat} (hx : x = .frag p i) :
    ∃ b s', p = .blk b 0 .whole ∧ S.syms[b]? = some s' ∧ s'.unit = none ∧ S.objDecls s' = [] := by
  subst hx
  cases p with
  | blk b off sub =>
    simp only [fnFrag, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    cases hs : S.syms[b]? with
    | none => rw [hs] at h; cases h
    | some s =>
      rw [hs] at h
      simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
      exact ⟨b, s, rfl, hs, h.1, h.2⟩
  | addr _ => simp [fnFrag] at h
  | amb _ _ _ _ => simp [fnFrag] at h

/-- **An object no unit defines fits the startup**, computed
(`envCheck_sound`): `StartupClass`'s first clause for the symbol `s`. -/
def envCheck (S : Linked) (s : Sym) : Bool :=
  s.unit.isNone && match (S.objDecls s).head? with
  | some d => match objSize S.target (S.comps d.1) (S.enums d.1) d.2.type.ty with
    | some n => decide (0 < n) && decide (n ≤ startStride) && startStride % d.2.align == 0 &&
        (typedSize S.target (S.comps d.1) (S.enums d.1) d.2.type.ty).isSome &&
        (S.objDecls s).all fun d' =>
          (match objSize S.target (S.comps d'.1) (S.enums d'.1) d'.2.type.ty with
            | some n' => n' == n
            | none => true) && d.2.align % d'.2.align == 0
    | none => false
  | none => false

theorem envCheck_sound {S : Linked} {s : Sym} (h : envCheck S s = true) : s.unit = none ∧
    ∃ d ∈ (S.objDecls s).head?, ∃ n, objSize S.target (S.comps d.1) (S.enums d.1) d.2.type.ty = some n ∧ 0 < n ∧
      n ≤ startStride ∧ startStride % d.2.align = 0 ∧ (typedSize S.target (S.comps d.1) (S.enums d.1) d.2.type.ty).isSome ∧
      ∀ d' ∈ S.objDecls s, (∀ n', objSize S.target (S.comps d'.1) (S.enums d'.1) d'.2.type.ty = some n' → n' = n) ∧
        d'.2.align ∣ d.2.align := by
  unfold envCheck at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hu, h⟩ := h
  refine ⟨Option.isNone_iff_eq_none.1 hu, ?_⟩
  split at h
  · rename_i d hd
    split at h
    · rename_i n hn
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨h0, hle⟩, hal⟩, hty⟩, hall⟩ := h
      refine ⟨d, hd, n, hn, h0, hle, hal, hty, fun d' hd' => ⟨fun n' hn' => ?_, ?_⟩⟩
      · have := (hall d' hd').1
        rw [hn'] at this
        simpa using this
      · exact Nat.dvd_of_mod_eq_zero (hall d' hd').2
    · cases h
  · cases h

/-- **`StartupClass`, computed** (`startupClass_of_check`), for rows to
decide. The sizes are checked before the initialisers are expanded, so
an object over `startStride` is refused without building its bytes. -/
def startupCheck (S : Linked) : Bool :=
  S.syms.all (fun s => (S.objDecls s).isEmpty || !(S.objDefs s).isEmpty || envCheck S s) &&
  S.syms.all (fun s => (S.objDefs s).all fun d =>
    match objSize S.target (S.comps d.1) (S.enums d.1) d.2.type.ty with
    | some n => decide (n ≤ startStride) && startStride % d.2.align == 0
    | none => true) &&
  S.syms.all (fun s => s.unit.isSome || (S.objDefs s).all fun d =>
    match objSize S.target (S.comps d.1) (S.enums d.1) d.2.type.ty with
    | some n => match initBytes S d.1 d.2 n with
      | some bs => bs.all (fnFrag S)
      | none => true
    | none => true) &&
  S.strs.all (fun x => decide (x.2.units.size * unitSize S.target x.2.elem ≤ startStride) &&
    startStride % (S.target.intLayout x.2.elem).align == 0) &&
  decide (S.syms.length + S.strs.length < 2 ^ 26)

theorem startupClass_of_check {S : Linked} (h : startupCheck S = true) : StartupClass S := by
  simp only [startupCheck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h3⟩, h2⟩, h4⟩, h5⟩ := h
  refine ⟨fun s hs hne hnd => ?_, fun s hs hu d hd n bs hn hbs x hx p i hxe => ?_, fun s hs d hd n hn => ?_,
    fun x hx => ?_, h5⟩
  · rcases h1 s hs with (h | h) | h
    · exact absurd (List.isEmpty_iff.1 h) hne
    · simp [hnd] at h
    · exact envCheck_sound h
  · rcases h2 s hs with h | h
    · simp [hu] at h
    · have := h d hd
      simp only [hn, hbs] at this
      exact fnFrag_sound (List.all_eq_true.1 this x hx) hxe
  · have := h3 s hs d hd
    rw [hn] at this
    simpa using this
  · simpa using h4 x hx

end TrackerTheorems.Top
