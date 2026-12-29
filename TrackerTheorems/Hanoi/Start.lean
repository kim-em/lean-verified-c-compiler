/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Hanoi.Spec
import TrackerTheorems.Hanoi.Model
import TrackerTheorems.Logic.MemOK
import TrackerTheorems.Logic.InitStatic

/-!
# hanoi: its statics in the startup memory

The linked unit's symbols are `moves` and `check` (blocks 0 and 1, the
unit's two `static unsigned long long` objects), `putchar`, `hanoi`,
`print_ull` and `main` (blocks 2 to 5), and it has no string literals.
In a startup memory (`C.InitMem`) each static's block is the unit's
private 8-byte object holding zero (a tentative definition, C17 6.9.2p2,
initialised as with `= 0`, 6.7.9p10): `StaticBlk`, `init_static`. The
environment reaches neither (`exportReach_ge`), so neither is shared or
exposed (`static_private`), and its operations keep both
(`Logic.envOps_keep`). A startup memory is one the proofs start from
(`memOK_start`), also with the image's placement facts recorded.
-/

namespace TrackerTheorems.Hanoi

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The declaration of a static of the unit. -/
def staticDef (name : String) : GlobalVar := (program.globals.toList.find? (·.name == name)).get!

section
variable (o : Compile.Opts)

theorem linked_syms :
    (linked o).syms = [⟨some 0, "moves"⟩, ⟨some 0, "check"⟩, ⟨none, "putchar"⟩, ⟨some 0, "hanoi"⟩,
      ⟨some 0, "print_ull"⟩, ⟨none, "main"⟩] := by rfl

theorem linked_strs : (linked o).strs = [] := by rfl

theorem objDefs_moves : (linked o).objDefs ⟨some 0, "moves"⟩ = [(0, staticDef "moves")] := by rfl

theorem objDefs_check : (linked o).objDefs ⟨some 0, "check"⟩ = [(0, staticDef "check")] := by rfl

theorem objSize_static {es : Array LeanCFrontend.Ast.EnumInfo} (name : String) (h : name = "moves" ∨ name = "check") :
    objSize (linked o).target ((linked o).comps 0) es (staticDef name).type.ty = some 8 := by
  rcases h with rfl | rfl <;> rfl

theorem initBytes_static (name : String) (h : name = "moves" ∨ name = "check") :
    initBytes (linked o) 0 (staticDef name) 8 = some (List.replicate 8 (.int 0)) := by
  rcases h with rfl | rfl <;> rfl

theorem staticDef_align (name : String) (h : name = "moves" ∨ name = "check") : (staticDef name).align = 8 := by
  rcases h with rfl | rfl <;> rfl


end

/-- **A static's startup block**: the unit's live 8-byte object, aligned
to 8, holding zero, with no volatile bytes. -/
structure StaticBlk (blk : Block) : Prop where
  size : blk.size = 8
  align : blk.align = 8
  kind : blk.kind = .object true
  owner : blk.owner = .unit
  zero : ∀ i, blk.contents i = if i < 8 then .int 0 else .undef
  vol : VerifiedCC.Logic.blockVolFree blk = true
  alive : blk.alive = true
  died : blk.died = none
  cf : blockConstFree blk = true

section
variable {o : Compile.Opts} {m : Mem}

theorem syms_static {b : Nat} {s : Sym} (hs : (linked o).syms[b]? = some s) (hb : b < 2) :
    s = ⟨some 0, if b = 0 then "moves" else "check"⟩ := by
  rw [linked_syms] at hs
  match b, hb with
  | 0, _ => simpa using hs.symm
  | 1, _ => simpa using hs.symm

/-- **The statics at startup**: blocks 0 (`moves`) and 1 (`check`). -/
theorem init_static (hm : InitMem (linked o) m) {b : Nat} (hb : b < 2) :
    ∃ blk, m.blocks b = some blk ∧ StaticBlk blk := by
  have hs : (linked o).syms[b]? = some ⟨some 0, if b = 0 then "moves" else "check"⟩ := by
    rw [linked_syms]
    match b, hb with
    | 0, _ => rfl
    | 1, _ => rfl
  have hn : (if b = 0 then "moves" else "check") = "moves" ∨ (if b = 0 then "moves" else "check") = "check" := by
    split <;> simp
  have hd : (linked o).objDefs ⟨some 0, if b = 0 then "moves" else "check"⟩ =
      [(0, staticDef (if b = 0 then "moves" else "check"))] := by
    split
    · exact objDefs_moves o
    · exact objDefs_check o
  have hf0 : (linked o).funDefs ⟨some 0, if b = 0 then "moves" else "check"⟩ = [] := by split <;> rfl
  have hfd : (linked o).funDecls ⟨some 0, if b = 0 then "moves" else "check"⟩ = [] := by split <;> rfl
  obtain ⟨blk, hblk, hi, hal, -, hdied⟩ := hm.blocks b _ hs
  refine ⟨blk, hblk, ?_⟩
  cases hi with
  | fnUnit hf => rw [hf0] at hf; cases hf
  | fnEnv hf => exact absurd hfd hf
  | objUnit hd' hsz hbs hsz' hal' hk ho hc hty =>
    rw [hd] at hd'; cases hd'
    rw [objSize_static o _ hn] at hsz; cases hsz
    rw [initBytes_static o _ hn] at hbs; cases hbs
    have hcf : blockConstFree blk = true := by unfold blockConstFree; rw [hty]; split <;> rfl
    have hvf : VerifiedCC.Logic.blockVolFree blk = true := by
      unfold VerifiedCC.Logic.blockVolFree; rw [hty]; split <;> rfl
    refine ⟨hsz', by rw [hal', staticDef_align _ hn], hk, ho, ?_, hvf, hal, hdied, hcf⟩
    intro i
    rw [hc i]
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> simp [*]
  | objEnv _ hd' => rw [hd] at hd'; cases hd'

theorem objDecls_fn {b : Nat} {s : Sym} (hs : (linked o).syms[b]? = some s) (h2 : 2 ≤ b) :
    (linked o).objDecls s = [] := by
  rw [linked_syms] at hs
  match b, h2 with
  | 2, _ => cases hs; rfl
  | 3, _ => cases hs; rfl
  | 4, _ => cases hs; rfl
  | 5, _ => cases hs; rfl
  | _ + 6, _ => simp at hs

/-- **Every block at startup** is a static's, a function's, or the
environment's own static storage. -/
theorem init_block (hm : InitMem (linked o) m) {b : Nat} {blk : Block} (hb : m.blocks b = some blk) :
    (b < 2 ∧ StaticBlk blk) ∨ (2 ≤ b ∧ b < 6 ∧ blk.size = 1 ∧ blk.died = none ∧ blk.isObject = false) ∨
      (6 ≤ b ∧ EnvStatic blk) := by
  have hlt : b < m.next := Nat.lt_of_not_le fun h => by rw [hm.noOther b h] at hb; cases hb
  by_cases h2 : b < 2
  · obtain ⟨blk', hb', hs⟩ := init_static hm h2
    rw [hb] at hb'; cases hb'
    exact .inl ⟨h2, hs⟩
  by_cases h6 : b < 6
  · have hs : ∃ s, (linked o).syms[b]? = some s := by
      rw [linked_syms]; exact ⟨_, List.getElem?_eq_getElem (by simpa using h6)⟩
    obtain ⟨s, hs⟩ := hs
    have hod := objDecls_fn hs (by omega)
    obtain ⟨blk', hb', hi, -, -, hd⟩ := hm.blocks b s hs
    rw [hb] at hb'; cases hb'
    refine .inr (.inl ⟨by omega, h6, ?_⟩)
    cases hi with
    | fnUnit _ hk _ hsz => exact ⟨hsz, hd, by simp [Block.isObject, hk]⟩
    | fnEnv _ _ hk _ hsz => exact ⟨hsz, hd, by simp [Block.isObject, hk]⟩
    | objUnit hd' => unfold Linked.objDefs at hd'; rw [hod] at hd'; cases hd'
    | objEnv hd' => rw [hod] at hd'; cases hd'
  · obtain ⟨blk', hb', he⟩ := hm.envStatic b (by rw [linked_syms, linked_strs]; simpa using h6) hlt
    rw [hb] at hb'; cases hb'
    exact .inr (.inr ⟨by omega, he⟩)

/-- A pointer stored whole in a block of the environment's own storage
at startup names a block the environment can name (`EnvBytes`). -/
theorem envStatic_word (hm : InitMem (linked o) m) {b : Nat} {blk : Block} (hb : m.blocks b = some blk)
    (hst : EnvStatic blk) {i : Nat} {p : Ptr} (hi : i + 8 ≤ blk.size) (hp : Mem.wholePtr (Mem.getBytes blk i 8) = some p)
    {b₀ : BlockId} (hpb : PtrBlock p b₀) :
    ∃ tb, m.blocks b₀ = some tb ∧ ((∃ s, (linked o).syms[b₀]? = some s ∧ s.unit = none) ∨ tb.owner = .env) := by
  obtain ⟨hobj, hown, -⟩ := hst
  have hbytes := hm.envBytes b blk hb hown hobj
  have hg : Mem.getBytes blk i 8 = (List.range 8).map (fun k => (.frag p k : AByte)) := by
    unfold Mem.wholePtr at hp
    split at hp
    · split at hp
      · next e => cases hp; exact e
      · cases hp
    · cases hp
  have h0 : blk.contents i = .frag p 0 := by
    have := congrArg (·[0]?) hg
    simpa [Mem.getBytes] using this
  rcases hbytes i (by omega) with ⟨v, hv⟩ | ⟨j, b', off, tb, hj, hij, hj8, hg', htb, hown', -⟩
  · rw [hv] at h0; cases h0
  · have hc : blk.contents i = .frag (.blk b' off .whole) (i - j) := by
      have := congrArg (·[i - j]?) hg'
      simp only [Mem.getBytes, List.getElem?_map, List.getElem?_range (show i - j < 8 by omega)] at this
      simpa [show j + (i - j) = i by omega] using this
    rw [hc] at h0; injection h0 with h0; subst h0
    rcases hpb with ⟨o', _, ho⟩ | ⟨_, _, _, _, ho, _⟩ <;> cases ho
    exact ⟨tb, htb, hown'⟩

/-- A fragment byte of a block of the environment's own storage at
startup is part of a pointer stored whole to a block the environment can
name (`EnvBytes`). -/
theorem envStatic_frag (hm : InitMem (linked o) m) {b : Nat} {blk : Block} (hb : m.blocks b = some blk)
    (hst : EnvStatic blk) {i : Nat} {p : Ptr} {k : Nat} (hi : i < blk.size) (hc : blk.contents i = .frag p k)
    {b₀ : BlockId} (hpb : PtrBlock p b₀) :
    ∃ tb, m.blocks b₀ = some tb ∧ ((∃ s, (linked o).syms[b₀]? = some s ∧ s.unit = none) ∨ tb.owner = .env) := by
  obtain ⟨hobj, hown, -⟩ := hst
  rcases hm.envBytes b blk hb hown hobj i hi with ⟨v, hv⟩ | ⟨j, b', off, tb, hj, hij, hj8, hg', htb, hown', -⟩
  · rw [hv] at hc; cases hc
  · have hc' : blk.contents i = .frag (.blk b' off .whole) (i - j) := by
      have := congrArg (·[i - j]?) hg'
      simp only [Mem.getBytes, List.getElem?_map, List.getElem?_range (show i - j < 8 by omega)] at this
      simpa [show j + (i - j) = i by omega] using this
    rw [hc'] at hc; injection hc with hc; subst hc
    rcases hpb with ⟨o', _, ho⟩ | ⟨_, _, _, _, ho, _⟩ <;> cases ho
    exact ⟨tb, htb, hown'⟩

/-- **The environment reaches neither static** (`moves`, `check`) at startup. -/
theorem exportReach_ge (hm : InitMem (linked o) m) {b : Nat} (h : ExportReach (linked o) m b) : 2 ≤ b := by
  have named : ∀ {b₀ : Nat} {tb : Block}, m.blocks b₀ = some tb →
      ((∃ s, (linked o).syms[b₀]? = some s ∧ s.unit = none) ∨ tb.owner = .env) → 2 ≤ b₀ := by
    intro b₀ tb htb hn
    refine Nat.le_of_not_lt fun h2 => ?_
    rcases hn with ⟨s, hs, hu⟩ | ho
    · rw [syms_static hs h2] at hu; cases hu
    · obtain ⟨tb', htb', hst⟩ := init_static hm h2
      rw [htb] at htb'; cases htb'
      rw [hst.owner] at ho; cases ho
  induction h with
  | sym hs hu _ => exact named (hm.blocks _ _ hs).choose_spec.1 (.inl ⟨_, hs, hu⟩)
  | env hb ho => exact named hb (.inr ho)
  | @word b b' blk' i _ hb' hi hw ih =>
    obtain ⟨p, hp, hpb⟩ := hw
    rcases init_block hm hb' with ⟨h2, -⟩ | ⟨-, -, hsz, -⟩ | ⟨-, hst⟩
    · omega
    · omega
    · obtain ⟨tb, htb, hn⟩ := envStatic_word hm hb' hst hi hp (ptrBlock_of_norm hpb)
      exact named htb hn

/-- **A static is private at startup**: not shared, so not exposed. -/
theorem static_private (hm : InitMem (linked o) m) {b : Nat} {blk : Block} (hb : m.blocks b = some blk) (h2 : b < 2) :
    blk.shared = false ∧ blk.exposed = false := by
  have hs : blk.shared = false := by
    cases e : blk.shared
    · rfl
    · have := exportReach_ge hm ((hm.sharedIff b blk hb).1 e); omega
  exact ⟨hs, by rw [hm.exposedShared b blk hb, hs]⟩

theorem init_died (hm : InitMem (linked o) m) {b : Nat} {blk : Block} (hb : m.blocks b = some blk) :
    blk.died = none := by
  rcases init_block hm hb with ⟨-, h⟩ | ⟨-, -, -, h, -⟩ | ⟨-, h⟩
  · exact h.died
  · exact h
  · exact h.2.2.2.2.1

/-- **A startup memory is one the proofs start from**, with recorded
comparisons `cs` that name only the startup blocks of the units' symbols
and leave a placement (the image's placement facts, `Main.pin`). -/
theorem memOK_start (hm : InitMem (linked o) m) {cs : List PlaceCon} (hcs : ∀ c ∈ cs, PtrBelow 6 c.p ∧ PtrBelow 6 c.q)
    (hca : ConsNoAmb cs)
    (hpl : ∃ pl, Consistent { m with constraints := cs } pl) : MemOK { m with constraints := cs } := by
  have h6 : 6 ≤ m.next := by have := hm.next; rw [linked_syms, linked_strs] at this; simpa using this
  refine ⟨⟨hm.noOther, fun b blk hb _ => init_died hm hb, hpl⟩,
    fun b blk d hb hd => (by rw [init_died hm hb] at hd; cases hd),
    fun c hc => ⟨(hcs c hc).1.mono h6, (hcs c hc).2.mono h6⟩,
    fun b blk hb he => (by rw [← hm.exposedShared b blk hb]; exact he), ?_, ?_, VerifiedCC.Logic.initMem_ambFresh hm hca,
    VerifiedCC.Logic.initMem_ambAdj hm hca, VerifiedCC.Logic.initMem_noEmptyExposed hm (by rfl) cs⟩
  · intro b blk i p hb hsh hi hp b₀ hpb
    rcases init_block hm hb with ⟨h2, -⟩ | ⟨-, -, hsz, -⟩ | ⟨-, hst⟩
    · rw [(static_private hm hb h2).1] at hsh; cases hsh
    · omega
    · obtain ⟨tb, htb, hn⟩ := envStatic_word hm hb hst hi hp hpb
      refine ⟨tb, htb, (hm.sharedIff _ tb htb).2 ?_⟩
      rcases hn with ⟨s, hs, hu⟩ | ho
      · exact .sym hs hu (Linked.loaderDataOf_nil rfl _)
      · exact .env htb ho
  · intro b blk i p k hb hobj hsh hi hc b₀ hpb
    rcases init_block hm hb with ⟨h2, -⟩ | ⟨-, -, -, -, hfn⟩ | ⟨-, hst⟩
    · rw [(static_private hm hb h2).1] at hsh; cases hsh
    · rw [hfn] at hobj; cases hobj
    · obtain ⟨tb, htb, hn⟩ := envStatic_frag hm hb hst hi hc hpb
      have hts : tb.shared = true := (hm.sharedIff _ tb htb).2 (by
        rcases hn with ⟨s, hs, hu⟩ | ho
        · exact .sym hs hu (Linked.loaderDataOf_nil rfl _)
        · exact .env htb ho)
      exact ⟨tb, htb, hts, by rw [hm.revealed _ tb htb]; exact hts⟩

end

end TrackerTheorems.Hanoi
