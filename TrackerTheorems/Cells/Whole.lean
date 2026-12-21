/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.DeclType
import TrackerTheorems.Cells.MainSpec
import TrackerTheorems.Cells.SumSpec
import TrackerTheorems.Top.Startup
import TrackerTheorems.Says
import TrackerTheorems.Logic.Compat

/-!
# cells: the link and the memory at `main`'s entry

The facts of the linked unit (`linked o`) the proofs of the functions
assume (`SumLink`, `PlLink`, `MainLink`), computed: its symbols are
`pool` (block 0, the unit's private writable pool, `Start.lean`),
`putchar`, `sum_chain`, `print_long` and `main` (blocks 1 to 4), it has
no string literals, and `main` is its only definition with no
parameters, the only one the environment can call in with none
(`funDefIn_main`). The source link is well formed (`linked_wf`), and
its startup is defined (`startupOK`: `pool`'s initialiser, it has none,
holds no address and no scalar). A startup memory is one the proofs
start from (`memOK_start`, by the generic `Logic.memOK_initMem`), and
the environment's operations before the call in, which make no reads of
modeled memory (`Libc.NoReads`, with the other `EnvOps` and
block-ownership premises), leave `main`'s precondition (`MainPre`,
`mainPre_start`): any binding of `putchar` one the calls agree with
(`ExtInv`; at the actual startup none is bound, which `MainPre` does not
expose), the blocks of `print_long`, `putchar` and `sum_chain` alive,
`pool`'s block of the shape `PoolBlock` asks, a live, private, writable
1024-byte object (the startup block is one, `init_pool`, and, not
shared, is kept, `Top.keep_after`), and the next block id past the
symbols'.
-/

namespace TrackerTheorems.Cells

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast

/-- `putchar`'s declaration (`<stdio.h>`). -/
def pcDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "putchar")).get!

section
variable (o : Compile.Opts)

theorem linked_units : (linked o).units = [program] := rfl

theorem objDecls_pool : (linked o).objDecls ⟨some 0, "pool"⟩ = [(0, staticDef "pool")] := by rfl
theorem objDecls_putchar : (linked o).objDecls ⟨none, "putchar"⟩ = [] := by rfl
theorem objDecls_sum : (linked o).objDecls ⟨some 0, "sum_chain"⟩ = [] := by rfl
theorem objDecls_pl : (linked o).objDecls ⟨some 0, "print_long"⟩ = [] := by rfl
theorem objDecls_main : (linked o).objDecls ⟨none, "main"⟩ = [] := by rfl

theorem objDefs_putchar : (linked o).objDefs ⟨none, "putchar"⟩ = [] := by rfl
theorem objDefs_sum : (linked o).objDefs ⟨some 0, "sum_chain"⟩ = [] := by rfl
theorem objDefs_pl : (linked o).objDefs ⟨some 0, "print_long"⟩ = [] := by rfl
theorem objDefs_main : (linked o).objDefs ⟨none, "main"⟩ = [] := by rfl

theorem funDecls_putchar : (linked o).funDecls ⟨none, "putchar"⟩ = [(0, pcDecl)] := by rfl
theorem funDecls_sum : (linked o).funDecls ⟨some 0, "sum_chain"⟩ = [(0, sumDecl)] := by rfl
theorem funDecls_pl : (linked o).funDecls ⟨some 0, "print_long"⟩ = [(0, plDecl)] := by rfl
theorem funDecls_main : (linked o).funDecls ⟨none, "main"⟩ = [(0, mainDecl)] := by rfl

theorem funDefs_pool : (linked o).funDefs ⟨some 0, "pool"⟩ = [] := by rfl
theorem funDefs_putchar : (linked o).funDefs ⟨none, "putchar"⟩ = [] := by rfl
theorem funDefs_sum : (linked o).funDefs ⟨some 0, "sum_chain"⟩ = [(0, sumDecl, sumBody)] := by rfl
theorem funDefs_pl : (linked o).funDefs ⟨some 0, "print_long"⟩ = [(0, plDecl, plBody)] := by rfl
theorem funDefs_main : (linked o).funDefs ⟨none, "main"⟩ = [(0, mainDecl, mainBody)] := by rfl

theorem pcDecl_type : pcDecl.type = pcFty := by rfl

theorem pcDecl_noreturn : pcDecl.noreturn = false := by rfl

theorem mainDecl_noreturn : ¬ (linked o).NoreturnFn mainDecl := by
  have h₁ : mainDecl.noreturn = false := by rfl
  have h₂ : (linked o).funDecls ⟨none, mainDecl.symbol⟩ = [(0, mainDecl)] := by rfl
  rintro (h | ⟨-, h⟩)
  · rw [h₁] at h; cases h
  · rw [h₂] at h; simp [h₁] at h

/-- Every block `Linked.resolve` gives for the unit is a symbol's: there
are no separate string-literal blocks (`Linked.strs = []`). Locals,
such as `main`'s `i`, have blocks through their activation, not through
`Linked.resolve`. -/
theorem resolve_lt {u : Nat} {s : String} {b : BlockId} (h : (linked o).resolve u s = some b) : b < 5 := by
  unfold Linked.resolve at h
  split at h
  · split at h
    · unfold Linked.blockOf at h
      split at h
      · cases h; rename_i hm
        have := List.idxOf_lt_length_of_mem hm
        rw [linked_syms] at this ⊢; simpa using this
      · cases h
    · unfold Linked.strBlock at h; rw [linked_strs] at h; simp at h
  · cases h

theorem resolve_pool : (linked o).resolve 0 "pool" = some 0 := by rfl

/-- `struct cell` (entry 10) and `union value` (entry 11), the two
composite types the program defines and uses, each match themselves
(C17 6.2.7p1); the table's other entries, such as the headers'
`struct _IO_FILE`, are not covered here. -/
theorem cells_match : ∀ a ∈ [10, 11], ∃ c, ((linked o).comps 0)[a]? = some c ∧
    CompMatch (selfRel [10, 11]) ((linked o).enumRel 0 0) c c := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · refine ⟨_, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, ?_⟩⟩
    exact ⟨rfl, by rfl⟩
  · refine ⟨_, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, ?_⟩⟩
    exact ⟨_, List.Perm.refl _, rfl, by rfl⟩

/-- A successful comparison `tyCompatIn` of types `t₁` and `t₂` of the
unit under the relation `selfRel [10, 11]`, which matches `struct cell`
(10) and `union value` (11) each to itself, gives `Linked.CompatTy`
(`Linked.compatTy_self`): `t₁` and `t₂` may differ, as `struct cell[]`
and `struct cell[64]` do (C17 6.7.6.2p6); a type also naming another
composite, such as `FILE`, is not covered here. -/
theorem compat_cells {t₁ t₂ : CType} (h : tyCompatIn (selfRel [10, 11]) ((linked o).enumRel 0 0) t₁ t₂ = true) :
    (linked o).CompatTy 0 0 t₁ t₂ :=
  Linked.compatTy_self [10, 11] (cells_match o) h

/-- **What the proof of `sum_chain` assumes of the link.** -/
theorem link_sum : SumLink (linked o) 0 2 where
  target := rfl
  defn := by rfl
  compat := compat_cells o rfl
  argCompat := compat_cells o rfl
  resolve := by rfl
  comps := rfl

/-- **What the proof of `print_long` assumes of the link**, in the
environment `Common.env A`. -/
theorem link_pl (A : Nat → Prop) : PlLink (linked o) (Common.env A) 0 3 1 where
  target := rfl
  defn := by rfl
  compat := Linked.compatTy_none rfl
  argCompat := Linked.compatTy_none rfl
  resolve := by rfl
  resolvePc := by rfl
  contract := by simp [Common.env]
  noret := by rw [funDecls_putchar]; simp [pcDecl_noreturn]
  pre := ⟨fun _ _ _ _ _ => by simp only [Common.env]; split <;> trivial⟩
  d₀ := by
    have h₀ : 0 < (linked o).units.length := by rw [linked_units]; decide
    have h₁ : (pcFty.ret :: pcFty.params).all (fun q => byValComplete ((linked o).comps 0) ((linked o).enums 0) q.ty) =
      true := by rfl
    refine ⟨(0, pcFty, false), ⟨h₀, rfl, h₁, ?_, ?_⟩, Linked.compatTy_none rfl, fun _ => ?_⟩
    · simp only [Common.env, Libc.putchar]; rintro h' t' ⟨⟩; exact ⟨rfl, rfl, rfl⟩
    · rw [funDecls_putchar]; simp only [List.mem_singleton, forall_eq, pcDecl_type]
      exact Linked.compatTy_none rfl
    · exact .cons (.inl (Linked.compatTy_none rfl)) .nil

/-- **What the proof of `main` assumes of the link**, in the
environment `Common.env A`. -/
theorem link_main (A : Nat → Prop) : MainLink (linked o) (Common.env A) 0 0 2 3 1 5 where
  sum := link_sum o
  pl := link_pl o A
  unit := rfl
  resolvePool := resolve_pool o
  globals := fun _ _ h => resolve_lt o h

/-- **The only definition with no parameters is `main`'s.** -/
theorem funDefIn_main {u : Nat} {f : String} {d : FunctionDecl} {body : FunctionBody}
    (h : (linked o).funDefIn u f = some (d, body)) (hp : body.params.toList = []) :
    u = 0 ∧ d = mainDecl ∧ body = mainBody := by
  have hall : program.functions.toList.all (fun x => match x.body with
      | some b => b.params.size != 0 || x.symbol == "main" | none => true) = true := by rfl
  unfold Linked.funDefIn at h
  rw [linked_units] at h
  cases u with
  | succ u => simp at h
  | zero =>
    simp only [List.getElem?_cons_zero] at h
    cases hx : program.functions.toList.find? (·.symbol == f) with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 h
      cases e
      have hmem := List.mem_of_find?_eq_some hx
      have hsym := List.find?_some hx
      have := List.all_eq_true.1 hall _ hmem
      rw [hb] at this
      have hsz : body.params.size = 0 := by rw [← Array.length_toList, hp]; rfl
      simp only [hsz, bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
      simp only [beq_iff_eq] at hsym
      rw [← hsym, this, find_main] at hx
      cases hx
      exact ⟨rfl, rfl, by rw [mainDecl_body] at hb; cases hb; rfl⟩

theorem mem_syms {s : Sym} (h : s ∈ (linked o).syms) :
    s = ⟨some 0, "pool"⟩ ∨ s = ⟨none, "putchar"⟩ ∨ s = ⟨some 0, "sum_chain"⟩ ∨ s = ⟨some 0, "print_long"⟩ ∨
      s = ⟨none, "main"⟩ := by
  rw [linked_syms] at h; simpa using h

/-- The objects' definitions: `pool`'s, with its declaration. -/
theorem objDefs_cases {s : Sym} (hs : s ∈ (linked o).syms) {d : Nat × GlobalVar} (hd : d ∈ (linked o).objDefs s) :
    s = ⟨some 0, "pool"⟩ ∧ d = (0, staticDef "pool") := by
  rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl
  · rw [objDefs_pool] at hd; simp at hd; exact ⟨rfl, hd⟩
  · rw [objDefs_putchar] at hd; cases hd
  · rw [objDefs_sum] at hd; cases hd
  · rw [objDefs_pl] at hd; cases hd
  · rw [objDefs_main] at hd; cases hd

/-- The objects' declarations: `pool`'s. -/
theorem objDecls_cases {s : Sym} (hs : s ∈ (linked o).syms) {d : Nat × GlobalVar} (hd : d ∈ (linked o).objDecls s) :
    s = ⟨some 0, "pool"⟩ ∧ d = (0, staticDef "pool") := by
  rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl
  · rw [objDecls_pool] at hd; simp at hd; exact ⟨rfl, hd⟩
  · rw [objDecls_putchar] at hd; cases hd
  · rw [objDecls_sum] at hd; cases hd
  · rw [objDecls_pl] at hd; cases hd
  · rw [objDecls_main] at hd; cases hd

/-- The startup is defined: `pool`'s initialiser (it has none, C17
6.7.9p10) holds no address (`noInitAddrs_addr`) and no scalar that is
not an integer constant (`staticScalars_pool`), whose evaluation is
defined (`not_staticExprUB_intConst`). -/
theorem startupOK (m : Mem) : StartupOK (linked o) m := by
  refine ⟨fun s hs d hd i hi sym off hm => ?_, fun s hs d hd i hi e he => ?_⟩
  · exact absurd hm (noInitAddrs_addr (noInitAddrs_linked o) hs hd hi)
  · obtain ⟨rfl, rfl⟩ := objDefs_cases o hs hd
    exact not_staticExprUB_intConst (List.all_eq_true.1 (staticScalars_pool hi) e he)

/-- **The unit links** (`C.Linked.WF`): it defines `pool`, `sum_chain`,
`print_long` and `main` once each, declares `putchar`, and its modeled declarations
of `L.syms` carry no symbol attributes but a visibility (`noObjAttrs`,
`noFunAttrs`; the system headers' declarations of other names, such as
glibc's `__nothrow__`, are not among them). -/
theorem linked_wf : (linked o).WF where
  target := by
    intro P hP; rw [linked_units] at hP; simp only [List.mem_singleton] at hP; subst hP; rfl
  oneDef := by
    intro s hs
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl <;>
      simp [objDefs_pool, objDefs_putchar, objDefs_sum, objDefs_pl, objDefs_main, funDefs_pool, funDefs_putchar,
        funDefs_sum, funDefs_pl, funDefs_main]
  oneKind := by
    intro s hs
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl <;>
      simp [objDecls_putchar, objDecls_sum, objDecls_pl, objDecls_main, funDecls_pool]
  sameObjType := by
    intro s hs d hd d' hd'
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    obtain ⟨-, rfl⟩ := objDecls_cases o hs hd'
    exact ⟨rfl, compat_cells o rfl⟩
  sameFunType := by
    intro s hs d hd d' hd'
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl <;>
      simp only [funDecls_pool, funDecls_putchar, funDecls_sum, funDecls_pl, funDecls_main,
        List.mem_singleton, List.not_mem_nil] at hd hd' <;>
      subst hd hd' <;> first | exact Linked.compatTy_none rfl | exact compat_cells o rfl
  knrProto := by
    intro s hs d hd hk
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl <;>
      simp only [funDefs_pool, funDefs_putchar, funDefs_sum, funDefs_pl, funDefs_main,
        List.mem_singleton, List.not_mem_nil] at hd <;>
      subst hd <;> (exfalso; rcases hk with h | h <;> revert h <;> decide)
  localDef := by
    intro s hs hu
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl
    · rw [objDefs_pool, funDefs_pool]; rfl
    · cases hu
    · rw [objDefs_sum, funDefs_sum]; rfl
    · rw [objDefs_pl, funDefs_pl]; rfl
    · cases hu
  objTypes := by
    intro s hs d hd _
    refine .inl ?_
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    exact (by rw [objSize_pool o]; rfl)
  elemDiv := by
    intro s hs d hd _ _ _ e _ he _
    refine absurd he (VerifiedCC.C.incElemSize_ne_some ?_)
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    exact (by rw [objSize_pool o]; rfl)
  envSized := by
    intro s hs _ d hd _
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    exact (by rw [objSize_pool o]; rfl)
  volSized := by
    intro s hs d hd _ he
    refine absurd he (VerifiedCC.C.not_incElem ?_)
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    exact (by rw [objSize_pool o]; rfl)
  defTypes := by
    intro s hs d hd
    obtain ⟨rfl, rfl⟩ := objDefs_cases o hs hd
    rw [objSize_pool o]; rfl
  sameSize := by
    intro s hs d hd d' hd' n n' h h'
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    obtain ⟨-, rfl⟩ := objDecls_cases o hs hd'
    rw [h] at h'; cases h'; rfl
  tlsAgree := by
    intro s hs d hd d' hd'
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    obtain ⟨-, rfl⟩ := objDecls_cases o hs hd'
    rfl
  tlsNoAddr := by
    intro s hs d hd i hi sym off hm
    exact absurd hm (noInitAddrs_addr (noInitAddrs_linked o) hs hd hi)
  tlsNoRef := by
    intro u P hP g hg i hi
    have hall : program.globals.toList.all (fun g => match g.init with
        | some i => (staticInitRefs i.typed).isEmpty | none => true) = true := by rfl
    rw [linked_units] at hP
    cases u with
    | succ u => simp at hP
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hP; subst hP
      have := List.all_eq_true.1 hall g hg
      rw [hi] at this
      intro sym hsym
      rw [List.isEmpty_iff.1 this] at hsym; cases hsym
  noObjAttrs := by
    intro s hs d hd
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    rfl
  noFunAttrs := by
    intro s hs d hd
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl <;>
      simp only [funDecls_pool, funDecls_putchar, funDecls_sum, funDecls_pl, funDecls_main,
        List.mem_singleton, List.not_mem_nil] at hd <;>
      subst hd <;> rfl
  visDef := by
    intro s hs hu hv
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl
    · cases hu
    · rw [objDecls_putchar, funDecls_putchar] at hv
      simp [show pcDecl.attrs.visibility = none from rfl] at hv
    · cases hu
    · cases hu
    · exact .inr (by rw [funDefs_main]; simp)
  noInlineOnly := by
    intro s hs d hd
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl <;>
      simp only [funDecls_pool, funDecls_putchar, funDecls_sum, funDecls_pl, funDecls_main,
        List.mem_singleton, List.not_mem_nil] at hd <;>
      subst hd <;> decide
  alignDef := by
    intro s hs d hd d' hd'
    obtain ⟨rfl, rfl⟩ := objDefs_cases o hs hd
    rw [objDecls_pool] at hd'; simp at hd'; subst hd'
    exact Nat.dvd_refl _
  initOK := by
    intro s hs d hd n hn
    obtain ⟨rfl, rfl⟩ := objDefs_cases o hs hd
    rw [objSize_pool o] at hn; cases hn
    exact ⟨_, initBytes_pool o, List.length_replicate⟩
  commons := by
    intro s hs d hd hc
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    have : (staticDef "pool").common = false := by rfl
    rw [this] at hc; cases hc
  noreturnNames := by rw [Linked.noreturnNamesOK, linked_units]; decide

theorem blocks_eq : (linked o).syms.length + (linked o).strs.length = 5 := by rw [linked_syms, linked_strs]; rfl

end

/-! ### The startup memory and `main`'s entry -/

section
variable {o : Compile.Opts} {m : Mem}

/-- **A startup memory is one the proofs start from**, with recorded
comparisons `cs` that name only the startup blocks of the unit's symbols
and leave a placement (the image's placement facts, `Main.pin`):
`Logic.memOK_initMem`, since `pool`'s initialiser holds no address. -/
theorem memOK_start (hm : InitMem (linked o) m) {cs : List PlaceCon} (hcs : ∀ c ∈ cs, PtrBelow 5 c.p ∧ PtrBelow 5 c.q)
    (hpl : ∃ pl, Consistent { m with constraints := cs } pl) : MemOK { m with constraints := cs } :=
  memOK_initMem hm (noInitAddrs_linked o) (by rw [blocks_eq]; exact hcs) hpl

end

/-- **`main`'s precondition at its entry**: any fixed definition of
`putchar` one the calls agree with (`ExtInv`, which also admits a
memory where a compatible definition is already fixed; at the actual
startup none is), the blocks of
`print_long` and `putchar` (`PlBlocks`) and of
`sum_chain` alive, `pool`'s block of the shape `PoolBlock` asks (a
live, private, writable 1024-byte object, its bytes not constrained;
that the startup block is one and is kept is `poolBlock_after`'s
proof), and the next block id past the symbols'. -/
def MainPre (o : Compile.Opts) (A : Nat → Prop) (m : Mem) : Prop :=
  ExtInv (linked o) (Common.env A) 0 pcFty m ∧ PlBlocks 0 3 1 m ∧ SumBlock 0 2 m ∧ PoolBlock 0 m ∧ 5 ≤ m.next

/-- **`pool`'s block at `main`'s entry** has `PoolBlock`'s shape (its
bytes not constrained by the conclusion); the proof shows the block is
the startup one (`init_pool`), kept by `Top.keep_after`,
since the environment's operations before the call in, which make no
reads of modeled memory (`Libc.NoReads`), keep a block that is not
shared (so the environment writes none of it) and that the unit owns
(`InitObj.owner`; so not an `.envHeap` block the environment may free),
with `EnvOps`' other premises. -/
theorem poolBlock_after {o : Compile.Opts} {A : Nat → Prop} {m : Mem} {cs : List PlaceCon} {ops : List EnvOp}
    {m₁ : Mem} (hm : InitMem (linked o) m) (hok : MemOK { m with constraints := cs })
    (hops : Mem.EnvOps A { m with constraints := cs } ops m₁) (hr : Libc.NoReads ops) : PoolBlock 0 m₁ := by
  obtain ⟨blk, hb, hi, hk, hal, hsh, -, hcf⟩ := init_pool hm
  exact ⟨blk, Top.keep_after hok hops hr hb (.inr hsh) (by rw [hi.owner]; simp),
    ⟨hi.alive, hk, hi.size, hal, hi.vol, hsh, hcf⟩⟩

/-- **The memory at `main`'s entry**: the environment's operations on a
startup memory before the call in leave `main`'s precondition. -/
theorem mainPre_start {o : Compile.Opts} {A : Nat → Prop} {m : Mem} {cs : List PlaceCon} {ops : List EnvOp} {m₁ : Mem}
    (hm : InitMem (linked o) m) (hok : MemOK { m with constraints := cs })
    (hops : Mem.EnvOps A { m with constraints := cs } ops m₁) (hr : Libc.NoReads ops) : MainPre o A m₁ := by
  refine ⟨Top.extInv_after hm hok hops hr,
    ⟨Top.defBlock_after hm hok hops hr (b := 3) (by rw [linked_syms]; rfl) (by rfl) (funDefs_pl o),
      Top.extBlock_after hm hok hops hr (b := 1) (by rw [linked_syms]; rfl) (by rfl) (funDefs_putchar o)⟩,
    Top.defBlock_after hm hok hops hr (b := 2) (by rw [linked_syms]; rfl) (by rfl) (funDefs_sum o),
    poolBlock_after hm hok hops hr, ?_⟩
  have := Top.next_after hm hok hops hr; rw [blocks_eq] at this; exact this

end TrackerTheorems.Cells
