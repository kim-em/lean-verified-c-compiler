/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.DeclType
import TrackerTheorems.Ptrdiff.MainSpec
import TrackerTheorems.Top.Startup
import TrackerTheorems.Says

/-!
# ptrdiff: the link and the memory at `main`'s entry

The facts of the linked unit (`linked o`) the proofs of the functions
assume (`FdLink`, `PlLink`, `MainLink`), computed: its symbols are
`table` (block 0, the unit's private writable table, `Start.lean`),
`putchar`, `find`, `print_long` and `main` (blocks 1 to 4), it has no
string literals, and `main` is its only definition with no parameters,
the only one the environment can call in with none (`funDefIn_main`).
The source link is well formed (`linked_wf`), and its startup is
defined (`startupOK`: `table`'s initialiser holds no address, and its
scalars are integer constants, whose evaluation is defined). A startup
memory is one the proofs start from (`memOK_start`, by the generic
`Logic.memOK_initMem`), and the environment's operations before the
call in, which read nothing, leave `main`'s precondition (`MainPre`,
`mainPre_start`): no definition of `putchar` fixed, the blocks of
`print_long`, `putchar` and `find` alive, `table`'s block as at startup
(`init_table`; not shared, so kept, `Top.keep_after`), and the next
block id past the symbols'.
-/

namespace TrackerTheorems.Ptrdiff

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast

/-- `putchar`'s declaration (`<stdio.h>`). -/
def pcDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "putchar")).get!

section
variable (o : Compile.Opts)

theorem linked_units : (linked o).units = [program] := rfl

theorem objDecls_table : (linked o).objDecls ⟨some 0, "table"⟩ = [(0, staticDef "table")] := by rfl
theorem objDecls_putchar : (linked o).objDecls ⟨none, "putchar"⟩ = [] := by rfl
theorem objDecls_find : (linked o).objDecls ⟨some 0, "find"⟩ = [] := by rfl
theorem objDecls_pl : (linked o).objDecls ⟨some 0, "print_long"⟩ = [] := by rfl
theorem objDecls_main : (linked o).objDecls ⟨none, "main"⟩ = [] := by rfl

theorem objDefs_putchar : (linked o).objDefs ⟨none, "putchar"⟩ = [] := by rfl
theorem objDefs_find : (linked o).objDefs ⟨some 0, "find"⟩ = [] := by rfl
theorem objDefs_pl : (linked o).objDefs ⟨some 0, "print_long"⟩ = [] := by rfl
theorem objDefs_main : (linked o).objDefs ⟨none, "main"⟩ = [] := by rfl

theorem funDecls_putchar : (linked o).funDecls ⟨none, "putchar"⟩ = [(0, pcDecl)] := by rfl
theorem funDecls_find : (linked o).funDecls ⟨some 0, "find"⟩ = [(0, fdDecl)] := by rfl
theorem funDecls_pl : (linked o).funDecls ⟨some 0, "print_long"⟩ = [(0, plDecl)] := by rfl
theorem funDecls_main : (linked o).funDecls ⟨none, "main"⟩ = [(0, mainDecl)] := by rfl

theorem funDefs_table : (linked o).funDefs ⟨some 0, "table"⟩ = [] := by rfl
theorem funDefs_putchar : (linked o).funDefs ⟨none, "putchar"⟩ = [] := by rfl
theorem funDefs_find : (linked o).funDefs ⟨some 0, "find"⟩ = [(0, fdDecl, fdBody)] := by rfl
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

/-- Every block the unit names is a symbol's: there are no string
literals. -/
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

theorem resolve_table : (linked o).resolve 0 "table" = some 0 := by rfl

/-- **What the proof of `find` assumes of the link.** -/
theorem link_fd : FdLink (linked o) 0 2 where
  target := rfl
  defn := by rfl
  compat := Linked.compatTy_none rfl
  argCompatP := Linked.compatTy_none rfl
  argCompatI := Linked.compatTy_none rfl
  resolve := by rfl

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
  fd := link_fd o
  pl := link_pl o A
  resolveTable := resolve_table o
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
    s = ⟨some 0, "table"⟩ ∨ s = ⟨none, "putchar"⟩ ∨ s = ⟨some 0, "find"⟩ ∨ s = ⟨some 0, "print_long"⟩ ∨
      s = ⟨none, "main"⟩ := by
  rw [linked_syms] at h; simpa using h

/-- The objects' definitions: `table`'s, with its declaration. -/
theorem objDefs_cases {s : Sym} (hs : s ∈ (linked o).syms) {d : Nat × GlobalVar} (hd : d ∈ (linked o).objDefs s) :
    s = ⟨some 0, "table"⟩ ∧ d = (0, staticDef "table") := by
  rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl
  · rw [objDefs_table] at hd; simp at hd; exact ⟨rfl, hd⟩
  · rw [objDefs_putchar] at hd; cases hd
  · rw [objDefs_find] at hd; cases hd
  · rw [objDefs_pl] at hd; cases hd
  · rw [objDefs_main] at hd; cases hd

/-- The objects' declarations: `table`'s. -/
theorem objDecls_cases {s : Sym} (hs : s ∈ (linked o).syms) {d : Nat × GlobalVar} (hd : d ∈ (linked o).objDecls s) :
    s = ⟨some 0, "table"⟩ ∧ d = (0, staticDef "table") := by
  rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl
  · rw [objDecls_table] at hd; simp at hd; exact ⟨rfl, hd⟩
  · rw [objDecls_putchar] at hd; cases hd
  · rw [objDecls_find] at hd; cases hd
  · rw [objDecls_pl] at hd; cases hd
  · rw [objDecls_main] at hd; cases hd

/-- The startup is defined: `table`'s initialiser holds no address
(`noInitAddrs_addr`), and its scalars are integer constants
(`staticScalars_table`), whose evaluation is defined
(`not_staticExprUB_intConst`). -/
theorem startupOK (m : Mem) : StartupOK (linked o) m := by
  refine ⟨fun s hs d hd i hi sym off hm => ?_, fun s hs d hd i hi e he => ?_⟩
  · exact absurd hm (noInitAddrs_addr (noInitAddrs_linked o) hs hd hi)
  · obtain ⟨rfl, rfl⟩ := objDefs_cases o hs hd
    exact not_staticExprUB_intConst (List.all_eq_true.1 (staticScalars_table hi) e he)

/-- **The unit links** (`C.Linked.WF`): it defines `table`, `find`,
`print_long` and `main` once each, declares `putchar`, and has no
attributes. -/
theorem linked_wf : (linked o).WF where
  target := by
    intro P hP; rw [linked_units] at hP; simp only [List.mem_singleton] at hP; subst hP; rfl
  oneDef := by
    intro s hs
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl <;>
      simp [objDefs_table, objDefs_putchar, objDefs_find, objDefs_pl, objDefs_main, funDefs_table, funDefs_putchar,
        funDefs_find, funDefs_pl, funDefs_main]
  oneKind := by
    intro s hs
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl <;>
      simp [objDecls_putchar, objDecls_find, objDecls_pl, objDecls_main, funDecls_table]
  sameObjType := by
    intro s hs d hd d' hd'
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    obtain ⟨-, rfl⟩ := objDecls_cases o hs hd'
    exact ⟨rfl, Linked.compatTy_none rfl⟩
  sameFunType := by
    intro s hs d hd d' hd'
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl <;>
      simp only [funDecls_table, funDecls_putchar, funDecls_find, funDecls_pl, funDecls_main,
        List.mem_singleton, List.not_mem_nil] at hd hd' <;>
      subst hd hd' <;> exact Linked.compatTy_none rfl
  knrProto := by
    intro s hs d hd hk
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl <;>
      simp only [funDefs_table, funDefs_putchar, funDefs_find, funDefs_pl, funDefs_main,
        List.mem_singleton, List.not_mem_nil] at hd <;>
      subst hd <;> (exfalso; rcases hk with h | h <;> revert h <;> decide)
  localDef := by
    intro s hs hu
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl
    · rw [objDefs_table, funDefs_table]; rfl
    · cases hu
    · rw [objDefs_find, funDefs_find]; rfl
    · rw [objDefs_pl, funDefs_pl]; rfl
    · cases hu
  objTypes := by
    intro s hs d hd _
    refine .inl ?_
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    exact (by rw [objSize_table o]; rfl)
  elemDiv := by
    intro s hs d hd _ _ _ e _ he _
    refine absurd he (VerifiedCC.C.incElemSize_ne_some ?_)
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    exact (by rw [objSize_table o]; rfl)
  envSized := by
    intro s hs _ d hd _
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    exact (by rw [objSize_table o]; rfl)
  volSized := by
    intro s hs d hd _ he
    refine absurd he (VerifiedCC.C.not_incElem ?_)
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    exact (by rw [objSize_table o]; rfl)
  defTypes := by
    intro s hs d hd
    obtain ⟨rfl, rfl⟩ := objDefs_cases o hs hd
    rw [objSize_table o]; rfl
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
      simp only [funDecls_table, funDecls_putchar, funDecls_find, funDecls_pl, funDecls_main,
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
      simp only [funDecls_table, funDecls_putchar, funDecls_find, funDecls_pl, funDecls_main,
        List.mem_singleton, List.not_mem_nil] at hd <;>
      subst hd <;> decide
  alignDef := by
    intro s hs d hd d' hd'
    obtain ⟨rfl, rfl⟩ := objDefs_cases o hs hd
    rw [objDecls_table] at hd'; simp at hd'; subst hd'
    exact Nat.dvd_refl _
  initOK := by
    intro s hs d hd n hn
    obtain ⟨rfl, rfl⟩ := objDefs_cases o hs hd
    rw [objSize_table o] at hn; cases hn
    exact ⟨_, initBytes_table o, rfl⟩
  commons := by
    intro s hs d hd hc
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    have : (staticDef "table").common = false := by rfl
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
`Logic.memOK_initMem`, since `table`'s initialiser holds no address. -/
theorem memOK_start (hm : InitMem (linked o) m) {cs : List PlaceCon} (hcs : ∀ c ∈ cs, PtrBelow 5 c.p ∧ PtrBelow 5 c.q)
    (hpl : ∃ pl, Consistent { m with constraints := cs } pl) : MemOK { m with constraints := cs } :=
  memOK_initMem hm (noInitAddrs_linked o) (by rw [blocks_eq]; exact hcs) hpl

end

/-- **`main`'s precondition at its entry**: no definition of `putchar`
fixed, the blocks of `print_long` and `putchar` (`PlBlocks`) and of
`find` alive, `table`'s as at startup, and the next block id past the
symbols'. -/
def MainPre (o : Compile.Opts) (A : Nat → Prop) (m : Mem) : Prop :=
  ExtInv (linked o) (Common.env A) 0 pcFty m ∧ PlBlocks 0 3 1 m ∧ FindBlock 0 2 m ∧ TableBlock 0 m ∧ 5 ≤ m.next

/-- **`table`'s block at `main`'s entry**: as at startup (`init_table`),
since the environment's operations before the call in, which read
nothing, keep a block that is not shared. -/
theorem tableBlock_after {o : Compile.Opts} {A : Nat → Prop} {m : Mem} {cs : List PlaceCon} {ops : List EnvOp}
    {m₁ : Mem} (hm : InitMem (linked o) m) (hok : MemOK { m with constraints := cs })
    (hops : Mem.EnvOps A { m with constraints := cs } ops m₁) (hr : Libc.NoReads ops) : TableBlock 0 m₁ := by
  obtain ⟨blk, hb, hi, hk, hal, hsh, -⟩ := init_table hm
  exact ⟨blk, Top.keep_after hok hops hr hb (.inr hsh) (by rw [hi.owner]; simp), hi, hk, hal, hsh⟩

/-- **The memory at `main`'s entry**: the environment's operations on a
startup memory before the call in leave `main`'s precondition. -/
theorem mainPre_start {o : Compile.Opts} {A : Nat → Prop} {m : Mem} {cs : List PlaceCon} {ops : List EnvOp} {m₁ : Mem}
    (hm : InitMem (linked o) m) (hok : MemOK { m with constraints := cs })
    (hops : Mem.EnvOps A { m with constraints := cs } ops m₁) (hr : Libc.NoReads ops) : MainPre o A m₁ := by
  refine ⟨Top.extInv_after hm hok hops hr,
    ⟨Top.defBlock_after hm hok hops hr (b := 3) (by rw [linked_syms]; rfl) (by rfl) (funDefs_pl o),
      Top.extBlock_after hm hok hops hr (b := 1) (by rw [linked_syms]; rfl) (by rfl) (funDefs_putchar o)⟩,
    Top.defBlock_after hm hok hops hr (b := 2) (by rw [linked_syms]; rfl) (by rfl) (funDefs_find o),
    tableBlock_after hm hok hops hr, ?_⟩
  have := Top.next_after hm hok hops hr; rw [blocks_eq] at this; exact this

end TrackerTheorems.Ptrdiff
