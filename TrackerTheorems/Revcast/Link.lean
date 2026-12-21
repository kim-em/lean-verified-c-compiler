/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.DeclType
import TrackerTheorems.Revcast.Body
import TrackerTheorems.Top.Startup

/-!
# revcast: the link

The facts of the linked unit (`linked o`) the proofs assume, computed:
its symbols are `text` (block 0, the unit's private writable array,
`Start.lean`), `putchar`, `reverse` and `main` (blocks 1 to 3), it has no
separate string-literal blocks (`text`'s quoted initialiser is `text`'s
own bytes), and `main` is its only definition with no parameters, the
only one the environment can call in with none (`funDefIn_main`). The
source link is well formed (`linked_wf`), and its startup is defined
(`startupOK`: `text`'s initialiser is a string, which holds no address
and no expression to evaluate). A startup memory is one the proofs start
from (`memOK_start`, by the generic `Logic.memOK_initMem`).
-/

namespace TrackerTheorems.Revcast

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast

/-- `putchar`'s declaration (`<stdio.h>`). -/
def pcDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "putchar")).get!

section
variable (o : Compile.Opts)

theorem linked_units : (linked o).units = [program] := rfl

theorem objDecls_text : (linked o).objDecls ⟨some 0, "text"⟩ = [(0, staticDef "text")] := by rfl
theorem objDecls_putchar : (linked o).objDecls ⟨none, "putchar"⟩ = [] := by rfl
theorem objDecls_rv : (linked o).objDecls ⟨some 0, "reverse"⟩ = [] := by rfl
theorem objDecls_main : (linked o).objDecls ⟨none, "main"⟩ = [] := by rfl

theorem objDefs_putchar : (linked o).objDefs ⟨none, "putchar"⟩ = [] := by rfl
theorem objDefs_rv : (linked o).objDefs ⟨some 0, "reverse"⟩ = [] := by rfl
theorem objDefs_main : (linked o).objDefs ⟨none, "main"⟩ = [] := by rfl

theorem funDecls_putchar : (linked o).funDecls ⟨none, "putchar"⟩ = [(0, pcDecl)] := by rfl
theorem funDecls_rv : (linked o).funDecls ⟨some 0, "reverse"⟩ = [(0, rvDecl)] := by rfl
theorem funDecls_main : (linked o).funDecls ⟨none, "main"⟩ = [(0, mainDecl)] := by rfl

theorem funDefs_text : (linked o).funDefs ⟨some 0, "text"⟩ = [] := by rfl
theorem funDefs_putchar : (linked o).funDefs ⟨none, "putchar"⟩ = [] := by rfl
theorem funDefs_rv : (linked o).funDefs ⟨some 0, "reverse"⟩ = [(0, rvDecl, rvBody)] := by rfl
theorem funDefs_main : (linked o).funDefs ⟨none, "main"⟩ = [(0, mainDecl, mainBody)] := by rfl

theorem pcDecl_type : pcDecl.type = pcFty := by rfl

theorem pcDecl_noreturn : pcDecl.noreturn = false := by rfl

theorem mainDecl_noreturn : ¬ (linked o).NoreturnFn mainDecl := by
  have h₁ : mainDecl.noreturn = false := by rfl
  have h₂ : (linked o).funDecls ⟨none, mainDecl.symbol⟩ = [(0, mainDecl)] := by rfl
  rintro (h | ⟨-, h⟩)
  · rw [h₁] at h; cases h
  · rw [h₂] at h; simp [h₁] at h

theorem resolve_text : (linked o).resolve 0 "text" = some 0 := by rfl
theorem resolve_pc : (linked o).resolve 0 "putchar" = some 1 := by rfl
theorem resolve_rv : (linked o).resolve 0 "reverse" = some 2 := by rfl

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
    s = ⟨some 0, "text"⟩ ∨ s = ⟨none, "putchar"⟩ ∨ s = ⟨some 0, "reverse"⟩ ∨ s = ⟨none, "main"⟩ := by
  rw [linked_syms] at h; simpa using h

/-- The objects' definitions: `text`'s, with its declaration. -/
theorem objDefs_cases {s : Sym} (hs : s ∈ (linked o).syms) {d : Nat × GlobalVar} (hd : d ∈ (linked o).objDefs s) :
    s = ⟨some 0, "text"⟩ ∧ d = (0, staticDef "text") := by
  rcases mem_syms o hs with rfl | rfl | rfl | rfl
  · rw [objDefs_text] at hd; simp at hd; exact ⟨rfl, hd⟩
  · rw [objDefs_putchar] at hd; cases hd
  · rw [objDefs_rv] at hd; cases hd
  · rw [objDefs_main] at hd; cases hd

/-- The objects' declarations: `text`'s. -/
theorem objDecls_cases {s : Sym} (hs : s ∈ (linked o).syms) {d : Nat × GlobalVar} (hd : d ∈ (linked o).objDecls s) :
    s = ⟨some 0, "text"⟩ ∧ d = (0, staticDef "text") := by
  rcases mem_syms o hs with rfl | rfl | rfl | rfl
  · rw [objDecls_text] at hd; simp at hd; exact ⟨rfl, hd⟩
  · rw [objDecls_putchar] at hd; cases hd
  · rw [objDecls_rv] at hd; cases hd
  · rw [objDecls_main] at hd; cases hd

theorem staticScalars_text {i} (hi : (staticDef "text").init = some i) : staticScalars i.typed = [] := by
  have h : (match (staticDef "text").init with | some i => staticScalars i.typed | none => []) = [] := by rfl
  rw [hi] at h; exact h

/-- The startup is defined: `text`'s initialiser holds no address
(`noInitAddrs_addr`) and no expression to evaluate (it is a string). -/
theorem startupOK (m : Mem) : StartupOK (linked o) m := by
  refine ⟨fun s hs d hd i hi sym off hm => ?_, fun s hs d hd i hi e he => ?_⟩
  · exact absurd hm (noInitAddrs_addr (noInitAddrs_linked o) hs hd hi)
  · obtain ⟨rfl, rfl⟩ := objDefs_cases o hs hd
    rw [staticScalars_text hi] at he; cases he

/-- **The unit links** (`C.Linked.WF`): it defines `text`, `reverse` and
`main` once each, declares `putchar`, and its modeled declarations of
`L.syms` carry no symbol attributes but a visibility (`noObjAttrs`,
`noFunAttrs`). -/
theorem linked_wf : (linked o).WF where
  target := by
    intro P hP; rw [linked_units] at hP; simp only [List.mem_singleton] at hP; subst hP; rfl
  oneDef := by
    intro s hs
    rcases mem_syms o hs with rfl | rfl | rfl | rfl <;>
      simp [objDefs_text, objDefs_putchar, objDefs_rv, objDefs_main, funDefs_text, funDefs_putchar,
        funDefs_rv, funDefs_main]
  oneKind := by
    intro s hs
    rcases mem_syms o hs with rfl | rfl | rfl | rfl <;>
      simp [objDecls_putchar, objDecls_rv, objDecls_main, funDecls_text]
  sameObjType := by
    intro s hs d hd d' hd'
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    obtain ⟨-, rfl⟩ := objDecls_cases o hs hd'
    exact ⟨rfl, Linked.compatTy_none rfl⟩
  sameFunType := by
    intro s hs d hd d' hd'
    rcases mem_syms o hs with rfl | rfl | rfl | rfl <;>
      simp only [funDecls_text, funDecls_putchar, funDecls_rv, funDecls_main,
        List.mem_singleton, List.not_mem_nil] at hd hd' <;>
      subst hd hd' <;> exact Linked.compatTy_none rfl
  knrProto := by
    intro s hs d hd hk
    rcases mem_syms o hs with rfl | rfl | rfl | rfl <;>
      simp only [funDefs_text, funDefs_putchar, funDefs_rv, funDefs_main,
        List.mem_singleton, List.not_mem_nil] at hd <;>
      subst hd <;> (exfalso; rcases hk with h | h <;> revert h <;> decide)
  localDef := by
    intro s hs hu
    rcases mem_syms o hs with rfl | rfl | rfl | rfl
    · rw [objDefs_text, funDefs_text]; rfl
    · cases hu
    · rw [objDefs_rv, funDefs_rv]; rfl
    · cases hu
  objTypes := by
    intro s hs d hd _
    refine .inl ?_
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    exact (by rw [objSize_text o]; rfl)
  elemDiv := by
    intro s hs d hd _ _ _ e _ he _
    refine absurd he (VerifiedCC.C.incElemSize_ne_some ?_)
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    exact (by rw [objSize_text o]; rfl)
  envSized := by
    intro s hs _ d hd _
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    exact (by rw [objSize_text o]; rfl)
  volSized := by
    intro s hs d hd _ he
    refine absurd he (VerifiedCC.C.not_incElem ?_)
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    exact (by rw [objSize_text o]; rfl)
  defTypes := by
    intro s hs d hd
    obtain ⟨rfl, rfl⟩ := objDefs_cases o hs hd
    rw [objSize_text o]; rfl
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
    rcases mem_syms o hs with rfl | rfl | rfl | rfl <;>
      simp only [funDecls_text, funDecls_putchar, funDecls_rv, funDecls_main,
        List.mem_singleton, List.not_mem_nil] at hd <;>
      subst hd <;> rfl
  visDef := by
    intro s hs hu hv
    rcases mem_syms o hs with rfl | rfl | rfl | rfl
    · cases hu
    · rw [objDecls_putchar, funDecls_putchar] at hv
      simp [show pcDecl.attrs.visibility = none from rfl] at hv
    · cases hu
    · exact .inr (by rw [funDefs_main]; simp)
  noInlineOnly := by
    intro s hs d hd
    rcases mem_syms o hs with rfl | rfl | rfl | rfl <;>
      simp only [funDecls_text, funDecls_putchar, funDecls_rv, funDecls_main,
        List.mem_singleton, List.not_mem_nil] at hd <;>
      subst hd <;> decide
  alignDef := by
    intro s hs d hd d' hd'
    obtain ⟨rfl, rfl⟩ := objDefs_cases o hs hd
    rw [objDecls_text] at hd'; simp at hd'; subst hd'
    exact Nat.dvd_refl _
  initOK := by
    intro s hs d hd n hn
    obtain ⟨rfl, rfl⟩ := objDefs_cases o hs hd
    rw [objSize_text o] at hn; cases hn
    exact ⟨_, initBytes_text o, rfl⟩
  commons := by
    intro s hs d hd hc
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    have : (staticDef "text").common = false := by rfl
    rw [this] at hc; cases hc
  noreturnNames := by rw [Linked.noreturnNamesOK, linked_units]; decide

theorem blocks_eq : (linked o).syms.length + (linked o).strs.length = 4 := by rw [linked_syms, linked_strs]; rfl

end

/-- **A startup memory is one the proofs start from**, with recorded
comparisons `cs` that name only the startup blocks of the unit's symbols
and leave a placement (the image's placement facts, `Main.pin`):
`Logic.memOK_initMem`, since `text`'s initialiser holds no address. -/
theorem memOK_start {o : Compile.Opts} {m : Mem} (hm : InitMem (linked o) m) {cs : List PlaceCon}
    (hcs : ∀ c ∈ cs, PtrBelow 4 c.p ∧ PtrBelow 4 c.q)
    (hpl : ∃ pl, Consistent { m with constraints := cs } pl) : MemOK { m with constraints := cs } :=
  memOK_initMem hm (noInitAddrs_linked o) (by rw [blocks_eq]; exact hcs) hpl

end TrackerTheorems.Revcast
