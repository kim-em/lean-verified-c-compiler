/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Digits.Main
import TrackerTheorems.Digits.Start
import TrackerTheorems.Top.Startup
import TrackerTheorems.Says

/-!
# digits: the link and the memory at `main`'s entry

The facts of the linked unit (`linked o`) the proofs of the functions
assume (`DLink`), computed: its symbols are `buf`, `len`, `pending`
(blocks 0 to 2, the unit's private writable objects, `Start.lean`),
`putchar`, `next_digit`, `print_ulong` and `main` (blocks 3 to 6), it
has no string literals, and `main` is its only definition with external
linkage and no parameters (`funDefIn_main`; `next_digit`, with none, has
internal linkage, so the environment cannot call it in). The source link is well formed (`linked_wf`), and its
startup is defined (`startupOK`: the three objects have no
initialiser). A startup memory is one the proofs start from
(`memOK_start`), and the environment's operations before the call in,
which make no reads of modeled memory (`Libc.NoReads`), leave `main`'s
precondition (`MainPre`, `mainPre_start`): any definition of `putchar`
one the calls agree with (`ExtInv`), the blocks of `print_ulong`,
`putchar` and `next_digit` alive (`DBlocks`), and the three objects'
startup blocks, not shared and owned by the unit, kept
(`Top.keep_after`), so their cells in place (`GCells`).
-/

namespace TrackerTheorems.Digits

set_option linter.unusedSimpArgs false

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast

/-- `putchar`'s declaration (`<stdio.h>`). -/
def pcDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "putchar")).get!

theorem mainBody_params : mainBody.params.toList = [] := by rfl

theorem mainBody_vol : hasVolParam mainBody = false := by rfl

section
variable (o : Compile.Opts)

theorem linked_units : (linked o).units = [program] := rfl

theorem objDecls_buf : (linked o).objDecls ⟨some 0, "buf"⟩ = [(0, staticDef "buf")] := by rfl
theorem funDefs_buf : (linked o).funDefs ⟨some 0, "buf"⟩ = [] := by rfl
theorem objDecls_len : (linked o).objDecls ⟨some 0, "len"⟩ = [(0, staticDef "len")] := by rfl
theorem funDefs_len : (linked o).funDefs ⟨some 0, "len"⟩ = [] := by rfl
theorem objDecls_pend : (linked o).objDecls ⟨some 0, "pending"⟩ = [(0, staticDef "pending")] := by rfl
theorem funDefs_pend : (linked o).funDefs ⟨some 0, "pending"⟩ = [] := by rfl
theorem objDecls_putchar : (linked o).objDecls ⟨none, "putchar"⟩ = [] := by rfl
theorem objDefs_putchar : (linked o).objDefs ⟨none, "putchar"⟩ = [] := by rfl
theorem funDecls_putchar : (linked o).funDecls ⟨none, "putchar"⟩ = [(0, pcDecl)] := by rfl
theorem funDefs_putchar : (linked o).funDefs ⟨none, "putchar"⟩ = [] := by rfl
theorem objDecls_nd : (linked o).objDecls ⟨some 0, "next_digit"⟩ = [] := by rfl
theorem objDefs_nd : (linked o).objDefs ⟨some 0, "next_digit"⟩ = [] := by rfl
theorem funDecls_nd : (linked o).funDecls ⟨some 0, "next_digit"⟩ = [(0, ndDecl)] := by rfl
theorem funDefs_nd : (linked o).funDefs ⟨some 0, "next_digit"⟩ = [(0, ndDecl, ndBody)] := by rfl
theorem objDecls_pu : (linked o).objDecls ⟨some 0, "print_ulong"⟩ = [] := by rfl
theorem objDefs_pu : (linked o).objDefs ⟨some 0, "print_ulong"⟩ = [] := by rfl
theorem funDecls_pu : (linked o).funDecls ⟨some 0, "print_ulong"⟩ = [(0, puDecl)] := by rfl
theorem funDefs_pu : (linked o).funDefs ⟨some 0, "print_ulong"⟩ = [(0, puDecl, puBody)] := by rfl
theorem objDecls_main : (linked o).objDecls ⟨none, "main"⟩ = [] := by rfl
theorem objDefs_main : (linked o).objDefs ⟨none, "main"⟩ = [] := by rfl
theorem funDecls_main : (linked o).funDecls ⟨none, "main"⟩ = [(0, mainDecl)] := by rfl
theorem funDefs_main : (linked o).funDefs ⟨none, "main"⟩ = [(0, mainDecl, mainBody)] := by rfl

theorem pcDecl_type : pcDecl.type = pcFty := by rfl

theorem pcDecl_noreturn : pcDecl.noreturn = false := by rfl

theorem mainDecl_noreturn : ¬ (linked o).NoreturnFn mainDecl := by
  have h₁ : mainDecl.noreturn = false := by rfl
  have h₂ : (linked o).funDecls ⟨none, mainDecl.symbol⟩ = [(0, mainDecl)] := by rfl
  rintro (h | ⟨-, h⟩)
  · rw [h₁] at h; cases h
  · rw [h₂] at h; simp [h₁] at h

theorem resolve_buf : (linked o).resolve 0 "buf" = some 0 := by rfl
theorem resolve_len : (linked o).resolve 0 "len" = some 1 := by rfl
theorem resolve_pend : (linked o).resolve 0 "pending" = some 2 := by rfl
theorem resolve_pc : (linked o).resolve 0 "putchar" = some 3 := by rfl
theorem resolve_nd : (linked o).resolve 0 "next_digit" = some 4 := by rfl
theorem resolve_pu : (linked o).resolve 0 "print_ulong" = some 5 := by rfl
theorem defIn_nd : (linked o).funDefIn 0 "next_digit" = some (ndDecl, ndBody) := by rfl
theorem defIn_pu : (linked o).funDefIn 0 "print_ulong" = some (puDecl, puBody) := by rfl

/-- **What the proofs of the functions assume of the link**, in the
environment `Common.env A`. -/
theorem link_digits (A : Nat → Prop) : DLink (linked o) (Common.env A) 0 0 1 2 3 4 5 where
  target := rfl
  unit := rfl
  defNd := defIn_nd o
  defPu := defIn_pu o
  compatNd := Linked.compatTy_none rfl
  compatPu := Linked.compatTy_none rfl
  argCompat := Linked.compatTy_none rfl
  rBuf := resolve_buf o
  rLen := resolve_len o
  rPend := resolve_pend o
  rPc := resolve_pc o
  rNd := resolve_nd o
  rPu := resolve_pu o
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

theorem mem_syms {s : Sym} (h : s ∈ (linked o).syms) :
    s = ⟨some 0, "buf"⟩ ∨ s = ⟨some 0, "len"⟩ ∨ s = ⟨some 0, "pending"⟩ ∨ s = ⟨none, "putchar"⟩ ∨
      s = ⟨some 0, "next_digit"⟩ ∨ s = ⟨some 0, "print_ulong"⟩ ∨ s = ⟨none, "main"⟩ := by
  rw [linked_syms] at h; simpa using h

/-- **The only definition with external linkage and no parameters is
`main`'s** (`next_digit`, with none, has internal linkage). -/
theorem funDefIn_main {u : Nat} {f : String} {d : FunctionDecl} {body : FunctionBody}
    (h : (linked o).funDefIn u f = some (d, body)) (hx : ⟨none, f⟩ ∈ (linked o).syms) :
    u = 0 ∧ d = mainDecl ∧ body = mainBody := by
  cases u with
  | succ u => unfold Linked.funDefIn at h; rw [linked_units] at h; simp at h
  | zero =>
    rcases mem_syms o hx with e | e | e | e | e | e | e <;> simp only [Sym.mk.injEq, reduceCtorEq, false_and] at e
    · obtain ⟨-, rfl⟩ := e
      rw [show (linked o).funDefIn 0 "putchar" = none by rfl] at h; cases h
    · obtain ⟨-, rfl⟩ := e
      rw [show (linked o).funDefIn 0 "main" = some (mainDecl, mainBody) by rfl] at h; cases h
      exact ⟨rfl, rfl, rfl⟩

/-- The objects' definitions: `buf`'s, `len`'s and `pending`'s. -/
theorem objDefs_cases {s : Sym} (hs : s ∈ (linked o).syms) {d : Nat × GlobalVar} (hd : d ∈ (linked o).objDefs s) :
    (s = ⟨some 0, "buf"⟩ ∧ d = (0, staticDef "buf")) ∨ (s = ⟨some 0, "len"⟩ ∧ d = (0, staticDef "len")) ∨
      (s = ⟨some 0, "pending"⟩ ∧ d = (0, staticDef "pending")) := by
  rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [objDecls_buf, objDefs_buf, funDecls_buf, funDefs_buf, objDecls_len, objDefs_len, funDecls_len, funDefs_len, objDecls_pend, objDefs_pend, funDecls_pend, funDefs_pend, objDecls_putchar, objDefs_putchar, funDecls_putchar, funDefs_putchar, objDecls_nd, objDefs_nd, funDecls_nd, funDefs_nd, objDecls_pu, objDefs_pu, funDecls_pu, funDefs_pu, objDecls_main, objDefs_main, funDecls_main, funDefs_main] at hd ⊢ <;> exact hd

/-- The objects' declarations: the same. -/
theorem objDecls_cases {s : Sym} (hs : s ∈ (linked o).syms) {d : Nat × GlobalVar} (hd : d ∈ (linked o).objDecls s) :
    (s = ⟨some 0, "buf"⟩ ∧ d = (0, staticDef "buf")) ∨ (s = ⟨some 0, "len"⟩ ∧ d = (0, staticDef "len")) ∨
      (s = ⟨some 0, "pending"⟩ ∧ d = (0, staticDef "pending")) := by
  rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [objDecls_buf, objDefs_buf, funDecls_buf, funDefs_buf, objDecls_len, objDefs_len, funDecls_len, funDefs_len, objDecls_pend, objDefs_pend, funDecls_pend, funDefs_pend, objDecls_putchar, objDefs_putchar, funDecls_putchar, funDefs_putchar, objDecls_nd, objDefs_nd, funDecls_nd, funDefs_nd, objDecls_pu, objDefs_pu, funDecls_pu, funDefs_pu, objDecls_main, objDefs_main, funDecls_main, funDefs_main] at hd ⊢ <;> exact hd

/-- The startup is defined: no object has an initialiser. -/
theorem startupOK (m : Mem) : StartupOK (linked o) m := by
  refine ⟨fun s hs d hd i hi sym off hm => ?_, fun s hs d hd i hi e he => ?_⟩
  · exact absurd hm (noInitAddrs_addr (noInitAddrs_linked o) hs hd hi)
  · rcases objDefs_cases o hs hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [staticDef_init] at hi

theorem linked_wf : (linked o).WF where
  target := by
    intro P hP; rw [linked_units] at hP; simp only [List.mem_singleton] at hP; subst hP; rfl
  oneDef := by
    intro s hs
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [objDecls_buf, objDefs_buf, funDecls_buf, funDefs_buf, objDecls_len, objDefs_len, funDecls_len, funDefs_len, objDecls_pend, objDefs_pend, funDecls_pend, funDefs_pend, objDecls_putchar, objDefs_putchar, funDecls_putchar, funDefs_putchar, objDecls_nd, objDefs_nd, funDecls_nd, funDefs_nd, objDecls_pu, objDefs_pu, funDecls_pu, funDefs_pu, objDecls_main, objDefs_main, funDecls_main, funDefs_main]
  oneKind := by
    intro s hs
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [objDecls_buf, objDefs_buf, funDecls_buf, funDefs_buf, objDecls_len, objDefs_len, funDecls_len, funDefs_len, objDecls_pend, objDefs_pend, funDecls_pend, funDefs_pend, objDecls_putchar, objDefs_putchar, funDecls_putchar, funDefs_putchar, objDecls_nd, objDefs_nd, funDecls_nd, funDefs_nd, objDecls_pu, objDefs_pu, funDecls_pu, funDefs_pu, objDecls_main, objDefs_main, funDecls_main, funDefs_main]
  sameObjType := by
    intro s hs d hd d' hd'
    rcases objDecls_cases o hs hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [objDecls_buf, objDefs_buf, funDecls_buf, funDefs_buf, objDecls_len, objDefs_len, funDecls_len, funDefs_len, objDecls_pend, objDefs_pend, funDecls_pend, funDefs_pend, objDecls_putchar, objDefs_putchar, funDecls_putchar, funDefs_putchar, objDecls_nd, objDefs_nd, funDecls_nd, funDefs_nd, objDecls_pu, objDefs_pu, funDecls_pu, funDefs_pu, objDecls_main, objDefs_main, funDecls_main, funDefs_main] at hd' <;> subst hd' <;>
      exact ⟨rfl, Linked.compatTy_none rfl⟩
  sameFunType := by
    intro s hs d hd d' hd'
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [objDecls_buf, objDefs_buf, funDecls_buf, funDefs_buf, objDecls_len, objDefs_len, funDecls_len, funDefs_len, objDecls_pend, objDefs_pend, funDecls_pend, funDefs_pend, objDecls_putchar, objDefs_putchar, funDecls_putchar, funDefs_putchar, objDecls_nd, objDefs_nd, funDecls_nd, funDefs_nd, objDecls_pu, objDefs_pu, funDecls_pu, funDefs_pu, objDecls_main, objDefs_main, funDecls_main, funDefs_main, List.mem_singleton, List.not_mem_nil] at hd hd' <;>
      subst hd hd' <;> exact Linked.compatTy_none rfl
  knrProto := by
    intro s hs d hd hk
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [objDecls_buf, objDefs_buf, funDecls_buf, funDefs_buf, objDecls_len, objDefs_len, funDecls_len, funDefs_len, objDecls_pend, objDefs_pend, funDecls_pend, funDefs_pend, objDecls_putchar, objDefs_putchar, funDecls_putchar, funDefs_putchar, objDecls_nd, objDefs_nd, funDecls_nd, funDefs_nd, objDecls_pu, objDefs_pu, funDecls_pu, funDefs_pu, objDecls_main, objDefs_main, funDecls_main, funDefs_main, List.mem_singleton, List.not_mem_nil] at hd <;>
      subst hd <;> (exfalso; rcases hk with h | h <;> revert h <;> decide)
  localDef := by
    intro s hs hu
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (simp [objDecls_buf, objDefs_buf, funDecls_buf, funDefs_buf, objDecls_len, objDefs_len, funDecls_len, funDefs_len, objDecls_pend, objDefs_pend, funDecls_pend, funDefs_pend, objDecls_putchar, objDefs_putchar, funDecls_putchar, funDefs_putchar, objDecls_nd, objDefs_nd, funDecls_nd, funDefs_nd, objDecls_pu, objDefs_pu, funDecls_pu, funDefs_pu, objDecls_main, objDefs_main, funDecls_main, funDefs_main]; done) | cases hu
  objTypes := by
    intro s hs d hd _
    rcases objDecls_cases o hs hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold VerifiedCC.C.DeclTypeOK <;>
      simp only [objSize_buf o, objSize_len o, objSize_pend o] <;> rfl
  defTypes := by
    intro s hs d hd
    rcases objDefs_cases o hs hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [objSize_buf o, objSize_len o, objSize_pend o] <;> rfl
  sameSize := by
    intro s hs d hd d' hd' n n' h h'
    rcases objDecls_cases o hs hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [objDecls_buf, objDefs_buf, funDecls_buf, funDefs_buf, objDecls_len, objDefs_len, funDecls_len, funDefs_len, objDecls_pend, objDefs_pend, funDecls_pend, funDefs_pend, objDecls_putchar, objDefs_putchar, funDecls_putchar, funDefs_putchar, objDecls_nd, objDefs_nd, funDecls_nd, funDefs_nd, objDecls_pu, objDefs_pu, funDecls_pu, funDefs_pu, objDecls_main, objDefs_main, funDecls_main, funDefs_main] at hd' <;> subst hd' <;>
      rw [h] at h' <;> cases h' <;> rfl
  tlsAgree := by
    intro s hs d hd d' hd'
    rcases objDecls_cases o hs hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [objDecls_buf, objDefs_buf, funDecls_buf, funDefs_buf, objDecls_len, objDefs_len, funDecls_len, funDefs_len, objDecls_pend, objDefs_pend, funDecls_pend, funDefs_pend, objDecls_putchar, objDefs_putchar, funDecls_putchar, funDefs_putchar, objDecls_nd, objDefs_nd, funDecls_nd, funDefs_nd, objDecls_pu, objDefs_pu, funDecls_pu, funDefs_pu, objDecls_main, objDefs_main, funDecls_main, funDefs_main] at hd' <;> subst hd' <;> rfl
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
    rcases objDecls_cases o hs hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  noFunAttrs := by
    intro s hs d hd
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [objDecls_buf, objDefs_buf, funDecls_buf, funDefs_buf, objDecls_len, objDefs_len, funDecls_len, funDefs_len, objDecls_pend, objDefs_pend, funDecls_pend, funDefs_pend, objDecls_putchar, objDefs_putchar, funDecls_putchar, funDefs_putchar, objDecls_nd, objDefs_nd, funDecls_nd, funDefs_nd, objDecls_pu, objDefs_pu, funDecls_pu, funDefs_pu, objDecls_main, objDefs_main, funDecls_main, funDefs_main, List.mem_singleton, List.not_mem_nil] at hd <;>
      subst hd <;> rfl
  visDef := by
    intro s hs hu hv
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases hu
    · cases hu
    · cases hu
    · rw [objDecls_putchar, funDecls_putchar] at hv
      simp [show pcDecl.attrs.visibility = none from rfl] at hv
    · cases hu
    · cases hu
    · exact .inr (by rw [funDefs_main]; simp)
  noInlineOnly := by
    intro s hs d hd
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [objDecls_buf, objDefs_buf, funDecls_buf, funDefs_buf, objDecls_len, objDefs_len, funDecls_len, funDefs_len, objDecls_pend, objDefs_pend, funDecls_pend, funDefs_pend, objDecls_putchar, objDefs_putchar, funDecls_putchar, funDefs_putchar, objDecls_nd, objDefs_nd, funDecls_nd, funDefs_nd, objDecls_pu, objDefs_pu, funDecls_pu, funDefs_pu, objDecls_main, objDefs_main, funDecls_main, funDefs_main, List.mem_singleton, List.not_mem_nil] at hd <;>
      subst hd <;> decide
  alignDef := by
    intro s hs d hd d' hd'
    rcases objDefs_cases o hs hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [objDecls_buf, objDefs_buf, funDecls_buf, funDefs_buf, objDecls_len, objDefs_len, funDecls_len, funDefs_len, objDecls_pend, objDefs_pend, funDecls_pend, funDefs_pend, objDecls_putchar, objDefs_putchar, funDecls_putchar, funDefs_putchar, objDecls_nd, objDefs_nd, funDecls_nd, funDefs_nd, objDecls_pu, objDefs_pu, funDecls_pu, funDefs_pu, objDecls_main, objDefs_main, funDecls_main, funDefs_main] at hd' <;> subst hd' <;> exact Nat.dvd_refl _
  initOK := by
    intro s hs d hd n hn
    rcases objDefs_cases o hs hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [objSize_buf o, objSize_len o, objSize_pend o, Option.some.injEq] at hn <;> subst hn
    · exact ⟨_, initBytes_none _ (staticDef_init (.inl rfl)), by simp⟩
    · exact ⟨_, initBytes_none _ (staticDef_init (.inr (.inl rfl))), by simp⟩
    · exact ⟨_, initBytes_none _ (staticDef_init (.inr (.inr rfl))), by simp⟩
  commons := by
    intro s hs d hd hc
    rcases objDecls_cases o hs hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hc (by decide)
  noreturnNames := by rw [Linked.noreturnNamesOK, linked_units]; decide

theorem blocks_eq : (linked o).syms.length + (linked o).strs.length = 7 := by rw [linked_syms, linked_strs]; rfl

end

/-! ### The startup memory and `main`'s entry -/

section
variable {o : Compile.Opts} {m : Mem}

/-- **A startup memory is one the proofs start from**, with recorded
comparisons `cs` that name only the startup blocks of the unit's symbols
and leave a placement: `Logic.memOK_initMem`, since no initialiser holds
an address. -/
theorem memOK_start (hm : InitMem (linked o) m) {cs : List PlaceCon} (hcs : ∀ c ∈ cs, PtrBelow 7 c.p ∧ PtrBelow 7 c.q)
    (hpl : ∃ pl, Consistent { m with constraints := cs } pl) : MemOK { m with constraints := cs } :=
  memOK_initMem hm (noInitAddrs_linked o) (by rw [blocks_eq]; exact hcs) hpl

end

/-- **`main`'s precondition at its entry**: any fixed definition of
`putchar` one the calls agree with (`ExtInv`), the blocks of
`print_ulong`, `putchar` and `next_digit` alive (`DBlocks`), and the
objects' cells in place (`GCells`). -/
def MainPre (o : Compile.Opts) (A : Nat → Prop) (m : Mem) : Prop :=
  ExtInv (linked o) (Common.env A) 0 pcFty m ∧ DBlocks 0 5 3 4 m ∧ GCells 0 1 2 m

/-- **The objects at `main`'s entry**: their startup blocks, kept by
`Top.keep_after` (not shared, and owned by the unit). -/
theorem gcells_after {o : Compile.Opts} {A : Nat → Prop} {m : Mem} {cs : List PlaceCon} {ops : List EnvOp}
    {m₁ : Mem} (hm : InitMem (linked o) m) (hok : MemOK { m with constraints := cs })
    (hops : Mem.EnvOps A { m with constraints := cs } ops m₁) (hr : Libc.NoReads ops) : GCells 0 1 2 m₁ := by
  have keep : ∀ b, b < 3 → m₁.blocks b = m.blocks b := fun b hb => by
    obtain ⟨blk, hblk, hsh, ho⟩ := init_owner hm hb
    rw [Top.keep_after hok hops hr hblk (.inr hsh) (by rw [ho]; simp), hblk]
  exact (gcells_init hm).of_blocks (keep 0 (by decide)) (keep 1 (by decide)) (keep 2 (by decide))

/-- **The memory at `main`'s entry**: the environment's operations on a
startup memory before the call in leave `main`'s precondition. -/
theorem mainPre_start {o : Compile.Opts} {A : Nat → Prop} {m : Mem} {cs : List PlaceCon} {ops : List EnvOp} {m₁ : Mem}
    (hm : InitMem (linked o) m) (hok : MemOK { m with constraints := cs })
    (hops : Mem.EnvOps A { m with constraints := cs } ops m₁) (hr : Libc.NoReads ops) : MainPre o A m₁ :=
  ⟨Top.extInv_after hm hok hops hr,
    ⟨Top.defBlock_after hm hok hops hr (b := 5) (by rw [linked_syms]; rfl) (by rfl) (funDefs_pu o),
      Top.extBlock_after hm hok hops hr (b := 3) (by rw [linked_syms]; rfl) (by rfl) (funDefs_putchar o),
      Top.defBlock_after hm hok hops hr (b := 4) (by rw [linked_syms]; rfl) (by rfl) (funDefs_nd o)⟩,
    gcells_after hm hok hops hr⟩

/-- **The environment calls in only to `main`**: a definition it can
call in to is that of a symbol with external linkage
(`Top.callIn_ext_after`), and `main` is the only one with no parameters
(`funDefIn_main`). -/
theorem callIn_main {o : Compile.Opts} {A : Nat → Prop} {m : Mem} {cs : List PlaceCon} {ops : List EnvOp}
    {m₁ : Mem} (hm : InitMem (linked o) m) (hops : Mem.EnvOps A { m with constraints := cs } ops m₁)
    (hr : Libc.NoReads ops) {fa u : Nat} {d : FunctionDecl} {body : FunctionBody}
    (ht : CallInTarget (linked o) m₁ fa u d body) : u = 0 ∧ d = mainDecl ∧ body = mainBody := by
  obtain ⟨⟨su, sn⟩, hs, hu, h⟩ := Top.callIn_ext_after hm (noInitAddrs_linked o) hops hr ht
  simp only at hu; subst hu
  exact funDefIn_main o h hs

end TrackerTheorems.Digits
