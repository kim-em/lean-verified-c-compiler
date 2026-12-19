/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Hanoi.Main
import TrackerTheorems.Hanoi.Start
import TrackerTheorems.Logic.Top
import TrackerTheorems.Says

/-!
# hanoi: the link

The facts of the linked unit (`linked o`) the proofs of the functions
assume (`Link`, `PLink`), computed: its symbols are `moves` and `check`
(blocks 0 and 1, the unit's two statics, `Start.lean`), `putchar`,
`hanoi`, `print_ull` and `main` (blocks 2 to 5), it has no string
literals, and `main` is its only definition with no parameters, the only
one the environment can call in with none (`funDefIn_main`). The source
link is well formed (`linked_wf`), its startup is defined (`startupOK`: the statics
have no explicit initialisers, so start at zero), and the image's placement facts name only the
symbols' blocks (`pins_below`).
-/

namespace TrackerTheorems.Hanoi

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast

/-- `putchar`'s declaration (`<stdio.h>`). -/
def pcDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "putchar")).get!

section
variable (o : Compile.Opts)

theorem linked_units : (linked o).units = [program] := rfl

theorem objDecls_moves : (linked o).objDecls ⟨some 0, "moves"⟩ = [(0, staticDef "moves")] := by rfl
theorem objDecls_check : (linked o).objDecls ⟨some 0, "check"⟩ = [(0, staticDef "check")] := by rfl
theorem objDecls_putchar : (linked o).objDecls ⟨none, "putchar"⟩ = [] := by rfl
theorem objDecls_hanoi : (linked o).objDecls ⟨some 0, "hanoi"⟩ = [] := by rfl
theorem objDecls_pu : (linked o).objDecls ⟨some 0, "print_ull"⟩ = [] := by rfl
theorem objDecls_main : (linked o).objDecls ⟨none, "main"⟩ = [] := by rfl

theorem objDefs_putchar : (linked o).objDefs ⟨none, "putchar"⟩ = [] := by rfl
theorem objDefs_hanoi : (linked o).objDefs ⟨some 0, "hanoi"⟩ = [] := by rfl
theorem objDefs_pu : (linked o).objDefs ⟨some 0, "print_ull"⟩ = [] := by rfl
theorem objDefs_main : (linked o).objDefs ⟨none, "main"⟩ = [] := by rfl

theorem funDecls_moves : (linked o).funDecls ⟨some 0, "moves"⟩ = [] := by rfl
theorem funDecls_check : (linked o).funDecls ⟨some 0, "check"⟩ = [] := by rfl
theorem funDecls_putchar : (linked o).funDecls ⟨none, "putchar"⟩ = [(0, pcDecl)] := by rfl
theorem funDecls_hanoi : (linked o).funDecls ⟨some 0, "hanoi"⟩ = [(0, hanoiDecl)] := by rfl
theorem funDecls_pu : (linked o).funDecls ⟨some 0, "print_ull"⟩ = [(0, puDecl)] := by rfl
theorem funDecls_main : (linked o).funDecls ⟨none, "main"⟩ = [(0, mainDecl)] := by rfl

theorem funDefs_moves : (linked o).funDefs ⟨some 0, "moves"⟩ = [] := by rfl
theorem funDefs_check : (linked o).funDefs ⟨some 0, "check"⟩ = [] := by rfl
theorem funDefs_putchar : (linked o).funDefs ⟨none, "putchar"⟩ = [] := by rfl
theorem funDefs_hanoi : (linked o).funDefs ⟨some 0, "hanoi"⟩ = [(0, hanoiDecl, hanoiBody)] := by rfl
theorem funDefs_pu : (linked o).funDefs ⟨some 0, "print_ull"⟩ = [(0, puDecl, puBody)] := by rfl
theorem funDefs_main : (linked o).funDefs ⟨none, "main"⟩ = [(0, mainDecl, mainBody)] := by rfl

theorem pcDecl_type : pcDecl.type = pcFty := by rfl

theorem pcDecl_noreturn : pcDecl.noreturn = false := by rfl

theorem mainBody_params : mainBody.params.toList = [] := by rfl

theorem mainBody_vol : hasVolParam mainBody = false := by rfl

theorem mainDecl_noreturn : ¬ (linked o).NoreturnFn mainDecl := by
  have h₁ : mainDecl.noreturn = false := by rfl
  have h₂ : (linked o).funDecls ⟨none, mainDecl.symbol⟩ = [(0, mainDecl)] := by rfl
  rintro (h | ⟨-, h⟩)
  · rw [h₁] at h; cases h
  · rw [h₂] at h; simp [h₁] at h

theorem staticDef_init (name : String) (h : name = "moves" ∨ name = "check") : (staticDef name).init = none := by
  rcases h with rfl | rfl <;> rfl

/-- Every block the unit names is a symbol's: there are no string
literals. -/
theorem resolve_lt {u : Nat} {s : String} {b : BlockId} (h : (linked o).resolve u s = some b) : b < 6 := by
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

theorem resolve_check : (linked o).resolve 0 "check" = some 1 := by
  unfold Linked.resolve
  rw [show (linked o).units = [program] from rfl]
  simp only [List.getElem?_cons_zero]
  rw [show declLinkage program "check" = some .internal from rfl]
  simp [Linked.blockOf, linked_syms, symOf]
  decide

/-- **What the proof of `hanoi` assumes of the link.** -/
theorem link_hanoi : Link (linked o) 0 3 0 1 6 where
  target := rfl
  unit := rfl
  defn := by rfl
  compat := Linked.compatTy_none rfl
  argCompat := Linked.compatTy_none rfl
  resolve := by rfl
  rMoves := by rfl
  rCheck := resolve_check o
  mk_ne := by omega
  hm_ne := by omega
  hk_ne := by omega
  globals := fun _ _ h => resolve_lt o h

/-- **What the proof of `print_ull` assumes of the link**, in the
environment `Common.env A`. -/
theorem link_pu (A : Nat → Prop) : PLink (linked o) (Common.env A) 0 4 2 where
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

/-- **The only definition with no parameters is `main`'s.** -/
theorem funDefIn_main {u : Nat} {f : String} {d : FunctionDecl} {body : FunctionBody}
    (h : (linked o).funDefIn u f = some (d, body)) (hp : body.params.toList = []) :
    u = 0 ∧ d = mainDecl ∧ body = mainBody := by
  have hall : program.functions.toList.all (fun x => match x.body with
      | some b => b.params.size != 0 || x.symbol == "main" | none => true) = true := by rfl
  have hfind : program.functions.toList.find? (·.symbol == "main") = some mainDecl := by rfl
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
      rw [← hsym, this, hfind] at hx
      cases hx
      exact ⟨rfl, rfl, by rw [mainDecl_body] at hb; cases hb; rfl⟩

theorem mem_syms {s : Sym} (h : s ∈ (linked o).syms) :
    s = ⟨some 0, "moves"⟩ ∨ s = ⟨some 0, "check"⟩ ∨ s = ⟨none, "putchar"⟩ ∨ s = ⟨some 0, "hanoi"⟩ ∨
      s = ⟨some 0, "print_ull"⟩ ∨ s = ⟨none, "main"⟩ := by
  rw [linked_syms] at h; simpa using h

/-- The objects' definitions: the statics', with their declarations. -/
theorem objDefs_cases {s : Sym} (hs : s ∈ (linked o).syms) {d : Nat × GlobalVar} (hd : d ∈ (linked o).objDefs s) :
    ∃ name, (name = "moves" ∨ name = "check") ∧ s = ⟨some 0, name⟩ ∧ d = (0, staticDef name) ∧
      (linked o).objDecls s = [(0, staticDef name)] := by
  rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [objDefs_moves] at hd; simp at hd; exact ⟨_, .inl rfl, rfl, hd, objDecls_moves o⟩
  · rw [objDefs_check] at hd; simp at hd; exact ⟨_, .inr rfl, rfl, hd, objDecls_check o⟩
  · rw [objDefs_putchar] at hd; cases hd
  · rw [objDefs_hanoi] at hd; cases hd
  · rw [objDefs_pu] at hd; cases hd
  · rw [objDefs_main] at hd; cases hd

/-- The objects' declarations: the statics'. -/
theorem objDecls_cases {s : Sym} (hs : s ∈ (linked o).syms) {d : Nat × GlobalVar} (hd : d ∈ (linked o).objDecls s) :
    ∃ name, (name = "moves" ∨ name = "check") ∧ s = ⟨some 0, name⟩ ∧ d = (0, staticDef name) ∧
      (linked o).objDecls s = [(0, staticDef name)] := by
  rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [objDecls_moves] at hd; simp at hd; exact ⟨_, .inl rfl, rfl, hd, objDecls_moves o⟩
  · rw [objDecls_check] at hd; simp at hd; exact ⟨_, .inr rfl, rfl, hd, objDecls_check o⟩
  · rw [objDecls_putchar] at hd; cases hd
  · rw [objDecls_hanoi] at hd; cases hd
  · rw [objDecls_pu] at hd; cases hd
  · rw [objDecls_main] at hd; cases hd

/-- The startup is defined: the statics have no explicit initialisers (they start at zero). -/
theorem startupOK (m : Mem) : StartupOK (linked o) m := by
  refine ⟨fun s hs d hd i hi => ?_, fun s hs d hd i hi => ?_⟩ <;>
  · obtain ⟨name, hn, -, rfl, -⟩ := objDefs_cases o hs hd
    rw [staticDef_init name hn] at hi; cases hi

/-- **The unit links** (`C.Linked.WF`): it defines `moves`, `check`,
`hanoi`, `print_ull` and `main` once each, declares `putchar`, and has
no attributes. -/
theorem linked_wf : (linked o).WF where
  target := by
    intro P hP; rw [linked_units] at hP; simp only [List.mem_singleton] at hP; subst hP; rfl
  oneDef := by
    intro s hs
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [objDefs_moves, objDefs_check, objDefs_putchar, objDefs_hanoi, objDefs_pu, objDefs_main, funDefs_moves,
        funDefs_check, funDefs_putchar, funDefs_hanoi, funDefs_pu, funDefs_main]
  oneKind := by
    intro s hs
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [objDecls_putchar, objDecls_hanoi, objDecls_pu, objDecls_main, funDecls_moves, funDecls_check]
  sameObjType := by
    intro s hs d hd d' hd'
    obtain ⟨name, hn, rfl, rfl, he⟩ := objDecls_cases o hs hd
    rw [he] at hd'; simp at hd'; subst hd'
    rcases hn with rfl | rfl <;> exact ⟨rfl, Linked.compatTy_none rfl⟩
  sameFunType := by
    intro s hs d hd d' hd'
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [funDecls_moves, funDecls_check, funDecls_putchar, funDecls_hanoi, funDecls_pu, funDecls_main,
        List.mem_singleton, List.not_mem_nil] at hd hd' <;>
      subst hd hd' <;> exact Linked.compatTy_none rfl
  knrProto := by
    intro s hs d hd hk
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [funDefs_moves, funDefs_check, funDefs_putchar, funDefs_hanoi, funDefs_pu, funDefs_main,
        List.mem_singleton, List.not_mem_nil] at hd <;>
      subst hd <;> (exfalso; rcases hk with h | h <;> revert h <;> decide)
  localDef := by
    intro s hs hu
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [objDefs_moves, funDefs_moves]; rfl
    · rw [objDefs_check, funDefs_check]; rfl
    · cases hu
    · rw [objDefs_hanoi, funDefs_hanoi]; rfl
    · rw [objDefs_pu, funDefs_pu]; rfl
    · cases hu
  objTypes := by
    intro s hs d hd _
    obtain ⟨name, hn, rfl, rfl, -⟩ := objDecls_cases o hs hd
    rcases hn with rfl | rfl <;> exact .inl rfl
  defTypes := by
    intro s hs d hd
    obtain ⟨name, hn, rfl, rfl, -⟩ := objDefs_cases o hs hd
    rcases hn with rfl | rfl <;> rfl
  sameSize := by
    intro s hs d hd d' hd' n n' h h'
    obtain ⟨name, hn, rfl, rfl, he⟩ := objDecls_cases o hs hd
    rw [he] at hd'; simp at hd'; subst hd'
    rw [h] at h'; cases h'; rfl
  tlsAgree := by
    intro s hs d hd d' hd'
    obtain ⟨name, hn, rfl, rfl, he⟩ := objDecls_cases o hs hd
    rw [he] at hd'; simp at hd'; subst hd'; rfl
  tlsNoAddr := by
    intro s hs d hd i hi
    obtain ⟨name, hn, -, rfl, -⟩ := objDefs_cases o hs hd
    rw [staticDef_init name hn] at hi; cases hi
  tlsNoRef := by
    intro u P hP g hg i hi
    have hall : program.globals.toList.all (fun g => g.init.isNone) = true := by rfl
    rw [linked_units] at hP
    cases u with
    | succ u => simp at hP
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hP; subst hP
      have := List.all_eq_true.1 hall g hg
      rw [hi] at this; cases this
  noObjAttrs := by
    intro s hs d hd
    obtain ⟨name, hn, rfl, rfl, -⟩ := objDecls_cases o hs hd
    rcases hn with rfl | rfl <;> rfl
  noFunAttrs := by
    intro s hs d hd
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [funDecls_moves, funDecls_check, funDecls_putchar, funDecls_hanoi, funDecls_pu, funDecls_main,
        List.mem_singleton, List.not_mem_nil] at hd <;>
      subst hd <;> rfl
  visDef := by
    intro s hs hu hv
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl
    · cases hu
    · cases hu
    · rw [objDecls_putchar, funDecls_putchar] at hv
      simp [show pcDecl.attrs.visibility = none from rfl] at hv
    · cases hu
    · cases hu
    · exact .inr (by rw [funDefs_main]; simp)
  noInlineOnly := by
    intro s hs d hd
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [funDecls_moves, funDecls_check, funDecls_putchar, funDecls_hanoi, funDecls_pu, funDecls_main,
        List.mem_singleton, List.not_mem_nil] at hd <;>
      subst hd <;> decide
  alignDef := by
    intro s hs d hd d' hd'
    obtain ⟨name, hn, rfl, rfl, he⟩ := objDefs_cases o hs hd
    rw [he] at hd'; simp at hd'; subst hd'
    exact Nat.dvd_refl _
  initOK := by
    intro s hs d hd n hn
    obtain ⟨name, hname, rfl, rfl, -⟩ := objDefs_cases o hs hd
    rw [objSize_static o name hname] at hn; cases hn
    exact ⟨_, initBytes_static o name hname, by simp⟩
  noreturnNames := by rw [Linked.noreturnNamesOK, linked_units]; decide

end

/-- The image's placement facts name only the startup blocks of the
units' symbols. -/
theorem pins_below {o : Compile.Opts} (L : VerifiedCC.Target.Link.Linked) :
    ∀ c ∈ pins Target.x86_64_linux [(o, program)] L, PtrBelow 6 c.p ∧ PtrBelow 6 c.q := by
  intro c hc
  unfold pins at hc
  obtain ⟨⟨s, b⟩, hsb, hc⟩ := List.mem_filterMap.1 hc
  obtain ⟨l, -, hc⟩ := Option.bind_eq_some_iff.1 hc
  obtain ⟨a, -, hc⟩ := Option.bind_eq_some_iff.1 hc
  cases hc
  have hlt := (List.mem_zipIdx hsb).2.1
  rw [Linked.statics_length] at hlt
  refine ⟨?_, trivial⟩
  show b < 6
  have : (srcOf Target.x86_64_linux [(o, program)]).syms.length +
      (srcOf Target.x86_64_linux [(o, program)]).strs.length = 6 := by
    rw [linked_syms o, linked_strs o]; rfl
  omega

end TrackerTheorems.Hanoi
