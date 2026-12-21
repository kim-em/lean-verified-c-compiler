/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.DeclType
import TrackerTheorems.Crc32.Main
import TrackerTheorems.Top.Startup
import TrackerTheorems.Says

/-!
# crc32: the link and the memory at `main`'s entry

The facts of the linked unit (`linked o`) the proofs of the functions
assume (`CLink`), computed: its symbols are `table`, `check`, `hex` and
`buf` (blocks 0 to 3, `Start.lean`), `putchar`, `make_table`, `crc32`,
`print_hex` and `main` (blocks 4 to 8), it has no separate
string-literal blocks, and of its symbols with external linkage only
`main` has a definition in it (`funDefIn_ext`), so the environment can
call in only to `main` (`callIn_main`: a static function's block is
private). The source link is well formed (`linked_wf`), and its
startup is defined (`startupOK`: `check`'s and `hex`'s initialisers are
strings, which hold no address and no expression to evaluate; `table`
and `buf` have none, C17 6.7.9p10). A startup memory is one the proofs
start from (`memOK_start`, by the generic `Logic.memOK_initMem`), and
the environment's operations before the call in, which make no reads of
modeled memory (`Libc.NoReads`, with the other `EnvOps` premises), leave
`main`'s precondition (`MPre`, `mainPre_start`): no definition of
`putchar` fixed (`ExtInv`), the function blocks alive, and the statics'
blocks as at startup (each not shared, so the environment writes none of
it, and owned by the unit, so it frees none of it: kept,
`Top.keep_after`): `hex` holding the digits, `check` the bytes of
`"123456789"`, `table` and `buf` writable arrays.
-/

namespace TrackerTheorems.Crc32

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast

/-- `putchar`'s declaration (`<stdio.h>`). -/
def pcDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "putchar")).get!

/-- The blocks of the linked unit's symbols. -/
def ids : Ids := ⟨0, 1, 2, 3, 4, 5, 6, 7, 9⟩

section
variable (o : Compile.Opts)

theorem linked_units : (linked o).units = [program] := rfl

theorem objDecls_table : (linked o).objDecls ⟨some 0, "table"⟩ = [(0, staticDef "table")] := by rfl
theorem objDecls_check : (linked o).objDecls ⟨some 0, "check"⟩ = [(0, staticDef "check")] := by rfl
theorem objDecls_hex : (linked o).objDecls ⟨some 0, "hex"⟩ = [(0, staticDef "hex")] := by rfl
theorem objDecls_buf : (linked o).objDecls ⟨some 0, "buf"⟩ = [(0, staticDef "buf")] := by rfl
theorem objDecls_putchar : (linked o).objDecls ⟨none, "putchar"⟩ = [] := by rfl
theorem objDecls_mt : (linked o).objDecls ⟨some 0, "make_table"⟩ = [] := by rfl
theorem objDecls_cr : (linked o).objDecls ⟨some 0, "crc32"⟩ = [] := by rfl
theorem objDecls_ph : (linked o).objDecls ⟨some 0, "print_hex"⟩ = [] := by rfl
theorem objDecls_main : (linked o).objDecls ⟨none, "main"⟩ = [] := by rfl

theorem objDefs_putchar : (linked o).objDefs ⟨none, "putchar"⟩ = [] := by rfl
theorem objDefs_mt : (linked o).objDefs ⟨some 0, "make_table"⟩ = [] := by rfl
theorem objDefs_cr : (linked o).objDefs ⟨some 0, "crc32"⟩ = [] := by rfl
theorem objDefs_ph : (linked o).objDefs ⟨some 0, "print_hex"⟩ = [] := by rfl
theorem objDefs_main : (linked o).objDefs ⟨none, "main"⟩ = [] := by rfl

theorem funDecls_putchar : (linked o).funDecls ⟨none, "putchar"⟩ = [(0, pcDecl)] := by rfl
theorem funDecls_mt : (linked o).funDecls ⟨some 0, "make_table"⟩ = [(0, mtDecl)] := by rfl
theorem funDecls_cr : (linked o).funDecls ⟨some 0, "crc32"⟩ = [(0, crcDecl)] := by rfl
theorem funDecls_ph : (linked o).funDecls ⟨some 0, "print_hex"⟩ = [(0, phDecl)] := by rfl
theorem funDecls_main : (linked o).funDecls ⟨none, "main"⟩ = [(0, mainDecl)] := by rfl

theorem funDefs_table : (linked o).funDefs ⟨some 0, "table"⟩ = [] := by rfl
theorem funDefs_check : (linked o).funDefs ⟨some 0, "check"⟩ = [] := by rfl
theorem funDefs_hex : (linked o).funDefs ⟨some 0, "hex"⟩ = [] := by rfl
theorem funDefs_buf : (linked o).funDefs ⟨some 0, "buf"⟩ = [] := by rfl
theorem funDefs_putchar : (linked o).funDefs ⟨none, "putchar"⟩ = [] := by rfl
theorem funDefs_mt : (linked o).funDefs ⟨some 0, "make_table"⟩ = [(0, mtDecl, mtBody)] := by rfl
theorem funDefs_cr : (linked o).funDefs ⟨some 0, "crc32"⟩ = [(0, crcDecl, crcBody)] := by rfl
theorem funDefs_ph : (linked o).funDefs ⟨some 0, "print_hex"⟩ = [(0, phDecl, phBody)] := by rfl
theorem funDefs_main : (linked o).funDefs ⟨none, "main"⟩ = [(0, mainDecl, mainBody)] := by rfl

theorem pcDecl_type : pcDecl.type = hxPcFty := by rfl

theorem pcDecl_noreturn : pcDecl.noreturn = false := by rfl

theorem mainDecl_noreturn : ¬ (linked o).NoreturnFn mainDecl := by
  have h₁ : mainDecl.noreturn = false := by rfl
  have h₂ : (linked o).funDecls ⟨none, mainDecl.symbol⟩ = [(0, mainDecl)] := by rfl
  rintro (h | ⟨-, h⟩)
  · rw [h₁] at h; cases h
  · rw [h₂] at h; simp [h₁] at h

/-- Every block `Linked.resolve` gives for the unit is a symbol's: there
are no separate string-literal blocks (`Linked.strs = []`). -/
theorem resolve_lt {u : Nat} {s : String} {b : BlockId} (h : (linked o).resolve u s = some b) : b < 9 := by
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

theorem resolve_tbl : (linked o).resolve 0 "table" = some 0 := by rfl
theorem resolve_chk : (linked o).resolve 0 "check" = some 1 := by rfl
theorem resolve_hex : (linked o).resolve 0 "hex" = some 2 := by rfl
theorem resolve_buf : (linked o).resolve 0 "buf" = some 3 := by rfl
theorem resolve_pc : (linked o).resolve 0 "putchar" = some 4 := by rfl
theorem resolve_mt : (linked o).resolve 0 "make_table" = some 5 := by rfl
theorem resolve_cr : (linked o).resolve 0 "crc32" = some 6 := by rfl
theorem resolve_ph : (linked o).resolve 0 "print_hex" = some 7 := by rfl
theorem defn_mt : (linked o).funDefIn 0 "make_table" = some (mtDecl, mtBody) := by rfl
theorem defn_cr : (linked o).funDefIn 0 "crc32" = some (crcDecl, crcBody) := by rfl
theorem defn_ph : (linked o).funDefIn 0 "print_hex" = some (phDecl, phBody) := by rfl

/-- **What the proofs of the functions assume of the link**, in the
environment `Common.env A`. -/
theorem link_main (A : Nat → Prop) : CLink (linked o) (Common.env A) 0 ids where
  target := rfl
  unit := rfl
  defnMt := defn_mt o
  defnCr := defn_cr o
  defnPh := defn_ph o
  compatMt := Linked.compatTy_none rfl
  compatCr := Linked.compatTy_none rfl
  compatPh := Linked.compatTy_none rfl
  argP := Linked.compatTy_none rfl
  argUL := Linked.compatTy_none rfl
  argU := Linked.compatTy_none rfl
  rTbl := resolve_tbl o
  rChk := resolve_chk o
  rHex := resolve_hex o
  rBuf := resolve_buf o
  rPc := resolve_pc o
  rMt := resolve_mt o
  rCr := resolve_cr o
  rPh := resolve_ph o
  globals _ _ h := resolve_lt o h
  bufNe := by decide
  tblNe := by decide
  contract := by simp [Common.env]
  noret := by rw [funDecls_putchar]; simp [pcDecl_noreturn]
  pre := ⟨fun _ _ _ _ _ => by simp only [Common.env]; split <;> trivial⟩
  d₀ := by
    have h₀ : 0 < (linked o).units.length := by rw [linked_units]; decide
    have h₁ : (hxPcFty.ret :: hxPcFty.params).all
      (fun q => byValComplete ((linked o).comps 0) ((linked o).enums 0) q.ty) = true := by rfl
    refine ⟨(0, hxPcFty, false), ⟨h₀, rfl, h₁, ?_, ?_⟩, Linked.compatTy_none rfl, fun _ => ?_⟩
    · simp only [Common.env, Libc.putchar]; rintro h' t' ⟨⟩; exact ⟨rfl, rfl, rfl⟩
    · rw [funDecls_putchar]; simp only [List.mem_singleton, forall_eq, pcDecl_type]
      exact Linked.compatTy_none rfl
    · exact .cons (.inl (Linked.compatTy_none rfl)) .nil

theorem mem_syms {s : Sym} (h : s ∈ (linked o).syms) :
    s = ⟨some 0, "table"⟩ ∨ s = ⟨some 0, "check"⟩ ∨ s = ⟨some 0, "hex"⟩ ∨ s = ⟨some 0, "buf"⟩ ∨
      s = ⟨none, "putchar"⟩ ∨ s = ⟨some 0, "make_table"⟩ ∨ s = ⟨some 0, "crc32"⟩ ∨ s = ⟨some 0, "print_hex"⟩ ∨
      s = ⟨none, "main"⟩ := by
  rw [linked_syms] at h; simpa using h

/-- The names of the statics. -/
abbrev statics : List String := ["table", "check", "hex", "buf"]

/-- The objects' definitions: the statics'. -/
theorem objDefs_cases {s : Sym} (hs : s ∈ (linked o).syms) {d : Nat × GlobalVar} (hd : d ∈ (linked o).objDefs s) :
    ∃ name ∈ statics, s = ⟨some 0, name⟩ ∧ d = (0, staticDef name) := by
  rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [objDefs_table] at hd; simp at hd; exact ⟨_, by simp, rfl, hd⟩
  · rw [objDefs_check] at hd; simp at hd; exact ⟨_, by simp, rfl, hd⟩
  · rw [objDefs_hex] at hd; simp at hd; exact ⟨_, by simp, rfl, hd⟩
  · rw [objDefs_buf] at hd; simp at hd; exact ⟨_, by simp, rfl, hd⟩
  · rw [objDefs_putchar] at hd; cases hd
  · rw [objDefs_mt] at hd; cases hd
  · rw [objDefs_cr] at hd; cases hd
  · rw [objDefs_ph] at hd; cases hd
  · rw [objDefs_main] at hd; cases hd

/-- The objects' declarations: the statics'. -/
theorem objDecls_cases {s : Sym} (hs : s ∈ (linked o).syms) {d : Nat × GlobalVar} (hd : d ∈ (linked o).objDecls s) :
    ∃ name ∈ statics, s = ⟨some 0, name⟩ ∧ d = (0, staticDef name) := by
  rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [objDecls_table] at hd; simp at hd; exact ⟨_, by simp, rfl, hd⟩
  · rw [objDecls_check] at hd; simp at hd; exact ⟨_, by simp, rfl, hd⟩
  · rw [objDecls_hex] at hd; simp at hd; exact ⟨_, by simp, rfl, hd⟩
  · rw [objDecls_buf] at hd; simp at hd; exact ⟨_, by simp, rfl, hd⟩
  · rw [objDecls_putchar] at hd; cases hd
  · rw [objDecls_mt] at hd; cases hd
  · rw [objDecls_cr] at hd; cases hd
  · rw [objDecls_ph] at hd; cases hd
  · rw [objDecls_main] at hd; cases hd

/-- The statics' initialisers hold no scalar to evaluate: `check`'s and
`hex`'s are strings, `table` and `buf` have none. -/
theorem staticScalars_statics {name : String} (hn : name ∈ statics) {i} (hi : (staticDef name).init = some i) :
    staticScalars i.typed = [] := by
  simp only [statics, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · have h : (staticDef "table").init = none := by rfl
    rw [h] at hi; cases hi
  · have h : (match (staticDef "check").init with | some i => staticScalars i.typed | none => []) = [] := by rfl
    rw [hi] at h; exact h
  · have h : (match (staticDef "hex").init with | some i => staticScalars i.typed | none => []) = [] := by rfl
    rw [hi] at h; exact h
  · have h : (staticDef "buf").init = none := by rfl
    rw [h] at hi; cases hi

/-- The startup is defined: the statics' initialisers hold no address
(`noInitAddrs_addr`) and no expression to evaluate. -/
theorem startupOK (m : Mem) : StartupOK (linked o) m := by
  refine ⟨fun s hs d hd i hi sym off hm => ?_, fun s hs d hd i hi e he => ?_⟩
  · exact absurd hm (noInitAddrs_addr (noInitAddrs_linked o) hs hd hi)
  · obtain ⟨name, hn, rfl, rfl⟩ := objDefs_cases o hs hd
    rw [staticScalars_statics hn hi] at he; cases he

theorem objSize_statics {name : String} (hn : name ∈ statics) :
    ∃ n, objSize (linked o).target ((linked o).comps 0) (staticDef name).type.ty = some n ∧
      ∃ bs, initBytes (linked o) 0 (staticDef name) n = some bs ∧ bs.length = n := by
  simp only [statics, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact ⟨_, objSize_table o, _, initBytes_table o, List.length_replicate⟩
  · exact ⟨_, objSize_check o, _, initBytes_check o, rfl⟩
  · exact ⟨_, objSize_hex o, _, initBytes_hex o, rfl⟩
  · exact ⟨_, objSize_buf o, _, initBytes_buf o, List.length_replicate⟩

/-- **The unit links** (`C.Linked.WF`): it defines `table`, `check`,
`hex`, `buf`, `make_table`, `crc32`, `print_hex` and `main` once each,
declares `putchar`, and its modeled declarations of `L.syms` carry no
symbol attributes but a visibility (`noObjAttrs`, `noFunAttrs`; the
system headers' declarations of other names, such as glibc's
`__nothrow__`, are not among them). -/
theorem linked_wf : (linked o).WF where
  target := by
    intro P hP; rw [linked_units] at hP; simp only [List.mem_singleton] at hP; subst hP; rfl
  oneDef := by
    intro s hs
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [objDefs_table, objDefs_check, objDefs_hex, objDefs_buf, objDefs_putchar, objDefs_mt, objDefs_cr,
        objDefs_ph, objDefs_main, funDefs_table, funDefs_check, funDefs_hex, funDefs_buf, funDefs_putchar,
        funDefs_mt, funDefs_cr, funDefs_ph, funDefs_main]
  oneKind := by
    intro s hs
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [objDecls_putchar, objDecls_mt, objDecls_cr, objDecls_ph, objDecls_main, funDecls_table,
        funDecls_check, funDecls_hex, funDecls_buf]
  sameObjType := by
    intro s hs d hd d' hd'
    obtain ⟨name, hn, rfl, rfl⟩ := objDecls_cases o hs hd
    obtain ⟨name', -, e, rfl⟩ := objDecls_cases o hs hd'
    cases e
    simp only [statics, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> exact ⟨rfl, Linked.compatTy_none rfl⟩
  sameFunType := by
    intro s hs d hd d' hd'
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [funDecls_table, funDecls_check, funDecls_hex, funDecls_buf, funDecls_putchar, funDecls_mt,
        funDecls_cr, funDecls_ph, funDecls_main, List.mem_singleton, List.not_mem_nil] at hd hd' <;>
      subst hd hd' <;> exact Linked.compatTy_none rfl
  knrProto := by
    intro s hs d hd hk
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [funDefs_table, funDefs_check, funDefs_hex, funDefs_buf, funDefs_putchar, funDefs_mt,
        funDefs_cr, funDefs_ph, funDefs_main, List.mem_singleton, List.not_mem_nil] at hd <;>
      subst hd <;> (exfalso; rcases hk with h | h <;> revert h <;> decide)
  localDef := by
    intro s hs hu
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [objDefs_table, funDefs_table]; rfl
    · rw [objDefs_check, funDefs_check]; rfl
    · rw [objDefs_hex, funDefs_hex]; rfl
    · rw [objDefs_buf, funDefs_buf]; rfl
    · cases hu
    · rw [objDefs_mt, funDefs_mt]; rfl
    · rw [objDefs_cr, funDefs_cr]; rfl
    · rw [objDefs_ph, funDefs_ph]; rfl
    · cases hu
  objTypes := by
    intro s hs d hd _
    refine .inl ?_
    obtain ⟨name, hn, rfl, rfl⟩ := objDecls_cases o hs hd
    obtain ⟨n, hsz, -⟩ := objSize_statics o hn
    rw [hsz]; rfl
  elemDiv := by
    intro s hs d hd _ _ _ e _ he _
    refine absurd he (VerifiedCC.C.incElemSize_ne_some ?_)
    obtain ⟨name, hn, rfl, rfl⟩ := objDecls_cases o hs hd
    obtain ⟨n, hsz, -⟩ := objSize_statics o hn
    rw [hsz]; rfl
  envSized := by
    intro s hs _ d hd _
    obtain ⟨name, hn, rfl, rfl⟩ := objDecls_cases o hs hd
    obtain ⟨n, hsz, -⟩ := objSize_statics o hn
    rw [hsz]; rfl
  volSized := by
    intro s hs d hd _ he
    refine absurd he (VerifiedCC.C.not_incElem ?_)
    obtain ⟨name, hn, rfl, rfl⟩ := objDecls_cases o hs hd
    obtain ⟨n, hsz, -⟩ := objSize_statics o hn
    rw [hsz]; rfl
  defTypes := by
    intro s hs d hd
    obtain ⟨name, hn, rfl, rfl⟩ := objDefs_cases o hs hd
    obtain ⟨n, hsz, -⟩ := objSize_statics o hn
    rw [hsz]; rfl
  sameSize := by
    intro s hs d hd d' hd' n n' h h'
    obtain ⟨name, -, rfl, rfl⟩ := objDecls_cases o hs hd
    obtain ⟨name', -, e, rfl⟩ := objDecls_cases o hs hd'
    cases e
    rw [h] at h'; cases h'; rfl
  tlsAgree := by
    intro s hs d hd d' hd'
    obtain ⟨name, -, rfl, rfl⟩ := objDecls_cases o hs hd
    obtain ⟨name', -, e, rfl⟩ := objDecls_cases o hs hd'
    cases e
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
    obtain ⟨name, hn, rfl, rfl⟩ := objDecls_cases o hs hd
    simp only [statics, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> rfl
  noFunAttrs := by
    intro s hs d hd
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [funDecls_table, funDecls_check, funDecls_hex, funDecls_buf, funDecls_putchar, funDecls_mt,
        funDecls_cr, funDecls_ph, funDecls_main, List.mem_singleton, List.not_mem_nil] at hd <;>
      subst hd <;> rfl
  visDef := by
    intro s hs hu hv
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases hu
    · cases hu
    · cases hu
    · cases hu
    · rw [objDecls_putchar, funDecls_putchar] at hv
      simp [show pcDecl.attrs.visibility = none from rfl] at hv
    · cases hu
    · cases hu
    · cases hu
    · exact .inr (by rw [funDefs_main]; simp)
  noInlineOnly := by
    intro s hs d hd
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [funDecls_table, funDecls_check, funDecls_hex, funDecls_buf, funDecls_putchar, funDecls_mt,
        funDecls_cr, funDecls_ph, funDecls_main, List.mem_singleton, List.not_mem_nil] at hd <;>
      subst hd <;> decide
  alignDef := by
    intro s hs d hd d' hd'
    obtain ⟨name, hn, rfl, rfl⟩ := objDefs_cases o hs hd
    obtain ⟨name', -, e, rfl⟩ := objDecls_cases o hs hd'
    cases e
    exact Nat.dvd_refl _
  initOK := by
    intro s hs d hd n hn
    obtain ⟨name, hname, rfl, rfl⟩ := objDefs_cases o hs hd
    obtain ⟨n', hsz, bs, hbs, hl⟩ := objSize_statics o hname
    rw [hsz] at hn; cases hn
    exact ⟨bs, hbs, hl⟩
  commons := by
    intro s hs d hd hc
    obtain ⟨name, hn, rfl, rfl⟩ := objDecls_cases o hs hd
    simp only [statics, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> exact absurd hc (by decide)
  noreturnNames := by rw [Linked.noreturnNamesOK, linked_units]; decide

/-- **The definitions with external linkage**: `putchar` has none in
the unit, and `main`'s is the unit's. -/
theorem funDefIn_ext {u : Nat} {s : Sym} (hs : s ∈ (linked o).syms) (hu : s.unit = none) {d : FunctionDecl}
    {body : FunctionBody} (h : (linked o).funDefIn u s.name = some (d, body)) :
    u = 0 ∧ d = mainDecl ∧ body = mainBody := by
  cases u with
  | succ u => unfold Linked.funDefIn at h; rw [linked_units] at h; simp at h
  | zero =>
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try cases hu
    · have e : (linked o).funDefIn 0 "putchar" = none := by rfl
      rw [e] at h; cases h
    · have e : (linked o).funDefIn 0 "main" = some (mainDecl, mainBody) := by rfl
      rw [e] at h; cases h; exact ⟨rfl, rfl, rfl⟩

theorem blocks_eq : (linked o).syms.length + (linked o).strs.length = 9 := by rw [linked_syms, linked_strs]; rfl

end

/-! ### The startup memory and `main`'s entry -/

section
variable {o : Compile.Opts} {m : Mem}

/-- **A startup memory is one the proofs start from**, with recorded
comparisons `cs` that name only the startup blocks of the unit's symbols
and leave a placement (the image's placement facts, `Main.pin`):
`Logic.memOK_initMem`, since the statics' initialisers hold no
address. -/
theorem memOK_start (hm : InitMem (linked o) m) {cs : List PlaceCon} (hcs : ∀ c ∈ cs, PtrBelow 9 c.p ∧ PtrBelow 9 c.q)
    (hpl : ∃ pl, Consistent { m with constraints := cs } pl) : MemOK { m with constraints := cs } :=
  memOK_initMem hm (noInitAddrs_linked o) (by rw [blocks_eq]; exact hcs) hpl

end

/-- The bytes of `check`: byte `k` of `ckBytes` is the code of the `k`th
character of `"123456789"`, which reads back as itself. -/
theorem ckBytes_byte : ∀ k (hk : k < 9), ckBytes.getD k .undef = .int (BitVec.ofNat 8 (checkBytes[k]'(by
    rw [checkBytes_length]; exact hk))) ∧
    intOfBytes false [BitVec.ofNat 8 (checkBytes[k]'(by rw [checkBytes_length]; exact hk))] =
      ((checkBytes[k]'(by rw [checkBytes_length]; exact hk) : Nat) : Int) ∧
    checkBytes[k]'(by rw [checkBytes_length]; exact hk) < 256 := by
  decide

section
variable {o : Compile.Opts} {A : Nat → Prop} {m : Mem} {cs : List PlaceCon} {ops : List EnvOp} {m₁ : Mem}
  (hm : InitMem (linked o) m) (hok : MemOK { m with constraints := cs })
  (hops : Mem.EnvOps A { m with constraints := cs } ops m₁) (hr : Libc.NoReads ops)
include hm hok hops hr

omit hok in
/-- **The environment calls in only to `main`**: a definition it can
call in to is that of a symbol with external linkage
(`Top.callIn_ext_after`), and `main` is the only one defined. -/
theorem callIn_main {fa u : Nat} {d : FunctionDecl} {body : FunctionBody}
    (ht : CallInTarget (linked o) m₁ fa u d body) : u = 0 ∧ d = mainDecl ∧ body = mainBody := by
  obtain ⟨s, hs, hu, h⟩ := Top.callIn_ext_after hm (noInitAddrs_linked o) hops hr ht
  exact funDefIn_ext o hs hu h

omit hm in
/-- **A writable static at `main`'s entry**: as at startup. -/
theorem arrBlk_after {b n : Nat} {name : String} {bs : List AByte}
    (hi : ∃ blk, m.blocks b = some blk ∧ InitObj (staticDef name) n bs blk ∧ blk.kind = .object true ∧
      blk.align = 16 ∧ blk.shared = false ∧ blockConstFree blk = true) : ArrBlk b n m₁ := by
  obtain ⟨blk, hb, hi, hk, hal, hsh, hcf⟩ := hi
  exact ⟨blk, Top.keep_after hok hops hr hb (.inr hsh) (by rw [hi.owner]; simp), hi.alive, hk, hi.size, hal, hi.vol,
    hsh, hcf⟩

/-- **The memory at `main`'s entry**: the environment's operations on a
startup memory before the call in leave `main`'s precondition. -/
theorem mainPre_start : MPre (linked o) (Common.env A) 0 ids m₁ := by
  obtain ⟨blkh, hbh, hih, hkh, hshh⟩ := init_hex hm
  obtain ⟨blkc, hbc, hic, hkc, hshc⟩ := init_check hm
  have hbc₁ := Top.keep_after hok hops hr hbc (.inr hshc) (by rw [hic.owner]; simp)
  have hobj : blkc.isObject = true := by simp [Block.isObject, hkc]
  refine ⟨Top.extInv_after hm hok hops hr,
    Top.extBlock_after hm hok hops hr (b := 4) (by rw [linked_syms]; rfl) (by rfl) (funDefs_putchar o),
    Top.defBlock_after hm hok hops hr (b := 7) (by rw [linked_syms]; rfl) (by rfl) (funDefs_ph o),
    Top.defBlock_after hm hok hops hr (b := 6) (by rw [linked_syms]; rfl) (by rfl) (funDefs_cr o),
    Top.defBlock_after hm hok hops hr (b := 5) (by rw [linked_syms]; rfl) (by rfl) (funDefs_mt o),
    hxTable_of (Top.keep_after hok hops hr hbh (.inr hshh) (by rw [hih.owner]; simp)) hih.alive
      (by simp [Block.isObject, hkh]) hih.size hih.vol (fun d _ => hih.contents d),
    arrBlk_after hok hops hr (init_table hm), arrBlk_after hok hops hr (init_buf hm), ⟨⟨blkc, hbc₁, hic.alive,
      hobj, by rw [hic.size, checkBytes_length]; decide⟩, fun k hk => ?_⟩,
    ⟨blkc, hbc₁, hic.alive, hobj, by rw [hic.size]; exact Nat.le_refl _, Nat.one_dvd _⟩, ?_⟩
  · have hk9 : k < 9 := by rw [checkBytes_length] at hk; exact hk
    obtain ⟨h1, h2, h3⟩ := ckBytes_byte k hk9
    refine ⟨h3, ?_⟩
    show cellValAt m₁ 1 k 1 false 1 = _
    rw [cellValAt_oneByte hbc₁ hic.alive hobj (by rw [hic.size]; omega) hic.vol (by rw [hic.contents]; exact h1), h2]
  · have := Top.next_after hm hok hops hr; rw [blocks_eq] at this; exact this
end

end TrackerTheorems.Crc32
