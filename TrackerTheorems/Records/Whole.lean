/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.DeclType
import TrackerTheorems.Records.Main
import TrackerTheorems.Records.Start
import TrackerTheorems.Top.Startup
import TrackerTheorems.Says
import TrackerTheorems.Logic.Compat

/-!
# records: the link and the memory at `main`'s entry

The facts of the linked unit (`linked o`) the proofs of the functions
assume (`CkLink`, `HexLink`), computed: its symbols are `hex` (block 0,
the unit's private read-only table, `Start.lean`), `putchar`,
`bytes_of`, `checksum` and `main` (blocks 1 to 4), it has no separate
string-literal blocks (`hex`'s quoted initialiser is `hex`'s own bytes),
its types naming `struct rec` are compatible with themselves
(`compat_rec`: the structure matches itself, `rec_match`, C17 6.2.7p1),
and `main` is its only definition with no parameters, the only one the
environment can call in with none (`funDefIn_main`). The source link is
well formed (`linked_wf`), and its startup is defined (`startupOK`:
`hex`'s initialiser is a string, which holds no address and no
expression to evaluate). A startup memory is one the proofs start from
(`memOK_start`, by the generic `Logic.memOK_initMem`), and the
environment's operations before the call in, which make no reads of
modeled memory (`Libc.NoReads`, with the other `EnvOps` premises), leave
`main`'s precondition (`MainPre`, `mainPre_start`): any fixed
definition of `putchar` one the calls agree with (`ExtInv`; at the
actual startup none is fixed), the blocks of `bytes_of`, `checksum` and `putchar`
alive, `hex`'s block as at startup (`init_hex`; neither writable nor
shared, so the environment writes none of it, and owned by the unit, so
it frees none of it: kept, `Top.keep_after`), so holding the digits (`hxTable`),
and the next block id past the symbols'.
-/

namespace TrackerTheorems.Records

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast

/-- `putchar`'s declaration (`<stdio.h>`). -/
def pcDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "putchar")).get!

section
variable (o : Compile.Opts)

theorem linked_units : (linked o).units = [program] := rfl

theorem objDecls_hex : (linked o).objDecls ⟨some 0, "hex"⟩ = [(0, staticDef "hex")] := by rfl
theorem objDecls_putchar : (linked o).objDecls ⟨none, "putchar"⟩ = [] := by rfl
theorem objDecls_bo : (linked o).objDecls ⟨some 0, "bytes_of"⟩ = [] := by rfl
theorem objDecls_ck : (linked o).objDecls ⟨some 0, "checksum"⟩ = [] := by rfl
theorem objDecls_main : (linked o).objDecls ⟨none, "main"⟩ = [] := by rfl

theorem objDefs_putchar : (linked o).objDefs ⟨none, "putchar"⟩ = [] := by rfl
theorem objDefs_bo : (linked o).objDefs ⟨some 0, "bytes_of"⟩ = [] := by rfl
theorem objDefs_ck : (linked o).objDefs ⟨some 0, "checksum"⟩ = [] := by rfl
theorem objDefs_main : (linked o).objDefs ⟨none, "main"⟩ = [] := by rfl

theorem funDecls_putchar : (linked o).funDecls ⟨none, "putchar"⟩ = [(0, pcDecl)] := by rfl
theorem funDecls_bo : (linked o).funDecls ⟨some 0, "bytes_of"⟩ = [(0, boDecl)] := by rfl
theorem funDecls_ck : (linked o).funDecls ⟨some 0, "checksum"⟩ = [(0, ckDecl)] := by rfl
theorem funDecls_main : (linked o).funDecls ⟨none, "main"⟩ = [(0, mainDecl)] := by rfl

theorem funDefs_hex : (linked o).funDefs ⟨some 0, "hex"⟩ = [] := by rfl
theorem funDefs_putchar : (linked o).funDefs ⟨none, "putchar"⟩ = [] := by rfl
theorem funDefs_bo : (linked o).funDefs ⟨some 0, "bytes_of"⟩ = [(0, boDecl, boBody)] := by rfl
theorem funDefs_ck : (linked o).funDefs ⟨some 0, "checksum"⟩ = [(0, ckDecl, ckBody)] := by rfl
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

/-- `struct rec` (entry 10), the unit's one structure type of its own,
matches itself (C17 6.2.7p1). -/
theorem rec_match : ∀ a ∈ [10], ∃ c, ((linked o).comps 0)[a]? = some c ∧
    CompMatch (selfRel [10]) ((linked o).enumRel 0 0) c c := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha
  refine ⟨_, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, ?_⟩⟩
  exact ⟨rfl, by rfl⟩

/-- A successful comparison `tyCompatIn` of types `t₁` and `t₂` of the
unit under the relation `selfRel [10]`, which matches `struct rec` (10)
to itself, gives `Linked.CompatTy` (`Linked.compatTy_self`): `t₁` and
`t₂` may differ, as `struct rec[]` and `struct rec[6]` do (C17
6.7.6.2p6). -/
theorem compat_rec {t₁ t₂ : CType} (h : tyCompatIn (selfRel [10]) ((linked o).enumRel 0 0) t₁ t₂ = true) :
    (linked o).CompatTy 0 0 t₁ t₂ :=
  Linked.compatTy_self [10] (rec_match o) h

/-- **What the proof of `checksum` assumes of the link.** -/
theorem link_ck : CkLink (linked o) 0 2 where
  target := rfl
  prog := rfl
  comps := rfl
  defnBo := by rfl
  defnCk := by rfl
  compatBo := compat_rec o rfl
  compatCk := compat_rec o rfl
  argCompatP := compat_rec o rfl
  argCompatI := Linked.compatTy_none rfl
  resolveBo := by rfl

theorem resolve_ck : (linked o).resolve 0 "checksum" = some 3 := by rfl

/-- **What the proof of the hexadecimal loop assumes of the link**, in
the environment `Common.env A`. -/
theorem link_hex (A : Nat → Prop) : HexLink (linked o) (Common.env A) 0 1 0 where
  target := rfl
  hex := ⟨program, staticDef "hex", rfl, rfl, rfl⟩
  resolvePc := by rfl
  resolveHex := by rfl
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
    s = ⟨some 0, "hex"⟩ ∨ s = ⟨none, "putchar"⟩ ∨ s = ⟨some 0, "bytes_of"⟩ ∨ s = ⟨some 0, "checksum"⟩ ∨
      s = ⟨none, "main"⟩ := by
  rw [linked_syms] at h; simpa using h

/-- The objects' definitions: `hex`'s, with its declaration. -/
theorem objDefs_cases {s : Sym} (hs : s ∈ (linked o).syms) {d : Nat × GlobalVar} (hd : d ∈ (linked o).objDefs s) :
    s = ⟨some 0, "hex"⟩ ∧ d = (0, staticDef "hex") := by
  rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl
  · rw [objDefs_hex] at hd; simp at hd; exact ⟨rfl, hd⟩
  · rw [objDefs_putchar] at hd; cases hd
  · rw [objDefs_bo] at hd; cases hd
  · rw [objDefs_ck] at hd; cases hd
  · rw [objDefs_main] at hd; cases hd

/-- The objects' declarations: `hex`'s. -/
theorem objDecls_cases {s : Sym} (hs : s ∈ (linked o).syms) {d : Nat × GlobalVar} (hd : d ∈ (linked o).objDecls s) :
    s = ⟨some 0, "hex"⟩ ∧ d = (0, staticDef "hex") := by
  rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl
  · rw [objDecls_hex] at hd; simp at hd; exact ⟨rfl, hd⟩
  · rw [objDecls_putchar] at hd; cases hd
  · rw [objDecls_bo] at hd; cases hd
  · rw [objDecls_ck] at hd; cases hd
  · rw [objDecls_main] at hd; cases hd

theorem staticScalars_hex {i} (hi : (staticDef "hex").init = some i) : staticScalars i.typed = [] := by
  have h : (match (staticDef "hex").init with | some i => staticScalars i.typed | none => []) = [] := by rfl
  rw [hi] at h; exact h

/-- The startup is defined: `hex`'s initialiser holds no address
(`noInitAddrs_addr`) and no expression to evaluate (it is a string). -/
theorem startupOK (m : Mem) : StartupOK (linked o) m := by
  refine ⟨fun s hs d hd i hi sym off hm => ?_, fun s hs d hd i hi e he => ?_⟩
  · exact absurd hm (noInitAddrs_addr (noInitAddrs_linked o) hs hd hi)
  · obtain ⟨rfl, rfl⟩ := objDefs_cases o hs hd
    rw [staticScalars_hex hi] at he; cases he

/-- **The unit links** (`C.Linked.WF`): it defines `hex`,
`bytes_of`, `checksum` and `main` once each, declares `putchar`, and its modeled declarations
of `L.syms` carry no symbol attributes but a visibility (`noObjAttrs`,
`noFunAttrs`; the system headers' declarations of other names, such as
glibc's `__nothrow__`, are not among them). -/
theorem linked_wf : (linked o).WF where
  target := by
    intro P hP; rw [linked_units] at hP; simp only [List.mem_singleton] at hP; subst hP; rfl
  oneDef := by
    intro s hs
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl <;>
      simp [objDefs_hex, objDefs_putchar, objDefs_bo, objDefs_ck, objDefs_main, funDefs_hex, funDefs_putchar,
        funDefs_bo, funDefs_ck, funDefs_main]
  oneKind := by
    intro s hs
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl <;>
      simp [objDecls_putchar, objDecls_bo, objDecls_ck, objDecls_main, funDecls_hex]
  sameObjType := by
    intro s hs d hd d' hd'
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    obtain ⟨-, rfl⟩ := objDecls_cases o hs hd'
    exact ⟨rfl, Linked.compatTy_none rfl⟩
  sameFunType := by
    intro s hs d hd d' hd'
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl <;>
      simp only [funDecls_hex, funDecls_putchar, funDecls_bo, funDecls_ck, funDecls_main,
        List.mem_singleton, List.not_mem_nil] at hd hd' <;>
      subst hd hd' <;> first | exact Linked.compatTy_none rfl | exact compat_rec o rfl
  knrProto := by
    intro s hs d hd hk
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl <;>
      simp only [funDefs_hex, funDefs_putchar, funDefs_bo, funDefs_ck, funDefs_main,
        List.mem_singleton, List.not_mem_nil] at hd <;>
      subst hd <;> (exfalso; rcases hk with h | h <;> revert h <;> decide)
  localDef := by
    intro s hs hu
    rcases mem_syms o hs with rfl | rfl | rfl | rfl | rfl
    · rw [objDefs_hex, funDefs_hex]; rfl
    · cases hu
    · rw [objDefs_bo, funDefs_bo]; rfl
    · rw [objDefs_ck, funDefs_ck]; rfl
    · cases hu
  objTypes := by
    intro s hs d hd _
    refine .inl ?_
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    exact (by rw [objSize_hex o]; rfl)
  elemDiv := by
    intro s hs d hd _ _ _ e _ he _
    refine absurd he (VerifiedCC.C.incElemSize_ne_some ?_)
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    exact (by rw [objSize_hex o]; rfl)
  envSized := by
    intro s hs _ d hd _
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    exact (by rw [objSize_hex o]; rfl)
  volSized := by
    intro s hs d hd _ he
    refine absurd he (VerifiedCC.C.not_incElem ?_)
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    exact (by rw [objSize_hex o]; rfl)
  defTypes := by
    intro s hs d hd
    obtain ⟨rfl, rfl⟩ := objDefs_cases o hs hd
    rw [objSize_hex o]; rfl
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
      simp only [funDecls_hex, funDecls_putchar, funDecls_bo, funDecls_ck, funDecls_main,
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
      simp only [funDecls_hex, funDecls_putchar, funDecls_bo, funDecls_ck, funDecls_main,
        List.mem_singleton, List.not_mem_nil] at hd <;>
      subst hd <;> decide
  alignDef := by
    intro s hs d hd d' hd'
    obtain ⟨rfl, rfl⟩ := objDefs_cases o hs hd
    rw [objDecls_hex] at hd'; simp at hd'; subst hd'
    exact Nat.dvd_refl _
  initOK := by
    intro s hs d hd n hn
    obtain ⟨rfl, rfl⟩ := objDefs_cases o hs hd
    rw [objSize_hex o] at hn; cases hn
    exact ⟨_, initBytes_hex o, rfl⟩
  commons := by
    intro s hs d hd hc
    obtain ⟨rfl, rfl⟩ := objDecls_cases o hs hd
    have : (staticDef "hex").common = false := by rfl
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
`Logic.memOK_initMem`, since `hex`'s initialiser holds no address. -/
theorem memOK_start (hm : InitMem (linked o) m) {cs : List PlaceCon} (hcs : ∀ c ∈ cs, PtrBelow 5 c.p ∧ PtrBelow 5 c.q)
    (hpl : ∃ pl, Consistent { m with constraints := cs } pl) : MemOK { m with constraints := cs } :=
  memOK_initMem hm (noInitAddrs_linked o) (by rw [blocks_eq]; exact hcs) hpl

end

/-- **`main`'s precondition at its entry**: any fixed definition of
`putchar` one the calls agree with (`ExtInv`, which admits a compatible
definition already fixed), the blocks of `bytes_of`, `checksum` and `putchar` alive, `hex`'s
holding the digits, and the next block id past the symbols'. -/
def MainPre (o : Compile.Opts) (A : Nat → Prop) (m : Mem) : Prop :=
  ExtInv (linked o) (Common.env A) 0 hxPcFty m ∧ BoBlock 0 2 m ∧ CkBlock 0 3 m ∧ PcBlock 1 m ∧ hxTable 0 m ∧
    5 ≤ m.next

/-- **`hex`'s block at `main`'s entry** holds the digits (`hxTable`,
which constrains the block's reads and its 16 digit bytes, not the
terminating null `hex[16]`): the proof shows the block is the startup one
(`init_hex`), kept whole, since the environment's operations before the
call in, which make no reads of modeled memory (`Libc.NoReads`), keep a
block that is neither writable nor shared (no environment write) and
that the unit owns (no environment free; `Top.keep_after`). -/
theorem hexTable_after {o : Compile.Opts} {A : Nat → Prop} {m : Mem} {cs : List PlaceCon} {ops : List EnvOp}
    {m₁ : Mem} (hm : InitMem (linked o) m) (hok : MemOK { m with constraints := cs })
    (hops : Mem.EnvOps A { m with constraints := cs } ops m₁) (hr : Libc.NoReads ops) : hxTable 0 m₁ := by
  obtain ⟨blk, hb, hi, -, hk, -, hsh, -⟩ := init_hex hm
  exact hxTable_of (Top.keep_after hok hops hr hb (.inr hsh) (by rw [hi.owner]; simp)) hi.alive
    (by simp [Block.isObject, hk]) hi.size hi.vol (fun d _ => hi.contents d)

/-- **The memory at `main`'s entry**: the environment's operations on a
startup memory before the call in leave `main`'s precondition. -/
theorem mainPre_start {o : Compile.Opts} {A : Nat → Prop} {m : Mem} {cs : List PlaceCon} {ops : List EnvOp} {m₁ : Mem}
    (hm : InitMem (linked o) m) (hok : MemOK { m with constraints := cs })
    (hops : Mem.EnvOps A { m with constraints := cs } ops m₁) (hr : Libc.NoReads ops) : MainPre o A m₁ := by
  refine ⟨Top.extInv_after hm hok hops hr,
    Top.defBlock_after hm hok hops hr (b := 2) (by rw [linked_syms]; rfl) (by rfl) (funDefs_bo o),
    Top.defBlock_after hm hok hops hr (b := 3) (by rw [linked_syms]; rfl) (by rfl) (funDefs_ck o),
    Top.extBlock_after hm hok hops hr (b := 1) (by rw [linked_syms]; rfl) (by rfl) (funDefs_putchar o),
    hexTable_after hm hok hops hr, ?_⟩
  have := Top.next_after hm hok hops hr; rw [blocks_eq] at this; exact this

end TrackerTheorems.Records
