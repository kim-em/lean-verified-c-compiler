/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Fib.Main
import TrackerTheorems.Fib.Spec
import TrackerTheorems.Logic.Top
import TrackerTheorems.Says

/-!
# fib: the link and its startup memory

The facts of the linked unit (`linked o`) the proofs of the functions
assume (`Link`, `PLink`), computed: its symbols are `putchar`, `fib`,
`print_ulong` and `main` (blocks 0 to 3), it has no objects and no
string literals, and `main` is its only definition with no parameters,
the only one the environment can call in with none (`funDefIn_main`).
A startup memory of the link (`C.InitMem`) has the startup the program
needs (`StartupOK`, `startupOK`), holds the functions' blocks and the
environment's own static storage only, and is one the proofs start
from (`memOK_start`), also with the image's placement facts recorded
(`Main.pin`, `pins_below`).
-/

namespace TrackerTheorems.Fib

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast

/-- `putchar`'s declaration (`<stdio.h>`). -/
def pcDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "putchar")).get!

section
variable (o : Compile.Opts)

theorem linked_units : (linked o).units = [program] := rfl

theorem linked_syms :
    (linked o).syms = [⟨none, "putchar"⟩, ⟨some 0, "fib"⟩, ⟨some 0, "print_ulong"⟩, ⟨none, "main"⟩] := by rfl

theorem linked_strs : (linked o).strs = [] := by rfl

theorem objDecls_nil : ∀ s ∈ (linked o).syms, (linked o).objDecls s = [] := by
  have h : (linked o).syms.all (fun s => ((linked o).objDecls s).isEmpty) = true := by rfl
  intro s hs
  exact List.isEmpty_iff.1 (List.all_eq_true.1 h s hs)

theorem funDecls_putchar : (linked o).funDecls ⟨none, "putchar"⟩ = [(0, pcDecl)] := by rfl

theorem pcDecl_type : pcDecl.type = pcFty := by rfl

theorem pcDecl_noreturn : pcDecl.noreturn = false := by rfl

theorem funDefs_putchar : (linked o).funDefs ⟨none, "putchar"⟩ = [] := by rfl

theorem funDefs_fib : (linked o).funDefs ⟨some 0, "fib"⟩ = [(0, fibDecl, fibBody)] := by rfl

theorem funDefs_pu : (linked o).funDefs ⟨some 0, "print_ulong"⟩ = [(0, puDecl, puBody)] := by rfl

theorem mainBody_params : mainBody.params.toList = [] := by rfl

theorem mainBody_vol : hasVolParam mainBody = false := by rfl

theorem mainDecl_noreturn : ¬ (linked o).NoreturnFn mainDecl := by
  have h₁ : mainDecl.noreturn = false := by rfl
  have h₂ : (linked o).funDecls ⟨none, mainDecl.symbol⟩ = [(0, mainDecl)] := by rfl
  rintro (h | ⟨-, h⟩)
  · rw [h₁] at h; cases h
  · rw [h₂] at h; simp [h₁] at h

/-- Every block the unit names is a symbol's: there are no string
literals. -/
theorem resolve_lt {u : Nat} {s : String} {b : BlockId} (h : (linked o).resolve u s = some b) : b < 4 := by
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

/-- **What the proof of `fib` assumes of the link.** -/
theorem link_fib : Link (linked o) 0 1 4 :=
  ⟨rfl, rfl, Linked.compatTy_none rfl, Linked.compatTy_none rfl, rfl, fun _ _ h => resolve_lt o h⟩

/-- **What the proof of `print_ulong` assumes of the link**, in the
environment `Common.env A`. -/
theorem link_pu (A : Nat → Prop) : PLink (linked o) (Common.env A) 0 2 0 where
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

/-- The startup is defined: the unit has no objects. -/
theorem startupOK (m : Mem) : StartupOK (linked o) m := by
  have h : ∀ s ∈ (linked o).syms, (linked o).objDefs s = [] := fun s hs => by
    unfold Linked.objDefs; rw [objDecls_nil o s hs]; rfl
  exact ⟨fun s hs d hd => (by rw [h s hs] at hd; cases hd), fun s hs d hd => (by rw [h s hs] at hd; cases hd)⟩

theorem mem_syms {s : Sym} (h : s ∈ (linked o).syms) :
    s = ⟨none, "putchar"⟩ ∨ s = ⟨some 0, "fib"⟩ ∨ s = ⟨some 0, "print_ulong"⟩ ∨ s = ⟨none, "main"⟩ := by
  rw [linked_syms] at h; simpa using h

theorem funDecls_fib : (linked o).funDecls ⟨some 0, "fib"⟩ = [(0, fibDecl)] := by rfl
theorem funDecls_pu : (linked o).funDecls ⟨some 0, "print_ulong"⟩ = [(0, puDecl)] := by rfl
theorem funDecls_main : (linked o).funDecls ⟨none, "main"⟩ = [(0, mainDecl)] := by rfl
theorem funDefs_main : (linked o).funDefs ⟨none, "main"⟩ = [(0, mainDecl, mainBody)] := by rfl

theorem objDefs_nil {s : Sym} (hs : s ∈ (linked o).syms) : (linked o).objDefs s = [] := by
  unfold Linked.objDefs; rw [objDecls_nil o s hs]; rfl

/-- **The unit links** (`C.Linked.WF`): it defines `fib`, `print_ulong`
and `main` once each, declares `putchar`, and has no objects of its own
and no attributes. -/
theorem linked_wf : (linked o).WF where
  target := by
    intro P hP; rw [linked_units] at hP; simp only [List.mem_singleton] at hP; subst hP; rfl
  oneDef := by
    intro s hs; rw [objDefs_nil o hs]
    rcases mem_syms o hs with rfl | rfl | rfl | rfl <;>
      simp [funDefs_putchar, funDefs_fib, funDefs_pu, funDefs_main]
  oneKind := fun s hs => .inl (objDecls_nil o s hs)
  sameObjType := by intro s hs d hd; rw [objDecls_nil o s hs] at hd; cases hd
  sameFunType := by
    intro s hs d hd d' hd'
    rcases mem_syms o hs with rfl | rfl | rfl | rfl <;>
      simp only [funDecls_putchar, funDecls_fib, funDecls_pu, funDecls_main, List.mem_singleton] at hd hd' <;>
      subst hd hd' <;> exact Linked.compatTy_none rfl
  knrProto := by
    intro s hs d hd hk
    rcases mem_syms o hs with rfl | rfl | rfl | rfl <;>
      simp only [funDefs_putchar, funDefs_fib, funDefs_pu, funDefs_main, List.mem_singleton, List.not_mem_nil] at hd <;>
      subst hd <;> (exfalso; rcases hk with h | h <;> revert h <;> decide)
  localDef := by
    intro s hs hu
    rw [objDefs_nil o hs]
    rcases mem_syms o hs with rfl | rfl | rfl | rfl
    · cases hu
    · rw [funDefs_fib]; rfl
    · rw [funDefs_pu]; rfl
    · cases hu
  objTypes := by intro s hs d hd; rw [objDecls_nil o s hs] at hd; cases hd
  defTypes := by intro s hs d hd; rw [objDefs_nil o hs] at hd; cases hd
  sameSize := by intro s hs d hd; rw [objDecls_nil o s hs] at hd; cases hd
  tlsAgree := by intro s hs d hd; rw [objDecls_nil o s hs] at hd; cases hd
  tlsNoAddr := by intro s hs d hd; rw [objDefs_nil o hs] at hd; cases hd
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
  noObjAttrs := by intro s hs d hd; rw [objDecls_nil o s hs] at hd; cases hd
  noFunAttrs := by
    intro s hs d hd
    rcases mem_syms o hs with rfl | rfl | rfl | rfl <;>
      simp only [funDecls_putchar, funDecls_fib, funDecls_pu, funDecls_main, List.mem_singleton] at hd <;>
      subst hd <;> rfl
  visDef := by
    intro s hs hu hv
    rcases mem_syms o hs with rfl | rfl | rfl | rfl
    · rw [objDecls_nil o _ hs, funDecls_putchar] at hv
      simp [show pcDecl.attrs.visibility = none from rfl] at hv
    · cases hu
    · cases hu
    · exact .inr (by rw [funDefs_main]; simp)
  noInlineOnly := by
    intro s hs d hd
    rcases mem_syms o hs with rfl | rfl | rfl | rfl <;>
      simp only [funDecls_putchar, funDecls_fib, funDecls_pu, funDecls_main, List.mem_singleton] at hd <;>
      subst hd <;> decide
  alignDef := by intro s hs d hd; rw [objDefs_nil o hs] at hd; cases hd
  initOK := by intro s hs d hd; rw [objDefs_nil o hs] at hd; cases hd
  noreturnNames := by rw [Linked.noreturnNamesOK, linked_units]; decide

end

/-! ### The startup memory -/

section
variable {o : Compile.Opts} {m : Mem}

/-- A symbol's block at startup is its function's. -/
theorem init_sym (hm : InitMem (linked o) m) {b : Nat} {s : Sym} (hs : (linked o).syms[b]? = some s) :
    ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.died = none ∧ blk.size = 1 ∧ blk.isWritable = false ∧
      blk.owner ≠ .envHeap ∧ ((∃ u f body, (linked o).funDefs s = [(u, f, body)] ∧ blk.kind = .function (some u) s.name) ∨
        ((linked o).funDefs s = [] ∧ blk.kind = .function none s.name)) := by
  obtain ⟨blk, hb, hi, hal, -, hd⟩ := hm.blocks b s hs
  have hod := objDecls_nil o s (List.mem_of_getElem? hs)
  refine ⟨blk, hb, hal, hd, ?_⟩
  cases hi with
  | fnUnit hf hk ho hsz =>
    exact ⟨hsz, by simp [Block.isWritable, hk], by simp [ho], .inl ⟨_, _, _, hf, hk⟩⟩
  | fnEnv _ hf hk ho hsz =>
    exact ⟨hsz, by simp [Block.isWritable, hk], by simp [ho], .inr ⟨hf, hk⟩⟩
  | objUnit hd' => unfold Linked.objDefs at hd'; rw [hod] at hd'; cases hd'
  | objEnv hd' => rw [hod] at hd'; cases hd'

/-- **Every block at startup** is a function's, or the environment's own
static storage. -/
theorem init_block (hm : InitMem (linked o) m) {b : Nat} {blk : Block} (hb : m.blocks b = some blk) :
    (b < 4 ∧ blk.size = 1 ∧ blk.died = none) ∨ (4 ≤ b ∧ EnvStatic blk) := by
  have hlt : b < m.next := Nat.lt_of_not_le fun h => by rw [hm.noOther b h] at hb; cases hb
  by_cases h4 : b < 4
  · have hs : ∃ s, (linked o).syms[b]? = some s := by
      rw [linked_syms]; exact ⟨_, List.getElem?_eq_getElem (by simpa using h4)⟩
    obtain ⟨s, hs⟩ := hs
    obtain ⟨blk', hb', -, hd, hsz, -⟩ := init_sym hm hs
    rw [hb] at hb'; cases hb'
    exact .inl ⟨h4, hsz, hd⟩
  · obtain ⟨blk', hb', he⟩ := hm.envStatic b (by rw [linked_syms, linked_strs]; simpa using h4) hlt
    rw [hb] at hb'; cases hb'
    exact .inr ⟨by omega, he⟩

theorem init_died (hm : InitMem (linked o) m) {b : Nat} {blk : Block} (hb : m.blocks b = some blk) :
    blk.died = none := by
  rcases init_block hm hb with ⟨-, -, h⟩ | ⟨-, h⟩
  · exact h
  · exact h.2.2.2.2.1

/-- **A startup memory is one the proofs start from**, with recorded
comparisons `cs` that name only the startup blocks of the units' symbols
and leave a placement (the image's placement facts, `Main.pin`). -/
theorem memOK_start (hm : InitMem (linked o) m) {cs : List PlaceCon} (hcs : ∀ c ∈ cs, PtrBelow 4 c.p ∧ PtrBelow 4 c.q)
    (hpl : ∃ pl, Consistent { m with constraints := cs } pl) : MemOK { m with constraints := cs } := by
  have h4 : 4 ≤ m.next := by have := hm.next; rw [linked_syms, linked_strs] at this; simpa using this
  refine ⟨⟨hm.noOther, fun b blk hb _ => init_died hm hb, hpl⟩,
    fun b blk d hb hd => (by rw [init_died hm hb] at hd; cases hd),
    fun c hc => ⟨(hcs c hc).1.mono h4, (hcs c hc).2.mono h4⟩,
    fun b blk hb he => (by rw [← hm.exposedShared b blk hb]; exact he), ?_⟩
  intro b blk i p hb hsh hi hp b₀ hpb
  rcases init_block hm hb with ⟨-, hsz, -⟩ | ⟨-, hst⟩
  · omega
  · obtain ⟨hobj, hown, -⟩ := hst
    have hbytes := hm.envBytes b blk hb hown hobj
    -- The first byte of the pointer.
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
    · have hc : blk.contents i = .frag (.blk b' off) (i - j) := by
        have := congrArg (·[i - j]?) hg'
        simp only [Mem.getBytes, List.getElem?_map, List.getElem?_range (show i - j < 8 by omega)] at this
        simpa [show j + (i - j) = i by omega] using this
      rw [hc] at h0; injection h0 with h0; subst h0
      rcases hpb with ⟨o', ho⟩ | ⟨_, _, _, ho, _⟩ <;> cases ho
      refine ⟨tb, htb, (hm.sharedIff _ tb htb).2 ?_⟩
      rcases hown' with ⟨s, hs, hu⟩ | ho
      · exact .sym hs hu
      · exact .env htb ho

/-- The image's placement facts name only the startup blocks of the
units' symbols. -/
theorem pins_below (L : VerifiedCC.Target.Link.Linked) : ∀ c ∈ pins Target.x86_64_linux [(o, program)] L, PtrBelow 4 c.p ∧ PtrBelow 4 c.q := by
  intro c hc
  unfold pins at hc
  obtain ⟨⟨s, b⟩, hsb, hc⟩ := List.mem_filterMap.1 hc
  obtain ⟨l, -, hc⟩ := Option.bind_eq_some_iff.1 hc
  obtain ⟨a, -, hc⟩ := Option.bind_eq_some_iff.1 hc
  cases hc
  have hlt := (List.mem_zipIdx hsb).2.1
  rw [Linked.statics_length] at hlt
  refine ⟨?_, trivial⟩
  show b < 4
  have : (srcOf Target.x86_64_linux [(o, program)]).syms.length + (srcOf Target.x86_64_linux [(o, program)]).strs.length = 4 := by
    rw [linked_syms o, linked_strs o]; rfl
  omega
end

end TrackerTheorems.Fib
