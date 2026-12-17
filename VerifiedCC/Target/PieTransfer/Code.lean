/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.PieTransfer.Basic

/-!
# Our code, the boundary and the exports at a load bias (milestone 6)

docs/design/CODE-MODELS.md, section 5. The parts of
`PieTransfer.checkFile_nil_at` about code: the code the loader maps at a
bias is the file's code moved (`codeByte_shift`); every directive of our
code is in the moved image at its moved address (`codeDirOk_at`, by rule
1: our code's relocations are PC-relative, `S + β + A − (P + β) =
S + A − P`); the boundary's addresses (`boundary_at`) and the exports'
fetches (`exports_at`) move with the program. Nothing here is trusted.
-/

namespace VerifiedCC.Target.PieTransfer

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkCheck VerifiedCC.Target.ImageCheck

namespace Code

/-! ## The code bytes -/

theorem sectionAt_shift (R : RawImage) (β a : Nat) (h : β ≤ a) :
    (R.shift β).sectionAt a = (R.sectionAt (a - β)).map fun s => { s with addr := s.addr + β } := by
  simp only [RawImage.sectionAt, RawImage.shift, List.find?_map]
  congr 2
  funext s
  simp only [Function.comp_def]
  have hc : ({ s with addr := s.addr + β } : RawSection).Contains a ↔ s.Contains (a - β) := by
    simp only [RawSection.Contains]; constructor <;> intro h' <;> omega
  simp only [hc]

theorem sectionAt_shift_lt (R : RawImage) (β a : Nat) (h : a < β) : (R.shift β).sectionAt a = none := by
  simp only [RawImage.sectionAt, RawImage.shift, List.find?_eq_none, List.mem_map]
  rintro _ ⟨s, _, rfl⟩
  rw [decide_eq_true_iff]
  simp only [RawSection.Contains]
  omega

/-- **The moved image's code is the loader's** (`Elf.codeByteAt`). -/
theorem codeByte_shift (R : RawImage) (β a : Nat) : (R.shift β).codeByte a = Elf.codeByteAt R β a := by
  unfold Elf.codeByteAt
  by_cases h : a < β
  · simp [h, RawImage.codeByte, sectionAt_shift_lt R β a h]
  · simp only [h, ite_false, RawImage.codeByte, sectionAt_shift R β a (by omega)]
    cases R.sectionAt (a - β) with
    | none => rfl
    | some s =>
      simp only [Option.map_some, Option.bind_some, RawSection.byteAt]
      rw [show a - (s.addr + β) = a - β - s.addr by omega]

theorem codeByte_shift_add (R : RawImage) (β a : Nat) : (R.shift β).codeByte (a + β) = R.codeByte a := by
  rw [codeByte_shift]; unfold Elf.codeByteAt
  simp [show ¬ a + β < β by omega]

theorem bytesOf_shift (R : RawImage) (β a n : Nat) :
    bytesOf (R.shift β).codeByte (a + β) n = bytesOf R.codeByte a n := by
  unfold bytesOf
  congr 1
  funext i
  rw [show a + β + i = (a + i) + β by omega, codeByte_shift_add]

/-! ## Relocations that do not move -/

/-- A PC-relative fixup without modifier has the same value when its
symbols and its place move together. -/
theorem value_shift (sv : Label → Option Int) (pc β : Int) (f : X86Asm.Encode.Fixup)
    (R R' : SymModifier → Label → Option Int) (hp : f.kind.pcrel = true) (hm : f.kind.modifier? = none) :
    f.value (fun l => (sv l).map (· + β)) (pc + β) R' = f.value sv pc R := by
  unfold X86Asm.Encode.Fixup.value
  rw [hm]
  cases h : sv f.symbol with
  | none => simp [h]; rfl
  | some s =>
    simp [h, hp]
    rw [show s + β + f.addend - (pc + β + ↑f.offset) = s + f.addend - (pc + ↑f.offset) by omega]

theorem foldlM_shift (sv : Label → Option Int) (pc β : Int) (R R' : SymModifier → Label → Option Int) :
    ∀ (l : List X86Asm.Encode.Fixup) (bs : List UInt8), (∀ x ∈ l, x.kind.pcrel = true ∧ x.kind.modifier? = none) →
      l.foldlM (fun bs x => do
          return X86Asm.Encode.patch bs x.offset
            (X86Asm.Encode.leBytes x.kind.bytes (← x.value (fun l => (sv l).map (· + β)) (pc + β) R'))) bs =
        l.foldlM (fun bs x => do
          return X86Asm.Encode.patch bs x.offset (X86Asm.Encode.leBytes x.kind.bytes (← x.value sv pc R))) bs
  | [], _, _ => rfl
  | x :: xs, bs, h => by
    simp only [List.foldlM_cons]
    have hx := h x (by simp)
    rw [value_shift sv pc β x R R' hx.1 hx.2]
    cases x.value sv pc R with
    | error e => rfl
    | ok v => exact foldlM_shift sv pc β R R' xs _ (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem resolve_shift (sv : Label → Option Int) (pc β : Int) (fr : X86Asm.Encode.Fragment)
    (R R' : SymModifier → Label → Option Int)
    (h : ∀ x ∈ fr.fixups, x.kind.pcrel = true ∧ x.kind.modifier? = none) :
    fr.resolve (fun l => (sv l).map (· + β)) (pc + β) R' = fr.resolve sv pc R :=
  foldlM_shift sv pc β R R' fr.fixups fr.bytes h

/-- Rule 1 for one instruction: every encoding the check may match has
only PC-relative relocations. -/
def InstrPcrel (i : Instr) : Prop :=
  [X86Asm.Encode.BranchSize.near, .short].all (fun bs => match X86Asm.Encode.encode i bs with
    | .ok fr => fr.fixups.all (·.kind.pcrel)
    | .error _ => true) = true

theorem instrOkWith_shift (R : RawImage) (sv : Label → Option Int) (mv mv' : SymModifier → Label → Option Int)
    (β a n : Nat) (i : Instr) (hi : InstrPcrel i) :
    instrOkWith (R.shift β) (fun l => (sv l).map (· + (β : Int))) mv' (a + β) n i = instrOkWith R sv mv a n i := by
  unfold instrOkWith
  unfold InstrPcrel at hi
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hi
  congr 1
  funext bs
  have hb : ∀ fr, X86Asm.Encode.encode i bs = .ok fr → fr.fixups.all (·.kind.pcrel) = true := by
    intro fr he
    cases bs
    · have := hi.2; rw [he] at this; exact this
    · have := hi.1; rw [he] at this; exact this
  cases he : X86Asm.Encode.encode i bs with
  | error e => rfl
  | ok frag =>
    simp only
    by_cases hr : frag.fixups.all (relocOk ·.kind) = true
    · have hfx : ∀ x ∈ frag.fixups, x.kind.pcrel = true ∧ x.kind.modifier? = none := by
        intro x hx
        refine ⟨List.all_eq_true.mp (hb frag he) x hx, ?_⟩
        have := List.all_eq_true.mp hr x hx
        simpa [relocOk] using this
      simp only [hr, Bool.and_true]
      rw [show ((a + β : Nat) : Int) = (a : Int) + (β : Int) by push_cast; rfl,
        resolve_shift sv (a : Int) (β : Int) frag mv mv' hfx, bytesOf_shift]
    · simp [hr]

/-! ## Data words of our code -/

theorem ofField_pcrel (n : Nat) (s : Bool) :
    (X86Asm.Encode.RelocKind.ofField n true s).pcrel = true ∧
      (X86Asm.Encode.RelocKind.ofField n true s).modifier? = none := by
  unfold X86Asm.Encode.RelocKind.ofField
  split <;> simp_all [X86Asm.Encode.RelocKind.pcrel, X86Asm.Encode.RelocKind.modifier?]

theorem wordBytes_shift {L : Linked} (hwf : L.wfErrors = []) {β : Nat} (hβ : Rebase.Fits β L)
    (n : Nat) (e : ConstExpr) (a : Nat) (hw : biasFreeWord n e = true) :
    (L.rebase β).wordBytes n e (a + β) = L.wordBytes n e a := by
  have hsv : (L.rebase β).symValue = fun l => (L.symValue l).map (· + (β : Int)) :=
    funext (Rebase.symValue hwf hβ)
  unfold Linked.wordBytes
  unfold biasFreeWord at hw
  cases hs : X86Asm.X86.wordShape n e with
  | none => simp [hs] at hw
  | some sh =>
    rw [hs] at hw
    cases sh with
    | constant v => rfl
    | diff x y =>
      simp only [hsv]
      cases L.symValue x <;> cases L.symValue y <;> simp
      congr 1; omega
    | pcRel l k =>
      simp only [hsv]
      have hf : X86Asm.X86.wordFixup n e =
          some ⟨0, X86Asm.Encode.RelocKind.ofField n true false, l, k⟩ := by
        simp [X86Asm.X86.wordFixup, hs]
      simp only [hf, Option.bind_eq_bind, Option.bind_some]
      have := ofField_pcrel n false
      rw [show ((a + β : Nat) : Int) = (a : Int) + (β : Int) by push_cast; rfl,
        value_shift L.symValue (a : Int) (β : Int) _ L.modValue (L.rebase β).modValue this.1 this.2]
    | abs l k => simp at hw
    | modified m t l k => simp at hw

/-! ## Our code's directives -/

/-- Rule 1 for one directive of our code. -/
def DirPcrel (d : SDir) : Prop :=
  match d.directive with
  | .instr i => InstrPcrel i
  | .word n e => biasFreeWord n e = true
  | _ => True

theorem codeDirOk_shift {L : Linked} {R : RawImage} (hwf : L.wfErrors = []) {β : Nat} (hβ : Rebase.Fits β L)
    (a : Nat) (d : SDir) (hd : DirPcrel d) :
    codeDirOk (L.rebase β) (R.shift β) (a + β) d = codeDirOk L R a d := by
  have hsv : (L.rebase β).symValue = fun l => (L.symValue l).map (· + (β : Int)) :=
    funext (Rebase.symValue hwf hβ)
  unfold codeDirOk codeDirOkWith
  unfold DirPcrel at hd
  cases hde : d.directive with
  | instr i =>
    rw [hde] at hd
    simp only [instrOk, hsv]
    rw [instrOkWith_shift R L.symValue L.modValue _ β a d.size i hd]
  | label _ => rfl
  | byteArray arr => simp only; rw [bytesOf_shift]
  | word n e =>
    rw [hde] at hd
    simp only [Linked.dirBytes, hde]
    rw [wordBytes_shift hwf hβ n e a hd, bytesOf_shift]

theorem absCode_nil {L : Linked} (h : absCodeProblems L = []) :
    ∀ p ∈ L.pieces, p.foreign = false → p.kind = .text → ∀ x ∈ p.withAddrs, DirPcrel x.2 := by
  intro p hp hf hk x hx
  unfold absCodeProblems absCodeProblemsWith at h
  have h1 := List.flatMap_eq_nil_iff.mp h p (List.mem_filter.mpr ⟨hp, by simp [hf, hk]⟩)
  have h2 := List.filterMap_eq_nil_iff.mp h1 x hx
  obtain ⟨a, d⟩ := x
  unfold DirPcrel
  simp only at h2 ⊢
  cases hd : d.directive with
  | instr i =>
    rw [hd] at h2; simp only at h2
    split at h2
    · assumption
    · cases h2
  | word n e =>
    rw [hd] at h2; simp only at h2
    split at h2
    · assumption
    · cases h2
  | label _ => trivial
  | byteArray _ => trivial

/-- **Our code at a bias** (rule 1): every directive of our `.text` that
the check finds in the image is in the moved image at its moved
address. -/
theorem codeDirOk_at {L : Linked} {R : RawImage} {β : Nat} (hwf : L.wfErrors = []) (hβ : Rebase.Fits β L)
    (habs : absCodeProblems L = []) :
    ∀ p ∈ L.pieces, p.foreign = false → p.kind = .text → ∀ x ∈ p.withAddrs,
      codeDirOk L R x.1 x.2 = true → codeDirOk (L.rebase β) (R.shift β) (x.1 + β) x.2 = true := by
  intro p hp hf hk x hx h
  rw [codeDirOk_shift hwf hβ x.1 x.2 (absCode_nil habs p hp hf hk x hx)]
  exact h

/-! ## The boundary's addresses -/

theorem image_addr (L : Linked) (st : Linked.Stack) (l : Label) : (L.toImage st).addr l = L.addr l :=
  L.addr_eq l

theorem image_addr_rebase (L : Linked) (β : Nat) (st : Linked.Stack) (l : Label) :
    ((L.rebase β).toImage st).addr l = (L.addr l).map (· + Int64.ofNat β) := by
  rw [image_addr, Rebase.addr]

theorem add_cancel {a b c : Int64} (h : a + c = b + c) : a = b := by
  have := congrArg (· - c) h
  simpa using this

/-- **The boundary's addresses at a bias.** -/
theorem boundary_at {L : Linked} {R : RawImage} {β : Nat} (hwf : L.wfErrors = []) (hβ : Rebase.Fits β L)
    (hb : ∀ st, BoundaryAddrs (L.toImage st) R) : ∀ st, BoundaryAddrs ((L.rebase β).toImage st) (R.shift β) := by
  intro st
  have B := hb st
  have hext : ∀ g, ((L.rebase β).toImage st).extArity g = (L.toImage st).extArity g := fun _ => rfl
  have henv : ((L.rebase β).toImage st).envRet = (L.toImage st).envRet := rfl
  constructor
  · intro g n hg
    obtain ⟨pc, hpc⟩ := B.extAddr g n (by rw [← hext]; exact hg)
    rw [image_addr] at hpc
    exact ⟨pc + Int64.ofNat β, by rw [image_addr_rebase, hpc]; rfl⟩
  · intro g g' n n' pc hg hg' ha ha'
    rw [image_addr_rebase] at ha ha'
    cases h1 : L.addr g with
    | none => simp [h1] at ha
    | some a =>
      cases h2 : L.addr g' with
      | none => simp [h2] at ha'
      | some a' =>
        simp only [h1, h2, Option.map_some, Option.some.injEq] at ha ha'
        have : a = a' := add_cancel (ha.trans ha'.symm)
        subst this
        exact B.extInj g g' n n' a (by rw [← hext]; exact hg) (by rw [← hext]; exact hg')
          (by rw [image_addr]; exact h1) (by rw [image_addr]; exact h2)
  · intro g n pc hg ha he
    rw [image_addr_rebase] at ha
    rw [henv, image_addr_rebase] at he
    cases h1 : L.addr g with
    | none => simp [h1] at ha
    | some a =>
      simp only [h1, Option.map_some, Option.some.injEq] at ha
      cases h2 : L.addr (L.toImage st).envRet with
      | none => simp [h2] at he
      | some e =>
        simp only [h2, Option.map_some, Option.some.injEq] at he
        have : e = a := add_cancel (he.trans ha.symm)
        subst this
        exact B.extRet g n e (by rw [← hext]; exact hg) (by rw [image_addr]; exact h1)
          (by rw [image_addr]; exact h2)
  · intro g n pc hg ha
    rw [image_addr_rebase] at ha
    cases h1 : L.addr g with
    | none => simp [h1] at ha
    | some a =>
      simp only [h1, Option.map_some, Option.some.injEq] at ha
      subst ha
      rw [(Rebase.addr_nat hwf hβ h1).2.1, codeByte_shift_add]
      exact B.exec g n a (by rw [← hext]; exact hg) (by rw [image_addr]; exact h1)

/-! ## The exports' fetches -/

theorem withAddresses_add (c : Int64) :
    ∀ (prog : List SDir) (start : Int64) (r : _),
      Kraken.Executable.withAddresses (⟨start + c, prog, r⟩ : Executable) =
        (Kraken.Executable.withAddresses (⟨start, prog, r⟩ : Executable)).map fun x => { x with addr := x.addr + c }
  | [], start, r => by rw [Kraken.Executable.withAddresses, Kraken.Executable.withAddresses]; rfl
  | d :: ds, start, r => by
    rw [Kraken.Executable.withAddresses, Kraken.Executable.withAddresses]
    simp only [List.map_cons]
    congr 1
    rw [show start + c + Int64.ofNat d.size = start + Int64.ofNat d.size + c by
      rw [Int64.add_assoc, Int64.add_comm c, ← Int64.add_assoc]]
    exact withAddresses_add c ds _ _

theorem withAddresses_resolve (prog : List SDir) (start : Int64) (r r' : ConstExpr → Option Int64) :
    Kraken.Executable.withAddresses (⟨start, prog, r⟩ : Executable) =
      Kraken.Executable.withAddresses (⟨start, prog, r'⟩ : Executable) := by
  cases prog with
  | nil => rw [Kraken.Executable.withAddresses, Kraken.Executable.withAddresses]
  | cons d ds => rw [Kraken.Executable.withAddresses, Kraken.Executable.withAddresses]

theorem window_map {α γ : Type} (l : List α) (f : α → α) (g : α → Int64) (t : α → γ) (c pc : Int64)
    (hg : ∀ x, g (f x) = g x + c) (ht : ∀ x, t (f x) = t x) :
    (((l.map f).dropWhile (fun x => decide (g x ≠ pc + c))).takeWhile (fun x => decide (g x = pc + c))).map t =
      ((l.dropWhile (fun x => decide (g x ≠ pc))).takeWhile (fun x => decide (g x = pc))).map t := by
  have h1 : (fun x => decide (g x ≠ pc + c)) ∘ f = fun x => decide (g x ≠ pc) := by
    funext x
    simp only [Function.comp_def, hg, ne_eq, decide_eq_decide]
    exact ⟨fun h h' => h (by rw [h']), fun h h' => h (add_cancel h')⟩
  have h2 : (fun x => decide (g x = pc + c)) ∘ f = fun x => decide (g x = pc) := by
    funext x
    simp only [Function.comp_def, hg, decide_eq_decide]
    exact ⟨fun h' => add_cancel h', fun h' => by rw [h']⟩
  rw [List.dropWhile_map, h1, List.takeWhile_map, h2, List.map_map]
  congr 1
  funext x
  simp [ht]

theorem directivesAt_add {e e' : Executable} (c : Int64) (hp : e'.program = e.program)
    (hs : e'.startAddr = e.startAddr + c) (pc : Int64) :
    e'.directivesAtAddress (pc + c) = e.directivesAtAddress pc := by
  have hw : e'.withAddresses = e.withAddresses.map fun x => { x with addr := x.addr + c } := by
    obtain ⟨s, prog, r⟩ := e
    obtain ⟨s', prog', r'⟩ := e'
    simp only at hp hs
    subst hp hs
    rw [withAddresses_resolve _ _ r' r, withAddresses_add c]
  unfold Kraken.Executable.directivesAtAddress
  rw [hw]
  exact window_map _ _ Kraken.Addressable.addr Kraken.Addressable.toSized c pc (fun _ => rfl) (fun _ => rfl)

/-- A directive that is not an instruction runs the same under any labels
and resolver. -/
theorem interp_indep (d : Directive) (hd : ∀ i, d ≠ .instr i) {L₁ L₂ S₁ S₂}
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    @Directive.interp L₁ S₁ d s p next jmp = @Directive.interp L₂ S₂ d s p next jmp := by
  cases d with
  | instr i => exact absurd rfl (hd i)
  | label _ => rfl
  | byteArray _ => rfl
  | word n _ => cases n <;> rfl

/-- **The exports' fetches at a bias.** -/
theorem exports_at {L : Linked} {β : Nat} (hwf : L.wfErrors = []) (hβ : Rebase.Fits β L)
    (hx : ∀ st g, (L.toImage st).exported g → ∃ pc, (L.toImage st).addr g = some pc ∧ Fetch (L.toImage st) pc) :
    ∀ st g, ((L.rebase β).toImage st).exported g →
      ∃ pc, ((L.rebase β).toImage st).addr g = some pc ∧ Fetch ((L.rebase β).toImage st) pc := by
  intro st g hg
  obtain ⟨pc, hpc, F⟩ := hx st g hg
  rw [image_addr] at hpc
  have hne : L.pieces ≠ [] := by
    intro h; simp [Linked.addr, Linked.exe, h, Linked.labelFrom] at hpc
  refine ⟨pc + Int64.ofNat β, by rw [image_addr_rebase, hpc]; rfl, ?_⟩
  have hd : ((L.rebase β).toImage st).exe.directivesAtAddress (pc + Int64.ofNat β) =
      (L.toImage st).exe.directivesAtAddress pc :=
    directivesAt_add _ (Rebase.exe_program β L) (Rebase.exe_start β L hne) pc
  have hnat := Rebase.addr_nat hwf hβ hpc
  obtain ⟨F1, F2, F3, F4⟩ := F
  -- The code range is nonempty: an instruction of positive size fetches.
  have htext : L.ofKind .text ≠ [] := by
    intro h
    obtain ⟨d, hdm, -, hpos⟩ := F1
    have := (F4 d hdm).2
    have h0 : (L.toImage st).codeHi = 0 := by simp [Linked.toImage, Linked.hull, h]
    omega
  have hlo : ((L.rebase β).toImage st).codeLo = (L.toImage st).codeLo + β := by
    simp [Linked.toImage, Rebase.hull, htext]
  have hhi : ((L.rebase β).toImage st).codeHi = (L.toImage st).codeHi + β := by
    simp [Linked.toImage, Rebase.hull, htext]
  unfold Fetch
  rw [hd]
  refine ⟨F1, F2, fun d hdm hni => ?_, fun d hdm => ?_⟩
  · intro s p next jmp
    have := F3 d hdm hni s p next jmp
    rw [← this]
    exact interp_indep d.directive (fun i h => hni i h) s p next jmp
  · rw [hlo, hhi, hnat.2.1]
    have := F4 d hdm
    omega

end Code

end VerifiedCC.Target.PieTransfer
