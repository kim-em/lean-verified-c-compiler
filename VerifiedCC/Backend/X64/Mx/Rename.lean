/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Mx

/-!
# Renaming the virtual registers of `Mx`

docs/design/SSA.md, section 5. The register allocator's output is the
input with every virtual register `v` replaced by `σ v` everywhere
(`Func.rename σ`): operands, addresses, destinations, call arguments and
results, block and function parameters, edge arguments. Nothing else
changes: labels, slots, symbols, widths, signatures and the shape of
every instruction are the same, so every fact about a unit that does not
mention register identifiers holds of its renaming (the `_rename`
lemmas below).
-/

namespace VerifiedCC.Backend.X64.Mx

open VerifiedCC.IR

variable (σ : VReg → VReg)

def Base.rename : Base → Base
  | .reg r => .reg (σ r)
  | b => b

def Addr.rename (a : Addr) : Addr :=
  { base := a.base.rename σ, index := a.index.map (fun p => (σ p.1, p.2)), disp := a.disp }

def Opnd.rename : Opnd → Opnd
  | .reg r => .reg (σ r)
  | .imm v => .imm v
  | .mem a => .mem (a.rename σ)

def Arg.rename (x : Arg) : Arg := { x with reg := σ x.reg }

def Instr.rename : Instr → Instr
  | .mov w d s => .mov w (σ d) (s.rename σ)
  | .store w a s => .store w (a.rename σ) (s.rename σ)
  | .movx e w d s => .movx e w (σ d) (s.rename σ)
  | .lea d a => .lea (σ d) (a.rename σ)
  | .alu op w d a b => .alu op w (σ d) (σ a) (b.rename σ)
  | .neg w d a => .neg w (σ d) (σ a)
  | .not w d a => .not w (σ d) (σ a)
  | .div s w q r a b => .div s w (q.map σ) (r.map σ) (σ a) (σ b)
  | .shift op w d a n => .shift op w (σ d) (σ a) (n.rename σ)
  | .setcc w c d a b => .setcc w c (σ d) (σ a) (b.rename σ)
  | .fbin f op d a b => .fbin f op (σ d) (σ a) (σ b)
  | .fneg f d a => .fneg f (σ d) (σ a)
  | .fcvt f f' d a => .fcvt f f' (σ d) (σ a)
  | .itof w s f d a => .itof w s f (σ d) (σ a)
  | .ftoi f w s d a => .ftoi f w s (σ d) (σ a)
  | .fsetcc f op d a b => .fsetcc f op (σ d) (σ a) (σ b)
  | .ftest f d a => .ftest f (σ d) (σ a)
  | .call f args ret => .call f (args.map (Arg.rename σ)) (ret.map fun p => (p.1, p.2.1, p.2.2.map σ))
  | .callInd f args ret => .callInd (σ f) (args.map (Arg.rename σ)) (ret.map fun p => (p.1, p.2.1, p.2.2.map σ))
  | .vload w d a => .vload w (σ d) (a.rename σ)
  | .vstore w a s => .vstore w (a.rename σ) (s.rename σ)
  | .aload w d a => .aload w (σ d) (a.rename σ)
  | .astore w o a s => .astore w o (a.rename σ) (σ s)
  | .axchg w d a s => .axchg w (σ d) (a.rename σ) (σ s)
  | .axadd sb w d a s => .axadd sb w (σ d) (a.rename σ) (σ s)
  | .alock op w a s => .alock op w (a.rename σ) (σ s)
  | .aloop op w d a s => .aloop op w (σ d) (a.rename σ) (σ s)
  | .afence => .afence
  | .dynAlloc d mk n => .dynAlloc (σ d) (σ mk) (σ n)
  | .alloca d n => .alloca (σ d) (σ n)
  | .release mk => .release (σ mk)

def Edge.rename (e : Edge) : Edge := { target := e.target, args := e.args.map σ }

def Term.rename : Term → Term
  | .jmp e => .jmp (e.rename σ)
  | .br w c a b t f => .br w c (σ a) (b.rename σ) (t.rename σ) (f.rename σ)
  | .ret v => .ret (v.map fun p => (p.1, σ p.2))
  | .trap => .trap

def Block.rename (b : Block) : Block :=
  { params := b.params.map σ, body := b.body.map (Instr.rename σ), term := b.term.rename σ }

def Func.rename (f : Func) : Func :=
  { name := f.name, sig := f.sig, slots := f.slots, tables := f.tables, params := f.params.map (fun p => (p.1, σ p.2)),
    entry := f.entry, blocks := f.blocks.map fun lb => (lb.1, lb.2.rename σ),
    pos := f.pos, declPos := f.declPos, va := f.va, callsVa := f.callsVa }

/-! ### What renaming keeps -/

variable {σ}

@[simp] theorem Func.rename_name (f : Func) : (f.rename σ).name = f.name := rfl
@[simp] theorem Func.rename_sig (f : Func) : (f.rename σ).sig = f.sig := rfl
@[simp] theorem Func.rename_slots (f : Func) : (f.rename σ).slots = f.slots := rfl
@[simp] theorem Func.rename_entry (f : Func) : (f.rename σ).entry = f.entry := rfl
@[simp] theorem Func.rename_params (f : Func) : (f.rename σ).params = f.params.map (fun p => (p.1, σ p.2)) := rfl

@[simp] theorem Func.rename_labels (f : Func) : (f.rename σ).blocks.map (·.1) = f.blocks.map (·.1) := by
  simp [Func.rename, Function.comp_def]

theorem Func.block_rename (f : Func) (l : Label) : (f.rename σ).block l = (f.block l).map (Block.rename σ) := by
  unfold Func.block Func.rename
  induction f.blocks with
  | nil => rfl
  | cons lb lbs ih =>
    simp only [List.map_cons, List.find?_cons]
    cases h : lb.1 == l <;> simp_all

@[simp] theorem Edge.rename_target (e : Edge) : (e.rename σ).target = e.target := rfl
@[simp] theorem Edge.rename_args_length (e : Edge) : (e.rename σ).args.length = e.args.length := by
  simp [Edge.rename]

theorem Term.rename_edges (t : Term) : (t.rename σ).edges = t.edges.map (Edge.rename σ) := by
  cases t <;> rfl

@[simp] theorem Addr.rename_slots (a : Addr) : (a.rename σ).slots = a.slots := by
  rcases a with ⟨b, i, d⟩; cases b <;> rfl

@[simp] theorem Opnd.rename_slots (o : Opnd) : (o.rename σ).slots = o.slots := by
  cases o <;> simp [Opnd.rename, Opnd.slots]

@[simp] theorem Instr.rename_slots (i : Instr) : (i.rename σ).slots = i.slots := by
  cases i <;> simp [Instr.rename, Instr.slots]

@[simp] theorem Term.rename_slots (t : Term) : (t.rename σ).slots = t.slots := by
  cases t <;> simp [Term.rename, Term.slots]

@[simp] theorem Block.rename_slots (b : Block) : (b.rename σ).slots = b.slots := by
  simp [Block.rename, Block.slots, List.flatMap_map]

/-- A renaming that keeps every block's parameters and the function's
parameters distinct keeps a function well formed. -/
theorem Func.Ok.rename {f : Func} (h : f.Ok)
    (hb : ∀ lb ∈ f.blocks, (lb.2.params.map σ).Nodup) (hp : ((f.params.map (·.2)).map σ).Nodup) :
    (f.rename σ).Ok where
  labels := by rw [Func.rename_labels]; exact h.labels
  entry := by
    obtain ⟨b, hb', hp'⟩ := h.entry
    exact ⟨b.rename σ, by rw [Func.rename_entry, Func.block_rename, hb']; rfl, by simp [Block.rename, hp']⟩
  edges := by
    intro lb hlb e he
    simp only [Func.rename, List.mem_map] at hlb
    obtain ⟨lb', hlb', rfl⟩ := hlb
    simp only [Block.rename, Term.rename_edges, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    have := h.edges lb' hlb' e' he'
    unfold Func.edgeOk at this ⊢
    rw [Edge.rename_target, Func.block_rename]
    cases hbl : f.block e'.target with
    | none => rw [hbl] at this; cases this
    | some b => rw [hbl] at this; simpa [Block.rename] using this
  blockParams := by
    intro lb hlb
    simp only [Func.rename, List.mem_map] at hlb
    obtain ⟨lb', hlb', rfl⟩ := hlb
    exact hb lb' hlb'
  params := by simpa [List.map_map, Function.comp_def] using hp
  sig := by simpa [List.map_map, Function.comp_def] using h.sig
  slots := h.slots
  slotRefs := by
    intro lb hlb s hs
    simp only [Func.rename, List.mem_map] at hlb
    obtain ⟨lb', hlb', rfl⟩ := hlb
    rw [Block.rename_slots] at hs
    exact h.slotRefs lb' hlb' s hs

end VerifiedCC.Backend.X64.Mx
