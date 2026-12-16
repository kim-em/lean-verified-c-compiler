/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Select
import VerifiedCC.IR.Cfg.Check

/-!
# Selection keeps slots and signatures, and produces well-formed `Mx`

docs/design/COMPILER-ARCH.md, *Instruction selection*:

* `Select.slots`: selection keeps every function's name, signature and
  slots (and the unit's globals and declarations);
* `Select.ok`: selection produces a unit satisfying `Mx.Unit.Ok`, from
  `Select.Shape`, what selection relies on, stated over `Cfg`'s syntax
  only;
* `Shape.of_ok`: lane B's `Cfg.Ok` (`IR/Cfg/Check.lean`) gives `Shape`
  together with `ShapeExtra`, three facts `Cfg.Ok` does not state:
  distinct block parameters, slot references in expressions declared, and
  distinct function names (the last a premise of the memory bridge too).
  `Select.ok_of_cfgOk` combines the two.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR

/-! ### The slots and edges of `Cfg` syntax -/

/-- The slots an expression names. -/
def exprSlots : {t : Sty} → Expr t → List SlotId
  | _, .temp _ | _, .const _ | _, .sym _ | _, .null => []
  | _, .bin _ a b | _, .shift _ a b | _, .cmp _ a b => exprSlots a ++ exprSlots b
  | _, .un _ a | _, .lnot a | _, .conv a => exprSlots a
  | _, .slot s => [s]
  | _, .fconst _ => []
  | _, .fcmp _ a b => exprSlots a ++ exprSlots b
  | _, .fneg a | _, .ftruth a | _, .itof a | _, .ftoi a => exprSlots a

def argsSlots : List AExpr → List SlotId
  | [] => []
  | ⟨_, e⟩ :: es => exprSlots e ++ argsSlots es

def instrSlots : Instr → List SlotId
  | .set _ e | .load _ e _ | .ptrToInt _ e | .intToPtr _ e | .ptrTruth _ e => exprSlots e
  | .store p v _ | .init p v _ => exprSlots p ++ exprSlots v
  | .ptrAdd _ p k _ _ => exprSlots p ++ exprSlots k
  | .ptrCmp _ _ p q | .ptrDiff _ p q _ | .copy p q _ => exprSlots p ++ exprSlots q
  | .call _ (.direct _) _ args => argsSlots args
  | .call _ (.indirect p) _ args => exprSlots p ++ argsSlots args
  | .farith _ _ a b => exprSlots a ++ exprSlots b
  | .fconv _ a => exprSlots a

def instSlots : Cfg.Inst → List SlotId
  | .op i => instrSlots i
  | .alloc _ | .free _ => []

def termSlots : Cfg.Term → List SlotId
  | .jump e => argsSlots e.args
  | .branch c t f => exprSlots c ++ argsSlots t.args ++ argsSlots f.args
  | .ret none => []
  | .ret (some ⟨_, e⟩) => exprSlots e
  | .trap => []

def blockSlots (b : Cfg.Block) : List SlotId := b.body.flatMap instSlots ++ termSlots b.term

def termEdges : Cfg.Term → List Cfg.Edge
  | .jump e => [e]
  | .branch _ t f => [t, f]
  | .ret _ | .trap => []

/-- The block with label `l` of a `Cfg` function. -/
def lookup (f : Cfg.Func) (l : Label) : Option Cfg.Block := (f.blocks.find? (·.1 == l)).map (·.2)

/-- What selection needs of a `Cfg` function: the part of `Cfg.Ok` about
labels, edges, block parameters, the signature and slots. -/
structure FuncShape (f : Cfg.Func) : Prop where
  labels : (f.blocks.map (·.1)).Nodup
  entry : ∃ b, lookup f f.entry = some b ∧ b.params = []
  edges : ∀ lb ∈ f.blocks, ∀ e ∈ termEdges lb.2.term, ∃ b, lookup f e.target = some b ∧ b.params.length = e.args.length
  blockParams : ∀ lb ∈ f.blocks, lb.2.params.Nodup
  sig : f.params.map (·.2) = f.sig.params
  slots : (f.slots.map (·.id)).Nodup
  paramSlots : ∀ p ∈ f.params, p.1 ∈ f.slots.map (·.id)
  slotRefs : ∀ lb ∈ f.blocks, ∀ s ∈ blockSlots lb.2, s ∈ f.slots.map (·.id)

structure Shape (g : Cfg.Unit) : Prop where
  funcs : ∀ f ∈ g.funcs, FuncShape f
  names : (g.funcs.map (·.name)).Nodup

/-! ### Registers -/

theorem styCode_lt (t : Sty) : styCode t < 11 := by
  cases t with
  | int w s => cases w <;> cases s <;> decide
  | ptr => decide
  | flt f => cases f <;> decide

theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α} (hf : ∀ a b, f a = f b → a = b) (h : l.Nodup) :
    (l.map f).Nodup :=
  h.map f fun a b hab he => hab (hf a b he)

theorem styCode_inj {t t' : Sty} (h : styCode t = styCode t') : t = t' := by
  rcases t with ⟨w, s⟩ | _ | f <;> rcases t' with ⟨w', s'⟩ | _ | f' <;>
    (try cases w) <;> (try cases s) <;> (try cases w') <;> (try cases s') <;> (try cases f) <;> (try cases f') <;>
    simp_all [styCode]

/-- Temporaries have distinct registers. -/
theorem tempReg_inj {t t' : Sty} {x : Temp t} {y : Temp t'} (h : tempReg x = tempReg y) :
    (⟨t, x⟩ : ATemp) = ⟨t', y⟩ := by
  have h' : 3 * (11 * x.idx + styCode t) = 3 * (11 * y.idx + styCode t') := congrArg Mx.VReg.id h
  have h1 := styCode_lt t
  have h2 := styCode_lt t'
  have hi : x.idx = y.idx := by omega
  have hc : styCode t = styCode t' := by omega
  obtain rfl := styCode_inj hc
  cases x; cases y; simp_all

/-! ### Selected syntax -/

theorem selArgs_length (es : List AExpr) (k : Nat) : (selArgs es k).2.1.length = es.length := by
  induction es generalizing k with
  | nil => rfl
  | cons e es ih => obtain ⟨t, e⟩ := e; simp [selArgs, ih]

/-- The slots named by code. -/
def SlotsIn (is : List Mx.Instr) (S : List SlotId) : Prop := ∀ s ∈ is.flatMap Mx.Instr.slots, s ∈ S

theorem SlotsIn.append {is is' : List Mx.Instr} {S : List SlotId} (h : SlotsIn is S) (h' : SlotsIn is' S) :
    SlotsIn (is ++ is') S := by
  intro s hs; simp only [List.flatMap_append, List.mem_append] at hs; exact hs.elim (h s) (h' s)

theorem SlotsIn.mono {is : List Mx.Instr} {S S' : List SlotId} (h : SlotsIn is S) (h' : ∀ s ∈ S, s ∈ S') :
    SlotsIn is S' := fun s hs => h' s (h s hs)

theorem SlotsIn.nil {S : List SlotId} : SlotsIn [] S := by intro s hs; simp at hs

theorem SlotsIn.single {i : Mx.Instr} {S : List SlotId} (h : ∀ s ∈ i.slots, s ∈ S) : SlotsIn [i] S := by
  intro s hs; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hs; exact h s hs

/-- An operand that is not memory. -/
def Opnd.NoMem : Mx.Opnd → Prop
  | .mem _ => False
  | _ => True

theorem Opnd.NoMem.slots {o : Mx.Opnd} (h : Opnd.NoMem o) : o.slots = [] := by
  cases o <;> simp_all [Opnd.NoMem, Mx.Opnd.slots]

/-- A tile names only its expression's slots, and its result is not
memory. -/
theorem toReg_slots {x : Tile} {S : List SlotId} (h : SlotsIn x.1 S) (ho : Opnd.NoMem x.2.1) :
    SlotsIn (toReg x).1 S := by
  obtain ⟨is, o, k⟩ := x
  cases o with
  | reg r => exact h
  | imm v => exact h.append (.single (by simp [Mx.Instr.slots, Mx.Opnd.slots]))
  | mem a => exact absurd ho id

theorem selExpr_noMem {t : Sty} (e : Expr t) (k : Nat) : Opnd.NoMem (selExpr e k).2.1 := by
  induction e generalizing k with
  | bin op a b iha ihb =>
      simp only [selExpr]; split <;> trivial
  | conv a ih =>
      simp only [selExpr]; split
      · exact ih k
      · trivial
  | _ => trivial

theorem selExpr_slots {t : Sty} (e : Expr t) (k : Nat) : SlotsIn (selExpr e k).1 (exprSlots e) := by
  induction e generalizing k with
  | temp x => exact .nil
  | const v => exact .nil
  | bin op a b iha ihb =>
      simp only [selExpr]
      have ha := (toReg_slots (iha k) (selExpr_noMem a k)).mono (S' := exprSlots (.bin op a b))
        (fun s hs => by simp [exprSlots, hs])
      split
      · refine (ha.append ((ihb _).mono fun s hs => by simp [exprSlots, hs])).append
          (.single (by simp [Mx.Instr.slots, (selExpr_noMem b _).slots]))
      · refine (ha.append ((toReg_slots (ihb _) (selExpr_noMem b _)).mono fun s hs => by simp [exprSlots, hs])).append
          (.single (by simp [Mx.Instr.slots]))
  | shift op a n iha ihn =>
      simp only [selExpr]
      refine (((toReg_slots (iha k) (selExpr_noMem a k)).mono fun s hs => by simp [exprSlots, hs]).append
        ((ihn _).mono fun s hs => by simp [exprSlots, hs])).append
        (.single (by simp [Mx.Instr.slots, (selExpr_noMem n _).slots]))
  | un op a ih =>
      simp only [selExpr]
      refine ((toReg_slots (ih k) (selExpr_noMem a k)).mono fun s hs => by simp [exprSlots, hs]).append
        (.single ?_)
      cases op <;> simp [Mx.Instr.slots]
  | cmp op a b iha ihb =>
      simp only [selExpr]
      refine (((toReg_slots (iha k) (selExpr_noMem a k)).mono fun s hs => by simp [exprSlots, hs]).append
        ((ihb _).mono fun s hs => by simp [exprSlots, hs])).append
        (.single (by simp [Mx.Instr.slots, (selExpr_noMem b _).slots]))
  | lnot a ih =>
      simp only [selExpr]
      exact ((toReg_slots (ih k) (selExpr_noMem a k)).mono fun s hs => by simp [exprSlots, hs]).append
        (.single (by simp [Mx.Instr.slots, Mx.Opnd.slots]))
  | conv a ih =>
      simp only [selExpr]
      split
      · exact ih k
      · exact (ih k).append (.single (by simp [Mx.Instr.slots, (selExpr_noMem a k).slots]))
  | sym g => exact .single (by simp [Mx.Instr.slots, Mx.Addr.slots])
  | slot s => exact .single (by simp [Mx.Instr.slots, Mx.Addr.slots, exprSlots])
  | null => exact .nil
  | fconst | fneg | fcmp | ftruth | itof | ftoi => exact .nil

theorem toReg_selExpr_slots {t : Sty} (e : Expr t) (k : Nat) : SlotsIn (toReg (selExpr e k)).1 (exprSlots e) :=
  toReg_slots (selExpr_slots e k) (selExpr_noMem e k)

theorem selArgs_slots (es : List AExpr) (k : Nat) : SlotsIn (selArgs es k).1 (argsSlots es) := by
  induction es generalizing k with
  | nil => exact .nil
  | cons e es ih =>
      obtain ⟨t, e⟩ := e
      simp only [selArgs, argsSlots]
      exact ((toReg_selExpr_slots e k).mono fun s hs => by simp [hs]).append ((ih _).mono fun s hs => by simp [hs])

theorem selAddr_slots (p : Expr .ptr) (k : Nat) :
    SlotsIn (selAddr p k).1 (exprSlots p) ∧ ∀ s ∈ (selAddr p k).2.1.slots, s ∈ exprSlots p := by
  unfold selAddr
  split
  · exact ⟨.nil, by simp [Mx.Addr.slots]⟩
  · exact ⟨.nil, by simp [Mx.Addr.slots, exprSlots]⟩
  · exact ⟨toReg_selExpr_slots _ k, by simp [Mx.Addr.slots]⟩

private theorem sub_l {a b : List SlotId} : ∀ s ∈ a, s ∈ a ++ b := fun _ hs => List.mem_append_left _ hs
private theorem sub_r {a b : List SlotId} : ∀ s ∈ b, s ∈ a ++ b := fun _ hs => List.mem_append_right _ hs

/-- A copy's pieces name no slot (their memory operands are registers). -/
theorem selPieces_noSlots (w : Bits) (rd rs t : Mx.VReg) :
    ∀ o q, (selPieces w rd rs t o q).flatMap Mx.Instr.slots = []
  | _, 0 => rfl
  | o, q + 1 => by
    simp only [selPieces, List.flatMap_cons, Mx.Instr.slots, Mx.Opnd.slots, Mx.Addr.slots,
      selPieces_noSlots w rd rs t (o + w.bytes) q, List.append_nil]

theorem selCopy_slots (rd rs t : Mx.VReg) (n : Nat) {S : List SlotId} : SlotsIn (selCopy rd rs t n) S := by
  intro s hs
  unfold selCopy at hs
  split at hs
  · simp [Mx.Instr.slots, Mx.Opnd.slots] at hs
  · simp [List.flatMap_append, selPieces_noSlots] at hs

theorem selInstr_slots (i : Instr) : SlotsIn (selInstr i) (instrSlots i) := by
  cases i with
  | set x e =>
      simp only [selInstr, instrSlots]
      exact (selExpr_slots e 0).append (.single (by simp [Mx.Instr.slots, (selExpr_noMem e 0).slots]))
  | load x p a =>
      simp only [selInstr, instrSlots]
      exact (selAddr_slots p 0).1.append (.single fun s hs => by
        simp only [Mx.Instr.slots, Mx.Opnd.slots] at hs; exact (selAddr_slots p 0).2 s hs)
  | store p v a =>
      simp only [selInstr, instrSlots]
      refine (((selAddr_slots p 0).1.mono sub_l).append ((selExpr_slots v _).mono sub_r)).append (.single ?_)
      simp only [Mx.Instr.slots, (selExpr_noMem v _).slots, List.append_nil]
      exact fun s hs => sub_l s ((selAddr_slots p 0).2 s hs)
  | init p v a =>
      simp only [selInstr, instrSlots]
      refine (((selAddr_slots p 0).1.mono sub_l).append ((selExpr_slots v _).mono sub_r)).append (.single ?_)
      simp only [Mx.Instr.slots, (selExpr_noMem v _).slots, List.append_nil]
      exact fun s hs => sub_l s ((selAddr_slots p 0).2 s hs)
  | ptrAdd x p n sc _ =>
      simp only [selInstr, instrSlots]
      exact (((toReg_selExpr_slots p 0).mono sub_l).append ((toReg_selExpr_slots n _).mono sub_r)).append
        (by intro s hs; simp [Mx.Instr.slots, Mx.Opnd.slots] at hs)
  | ptrCmp x op p q =>
      simp only [selInstr, instrSlots]
      exact (((toReg_selExpr_slots p 0).mono sub_l).append ((selExpr_slots q _).mono sub_r)).append
        (.single (by simp [Mx.Instr.slots, (selExpr_noMem q _).slots]))
  | ptrDiff x p q sc =>
      simp only [selInstr, instrSlots]
      exact (((toReg_selExpr_slots p 0).mono sub_l).append ((toReg_selExpr_slots q _).mono sub_r)).append
        (by intro s hs; simp [Mx.Instr.slots, Mx.Opnd.slots] at hs)
  | copy d s n =>
      simp only [selInstr, instrSlots]
      exact (((toReg_selExpr_slots d 0).mono sub_l).append ((toReg_selExpr_slots s _).mono sub_r)).append
        (selCopy_slots _ _ _ n)
  | ptrToInt x p =>
      simp only [selInstr, instrSlots]
      exact (selExpr_slots p 0).append (.single (by simp [Mx.Instr.slots, (selExpr_noMem p 0).slots]))
  | intToPtr x e =>
      simp only [selInstr, instrSlots]
      refine (selExpr_slots e 0).append (.single ?_)
      split <;> simp [Mx.Instr.slots, (selExpr_noMem e 0).slots]
  | ptrTruth x p =>
      simp only [selInstr, instrSlots]
      exact (toReg_selExpr_slots p 0).append (.single (by simp [Mx.Instr.slots, Mx.Opnd.slots]))
  | call dst f sig args =>
      cases f with
      | direct f =>
          simp only [selInstr, instrSlots]
          exact (selArgs_slots args 0).append (.single (by simp [Mx.Instr.slots]))
      | indirect p =>
          simp only [selInstr, instrSlots]
          exact (((toReg_selExpr_slots p 0).mono sub_l).append ((selArgs_slots args _).mono sub_r)).append
            (.single (by simp [Mx.Instr.slots]))
  | farith | fconv => exact .nil

theorem selTerm_slots (t : Cfg.Term) :
    SlotsIn (selTerm t).1 (termSlots t) ∧ (selTerm t).2.slots = [] := by
  cases t with
  | jump e => exact ⟨selArgs_slots _ _, rfl⟩
  | branch c t f =>
      refine ⟨?_, by simp [selTerm, Mx.Term.slots, Mx.Opnd.slots]⟩
      simp only [selTerm, selEdge, termSlots]
      exact (((toReg_selExpr_slots c 0).mono fun s hs => by simp [hs]).append
        ((selArgs_slots _ _).mono fun s hs => by simp [hs])).append ((selArgs_slots _ _).mono fun s hs => by simp [hs])
  | ret v =>
      rcases v with _ | ⟨t, e⟩
      · exact ⟨.nil, rfl⟩
      · exact ⟨toReg_selExpr_slots e 0, rfl⟩
  | trap => exact ⟨.nil, rfl⟩

theorem selBlock_slots (b : Cfg.Block) : ∀ s ∈ (selBlock b).slots, s ∈ blockSlots b := by
  have hbody : SlotsIn (b.body.flatMap selInst) (b.body.flatMap instSlots) := by
    intro s hs
    simp only [List.flatMap_assoc, List.mem_flatMap] at hs
    obtain ⟨i, hi, hs⟩ := hs
    refine List.mem_flatMap.mpr ⟨i, hi, ?_⟩
    cases i with
    | op i => exact selInstr_slots i s (List.mem_flatMap.mpr hs)
    | alloc _ | free _ => simp [selInst] at hs
  intro s hs
  simp only [selBlock, Mx.Block.slots, (selTerm_slots b.term).2, List.append_nil] at hs
  exact (hbody.mono (fun s hs => by simp [blockSlots, hs])).append
    ((selTerm_slots b.term).1.mono fun s hs => by simp [blockSlots, hs]) s hs

theorem selTerm_edges (t : Cfg.Term) :
    (selTerm t).2.edges.map (fun e => (e.target, e.args.length)) =
      (termEdges t).map (fun e => (e.target, e.args.length)) := by
  cases t with
  | jump e => simp [selTerm, selEdge, Mx.Term.edges, termEdges, selArgs_length]
  | branch c t f => simp [selTerm, selEdge, Mx.Term.edges, termEdges, selArgs_length]
  | ret v => rcases v with _ | ⟨t, e⟩ <;> rfl
  | trap => rfl

/-! ### Labels -/

theorem le_foldl_max (xs : List Nat) (a : Nat) : a ≤ xs.foldl max a ∧ ∀ l ∈ xs, l ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
      obtain ⟨h1, h2⟩ := ih (max a x)
      refine ⟨Nat.le_trans (Nat.le_max_left a x) h1, ?_⟩
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact Nat.le_trans (Nat.le_max_right a l) h1
      · exact h2 l hl

theorem lt_entryLabel {f : Cfg.Func} {l : Label} (h : l ∈ f.blocks.map (·.1)) : l < entryLabel f :=
  Nat.lt_succ_of_le ((le_foldl_max _ 0).2 l h)

theorem selFunc_block (f : Cfg.Func) (l : Label) :
    (selFunc f).block l = if l = entryLabel f then some (entryBlock f) else (lookup f l).map selBlock := by
  simp only [Mx.Func.block, selFunc, lookup]
  by_cases h : l = entryLabel f
  · subst h; simp
  · have hne : (entryLabel f == l) = false := beq_eq_false_iff_ne.mpr (fun h' => h h'.symm)
    rw [List.find?_cons]
    simp only [h, ↓reduceIte, hne, List.find?_map, Option.map_map]
    rfl

theorem lookup_mem {f : Cfg.Func} {l : Label} {b : Cfg.Block} (h : lookup f l = some b) : l ∈ f.blocks.map (·.1) := by
  simp only [lookup, Option.map_eq_some_iff] at h
  obtain ⟨⟨l', b'⟩, hf, rfl⟩ := h
  have := List.find?_some hf
  simp only [beq_iff_eq] at this
  subst this
  exact List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some hf, rfl⟩

theorem selFunc_block_of_lookup {f : Cfg.Func} {l : Label} {b : Cfg.Block} (h : lookup f l = some b) :
    (selFunc f).block l = some (selBlock b) := by
  rw [selFunc_block]; simp [Nat.ne_of_lt (lt_entryLabel (lookup_mem h)), h]

/-! ### `Select.ok` -/

theorem selFunc_ok {f : Cfg.Func} (h : FuncShape f) : (selFunc f).Ok where
  labels := by
    simp only [selFunc, List.map_cons, List.map_map, Function.comp_def]
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ?_⟩
    · exact Nat.lt_irrefl _ (lt_entryLabel (by simpa using hm))
    · simpa using h.labels
  entry := ⟨entryBlock f, by rw [selFunc_block]; simp [selFunc], rfl⟩
  edges := by
    intro lb hlb e he
    simp only [selFunc, List.mem_cons, List.mem_map] at hlb
    rcases hlb with rfl | ⟨⟨l, b⟩, hb, rfl⟩
    · simp only [entryBlock, Mx.Term.edges, List.mem_singleton] at he
      subst he
      obtain ⟨b, hb, hp⟩ := h.entry
      simp [Mx.Func.edgeOk, selFunc_block_of_lookup hb, selBlock, hp]
    · have hm : (e.target, e.args.length) ∈ (termEdges b.term).map (fun e => (e.target, e.args.length)) := by
        rw [← selTerm_edges]; exact List.mem_map.mpr ⟨e, by simpa [selBlock] using he, rfl⟩
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hm
      obtain ⟨b', hb', hp⟩ := h.edges _ hb e' he'
      simp only [Prod.mk.injEq] at heq
      simp [Mx.Func.edgeOk, ← heq.1, selFunc_block_of_lookup hb', selBlock, hp, heq.2]
  blockParams := by
    intro lb hlb
    simp only [selFunc, List.mem_cons, List.mem_map] at hlb
    rcases hlb with rfl | ⟨⟨l, b⟩, hb, rfl⟩
    · simp [entryBlock]
    · refine nodup_map_of_inj (fun x y hxy => ?_) (h.blockParams _ hb)
      obtain ⟨t, x⟩ := x; obtain ⟨t', y⟩ := y
      exact tempReg_inj hxy
  params := by
    simp only [selFunc, List.map_map, Function.comp_def]
    rw [show (fun (x : (SlotId × Sty) × Nat) => paramReg x.2) = paramReg ∘ Prod.snd from rfl, ← List.map_map,
      List.zipIdx_map_snd]
    refine nodup_map_of_inj (fun i j hij => ?_) (List.nodup_range' (step := 1))
    have := congrArg Mx.VReg.id hij; simp only [paramReg] at this; omega
  sig := by
    simp only [selFunc, List.map_map, Function.comp_def, ← h.sig]
    rw [show (fun (x : (SlotId × Sty) × Nat) => Mx.width x.1.2) = (fun p => Mx.width p.2) ∘ Prod.fst from rfl,
      ← List.map_map, List.zipIdx_map_fst]
  slots := h.slots
  slotRefs := by
    intro lb hlb s hs
    simp only [selFunc, List.mem_cons, List.mem_map] at hlb
    rcases hlb with rfl | ⟨⟨l, b⟩, hb, rfl⟩
    · simp only [entryBlock, zeroTemps, paramStores, Mx.Block.slots, Mx.Term.slots, List.append_nil,
        List.flatMap_append, List.mem_append, List.mem_flatMap, List.mem_map] at hs
      rcases hs with ⟨_, ⟨_, _, rfl⟩, hs⟩ | hs
      · simp [Mx.Instr.slots, Mx.Opnd.slots] at hs
      obtain ⟨_, ⟨⟨⟨s', t⟩, i⟩, hi, rfl⟩, hs⟩ := hs
      simp only [Mx.Instr.slots, Mx.Addr.slots, Mx.Opnd.slots, List.append_nil, List.mem_singleton] at hs
      subst hs
      exact h.paramSlots _ (List.fst_mem_of_mem_zipIdx hi)
    · exact h.slotRefs _ hb s (selBlock_slots b s hs)

/-- Selection keeps every function's name, signature and slots, and the
unit's target, globals and declarations. -/
theorem Select.slots (g : Cfg.Unit) :
    (select g).funcs.map (fun f => (f.name, f.sig, f.slots)) = g.funcs.map (fun f => (f.name, f.sig, f.slots)) ∧
      (select g).target = g.target ∧ (select g).globals = g.globals ∧ (select g).decls = g.decls := by
  simp [select, List.map_map, Function.comp_def, selFunc]

/-- Selection produces well-formed `Mx` (`Mx.Unit.Ok`) from `Shape`. -/
theorem Select.ok {g : Cfg.Unit} (h : Shape g) : (select g).Ok where
  funcs := by
    intro f hf
    simp only [select, List.mem_map] at hf
    obtain ⟨f, hf, rfl⟩ := hf
    exact selFunc_ok (h.funcs f hf)
  names := by
    simpa [select, List.map_map, Function.comp_def, selFunc] using h.names

/-! ### From `Cfg.Ok` -/

/-- An argument that is a temporary. -/
def isTempArg : AExpr → Bool
  | ⟨_, .temp _⟩ => true
  | _ => false

/-- The scale of a `ptrDiff` is positive and below `2 ^ 63` (element
sizes). -/
def scaleOkB : Instr → Bool
  | .ptrDiff _ _ _ scale => decide (0 < scale) && decide (scale < 2 ^ 63)
  | _ => true

/-- What selection's correctness needs of an instruction: `ptrDiff`'s
scale is in range, and a call agrees with its signature (`Instr.sigOk`:
the arguments have the parameter types, the destination the result
type). -/
def instExtra : Cfg.Inst → Bool
  | .op i => scaleOkB i && i.sigOk
  | .alloc _ | .free _ => true

/-- A branch passes only temporaries to its blocks' parameters: both
edges' arguments are computed before the branch, so they must be defined
whichever edge is taken. -/
def termExtra : Cfg.Term → Bool
  | .branch _ t f => t.args.all isTempArg && f.args.all isTempArg
  | _ => true

/-- A parameter's slot is declared, and large enough for the parameter's
type (the entry block stores the argument at the type's width). -/
def paramOkB (f : Cfg.Func) (p : SlotId × Sty) : Bool :=
  f.slots.any fun d => d.id == p.1 && decide ((Mx.width p.2).bytes ≤ d.size)

/-- What selection's correctness needs of a function beyond `Cfg.Ok`. -/
structure FuncExtra (f : Cfg.Func) : Prop where
  insts : ∀ lb ∈ f.blocks, ∀ i ∈ lb.2.body, instExtra i = true
  terms : ∀ lb ∈ f.blocks, termExtra lb.2.term = true
  params : ∀ p ∈ f.params, paramOkB f p = true
  /-- No floating point (selection does not take it yet). -/
  fltFree : funcFltFree f = true

/-- What selection needs beyond `Cfg.Ok`: for `Shape` (distinct block
parameters, declared slot references, distinct function names), and for
`Select.correct` (`FuncExtra`). Decided by `ShapeExtra.check`; the
compile pipeline runs the check after linearisation. -/
structure ShapeExtra (g : Cfg.Unit) : Prop where
  blockParams : ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup
  slotRefs : ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, ∀ s ∈ blockSlots lb.2, s ∈ f.slots.map (·.id)
  names : (g.funcs.map (·.name)).Nodup
  funcs : ∀ f ∈ g.funcs, FuncExtra f

/-- Decide `FuncExtra`. -/
def FuncExtra.check (f : Cfg.Func) : Bool :=
  f.blocks.all (fun lb => lb.2.body.all instExtra && termExtra lb.2.term) && f.params.all (paramOkB f) &&
    funcFltFree f

theorem FuncExtra.check_iff (f : Cfg.Func) : FuncExtra.check f = true ↔ FuncExtra f := by
  simp only [FuncExtra.check, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h4⟩
    exact ⟨fun lb hlb => (h1 lb hlb).1, fun lb hlb => (h1 lb hlb).2, h2, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨fun lb hlb => ⟨h1 lb hlb, h2 lb hlb⟩, h3⟩, h4⟩

theorem FuncExtra.inst_fltFree {f : Cfg.Func} (h : FuncExtra f) {lb}
    (hlb : lb ∈ f.blocks) {i : Cfg.Inst} (hi : i ∈ lb.2.body) : instFltFree i = true := by
  have := h.fltFree
  simp only [funcFltFree, Bool.and_eq_true, List.all_eq_true] at this
  exact (this.2 lb hlb).1.2 i hi

theorem FuncExtra.term_fltFree {f : Cfg.Func} (h : FuncExtra f) {lb}
    (hlb : lb ∈ f.blocks) : termFltFree lb.2.term = true := by
  have := h.fltFree
  simp only [funcFltFree, Bool.and_eq_true, List.all_eq_true] at this
  exact (this.2 lb hlb).2

theorem FuncExtra.params_fltFree {f : Cfg.Func} (h : FuncExtra f) : f.params.all (!·.2.isFlt) = true := by
  have := h.fltFree
  simp only [funcFltFree, Bool.and_eq_true] at this
  exact this.1.2

theorem FuncExtra.ret_fltFree {f : Cfg.Func} (h : FuncExtra f) {t : Sty} (ht : f.sig.ret = some t) :
    t.isFlt = false := by
  have := h.fltFree
  simp only [funcFltFree, sigFltFree, Bool.and_eq_true, ht, Option.all_some, Bool.not_eq_true'] at this
  exact this.1.1.2

/-- Arguments of types with no floating type, and no floating operation. -/
theorem args_fltFree : ∀ {args : List AExpr} {ps : List Sty}, args.map (·.1) = ps → ps.all (!·.isFlt) = true →
    args.all (exprFltFree ·.2) = true → args.all aexprFltFree = true
  | [], _, _, _, _ => rfl
  | a :: args, _ :: ps, ht, hp, he => by
      simp only [List.map_cons, List.cons.injEq] at ht
      simp only [List.all_cons, Bool.and_eq_true] at hp he ⊢
      refine ⟨?_, args_fltFree ht.2 hp.2 he.2⟩
      simp only [aexprFltFree, Bool.and_eq_true, ht.1, hp.1, he.1, and_self]
  | _ :: _, [], ht, _, _ => by simp at ht

/-- Decide `ShapeExtra`. -/
def ShapeExtra.check (g : Cfg.Unit) : Bool :=
  g.funcs.all (fun f => f.blocks.all (fun lb => decide lb.2.params.Nodup &&
      (blockSlots lb.2).all (fun s => decide (s ∈ f.slots.map (·.id)))) && FuncExtra.check f) &&
    decide (g.funcs.map (·.name)).Nodup

theorem ShapeExtra.check_iff (g : Cfg.Unit) : ShapeExtra.check g = true ↔ ShapeExtra g := by
  simp only [ShapeExtra.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, FuncExtra.check_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun f hf lb hlb => ((h1 f hf).1 lb hlb).1, fun f hf lb hlb => ((h1 f hf).1 lb hlb).2, h2,
      fun f hf => (h1 f hf).2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun f hf => ⟨fun lb hlb => ⟨h1 f hf lb hlb, h2 f hf lb hlb⟩, h4 f hf⟩, h3⟩

theorem lookup_eq_block (f : Cfg.Func) (l : Label) : lookup f l = f.block l := by
  simp only [lookup, Cfg.Func.block]
  induction f.blocks with
  | nil => rfl
  | cons lb bs ih =>
    obtain ⟨l', b⟩ := lb
    by_cases h : l' = l
    · subst h; simp [List.lookup]
    · have h' : (l == l') = false := beq_false_of_ne (Ne.symm h)
      have h'' : (l' == l) = false := beq_false_of_ne h
      simp only [List.find?_cons, h'', List.lookup, h']
      exact ih

theorem termEdges_eq (t : Cfg.Term) : termEdges t = t.edges := by cases t <;> rfl

theorem Shape.of_ok {g : Cfg.Unit} (h : Cfg.Ok g) (hx : ShapeExtra g) : Shape g where
  funcs f hf :=
    have ok := h f hf
    { labels := ok.labels
      entry := by rw [lookup_eq_block]; exact ok.entry
      edges := by
        intro lb hlb e he
        rw [termEdges_eq] at he
        obtain ⟨b, hb, hp⟩ := ok.edges lb.1 lb.2 hlb e he
        exact ⟨b, by rw [lookup_eq_block]; exact hb, by simpa using congrArg List.length hp⟩
      blockParams := hx.blockParams f hf
      sig := ok.sig
      slots := ok.slotIds
      paramSlots := ok.params
      slotRefs := hx.slotRefs f hf }
  names := hx.names

/-- `Cfg.Ok`, with `ShapeExtra`, gives well-formed `Mx`. -/
theorem Select.ok_of_cfgOk {g : Cfg.Unit} (h : Cfg.Ok g) (hx : ShapeExtra g) : (select g).Ok :=
  Select.ok (Shape.of_ok h hx)

end VerifiedCC.Backend.X64.Select
