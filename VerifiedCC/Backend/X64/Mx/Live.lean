/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Mx.Lang
import VerifiedCC.Backend.Mach.Live

/-!
# Liveness of the virtual registers of `Mx`

docs/design/SSA.md, sections 5.2 and 7: the machine-language liveness
(`Backend/Mach/Live.lean`, docs/design/AARCH64.md, R5) at `Mx`
(`Mx.lang`). What each instruction and terminator reads and writes is
`Mx/Uses.lean`'s; here are the registers live before the rest of a
block (`liveBefore`), given each block's live-in set; and the live-in
sets themselves (`liveIn`), the generic solver's post-fixpoint
(`liveIn_fix`). Each definition is the machine-language one at
`Mx.lang`, and each theorem its instance, with the statement it had
over `Mx`'s own syntax. `Visit` is now `Mach.Visit` itself, so its
constructors are `Mach.Visit.enter` and `Mach.Visit.exit` (written
`.enter` and `.exit` where the type is known).

An edge from a block to `c` needs `c`'s live-in registers other than
`c`'s parameters, which the edge assigns, and its own arguments, which
the terminator reads (`Term.uses`).
-/

namespace VerifiedCC.Backend.X64.Mx

open VerifiedCC.IR

/-- Add `x` to a set unless it is there. -/
abbrev ins (x : VReg) (s : List VReg) : List VReg := Mach.ins lang x s

/-- Add every element of `xs`. -/
abbrev insAll (xs s : List VReg) : List VReg := Mach.insAll lang xs s

theorem mem_ins {x v : VReg} {s : List VReg} : v ∈ ins x s ↔ v = x ∨ v ∈ s := Mach.mem_ins (L := lang)

theorem mem_insAll {xs s : List VReg} {v : VReg} : v ∈ insAll xs s ↔ v ∈ xs ∨ v ∈ s := Mach.mem_insAll (L := lang)

/-- The worker of `dedup` (`Mach.dedupGo`). -/
abbrev dedupGo (seen : Std.HashSet VReg) (acc : List VReg) (xs : List VReg) : List VReg := Mach.dedupGo lang seen acc xs

/-- `xs` without repetitions, in order of first occurrence (`Mach.dedup`). -/
abbrev dedup (xs : List VReg) : List VReg := Mach.dedup lang xs

theorem mem_dedupGo {v : VReg} (xs : List VReg) {seen : Std.HashSet VReg} {acc : List VReg}
    (h : ∀ y, seen.contains y = true → y ∈ acc) : v ∈ dedupGo seen acc xs ↔ v ∈ acc ∨ v ∈ xs :=
  Mach.mem_dedupGo (L := lang) xs h

theorem mem_dedup {v : VReg} {xs : List VReg} : v ∈ dedup xs ↔ v ∈ xs := Mach.mem_dedup (L := lang)

/-! ### Liveness over a block lookup (`Mach.Blocks`) -/

/-- A lookup of blocks by label. -/
abbrev Blocks := IR.Label → Option Block

/-- The parameters of block `l` (none if there is no such block). -/
abbrev paramsIn (bk : Blocks) (l : IR.Label) : List VReg := Mach.paramsIn lang bk l

/-- The registers live at a terminator, before it reads its operands,
with the live-in sets `L` (`Mach.liveOutIn`). -/
abbrev liveOutIn (bk : Blocks) (L : IR.Label → List VReg) (t : Term) : List VReg := Mach.liveOutIn lang bk L t

/-- `acc` without the registers `ds` defines (`Mach.dropDefs`). -/
abbrev dropDefs (ds acc : List VReg) : List VReg := Mach.dropDefs lang ds acc

theorem dropDefs_eq {ds acc : List VReg} : dropDefs ds acc = acc.filter (· ∉ ds) := Mach.dropDefs_eq (L := lang)

/-! ### Live sets with a membership index (`Mach.LS`) -/

/-- A live set: the list and a hash set of its elements. -/
abbrev LS := List VReg × Std.HashSet VReg

/-- The hash set holds exactly the list's elements. -/
abbrev LS.Good (p : LS) : Prop := Mach.LS.Good (L := lang) p

abbrev LS.ofList (l : List VReg) : LS := Mach.LS.ofList (L := lang) l

theorem LS.good_ofList (l : List VReg) : (LS.ofList l).Good := Mach.LS.good_ofList (L := lang) l

abbrev LS.ins (x : VReg) (p : LS) : LS := Mach.LS.ins (L := lang) x p

abbrev LS.insAll (xs : List VReg) (p : LS) : LS := Mach.LS.insAll (L := lang) xs p

abbrev LS.drop (ds : List VReg) (p : LS) : LS := Mach.LS.drop (L := lang) ds p

theorem LS.ins_spec {x : VReg} {p : LS} (h : p.Good) : (LS.ins x p).1 = Mx.ins x p.1 ∧ (LS.ins x p).Good :=
  Mach.LS.ins_spec (L := lang) h

theorem LS.insAll_spec (xs : List VReg) {p : LS} (h : p.Good) :
    (LS.insAll xs p).1 = Mx.insAll xs p.1 ∧ (LS.insAll xs p).Good :=
  Mach.LS.insAll_spec (L := lang) xs h

theorem foldl_erase_contains (ds : List VReg) (s : Std.HashSet VReg) (v : VReg) :
    (ds.foldl (fun s d => s.erase d) s).contains v = (s.contains v && !ds.contains v) :=
  Mach.foldl_erase_contains (L := lang) ds s v

theorem LS.drop_spec {ds : List VReg} {p : LS} (h : p.Good) : (LS.drop ds p).1 = dropDefs ds p.1 ∧ (LS.drop ds p).Good :=
  Mach.LS.drop_spec (L := lang) h

/-- One instruction, backward, on a live set. -/
abbrev LS.step (i : Instr) (p : LS) : LS := Mach.LS.step lang i p

theorem LS.step_spec {i : Instr} {p : LS} (h : p.Good) :
    (LS.step i p).1 = Mx.insAll i.uses (dropDefs i.defs p.1) ∧ (LS.step i p).Good :=
  Mach.LS.step_spec (L := lang) h

/-- The registers live before `is` and then `t`, as a list operation (the
proofs' form). -/
abbrev liveBeforeL (bk : Blocks) (L : IR.Label → List VReg) (is : List Instr) (t : Term) : List VReg :=
  Mach.liveBeforeL lang bk L is t

theorem foldr_step_spec (lo : List VReg) (is : List Instr) :
    (is.foldr LS.step (LS.ofList lo)).1 = is.foldr (fun i acc => insAll i.uses (dropDefs i.defs acc)) lo ∧
      (is.foldr LS.step (LS.ofList lo)).Good :=
  Mach.foldr_step_spec (L := lang) lo is

/-- The registers live before `is` and then `t` (`Mach.liveBeforeIn`). -/
abbrev liveBeforeIn (bk : Blocks) (L : IR.Label → List VReg) (is : List Instr) (t : Term) : List VReg :=
  Mach.liveBeforeIn lang bk L is t

theorem liveBeforeIn_eq {bk : Blocks} {L : IR.Label → List VReg} {is : List Instr} {t : Term} :
    liveBeforeIn bk L is t = liveBeforeL bk L is t :=
  Mach.liveBeforeIn_eq (L := lang)

/-- A block's transfer: what is live at the start of its body. -/
abbrev transferIn (bk : Blocks) (L : IR.Label → List VReg) (l : IR.Label) : List VReg := Mach.transferIn lang bk L l

/-- The parameters of block `l` of `f`. -/
abbrev Func.paramsOf (f : Func) : IR.Label → List VReg := Mach.paramsOf lang f

/-- `liveOutIn` over `f`'s blocks. -/
abbrev liveOut (f : Func) : (IR.Label → List VReg) → Term → List VReg := Mach.liveOut lang f

/-- `liveBeforeIn` over `f`'s blocks. -/
abbrev liveBefore (f : Func) : (IR.Label → List VReg) → List Instr → Term → List VReg := Mach.liveBefore lang f

/-- `transferIn` over `f`'s blocks. -/
abbrev transfer (f : Func) : (IR.Label → List VReg) → IR.Label → List VReg := Mach.transfer lang f

theorem Func.paramsOf_def {f : Func} {l : IR.Label} : f.paramsOf l = ((f.block l).map (·.params)).getD [] := rfl

theorem mem_liveOut {f : Func} {L : IR.Label → List VReg} {t : Term} {v : VReg} :
    v ∈ liveOut f L t ↔ v ∈ t.uses ∨ v ∈ t.edges.flatMap fun e => (L e.target).filter (· ∉ f.paramsOf e.target) :=
  Mach.mem_liveOut (L := lang)

theorem liveBefore_nil {f : Func} {L : IR.Label → List VReg} {t : Term} :
    liveBefore f L [] t = liveOut f L t := rfl

theorem liveBefore_cons {f : Func} {L : IR.Label → List VReg} {i : Instr} {is : List Instr} {t : Term} :
    liveBefore f L (i :: is) t = insAll i.uses ((liveBefore f L is t).filter (· ∉ i.defs)) :=
  Mach.liveBefore_cons (L := lang)

theorem transfer_def {f : Func} {L : IR.Label → List VReg} {l : IR.Label} :
    transfer f L l = match f.block l with
      | some b => liveBefore f L b.body b.term
      | none => [] := by
  show Mach.transfer lang f L l = _
  rw [Mach.transfer_def (L := lang), show lang.block f l = f.block l from rfl]
  cases f.block l <;> rfl

/-- The blocks of `f` indexed by label; the first block with a label
wins, as in `Func.block`. -/
abbrev Func.index (f : Func) : Std.HashMap IR.Label Block := Mach.index lang f

theorem Func.index_get (f : Func) (l : IR.Label) : f.index[l]? = f.block l := Mach.index_get (L := lang) f l

theorem Func.index_lookup (f : Func) : (fun l => f.index[l]?) = f.block := funext f.index_get

/-! ### The live-in sets are a post-fixpoint -/

theorem Instr.uses_sub {i : Instr} {v : VReg} (h : v ∈ i.uses) : v ∈ i.vregs := lang.uses_sub i v h

theorem Term.uses_sub {t : Term} {v : VReg} (h : v ∈ t.uses) : v ∈ t.vregs := lang.termUses_sub t v h

theorem liveBefore_sub {f : Func} {L : IR.Label → List VReg} {U : List VReg} (hL : ∀ l, ∀ v ∈ L l, v ∈ U)
    {t : Term} (ht : ∀ v ∈ t.vregs, v ∈ U) {is : List Instr} (hi : ∀ i ∈ is, ∀ v ∈ i.vregs, v ∈ U) :
    ∀ v ∈ liveBefore f L is t, v ∈ U :=
  Mach.liveBefore_sub (L := lang) hL ht hi

theorem Func.block_mem {f : Func} {l : IR.Label} {b : Block} (h : f.block l = some b) : (l, b) ∈ f.blocks :=
  lang.block_mem h

theorem block_vregs_sub {f : Func} {l : IR.Label} {b : Block} (h : f.block l = some b) :
    ∀ v ∈ b.vregs, v ∈ f.vregs :=
  lang.blockVregs_sub h

theorem transfer_closed (f : Func) : Live.Closed f.vregs (transfer f) := Mach.transfer_closed (L := lang) f

theorem Func.index_mem (f : Func) {l : IR.Label} {b : Block} (h : f.index[l]? = some b) :
    l ∈ f.blocks.map (·.1) :=
  Mach.index_mem (L := lang) f h

/-! ### The solver's initial worklist (`Mach.blockOrder`) -/

/-- A step of the depth-first walk (`Mach.Visit`). -/
abbrev Visit := Mach.Visit

/-- The depth-first walk (`Mach.postGo`). -/
abbrev postGo (ix : Std.HashMap IR.Label Block) (all : List IR.Label)
    (hall : ∀ {l b}, ix[l]? = some b → l ∈ all)
    (vis : Std.HashSet IR.Label) (st : List Visit) (acc : List IR.Label) : List IR.Label :=
  Mach.postGo lang ix all hall vis st acc

/-- The initial worklist (`Mach.blockOrder`). -/
abbrev blockOrder (f : Func) (ix : Std.HashMap IR.Label Block)
    (hall : ∀ {l b}, ix[l]? = some b → l ∈ f.blocks.map (·.1)) : List IR.Label :=
  Mach.blockOrder lang f ix hall

theorem mem_blockOrder (f : Func) (ix : Std.HashMap IR.Label Block)
    (hall : ∀ {l b}, ix[l]? = some b → l ∈ f.blocks.map (·.1)) {l : IR.Label}
    (hl : l ∈ f.blocks.map (·.1)) : l ∈ blockOrder f ix hall :=
  Mach.mem_blockOrder (L := lang) f ix hall hl

/-- The predecessors of each block (`Mach.preds`). -/
abbrev Func.preds (f : Func) : Std.HashMap IR.Label (List IR.Label) := Mach.preds lang f

theorem preds_fold (ps : List (IR.Label × IR.Label)) (m : Std.HashMap IR.Label (List IR.Label))
    {t k : IR.Label} (h : (t, k) ∈ ps ∨ k ∈ m.getD t []) :
    k ∈ (ps.foldl (fun m p => m.insert p.1 (p.2 :: m.getD p.1 [])) m).getD t [] :=
  Mach.preds_fold ps m h

theorem Func.mem_preds {f : Func} {l : IR.Label} {b : Block} (hb : (l, b) ∈ f.blocks) {e : Edge}
    (he : e ∈ b.term.edges) : l ∈ f.preds.getD e.target [] :=
  Mach.mem_preds (L := lang) hb he

theorem liveOut_congr {f : Func} {L L' : IR.Label → List VReg} {t : Term}
    (h : ∀ e ∈ t.edges, L e.target = L' e.target) : liveOut f L t = liveOut f L' t :=
  Mach.liveOut_congr (L := lang) h

theorem transfer_local (f : Func) :
    Live.Local (fun s => f.preds.getD s []) (transferIn fun l => f.index[l]?) :=
  Mach.transfer_local (L := lang) f

/-- The live-in sets (`Mach.liveSol`). -/
abbrev liveSol (f : Func) : Live.Sol VReg := Mach.liveSol lang f

/-- The registers live at the start of block `l`'s body (after its
parameters are assigned). -/
abbrev liveIn (f : Func) (l : IR.Label) : List VReg := Mach.liveIn lang f l

theorem liveIn_sub (f : Func) : ∀ l, ∀ v ∈ liveIn f l, v ∈ f.vregs := Mach.liveIn_sub (L := lang) f

theorem transfer_sub (f : Func) (l : IR.Label) : ∀ v ∈ transfer f (liveIn f) l, v ∈ f.vregs :=
  Mach.transfer_sub (L := lang) f l

/-- **The live-in sets are a post-fixpoint** of the liveness equations:
everything live at the start of a block's body is in its live-in set. -/
theorem liveIn_fix {f : Func} {l : IR.Label} {b : Block} (hb : f.block l = some b) :
    ∀ v ∈ liveBefore f (liveIn f) b.body b.term, v ∈ liveIn f l :=
  Mach.liveIn_fix (L := lang) hb

end VerifiedCC.Backend.X64.Mx
