/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.EmitLayout
import VerifiedCC.Proof.Emit.Data
import VerifiedCC.Proof.Emit.Total
import VerifiedCC.Proof.Emit.Run

/-!
# Emission: the data of a linked image (`Emit.data`)

`Emit.data` (COMPILER-ARCH.md, section 3.5; lane C's `Bridge.init` uses
it): in a loaded linked program, the initial bytes of each defined global
of an emitted unit, at the global's address in the flat layout
(`Emit.layout`), are the encodings of its `DataItem`s, zero-padded to its
size; a `.bss` global is zero.

The steps:

* **Items** (`dirBytes_itemSd`): the model directive of each item has the
  item's bytes (`itemBytesAt`), including an address word `sym + off`,
  which the link model's relocation arithmetic resolves to the 8
  little-endian bytes of `sym`'s address plus `off` (`dirBytes_addr`).
* **Runs** (`InitMem.run`): `Link.InitMem` gives each directive's bytes at
  its address in one of our pieces; so a run of directives holds their
  concatenation (`runBytes`).
* **A global** (`lower_emitGlobal`, `runBytes_global`): `emitGlobal`
  lowers to alignment padding, the label, then `globalSds`, whose bytes
  are `globalBytes`.
* **Its section** (`section_of_global`) and **its piece**
  (`linked_global`): the global's directives are in the model section of
  its kind, which the link places, with labels only erased where a
  definition is preempted (`not_preempted`: never a strong one).
* **Its address** (`labelPlacement`): in a well-formed linked program a
  label is at its piece's base plus the size of the directives before
  it.
* **Permissions** (`rodata_readOnly`, `data_not_readOnly`).
-/

namespace VerifiedCC.Proof.Emit

variable {prof : VerifiedCC.Target.Link.Profile}

open VerifiedCC.Backend.X64 VerifiedCC.Target VerifiedCC.IR

/-! ## Address words -/

theorem leBytes8_congr {x y : Int} (h : x % 2^64 = y % 2^64) :
    X86Asm.Encode.leBytes 8 x = X86Asm.Encode.leBytes 8 y := by
  simp only [X86Asm.Encode.leBytes]
  rw [show (2:Int) ^ (8 * 8) = 2^64 from rfl, h]

theorem signed64_emod (x : Int) : X86Asm.Encode.signed 64 x % 2^64 = x % 2^64 := by
  simp only [X86Asm.Encode.signed]
  have := Int.bmod_emod (x := x) (m := 2^64)
  simpa using this

theorem toInt_emod (a : Int64) : a.toInt % 2^64 = (a.toBitVec.toNat : Int) % 2^64 := by
  simp [Int64.toInt, BitVec.toInt]
  split <;> omega

theorem ofInt_toInt_emod (i : Int) : (Int64.ofInt i).toInt % 2^64 = i % 2^64 := by
  rw [Eq.symm ((Int64.ofInt_eq_iff_bmod_eq_toInt i (Int64.ofInt i)).mp rfl)]
  have := Int.bmod_emod (x := i) (m := 2^64)
  simpa using this

theorem symValue_eq (L : Link.Linked) (l : Kraken.Label) : L.symValue l = (L.addr l).map Int64.toInt := by
  simp [Link.Linked.symValue, X86Asm.Link.LinkModel.symValue, VerifiedAsm.Link.LinkCore.bind,
    Link.Linked.model, Option.map_map]
  rfl

def symNat (L : Link.Linked) (n : String) : Option Nat := (L.addr n).map (·.toBitVec.toNat)

theorem wordBytes_abs (L : Link.Linked) (l : Kraken.Label) (c : Int) (A : Int64) (hA : L.addr l = some A)
    (a : Nat) (e : ConstExpr) (he : X86Asm.X86.wordShape 8 e = some (.abs l c))
    (hf : X86Asm.X86.wordFixup 8 e = some { offset := 0, kind := .abs64, symbol := l, addend := c }) :
    L.wordBytes 8 e a = some (X86Asm.Encode.leBytes 8 (A.toInt + c)) := by
  simp only [Link.Linked.wordBytes, he, hf, bind, Option.bind, X86Asm.Encode.Fixup.value, symValue_eq, hA]
  simp [Except.bind, pure, Except.pure, X86Asm.Encode.RelocKind.modifier?, X86Asm.Encode.RelocKind.range,
    X86Asm.Encode.RelocKind.pcrel]
  apply leBytes8_congr
  rw [signed64_emod, signed64_emod]

def itemBytesAt (sym : String → Option Nat) (o : VerifiedCC.Compile.Opts) (u : Mx.Unit) :
    LeanCFrontend.Ast.DataItem → Option (List UInt8)
  | .addr s off => (sym (refLabel o u s)).map fun (S : Nat) => X86Asm.Encode.leBytes 8 ((S : Int) + off)
  | it => itemBytes it

theorem dirBytes_addr (L : Link.Linked) (o : VerifiedCC.Compile.Opts) (u : Mx.Unit) (s : String) (off : Int)
    (S : Nat) (hS : symNat L (refLabel o u s) = some S) (a : Nat) :
    L.dirBytes ⟨(match dataItem o u (.addr s off) with | .dir d => d | _ => .label ""), 8⟩ a =
      some (X86Asm.Encode.leBytes 8 (S + off)) := by
  obtain ⟨A, hA, rfl⟩ : ∃ A, L.addr (refLabel o u s) = some A ∧ A.toBitVec.toNat = S := by
    simp only [symNat, Option.map_eq_some_iff] at hS; exact hS
  have hA' := toInt_emod A
  by_cases h : off < 0
  · simp only [dataItem, Link.Linked.dirBytes, h, ite_true]
    rw [wordBytes_abs L _ (-(Int64.ofInt (-off)).toInt) A hA a _ rfl rfl]
    have := ofInt_toInt_emod (-off)
    simp only [Option.some.injEq]
    apply leBytes8_congr
    omega
  · simp only [dataItem, Link.Linked.dirBytes, h, ite_true, ite_false]
    rw [wordBytes_abs L _ ((Int64.ofInt off).toInt) A hA a _ rfl rfl]
    have := ofInt_toInt_emod off
    simp only [Option.some.injEq]
    apply leBytes8_congr
    omega

/-! ## Items -/

/-- The model directive emission gives an item. -/
def itemSd (o : VerifiedCC.Compile.Opts) (u : Mx.Unit) (it : LeanCFrontend.Ast.DataItem) : Link.SDir :=
  match dataItem o u it with
  | .dir d => ⟨d, dirSize d⟩
  | .zero n => Link.blank n
  | .align _ => Link.blank 0

theorem lower_items (o : VerifiedCC.Compile.Opts) (u : Mx.Unit) :
    ∀ (items : List LeanCFrontend.Ast.DataItem) (pos : Nat),
      (EItem.lower pos (items.map (dataItem o u))).2 = items.map (itemSd o u)
  | [], _ => rfl
  | it :: its, pos => by
    simp only [List.map_cons, EItem.lower]
    cases it <;> simp [dataItem, itemSd, lower_items]

theorem itemSd_addr (o : VerifiedCC.Compile.Opts) (u : Mx.Unit) (s : String) (off : Int) :
    itemSd o u (.addr s off) = ⟨(match dataItem o u (.addr s off) with | .dir d => d | _ => .label ""), 8⟩ := by
  by_cases h : off < 0 <;> simp [itemSd, dataItem, dirSize, h]

theorem itemSd_size (o : VerifiedCC.Compile.Opts) (u : Mx.Unit) (it : LeanCFrontend.Ast.DataItem) :
    (itemSd o u it).size = DataItem.size it := by
  cases it with
  | addr s off => rw [itemSd_addr]; rfl
  | _ => simp [itemSd, dataItem, dirSize, DataItem.size, Link.blank, VerifiedAsm.Item.leBytes, ByteArray.size]

theorem dirBytes_itemSd (L : Link.Linked) (o : VerifiedCC.Compile.Opts) (u : Mx.Unit)
    (it : LeanCFrontend.Ast.DataItem) (bs : List UInt8) (h : itemBytesAt (symNat L) o u it = some bs) (a : Nat) :
    L.dirBytes (itemSd o u it) a = some bs := by
  cases it with
  | addr s off =>
    simp only [itemBytesAt, Option.map_eq_some_iff] at h
    obtain ⟨S, hS, rfl⟩ := h
    rw [itemSd_addr]
    exact dirBytes_addr L o u s off S hS a
  | zeros n =>
    simp only [itemBytesAt, itemBytes, Option.some.injEq] at h; subst h
    by_cases hn : n = 0
    · subst hn; simp [itemSd, dataItem, Link.Linked.dirBytes, Link.blank]
    · simp [itemSd, dataItem, Link.Linked.dirBytes, Link.blank, ByteArray.size_empty, Ne.symm hn]
  | int w v | float32 v | float64 v | float80 v | float128 v =>
    simp only [itemBytesAt, itemBytes, Option.some.injEq] at h; subst h
    simp [itemSd, dataItem, Link.Linked.dirBytes, dirSize]
  | labelAddr =>
    simp only [itemBytesAt, itemBytes, Option.some.injEq] at h; subst h
    simp [itemSd, dataItem, Link.Linked.dirBytes, Link.blank, ByteArray.size_empty]

/-! ## Runs of directives in a piece -/

/-- The total size of directives. -/
def sizeOf (ds : List Link.SDir) : Nat := (ds.map (·.size)).sum

theorem sizeOf_append (a b : List Link.SDir) : sizeOf (a ++ b) = sizeOf a + sizeOf b := by
  simp [sizeOf, List.sum_append]

theorem sizeOf_cons (d : Link.SDir) (b : List Link.SDir) : sizeOf (d :: b) = d.size + sizeOf b := by
  simp [sizeOf]

/-- Each directive with its address, from `a`. -/
def addrsFrom : Nat → List Link.SDir → List (Nat × Link.SDir)
  | _, [] => []
  | a, d :: ds => (a, d) :: addrsFrom (a + d.size) ds

theorem withAddrs_fold : ∀ (ds : List Link.SDir) (acc : List (Nat × Link.SDir)) (a : Nat),
    (ds.foldl (fun (acc : List (Nat × Link.SDir) × Nat) d => (acc.1 ++ [(acc.2, d)], acc.2 + d.size)) (acc, a)).1 =
      acc ++ addrsFrom a ds
  | [], acc, a => by simp [addrsFrom]
  | d :: ds, acc, a => by
    simp only [List.foldl_cons, addrsFrom]
    rw [withAddrs_fold ds]; simp

theorem withAddrs_eq (p : Link.Piece) : p.withAddrs = addrsFrom p.base p.dirs := by
  simp only [Link.Piece.withAddrs]; rw [withAddrs_fold]; simp

theorem addrsFrom_append : ∀ (a : Nat) (xs ys : List Link.SDir),
    addrsFrom a (xs ++ ys) = addrsFrom a xs ++ addrsFrom (a + sizeOf xs) ys
  | a, [], ys => by simp [addrsFrom, sizeOf]
  | a, x :: xs, ys => by
    simp only [List.cons_append, addrsFrom, addrsFrom_append (a + x.size) xs ys, sizeOf_cons, List.cons_append,
      Nat.add_assoc]

theorem leBytesNat_length : ∀ (n x : Nat), (X86Asm.Encode.leBytesNat n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [X86Asm.Encode.leBytesNat, leBytesNat_length n]

theorem leBytes_length' (n : Nat) (v : Int) : (X86Asm.Encode.leBytes n v).length = n :=
  leBytesNat_length _ _

theorem toList_loop_length (bs : ByteArray) : ∀ (n i : Nat) (r : List UInt8), bs.size - i = n →
    (ByteArray.toList.loop bs i r).length = r.length + (bs.size - i)
  | 0, i, r, h => by
    rw [ByteArray.toList.loop]; simp [show ¬ i < bs.size by omega]; omega
  | n + 1, i, r, h => by
    rw [ByteArray.toList.loop]; simp [show i < bs.size by omega]
    rw [toList_loop_length bs n (i+1) _ (by omega)]; simp; omega

theorem ByteArray.length_toList' (bs : ByteArray) : bs.toList.length = bs.size := by
  simp only [ByteArray.toList]; rw [toList_loop_length bs _ 0 [] rfl]; simp

theorem wordBytes_length (L : Link.Linked) {n : Nat} {e : ConstExpr} {a : Nat} {bs : List UInt8}
    (h : L.wordBytes n e a = some bs) : bs.length = n := by
  unfold Link.Linked.wordBytes at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact leBytes_length' _ _
  · next x y _ =>
    cases hx : L.symValue x <;> cases hy : L.symValue y <;> simp [hx, hy, bind, Option.bind] at h
    subst h; exact leBytes_length' _ _
  all_goals first
    | cases h
    | (cases hf : X86Asm.X86.wordFixup n e <;> simp only [hf, bind, Option.bind] at h
       · cases h
       · next f =>
         cases hv : X86Asm.Encode.Fixup.value L.symValue a f L.modValue <;> simp only [hv] at h
         · cases h
         · simp only [Option.some.injEq] at h; subst h; exact leBytes_length' _ _)

theorem dirBytes_length (L : Link.Linked) {d : Link.SDir} {a : Nat} {bs : List UInt8}
    (h : L.dirBytes d a = some bs) : bs.length = d.size := by
  unfold Link.Linked.dirBytes at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; simp [*]
    · cases h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; rw [ByteArray.length_toList']; assumption
    · split at h
      · simp only [Option.some.injEq] at h; subst h; simp
      · cases h
  · split at h
    · rw [wordBytes_length L h]; assumption
    · cases h
  · cases h

/-- The bytes of a run of directives placed from `a`. -/
def runBytes (L : Link.Linked) : Nat → List Link.SDir → Option (List UInt8)
  | _, [] => some []
  | a, d :: ds => do
    let bs ← L.dirBytes d a
    let rest ← runBytes L (a + d.size) ds
    some (bs ++ rest)

theorem runBytes_cons (L : Link.Linked) {a : Nat} {d : Link.SDir} {ds : List Link.SDir} {bss : List UInt8}
    (h : runBytes L a (d :: ds) = some bss) :
    ∃ b r, L.dirBytes d a = some b ∧ runBytes L (a + d.size) ds = some r ∧ bss = b ++ r := by
  simp only [runBytes] at h
  cases hb : L.dirBytes d a with
  | none => simp [hb] at h
  | some b =>
    cases hr : runBytes L (a + d.size) ds with
    | none => simp [hb, hr] at h
    | some r => simp [hb, hr] at h; exact ⟨b, r, rfl, rfl, h.symm⟩

theorem runBytes_append (L : Link.Linked) : ∀ (a : Nat) (xs ys : List Link.SDir) (bx by' : List UInt8),
    runBytes L a xs = some bx → runBytes L (a + sizeOf xs) ys = some by' →
      runBytes L a (xs ++ ys) = some (bx ++ by')
  | a, [], ys, bx, by', hx, hy => by
    simp only [runBytes, Option.some.injEq] at hx; subst hx; simpa [sizeOf] using hy
  | a, x :: xs, ys, bx, by', hx, hy => by
    obtain ⟨b, r, hb, hr, rfl⟩ := runBytes_cons L hx
    rw [sizeOf_cons, ← Nat.add_assoc] at hy
    simp only [List.cons_append, runBytes, hb, runBytes_append L (a + x.size) xs ys r by' hr hy]
    simp

/-- Memory holds a run's bytes when it holds each directive's. -/
theorem mem_of_run (L : Link.Linked) (mem : Nat → Option (BitVec 8)) :
    ∀ (ds : List Link.SDir) (a : Nat) (bss : List UInt8),
      (∀ x ∈ addrsFrom a ds, ∃ bs, L.dirBytes x.2 x.1 = some bs ∧
        ∀ i (h : i < bs.length), mem (x.1 + i) = some bs[i].toBitVec) →
      runBytes L a ds = some bss → ∀ i (h : i < bss.length), mem (a + i) = some bss[i].toBitVec
  | [], a, bss, _, hr, i, hi => by
    simp only [runBytes, Option.some.injEq] at hr; subst hr; simp at hi
  | d :: ds, a, bss, hm, hr, i, hi => by
    obtain ⟨b, r, hb, hr', rfl⟩ := runBytes_cons L hr
    obtain ⟨b', hb', hmem⟩ := hm (a, d) (by simp [addrsFrom])
    rw [hb] at hb'; cases hb'
    have hlen := dirBytes_length L hb
    by_cases hlt : i < b.length
    · rw [List.getElem_append_left hlt]; exact hmem i hlt
    · have hi' : i - b.length < r.length := by simp at hi; omega
      have := mem_of_run L mem ds (a + d.size) r (fun x hx => hm x (by simp [addrsFrom, hx])) hr'
        (i - b.length) hi'
      rw [List.getElem_append_right (by omega)]
      rw [← hlen, show a + b.length + (i - b.length) = a + i by omega] at this
      exact this

/-- **Memory of a run in a piece**: in a linked program whose initial data
memory is `mem` (`Link.InitMem`), a run `mid` of the directives of one of
our units' `.rodata` or `.data` pieces, at offset `sizeOf pre`, has its
bytes in memory. -/
theorem InitMem.run {L : Link.Linked} {mem : Nat → Option (BitVec 8)} (hI : Link.InitMem L mem)
    {p : Link.Piece} (hp : p ∈ L.pieces) (hf : p.foreign = false) (hk : p.kind = .rodata ∨ p.kind = .data)
    {pre mid post : List Link.SDir} (hd : p.dirs = pre ++ mid ++ post) {bss : List UInt8}
    (hr : runBytes L (p.base + sizeOf pre) mid = some bss) :
    ∀ i (h : i < bss.length), mem (p.base + sizeOf pre + i) = some bss[i].toBitVec := by
  apply mem_of_run L mem mid _ bss _ hr
  intro x hx
  apply hI.bytes p hp hf hk x
  rw [withAddrs_eq, hd, addrsFrom_append, addrsFrom_append]
  simp [hx]

/-! ## Lowering -/

theorem lower_append : ∀ (pos : Nat) (xs ys : List EItem),
    (EItem.lower pos (xs ++ ys)).2 = (EItem.lower pos xs).2 ++ (EItem.lower (pos + sizeOf (EItem.lower pos xs).2) ys).2
  | pos, [], ys => by simp [EItem.lower, sizeOf]
  | pos, x :: xs, ys => by
    cases x with
    | dir d =>
      simp only [List.cons_append, EItem.lower, sizeOf_cons]
      rw [lower_append (pos + dirSize d) xs ys, Nat.add_assoc]
    | zero n =>
      simp only [List.cons_append, EItem.lower, sizeOf_cons]
      rw [lower_append (pos + n) xs ys, Nat.add_assoc]; rfl
    | align k =>
      simp only [List.cons_append, EItem.lower, sizeOf_cons]
      rw [lower_append (pos + (2 ^ k - pos % 2 ^ k) % 2 ^ k) xs ys, Nat.add_assoc]; rfl

/-- The length of a global's initialiser. -/
def initLen (items : Array LeanCFrontend.Ast.DataItem) : Nat := (items.toList.map DataItem.size).sum

/-- The directives of a defined global after its label: its data (zero
fill for `.bss`) and the padding to its size. -/
def globalSds (o : VerifiedCC.Compile.Opts) (u : Mx.Unit) (g : Lc.Global) (items : Array LeanCFrontend.Ast.DataItem)
    (bss : Bool) : List Link.SDir :=
  (if bss then [Link.blank (initLen items)] else items.toList.map (itemSd o u)) ++
    (if initLen items < g.size then [Link.blank (g.size - initLen items)] else [])

/-- `.align`'s padding reaches a multiple of the alignment. -/
theorem pad_aligned (pos q : Nat) (hq : 0 < q) : (pos + (q - pos % q) % q) % q = 0 := by
  have hr := Nat.mod_lt pos hq
  have hd := Nat.div_add_mod pos q
  by_cases h0 : pos % q = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, h0]
  · rw [Nat.mod_eq_of_lt (by omega : q - pos % q < q)]
    have : pos + (q - pos % q) = q * (pos / q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [this, Nat.mul_mod_right]

theorem lower_emitGlobal (o : VerifiedCC.Compile.Opts) (u : Mx.Unit) (g : Lc.Global)
    (items : Array LeanCFrontend.Ast.DataItem) (bss : Bool) (pos : Nat) :
    ∃ pad, (EItem.lower pos (emitGlobal o u g items bss)).2 =
      Link.blank pad :: ⟨.label (symLabel o g.name), 0⟩ :: globalSds o u g items bss ∧
      (pos + pad) % 2 ^ Nat.log2 g.align = 0 := by
  refine ⟨(2 ^ Nat.log2 g.align - pos % 2 ^ Nat.log2 g.align) % 2 ^ Nat.log2 g.align, ?_,
    pad_aligned _ _ (Nat.two_pow_pos _)⟩
  simp only [emitGlobal, List.cons_append, List.nil_append, EItem.lower]
  rw [lower_append]
  simp only [List.cons.injEq, true_and]
  constructor
  · rfl
  · simp only [globalSds]
    congr 1
    · cases bss
      · simp [lower_items]
      · rfl
    · unfold initLen
      by_cases h : (items.toList.map DataItem.size).sum < g.size <;>
        simp only [h, ite_true, ite_false, EItem.lower] <;> rfl

/-- The initial bytes of a defined global, its address words resolved by
`sym`: the encodings of its items, then zeros to its size. -/
def globalBytes (sym : String → Option Nat) (o : VerifiedCC.Compile.Opts) (u : Mx.Unit) (g : Lc.Global)
    (items : Array LeanCFrontend.Ast.DataItem) : Option (List UInt8) :=
  (items.toList.mapM (itemBytesAt sym o u)).map fun bs => bs.flatten ++ List.replicate (g.size - initLen items) 0

theorem runBytes_blank (L : Link.Linked) (a n : Nat) : runBytes L a [Link.blank n] = some (List.replicate n 0) := by
  by_cases hn : n = 0
  · subst hn; simp [runBytes, Link.Linked.dirBytes, Link.blank, bind, Option.bind]
  · simp [runBytes, Link.Linked.dirBytes, Link.blank, ByteArray.size_empty, Ne.symm hn, bind, Option.bind]

theorem runBytes_items (L : Link.Linked) (o : VerifiedCC.Compile.Opts) (u : Mx.Unit) :
    ∀ (items : List LeanCFrontend.Ast.DataItem) (bss : List (List UInt8)) (a : Nat),
      items.mapM (itemBytesAt (symNat L) o u) = some bss →
      runBytes L a (items.map (itemSd o u)) = some bss.flatten
  | [], bss, a, h => by simp at h; subst h; rfl
  | it :: its, bss, a, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hb : itemBytesAt (symNat L) o u it with
    | none => simp [hb] at h
    | some b =>
      cases hr : its.mapM (itemBytesAt (symNat L) o u) with
      | none => simp [hb, hr] at h
      | some r =>
        simp [hb, hr, pure] at h; subst h
        have := runBytes_append L a [itemSd o u it] (its.map (itemSd o u)) b r.flatten
          (by simp [runBytes, dirBytes_itemSd L o u it b hb, bind, Option.bind])
          (runBytes_items L o u its r _ hr)
        simpa using this

/-- **A global's bytes**: the directives after a defined global's label in
`.rodata` or `.data` have as bytes `globalBytes`. -/
theorem runBytes_global (L : Link.Linked) (o : VerifiedCC.Compile.Opts) (u : Mx.Unit) (g : Lc.Global)
    (items : Array LeanCFrontend.Ast.DataItem) (bs : List UInt8)
    (h : globalBytes (symNat L) o u g items = some bs) (a : Nat) :
    runBytes L a (globalSds o u g items false) = some bs := by
  simp only [globalBytes, Option.map_eq_some_iff] at h
  obtain ⟨bss, hm, rfl⟩ := h
  simp only [globalSds, Bool.false_eq_true, ite_false]
  split
  · exact runBytes_append L _ _ _ _ _ (runBytes_items L o u _ bss a hm) (runBytes_blank L _ _)
  · next hlt =>
    rw [show g.size - initLen items = 0 by omega]
    simpa using runBytes_items L o u _ bss a hm

/-! ## A global in its section -/

theorem globalKind_ne_text (g : Lc.Global) (items : Array LeanCFrontend.Ast.DataItem) :
    globalKind g items ≠ .text := by
  unfold globalKind; split
  · simp
  · split <;> simp

/-- A defined global is placed as `blank pad`, its label, then
`globalSds`, inside the model section of its kind. -/
theorem section_of_global (o : VerifiedCC.Compile.Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment)
    {g : Lc.Global} {items : Array LeanCFrontend.Ast.DataItem} (hg : g ∈ u.globals) (hi : g.init = some items) :
    ∃ s ∈ (emitUnit o u alloc).sections, s.kind = globalKind g items ∧ s.align = secAlign u (globalKind g items) ∧
      ∃ pre post pad, s.dirs = pre ++ Link.blank pad :: ⟨.label (symLabel o g.name), 0⟩ ::
        (globalSds o u g items (globalKind g items == .bss) ++ post) ∧
        (sizeOf pre + pad) % 2 ^ Nat.log2 g.align = 0 := by
  -- the global in the list of its kind
  have hdef : (g, items, globalKind g items) ∈
      u.globals.filterMap (fun g => g.init.map fun items => (g, items, globalKind g items)) :=
    List.mem_filterMap.mpr ⟨g, hg, by simp [hi]⟩
  generalize hk : globalKind g items = k at hdef ⊢
  generalize hD : u.globals.filterMap (fun g => g.init.map fun items => (g, items, globalKind g items)) = D at hdef
  have hmem : (g, items, k) ∈ D.filter (·.2.2 == k) := List.mem_filter.mpr ⟨hdef, by simp⟩
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hmem
  let es := (D.filter (·.2.2 == k)).flatMap fun (x : Lc.Global × Array LeanCFrontend.Ast.DataItem × Link.SecKind) =>
    emitGlobal o u x.1 x.2.1 (k == .bss)
  have hes : es = (A.flatMap fun (x : Lc.Global × Array LeanCFrontend.Ast.DataItem × Link.SecKind) =>
      emitGlobal o u x.1 x.2.1 (k == .bss)) ++ emitGlobal o u g items (k == .bss) ++
      (B.flatMap fun (x : Lc.Global × Array LeanCFrontend.Ast.DataItem × Link.SecKind) =>
        emitGlobal o u x.1 x.2.1 (k == .bss)) := by
    simp only [es, hAB, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hne : es ≠ [] := by
    rw [hes]; obtain ⟨pad, hp, -⟩ := lower_emitGlobal o u g items (k == .bss) 0
    simp [emitGlobal]
  -- the section's directives
  have hdirs : ∃ pre post pad, (EItem.lower 0 (.dir (.label (startLabel o k)) :: es)).2 =
      pre ++ Link.blank pad :: ⟨.label (symLabel o g.name), 0⟩ :: (globalSds o u g items (k == .bss) ++ post) ∧
      (sizeOf pre + pad) % 2 ^ Nat.log2 g.align = 0 := by
    rw [hes, ← List.cons_append, ← List.cons_append, lower_append, lower_append]
    obtain ⟨pad, hp, hpad⟩ := lower_emitGlobal o u g items (k == .bss)
      (0 + sizeOf (EItem.lower 0 (.dir (.label (startLabel o k)) :: A.flatMap fun x => emitGlobal o u x.1 x.2.1 (k == .bss))).2)
    exact ⟨_, _, pad, by rw [hp, List.append_assoc, List.cons_append, List.cons_append], by
      rw [Nat.zero_add] at hpad; exact hpad⟩
  obtain ⟨pre, post, pad, hd, hpad⟩ := hdirs
  refine ⟨{ kind := k, start := startLabel o k, dirs := (EItem.lower 0 (.dir (.label (startLabel o k)) :: es)).2, align := secAlign u k },
    ?_, rfl, rfl, pre, post, pad, hd, hpad⟩
  have hkt : k ≠ .text := hk ▸ globalKind_ne_text g items
  simp only [emitUnit, List.mem_map, List.mem_filter]
  refine ⟨(k, EItem.lower 0 (.dir (.label (startLabel o k)) :: es)), ⟨(k, es), ⟨?_, ?_⟩, rfl⟩, rfl⟩
  · subst hD
    cases k with
    | text => exact absurd rfl hkt
    | rodata => simp [es]
    | data => simp [es]
    | bss => simp [es]
  · cases h : es with
    | nil => exact absurd h hne
    | cons _ _ => rfl

/-! ## The linked pieces -/

theorem mem_insertBy {α : Type} (key : α → Nat) (x y : α) :
    ∀ l : List α, y ∈ Link.insertBy key x l ↔ y = x ∨ y ∈ l
  | [] => by simp [Link.insertBy]
  | z :: zs => by
    simp only [Link.insertBy]
    split
    · simp
    · simp only [List.mem_cons, mem_insertBy key x y zs]
      constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]

theorem mem_sortBy {α : Type} (key : α → Nat) (y : α) :
    ∀ l : List α, y ∈ Link.sortBy key l ↔ y ∈ l
  | [] => by simp [Link.sortBy]
  | z :: zs => by
    simp only [Link.sortBy, List.foldr_cons] at *
    rw [mem_insertBy]
    have := mem_sortBy key y zs
    simp only [Link.sortBy] at this
    simp [this]

theorem link_pieces {cs : List Link.Component} {envRet : Kraken.Label} {L : Link.Linked}
    (h : Link.link cs envRet prof = .ok L) :
    L.pieces = Link.sortBy (·.base)
      (cs.zipIdx.flatMap fun (c, i) => c.pieces.map fun p => Link.erase cs i p c) := by
  have key : ∀ (b : Prop) [Decidable b] (x : Link.Linked) (e : List Link.LinkError),
      (if b then Except.ok x else Except.error e) = Except.ok L → L = x := by
    intro b _ x e h
    by_cases hb : b
    · simp only [hb, ite_true, Except.ok.injEq] at h; exact h.symm
    · simp [hb] at h
  unfold Link.link at h
  rw [key _ _ _ h]

/-- A directive that is no label. -/
def NoLabel (d : Link.SDir) : Prop := ∀ l, d.directive ≠ .label l

theorem erase_dirs_noLabel (cs : List Link.Component) (i : Nat) (c : Link.Component)
    (d : Link.SDir) (hd : NoLabel d) :
    (match d.directive with
      | .label l => if c.defs.any (·.name == l) && Link.preempted cs i l then
          (⟨.byteArray ByteArray.empty, d.size⟩ : Link.SDir) else d
      | _ => d) = d := by
  split
  · next l h => exact absurd h (hd l)
  · rfl

theorem globalSds_noLabel (o : VerifiedCC.Compile.Opts) (u : Mx.Unit) (g : Lc.Global)
    (items : Array LeanCFrontend.Ast.DataItem) (bss : Bool) : ∀ d ∈ globalSds o u g items bss, NoLabel d := by
  intro d hd l
  simp only [globalSds, List.mem_append] at hd
  rcases hd with hd | hd
  · cases bss
    · simp only [Bool.false_eq_true, ite_false, List.mem_map] at hd
      obtain ⟨it, _, rfl⟩ := hd
      cases it <;> simp [itemSd, dataItem, Link.blank]
    · simp only [ite_true, List.mem_singleton] at hd; subst hd; simp [Link.blank]
  · split at hd
    · simp only [List.mem_singleton] at hd; subst hd; simp [Link.blank]
    · cases hd

theorem sizeOf_map_erase (cs : List Link.Component) (i : Nat) (c : Link.Component) (ds : List Link.SDir) :
    sizeOf (ds.map fun d => match d.directive with
      | .label l => if c.defs.any (·.name == l) && Link.preempted cs i l then
          (⟨.byteArray ByteArray.empty, d.size⟩ : Link.SDir) else d
      | _ => d) = sizeOf ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons, sizeOf_cons, sizeOf_cons, ih]
    congr 1
    split
    · split <;> rfl
    · rfl

/-- **A defined global in the linked program**: one of our units' pieces
holds, after the global's label at offset `sizeOf pre`, its directives
`globalSds`. -/
theorem linked_global {cs : List Link.Component} {envRet : Kraken.Label} {L : Link.Linked}
    (hl : Link.link cs envRet prof = .ok L) {i : Nat} {c : Link.Component} (hc : cs[i]? = some c)
    {o : VerifiedCC.Compile.Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj} {bases : List Nat}
    (hobj : emit o u alloc = .ok obj) (hcomp : c = obj.component bases) (hlen : obj.sections.length ≤ bases.length)
    {g : Lc.Global} {items : Array LeanCFrontend.Ast.DataItem} (hg : g ∈ u.globals) (hi : g.init = some items)
    (hkeep : (c.defs.any (·.name == symLabel o g.name) && Link.preempted cs i (symLabel o g.name)) = false) :
    ∃ p ∈ L.pieces, p.foreign = false ∧ p.kind = globalKind g items ∧
      (∃ (j : Nat) (s : ObjSection), obj.sections[j]? = some s ∧ bases[j]? = some p.base ∧ s.align = secAlign u (globalKind g items)) ∧
      ∃ pre post, p.dirs = pre ++ ⟨.label (symLabel o g.name), 0⟩ ::
        (globalSds o u g items (globalKind g items == .bss) ++ post) ∧
        sizeOf pre % 2 ^ Nat.log2 g.align = 0 := by
  obtain ⟨s, hs, hk, hsa, pre, post, pad, hd, hpad⟩ := section_of_global o u alloc hg hi
  have hsec : obj.sections = (emitUnit o u alloc).sections := ((emit_ok_eq hobj).2.1)
  rw [← hsec] at hs
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
  have hjb : j < bases.length := by omega
  let p : Link.Piece := { foreign := false, kind := obj.sections[j].kind, base := bases[j], dirs := obj.sections[j].dirs }
  have hpc : p ∈ c.pieces := by
    rw [hcomp]; simp only [Object.component, List.mem_map]
    exact ⟨(obj.sections[j], bases[j]), List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩, rfl⟩
  have hci : (c, i) ∈ cs.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]; simpa using hc
  refine ⟨Link.erase cs i p c, ?_, ?_, ?_, ⟨j, obj.sections[j], List.getElem?_eq_getElem _, by simp [Link.erase, p, List.getElem?_eq_getElem hjb], ?_⟩, ?_⟩
  · rw [link_pieces hl, mem_sortBy, List.mem_flatMap]
    exact ⟨(c, i), hci, List.mem_map.mpr ⟨p, hpc, rfl⟩⟩
  · simp [Link.erase, hcomp, Object.component]
  · simpa [Link.erase] using hk
  · rw [hsa]
  · let f : Link.SDir → Link.SDir := fun d => match d.directive with
      | .label l => if c.defs.any (·.name == l) && Link.preempted cs i l then
          (⟨.byteArray ByteArray.empty, d.size⟩ : Link.SDir) else d
      | _ => d
    have hfs : ∀ d, (f d).size = d.size := by
      intro d; simp only [f]; split
      · split <;> rfl
      · rfl
    have hsz : ∀ l : List Link.SDir, sizeOf (l.map f) = sizeOf l := by
      intro l; induction l with
      | nil => rfl
      | cons d l ih => rw [List.map_cons, sizeOf_cons, sizeOf_cons, ih, hfs]
    refine ⟨pre.map f ++ [f (Link.blank pad)], post.map f, ?_, ?_⟩
    rotate_left
    · rw [sizeOf_append, hsz, show sizeOf [f (Link.blank pad)] = pad by
        simp only [sizeOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hfs]; rfl]
      exact hpad
    have hG : (globalSds o u g items (globalKind g items == .bss)).map f = globalSds o u g items (globalKind g items == .bss) := by
      conv => rhs; rw [← List.map_id (globalSds o u g items _)]
      apply List.map_congr_left
      intro d hd
      exact erase_dirs_noLabel cs i c d (globalSds_noLabel o u g items _ d hd)
    have hlab : f ⟨.label (symLabel o g.name), 0⟩ = ⟨.label (symLabel o g.name), 0⟩ := by
      simp only [f, hkeep]; rfl
    show p.dirs.map f = _
    simp only [p, hd, List.map_append, List.map_cons, hlab, hG]
    simp

/-! ## Permissions -/

/-- A defined global goes to `.rodata` exactly when it is read-only and
its initialiser holds no address (`hasAddr`). -/
theorem globalKind_rodata_iff (g : Lc.Global) (items : Array LeanCFrontend.Ast.DataItem) :
    globalKind g items = .rodata ↔ g.readOnly = true ∧ hasAddr items = false := by
  unfold globalKind
  cases g.readOnly <;> cases hasAddr items
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false, false_and, iff_false]; split <;> simp
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false, false_and, iff_false]; split <;> simp
  · simp
  · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, and_false, iff_false]
    split <;> simp

/-- The pieces' order: each ends before the next starts, in section order. -/
def PieceLe (p q : Link.Piece) : Prop := p.hi ≤ q.base ∧ p.kind.rank ≤ q.kind.rank

theorem pairwise_of_adj : ∀ l : List Link.Piece,
    (∀ x ∈ l.zip l.tail, x.1.hi ≤ x.2.base ∧ x.1.kind.rank ≤ x.2.kind.rank) → l.Pairwise PieceLe
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | p :: q :: rest, h => by
    have hq := pairwise_of_adj (q :: rest) (fun x hx => h x (by simp at hx ⊢; exact Or.inr hx))
    have hpq : p.hi ≤ q.base ∧ p.kind.rank ≤ q.kind.rank := h (p, q) (by simp)
    refine List.Pairwise.cons ?_ hq
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hpq
    · have hqr := List.rel_of_pairwise_cons hq hr
      have : q.base ≤ q.hi := Nat.le_add_right _ _
      exact ⟨by have := hqr.1; omega, Nat.le_trans hpq.2 hqr.2⟩

theorem wf_sorted {L : Link.Linked} (h : L.wfErrors = []) : L.pieces.Pairwise PieceLe := by
  unfold Link.Linked.wfErrors at h
  simp only [List.append_eq_nil_iff] at h
  apply pairwise_of_adj
  intro x hx
  have := List.filterMap_eq_nil_iff.mp h.1.1.1.1.1.1 x hx
  split at this
  · assumption
  · cases this


theorem hi_le_last : ∀ (l : List Link.Piece) (d : Link.Piece), l.Pairwise PieceLe → ∀ x ∈ l,
    x.hi ≤ (l.getLast?.getD d).hi
  | [], _, _, x, hx => by cases hx
  | [y], _, _, x, hx => by simp at hx; subst hx; simp
  | y :: z :: zs, d, hp, x, hx => by
    have hl : (y :: z :: zs).getLast?.getD d = (z :: zs).getLast?.getD d := by
      simp [List.getLast?_cons_cons]
    rw [hl]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · have hlast : (z :: zs).getLast?.getD d ∈ z :: zs := by
        rw [List.getLast?_eq_some_getLast (by simp)]; exact List.getLast_mem _
      have h1 := (List.rel_of_pairwise_cons hp hlast).1
      have h2 : ((z :: zs).getLast?.getD d).base ≤ ((z :: zs).getLast?.getD d).hi := Nat.le_add_right _ _
      omega
    · exact hi_le_last (z :: zs) d (List.Pairwise.of_cons hp) x (by simpa using hx)

theorem pairwise_total {R : Link.Piece → Link.Piece → Prop} : ∀ {l : List Link.Piece}, l.Pairwise R →
    ∀ {x y}, x ∈ l → y ∈ l → x = y ∨ R x y ∨ R y x
  | [], _, _, _, hx, _ => by cases hx
  | z :: zs, hp, x, y, hx, hy => by
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (List.rel_of_pairwise_cons hp hy))
    · exact Or.inr (Or.inr (List.rel_of_pairwise_cons hp hx))
    · exact pairwise_total (List.Pairwise.of_cons hp) hx hy

/-- **Read-only data**: in a well-formed linked program, every byte of a
`.rodata` piece is read-only in its image. -/
theorem rodata_readOnly {L : Link.Linked} (h : L.wfErrors = []) (st : Link.Linked.Stack) {p : Link.Piece}
    (hp : p ∈ L.pieces) (hk : p.kind = .rodata) {a : Nat} (h1 : p.base ≤ a) (h2 : a < p.hi) :
    (L.toImage st).ReadOnlyAt a := by
  have hs : (L.ofKind .rodata).Pairwise PieceLe := (wf_sorted h).filter _
  have hm : p ∈ L.ofKind .rodata := List.mem_filter.mpr ⟨hp, by simp [hk]⟩
  have hne : L.ofKind .rodata ≠ [] := List.ne_nil_of_mem hm
  refine ⟨L.hull .rodata, by simp [Link.Linked.toImage, hne], ?_, ?_⟩
  · unfold Link.Linked.hull
    revert hs hm
    cases L.ofKind .rodata with
    | nil => intro _ hm; cases hm
    | cons q qs =>
      intro hs hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact h1
      · have h3 := (List.rel_of_pairwise_cons hs hm).1
        have h4 : q.base ≤ q.hi := Nat.le_add_right _ _
        simp only; omega
  · unfold Link.Linked.hull
    revert hs hm
    cases L.ofKind .rodata with
    | nil => intro _ hm; cases hm
    | cons q qs =>
      intro hs hm
      have := hi_le_last (q :: qs) q hs p hm
      have hl : (q :: qs).getLast?.getD q = qs.getLast?.getD q := by
        cases qs <;> simp [List.getLast?_cons_cons]
      rw [hl] at this
      simp only; omega

/-- **Writable data**: in a well-formed linked program, no byte of a
`.data` or `.bss` piece outside the kept ranges (`Linked.relro`) is
read-only in its image. -/
theorem data_not_readOnly {L : Link.Linked} (h : L.wfErrors = []) (st : Link.Linked.Stack) {p : Link.Piece}
    (hp : p ∈ L.pieces) (hk : p.kind = .data ∨ p.kind = .bss) {a : Nat} (h1 : p.base ≤ a)
    (hrel : ∀ r ∈ L.relro, a < r.1 ∨ r.2 ≤ a) :
    ¬ (L.toImage st).ReadOnlyAt a := by
  rintro ⟨r, hr, hr1, hr2⟩
  simp only [Link.Linked.toImage, List.mem_append] at hr
  rcases hr with hr | hr
  case inr => rcases hrel r hr with h' | h' <;> omega
  have hs := wf_sorted h
  by_cases hne : L.ofKind .rodata = []
  · simp [hne] at hr
  · simp only [hne, ite_false, List.mem_singleton] at hr
    subst hr
    unfold Link.Linked.hull at hr2
    revert hr2
    have hsub : ∀ q ∈ L.ofKind .rodata, q ∈ L.pieces ∧ q.kind = .rodata := by
      intro q hq; have := List.mem_filter.mp hq; simpa using this
    cases hof : L.ofKind .rodata with
    | nil => exact absurd hof hne
    | cons q qs =>
      intro hr2
      have hlast : qs.getLast?.getD q ∈ q :: qs := by
        cases qs with
        | nil => simp
        | cons _ _ => simp only [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.getD_some]; exact List.mem_cons_of_mem _ (List.getLast_mem _)
      obtain ⟨hlp, hlk⟩ := hsub _ (hof ▸ hlast)
      have hrank : ∀ x y : Link.Piece, x.kind = .rodata → (y.kind = .data ∨ y.kind = .bss) → ¬ y.kind.rank ≤ x.kind.rank := by
        intro x y hx hy; rcases hy with hy | hy <;> simp [hx, hy, Link.SecKind.rank]
      rcases pairwise_total hs hlp hp with heq | hle | hle
      · rw [heq] at hlk; rcases hk with hk | hk <;> rw [hk] at hlk <;> cases hlk
      · have := hle.1; simp only at hr2; omega
      · exact absurd hle.2 (hrank _ _ hlk hk)


/-! ## Resolving the address words -/

/-- `globalBytes` is defined when every name the initialiser's address
words refer to has an address. -/
theorem globalBytes_isSome (sym : String → Option Nat) (o : VerifiedCC.Compile.Opts) (u : Mx.Unit)
    (g : Lc.Global) (items : Array LeanCFrontend.Ast.DataItem)
    (h : ∀ s off, LeanCFrontend.Ast.DataItem.addr s off ∈ items.toList → (sym (refLabel o u s)).isSome) :
    (globalBytes sym o u g items).isSome := by
  simp only [globalBytes, Option.isSome_map]
  generalize items.toList = l at h
  induction l with
  | nil => rfl
  | cons it its ih =>
    simp only [List.mapM_cons, bind, Option.bind]
    have hit : (itemBytesAt sym o u it).isSome := by
      cases it with
      | addr s off => simpa [itemBytesAt] using h s off (by simp)
      | _ => rfl
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hit
    have hr := ih (fun s off hm => h s off (by simp [hm]))
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hr
    simp [hb, hr, pure]

/-! ## `Emit.data` -/

/-- **Label placement**: a label of a piece is at the piece's base plus
the size of the directives before it. It holds in every well-formed
linked program (`labelPlacement`: `L.wfErrors = []` makes the pieces
sorted and disjoint, below `2 ^ 47`, with every label defined once). -/
def LabelPlacement (L : Link.Linked) : Prop :=
  ∀ p ∈ L.pieces, ∀ (pre : List Link.SDir) (l : Kraken.Label) (post : List Link.SDir),
    p.dirs = pre ++ ⟨.label l, 0⟩ :: post → symNat L l = some (p.base + sizeOf pre)

/-- The flat layout's symbol addresses are `symNat` of the symbols'
linked names (`Emit.symName`). -/
theorem layout_symAddr (L : Link.Linked) (objs : List Obj) (st : Link.Linked.Stack) {F : VerifiedCC.Target.Open.Iface}
    (s : C.Sym) :
    (Emit.layout L objs st F).symAddr s = (Emit.symName objs s).bind (symNat L) := rfl

theorem sizeOf_globalSds (o : VerifiedCC.Compile.Opts) (u : Mx.Unit) (g : Lc.Global)
    (items : Array LeanCFrontend.Ast.DataItem) (bss : Bool) :
    sizeOf (globalSds o u g items bss) = max (initLen items) g.size := by
  have hi : sizeOf (items.toList.map (itemSd o u)) = initLen items := by
    simp only [sizeOf, initLen, List.map_map]
    congr 1; apply List.map_congr_left; intro it _; exact itemSd_size o u it
  simp only [globalSds, sizeOf_append]
  cases bss
  · simp only [Bool.false_eq_true, ite_false, hi]
    split <;> simp [sizeOf, Link.blank] <;> omega
  · simp only [ite_true]
    split <;> simp [sizeOf, Link.blank] <;> omega

/-- **`Emit.data`** (COMPILER-ARCH.md, section 3.5; for lane C's
`Bridge.init`). In a linked program `L` (`Link.link cs envRet prof = .ok L`)
whose initial data memory is `mem` (`Link.InitMem`, part of
`Link.LinkLoaded`), for a component `cs[i]` that is an emitted unit
(`emit o u alloc = .ok obj`, its sections placed at `bases`) and a
defined global `g` of the unit with initialiser `items`: `g`'s symbol is
at some address `A` of the flat layout (`symNat L`, which is
`(Emit.layout L objs st F).symAddr`), and

* in `.rodata` and `.data`, the bytes from `A` are `globalBytes`: each
  item's encoding (integers and floating-point bit patterns
  little-endian, zero fill, an address word `sym + off` as the 8
  little-endian bytes of the symbol's address under the layout plus `off`,
  modulo `2 ^ 64`), then zeros up to `g.size`;
* in `.bss`, the `max (initLen items) g.size` bytes from `A` are zero.

`LabelPlacement L` holds when `L` is well formed (`labelPlacement`),
and `hkeep` (the linker does not erase `g`'s label) holds for a symbol of
external linkage (`not_preempted`): `Emit.data` is this theorem under
the loader assumption. -/
theorem Emit.data_of {cs : List Link.Component} {envRet : Kraken.Label} {L : Link.Linked}
    (hl : Link.link cs envRet prof = .ok L) {mem : Nat → Option (BitVec 8)} (hI : Link.InitMem L mem)
    (hplace : LabelPlacement L) {i : Nat} {c : Link.Component} (hc : cs[i]? = some c)
    {o : VerifiedCC.Compile.Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj} {bases : List Nat}
    (hobj : emit o u alloc = .ok obj) (hcomp : c = obj.component bases) (hlen : obj.sections.length ≤ bases.length)
    {g : Lc.Global} {items : Array LeanCFrontend.Ast.DataItem} (hg : g ∈ u.globals) (hi : g.init = some items)
    (hkeep : (c.defs.any (·.name == symLabel o g.name) && Link.preempted cs i (symLabel o g.name)) = false) :
    ∃ A, symNat L (symLabel o g.name) = some A ∧
      (globalKind g items ≠ .bss → ∀ bs, globalBytes (symNat L) o u g items = some bs →
        ∀ j (h : j < bs.length), mem (A + j) = some bs[j].toBitVec) ∧
      (globalKind g items = .bss → ∀ j, j < max (initLen items) g.size → mem (A + j) = some 0) := by
  obtain ⟨p, hp, hf, hk, -, pre, post, hd, -⟩ := linked_global hl hc hobj hcomp hlen hg hi hkeep
  have hA := hplace p hp pre _ _ hd
  refine ⟨_, hA, ?_, ?_⟩
  · intro hnb bs hbs j hj
    have hk' : p.kind = .rodata ∨ p.kind = .data := by
      rw [hk]; revert hnb; unfold globalKind; split
      · simp
      · split <;> simp
    have hbss : (globalKind g items == .bss) = false := by simpa using hnb
    rw [hbss] at hd
    have hd' : p.dirs = (pre ++ [⟨.label (symLabel o g.name), 0⟩]) ++ globalSds o u g items false ++ post := by
      rw [hd]; simp
    have hrun := runBytes_global L o u g items bs hbs (p.base + sizeOf (pre ++ [⟨.label (symLabel o g.name), 0⟩]))
    have := InitMem.run hI hp hf hk' hd' hrun j hj
    rw [sizeOf_append, show sizeOf [(⟨.label (symLabel o g.name), 0⟩ : Link.SDir)] = 0 from rfl, Nat.add_zero] at this
    exact this
  · intro hb j hj
    apply hI.zero p hp hf (hk.trans hb)
    · omega
    · have hsz : p.size = sizeOf p.dirs := rfl
      simp only [Link.Piece.hi, hsz, hd, sizeOf_append, sizeOf_cons, sizeOf_globalSds]
      show p.base + sizeOf pre + j < p.base + (sizeOf pre + (0 + (max (initLen items) g.size + sizeOf post)))
      omega

/-! ## Label placement in a well-formed linked program -/

/-- The labels of directives. -/
def dirLabels (ds : List Link.SDir) : List Kraken.Label :=
  ds.filterMap fun d => match d.directive with
    | .label l => some l
    | _ => none

theorem dirLabels_append (a b : List Link.SDir) : dirLabels (a ++ b) = dirLabels a ++ dirLabels b := by
  simp [dirLabels, List.filterMap_append]

theorem dirLabels_label (l : Kraken.Label) (post : List Link.SDir) :
    dirLabels (⟨.label l, 0⟩ :: post) = l :: dirLabels post := by
  simp [dirLabels]

theorem labelFrom_none (l : Kraken.Label) : ∀ (ds : List Link.SDir) (a : Int64), l ∉ dirLabels ds →
    Link.Linked.labelFrom l a ds = none
  | [], _, _ => rfl
  | d :: ds, a, h => by
    simp only [Link.Linked.labelFrom]
    have hd : d.directive.isLabel l = false := by
      cases hdd : d.directive <;> simp [Kraken.Directive.isLabel]
      next l' =>
        intro he; subst he; apply h; simp [dirLabels, hdd]
    rw [hd]; simp only [Bool.false_eq_true, ite_false]
    exact labelFrom_none l ds _ (fun hm => h (by
      simp only [dirLabels, List.filterMap_cons]; split <;> simp_all [dirLabels]))

theorem labelFrom_append_none (l : Kraken.Label) : ∀ (xs ys : List Link.SDir) (a : Int64), l ∉ dirLabels xs →
    Link.Linked.labelFrom l a (xs ++ ys) = Link.Linked.labelFrom l (a + Int64.ofNat (sizeOf xs)) ys
  | [], ys, a, _ => by simp [sizeOf]
  | d :: ds, ys, a, h => by
    simp only [List.cons_append, Link.Linked.labelFrom]
    have hd : d.directive.isLabel l = false := by
      cases hdd : d.directive <;> simp [Kraken.Directive.isLabel]
      next l' =>
        intro he; subst he; apply h; simp [dirLabels, hdd]
    rw [hd]; simp only [Bool.false_eq_true, ite_false]
    rw [labelFrom_append_none l ds ys _ (fun hm => h (by
      simp only [dirLabels, List.filterMap_cons]; split <;> simp_all [dirLabels]))]
    rw [sizeOf_cons, int64_ofNat_add, Int64.add_assoc]

theorem labelFrom_at (l : Kraken.Label) (pre post : List Link.SDir) (a : Int64) (h : l ∉ dirLabels pre) :
    Link.Linked.labelFrom l a (pre ++ ⟨.label l, 0⟩ :: post) = some (a + Int64.ofNat (sizeOf pre)) := by
  rw [labelFrom_append_none l pre _ a h]
  simp [Link.Linked.labelFrom, Kraken.Directive.isLabel]


theorem piece_labels (p : Link.Piece) : p.labels = dirLabels p.dirs := rfl

theorem sizeOf_gap (pos b : Nat) (h : pos ≤ b) :
    sizeOf (if pos < b then [Link.blank (b - pos)] else []) = b - pos := by
  split
  · simp [sizeOf, Link.blank]
  · simp [sizeOf]; omega

theorem dirLabels_gap (pos b : Nat) : dirLabels (if pos < b then [Link.blank (b - pos)] else []) = [] := by
  split <;> simp [dirLabels, Link.blank]

theorem layout_split : ∀ (ps : List Link.Piece) (pos : Nat), ps.Pairwise PieceLe →
    (∀ q ∈ ps.head?, pos ≤ q.base) → (ps.flatMap Link.Piece.labels).Nodup →
    ∀ p ∈ ps, ∀ l ∈ p.labels, ∃ X Y, Link.Linked.layoutFrom pos ps = X ++ p.dirs ++ Y ∧
      sizeOf X + pos = p.base ∧ l ∉ dirLabels X
  | [], _, _, _, _, p, hp, _, _ => by cases hp
  | q :: qs, pos, hs, hh, hn, p, hp, l, hl => by
    have hq : pos ≤ q.base := hh q rfl
    simp only [Link.Linked.layoutFrom]
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨_, _, rfl, by rw [sizeOf_gap _ _ hq]; omega, by rw [dirLabels_gap]; simp⟩
    · have hqp : PieceLe q p := List.rel_of_pairwise_cons hs hp
      simp only [List.flatMap_cons] at hn
      have hn' := (List.nodup_append.mp hn)
      obtain ⟨X, Y, hXY, hsz, hX⟩ := layout_split qs q.hi (List.Pairwise.of_cons hs)
        (fun r hr => (List.rel_of_pairwise_cons hs (List.mem_of_mem_head? hr)).1) hn'.2.1 p hp l hl
      refine ⟨(if pos < q.base then [Link.blank (q.base - pos)] else []) ++ q.dirs ++ X, Y, ?_, ?_, ?_⟩
      · rw [hXY]; simp
      · rw [sizeOf_append, sizeOf_append, sizeOf_gap _ _ hq]
        have : q.hi = q.base + sizeOf q.dirs := rfl
        omega
      · rw [dirLabels_append, dirLabels_append, dirLabels_gap]
        have hlq : l ∉ q.labels := by
          intro hm
          exact hn'.2.2 l hm l (List.mem_flatMap.mpr ⟨p, hp, hl⟩) rfl
        simp only [List.nil_append, List.mem_append, not_or]
        exact ⟨hlq, hX⟩

theorem nodup_of_dups {ls : List Kraken.Label}
    (h : ∀ x ∈ ls.zipIdx, ¬ (ls.take x.2).contains x.1 = true) : ls.Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  have hm : (ls[j], j) ∈ ls.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]; simp [hj]
  apply h _ hm
  simp only [List.contains_iff_mem]
  rw [← heq]
  exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩

/-- **Label placement** holds in a well-formed linked program. -/
theorem labelPlacement {L : Link.Linked} (h : L.wfErrors = []) : LabelPlacement L := by
  intro p hp pre l post hd
  have hs := wf_sorted h
  unfold Link.Linked.wfErrors at h
  simp only [List.append_eq_nil_iff] at h
  have hhigh : L.pieces.all (·.hi ≤ 2 ^ 47) = true := by
    have := h.1.1.1.1.1.2; revert this; split <;> simp_all
  have hnd : (L.pieces.flatMap Link.Piece.labels).Nodup := by
    apply nodup_of_dups
    intro x hx hc
    have := h.1.1.1.1.2
    simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff] at this
    exact this x hx hc
  have hl : l ∈ p.labels := by rw [piece_labels, hd, dirLabels_append, dirLabels_label]; simp
  have hpre : l ∉ dirLabels pre := by
    have hpn : p.labels.Nodup := by
      obtain ⟨A, B, hAB⟩ := List.append_of_mem hp
      rw [hAB, List.flatMap_append, List.flatMap_cons] at hnd
      exact (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1
    rw [piece_labels, hd, dirLabels_append, dirLabels_label] at hpn
    exact fun hm => (List.nodup_append.mp hpn).2.2 l hm l (by simp) rfl
  have hpi : p.hi ≤ 2 ^ 47 := by simpa using List.all_eq_true.mp hhigh p hp
  have hle : p.base + sizeOf pre ≤ p.hi := by
    have : p.hi = p.base + sizeOf p.dirs := rfl
    rw [this, hd, sizeOf_append]; omega
  unfold symNat Link.Linked.addr Link.Linked.exe
  revert hp hs hnd
  cases hps : L.pieces with
  | nil => intro hp; cases hp
  | cons p0 ps =>
    intro hp hs hnd
    obtain ⟨X, Y, hXY, hsz, hX⟩ := layout_split (p0 :: ps) p0.base hs (fun q hq => by
      simp at hq; subst hq; exact Nat.le_refl _) hnd p hp l hl
    show Option.map _ (Link.Linked.labelFrom l (Int64.ofNat p0.base) (Link.Linked.layoutFrom p0.base (p0 :: ps))) = _
    rw [hXY, hd, List.append_assoc, labelFrom_append_none l X _ _ hX, List.append_assoc, List.cons_append,
      labelFrom_at l pre _ _ hpre]
    simp only [Option.map_some, Option.some.injEq]
    rw [← int64_ofNat_add, ← int64_ofNat_add, show p0.base + sizeOf X = p.base by omega]
    show (BitVec.ofNat 64 (p.base + sizeOf pre)).toNat = _
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)

/-! ## Resolution keeps our strong definitions -/

theorem link_multi {cs : List Link.Component} {envRet : Kraken.Label} {L : Link.Linked}
    (h : Link.link cs envRet prof = .ok L) (l : Kraken.Label) (hl : l ∈ (cs.flatMap (·.defs)).map (·.name)) :
    ((Link.defsOf cs l).filter (!·.2.weak)).length ≤ 1 := by
  have key : ∀ (b : Prop) [Decidable b] (x : Link.Linked) (e : List Link.LinkError),
      (if b then Except.ok x else Except.error e) = Except.ok L → b := by
    intro b _ x e h
    by_cases hb : b
    · exact hb
    · simp [hb] at h
  unfold Link.link at h
  have he := key _ _ _ h
  simp only [List.isEmpty_iff, List.append_eq_nil_iff] at he
  have hm := he.1.1.1.1.1.1.1
  rw [List.filterMap_eq_nil_iff] at hm
  have := hm l (List.mem_eraseDups.mpr hl)
  revert this; split
  · intro _; assumption
  · simp

/-- **No preemption of a strong definition**: in a successful link, a
strong definition of `l` by component `i` is the one `l` binds to. -/
theorem not_preempted {cs : List Link.Component} {envRet : Kraken.Label} {L : Link.Linked}
    (h : Link.link cs envRet prof = .ok L) {i : Nat} {c : Link.Component} (hc : cs[i]? = some c)
    {d : Link.SymDef} (hd : d ∈ c.defs) (hw : d.weak = false) : Link.preempted cs i d.name = false := by
  have hmem : (i, d) ∈ Link.defsOf cs d.name := by
    simp only [Link.defsOf, List.mem_flatMap, List.mem_map, List.mem_filter]
    exact ⟨(c, i), by rw [List.mem_zipIdx_iff_getElem?]; simpa using hc, d, ⟨hd, by simp⟩, rfl⟩
  have hlen := link_multi h d.name (List.mem_map.mpr ⟨d, List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, hd⟩, rfl⟩)
  have hf : (i, d) ∈ (Link.defsOf cs d.name).filter (!·.2.weak) := List.mem_filter.mpr ⟨hmem, by simp [hw]⟩
  unfold Link.preempted Link.winner
  cases hfind : (Link.defsOf cs d.name).find? (fun d => !d.2.weak) with
  | none =>
    rw [List.find?_eq_none] at hfind
    exact absurd (by simp [hw]) (hfind _ hmem)
  | some w =>
    have hw' : w ∈ (Link.defsOf cs d.name).filter (!·.2.weak) :=
      List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hfind, List.find?_some (p := fun d : Nat × Link.SymDef => !d.2.weak) hfind⟩
    have key : ∀ (fl : List (Nat × Link.SymDef)), (i, d) ∈ fl → w ∈ fl → fl.length ≤ 1 → w = (i, d) := by
      intro fl h1 h2 h3
      match fl, h1, h2, h3 with
      | [], h1, _, _ => cases h1
      | [x], h1, h2, _ =>
        simp only [List.mem_singleton] at h1 h2; rw [h1, h2]
      | _ :: _ :: _, _, _, h3 => simp at h3
    have := key _ hf hw' hlen
    subst this
    simp only [hfind]
    simp

theorem def_of_external {o : VerifiedCC.Compile.Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj}
    (hobj : emit o u alloc = .ok obj) {g : Lc.Global} {items : Array LeanCFrontend.Ast.DataItem}
    (hg : g ∈ u.globals) (hi : g.init = some items) (hext : g.name.internal = false) :
    ∃ d ∈ obj.defs, d.weak = g.common ∧ d.common = g.common ∧ d.name = symLabel o g.name := by
  rw [(emit_ok_eq hobj).2.2.1]
  refine ⟨{ name := g.name.name, weak := g.common, func := false, size := g.size, common := g.common }, ?_, rfl, rfl,
    by simp [symLabel, hext]⟩
  simp only [emitUnit, List.mem_append, List.mem_map, List.mem_filter, List.mem_filterMap]
  refine Or.inr ⟨(g, items, globalKind g items), ⟨⟨g, hg, by simp [hi]⟩, by simp [hext]⟩, rfl⟩

theorem defsOf_mem_iff {cs : List Link.Component} {l : Kraken.Label} {i : Nat} {d : Link.SymDef} :
    (i, d) ∈ Link.defsOf cs l ↔ ∃ c, cs[i]? = some c ∧ d ∈ c.defs ∧ d.name = l := by
  unfold Link.defsOf
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨c, j⟩, hc, d', ⟨hd, hn⟩, rfl, rfl⟩
    exact ⟨c, by rw [List.mem_zipIdx_iff_getElem?] at hc; simpa using hc, hd, hn⟩
  · rintro ⟨c, hc, hd, hn⟩
    exact ⟨(c, i), by rw [List.mem_zipIdx_iff_getElem?]; simpa using hc, d, ⟨hd, hn⟩, rfl, rfl⟩

theorem winner_mem' {cs : List Link.Component} {l : Kraken.Label} {i : Nat} {d : Link.SymDef}
    (h : Link.winner cs l = some (i, d)) : (i, d) ∈ Link.defsOf cs l := by
  simp only [Link.winner] at h
  split at h
  · rename_i x hx; cases h; exact List.mem_of_find?_eq_some hx
  · exact List.mem_of_mem_head? h

theorem winner_exists {cs : List Link.Component} {l : Kraken.Label} {x : Nat × Link.SymDef}
    (h : x ∈ Link.defsOf cs l) : ∃ y, Link.winner cs l = some y := by
  simp only [Link.winner]
  split
  · exact ⟨_, rfl⟩
  · cases hd : Link.defsOf cs l with
    | nil => rw [hd] at h; cases h
    | cons y ys => exact ⟨y, rfl⟩

/-- **A common definition of ours wins resolution only to one of ours**
(`LinkError.commonForeign`). -/
theorem zipIdx_sorted {α : Type} : ∀ (l : List α) (k : Nat), (l.zipIdx k).Pairwise (fun a b => a.2 ≤ b.2)
  | [], _ => List.Pairwise.nil
  | a :: l, k => by
    rw [List.zipIdx_cons]
    refine List.Pairwise.cons (fun b hb => ?_) (zipIdx_sorted l (k + 1))
    have := List.le_snd_of_mem_zipIdx hb
    dsimp only
    omega

/-- `Link.defsOf` lists the components in order. -/
theorem defsOf_sorted (cs : List Link.Component) (l : Kraken.Label) :
    (Link.defsOf cs l).Pairwise (fun a b => a.1 ≤ b.1) := by
  unfold Link.defsOf
  rw [List.pairwise_flatMap]
  refine ⟨fun x _ => List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ => Nat.le_refl _), ?_⟩
  refine (zipIdx_sorted cs 0).imp ?_
  intro a b h x hx y hy
  simp only [List.mem_map] at hx hy
  obtain ⟨_, -, rfl⟩ := hx
  obtain ⟨_, -, rfl⟩ := hy
  exact h

/-- A weak winner is the first definition in link order. -/
theorem winner_le {cs : List Link.Component} {l : Kraken.Label} {j : Nat} {w : Link.SymDef}
    (hw : Link.winner cs l = some (j, w)) (hww : w.weak = true) {i : Nat} {d : Link.SymDef}
    (hd : (i, d) ∈ Link.defsOf cs l) : j ≤ i := by
  simp only [Link.winner] at hw
  split at hw
  · rename_i x hx
    cases hw
    have := List.find?_some hx
    simp [hww] at this
  · have hp := defsOf_sorted cs l
    revert hw hd hp
    generalize Link.defsOf cs l = ds
    intro hd hw hp
    cases ds with
    | nil => cases hd
    | cons e es =>
      have hw' : e = (j, w) := by simpa using hw
      subst hw'
      rw [List.pairwise_cons] at hp
      rcases List.mem_cons.1 hd with h | h
      · cases h; exact Nat.le_refl _
      · exact hp.1 _ h

theorem link_commonForeign {cs : List Link.Component} {envRet : Kraken.Label} {L : Link.Linked}
    (h : Link.link cs envRet prof = .ok L) {i : Nat} {c : Link.Component} (hc : cs[i]? = some c)
    (hcf : c.foreign = false) {d : Link.SymDef} (hd : d ∈ c.defs) (hdc : d.common = true) {j : Nat} {w : Link.SymDef}
    (hw : Link.winner cs d.name = some (j, w)) : (cs[j]?.map Link.Component.foreign).getD true = false := by
  have key : ∀ (b : Prop) [Decidable b] (x : Link.Linked) (e : List Link.LinkError),
      (if b then Except.ok x else Except.error e) = Except.ok L → b := by
    intro b _ x e h
    by_cases hb : b
    · exact hb
    · simp [hb] at h
  unfold Link.link at h
  have he := key _ _ _ h
  simp only [List.isEmpty_iff, List.append_eq_nil_iff] at he
  have hm := he.2
  rw [List.flatMap_eq_nil_iff] at hm
  have := hm c (List.mem_of_getElem? hc)
  simp only [hcf, Bool.false_eq_true, ite_false, List.filterMap_eq_nil_iff] at this
  have := this d (List.mem_filter.mpr ⟨hd, hdc⟩)
  rw [hw] at this
  cases hx : (cs[j]?.map Link.Component.foreign).getD true
  · rfl
  · simp [hx] at this

/-- The definitions of an emitted unit: its external functions (strong)
and its external defined objects (weak exactly when common). -/
theorem emit_def_cases {o : VerifiedCC.Compile.Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj}
    (hobj : emit o u alloc = .ok obj) {d : Link.SymDef} (hd : d ∈ obj.defs) :
    (∃ f ∈ u.funcs, f.name.internal = false ∧ d.name = f.name.name ∧ d.weak = false ∧ d.common = false) ∨
    (∃ g items, g ∈ u.globals ∧ g.init = some items ∧ g.name.internal = false ∧ d.name = g.name.name ∧
      d.weak = g.common ∧ d.common = g.common) := by
  rw [(emit_ok_eq hobj).2.2.1] at hd
  simp only [emitUnit, List.mem_append, List.mem_map, List.mem_filter] at hd
  rcases hd with ⟨⟨f, c⟩, ⟨hfc, hint⟩, rfl⟩ | ⟨⟨g, items, k⟩, ⟨hg, hint⟩, rfl⟩
  · obtain ⟨⟨f', fi⟩, hfi, he⟩ := hfc
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    simp only [Bool.not_eq_true'] at hint
    refine .inl ⟨f', ?_, hint, rfl, rfl, rfl⟩
    have := List.mem_map_of_mem (f := Prod.fst) hfi
    rwa [List.zipIdx_map_fst] at this
  · obtain ⟨g', hg', he⟩ := List.mem_filterMap.mp hg
    cases hi : g'.init with
    | none => simp [hi] at he
    | some its =>
      simp only [hi, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      simp only [Bool.not_eq_true'] at hint
      exact .inr ⟨g', its, hg', hi, hint, rfl, rfl, rfl⟩

/-- A weak definition of an emitted unit is a common object's
(`Lc.Global.common`). -/
theorem emit_weak_def {o : VerifiedCC.Compile.Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj}
    (hobj : emit o u alloc = .ok obj) {d : Link.SymDef} (hd : d ∈ obj.defs) (hw : d.weak = true) :
    ∃ g items, g ∈ u.globals ∧ g.init = some items ∧ g.common = true ∧ g.name.internal = false ∧
      d.name = symLabel o g.name := by
  rw [(emit_ok_eq hobj).2.2.1] at hd
  simp only [emitUnit, List.mem_append, List.mem_map, List.mem_filter] at hd
  rcases hd with ⟨⟨f, c⟩, ⟨-, -⟩, rfl⟩ | ⟨⟨g, items, k⟩, ⟨hg, hint⟩, rfl⟩
  · cases hw
  · obtain ⟨g', hg', he⟩ := List.mem_filterMap.mp hg
    cases hi : g'.init with
    | none => simp [hi] at he
    | some its =>
      simp only [hi, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      simp only [Bool.not_eq_true'] at hint
      exact ⟨g', its, hg', hi, hw, hint, by simp [symLabel, hint]⟩

/-- Every definition of an emitted unit is weak exactly when it is a
common one. -/
theorem emit_defs_weak {o : VerifiedCC.Compile.Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj}
    (h : emit o u alloc = .ok obj) : ∀ d ∈ obj.defs, d.weak = d.common := by
  rw [(emit_ok_eq h).2.2.1]
  intro d hd
  simp only [emitUnit, List.mem_append, List.mem_map, List.mem_filter] at hd
  rcases hd with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- **Resolution leaves a piece alone** whose labels name no weak
definition of its component that is preempted (a strong one never is,
`not_preempted`). -/
theorem erase_of_labels {cs : List Link.Component} {envRet : Kraken.Label} {L : Link.Linked}
    (hl : Link.link cs envRet prof = .ok L) {i : Nat} {c : Link.Component} (hc : cs[i]? = some c) (p : Link.Piece)
    (hp : ∀ l ∈ p.labels, ∀ d ∈ c.defs, d.name = l → d.weak = true → Link.preempted cs i l = false) :
    Link.erase cs i p c = { p with foreign := c.foreign } := by
  unfold Link.erase
  congr 1
  conv => rhs; rw [← List.map_id p.dirs]
  apply List.map_congr_left
  intro d hdm
  split
  · next l hdl =>
    have : (c.defs.any (·.name == l) && Link.preempted cs i l) = false := by
      cases hany : c.defs.any (·.name == l)
      · rfl
      · obtain ⟨d', hd', hn⟩ := List.any_eq_true.mp hany
        have hn' : d'.name = l := by simpa using hn
        cases hw : d'.weak
        · have := not_preempted hl hc hd' hw
          rw [hn'] at this; simp [this]
        · have hlp : l ∈ p.labels := List.mem_filterMap.mpr ⟨d, hdm, by simp [hdl]⟩
          simp [hp l hlp d' hd' hn' hw]
    rw [this]; rfl
  · rfl

/-- **A label of an emitted object is in one of its sections**
(`Obj.labelsNodup`). -/
theorem label_section_unique {obj : Obj} {j j' : Nat} (hj : j < obj.sections.length) (hj' : j' < obj.sections.length)
    {l : Kraken.Label} (h1 : l ∈ dirLabels obj.sections[j].dirs) (h2 : l ∈ dirLabels obj.sections[j'].dirs) : j = j' := by
  have hnd := obj.labelsNodup
  unfold List.Nodup at hnd
  rw [List.pairwise_flatMap, List.pairwise_iff_getElem] at hnd
  rcases Nat.lt_trichotomy j j' with h | h | h
  · exact absurd rfl (hnd.2 j j' hj hj' h l h1 l h2)
  · exact h
  · exact absurd rfl (hnd.2 j' j hj' hj h l h2 l h1)

/-- **No weak definition is labelled in an emitted unit's `.text`**: its
label is its common object's, in a data section. -/
theorem emit_weak_not_text {o : VerifiedCC.Compile.Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj}
    (hobj : emit o u alloc = .ok obj) {d : Link.SymDef} (hd : d ∈ obj.defs) (hw : d.weak = true)
    {j : Nat} (hj : j < obj.sections.length) (hk : obj.sections[j].kind = .text) :
    d.name ∉ dirLabels obj.sections[j].dirs := by
  intro hl
  obtain ⟨g, items, hg, hi, -, -, hn⟩ := emit_weak_def hobj hd hw
  obtain ⟨s, hs, hsk, -, pre, post, pad, hsd, -⟩ := section_of_global o u alloc hg hi
  rw [← (emit_ok_eq hobj).2.1] at hs
  obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hs
  have hl' : d.name ∈ dirLabels obj.sections[j'].dirs := by
    rw [hsd, hn, dirLabels_append]; simp [dirLabels]
  have := label_section_unique hj hj' hl hl'
  subst this
  exact globalKind_ne_text g items (hsk.symm.trans hk)

/-- **`Emit.data`** (COMPILER-ARCH.md, section 3.5; for lane C's
`Bridge.init`): under the loader assumption of a linked program
(`Link.LinkLoaded L st s₀ prof`), for a component `cs[i]` that is an emitted
unit (`emit o u alloc = .ok obj`, its sections all placed, at `bases`)
and a defined global `g` of the unit with initialiser `items`, `g`'s
symbol has an address `A` in the flat layout (`symNat L`, which is
`(Emit.layout L objs st F).symAddr`: `layout_symAddr`), and the initial
machine memory from `A` is

* in `.rodata` and `.data` (`globalKind g items ≠ .bss`), `globalBytes`:
  each item's encoding (integers and floating-point bit patterns
  little-endian, zero fill, and an address word `sym + off` as the 8
  little-endian bytes of `sym`'s address under the layout plus `off`,
  modulo `2 ^ 64`), then zeros up to `g.size` (`globalBytes` is defined
  when every name the address words refer to has an address,
  `globalBytes_isSome`);
* in `.bss`, `max (initLen items) g.size` zero bytes.

Separately, `.rodata` is read-only in the image (`rodata_readOnly`),
and an address of `.data`/`.bss` is not, given that it lies in no kept
`PT_GNU_RELRO` range (`data_not_readOnly`, whose premise that is;
`globalKind_rodata_iff`): these are lemmas beside this theorem, not
among its conclusions.

For a common definition (`Lc.Global.common`, emitted weak), the caller
shows that it wins resolution (`hcom`): a later unit's common definition
is preempted, and its label erased, so its symbol is the winner's.

The other hypothesis beyond the pipeline's: for a symbol of internal
linkage, no external symbol of the same unit is named as its label
(`symLabel`, `tag.name`), so that resolving the unit's definitions
cannot erase it; C identifiers have no `.`, so this holds of every unit
the frontend produces once lane D's names are keyed by `C.Sym`. -/
theorem Emit.data {cs : List Link.Component} {envRet : Kraken.Label} {L : Link.Linked}
    (hl : Link.link cs envRet prof = .ok L) {st : Link.Linked.Stack} {s₀ : MachineState}
    (hld : Link.LinkLoaded L st s₀ prof) {i : Nat} {c : Link.Component} (hc : cs[i]? = some c)
    {o : VerifiedCC.Compile.Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj} {bases : List Nat}
    (hobj : emit o u alloc = .ok obj) (hcomp : c = obj.component bases) (hlen : obj.sections.length ≤ bases.length)
    {g : Lc.Global} {items : Array LeanCFrontend.Ast.DataItem} (hg : g ∈ u.globals) (hi : g.init = some items)
    (hint : g.name.internal = true → ∀ d ∈ obj.defs, d.name ≠ symLabel o g.name)
    (hcom : g.common = true → Link.preempted cs i (symLabel o g.name) = false) :
    ∃ A, symNat L (symLabel o g.name) = some A ∧
      (globalKind g items ≠ .bss → ∀ bs, globalBytes (symNat L) o u g items = some bs →
        ∀ j (h : j < bs.length), X64.byte s₀.data.dmem (A + j) = some bs[j].toBitVec) ∧
      (globalKind g items = .bss → ∀ j, j < max (initLen items) g.size → X64.byte s₀.data.dmem (A + j) = some 0) := by
  have hkeep : (c.defs.any (·.name == symLabel o g.name) && Link.preempted cs i (symLabel o g.name)) = false := by
    cases hgi : g.name.internal
    · cases hgc : g.common
      · obtain ⟨d, hd, hw, -, hn⟩ := def_of_external hobj hg hi hgi
        have := not_preempted hl hc (d := d) (by rw [hcomp]; exact hd) (hw.trans hgc)
        rw [hn] at this; simp [this]
      · simp [hcom hgc]
    · have hno := hint hgi
      have : c.defs.any (·.name == symLabel o g.name) = false := by
        rw [hcomp]; simp only [Object.component, List.any_eq_false, beq_iff_eq]; exact hno
      simp [this]
  exact Emit.data_of hl hld.init (labelPlacement hld.wf) hc hobj hcomp hlen hg hi hkeep

end VerifiedCC.Proof.Emit
