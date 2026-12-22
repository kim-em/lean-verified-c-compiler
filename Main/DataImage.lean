/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.Start
import Main.LinkOk
import VerifiedCC.Proof.Emit.TotalUnit
import VerifiedCC.Proof.Lower.InitString

/-!
# Piece 3 of `bridge_init`: the loaded data image (`dataImagePiece`)

`DataImagePiece` (`Main/Start.lean`): for a startup memory `m₀` of the
units' source (`C.InitMem`) of the shape `StartShape`, whose static
initialisers' flattened relocations resolve to blocks, within them or one past their ends (`C.InitAddrsOK`), the loaded flat memory holds,
at each symbol's address, its object's startup bytes
(`Bridge.DataImage`), under the startup placement (`Bridge.startTa`).

* A **function** block is no object.
* An **object of the environment** holds the loaded bytes as integers
  (`StartShape.envBytes`).
* An **object a unit defines** (`C.InitBlock.objUnit`) holds `C.initBytes`
  of its initialiser. The lowering gives the unit's global the
  initialiser's flattened items (`global_init`; zeros for a tentative
  definition), and lane E's `Emit.data_of` gives the loaded bytes at the
  label's address, which is the symbol's (`ourObj_symAddr`): in `.bss`
  zeros (the items are zero runs, `zeros_bytes`), otherwise `globalBytes`,
  item by item (`item_rel`):
  - an integer's bytes, little-endian (`itemInt_byte`);
  - a zero run's zeros;
  - an address word `&x + off` (`off` the flattened byte addend, not a
    source element count), whose 8 bytes are those of the address of
    the label `refLabel` gives `x`, plus `off`. That label is the one of the symbol
    the C semantics resolves `x` to (`refLabel_addr`: `refInternal`
    decides linkage as `C.declLinkage` does, `refInternal_eq`; a string
    literal's symbol `.str.owner.N`, which `C.Linked.resolve` takes to the
    literal's object, is the unit's internal object of the literal,
    `refInternal_lit`, labelled `tag..str.owner.N`). The
    offset is within the block, one past the end included, because the
    initialisers are defined (`C.InitAddrsOK`). The label has an
    address because the loaded word is the directive's bytes
    (`addr_items_sym`).

Floating-point items (`float32`, `float64`) are their bit patterns'
four and eight bytes, little-endian, as integers of those widths are
(`C.initItemBytes`); the intake still refuses floating objects, but that
is its restriction, not the startup semantics' or this proof's.
-/

-- The chain is generic in the schedule: no proof here may unfold it.
attribute [local irreducible] VerifiedCC.Compile.Opt.schedule

namespace VerifiedCC.Main

variable {prof : VerifiedCC.Target.Link.Profile}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Backend.X64 VerifiedCC.Proof.Iface
open VerifiedCC.Proof.Lower (Pw srcL Profiles lower_ok unit_funcs func_name)

namespace DataImageProof

/-! ### Bytes -/

theorem toList_loop_eq (bs : ByteArray) : ∀ (n i : Nat) (r : List UInt8), bs.size - i = n →
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i
  | 0, i, r, h => by
    rw [ByteArray.toList.loop]; simp only [show ¬ i < bs.size by omega, ite_false]
    rw [List.drop_eq_nil_of_le (by simp only [ByteArray.size, Array.length_toList] at h ⊢; omega), List.append_nil]
  | n + 1, i, r, h => by
    rw [ByteArray.toList.loop]; simp only [show i < bs.size by omega, ite_true]
    rw [toList_loop_eq bs n (i+1) _ (by omega)]
    have hi : i < bs.data.toList.length := by simp only [ByteArray.size, Array.length_toList] at h ⊢; omega
    rw [List.drop_eq_getElem_cons hi, List.reverse_cons, List.append_assoc]
    have : bs.get! i = bs.data.toList[i] := by
      simp only [ByteArray.get!, Array.getElem_toList]
      exact getElem!_pos bs.data i (by simpa using hi)
    rw [this]; rfl

theorem toList_mk (a : Array UInt8) : (ByteArray.mk a).toList = a.toList := by
  simp only [ByteArray.toList]; rw [toList_loop_eq _ _ 0 [] rfl]; simp

theorem leBytesNat_get : ∀ (n y j : Nat) (h : j < n),
    (X86Asm.Encode.leBytesNat n y)[j]'(by rw [VerifiedCC.Proof.Emit.leBytesNat_length]; exact h) = UInt8.ofNat (y / 256 ^ j)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, y, 0, _ => by simp [X86Asm.Encode.leBytesNat]
  | n + 1, y, j + 1, h => by
    simp only [X86Asm.Encode.leBytesNat, List.getElem_cons_succ]
    rw [leBytesNat_get n (y / 256) j (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (256 ^ j)]

theorem itemInt_toList (w : Nat) (v : Int) :
    (VerifiedAsm.Item.leBytes w v).toList =
      (List.range w).map (fun i => ((v % (2 ^ (8 * w) : Int)).toNat / 2 ^ (8 * i) % 256).toUInt8) := by
  simp only [VerifiedAsm.Item.leBytes, toList_mk]

theorem itemInt_byte (w : Nat) (v : Int) (j : Nat) (hj : j < w) :
    ∃ x, (VerifiedAsm.Item.leBytes w v).toList[j]? = some x ∧ x.toBitVec = (VerifiedCC.C.bytesOfInt w v)[j]'(by simp [VerifiedCC.C.bytesOfInt]; exact hj) := by
  rw [itemInt_toList]
  refine ⟨((v % (2 ^ (8 * w) : Int)).toNat / 2 ^ (8 * j) % 256).toUInt8, by simp [hj], ?_⟩
  simp only [VerifiedCC.C.bytesOfInt, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]

theorem addr_byte (t j : Nat) (hj : j < 8) :
    ∃ x, (X86Asm.Encode.leBytes 8 (t : Int))[j]? = some x ∧ VerifiedCC.Bridge.addrByte t j = some x.toBitVec := by
  have hl : j < (X86Asm.Encode.leBytes 8 (t : Int)).length := by
    rw [VerifiedCC.Proof.Emit.leBytes_length']; exact hj
  refine ⟨_, List.getElem?_eq_getElem hl, ?_⟩
  simp only [X86Asm.Encode.leBytes] at hl ⊢
  rw [leBytesNat_get 8 _ j hj]
  simp only [VerifiedCC.Bridge.addrByte, VerifiedCC.Bridge.Flat.bytesOf, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  have : ((t : Int) % 18446744073709551616).toNat = t % 18446744073709551616 := by omega
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  simp [this, Nat.pow_mul]

/-! ### Items -/

section items
variable (ta : Bridge.TA) (m : C.Mem)

/-- The bytes `tb` loaded for abstract bytes `cb`: as many, each related. -/
def BytesRel (cb : List C.AByte) (tb : List UInt8) : Prop :=
  cb.length = tb.length ∧ ∀ (j : Nat) c, cb[j]? = some c → ∃ x : UInt8, tb[j]? = some x ∧ Bridge.ByteRel ta m c x.toBitVec

theorem bytesRel_append {c₁ c₂ : List C.AByte} {t₁ t₂ : List UInt8} (h₁ : BytesRel ta m c₁ t₁)
    (h₂ : BytesRel ta m c₂ t₂) : BytesRel ta m (c₁ ++ c₂) (t₁ ++ t₂) := by
  refine ⟨by simp [h₁.1, h₂.1], fun j c hc => ?_⟩
  by_cases hj : j < c₁.length
  · rw [List.getElem?_append_left hj] at hc
    obtain ⟨x, hx, hr⟩ := h₁.2 j c hc
    exact ⟨x, by rw [List.getElem?_append_left (h₁.1 ▸ hj)]; exact hx, hr⟩
  · rw [List.getElem?_append_right (by omega)] at hc
    obtain ⟨x, hx, hr⟩ := h₂.2 _ c hc
    have e := h₁.1
    exact ⟨x, by rw [List.getElem?_append_right (by omega), ← e]; exact hx, hr⟩

theorem bytesRel_flatten : ∀ {cl : List (List C.AByte)} {tl : List (List UInt8)},
    Pw (BytesRel ta m) cl tl → BytesRel ta m cl.flatten tl.flatten
  | [], [], .nil => ⟨rfl, fun _ _ h => by simp at h⟩
  | _ :: _, _ :: _, .cons h hs => by
    simp only [List.flatten_cons]; exact bytesRel_append ta m h (bytesRel_flatten hs)

/-- The bytes of an integer (or a floating bit pattern) item. -/
theorem int_item_rel (w : Nat) (v : Int) :
    BytesRel ta m ((C.bytesOfInt w v).map .int) (VerifiedAsm.Item.leBytes w v).toList := by
  refine ⟨?_, fun j c hc => ?_⟩
  · simp [itemInt_toList, VerifiedCC.C.bytesOfInt]
  · simp only [List.getElem?_map] at hc
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hc
    have hj : j < w := by
      have := (List.getElem?_eq_some_iff.1 hy).1; simpa [VerifiedCC.C.bytesOfInt] using this
    obtain ⟨x, hx, hxe⟩ := itemInt_byte w v j hj
    refine ⟨x, hx, ?_⟩
    show x.toBitVec = y
    rw [hxe]
    exact (List.getElem?_eq_some_iff.1 hy).2

theorem item_rel {S : C.Linked} {u : Nat} {sym' : String → Option Nat} {o : Opts} {un : Mx.Unit}
    (it : DataItem) {cb : List C.AByte} (hcb : C.initItemBytes S u it = some cb)
    (haddr : ∀ sy off b, it = .addr sy off → S.resolve u sy = some b → 0 ≤ off ∧
      ∃ blk a, m.blocks b = some blk ∧ ta b = some a ∧ off.toNat ≤ blk.size ∧ sym' (refLabel o un sy) = some a) :
    ∃ tb, Proof.Emit.itemBytesAt sym' o un it = some tb ∧ BytesRel ta m cb tb := by
  cases it with
  | zeros n =>
    simp only [C.initItemBytes, Option.some.injEq] at hcb; subst hcb
    refine ⟨_, rfl, by simp, fun j c hc => ?_⟩
    simp only [List.getElem?_replicate] at hc
    split at hc
    · cases hc
      refine ⟨0, ?_, rfl⟩
      simp only [List.getElem?_replicate]
      simp_all
    · cases hc
  | int w v =>
    simp only [C.initItemBytes, Option.some.injEq] at hcb; subst hcb
    exact ⟨_, rfl, int_item_rel ta m w v⟩
  | float32 b =>
    simp only [C.initItemBytes, Option.some.injEq] at hcb; subst hcb
    exact ⟨_, rfl, int_item_rel ta m 4 b.toNat⟩
  | float64 b =>
    simp only [C.initItemBytes, Option.some.injEq] at hcb; subst hcb
    exact ⟨_, rfl, int_item_rel ta m 8 b.toNat⟩
  | float80 _ | float128 _ | labelAddr _ _ => simp [C.initItemBytes] at hcb
  | addr sy off =>
    simp only [C.initItemBytes] at hcb
    split at hcb
    · rename_i b hb
      simp only [Option.some.injEq] at hcb; subst hcb
      obtain ⟨hoff, blk, a, hblk, hta, hle, hsa⟩ := haddr sy off b rfl hb
      have hint : ((a : Int) + off) = ((a + off.toNat : Nat) : Int) := by omega
      refine ⟨X86Asm.Encode.leBytes 8 ((a + off.toNat : Nat) : Int),
        by simp only [Proof.Emit.itemBytesAt, hsa, Option.map_some, hint], by simp [Proof.Emit.leBytes_length'],
        fun j c hc => ?_⟩
      simp only [List.getElem?_map] at hc
      by_cases hj : j < 8
      · simp only [List.getElem?_range hj, Option.map_some, Option.some.injEq] at hc; subst hc
        obtain ⟨x, hx, hax⟩ := addr_byte (a + off.toNat) j hj
        refine ⟨x, hx, hj, a + off.toNat, ⟨blk, a, hblk, hta, hle, rfl⟩, hax⟩
      · simp [hj] at hc
    · cases hcb

theorem items_rel {S : C.Linked} {u : Nat} {sym' : String → Option Nat} {o : Opts} {un : Mx.Unit} :
    ∀ (its : List DataItem) {cl : List (List C.AByte)}, its.mapM (C.initItemBytes S u) = some cl →
      (∀ sy off b, DataItem.addr sy off ∈ its → S.resolve u sy = some b → 0 ≤ off ∧
        ∃ blk a, m.blocks b = some blk ∧ ta b = some a ∧ off.toNat ≤ blk.size ∧ sym' (refLabel o un sy) = some a) →
      ∃ tl, its.mapM (Proof.Emit.itemBytesAt sym' o un) = some tl ∧ Pw (BytesRel ta m) cl tl
  | [], cl, h, _ => by simp at h; subst h; exact ⟨[], rfl, .nil⟩
  | it :: its, cl, h, ha => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hb : C.initItemBytes S u it with
    | none => simp [hb] at h
    | some cb =>
      cases hr : its.mapM (C.initItemBytes S u) with
      | none => simp [hb, hr] at h
      | some cr =>
        simp [hb, hr, pure] at h; subst h
        obtain ⟨tb, htb, hrb⟩ := item_rel ta m it hb (fun sy off b e hres => ha sy off b (by simp [e]) hres)
        obtain ⟨tr, htr, hrr⟩ := items_rel its hr (fun sy off b hm hres => ha sy off b (by simp [hm]) hres)
        exact ⟨tb :: tr, by simp [List.mapM_cons, htb, htr, bind, Option.bind, pure], .cons hrb hrr⟩

theorem zeros_bytes {S : C.Linked} {u : Nat} :
    ∀ (its : List DataItem) {cl : List (List C.AByte)},
      its.all (fun i => match i with | .zeros _ => true | _ => false) = true →
      its.mapM (C.initItemBytes S u) = some cl → ∀ c ∈ cl.flatten, c = .int 0
  | [], cl, _, h => by simp at h; subst h; simp
  | it :: its, cl, hz, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hz
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hb : C.initItemBytes S u it with
    | none => simp [hb] at h
    | some cb =>
      cases hr : its.mapM (C.initItemBytes S u) with
      | none => simp [hb, hr] at h
      | some cr =>
        simp [hb, hr, pure] at h; subst h
        intro c hc
        simp only [List.flatten_cons, List.mem_append] at hc
        rcases hc with hc | hc
        · cases it with
          | zeros n =>
            simp only [C.initItemBytes, Option.some.injEq] at hb; subst hb
            exact List.eq_of_mem_replicate hc
          | _ => simp at hz
        · exact zeros_bytes its hz.2 hr c hc

end items

/-! ### The loaded words -/

theorem wordBytes_abs_none (L : Target.Link.Linked) (l : Kraken.Label) (c : Int) (hA : L.addr l = none)
    (a : Nat) (e : ConstExpr) (he : X86Asm.X86.wordShape 8 e = some (.abs l c))
    (hf : X86Asm.X86.wordFixup 8 e = some { offset := 0, kind := .abs64, symbol := l, addend := c }) :
    L.wordBytes 8 e a = none := by
  simp only [Target.Link.Linked.wordBytes, he, hf, bind, Option.bind, X86Asm.Encode.Fixup.value, Proof.Emit.symValue_eq, hA]
  simp [Except.bind, X86Asm.Encode.RelocKind.modifier?, throw, throwThe, MonadExceptOf.throw]

theorem addr_word_sym (L : Target.Link.Linked) (o : Opts) (u : Mx.Unit) (s : String) (off : Int) (a : Nat)
    (h : (L.dirBytes (Proof.Emit.itemSd o u (.addr s off)) a).isSome) : (Proof.Emit.symNat L (refLabel o u s)).isSome := by
  cases hA : L.addr (refLabel o u s) with
  | some A => simp [Proof.Emit.symNat, hA]
  | none =>
    exfalso
    by_cases hn : off < 0
    · simp only [Proof.Emit.itemSd, dataItem, Target.Link.Linked.dirBytes, hn, ite_true, dirSize] at h
      rw [wordBytes_abs_none L _ _ hA a _ rfl rfl] at h; cases h
    · simp only [Proof.Emit.itemSd, dataItem, Target.Link.Linked.dirBytes, hn, ite_false, dirSize] at h
      rw [wordBytes_abs_none L _ _ hA a _ rfl rfl] at h; cases h

theorem mem_addrsFrom {d : Target.Link.SDir} : ∀ {ds : List Target.Link.SDir} (a : Nat), d ∈ ds →
    ∃ x, (x, d) ∈ Proof.Emit.addrsFrom a ds
  | _ :: _, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨a, List.mem_cons_self⟩
    · obtain ⟨x, hx⟩ := mem_addrsFrom _ h
      exact ⟨x, List.mem_cons_of_mem _ hx⟩

/-- The names a stored global's (`stored`) address words refer to have addresses:
the loaded words are its directives' bytes (`Link.InitMem.bytes`). -/
theorem addr_items_sym {cs : List Target.Link.Component} {L : Target.Link.Linked}
    (hl : Proof.Emit.LinkOut cs L) {mem : Nat → Option (BitVec 8)} (hI : Target.Link.InitMem L mem)
    {i : Nat} {c : Target.Link.Component} (hc : cs[i]? = some c)
    {o : Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj} {bases : List Nat}
    (hobj : emit o u alloc = .ok obj) (hcomp : c = obj.component bases) (hlen : obj.sections.length ≤ bases.length)
    {g : Lc.Global} {items : Array DataItem} (hg : g ∈ u.globals) (hi : stored g = some items)
    (hnb : globalKind g items ≠ .bss) :
    ∀ s off, DataItem.addr s off ∈ items.toList → (Proof.Emit.symNat L (refLabel o u s)).isSome := by
  intro s off hm
  obtain ⟨p, hp, hf, hk, -, pre, post, hd, -⟩ := Proof.Emit.linked_global hl hc hobj hcomp hlen hg hi
  have hk' : p.kind = .rodata ∨ p.kind = .data := by
    rw [hk]; revert hnb; unfold globalKind; split
    · simp
    · split <;> simp
  have hbss : (globalKind g items == .bss) = false := by simpa using hnb
  rw [hbss] at hd
  have hmem : Proof.Emit.itemSd o u (.addr s off) ∈ p.dirs := by
    rw [hd]
    simp only [Proof.Emit.globalSds, Bool.false_eq_true, ite_false, List.mem_append, List.mem_cons, List.mem_map]
    exact .inr (.inr (.inl (.inl ⟨_, hm, rfl⟩)))
  obtain ⟨x, hx⟩ := mem_addrsFrom p.base hmem
  rw [← Proof.Emit.withAddrs_eq] at hx
  obtain ⟨bs, hbs, -⟩ := hI.bytes p hp hf hk' _ hx
  exact addr_word_sym L o u s off x (by rw [hbs]; rfl)

/-! ### The lowered global -/

theorem global_init {T : Target} {cs : Array Composite} {g : GlobalVar} {y : Lc.Global} (h : Lower.global T cs g = .ok y)
    (hst : g.status ≠ .declaration) : y.init = some ((g.init.map (·.flat)).getD #[.zeros y.size]) := by
  unfold Lower.global at h
  obtain ⟨_, -, h⟩ := Proof.Lower.bind_ok h
  obtain ⟨sz, hsz, h⟩ := Proof.Lower.bind_ok h
  cases h
  have : (g.status == .declaration) = false := by revert hst; cases g.status <;> decide
  simp [this]

/-! ### Finding in related lists -/

theorem pw_find? {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, R a b → p a = q b) :
    ∀ {l : List α} {r : List β}, Pw R l r →
      (∀ a, l.find? p = some a → ∃ b, r.find? q = some b ∧ R a b) ∧ (l.find? p = none → r.find? q = none)
  | _, _, .nil => ⟨fun _ h => (by cases h), fun _ => rfl⟩
  | a :: l, b :: r, .cons hab hs => by
    have ih := pw_find? hpq hs
    by_cases ha : p a = true
    · have hb : q b = true := (hpq a b hab) ▸ ha
      simp only [List.find?_cons, ha, hb]
      exact ⟨fun a' h => (by cases h; exact ⟨b, rfl, hab⟩), fun h => (by cases h)⟩
    · have hb : ¬ q b = true := (hpq a b hab) ▸ ha
      simp only [List.find?_cons, ha, hb]
      exact ih

theorem find?_filter_of {α : Type} {p k : α → Bool} (hk : ∀ x, p x = true → k x = true) :
    ∀ l : List α, (l.filter k).find? p = l.find? p
  | [] => rfl
  | a :: l => by
    by_cases ha : p a = true
    · simp [hk a ha, ha]
    · by_cases hka : k a = true
      · simp [hka, ha, find?_filter_of hk l]
      · simp [hka, ha, find?_filter_of hk l]

/-! ### Which symbol an initialiser's name is -/

section
variable {ps : List Ast.Program} [Profiles ps] {lcs : List Lc.Unit} {opt : List Rules.Rule} {O : Nat → List Rules.Rule}
  {o : Opts}

/-- A symbol of internal or no linkage of unit `u` is defined there
(`C.Linked.WF.localDef`), by an object or a function of that name. -/
theorem localDef_of {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P) (hwf : ∀ s ∈ (srcL ps).syms, s.unit.isSome → ((srcL ps).objDefs s).length + ((srcL ps).funDefs s).length = 1) {sym : String}
    (hs : (⟨some u, sym⟩ : C.Sym) ∈ (srcL ps).syms) :
    (∃ g ∈ P.globals.toList, g.status ≠ .declaration ∧ g.symbol = sym ∧ g.linkage ≠ .external) ∨
      (∃ f ∈ P.functions.toList, ∃ b, f.body = some b ∧ f.symbol = sym ∧ f.linkage ≠ .external) := by
  have h1 := hwf _ hs rfl
  cases ho : (srcL ps).objDefs ⟨some u, sym⟩ with
  | cons x xs =>
    have hx : x ∈ (srcL ps).objDefs ⟨some u, sym⟩ := by rw [ho]; exact List.mem_cons_self
    obtain ⟨hd, hst⟩ := objDefs_mem hx
    obtain ⟨P', hP', hg, hsym⟩ := objDecls_inv hd
    obtain ⟨hl, rfl, rfl⟩ := symOf_some hsym
    rw [hP] at hP'; cases hP'
    exact .inl ⟨x.2, hg, hst, rfl, hl⟩
  | nil =>
    rw [ho] at h1
    cases hf : (srcL ps).funDefs ⟨some u, sym⟩ with
    | nil => rw [hf] at h1; simp at h1
    | cons x xs =>
      have hx : x ∈ (srcL ps).funDefs ⟨some u, sym⟩ := by rw [hf]; exact List.mem_cons_self
      obtain ⟨hd, hb⟩ := funDefs_inv hx
      obtain ⟨P', hP', hfm, hsym⟩ := funDecls_inv hd
      obtain ⟨hl, rfl, rfl⟩ := symOf_some hsym
      rw [hP] at hP'; cases hP'
      exact .inr ⟨x.2.1, hfm, x.2.2, hb, rfl, hl⟩

/-- A function of the lowered unit named `sym` is the lowering of the
unit's function `f0` of that name (functions have distinct symbols,
`Typed`). -/
theorem func_named {T : Target} {P : Ast.Program} {fl : Bool} {U : Lc.Unit} (hU : Lower.unit T P fl = .ok U)
    (ht : Frontend.Typed P) {f0 : FunctionDecl} (hf0 : f0 ∈ P.functions.toList) {fn : Lc.Func}
    (hfn : fn ∈ U.funcs) (hn : fn.name.name = f0.symbol) : fn.name = Lower.refOf f0.symbol f0.linkage := by
  obtain ⟨f, hf, b, -, hfb⟩ := funcsOf_mem_right (unit_funcs hU) fn hfn
  have hname := func_name hfb
  have hsym : f.symbol = f0.symbol := by rw [← hn, hname]; rfl
  have := eq_of_nodup_map (typed_nodup ht) hf hf0 hsym
  subst this; exact hname

theorem decl_named {T : Target} {P : Ast.Program} {fl : Bool} {U : Lc.Unit} (hU : Lower.unit T P fl = .ok U)
    (ht : Frontend.Typed P) {f0 : FunctionDecl} (hf0 : f0 ∈ P.functions.toList) {d : Lc.FuncDecl}
    (hd : d ∈ U.decls) (hn : d.name.name = f0.symbol) : d.name = Lower.refOf f0.symbol f0.linkage := by
  obtain ⟨f, hf, -, -, -, hname⟩ := decl_of_mem hU hd
  have hsym : f.symbol = f0.symbol := by rw [← hn, hname]; rfl
  have := eq_of_nodup_map (typed_nodup ht) hf hf0 hsym
  subst this; exact hname

theorem refOf_internal (s : String) (l : Linkage) : (Lower.refOf s l).internal = (l != .external) := rfl

/-- **The name an initialiser refers to is internal exactly when the C
semantics resolves it to a symbol of internal or no linkage** (`refInternal`
against `C.declLinkage`). -/
theorem refInternal_eq {u : Nat} {P : Ast.Program} {U : Lc.Unit} (hP : ps[u]? = some P) (hU : lower P = .ok U)
    (ht : Frontend.Typed P) (hwf : ∀ s ∈ (srcL ps).syms, s.unit.isSome → ((srcL ps).objDefs s).length + ((srcL ps).funDefs s).length = 1) {sym : String} (hused : (C.usedSyms P).contains sym = true)
    {l : Linkage} (hl : C.declLinkage P sym = some l) (hs : C.symOf u sym l ∈ (srcL ps).syms) :
    refInternal (prepare (selectWith opt (middleAt o U))) sym = (l != .external) := by
  have hU' := (lower_ok hU).2.2
  obtain ⟨gs, hpw, hgs⟩ := unit_globals hU'
  -- No literal's global has the name: a literal's symbol is no declaration's.
  have hnolit : (P.strings.toList.map (Lower.strGlobal Target.x86_64_linux)).find? (·.name.name == sym) = none := by
    rw [List.find?_eq_none]
    intro y hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
    have h1 := Proof.Lower.str_declLinkage (Proof.Lower.lower_strings hU) hd
    intro e
    have e : d.symbol = sym := beq_iff_eq.1 e
    rw [e, hl] at h1; cases h1
  have hfind : U.globals.find? (·.name.name == sym) = gs.find? (·.name.name == sym) := by
    rw [hgs, List.find?_append, hnolit, Option.or_none]
  have hglob := pw_find? (p := fun g : GlobalVar => g.symbol == sym) (q := fun y : Lc.Global => y.name.name == sym)
    (fun g y h => by rw [(global_ok h).1]; rfl) hpw
  rw [find?_filter_of (fun g hg => by
    have e : g.symbol = sym := beq_iff_eq.1 hg
    simp only [kept, e, hused, Bool.or_true])] at hglob
  unfold C.declLinkage at hl
  cases hg0 : P.globals.toList.find? (·.symbol == sym) with
  | some g0 =>
    rw [hg0] at hl; cases hl
    obtain ⟨y0, hy0, hgy⟩ := hglob.1 g0 hg0
    simp only [refInternal]
    rw [(unit_select_middleAt (opt := opt) o U).1, (unit_select_middleAt (opt := opt) o U).2.1]
    show (match U.globals.find? (·.name.name == sym) with
      | some g => g.name.internal
      | none => _) = _
    rw [hfind, hy0]; dsimp only
    rw [(global_ok hgy).1]; rfl
  | none =>
    rw [hg0] at hl
    obtain ⟨f0, hf0, rfl⟩ := Option.map_eq_some_iff.1 hl
    have hf0m := List.mem_of_find?_eq_some hf0
    have hf0s : f0.symbol = sym := by simpa using List.find?_some hf0
    have hgn := hglob.2 hg0
    have hfuncs : (prepare (selectWith opt (middleAt o U))).funcs = U.funcs.map fun f => prepareFunc (Select.selFunc opt (postFunc o U f)) :=
      (unit_select_middleAt o U).2.2
    simp only [refInternal]
    rw [(unit_select_middleAt (opt := opt) o U).1, (unit_select_middleAt (opt := opt) o U).2.1]
    show (match U.globals.find? (·.name.name == sym) with
      | some g => g.name.internal
      | none => _) = _
    rw [hfind, hgn]; dsimp only
    rw [hfuncs, List.find?_map]
    cases hfn : U.funcs.find? ((fun fn : Mx.Func => fn.name.name == sym) ∘ fun f => prepareFunc (Select.selFunc opt (postFunc o U f))) with
    | some fn =>
      have hm := List.mem_of_find?_eq_some hfn
      have hn : fn.name.name = f0.symbol := by
        have := List.find?_some hfn; simp only [Function.comp, beq_iff_eq, (funcA_post o U fn).1] at this
        rw [hf0s]; exact this
      simp only [Option.map_some]
      rw [(funcA_post o U fn).1]
      rw [func_named hU' ht hf0m hm hn]; rfl
    | none =>
      simp only [Option.map_none]
      show (match U.decls.find? (·.name.name == sym) with
        | some d => d.name.internal
        | none => false) = _
      cases hd : U.decls.find? (·.name.name == sym) with
      | some d =>
        have hm := List.mem_of_find?_eq_some hd
        have hn : d.name.name = f0.symbol := by
          have := List.find?_some hd; simp only [beq_iff_eq] at this; rw [hf0s]; exact this
        dsimp only
        rw [decl_named hU' ht hf0m hm hn]; rfl
      | none =>
        dsimp only
        by_cases hext : f0.linkage = .external
        · rw [hext]; rfl
        · exfalso
          have hs' : C.symOf u sym f0.linkage = ⟨some u, sym⟩ := by simp [C.symOf, hext]
          rw [hs'] at hs
          rcases localDef_of hP hwf hs with ⟨g, hg, -, hgs, -⟩ | ⟨f, hf, b, hb, hfs, -⟩
          · have := List.find?_eq_none.1 hg0 g hg
            simp [hgs] at this
          · obtain ⟨fn, hfm, hffn⟩ := funcsOf_mem_left (unit_funcs hU') f hf b hb
            have := List.find?_eq_none.1 hfn fn hfm
            apply this
            simp only [Function.comp_apply, beq_iff_eq]
            rw [(funcA_post o U fn).1, func_name hffn]; exact hfs

theorem status_ne {g : GlobalVar} (h : g.status ≠ .declaration) : (g.status != .declaration) = true := by
  revert h; cases g.status <;> decide

theorem symOfRef_refOf' (u : Nat) (s : String) (l : Linkage) :
    Cfg.symOfRef u (Lower.refOf s l) = C.symOf u s l := by
  unfold Cfg.symOfRef Lower.refOf C.symOf
  cases l <;> rfl

/-- A symbol of internal or no linkage of unit `u` is defined by the unit's
selected lowering (`Proof.Emit.DefIn`). -/
theorem defIn_of {u : Nat} {P : Ast.Program} {U : Lc.Unit} (hP : ps[u]? = some P) (hU : lower P = .ok U)
    (hwf : ∀ s ∈ (srcL ps).syms, s.unit.isSome → ((srcL ps).objDefs s).length + ((srcL ps).funDefs s).length = 1) {sym : String} {l : Linkage} (hl : l ≠ .external)
    (hs : (⟨some u, sym⟩ : C.Sym) ∈ (srcL ps).syms) :
    Proof.Emit.DefIn (prepare (selectWith opt (middleAt o U))) (Lower.refOf sym l) := by
  have hU' := (lower_ok hU).2.2
  have hr : ∀ l', l' ≠ .external → Lower.refOf sym l' = Lower.refOf sym l := by
    intro l' hl'; cases l <;> cases l' <;> simp_all [Lower.refOf] <;> decide
  rcases localDef_of hP hwf hs with ⟨g, hg, hst, hgs, hgl⟩ | ⟨f, hf, b, hb, hfs, hfl⟩
  · obtain ⟨y, hy, hgy⟩ := mem_of_global hU' hg (by simp only [kept, status_ne hst, Bool.true_or])
    obtain ⟨hn, -, -, hi⟩ := global_ok hgy
    obtain ⟨items, hitems⟩ := Option.isSome_iff_exists.1 (hi.2 hst)
    have hint : y.name.internal = true := by rw [hn, refOf_internal]; revert hgl; cases g.linkage <;> decide
    exact .inr ⟨y, globals_ms_mem hy, items, (stored_of_not_comm (by simp [isComm, hint])).trans hitems,
      by rw [hn, hgs, hr _ hgl]⟩
  · obtain ⟨fn, hfn, hffn⟩ := funcsOf_mem_left (unit_funcs hU') f hf b hb
    refine .inl ⟨prepareFunc (Select.selFunc opt (postFunc o U fn)), ?_, ?_⟩
    · rw [(unit_select_middleAt o U).2.2]; exact List.mem_map_of_mem hfn
    · rw [(funcA_post o U fn).1]
      rw [func_name hffn, hfs, hr _ hfl]

/-- **A string literal of a lowered unit, as an initialiser's name,
resolves to the unit's internal object of the literal** (`refInternal`). -/
theorem refInternal_lit {P : Ast.Program} {U : Lc.Unit} (hU : lower P = .ok U) {d : StringData}
    (hd : d ∈ P.strings.toList) : refInternal (prepare (selectWith opt (middleAt o U))) d.symbol = true := by
  obtain ⟨y, hf, hi⟩ := Proof.Emit.lit_find (Proof.Lower.lower_strings hU) (lower_ok hU).2.2 hd
  unfold refInternal
  simp only [prepare]
  rw [(select_middleAt o U).1, hf]
  exact hi

/-- **The address an initialiser's name resolves to**: the block the C
semantics resolves `sym` to in unit `u` is at the address of the label
`refLabel` gives it. -/
theorem refLabel_addr {os : List Opts} {objs : List Obj} {L : Target.Link.Linked} {st : Target.Link.Linked.Stack}
    {F : Target.Open.Iface}
    (he : (os.zip ((Select.selUnits O (middles os lcs)).map prepare)).mapM (fun p => emit p.1 p.2 place) = .ok objs)
    (hlen : os.length = ((Select.selUnits O (middles os lcs)).map prepare).length)
    {u : Nat} {P : Ast.Program} {U : Lc.Unit} (hP : ps[u]? = some P) (hU : lcs[u]? = some U) (hPU : lower P = .ok U)
    (ht : Frontend.Typed P) (hwf : (srcL ps).WF) {sym : String}
    (hused : (C.usedSyms P).contains sym = true) {b : Nat} (hb : (srcL ps).resolve u sym = some b) :
    ∃ s, (srcL ps).statics[b]? = some s ∧
      (Emit.layout L objs st F).symAddr s = Proof.Emit.symNat L (refLabel (Proof.Emit.optsOf os u) (prepare (selectWith (O u) (middleAt (optsAt os u) U))) sym) := by
  unfold C.Linked.resolve at hb
  rw [hP] at hb
  cases hl : C.declLinkage P sym with
  | none =>
    -- A string literal of the unit (`Linked.strBlock`): its object is the
    -- unit's internal global of the literal, `Lower.strGlobal`.
    simp only [hl] at hb
    unfold C.Linked.strBlock at hb
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨hilt, hix, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hix
    obtain ⟨hxu, hxs⟩ := hix
    obtain ⟨P', hP', hd⟩ := Proof.Lower.strs_mem (List.getElem_mem hilt)
    rw [hxu] at hP'
    have hPP : P' = P := by
      have : (srcL ps).units[u]? = ps[u]? := rfl
      rw [this, hP] at hP'; cases hP'; rfl
    subst hPP
    refine ⟨⟨some u, sym⟩, ?_, ?_⟩
    · unfold C.Linked.statics
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map,
        List.getElem?_eq_getElem hilt]
      simp [hxu, hxs]
    · have hri := refInternal_lit (opt := O u) (o := optsAt os u) hPU hd
      rw [hxs] at hri
      obtain ⟨gs, -, hgs⟩ := unit_globals (lower_ok hPU).2.2
      have hy : Lower.strGlobal Target.x86_64_linux ((srcL ps).strs[i]).2 ∈ U.globals := by
        rw [hgs]; exact List.mem_append_right _ (List.mem_map.2 ⟨_, hd, rfl⟩)
      obtain ⟨items, hyi⟩ := Option.isSome_iff_exists.1
        (Proof.Lower.strGlobal_init Target.x86_64_linux ((srcL ps).strs[i]).2)
      have h := Proof.Emit.ourObj_symAddr (L := L) (st := st) (F := F) he hlen (ms_get_of hU) (globals_ms_mem hy) hyi
      rw [Proof.Lower.strGlobal_name, hxs] at h
      simp only [refLabel, hri]
      exact h
  | some l =>
  simp only [hl] at hb
  unfold C.Linked.blockOf at hb
  split at hb
  · rename_i hs
    cases hb
    refine ⟨C.symOf u sym l, Proof.Lower.statics_getElem?_syms (by
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hs), List.getElem_idxOf]), ?_⟩
    have hri := refInternal_eq (opt := O u) (o := optsAt os u) hP hPU ht hwf.localDef hused hl hs
    have hlab : refLabel (Proof.Emit.optsOf os u) (prepare (selectWith (O u) (middleAt (optsAt os u) U))) sym =
        symLabel (Proof.Emit.optsOf os u) (Lower.refOf sym l) := by
      simp only [refLabel, hri]; rfl
    rw [hlab, Proof.Emit.layout_symAddr, ← symOfRef_refOf',
      Proof.Emit.symName_of he hlen (ms_get_of hU) _ (fun hi o ho => ?_), Option.bind_some]
    obtain ⟨o', ho', heo⟩ := Proof.Emit.objs_get _ _ _ he hlen u _ (ms_get_of hU)
    rw [ho] at ho'; cases ho'
    have hle : l ≠ .external := by
      intro e; subst e; exact absurd hi (by simp [Lower.refOf]; decide)
    have hs' : C.symOf u sym l = ⟨some u, sym⟩ := by simp [C.symOf, hle]
    rw [hs'] at hs
    exact Proof.Emit.defIn_label_mem heo (defIn_of (o := optsAt os u) hP hPU hwf.localDef hle hs)
  · cases hb

/-- A name an address word of a defined object's initialiser refers to is
used by the unit (`C.usedSyms`). -/
theorem used_of_addr {P : Ast.Program} {g : GlobalVar} (hg : g ∈ P.globals.toList) (hst : g.status ≠ .declaration)
    {ini : GlobalInit} (hini : g.init = some ini) {sy : String} {off : Int}
    (hm : DataItem.addr sy off ∈ ini.flat.toList) : (C.usedSyms P).contains sy = true := by
  rw [List.contains_iff_mem]
  unfold C.usedSyms
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, ?_⟩)
  simp only [hst, ite_false, hini]
  exact List.mem_append_left _ (List.mem_filterMap.2 ⟨_, hm, rfl⟩)

end

end DataImageProof

open DataImageProof in
/-- **The data image of a string literal's block**: its emitted global
(`Lower.strGlobal`, of `.int` items) is loaded at its address, and holds
the literal's code units (`C.StrBlock`, `C.unitBytes`). -/
theorem dataImage_lit {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objs : List Obj}
    {bases : List (List Nat)} {foreign : List Target.Link.Component} {L : Target.Link.Linked}
    {st : Target.Link.Linked.Stack} {s₀ : MachineState} {m₀ : C.Mem}
    (hp : Pipeline units lcs objs) (hblen : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hlink : Proof.Emit.LinkOut ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) L)
    (hld : VerifiedCC.Target.Open.LinkLoaded L st (ifaceOfSrc .x86_64_linux units) s₀ prof)
    (hlow : (units.map (·.2)).mapM lower = .ok lcs) (hm₀ : C.InitMem (srcOf .x86_64_linux units) m₀)
    {b : Nat} {s : C.Sym} {blk : C.Block} {a i : Nat}
    (hsy : (srcOf .x86_64_linux units).syms[b]? = none) (hs0 : (srcOf .x86_64_linux units).statics[b]? = some s)
    (hb : m₀.blocks b = some blk) (ha : (Emit.layout L objs st (ifaceOfSrc .x86_64_linux units)).symAddr s = some a) (hi : i < blk.size) :
    ∃ w, Proof.Emit.flatOf s₀ (a + i) = some w ∧
      Bridge.ByteRel (Bridge.startTa (middles (units.map (·.1)) lcs) (Emit.layout L objs st (ifaceOfSrc .x86_64_linux units))) m₀ (blk.contents i) w := by
  rw [Proof.Lower.statics_lit hsy] at hs0
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hs0
  have hlen0 := List.getElem?_eq_none_iff.1 hsy
  obtain ⟨blk', hb', hS, -⟩ := hm₀.strs _ x hx
  rw [Nat.add_sub_cancel' hlen0, hb] at hb'; cases hb'
  obtain ⟨P, hPu, hd⟩ := Proof.Lower.strs_mem (List.mem_of_getElem? hx)
  obtain ⟨U, hU, hPU⟩ := lower_get_left hlow hPu
  obtain ⟨gs, -, hgs⟩ := unit_globals (lower_ok hPU).2.2
  have hy : Lower.strGlobal Target.x86_64_linux x.2 ∈ U.globals := by
    rw [hgs]; exact List.mem_append_right _ (List.mem_map.2 ⟨x.2, hd, rfl⟩)
  obtain ⟨w, hw⟩ : ∃ w, C.unitSize Target.x86_64_linux x.2.elem = w := ⟨_, rfl⟩
  have hsz : blk.size = x.2.units.size * w := by rw [hS.size, ← hw]; rfl
  have hcont : ∀ i, blk.contents i = (C.unitBytes w x.2.units.toList).getD i .undef := by
    intro i; rw [hS.contents i, ← hw]; rfl
  have hyi : (Lower.strGlobal Target.x86_64_linux x.2).init = some (x.2.units.map (DataItem.int w ·)) := by
    rw [← hw]; rfl
  have hysz : (Lower.strGlobal Target.x86_64_linux x.2).size = x.2.units.size * w := by rw [← hw]; rfl
  obtain ⟨he, hlen⟩ := emit_of_pipeline hp
  have hu := ms_get_of (O := rulesOf (units.map (·.1))) (os := units.map (·.1)) hU
  obtain ⟨obj, hobj', heo⟩ := Proof.Emit.objs_get _ _ _ he hlen x.1 _ hu
  obtain ⟨bc, hbc, hc⟩ := Proof.Emit.comps_get (foreign := foreign) hblen hobj'
  have hlen' : obj.sections.length ≤ bc.length := by have := hbs x.1 obj bc hobj' hbc; omega
  obtain ⟨A, hA, hnbss, hbss⟩ := Proof.Emit.Emit.data_of hlink hld.link.init
    (Proof.Emit.labelPlacement hld.link.wf) hc heo rfl hlen' (globals_ms_mem hy) hyi
  have hsa : (Emit.layout L objs st (ifaceOfSrc .x86_64_linux units)).symAddr ⟨some x.1, x.2.symbol⟩ = some A := by
    rw [← hA, ← Proof.Emit.ourObj_symAddr he hlen hu (globals_ms_mem hy) hyi]; rfl
  rw [ha] at hsa; cases hsa
  -- The startup bytes are the items' abstract bytes.
  have hcl' : ∀ l : List Nat, ∃ cl, (l.map (DataItem.int w ·)).mapM (C.initItemBytes (srcOf .x86_64_linux units) x.1) =
      some cl ∧ cl.flatten = C.unitBytes w l := by
    intro l
    induction l with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons v vs ih =>
      obtain ⟨cl, h1, h2⟩ := ih
      refine ⟨_ :: cl, by simp only [List.map_cons, List.mapM_cons, h1, C.initItemBytes]; rfl, ?_⟩
      rw [List.flatten_cons, h2]; simp [C.unitBytes]
  obtain ⟨cl, hcl, hbsf⟩ := hcl' x.2.units.toList
  rw [← Array.toList_map] at hcl
  have hil : i < (C.unitBytes w x.2.units.toList).length := by
    have hl : ∀ l : List Nat, (C.unitBytes w l).length = l.length * w := by
      intro l; induction l with
      | nil => simp [C.unitBytes]
      | cons v vs ih =>
        simp only [C.unitBytes, List.flatMap_cons, List.length_append, List.length_map,
          VerifiedCC.Proof.Lower.bytesOfInt_length] at ih ⊢
        rw [ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
    rw [hl, Array.length_toList, ← hsz]; exact hi
  have hci : blk.contents i = (C.unitBytes w x.2.units.toList)[i] := by
    rw [hcont i]; simp [List.getD_eq_getElem?_getD, hil]
  have hi' : i < (Lower.strGlobal Target.x86_64_linux x.2).size := by rw [hysz, ← hsz]; exact hi
  by_cases hk : globalKind (Lower.strGlobal Target.x86_64_linux x.2) (x.2.units.map (DataItem.int w ·)) = .bss
  · exfalso
    have hz : (x.2.units.map (DataItem.int w ·)).toList.all
        (fun i => match i with | .zeros _ => true | _ => false) = true := by
      revert hk; unfold globalKind; split
      · simp
      · split
        · rename_i h; intro _; rw [Array.all_toList]; exact h
        · simp
    have hpos : 0 < x.2.units.toList.length := by
      rw [Array.length_toList]
      rw [hsz] at hi
      exact Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_mul] at hi; omega
    obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos hpos
    have := List.all_eq_true.1 hz (.int w v) (by rw [Array.toList_map]; exact List.mem_map.2 ⟨v, hv, rfl⟩)
    simp at this
  · have haddr : ∀ sy off b', DataItem.addr sy off ∈ (x.2.units.map (DataItem.int w ·)).toList →
        (srcOf .x86_64_linux units).resolve x.1 sy = some b' → 0 ≤ off ∧
        ∃ blk a, m₀.blocks b' = some blk ∧ Bridge.startTa (middles (units.map (·.1)) lcs) (Emit.layout L objs st (ifaceOfSrc .x86_64_linux units)) b' = some a ∧
          off.toNat ≤ blk.size ∧
          Proof.Emit.symNat L (refLabel (Proof.Emit.optsOf (units.map (·.1)) x.1) (prepare (selectWith (rulesOf (units.map (·.1)) x.1) (middleAt (optsAt (units.map (·.1)) x.1) U))) sy) = some a := by
      intro sy off b' hm
      rw [Array.toList_map] at hm
      obtain ⟨v, -, hv⟩ := List.mem_map.1 hm
      cases hv
    have key := items_rel (Bridge.startTa (middles (units.map (·.1)) lcs) (Emit.layout L objs st (ifaceOfSrc .x86_64_linux units))) m₀
      (sym' := Proof.Emit.symNat L) (o := Proof.Emit.optsOf (units.map (·.1)) x.1)
      (un := prepare (selectWith (rulesOf (units.map (·.1)) x.1) (middleAt (optsAt (units.map (·.1)) x.1) U))) _ hcl
    obtain ⟨tl, htl, hrel⟩ := key haddr
    have hgb : Proof.Emit.globalBytes (Proof.Emit.symNat L) (Proof.Emit.optsOf (units.map (·.1)) x.1)
        (prepare (selectWith (rulesOf (units.map (·.1)) x.1) (middleAt (optsAt (units.map (·.1)) x.1) U))) (Lower.strGlobal Target.x86_64_linux x.2) (x.2.units.map (DataItem.int w ·)) =
        some (tl.flatten ++ List.replicate ((Lower.strGlobal Target.x86_64_linux x.2).size -
          Proof.Emit.initLen (x.2.units.map (DataItem.int w ·))) 0) := by
      simp only [Proof.Emit.globalBytes, htl, Option.map_some]
    have hfl := bytesRel_flatten _ _ hrel
    rw [hbsf] at hfl
    obtain ⟨x', hx', hxr⟩ := hfl.2 i _ (List.getElem?_eq_getElem hil)
    have hxl : i < tl.flatten.length := by rw [← hfl.1]; exact hil
    have hgl : i < (tl.flatten ++ List.replicate ((Lower.strGlobal Target.x86_64_linux x.2).size -
        Proof.Emit.initLen (x.2.units.map (DataItem.int w ·))) 0).length := by
      simp only [List.length_append]; omega
    have hmem := hnbss hk _ hgb i hgl
    refine ⟨x'.toBitVec, ?_, by rw [hci]; exact hxr⟩
    show Target.X64.byte s₀.data.dmem (a + i) = _
    rw [hmem, List.getElem_append_left hxl, (List.getElem?_eq_some_iff.1 hx').2]

namespace DataImageProof
open VerifiedCC.Target

/-- The layout's address of an external symbol of unit `u` is its
label's address in the link: an external name is its own label
(`Emit.symName`). -/
theorem ext_symAddr {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {L : Link.Linked}
    {st : Link.Linked.Stack} {F : Open.Iface} {al : Mx.Func → Assignment}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {g : IR.SymRef} (hi : g.internal = false) :
    (Emit.layout L objs st F).symAddr (IR.Cfg.symOfRef u g) = Proof.Emit.symNat L (symLabel (Proof.Emit.optsOf os u) g) := by
  rw [Proof.Emit.layout_symAddr, Proof.Emit.symName_of he hl hu g (fun h => by rw [hi] at h; cases h), Option.bind_some]

/-- **The loaded image of a common global of ours** (`isComm`) whose
name resolves to common storage: the layout gives its symbol the
storage's address, where the loader's initial memory holds zero at each
of its bytes (`LinkOk.common_zero`). -/
theorem comm_image {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {L : Link.Linked}
    {st : Link.Linked.Stack} {F : Open.Iface} {al : Mx.Func → Assignment} {cs : List Link.Component}
    {commons : List (Kraken.Label × Nat)} {envRet : Kraken.Label} {prof : Link.Profile}
    {mem : Nat → Option (BitVec 8)}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hlw : Link.linkWith commons cs envRet prof = .ok L) (hI : Link.InitMem L mem)
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {obj : Obj} (hobj : objs[u]? = some obj)
    {bc : List Nat} (hc : cs[u]? = some (obj.toObject.component bc))
    {y : Lc.Global} (hy : y ∈ un.globals) (hcm : isComm y = true) {sz al' : Nat}
    (hr : L.resolution y.name.name = some (.commonStorage sz al')) :
    ∃ A, (Emit.layout L objs st F).symAddr (IR.Cfg.symOfRef u y.name) = some A ∧
      ∀ j, j < y.size → mem (A + j) = some 0 := by
  obtain ⟨o', ho', heo⟩ := Proof.Emit.objs_get os ms objs he hl u un hu
  rw [hobj] at ho'; cases ho'
  have hi := Proof.Emit.isComm_external hcm
  have hd : ({ name := y.name.name, func := false, size := y.size, form := .common y.align } : Link.SymDef) ∈
      (obj.toObject.component bc).defs := by
    show _ ∈ obj.defs
    rw [(Proof.Emit.emit_ok_eq heo).2.2.1]
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hy, hcm⟩))
  obtain ⟨A, hA, hz⟩ := LinkOk.common_zero hlw hI hc rfl hd rfl hr
  refine ⟨A, ?_, hz⟩
  rw [ext_symAddr he hl hu hi]
  simpa [symLabel, hi] using hA

end DataImageProof

open DataImageProof in
/-- **Piece 3**: the loaded flat memory is the startup memory's data
image. -/
theorem dataImagePiece : DataImagePiece := by
  intro prof units lcs objs bases commons foreign envRet L st s₀ m₀ hP hm₀ hsh hok
  obtain ⟨hp, hblen, hbs, -, hf, hl, hwf, hld⟩ := hP
  have hlink := linkOut_of_pipeline hp hf hl
  intro b s blk a i hs hb hobj ha hi
  have hlow : (units.map (·.2)).mapM lower = .ok lcs := by rw [List.mapM_map]; exact hp.1
  -- A common definition of the source has common storage. At `srcOf` the
  -- intake refuses commons, so this holds vacuously; issue #1077's stage
  -- 4c-2c (b) restates the pieces at `srcAt` and proves it
  -- (`commonStorage_of_start`).
  have hcs : ∀ s ∈ (srcOf .x86_64_linux units).syms, ∀ x ∈ (srcOf .x86_64_linux units).objDefs s,
      x.2.isCommonDef = true → ∃ sz al, L.resolution x.2.symbol = some (.commonStorage sz al) := by
    intro s _ x hx hc
    obtain ⟨hd, -⟩ := objDefs_mem hx
    obtain ⟨P, hP, hg, -⟩ := objDecls_inv hd
    obtain ⟨⟨o, P'⟩, hu, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hP)
    rw [noCommonDef_of_pipeline hp _ hu _ hg] at hc; cases hc
  have hsyms : IR.Cfg.syms (middles (units.map (·.1)) lcs) = (srcOf .x86_64_linux units).statics := by
    rw [syms_middles, syms_middle, Linearise.syms_linearise]; exact Proof.Lower.lower_syms hlow
  have hs0 : (srcOf .x86_64_linux units).statics[b]? = some s := by rw [← hsyms]; exact hs
  cases hsy : (srcOf .x86_64_linux units).syms[b]? with
  | none => exact dataImage_lit hp hblen hbs hlink hld hlow hm₀ hsy hs0 hb ha hi
  | some s' =>
  rw [Proof.Lower.statics_getElem?_syms hsy] at hs0; cases hs0
  have hs' := hsy
  obtain ⟨blk', hb', hib, -⟩ := hm₀.blocks b s hs'
  rw [hb] at hb'; cases hb'
  cases hib with
  | fnUnit _ hk _ _ _ => simp [C.Block.isObject, hk] at hobj
  | fnEnv _ _ hk _ _ _ => simp [C.Block.isObject, hk] at hobj
  | objEnv _ _ _ _ _ _ howner _ =>
    obtain ⟨a', w, ha', hw, hc⟩ := hsh.envBytes b s blk hs' hb howner hobj i hi
    rw [ha] at ha'; cases ha'
    exact ⟨w, hw, by rw [hc]; rfl⟩
  | @objUnit u g n bs _ hdefs hn hibs hsize _ _ _ hcont =>
    have hdm : (u, g) ∈ (srcL (units.map (·.2))).objDefs s := by
      show (u, g) ∈ (srcOf .x86_64_linux units).objDefs s
      rw [hdefs]; exact List.mem_singleton_self _
    have hsm : s ∈ (srcOf .x86_64_linux units).syms := List.mem_of_getElem? hs'
    obtain ⟨hdd, hst⟩ := objDefs_mem hdm
    obtain ⟨P, hPu, hg, hsym⟩ := objDecls_inv hdd
    obtain ⟨U, hU, hPU⟩ := lower_get_left hlow hPu
    have hU' := (lower_ok hPU).2.2
    obtain ⟨y, hy, hgy⟩ := mem_of_global hU' hg (kept_of_def hst)
    obtain ⟨hyn, hysz, -, -⟩ := global_ok hgy
    have hyn' : y.size = n := by
      have : C.objSize Target.x86_64_linux P.composites g.type.ty = some n := by
        rw [← VerifiedCC.Proof.CStep.comps_of_unit (L := srcOf .x86_64_linux units) hPu]; exact hn
      rw [hysz] at this; cases this; rfl
    have hyi := global_init hgy hst
    have ht : Frontend.Typed P := by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hPu)
      exact (hp.2.2.2.1 x hx).1
    obtain ⟨he, hlen⟩ := emit_of_pipeline hp
    have hu := ms_get_of (O := rulesOf (units.map (·.1))) (os := units.map (·.1)) hU
    obtain ⟨obj, hobj', heo⟩ := Proof.Emit.objs_get _ _ _ he hlen u _ hu
    obtain ⟨bc, hbc, hc⟩ := Proof.Emit.comps_get (foreign := foreign) hblen hobj'
    have hlen' : obj.sections.length ≤ bc.length := by have := hbs u obj bc hobj' hbc; omega
    cases hcm : isComm y with
    | true =>
      -- A common global (`isComm`): its block is the common storage,
      -- zero-filled (`comm_image`), as its C bytes are (no initialiser).
      have hcm' := hcm
      simp only [isComm, Bool.and_eq_true] at hcm'
      have hcd : g.isCommonDef = true := by rw [← global_common hgy]; exact hcm'.1.1
      have hgn : g.init = none := by
        unfold GlobalVar.isCommonDef at hcd
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcd
        exact hcd.2
      obtain ⟨sz, al, hr⟩ := hcs s hsm (u, g) hdm hcd
      have hyname : y.name.name = g.symbol := by rw [hyn]; rfl
      rw [← hyname] at hr
      obtain ⟨A, hA, hz⟩ := comm_image (st := st) (F := ifaceOfSrc .x86_64_linux units) he hlen hl hld.link.init hu
        hobj' hc (globals_ms_mem hy) hcm hr
      rw [hyn, symOfRef_refOf', hsym, ha] at hA
      cases hA
      unfold C.initBytes at hibs
      rw [hgn] at hibs
      cases hibs
      obtain ⟨bs', hbs', hbl⟩ := hwf.initOK s hsm (u, g) hdm n hn
      unfold C.initBytes at hbs'
      rw [hgn] at hbs'
      cases hbs'
      have hil : i < n := by simp only [List.length_replicate] at hbl; omega
      have hci : blk.contents i = .int 0 := by
        rw [hcont i]; simp [List.getD_eq_getElem?_getD, hil]
      exact ⟨0, hz i (by omega), by rw [hci]; rfl⟩
    | false =>
    obtain ⟨A, hA, hnbss, hbss⟩ := Proof.Emit.Emit.data_of hlink hld.link.init
      (Proof.Emit.labelPlacement hld.link.wf) hc heo rfl hlen' (globals_ms_mem hy) ((stored_of_not_comm hcm).trans hyi)
    have hsa : (Emit.layout L objs st (ifaceOfSrc .x86_64_linux units)).symAddr s = some A := by
      rw [← hA, ← Proof.Emit.ourObj_symAddr he hlen hu (globals_ms_mem hy) ((stored_of_not_comm hcm).trans hyi), hyn,
        symOfRef_refOf', hsym]
    rw [ha] at hsa; cases hsa
    -- The startup bytes are the items' abstract bytes.
    obtain ⟨cl, hcl, hbsf⟩ : ∃ cl, ((g.init.map (·.flat)).getD #[.zeros y.size]).toList.mapM
        (C.initItemBytes (srcOf .x86_64_linux units) u) = some cl ∧ bs = cl.flatten := by
      unfold C.initBytes at hibs
      cases hgi : g.init with
      | some ini =>
        rw [hgi] at hibs
        obtain ⟨cl, hcl, rfl⟩ := Option.map_eq_some_iff.1 hibs
        exact ⟨cl, by simpa using hcl, rfl⟩
      | none =>
        rw [hgi] at hibs; cases hibs
        exact ⟨[List.replicate n (.int 0)], by simp [C.initItemBytes, hyn', List.mapM_cons, pure, bind, Option.bind], by simp⟩
    obtain ⟨bs', hbs', hbl⟩ := hwf.initOK s hsm (u, g) hdm n hn
    rw [hibs] at hbs'; cases hbs'
    have hil : i < bs.length := by omega
    have hci : blk.contents i = bs[i] := by rw [hcont i]; simp [List.getD_eq_getElem?_getD, hil]
    have hi' : i < y.size := by omega
    by_cases hk : globalKind y ((g.init.map (·.flat)).getD #[.zeros y.size]) = .bss
    · have hz : ((g.init.map (·.flat)).getD #[.zeros y.size]).toList.all
          (fun i => match i with | .zeros _ => true | _ => false) = true := by
        revert hk; unfold globalKind; split
        · simp
        · split
          · rename_i h; intro _; rw [Array.all_toList]; exact h
          · simp
      have h0 : bs[i] = .int 0 := zeros_bytes _ hz hcl _ (by rw [← hbsf]; exact List.getElem_mem hil)
      exact ⟨0, hbss hk i (Nat.lt_of_lt_of_le hi' (Nat.le_max_right _ _)), by rw [hci, h0]; rfl⟩
    · have hsome := addr_items_sym hlink hld.link.init hc heo rfl hlen' (globals_ms_mem hy) ((stored_of_not_comm hcm).trans hyi) hk
      have haddr : ∀ sy off b', DataItem.addr sy off ∈ ((g.init.map (·.flat)).getD #[.zeros y.size]).toList →
          (srcOf .x86_64_linux units).resolve u sy = some b' → 0 ≤ off ∧
          ∃ blk a, m₀.blocks b' = some blk ∧ Bridge.startTa (middles (units.map (·.1)) lcs) (Emit.layout L objs st (ifaceOfSrc .x86_64_linux units)) b' = some a ∧
            off.toNat ≤ blk.size ∧
            Proof.Emit.symNat L (refLabel (Proof.Emit.optsOf (units.map (·.1)) u) (prepare (selectWith (rulesOf (units.map (·.1)) u) (middleAt (optsAt (units.map (·.1)) u) U))) sy) = some a := by
        intro sy off b' hm hres
        cases hgi : g.init with
        | none => rw [hgi] at hm; simp at hm
        | some ini =>
          rw [hgi] at hm
          simp only [Option.map_some, Option.getD_some] at hm
          obtain ⟨b'', blk'', hres', hblk, h0, hle⟩ := hok s hsm (u, g) hdm ini hgi sy off hm
          rw [hres] at hres'; cases hres'
          have hused := used_of_addr hg hst hgi hm
          obtain ⟨s'', hs'', hfl⟩ := refLabel_addr he hlen hPu hU hPU ht hwf hused hres
          obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.1 (hsome sy off (by rw [hgi]; simpa using hm))
          refine ⟨h0, blk'', S', hblk, ?_, by omega, hS'⟩
          rw [Bridge.startTa_eq (s := s'') (by unfold Bridge.symAt; rw [hsyms]; exact hs''),
            hfl, hS']
      have key := items_rel (Bridge.startTa (middles (units.map (·.1)) lcs) (Emit.layout L objs st (ifaceOfSrc .x86_64_linux units))) m₀
        (sym' := Proof.Emit.symNat L) (o := Proof.Emit.optsOf (units.map (·.1)) u)
        (un := prepare (selectWith (rulesOf (units.map (·.1)) u) (middleAt (optsAt (units.map (·.1)) u) U))) _ hcl
      obtain ⟨tl, htl, hrel⟩ := key haddr
      have hgb : Proof.Emit.globalBytes (Proof.Emit.symNat L) (Proof.Emit.optsOf (units.map (·.1)) u)
          (prepare (selectWith (rulesOf (units.map (·.1)) u) (middleAt (optsAt (units.map (·.1)) u) U))) y ((g.init.map (·.flat)).getD #[.zeros y.size]) =
          some (tl.flatten ++ List.replicate (y.size - Proof.Emit.initLen ((g.init.map (·.flat)).getD #[.zeros y.size])) 0) := by
        simp only [Proof.Emit.globalBytes, htl, Option.map_some]
      have hfl := bytesRel_flatten _ _ hrel
      rw [← hbsf] at hfl
      obtain ⟨x, hx, hxr⟩ := hfl.2 i bs[i] (List.getElem?_eq_getElem hil)
      have hxl : i < tl.flatten.length := by rw [← hfl.1]; exact hil
      have hgl : i < (tl.flatten ++ List.replicate (y.size - Proof.Emit.initLen
          ((g.init.map (fun x : GlobalInit => x.flat)).getD #[.zeros y.size])) 0).length := by
        simp only [List.length_append]; omega
      have hmem := hnbss hk _ hgb i hgl
      refine ⟨x.toBitVec, ?_, by rw [hci]; exact hxr⟩
      show Target.X64.byte s₀.data.dmem (a + i) = _
      rw [hmem, List.getElem_append_left hxl, (List.getElem?_eq_some_iff.1 hx).2]

end VerifiedCC.Main
