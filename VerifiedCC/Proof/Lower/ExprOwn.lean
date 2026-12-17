/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprDecomp

/-!
# One step of a head node's own code

For a head node (`Own`) whose own code starts with `s`: every step of
`s` gives an `Adv` (C goes wrong, or reaches an expression matching the
code after `s`), and an `s` with no step makes C go wrong (`HeadOK`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

variable (X L a G ρ m) in
/-- **The steps of a head's first own statement `s`**; with `floats`
(`fl`), against `MRAt` at the flag (`AdvAt`). -/
def HeadOKAt (fl : Bool) (k : C.RExpr) (n : Nat) (s : St) (rest : List St) (r : Option AExpr) (n' : Nat) : Prop :=
  (∀ ρ' m' s', CodeStep G ρ m s ρ' m' s' → AdvAt X L a G fl ρ' k m m' n (flatS s' ++ rest) r n') ∧
    (CodeStuck G ρ m s → Wrongs L a k m)

variable (X L a G ρ m) in
/-- `HeadOKAt` without `floats`. -/
abbrev HeadOK := HeadOKAt L a X G ρ m false

/-- A catch-up to a value of the result is an advance with no code left. -/
theorem AdvAt.of_cum {fl : Bool} {ρ' : Cfg.Temps} {k : C.RExpr} {m' : C.Mem} {n n' : Nat} {r : Option AExpr}
    (h : CUm L a G ρ' k m m' r) (hr : RB n' r) (hn : n ≤ n') : AdvAt X L a G fl ρ' k m m' n [] r n' := by
  rcases h with ⟨v, fp, hs, hv⟩ | hw
  · exact .inr ⟨_, hs, .val hv hr hn⟩
  · exact .inl hw

/-- A head whose own code is one instruction other than a call. -/
theorem HeadOKAt.instr {fl : Bool} {k : C.RExpr} {n n' : Nat} {i : Instr} {r : Option AExpr} (hc : Cfg.isCall i = false)
    (hs : ∀ ρ' m', InstrStep G ρ i m ρ' m' → CUm L a G ρ' k m m' r) (hr : RB n' r) (hn : n ≤ n')
    (hw : (¬ ∃ ρ' m', InstrStep G ρ i m ρ' m') → Wrongs L a k m) :
    HeadOKAt L a X G ρ m fl k n (.instr i) [] r n' := by
  refine ⟨fun ρ' m' s' h => ?_, fun h => hw h.2⟩
  cases h with
  | instr h => simpa [flatS] using AdvAt.of_cum (fl := fl) (hs _ _ h) hr hn

theorem nis_of_gr {nd ty ks} (hg : GR L a (.op nd ty ks)) (hnc : ∀ f args fty, nd ≠ .call f args fty)
    (htr : ∀ nm fe, nd ≠ .builtin .trap ⟨[]⟩ nm fe) : C.NodeInSlice L.target nd ty :=
  nodeOK_slice (gr_op hg).1 hnc htr

theorem rb_temp {t : Sty} {x n' : Nat} (h : x < n') : RB n' (some ⟨t, .temp ⟨x⟩⟩) :=
  fun _ hv => by cases hv; exact ReadsBelow.temp h

/-- The typing of a node other than a designator or a callee. -/
theorem srcT_expr {Y : Typed.Ctx} {nd ty c l} (h : SrcT Y (.mk nd ty c l)) (hl : Typed.lvalue Y (.mk nd ty c l) = false)
    (hc : Typed.callee Y (.mk nd ty c l) = false) : Typed.node' Y ty nd = true := by
  rcases h with h | h | h
  · simpa [Typed.expr] using h
  · rw [hl] at h; cases h
  · rw [hc] at h; cases h

theorem tr_node {Y : Typed.Ctx} {nd ty ks} (h : TR Y (.op nd ty ks))
    (hl : ∀ c l, Typed.lvalue Y (.mk nd ty c l) = false) (hc : ∀ c l, Typed.callee Y (.mk nd ty c l) = false) :
    Typed.node' Y ty nd = true := by
  obtain ⟨⟨c, l, hst⟩, -⟩ := tr_op h
  exact srcT_expr hst (hl c l) (hc c l)

/-! ### The heads with one instruction -/

theorem head_valSet {v fp n t x n'} {e : Expr t} (he : e.eval G ρ = some v) (hty : TyOK t v) (hx : n ≤ x)
    (hx' : x < n') : HeadOK L a X G ρ m (.val v fp) n (.instr (.set (⟨x⟩ : Temp t) e)) [] (some ⟨t, .temp ⟨x⟩⟩) n' :=
  HeadOKAt.instr rfl (fun ρ' m' h => by
      cases h with
      | set he' => rw [he] at he'; cases he'; exact .inl ⟨v, fp, RStar.toB .refl, valR_set hty⟩)
    (rb_temp hx') (by omega) fun h => (h ⟨_, _, .set he⟩).elim

section
variable (hA : AtomR X G L a)
include hA

theorem head_unary (hP : StepParts) {op ak e ty k n w s v n₁} (hg : GR L a (.op (.unary op ak e) ty [k]))
    (ht : TR Y (.op (.unary op ak e) ty [k])) (h : MR X G ρ m k n [] (some ⟨.int w s, v⟩) n₁)
    (hk : KindR ak (.int w s)) :
    HeadOK L a X G ρ m (.op (.unary op ak e) ty [k]) n
      (.instr (.set (⟨n₁⟩ : Temp (.int w s)) (.un (match (generalizing := false) op with | .neg => .neg | .bitNot => .not) v)))
      [] (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1) := by
  have hcu := MRAt.catchUp (m := m) hA h rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hb := MRAt.bounds h
  exact HeadOKAt.instr rfl (fun ρ' m' hi => by
      have h2 := step_unary (e := e) (ty := ty) hk hcu (hb.2.2 _ rfl) hi; rw [h2.1]; exact h2.2)
    (rb_temp (by omega)) (by omega) (hP.unaryStuck (nis_of_gr hg (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)) hk hcu)

theorem head_builtin {b e ty k n w s v n₁ r nm fe} (hg : GR L a (.op (.builtin b ⟨[e]⟩ nm fe) ty [k]))
    (ht : TR Y (.op (.builtin b ⟨[e]⟩ nm fe) ty [k])) (h : MR X G ρ m k n [] (some ⟨.int w s, v⟩) n₁)
    (hb : BitOps.bitExpr? b v = some r) :
    HeadOK L a X G ρ m (.op (.builtin b ⟨[e]⟩ nm fe) ty [k]) n (.instr (.set (⟨n₁⟩ : Temp r.1) r.2)) []
      (some ⟨r.1, .temp ⟨n₁⟩⟩) (n₁ + 1) := by
  have hcu := MRAt.catchUp (m := m) hA h rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hbd := MRAt.bounds h
  exact HeadOKAt.instr rfl (fun ρ' m' hi => by
      have h2 := step_builtin (e := e) (ty := ty) (nm := nm) (fe := fe) hb hcu (hbd.2.2 _ rfl) hi; rw [h2.1]; exact h2.2)
    (rb_temp (by omega)) (by omega) (stuck_builtin hb hcu)

theorem head_arith {fe : Bool} {op ak x y ty ka kb n va n₁ vb n₂ r} (hg : GR L a (.op (.arith op ak x y fe) ty [ka, kb]))
    (ht : TR Y (.op (.arith op ak x y fe) ty [ka, kb])) (ha : MR X G ρ m ka n [] (some va) n₁)
    (hb : MR X G ρ m kb n₁ [] (some vb) n₂) (hk : KindR ak va.1) (har : ArithR op va vb r) :
    HeadOK L a X G ρ m (.op (.arith op ak x y fe) ty [ka, kb]) n (.instr (.set (⟨n₂⟩ : Temp r.1) r.2)) []
      (some ⟨r.1, .temp ⟨n₂⟩⟩) (n₂ + 1) := by
  have hca := MRAt.catchUp (m := m) hA ha rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hcb := MRAt.catchUp (m := m) hA hb rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have ba := MRAt.bounds ha; have bb := MRAt.bounds hb
  have hn := nis_of_gr hg (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
  exact HeadOKAt.instr rfl (fun ρ' m' hi => by
      obtain ⟨rfl, h'⟩ := step_arith hn hk har hca hcb ((ba.2.2 _ rfl).mono bb.1) (bb.2.2 _ rfl) hi; exact CUm.of_cu h')
    (rb_temp (by omega)) (by omega) (step_arith_stuck hn hk har hca hcb)

theorem head_convInt {cf fe : Bool} {ck e ty k n w s v n₁ w' s'} (hT : X.T = L.target)
    (hck : ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast)
    (hg : GR L a (.op (.conv ck e cf fe) ty [k])) (ht : TR Y (.op (.conv ck e cf fe) ty [k]))
    (h : MR X G ρ m k n [] (some ⟨.int w s, v⟩) n₁) (hs : styOf? X.T ty.ty = some (.int w' s')) :
    HeadOK L a X G ρ m (.op (.conv ck e cf fe) ty [k]) n (.instr (.set (⟨n₁⟩ : Temp (.int w' s')) (.conv v))) []
      (some ⟨.int w' s', .temp ⟨n₁⟩⟩) (n₁ + 1) := by
  have hcu := MRAt.catchUp (m := m) hA h rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hb := MRAt.bounds h
  have hn := nis_of_gr hg (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
  obtain ⟨k₂, hk₂⟩ := styOf_int_inv hs
  rw [hk₂] at hs
  have hty := tr_node ht (fun _ _ => by rcases hck with rfl | rfl | rfl | rfl | rfl <;> rfl)
    (fun _ _ => by rcases hck with rfl | rfl | rfl | rfl | rfl <;> rfl)
  have hnb : k₂ ≠ .bool := by
    rcases hck with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Typed.node', Typed.intConv, Bool.and_eq_true, Bool.not_eq_true'] at hty
      exact ne_bool_of hty.2.1 hty.2.2 hk₂
  have he : ∃ k₁, e.ty.ty = .int k₁ := by
    rcases hck with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Typed.node', Typed.intConv, Bool.and_eq_true, Bool.not_eq_true'] at hty
      exact intTy_ty hty.1.2
  exact HeadOKAt.instr rfl (fun ρ' m' hi => by
      obtain ⟨rfl, h'⟩ := step_convInt hT.symm hck hn he hk₂ hs hnb hcu (hb.2.2 _ rfl) hi; exact CUm.of_cu h')
    (rb_temp (by omega)) (by omega) (step_convInt_stuck hck hn he hk₂ hcu)

theorem head_ptrToInt {cf fe : Bool} {e ty k n p n₁ w s} (hT : X.T = L.target) (hg : GR L a (.op (.conv .pointerToInt e cf fe) ty [k]))
    (ht : TR Y (.op (.conv .pointerToInt e cf fe) ty [k])) (h : MR X G ρ m k n [] (some ⟨.ptr, p⟩) n₁)
    (hs : styOf? X.T ty.ty = some (.int w s)) :
    HeadOK L a X G ρ m (.op (.conv .pointerToInt e cf fe) ty [k]) n (.instr (.ptrToInt (⟨n₁⟩ : Temp (.int w s)) p)) []
      (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1) := by
  have hcu := MRAt.catchUp (m := m) hA h rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hb := MRAt.bounds h
  have hn := nis_of_gr hg (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
  obtain ⟨k₂, hk₂⟩ := styOf_int_inv hs
  rw [hk₂, hT] at hs
  have hnb : k₂ ≠ .bool := by
    have := tr_node ht (fun _ _ => rfl) (fun _ _ => rfl); simp [Typed.node', Typed.intConv] at this
  exact HeadOKAt.instr rfl (fun ρ' m' hi => step_ptrToInt hk₂ hs hnb hcu (hb.2.2 _ rfl) hi)
    (rb_temp (by omega)) (by omega) (step_ptrToInt_stuck hn hk₂ hs hnb hcu)

theorem head_ptrDiff {x y sz ty ka kb n pa n₁ pb n₂} (hT : X.T = L.target)
    (hg : GR L a (.op (.ptrDiff x y sz) ty [ka, kb])) (ht : TR Y (.op (.ptrDiff x y sz) ty [ka, kb]))
    (ha : MR X G ρ m ka n [] (some ⟨.ptr, pa⟩) n₁) (hb : MR X G ρ m kb n₁ [] (some ⟨.ptr, pb⟩) n₂)
    (hs : styOf? X.T ty.ty = some .offset) :
    HeadOK L a X G ρ m (.op (.ptrDiff x y sz) ty [ka, kb]) n (.instr (.ptrDiff ⟨n₂⟩ pa pb sz)) []
      (some ⟨.offset, .temp ⟨n₂⟩⟩) (n₂ + 1) := by
  have hca := MRAt.catchUp (m := m) hA ha rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hcb := MRAt.catchUp (m := m) hA hb rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have ba := MRAt.bounds ha; have bb := MRAt.bounds hb
  have hn := nis_of_gr hg (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
  obtain ⟨k₂, hk₂⟩ := styOf_int_inv hs
  rw [hk₂, hT] at hs
  exact HeadOKAt.instr rfl (fun ρ' m' hi =>
      step_ptrDiff hn hk₂ hs hca hcb ((ba.2.2 _ rfl).mono bb.1) (bb.2.2 _ rfl) hi)
    (rb_temp (by omega)) (by omega) (step_ptrDiff_stuck hn hk₂ hs hca hcb)

theorem head_cmpPtr {fe : Bool} (hP : StepParts) {op x y ty ka kb n pa n₁ pb n₂} (hg : GR L a (.op (.cmp op .pointer x y fe) ty [ka, kb]))
    (ht : TR Y (.op (.cmp op .pointer x y fe) ty [ka, kb])) (ha : MR X G ρ m ka n [] (some ⟨.ptr, pa⟩) n₁)
    (hb : MR X G ρ m kb n₁ [] (some ⟨.ptr, pb⟩) n₂) :
    HeadOK L a X G ρ m (.op (.cmp op .pointer x y fe) ty [ka, kb]) n (.instr (.ptrCmp ⟨n₂⟩ (cmpOf op) pa pb)) []
      (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1) := by
  have hca := MRAt.catchUp (m := m) hA ha rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hcb := MRAt.catchUp (m := m) hA hb rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have ba := MRAt.bounds ha; have bb := MRAt.bounds hb
  have hn := nis_of_gr hg (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
  have hra := (ba.2.2 _ rfl).mono bb.1; have hrb := bb.2.2 _ rfl
  refine HeadOKAt.instr rfl (fun ρ' m' hi => ?_) (rb_temp (by omega)) (by omega) (hP.cmpPtrStuck hn hca hcb)
  cases op with
  | eq => exact step_ptrEq (.inl rfl) hn hca hcb hra hrb hi
  | ne => exact step_ptrEq (.inr rfl) hn hca hcb hra hrb hi
  | lt => exact step_ptrRel (.inl rfl) hn hca hcb hra hrb hi
  | gt => exact step_ptrRel (.inr (.inl rfl)) hn hca hcb hra hrb hi
  | le => exact step_ptrRel (.inr (.inr (.inl rfl))) hn hca hcb hra hrb hi
  | ge => exact step_ptrRel (.inr (.inr (.inr rfl))) hn hca hcb hra hrb hi

theorem head_cmpInt {fe : Bool} (hP : StepParts) {op ck x y ty ka kb n w s ea n₁ eb n₂} (hck : ck ≠ .pointer)
    (hg : GR L a (.op (.cmp op ck x y fe) ty [ka, kb])) (ht : TR Y (.op (.cmp op ck x y fe) ty [ka, kb]))
    (ha : MR X G ρ m ka n [] (some ⟨.int w s, ea⟩) n₁) (hb : MR X G ρ m kb n₁ [] (some ⟨.int w s, eb⟩) n₂) :
    HeadOK L a X G ρ m (.op (.cmp op ck x y fe) ty [ka, kb]) n (.instr (.set (⟨n₂⟩ : Temp .cint) (.cmp (cmpOf op) ea eb)))
      [] (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1) := by
  have hca := MRAt.catchUp (m := m) hA ha rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hcb := MRAt.catchUp (m := m) hA hb rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have ba := MRAt.bounds ha; have bb := MRAt.bounds hb
  have hn := nis_of_gr hg (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
  have hci : C.cmpIsInt ck = true := by
    have hty := tr_node ht (fun _ _ => rfl) (fun _ _ => rfl)
    cases ck with
    | pointer => exact absurd rfl hck
    | _ => simp only [Typed.node', Bool.and_eq_true] at hty; exact cmpOk_int hty.1.1.1.1.1
  exact HeadOKAt.instr rfl (fun ρ' m' hi => by
      obtain ⟨rfl, h'⟩ := step_cmpInt hci hn hca hcb ((ba.2.2 _ rfl).mono bb.1) (bb.2.2 _ rfl) hi; exact h')
    (rb_temp (by omega)) (by omega) (hP.cmpIntStuck hci hn hca hcb)

end

/-! ### Typing facts of the heads -/

theorem slice_notFnPtr {q : QualType} {τ : Slice.Ty} (h : Slice.QualType.slice? q = some τ) : ¬ IsFnPtr q.ty := by
  intro hf
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h
  match t, hf with
  | .pointer ⟨.function _, qs', w'⟩, _ =>
    simp only [Slice.CType.slice?, Slice.QualType.slice?] at ht
    split at ht <;> simp [Slice.CType.slice?] at ht

/-- An access of a slice type, as the lowering's chunk and alignment. -/
theorem slice_access {T : Target} {q : QualType} {τ : Slice.Ty} {t : Sty} {al : Nat} (hT : T = Target.x86_64_linux)
    (h : Slice.QualType.slice? q = some τ) (hs : styOf? T q.ty = some t) (hal : C.alignOf T q.ty = some al)
    (ha : (C.accessOf T q).isSome) : ∃ c, C.accessOf T q = some (c, al) ∧ ChunkR c t := by
  obtain ⟨⟨c, al'⟩, hacc⟩ := Option.isSome_iff_exists.mp ha
  by_cases hb : q.ty = .int .bool
  · obtain ⟨rfl, hal'⟩ := chunk_of_bool hb hacc
    rw [hal] at hal'; cases hal'
    subst hT; rw [hb, styOf_bool] at hs; cases hs
    exact ⟨_, hacc, .inr ⟨rfl, rfl⟩⟩
  · obtain ⟨rfl, hal'⟩ := chunk_of_sty hs (slice_notFnPtr h) hb hacc
    rw [hal] at hal'; cases hal'; exact ⟨_, hacc, .refl _⟩

theorem intBytes_single {m : C.Mem} {x : C.AByte} {ints : List (BitVec 8)} (h : m.intBytes [x] = some ints) :
    ∃ y, ints = [y] := by
  unfold C.Mem.intBytes at h
  cases hx : m.intByte x <;> simp [hx] at h
  exact ⟨_, h.symm⟩

theorem load_bool_val {m m' : C.Mem} {al p b off} {v : C.Val} (h : m.Load .bool al p b off m' v) :
    v = .undef ∨ ∃ y : BitVec 8, v = .int y.toNat ∧ y.toNat ≤ 1 := by
  cases h with
  | mk _ _ hd =>
    cases hd with
    | bool _ _ hle => exact .inr ⟨_, rfl, hle⟩
    | indet => exact .inl rfl

/-- **A `_Bool` load**: the lowered load of the unsigned byte is C's
`_Bool` load where the byte is 0 or 1, or indeterminate. Where it is
neither, C's load is undefined (C17 6.2.6.1p5): with the addresses the
load revealed fixed in advance (`load_placed`), C's load has no step
(`RedUB.placed`). -/
theorem step_loadBool {cf fe : Bool} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {n₁ al : Nat} {pa : Expr .ptr} {ρ' m'}
    (hw : MInv m) (hpos : ObjPos m)
    (hv : e.ty.quals.volatile = false) (hacc : C.accessOf L.target e.ty = some (.bool, al))
    (hk : CUL L a G ρ k m pa) (hr : ReadsBelow n₁ pa)
    (h : InstrStep G ρ (.load (⟨n₁⟩ : Temp (.int .b8 false)) pa al) m ρ' m') :
    CUm L a G ρ' (.op (.conv .lvalue e cf fe) ty [k]) m m' (some ⟨.int .b8 false, .temp ⟨n₁⟩⟩) := by
  cases h with
  | @load _ _ _ _ _ q b off _ v hp hl =>
    have hag : AgreeBelow n₁ ρ (ρ.set ⟨.int .b8 false, ⟨n₁⟩⟩ v) := agree_set (Nat.le_refl _) _
    refine CUm.op1L (CUL.agree hk hr hag) fun q' fp hq => ?_
    rw [← eval_agree hag _ hr, hp] at hq; cases hq
    by_cases hc : C.WriteClash fp ⟨false, b, off, C.Chunk.bool.size, false, false, C.lvRepr e, C.touchKind C.Chunk.bool e⟩
    · exact CUm.loadClash hv hacc hl hc
    have hok := valR_set (G := G) (ρ := ρ) (x := n₁) (load_tyOK hl)
    have hin : C.RedInSlice L.target (.op (.conv .lvalue e cf fe) ty [.loc q fp]) :=
      inSlice1 rfl ⟨hv, by rw [hacc]; rfl⟩
    have hL := hl
    cases hl with
    | mk hres hb hd =>
      cases hd with
      | int he hi =>
        obtain ⟨y, rfl⟩ := intBytes_single hi
        by_cases hle : y.toNat ≤ 1
        · have hd' := C.Mem.Decode.bool he hi hle
          rw [← intOfBytes_byte] at hd'
          exact CUm.red (.load hv hacc (.mk hres hb hd') hc) hok
        · obtain ⟨hmore, hdet⟩ := load_placed hw hpos hL
          refine .inr ⟨id, _, m, IsCtx.id, .refl .., .inr (.placed hmore hin ?_)⟩
          refine Red.noStep_of_imm (by simp [C.RExpr.done]) (by simp) (fun r' m₂ hred hnp => ?_)
          cases hred with
          | defer => exact hnp _ _ rfl
          | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
          | load _ hacc' hl₂ _ =>
            rw [hacc] at hacc'; cases hacc'
            obtain ⟨-, -, -, rfl⟩ := hdet _ _ _ _ (load_bool_int hl₂)
            rcases load_bool_val hl₂ with h₀ | ⟨z, hz, hz'⟩
            · cases h₀
            · rw [intOfBytes_byte] at hz
              have : y.toNat = z.toNat := by exact_mod_cast C.Val.int.inj hz
              omega
          | loadNullptr _ ht => simp [C.accessOf, C.chunkOf, ht] at hacc
          | loadAgg _ _ hcomp => simp [C.accessOf, C.chunkOf, hcomp] at hacc
      | indet h₁ h₂ he hi =>
        exact CUm.red (.load hv hacc (.mk hres hb (.indet (by simp) (by simp) he hi)) hc) hok

section
variable (hA : AtomR X G L a)
include hA

theorem head_load {cf fe : Bool} (hP : StepParts) {e ty k n p n₁ t al} (hT : X.T = L.target) (hT' : L.target = Target.x86_64_linux)
    (hw : MInv m) (hpos : ObjPos m)
    (hg : GR L a (.op (.conv .lvalue e cf fe) ty [k])) (ht : TR Y (.op (.conv .lvalue e cf fe) ty [k]))
    (hl : ML X G ρ m k n [] p n₁) (hs : styOf? X.T ty.ty = some t) (hal : C.alignOf X.T e.ty.ty = some al) :
    HeadOK L a X G ρ m (.op (.conv .lvalue e cf fe) ty [k]) n (.instr (.load (⟨n₁⟩ : Temp t) p al)) []
      (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1) := by
  have hcu := MLAt.catchUp (m := m) hA hl rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hb := MLAt.bounds hl
  obtain ⟨hv, hacc⟩ := nis_of_gr hg (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
  have hty := tr_node ht (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [Typed.node', Bool.and_eq_true, Typed.isScalar, Typed.tyOf, beq_iff_eq] at hty
  obtain ⟨⟨-, hsc⟩, heq⟩ := hty
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hsc
  rw [hT] at hs hal
  have hs' : styOf? L.target e.ty.ty = some t := by
    rw [hT'] at hs ⊢; rw [styOf?_slice hτ]; rw [styOf?_slice (heq.trans hτ)] at hs; exact hs
  obtain ⟨c, hacc', hcr⟩ := slice_access hT' hτ hs' hal hacc
  rcases hcr with rfl | ⟨rfl, rfl⟩
  · exact HeadOKAt.instr rfl (fun ρ' m' hi => step_load hv hacc' hcu hb.2.2 hi) (rb_temp (by omega)) (by omega)
      (hP.loadStuck hv hacc' (.refl _) hcu)
  · exact HeadOKAt.instr rfl (fun ρ' m' hi => step_loadBool hw hpos hv hacc' hcu hb.2.2 hi) (rb_temp (by omega))
      (by omega) (hP.loadStuck hv hacc' (.inr ⟨rfl, rfl⟩) hcu)

theorem head_assign (hP : StepParts) {lv rv ty kl kr n p n₁ t v n₂ al} (hT : X.T = L.target)
    (hT' : L.target = Target.x86_64_linux)
    (hg : GR L a (.op (.assign lv rv) ty [kl, kr])) (ht : TR Y (.op (.assign lv rv) ty [kl, kr]))
    (hl : ML X G ρ m kl n [] p n₁) (hs : styOf? X.T lv.ty.ty = some t) (hr : MR X G ρ m kr n₁ [] (some ⟨t, v⟩) n₂)
    (hal : C.alignOf X.T lv.ty.ty = some al) :
    HeadOK L a X G ρ m (.op (.assign lv rv) ty [kl, kr]) n (.instr (.store p v al)) [] (some ⟨t, v⟩) n₂ := by
  have hcl := MLAt.catchUp (m := m) hA hl rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hcr := MRAt.catchUp (m := m) hA hr rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have bl := MLAt.bounds hl; have br := MRAt.bounds hr
  obtain ⟨hv, hacc⟩ := nis_of_gr hg (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
  have hty := tr_node ht (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [Typed.node', Bool.and_eq_true, Typed.isScalar, Typed.tyOf, beq_iff_eq] at hty
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hty.1.1.1.2
  rw [hT] at hs hal
  obtain ⟨c, hacc', hch⟩ := slice_access hT' hτ hs hal hacc
  exact HeadOKAt.instr rfl (fun ρ' m' hi => by
      have h2 := step_assign (rv := rv) (ty := ty) hv hacc' hch hcl hcr hi; rw [h2.1]; exact h2.2) br.2.2 (by omega)
    (hP.assignStuck hv hacc' hch hcl hcr)

/-- No integer to pointer conversion is typed. -/
theorem tr_intToPtr {cf fe : Bool} {e ty k} (ht : TR Y (.op (.conv .intToPointer e cf fe) ty [k])) : False := by
  have := tr_node ht (fun _ _ => rfl) (fun _ _ => rfl)
  simp [Typed.node', Typed.intConv] at this

end

/-! ### Heads proved apart, and calls -/

theorem head_steps {H : ECtx → Cfg.Ctx → Cfg.Temps → C.Mem → C.RExpr → Nat → List St → Option AExpr → Nat → Prop}
    (hH : HeadSteps H) {k n s rest r n'} (hE : NodeEnv X G L a m) (hg : GR L a k) (ht : TR Y k)
    (h : H X G ρ m k n (s :: rest) r n') : HeadOK L a X G ρ m k n s rest r n' :=
  hH hE hg ht h

/-- A call is no instruction step: its head has none to take. -/
theorem head_call {k n dst callee sig vs r n'} :
    HeadOK L a X G ρ m k n (.instr (.call dst callee sig vs)) [] r n' :=
  ⟨fun _ _ _ h => by (cases h with | instr h => cases h), fun h => by cases h.1⟩

end

end VerifiedCC.Proof.Lower
