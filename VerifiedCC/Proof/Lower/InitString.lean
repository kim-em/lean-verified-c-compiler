/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.InitZero

/-!
# The initialisation of an array from a string literal

The start of a string step (`StrH`): C initialises the array in one step
(`C.Step.initString`, the bytes `C.strInitBytes`), and the lowered code
(the stores of the copied units' bytes in pieces, `StrSt`, then the zero
fill of the elements left over, `StrFill`) runs as `ZeroRunS` says (see
there and `MemEq`).

* bytes: for the round trip of `C.natOfBytes bs` see
  `bytesOfInt_natOfBytes`; for a piece's constant's chunk and encoding
  see `piece_encode` (its store, `zgood_strSt`); for `C.strInitBytes`
  and `strData` see `strInitBytes_split`;
* runs without C: the pieces (`zgood_strSt`), then the zero fill
  (`zgood_zero_u`);
* `strH`, and `zeroH` with it.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep
variable {bf : Bool}

/-! ### Bytes -/

theorem natOfBytes_byte : ∀ (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length),
    C.natOfBytes bs / 2 ^ (8 * i) % 256 = (bs[i]'hi).toNat
  | [], i, hi => by simp at hi
  | b :: bs, 0, _ => by
    simp only [C.natOfBytes, Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]
    have := b.isLt; have e : 2 ^ 8 = 256 := rfl; rw [e] at this; omega
  | b :: bs, i + 1, hi => by
    simp only [C.natOfBytes, List.getElem_cons_succ]
    rw [← natOfBytes_byte bs i (by simp at hi; omega)]
    have := b.isLt; have e : 2 ^ 8 = 256 := rfl; rw [e] at this
    rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    congr 2
    rw [show (2:Nat) ^ 8 = 256 from rfl]; omega

theorem bytesOfInt_natOfBytes (bs : List (BitVec 8)) : C.bytesOfInt bs.length (C.natOfBytes bs : Int) = bs := by
  apply List.ext_getElem (by simp [C.bytesOfInt])
  intro i h1 h2
  simp only [C.bytesOfInt, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat]
  have hlt := natOfBytes_lt bs
  have : (BitVec.ofInt (8 * bs.length) (C.natOfBytes bs : Int)).toNat = C.natOfBytes bs := by
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [this, Nat.shiftRight_eq_div_pow, natOfBytes_byte bs i h2]

theorem bytesOfInt_zero (w : Nat) : C.bytesOfInt w 0 = List.replicate w 0 := by
  apply List.ext_getElem (by simp [C.bytesOfInt])
  intro i h1 h2
  simp [C.bytesOfInt]

theorem bytesOfInt_length (w : Nat) (v : Int) : (C.bytesOfInt w v).length = w := by simp [C.bytesOfInt]

theorem strData_length (w : Nat) (units : Array Nat) (count : Nat) :
    (strData w units count).length = count * w := by
  unfold strData
  induction count with
  | zero => simp
  | succ c ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [bytesOfInt_length, Nat.succ_mul]

theorem strInitBytes_split (w : Nat) (units : Array Nat) {count n : Nat} (h : count ≤ n) :
    C.strInitBytes w units count n =
      (strData w units count).map .int ++ List.replicate ((n - count) * w) (.int 0) := by
  unfold C.strInitBytes C.unitBytes strData
  obtain ⟨d, rfl⟩ : ∃ d, n = count + d := ⟨n - count, by omega⟩
  rw [List.range_add, List.map_append, List.flatMap_append, show count + d - count = d by omega]
  congr 1
  · have : ∀ l : List Nat, (∀ j ∈ l, j < count) →
        List.flatMap (fun u : Nat => (C.bytesOfInt w (u : Int)).map VerifiedCC.C.AByte.int)
          (l.map fun j => if j < count then units.getD j 0 else 0) =
        (l.flatMap fun j => C.bytesOfInt w (units.getD j 0 : Nat)).map VerifiedCC.C.AByte.int := by
      intro l hl
      induction l with
      | nil => rfl
      | cons j l ih =>
        simp only [List.map_cons, List.flatMap_cons, List.map_append]
        rw [ih (fun j' h => hl j' (List.mem_cons_of_mem _ h)), ite_eq_left (hl j (List.mem_cons_self ..))]
    exact this _ (fun j h => List.mem_range.1 h)
  · clear h
    induction d with
    | zero => simp
    | succ d ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.flatMap_append, ih, Nat.succ_mul,
        ← List.replicate_append_replicate]
      congr 1
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        show ¬ count + d < count by omega, ite_false]
      rw [show ((0 : Nat) : Int) = 0 from rfl, bytesOfInt_zero, List.map_replicate]


theorem pieceLen_le {n : Nat} (h : 0 < n) : pieceLen n ≤ n := by
  unfold pieceLen; split <;> (try split) <;> (try split) <;> omega

/-- **A piece's constant** of the bytes `p`: its chunk, and its encoding
as `p` (for its store see `zgood_strSt`). -/
theorem piece_encode {p : List (BitVec 8)} {w : Bits} (hw : bitsOf (8 * p.length) = some w) :
    Cfg.chunkOf (.int w false) = .int p.length false ∧
      C.Mem.encode (.int p.length false)
        (.int (constVal false (BitVec.ofInt w.n ((C.natOfBytes p : Nat) : Int)))) = some (p.map .int) := by
  have hn : w.n = 8 * p.length ∧ w.bytes = p.length := by
    unfold bitsOf at hw
    split at hw <;> cases hw <;> rename_i h <;> exact ⟨by simp [Bits.n]; omega, by simp [Bits.bytes, Bits.n]; omega⟩
  refine ⟨by simp [Cfg.chunkOf, hn.2], ?_⟩
  have hlt := natOfBytes_lt p
  have : (BitVec.ofInt w.n ((C.natOfBytes p : Nat) : Int)).toNat = C.natOfBytes p := by
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, hn.1, Nat.mod_eq_of_lt hlt]
  simp only [C.Mem.encode, constVal, Bool.false_eq_true, ↓reduceIte, this, bytesOfInt_natOfBytes]

/-! ### Runs of the lowered stores without C -/

section
variable {G : Cfg.Ctx} {tgt : List St × Lc.Cont} {mC : C.Mem}

/-- **The stores of the pieces** of `bs` from offset `off`: for the
stores see `StrSt`, for their run `ZGood`. -/
theorem zgood_strSt {F : Nat} {s : SlotId} {b : C.BlockId} (hs : G.slot s = some b) :
    ∀ {off bs n cs n'}, StrSt s off bs n cs n' →
    ∀ {L : List St} {B : Lc.Cont} {mC₀ : C.Mem} {blk : C.Block},
      mC₀.blocks b = some blk → blk.alive = true → blk.isObject = true → blk.size ≤ C.Mem.addrBound →
      off + bs.length ≤ blk.size → (∀ j k, ¬ blk.VolatileAt j k) →
      (∀ ρ' mL', MemEq (mC₀.update b (C.Mem.setBytes blk off (bs.map .int))) mL' → ZGood G tgt mC F (L, B) ρ' mL') →
      ∀ ρ mL, MemEq mC₀ mL → ZGood G tgt mC F (cs ++ L, B) ρ mL := by
  intro off bs n cs n' h
  induction h with
  | nil =>
    intro L B mC₀ blk hb _ _ _ _ _ hrest ρ mL hm
    apply hrest
    simpa [setBytes_nil, update_same hb] using hm
  | @cons off bs n w co a n₁ cs n₂ hbne hw ho hst ih =>
    intro L B mC₀ blk hb hal hob hsz hle hvb hrest ρ mL hm
    have hbL : mL.blocks b = some blk := by rw [← hm.blocks]; exact hb
    have hpos : 0 < bs.length := by cases bs with | nil => exact absurd rfl hbne | cons => simp
    have hk := pieceLen_le hpos
    have hpl : (bs.take (pieceLen bs.length)).length = pieceLen bs.length := by simp; omega
    obtain ⟨hch, henc⟩ := piece_encode (p := bs.take (pieceLen bs.length)) (by rw [hpl]; exact hw)
    rw [hpl] at hch henc
    -- the memory after the piece
    have hb₁ : (mC₀.update b (C.Mem.setBytes blk off ((bs.take (pieceLen bs.length)).map .int))).blocks b =
        some (C.Mem.setBytes blk off ((bs.take (pieceLen bs.length)).map .int)) := update_self _ _ _
    have hmem : ∀ x, ((mC₀.update b (C.Mem.setBytes blk off ((bs.take (pieceLen bs.length)).map .int))).update b
        (C.Mem.setBytes (C.Mem.setBytes blk off ((bs.take (pieceLen bs.length)).map .int)) (off + pieceLen bs.length)
          ((bs.drop (pieceLen bs.length)).map .int))) = x ↔ mC₀.update b (C.Mem.setBytes blk off (bs.map .int)) = x := by
      intro x
      rw [update_update]
      have := setBytes_append blk off ((bs.take (pieceLen bs.length)).map .int) ((bs.drop (pieceLen bs.length)).map .int)
      rw [List.length_map, hpl] at this
      rw [this, ← List.map_append, List.take_append_drop]
    have hrest' : ∀ ρ' mL', MemEq ((mC₀.update b (C.Mem.setBytes blk off ((bs.take (pieceLen bs.length)).map .int))).update b
        (C.Mem.setBytes (C.Mem.setBytes blk off ((bs.take (pieceLen bs.length)).map .int)) (off + pieceLen bs.length)
          ((bs.drop (pieceLen bs.length)).map .int))) mL' → ZGood G tgt mC F (L, B) ρ' mL' := by
      intro ρ' mL' h'
      rw [(hmem _).2 rfl] at h'
      exact hrest ρ' mL' h'
    have hcont := ih (L := L) (B := B) hb₁ (by simpa using hal) (by simpa using hob) (by simpa using hsz)
      (by simp; omega) hvb hrest'
    -- the store, from temporaries in which the address has its value
    have hstore : ∀ ρ₂, a.eval G ρ₂ = some (.ptr (.blk b off .whole)) →
        ZGood G tgt mC F (.instr (.init a (constOf w false (C.natOfBytes (bs.take (pieceLen bs.length)) : Nat)) 1) ::
          (cs ++ L), B) ρ₂ mL := by
      intro ρ₂ hbase
      have hI : mL.Initialise (Cfg.chunkOf (.int w false)) 1 (.blk b off .whole)
          (.int (constVal false (BitVec.ofInt w.n ((C.natOfBytes (bs.take (pieceLen bs.length)) : Nat) : Int)))) b off
          (mL.update b (C.Mem.setBytes blk off ((bs.take (pieceLen bs.length)).map .int))) := by
        rw [hch]
        exact C.Mem.Initialise.mk (.blk hbL hal hob (by simp [C.Chunk.size]; omega) (fun _ _ => Nat.mod_one _)) hbL henc
      have hv : (constOf w false (C.natOfBytes (bs.take (pieceLen bs.length)) : Nat)).eval G ρ₂ =
          some (.int (constVal false (BitVec.ofInt w.n ((C.natOfBytes (bs.take (pieceLen bs.length)) : Nat) : Int)))) := rfl
      refine zgood_instr rfl ⟨_, _, .init hbase hv hI hs (.of_block hbL hvb)⟩ fun ρ₃ mL₃ hst => ?_
      cases hst with
      | init ha' hv' hI' _ _ =>
      rw [hbase] at ha'; cases ha'
      rw [hv] at hv'; cases hv'
      obtain ⟨-, -, rfl⟩ := initialise_det hI hI'
      exact hcont ρ₂ _ (memEq_update hm _ _)
    rw [List.append_assoc, List.append_assoc]
    cases ho with
    | zero => exact hstore ρ (by simp [Expr.eval, hs])
    | @pos _ _ hoff =>
      have hsm : off < 2 ^ 63 := by have : C.Mem.addrBound = 2 ^ 47 := rfl; omega
      have hslot : (Expr.slot s).eval G ρ = some (.ptr (.blk b 0 .whole)) := by simp [Expr.eval, hs]
      have hpa : mL.PtrAdd (mL.norm (.blk b 0 .whole)) ((off : Int) * 1) (.blk b off .whole) := by
        have := C.Mem.PtrAdd.blk (m := mL) (b := b) (off := 0) (s := .whole) (k := (off : Int) * 1) hbL hal hob (by omega) (by omega) (by omega)
        rwa [show ((0 : Nat) + (off : Int) * 1).toNat = off by omega] at this
      refine zgood_instr rfl ⟨_, _, .ptrAdd hslot (eval_constOf_off hsm) (fun _ h => by cases h) hpa⟩ fun ρ' mL' hst => ?_
      cases hst with
      | ptrAdd hs' hk' _ hpa' =>
      rw [hslot] at hs'; cases hs'
      rw [eval_constOf_off hsm] at hk'; cases hk'
      cases ptrAdd_det hpa hpa'
      rw [commitAdd_blk]
      exact hstore _ eval_temp_set

end

/-! ### The start of a string step -/

variable {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {fl : Bool}

/-- **The array a string initialiser initialises has no volatile bit**:
the typing refuses a string initialiser of an array with a volatile
part (`Slice.strArrOk`), and every subobject of an automatic volatile
object has one (`AutoVolTy.subobject_hasVolatile`), so the object is not
one. -/
theorem InvAt.stringNoVol {am mem : Bool} {vo : Bool} (hV : ObjsVolOK ps) {b ty path units count rest k a stk m}
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.stmt .null (.initRest b ty (.string path units count :: rest) k) a stk m) bf) :
    LocalNoVol m b := by
  obtain ⟨-, -, P₀, B₀, -, -, hk⟩ := hinv.sinv
  replace hk := hk.resolve_right (by rintro ⟨h, -⟩; cases h)
  obtain ⟨hsteps, ⟨x, lv, -, hbx, hlv, hty⟩, -⟩ := hk
  obtain ⟨h₁, -⟩ := hsteps _ (List.mem_cons_self ..)
  refine hinv.stmtNoVol hV hbx hlv fun hA => ?_
  rw [hty] at hA
  simp only [Frontend.Typed.initStep, Bool.not_false, Bool.true_or, Bool.true_and] at h₁
  split at h₁
  · rename_i hsub
    have hv := hA.subobject_hasVolatile hsub
    simp only [Bool.and_eq_true, Frontend.Slice.strArrOk] at h₁
    obtain ⟨-, h₂⟩ := h₁
    split at h₂
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h₂
      rw [hv] at h₂; simp at h₂
    · cases h₂
  · cases h₁

/-- **`StrH`**: C's step of the string step (`C.Step.initString`, from the
facts of `Typed.initStep`), and the lowered stores and zero fill (see
`StrH`). -/
theorem strH {am : Bool} {vo : Bool} (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) : StrHAt ⟨fl, vo, false, am, false⟩ bf ps us E := by
  intro log a' X P s b ty path units count rest k a stk m m' off sty kk N n cs n₁ cf n₂ hA hX hb hinv hm hsub hka hst hf
  have hTX : X.E.T = (srcL ps).target := (target_eq hS hX).symm
  have hCX : X.E.P.composites = (srcL ps).comps a.unit := (comps_eq hA hX).symm
  have hEX : X.E.P.enums = (srcL ps).enums a.unit := (enums_eq hA hX).symm
  have hsub' : C.subobject (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) ty path.toList = some (off, sty) := by
    rw [← hTX, ← hCX, ← hEX]; exact hsub
  obtain ⟨hmo, hact, P₀, B₀, hP₀, -, hk⟩ := hinv.sinv
  replace hk := hk.resolve_right (by rintro ⟨h, -⟩; cases h)
  obtain ⟨hsteps, ⟨x, lv, hx, hbx, hlv, hty⟩, hk'⟩ := hk
  have hT₀ : (Progress.ctxOf P₀ a).T = (srcL ps).target := by rw [hS.units.target]; rfl
  have hC₀ : (Progress.ctxOf P₀ a).P.composites = (srcL ps).comps a.unit := by
    rw [CStep.comps_of_unit hP₀]; rfl
  have hE₀ : (Progress.ctxOf P₀ a).P.enums = (srcL ps).enums a.unit := by
    rw [CStep.enums_of_unit hP₀]; rfl
  obtain ⟨h₁, -⟩ := hsteps _ (List.mem_cons_self ..)
  obtain ⟨off', sty', ek, qs, al, n', hsub₀, hsty, -, hnv, hva, hc, hn, hfit⟩ := Frontend.Typed.strStep_facts (Progress.vlaFree_typed h₁)
  rw [hT₀, hC₀, hE₀, hsub'] at hsub₀
  cases hsub₀
  rw [hC₀] at hva
  rw [hsty] at hka
  simp only [strArr?, Option.some.injEq, Prod.mk.injEq] at hka
  have e1 : kk = ek := hka.1.symm
  have e2 : N = n' := hka.2.symm
  subst e1 e2
  obtain ⟨lv', blk, hlv', hblk, hsz⟩ := hact.bound x b hbx
  rw [hlv] at hlv'; cases hlv'
  rw [hty] at hsz
  obtain ⟨nn, hnn, hle⟩ := VerifiedCC.Proof.Progress.fits_bound hfit (by rw [hT₀, hC₀, hE₀]; exact hsz)
  rw [hsty] at hnn
  simp only [C.objSize, C.scalarSize, Option.map_some, Option.some.injEq] at hnn
  rw [hT₀] at hnn
  obtain ⟨b', hb'm, hb'⟩ := VerifiedCC.Proof.Progress.GoodKAt.bound hk' x hx
  rw [hbx] at hb'; cases hb'
  obtain ⟨blk', hblk', hal, -⟩ := hmo.2.1.2 b (List.mem_append_left _ hb'm)
  rw [hblk] at hblk'; cases hblk'
  have hob := hinv.objs b (List.mem_append_left _ hb'm) blk hblk
  have hw : C.unitSize X.E.T kk = C.unitSize (srcL ps).target kk := by rw [hTX]
  have hle' : off + N * C.unitSize (srcL ps).target kk ≤ blk.size := by
    rw [← hnn] at hle; simpa [C.unitSize] using hle
  have hcN : count ≤ N := by omega
  refine ⟨_, .initString (q := .mk (.int kk) qs al) hsub' hsty rfl hnv hva hc hn hblk hal hle',
    fun code B S K hcf => ?_⟩
  rw [strInitBytes_split _ _ hcN]
  rw [hw] at hst hf
  generalize hwd : C.unitSize (srcL ps).target kk = w at *
  have hdl := strData_length w units count
  have hbs : blk.size ≤ C.Mem.addrBound := block_size_le hmo.1 hblk
  -- the zero fill, from the memory with the units' bytes written
  have hb₁ : (m.update b (C.Mem.setBytes blk off ((strData w units count).map .int))).blocks b =
      some (C.Mem.setBytes blk off ((strData w units count).map .int)) := update_self _ _ _
  have hfin : (m.update b (C.Mem.setBytes blk off ((strData w units count).map .int))).update b
      (C.Mem.setBytes (C.Mem.setBytes blk off ((strData w units count).map .int)) (off + count * w)
        (List.replicate ((N - count) * w) (.int 0))) =
      m.update b (C.Mem.setBytes blk off ((strData w units count).map .int ++
        List.replicate ((N - count) * w) (.int 0))) := by
    rw [update_update]
    have := setBytes_append blk off ((strData w units count).map .int) (List.replicate ((N - count) * w) (.int 0))
    rw [List.length_map, hdl] at this
    rw [this]
  obtain ⟨F, hfill⟩ : ∃ F, ∀ ρ mL, MemEq (m.update b (C.Mem.setBytes blk off ((strData w units count).map .int))) mL →
      ZGood (a'.ctx us) (code, B) (m.update b (C.Mem.setBytes blk off ((strData w units count).map .int ++
        List.replicate ((N - count) * w) (.int 0)))) F (cf ++ code, B) ρ mL := by
    cases hf with
    | none hlt =>
      have e : N - count = 0 := by omega
      refine ⟨0, fun ρ mL hm₁ S' K' hc' => .done hc' ?_ (by omega)⟩
      rw [e, Nat.zero_mul, List.replicate_zero, List.append_nil]; exact hm₁
    | some hlt ho hz =>
      obtain ⟨F, hF⟩ := zgood_zero_u (G := a'.ctx us) (L := code) (B := B) ho hz hb hb₁ (by simpa using hal)
        (by simpa using hob) (by simpa using hbs) (by simp; rw [Nat.sub_mul]; have := Nat.mul_le_mul_right w hcN; omega)
        (have h := hinv.stringNoVol hS.novol _ hblk; h)
      refine ⟨F, fun ρ mL hm₁ => ?_⟩
      have := hF ρ mL hm₁
      rw [hfin] at this
      simpa [List.append_assoc] using this
  have hrun := zgood_strSt (tgt := (code, B)) (F := F) hb hst (L := cf ++ code) (B := B) hblk hal hob hbs
    (by rw [hdl]; have := Nat.mul_le_mul_right w hcN; omega) (hinv.stringNoVol hS.novol _ hblk) hfill a'.temps m' hm
  rw [← List.append_assoc] at hrun
  exact ⟨_, hrun S K hcf⟩

/-- **The start of a zero initialisation** (`ZeroH`): the object's block
is a block of a scope, so an object (`InvAt.objs`); with the string steps
(`strH`). -/
theorem zeroH {am : Bool} {vo : Bool} (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) : ZeroHAt ⟨fl, vo, false, am, false⟩ bf ps us E :=
  ⟨zeroH_of_obj hS fun hinv b hb blk h => hinv.objs b (List.mem_append_left _ hb) blk h, zeroAggH hS, zeroRunH hS,
    strH hS⟩

/-- **The statements' steps**, from `ExprFactsAt fl`, `SettingAt fl` and the step lemmas
of calls; the initialisation premises come from `zeroH`. -/
theorem stmtFacts_stmt_of_call {am : Bool} (F : ExprFactsAt fl am bf)
    (hcall : ∀ {vo : Bool} {ps us} [Profiles ps], SettingAt ⟨fl, vo, false, am, false⟩ ps us bf → ∀ {E}, CallHAt ⟨fl, vo, false, am, false⟩ bf (F.EM ps us) ps us E) :
    ∀ {vo : Bool} {ps us} [Profiles ps], SettingAt ⟨fl, vo, false, am, false⟩ ps us bf →
      ∀ {E log i S K a' stk' m' s k a stk m l t'},
      MSAt (F.EM ps us) ps us fl i (.stmt S K a' stk' m') (.stmt s k a stk m) → InvAt ⟨fl, vo, false, am, false⟩ ps (.stmt s k a stk m) bf →
      (bf = true → BfSafeFrom (srcL ps) E (.stmt s k a stk m, log)) →
      LcRes (.stmt S K a' stk' m') →
      Lc.Step us E log (.stmt S K a' stk' m') l t' → ReachAt fl (F.EM ps us) ps us E i (.stmt s k a stk m, log) l t' :=
  stmtFacts_stmt F hcall fun hS => zeroH hS


end VerifiedCC.Proof.Lower
