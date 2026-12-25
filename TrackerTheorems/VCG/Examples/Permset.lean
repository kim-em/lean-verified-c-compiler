import TrackerTheorems.VCG.PermsetRules
import TrackerTheorems.VCG.PermsetFacts
import TrackerTheorems.VCG.FirstBitFacts
import TrackerTheorems.VCG.ReachMember
import TrackerTheorems.NautyCanonIO.Program
import TrackerTheorems.VCG.Examples.PermsetModel
namespace VerifiedCC.Logic.VCG.Examples
open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.NautyCanonIO TrackerTheorems.Run
def psDecl : FunctionDecl := (nautil.functions.toList.find? (·.symbol == "permset")).get!
def psBody : FunctionBody := psDecl.body.get!
c_body psB := psBody.body
abbrev psAct (u : Nat) (b : BlockId) : Act :=
  bindFrom (Act.start u psDecl psBody) ["set1", "set2", "m", "perm"] b
structure PsArgs (L : Linked) (u : Nat) (K : BlockId → Prop) (m : Mem) (n mw : Nat) (ws ps : List Nat)
    (b1 b2 bp bl bb : BlockId) : Prop where
  target : L.target = .x86_64_linux
  unit : L.units[u]? = some nautil
  lb : L.resolve u "leftbit" = some bl
  bt : L.resolve u "bit" = some bb
  lbA : IntsAt m bl 0 4 true 256 (fun j => (lbN j : Int))
  lbAl : ∀ blk, m.blocks bl = some blk → 4 ∣ blk.align
  btA : IntsAt m bb 0 8 false 64 (fun j => (bitN j : Int))
  btAl : ∀ blk, m.blocks bb = some blk → 8 ∣ blk.align
  lb2 : bl ≠ b2
  bt2 : bb ≠ b2
  mw1 : 1 ≤ mw
  mwlt : 64 * mw < 2 ^ 31
  n_le : n ≤ 64 * mw
  set1 : CellsAt m b1 0 8 false (ws.map Int.ofNat)
  set1len : ws.length = mw
  set1lt : ∀ v, sMem ws v = true → v < n
  set1w : ∀ x ∈ ws, x < 2 ^ 64
  perm : CellsAt m bp 0 4 true (ps.map Int.ofNat)
  permlen : ps.length = n
  permlt : ∀ i (h : i < ps.length), ps[i] < n
  live2 : LiveAt m b2 (8 * mw) 8
  wr2 : Writable m b2 (8 * mw)
  ne1 : b2 ≠ b1
  nep : b2 ≠ bp
  notK : ¬ K b2
  ok : MemOK m
  protect : ∀ b, K b → b < m.next
theorem cells_in {L : Linked} {m m₀ M : Mem} {A : Act} {S : List Scope} {b b2 : BlockId} {off w : Nat} {sg : Bool}
    {cs : List Int} (hF : Fr L m₀ A S M) (hc : ChangesOnly m m₀ [b2]) (h : CellsAt m b off w sg cs) (hok : MInv m)
    (hn : b ≠ b2) : IntsAt M b off w sg cs.length (fun i => cs.getD i 0) := by
  have hb := h.1.lt_next hok
  have h1 := hc.next_le
  have h2 := hF.base.chain.next_le
  exact ((h.changesOnly hc hb (by simpa using hn)).chain hF.base.chain (Nat.lt_of_lt_of_le hb h1)).intsAt
    (Nat.lt_of_lt_of_le hb (Nat.le_trans h1 h2))

theorem ints_in {L : Linked} {m m₀ M : Mem} {A : Act} {S : List Scope} {b b2 : BlockId} {off w : Nat} {sg : Bool}
    {len : Nat} {f : Nat → Int} (hF : Fr L m₀ A S M) (hc : ChangesOnly m m₀ [b2]) (h : IntsAt m b off w sg len f)
    (hn : b ≠ b2) : IntsAt M b off w sg len f := by
  have h1 := hc.next_le
  have h2 := hF.base.chain.next_le
  exact h.of_blocks (Nat.le_trans h1 h2) ((hF.base.chain.blocks_lt (Nat.lt_of_lt_of_le h.lt h1)).trans
    (hc.blocks h.lt (by simpa using hn)))

theorem al_in {L : Linked} {m m₀ M : Mem} {A : Act} {S : List Scope} {b b2 : BlockId} {a : Nat} {len : Nat} {f : Nat → Int}
    {sg : Bool} (hF : Fr L m₀ A S M) (hc : ChangesOnly m m₀ [b2]) (h : IntsAt m b 0 a sg len f) (hal : ∀ blk, m.blocks b = some blk → a ∣ blk.align)
    (hn : b ≠ b2) : ∀ blk, M.blocks b = some blk → a ∣ blk.align := by
  have h1 := hc.next_le
  intro blk hb
  rw [(hF.base.chain.blocks_lt (Nat.lt_of_lt_of_le h.lt h1)).trans (hc.blocks h.lt (by simpa using hn))] at hb
  exact hal blk hb

theorem getD_map_ofNat (ws : List Nat) (i : Nat) : (ws.map Int.ofNat).getD i 0 = ((ws.getD i 0 : Nat) : Int) := by
  simp [List.getD_eq_getElem?_getD]; cases ws[i]? <;> rfl

section
variable {L : Linked} {u : Nat} {K : BlockId → Prop} {m m₀ M : Mem} {A : Act} {S : List Scope} {n mw : Nat}
  {ws ps : List Nat} {b1 b2 bp bl bb : BlockId}

theorem ps_lb (hF : Fr L m₀ A S M) (hc : ChangesOnly m m₀ [b2]) (hA : PsArgs L u K m n mw ws ps b1 b2 bp bl bb) :
    IntsAt M bl 0 4 true 256 (fun j => (lbN j : Int)) := ints_in hF hc hA.lbA hA.lb2
theorem ps_lbA (hF : Fr L m₀ A S M) (hc : ChangesOnly m m₀ [b2]) (hA : PsArgs L u K m n mw ws ps b1 b2 bp bl bb) :
    ∀ blk, M.blocks bl = some blk → 4 ∣ blk.align := al_in hF hc hA.lbA hA.lbAl hA.lb2
theorem ps_bt (hF : Fr L m₀ A S M) (hc : ChangesOnly m m₀ [b2]) (hA : PsArgs L u K m n mw ws ps b1 b2 bp bl bb) :
    IntsAt M bb 0 8 false 64 (fun j => (bitN j : Int)) := ints_in hF hc hA.btA hA.bt2
theorem ps_btA (hF : Fr L m₀ A S M) (hc : ChangesOnly m m₀ [b2]) (hA : PsArgs L u K m n mw ws ps b1 b2 bp bl bb) :
    ∀ blk, M.blocks bb = some blk → 8 ∣ blk.align := al_in hF hc hA.btA hA.btAl hA.bt2
theorem ps_perm (hF : Fr L m₀ A S M) (hc : ChangesOnly m m₀ [b2]) (hA : PsArgs L u K m n mw ws ps b1 b2 bp bl bb) :
    IntsAt M bp 0 4 true n (fun i => ((ps.getD i 0 : Nat) : Int)) := by
  have h := cells_in hF hc hA.perm hA.ok.minv hA.nep.symm
  simp only [List.length_map, hA.permlen, getD_map_ofNat] at h; exact h
theorem ps_set1 (hF : Fr L m₀ A S M) (hc : ChangesOnly m m₀ [b2]) (hA : PsArgs L u K m n mw ws ps b1 b2 bp bl bb) :
    IntsAt M b1 0 8 false mw (fun i => ((ws.getD i 0 : Nat) : Int)) := by
  have h := cells_in hF hc hA.set1 hA.ok.minv hA.ne1.symm
  simp only [List.length_map, hA.set1len, getD_map_ofNat] at h; exact h
end

/-- `c_side` finds the tables, `perm` and `set1` in the frame's memory. -/
macro_rules | `(tactic| c_side_ext) => `(tactic| first
  | exact ps_lb ‹_› ‹_› ‹PsArgs _ _ _ _ _ _ _ _ _ _ _ _ _›
  | exact ps_lbA ‹_› ‹_› ‹PsArgs _ _ _ _ _ _ _ _ _ _ _ _ _›
  | exact ps_bt ‹_› ‹_› ‹PsArgs _ _ _ _ _ _ _ _ _ _ _ _ _›
  | exact ps_btA ‹_› ‹_› ‹PsArgs _ _ _ _ _ _ _ _ _ _ _ _ _›
  | exact ps_perm ‹_› ‹_› ‹PsArgs _ _ _ _ _ _ _ _ _ _ _ _ _›
  | exact ps_set1 ‹_› ‹_› ‹PsArgs _ _ _ _ _ _ _ _ _ _ _ _ _›)

/-- The extent of `bit`'s decay. -/
theorem decay_bit {L : Linked} {a : Act} {m : Mem} (hT : L.target = .x86_64_linux) (l : SrcPos) :
    decayExtent L a m (.mk (.var (.global "bit" none)) psB.ty10 .lvalue l) = (0, 8) := by
  rw [decayExtent_arrayVar rfl]
  have e := arrayExtent_int (T := L.target) (P := L.prog a.unit) (k := .ulong) (q := { const := true })
    (an := some "setword") (n := 64) (sz := 8) (al := 8) (by rw [hT]; rfl) (by rw [hT]; rfl)
  simp only [QualType.ty, QualType.quals] at e ⊢
  rw [e]; rfl

macro_rules | `(tactic| c_side_pre) => `(tactic| rw [decay_bit ‹_›])

abbrev psS (Mn mn : Nat) (b1 b2 bp : BlockId) (mw : Nat) (vs vpos vb vw : SV) : List Scope :=
  [{ c := Mn, k := 4, σ := [{ x := "setw", b := Mn, lay := Lay.int 8 false 8, v := vs },
      { x := "pos", b := Mn + 1, lay := Lay.int 4 true 4, v := vpos },
      { x := "b", b := Mn + 2, lay := Lay.int 4 true 4, v := vb },
      { x := "w", b := Mn + 3, lay := Lay.int 4 true 4, v := vw }] },
    { c := mn, k := 4, σ := [{ x := "set1", b := mn, lay := Lay.ptr, v := SV.ptr (Ptr.blk b1 0 PtrSub.whole) },
      { x := "set2", b := mn + 1, lay := Lay.ptr, v := SV.ptr (Ptr.blk b2 0 PtrSub.whole) },
      { x := "m", b := mn + 2, lay := Lay.int 4 true 4, v := SV.int ↑mw },
      { x := "perm", b := mn + 3, lay := Lay.ptr, v := SV.ptr (Ptr.blk bp 0 PtrSub.whole) }] }]

theorem wrapU8_nat {x : Nat} (h : x < 2 ^ 64) : wrapInt false 8 (x : Int) = x := by
  simp [wrapInt]; omega

theorem convU64_nat {T : Target} (hT : T = .x86_64_linux) {x : Nat} (h : x < 2 ^ 64) :
    convInt T .ulong (x : Int) = x := by
  subst hT
  have e : (Target.x86_64_linux.intLayout IntKind.ulong).size = 8 := rfl
  simp [convInt, Target.isSigned, Target.intWidth, wrapU, e]; omega

set_option maxHeartbeats 4000000 in
/-- **`permset` on one word** (`m == 1`, the first branch): run from its
entry, the body writes into `set2`'s word the model's image of `set1` under
`perm`, and changes no block before the frame but `set2`'s. -/
theorem permset_one {L : Linked} {E : EnvSpec} {u : Nat}
    {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : IKeep I K) {log : List Event} {stk : List Frame}
    {m : Mem} {b1 b2 bp bl bb : BlockId} {n mw : Nat} {ws ps : List Nat}
    (hA : PsArgs L u K m n mw ws ps b1 b2 bp bl bb) (h1 : mw = 1) (hR : AsgCSRule L E)
    (hk : ∀ (a' : Act) M', a'.fn = psDecl → ChangesOnly m M' [b2] →
      CellsAt M' b2 0 8 false ((permsetModel n mw ws ps).map Int.ofNat) → MemOK M' →
      I (.stmt .null .stop a' stk M', log) → Reach (openLTS L E) I W Q (.stmt .null .stop a' stk M', log))
    (hI : I (.stmt psBody.body (.endBlock (List.range' m.next 4) .stop) (psAct u m.next) stk (pushArgs (L.declTy u) m psBody.params.toList
      [.ptr (.blk b1 0 .whole), .ptr (.blk b2 0 .whole), .int mw, .ptr (.blk bp 0 .whole)]), log)) :
    Reach (openLTS L E) I W Q (.stmt psBody.body (.endBlock (List.range' m.next 4) .stop) (psAct u m.next) stk (pushArgs (L.declTy u) m psBody.params.toList
      [.ptr (.blk b1 0 .whole), .ptr (.blk b2 0 .whole), .int mw, .ptr (.blk bp 0 .whole)]), log) := by
  have hT := hA.target
  have hok := hA.ok
  have hK := hA.protect
  have hmw : mw < 2 ^ 31 := by have := hA.mwlt; omega
  have hb2 : b2 < m.next := hA.live2.lt_next hok.minv
  obtain ⟨p, hp⟩ := psB.eq
  rw [hp] at hI ⊢
  c_vcg
  · unfold psB.L162
    have hF₀ := ‹Fr _ _ _ _ _›
    refine reach_vcg_assignLt hIK hF₀ (asgL_int (b := b2) (off := 0) (n := 8) (s := false) (al := 8) (v := 0)
      (locVal_derefV (q := .blk b2 0 .whole) (by c_val)) (by c_side) (by c_side) (by c_side)
      (slotAt_of_live (by decide) (hA.live2.of_blocks (hF₀.base.chain.blocks_lt hb2))
        (hA.wr2.of_blocks (hF₀.base.chain.blocks_lt hb2)) (by have := hA.mw1; omega) (by decide)) (by c_val))
      hb2 ((hA.wr2.of_blocks (hF₀.base.chain.blocks_lt hb2)).shared) hA.notK hK (by assumption) ?_
    intro M' hF' hK' hI'
    clear hF₀
    have hc : ChangesOnly m (setMem m b2 0 (List.map AByte.int (bytesOfInt 8 0))) [b2] :=
      ChangesOnly.of_setMem (by simp) _ _
    c_vcg
    · rw [wrapU8_nat (getD_lt hA.set1w (by decide) 0)] at hF
      have hm1 : mw = 1 := by omega
      subst hm1
      have hS0 : CellsAt (setMem m b2 0 (List.map AByte.int (bytesOfInt 8 0))) b2 0 8 false [0] :=
        CellsAt.cons (cs := []) (o := 0) (by decide) (CellsAt.nil (by simpa using hA.live2)) (by simpa using hA.wr2)
          (by decide) 0
      c_loop (fun (a : Nat × List Nat) A M₁ => A = bindFrom (psAct u m.next) ["setw", "pos", "b", "w"] M.next ∧
        ∃ m₀ vb, Fr L m₀ (bindFrom (psAct u m.next) ["setw", "pos", "b", "w"] M.next)
          (psS M.next m.next b1 b2 bp 1 (.int a.1) .undef vb .undef) M₁ ∧ (∀ b, K b → b < m₀.next) ∧
          ChangesOnly m m₀ [b2] ∧ CellsAt m₀ b2 0 8 false (a.2.map Int.ofNat) ∧ Writable m₀ b2 8 ∧
          a.2.length = 1 ∧ a.1 < 2 ^ 64 ∧
          (∀ k, wBit a.1 k = true → wBit (ws.getD 0 0) k = true) ∧ Img n ws ps (done 0 a.1) a.2)
        (fun a => a.1) (ws.getD 0 0, [0])
      case start =>
        exact ⟨rfl, _, .undef, hF, hK', hc, hS0, (by simpa using hA.wr2.setMem (b' := b2) 0 _), rfl,
          getD_lt hA.set1w (by decide) 0, fun _ h => h,
          img_empty (fun i hs => by rw [done_start 0 i hs]; simp) 1⟩
      case pass =>
        clear hF hK' hc hS0
        rintro ⟨x, cs⟩ A M₁ ⟨rfl, m₀, vb, hF, hK', hc, hC2, hW2, hcl, hx, hsub, himg⟩ hI ih
        have hu := hA.unit
        have hlb := hA.lb
        have hbt := hA.bt
        c_enter
        · unfold psB.L166
          refine hR hIK ‹Fr _ _ _ _ _› (s := ⟨"b", M.next + 2, .int 4 true 4, vb⟩) (v := (fbN x : Int)) (v' := (fbN x : Int)) rfl rfl
            (by c_side) ?hv ?hw ‹∀ b, K b → b < _› (by assumption) ?cont
          case hv =>
            c_val
          case hw => c_val
          case cont =>
            intro M₂ hF₂ hI₂
            have hfb : fbN x < 64 := (fbN_spec ‹¬x = 0› hx).1
            have hfn : fbN x < n := hA.set1lt _ (by
              unfold sMem; rw [show fbN x / 64 = 0 by omega, show fbN x % 64 = fbN x by omega]
              exact hsub _ (fbN_spec ‹¬x = 0› hx).2)
            have hpk : ps.getD (fbN x) 0 < 64 := by
              have := hA.permlt (fbN x) (by rw [hA.permlen]; exact hfn)
              have := hA.n_le
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hA.permlen]; exact hfn)]; simp; omega
            have hx' : x ^^^ bitN (fbN x) < 2 ^ 64 := (xor_fb ‹¬x = 0› hx).2.2
            c_vcg
            simp only [convU64_nat hT hx', wrapU8_nat hx'] at *
            obtain ⟨c0, rfl⟩ : ∃ c0, cs = [c0] := by
              match cs, hcl with | [c0], _ => exact ⟨c0, rfl⟩
            have hc0 : c0 < 2 ^ 64 := himg.1 c0 (by simp)
            unfold psB.L167
            have hF₃ := ‹Fr _ _ _ _ _›
            have hb2' : b2 < m₀.next := Nat.lt_of_lt_of_le hb2 hc.next_le
            have he := hF₃.base.chain.blocks_lt hb2'
            have hC3 := hC2.of_blocks he
            refine reach_vcg_compoundLt (b := b2) (off := 0) (n := 8) (s := false) (al := 8) (x := (c0 : Int))
              (kl := .ulong) hIK hF₃
              ⟨locVal_derefV (q := .blk b2 0 .whole) (by c_val), by c_side, by c_side, rfl, by c_side,
                by simpa using hC3.slotAt (hW2.of_blocks he) (by simp) (by decide) (by decide) (i := 0) (by simp),
                by simpa using hC3.2 0 (by simp), by c_val, ⟨rfl, rfl⟩, .ulong, false, 64, rfl, rfl,
                by rw [convU64_nat hT hc0]; exact ia_or_u hc0 (bitN_lt _)⟩
              hb2' ((hW2.of_blocks he).shared) hA.notK ‹∀ b, K b → b < _› (by assumption) ?cont3
            intro M₄ hF₄ hK₄ hI₄
            c_vcg
            have hor : c0 ||| bitN (ps.getD (fbN x) 0) < 2 ^ 64 := Nat.or_lt_two_pow hc0 (bitN_lt _)
            have e : convInt L.target IntKind.ulong ((c0 ||| bitN ((ps.getD (fbN x) 0 : Nat) : Int).toNat : Nat) : Int)
                = ((c0 ||| bitN (ps.getD (fbN x) 0) : Nat) : Int) := by
              simp only [Int.toNat_natCast]; exact convU64_nat hT hor
            rw [e] at hF₄ hK₄
            refine ih (x ^^^ bitN (fbN x), [c0 ||| bitN (ps.getD (fbN x) 0)]) _ _
              ⟨rfl, _, _, hF₄, hK₄, hc.setMem (by simp) 0 _, ?_, hW2.setMem 0 _, rfl, hx', sub_step ‹¬x = 0› hx hsub, ?_⟩
              (xor_fb ‹¬x = 0› hx).2.1 (by assumption)
            · have h1 := hC2.set (i := 0) (by simp) (((c0 ||| bitN (ps.getD (fbN x) 0) : Nat) : Int))
              rw [wrapU8_nat hor] at h1
              simpa [cpdLBytes] using h1
            · have h2 := img_step (mw := 1) himg hcl ‹¬x = 0› hx hsub (fun v hv => hA.set1lt v hv) (fun i hi => by
                have := hA.permlt i (by rw [hA.permlen]; exact hi)
                have := hA.n_le
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hA.permlen]; exact hi)]; simp; omega)
              rw [Nat.mul_zero, Nat.zero_add, Nat.div_eq_of_lt hpk, Nat.mod_eq_of_lt hpk] at h2
              exact h2
        · obtain ⟨hkp, hok'⟩ := hF.ret (k := .stop) rfl
          have hb2' : b2 < m₀.next := Nat.lt_of_lt_of_le hb2 hc.next_le
          have hcm : cs = permsetModel n 1 ws ps := img_model hcl ⟨himg.1, fun v hv => by
            rw [himg.2 v hv, ‹x = 0›]; exact imgUpTo_congr (fun i hs => by
              rw [done_end]; have := hA.set1lt i hs; have := hA.n_le; simp; omega) v⟩
          subst hcm
          exact hk _ _ rfl (hc.keeps hkp) (hC2.of_blocks (hkp.old b2 hb2')) hok' ‹_›
  exact absurd (by simp [h1]) ‹¬(mw : Int) = 1›
end VerifiedCC.Logic.VCG.Examples
