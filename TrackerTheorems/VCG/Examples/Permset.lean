import TrackerTheorems.VCG.PermsetRules
import TrackerTheorems.VCG.AssignCS
import TrackerTheorems.VCG.PermsetFacts
import TrackerTheorems.VCG.FirstBitFacts
import TrackerTheorems.VCG.ReachMember
import TrackerTheorems.NautyCanonIO.Program
import TrackerTheorems.VCG.Examples.PermsetModel
import TrackerTheorems.VCG.GhostW
namespace VerifiedCC.Logic.VCG.Examples
open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.NautyCanonIO TrackerTheorems.Run
def psDecl : FunctionDecl := (nautil.functions.toList.find? (·.symbol == "permset")).get!
def psBody : FunctionBody := psDecl.body.get!
c_body psB := psBody.body
abbrev psAct (u : Nat) (b : BlockId) : Act :=
  bindFrom (Act.start u psDecl psBody) ["set1", "set2", "m", "perm"] b
structure PsArgs (L : Linked) (u : Nat) (K : BlockId → Prop) (m : Mem) (n mw : Nat) (ws ps : List Nat)
    (b1 b2 bp bl bb : BlockId) (o1 o2 : Nat) : Prop where
  target : L.target = .x86_64_linux
  unit : L.units[u]? = some nautil
  lb : L.resolve u "leftbit" = some bl
  bt : L.resolve u "bit" = some bb
  lbA : IntsAt m bl 0 4 true 256 (fun j => (lbN j : Int))
  lbAl : ∀ blk, m.blocks bl = some blk → BlkAligned blk 4
  btA : IntsAt m bb 0 8 false 64 (fun j => (bitN j : Int))
  btAl : ∀ blk, m.blocks bb = some blk → BlkAligned blk 8
  lb2 : bl ≠ b2
  bt2 : bb ≠ b2
  mw1 : 1 ≤ mw
  mwlt : 64 * mw < 2 ^ 31
  n_le : n ≤ 64 * mw
  set1 : CellsAt m b1 o1 8 false (ws.map Int.ofNat)
  set1len : ws.length = mw
  set1lt : ∀ v, sMem ws v = true → v < n
  set1w : ∀ x ∈ ws, x < 2 ^ 64
  perm : CellsAt m bp 0 4 true (ps.map Int.ofNat)
  permlen : ps.length = n
  permlt : ∀ i (h : i < ps.length), ps[i] < n
  live2 : LiveAt m b2 (o2 + 8 * mw) 8
  al2 : 8 ∣ o2
  wr2 : Writable m b2 (o2 + 8 * mw)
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
    {sg : Bool} (hF : Fr L m₀ A S M) (hc : ChangesOnly m m₀ [b2]) (h : IntsAt m b 0 a sg len f) (hal : ∀ blk, m.blocks b = some blk → BlkAligned blk a)
    (hn : b ≠ b2) : ∀ blk, M.blocks b = some blk → BlkAligned blk a := by
  have h1 := hc.next_le
  intro blk hb
  rw [(hF.base.chain.blocks_lt (Nat.lt_of_lt_of_le h.lt h1)).trans (hc.blocks h.lt (by simpa using hn))] at hb
  exact hal blk hb

theorem getD_map_ofNat (ws : List Nat) (i : Nat) : (ws.map Int.ofNat).getD i 0 = ((ws.getD i 0 : Nat) : Int) := by
  simp [List.getD_eq_getElem?_getD]; cases ws[i]? <;> rfl

section
variable {L : Linked} {u : Nat} {K : BlockId → Prop} {m m₀ M : Mem} {A : Act} {S : List Scope} {n mw : Nat}
  {ws ps : List Nat} {b1 b2 bp bl bb : BlockId} {o1 o2 : Nat}

theorem ps_lb (hF : Fr L m₀ A S M) (hc : GhostW m b2 o2 (8 * mw) m₀) (hA : PsArgs L u K m n mw ws ps b1 b2 bp bl bb o1 o2) :
    IntsAt M bl 0 4 true 256 (fun j => (lbN j : Int)) := ints_in hF hc.changes hA.lbA hA.lb2
theorem ps_lbA (hF : Fr L m₀ A S M) (hc : GhostW m b2 o2 (8 * mw) m₀) (hA : PsArgs L u K m n mw ws ps b1 b2 bp bl bb o1 o2) :
    ∀ blk, M.blocks bl = some blk → BlkAligned blk 4 := al_in hF hc.changes hA.lbA hA.lbAl hA.lb2
theorem ps_bt (hF : Fr L m₀ A S M) (hc : GhostW m b2 o2 (8 * mw) m₀) (hA : PsArgs L u K m n mw ws ps b1 b2 bp bl bb o1 o2) :
    IntsAt M bb 0 8 false 64 (fun j => (bitN j : Int)) := ints_in hF hc.changes hA.btA hA.bt2
theorem ps_btA (hF : Fr L m₀ A S M) (hc : GhostW m b2 o2 (8 * mw) m₀) (hA : PsArgs L u K m n mw ws ps b1 b2 bp bl bb o1 o2) :
    ∀ blk, M.blocks bb = some blk → BlkAligned blk 8 := al_in hF hc.changes hA.btA hA.btAl hA.bt2
theorem ps_perm (hF : Fr L m₀ A S M) (hc : GhostW m b2 o2 (8 * mw) m₀) (hA : PsArgs L u K m n mw ws ps b1 b2 bp bl bb o1 o2) :
    IntsAt M bp 0 4 true n (fun i => ((ps.getD i 0 : Nat) : Int)) := by
  have h := cells_in hF hc.changes hA.perm hA.ok.minv hA.nep.symm
  simp only [List.length_map, hA.permlen, getD_map_ofNat] at h; exact h
theorem ps_set1 (hF : Fr L m₀ A S M) (hc : GhostW m b2 o2 (8 * mw) m₀) (hA : PsArgs L u K m n mw ws ps b1 b2 bp bl bb o1 o2) :
    IntsAt M b1 o1 8 false mw (fun i => ((ws.getD i 0 : Nat) : Int)) := by
  have h := cells_in hF hc.changes hA.set1 hA.ok.minv hA.ne1.symm
  simp only [List.length_map, hA.set1len, getD_map_ofNat] at h; exact h

/-! The tables, `perm` and `set1` at a ghost memory `m₀` of the frame
(`GhostW`): `c_val` reads an array through the first `IntsAt` fact of its
block at the frame's base memory (`IntsAt.ofFr`). `ps_ghost hc` states
them for the ghost memory of `hc`. -/

theorem gs_lb (hc : GhostW m b2 o2 (8 * mw) m₀) (hA : PsArgs L u K m n mw ws ps b1 b2 bp bl bb o1 o2) :
    IntsAt m₀ bl 0 4 true 256 (fun j => (lbN j : Int)) :=
  hA.lbA.of_blocks hc.next_le (hc.changes.blocks hA.lbA.lt (by simpa using hA.lb2))
theorem gs_bt (hc : GhostW m b2 o2 (8 * mw) m₀) (hA : PsArgs L u K m n mw ws ps b1 b2 bp bl bb o1 o2) :
    IntsAt m₀ bb 0 8 false 64 (fun j => (bitN j : Int)) :=
  hA.btA.of_blocks hc.next_le (hc.changes.blocks hA.btA.lt (by simpa using hA.bt2))
theorem gs_perm (hc : GhostW m b2 o2 (8 * mw) m₀) (hA : PsArgs L u K m n mw ws ps b1 b2 bp bl bb o1 o2) :
    IntsAt m₀ bp 0 4 true n (fun i => ((ps.getD i 0 : Nat) : Int)) := by
  have hb := hA.perm.1.lt_next hA.ok.minv
  have h := (hA.perm.changesOnly hc.changes hb (by simpa using hA.nep.symm)).intsAt (Nat.lt_of_lt_of_le hb hc.next_le)
  simp only [List.length_map, hA.permlen, getD_map_ofNat] at h; exact h
theorem gs_set1 (hc : GhostW m b2 o2 (8 * mw) m₀) (hA : PsArgs L u K m n mw ws ps b1 b2 bp bl bb o1 o2) :
    IntsAt m₀ b1 o1 8 false mw (fun i => ((ws.getD i 0 : Nat) : Int)) := by
  have hb := hA.set1.1.lt_next hA.ok.minv
  have h := (hA.set1.changesOnly hc.changes hb (by simpa using hA.ne1.symm)).intsAt (Nat.lt_of_lt_of_le hb hc.next_le)
  simp only [List.length_map, hA.set1len, getD_map_ofNat] at h; exact h
end

set_option hygiene false in
/-- `ps_ghost hc`: the facts `gs_*` at `hc`'s ghost memory, those of an
earlier ghost memory cleared (`c_val` takes a block's first `IntsAt`). -/
macro "ps_ghost " hc:term : tactic => `(tactic| (
  try clear hgLb hgBt hgPm hgS1
  have hgLb := gs_lb $hc ‹PsArgs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›
  have hgBt := gs_bt $hc ‹PsArgs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›
  have hgPm := gs_perm $hc ‹PsArgs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›
  have hgS1 := gs_set1 $hc ‹PsArgs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›))

/-- `c_side` finds the tables, `perm` and `set1` in the frame's memory. -/
macro_rules | `(tactic| c_side_ext) => `(tactic| first
  | exact ps_lb ‹_› ‹_› ‹PsArgs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›
  | exact ps_lbA ‹_› ‹_› ‹PsArgs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›
  | exact ps_bt ‹_› ‹_› ‹PsArgs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›
  | exact ps_btA ‹_› ‹_› ‹PsArgs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›
  | exact ps_perm ‹_› ‹_› ‹PsArgs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›
  | exact ps_set1 ‹_› ‹_› ‹PsArgs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›)

/-- The extent of `bit`'s decay. -/
theorem decay_bit {L : Linked} {a : Act} {m : Mem} (hT : L.target = .x86_64_linux) (l : SrcPos) :
    decayExtent L a m (.mk (.var (.global "bit" none)) psB.ty10 .lvalue l) = (0, 8) := by
  rw [decayExtent_arrayVar rfl]
  have e := arrayExtent_int (T := L.target) (P := L.prog a.unit) (k := .ulong) (q := { const := true })
    (an := some "setword") (n := 64) (sz := 8) (al := 8) (by rw [hT]; rfl) (by rw [hT]; rfl)
  simp only [QualType.ty, QualType.quals] at e ⊢
  rw [e]; rfl

/-- `FIRSTBITNZ` of a nonzero word is below 64. -/
macro_rules | `(tactic| c_side_ext) => `(tactic| exact (fbN_spec (by assumption) (by assumption)).1)

macro_rules | `(tactic| c_side_pre) => `(tactic| rw [decay_bit ‹_›])

abbrev psS (Mn mn : Nat) (b1 b2 bp : BlockId) (o1 o2 : Nat) (mw : Nat) (vs vpos vb vw : SV) : List Scope :=
  [{ c := Mn, k := 4, σ := [{ x := "setw", b := Mn, lay := Lay.int 8 false 8, v := vs },
      { x := "pos", b := Mn + 1, lay := Lay.int 4 true 4, v := vpos },
      { x := "b", b := Mn + 2, lay := Lay.int 4 true 4, v := vb },
      { x := "w", b := Mn + 3, lay := Lay.int 4 true 4, v := vw }] },
    { c := mn, k := 4, σ := [{ x := "set1", b := mn, lay := Lay.ptr, v := SV.ptr (Ptr.blk b1 o1 PtrSub.whole) },
      { x := "set2", b := mn + 1, lay := Lay.ptr, v := SV.ptr (Ptr.blk b2 o2 PtrSub.whole) },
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
    {m : Mem} {b1 b2 bp bl bb : BlockId} {o1 o2 : Nat} {n mw : Nat} {ws ps : List Nat}
    (hA : PsArgs L u K m n mw ws ps b1 b2 bp bl bb o1 o2) (h1 : mw = 1)
    (hk : ∀ (a' : Act) M', a'.fn = psDecl → a'.unit = u → ChangesOnly m M' [b2] → (∃ cs, KeepsOn m M' [b2] cs) →
      KeptOutside m M' b2 o2 (8 * mw) → CellsAt M' b2 o2 8 false ((permsetModel n mw ws ps).map Int.ofNat) → MemOK M' →
      I (.stmt .null .stop a' stk M', log) → Reach (openLTS L E) I W Q (.stmt .null .stop a' stk M', log))
    (hI : I (.stmt psBody.body (.endBlock (List.range' m.next 4) .stop) (psAct u m.next) stk (pushArgs (L.declTy u) m psBody.params.toList
      [.ptr (.blk b1 o1 .whole), .ptr (.blk b2 o2 .whole), .int mw, .ptr (.blk bp 0 .whole)]), log)) :
    Reach (openLTS L E) I W Q (.stmt psBody.body (.endBlock (List.range' m.next 4) .stop) (psAct u m.next) stk (pushArgs (L.declTy u) m psBody.params.toList
      [.ptr (.blk b1 o1 .whole), .ptr (.blk b2 o2 .whole), .int mw, .ptr (.blk bp 0 .whole)]), log) := by
  have hT : L.target = .x86_64_linux := hA.target
  have hok := hA.ok
  have hK := hA.protect
  have hmw : mw < 2 ^ 31 := by have := hA.mwlt; omega
  have hb2 : b2 < m.next := hA.live2.lt_next hok.minv
  obtain ⟨p, hp⟩ := psB.eq
  rw [hp] at hI ⊢
  ps_ghost (GhostW.refl (m := m) (b := b2) (o := o2) (len := 8 * mw))
  c_vcg
  · unfold psB.L162
    have hF₀ := ‹Fr _ _ _ _ _›
    refine reach_vcg_assignLtS hIK hF₀ (asgL_int (b := b2) (off := o2) (n := 8) (s := false) (al := 8) (v := 0)
      (locVal_derefV (q := .blk b2 o2 .whole) (by c_val)) (by c_side) (by c_side) (by c_side)
      (slotAt_of_live (by decide) (hA.live2.of_blocks (hF₀.base.chain.blocks_lt hb2))
        (hA.wr2.of_blocks (hF₀.base.chain.blocks_lt hb2)) (by have := hA.mw1; omega) hA.al2) (by c_val))
      hb2 StoreOK.ints hA.notK hK (by assumption) ?_
    intro M' hF' hK' hI'
    clear hF₀
    have hc : GhostW m b2 o2 (8 * mw) (setMem m b2 o2 (List.map AByte.int (bytesOfInt 8 0))) :=
      GhostW.refl.setMem (Nat.le_refl _) (by have := hA.mw1; simp [bytesOfInt]; omega)
    c_vcg
    · rw [wrapU8_nat (getD_lt hA.set1w (by decide) 0)] at hF
      have hm1 : mw = 1 := by omega
      subst hm1
      have hS0 : CellsAt (setMem m b2 o2 (List.map AByte.int (bytesOfInt 8 0))) b2 o2 8 false [0] :=
        CellsAt.cons (cs := []) (o := o2) (by decide) (CellsAt.nil (by simpa using hA.live2)) hA.wr2
          hA.al2 0
      c_loop (fun (a : Nat × List Nat) A M₁ => A = bindFrom (psAct u m.next) ["setw", "pos", "b", "w"] M.next ∧
        ∃ m₀ vb, Fr L m₀ (bindFrom (psAct u m.next) ["setw", "pos", "b", "w"] M.next)
          (psS M.next m.next b1 b2 bp o1 o2 1 (.int a.1) .undef vb .undef) M₁ ∧ (∀ b, K b → b < m₀.next) ∧
          GhostW m b2 o2 (8 * 1) m₀ ∧ CellsAt m₀ b2 o2 8 false (a.2.map Int.ofNat) ∧ Writable m₀ b2 (o2 + 8) ∧
          a.2.length = 1 ∧ a.1 < 2 ^ 64 ∧
          (∀ k, wBit a.1 k = true → wBit (ws.getD 0 0) k = true) ∧ Img n ws ps (done 0 a.1) a.2)
        (fun a => a.1) (ws.getD 0 0, [0])
      case start =>
        exact ⟨rfl, _, .undef, hF, hK', hc, hS0, (by simpa using hA.wr2.setMem (b' := b2) o2 _), rfl,
          getD_lt hA.set1w (by decide) 0, fun _ h => h,
          img_empty (fun i hs => by rw [done_start 0 i hs]; simp) 1⟩
      case pass =>
        clear hF hK' hc hS0
        rintro ⟨x, cs⟩ A M₁ ⟨rfl, m₀, vb, hF, hK', hc, hC2, hW2, hcl, hx, hsub, himg⟩ hI ih
        ps_ghost hc
        have hu := hA.unit
        have hlb := hA.lb
        have hbt := hA.bt
        c_enter
        · have hfb : fbN x < 64 := (fbN_spec ‹¬x = 0› hx).1
          have hfn : fbN x < n := hA.set1lt _ (by
            unfold sMem; rw [show fbN x / 64 = 0 by omega, show fbN x % 64 = fbN x by omega]
            exact hsub _ (fbN_spec ‹¬x = 0› hx).2)
          have hpk : ps.getD (fbN x) 0 < 64 := by
            have := hA.permlt (fbN x) (by rw [hA.permlen]; exact hfn)
            have := hA.n_le
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hA.permlen]; exact hfn)]; simp; omega
          have hx' : x ^^^ bitN (fbN x) < 2 ^ 64 := (xor_fb ‹¬x = 0› hx).2.2
          simp only [convU64_nat hT hx', wrapU8_nat hx'] at *
          obtain ⟨c0, rfl⟩ : ∃ c0, cs = [c0] := by
            match cs, hcl with | [c0], _ => exact ⟨c0, rfl⟩
          have hc0 : c0 < 2 ^ 64 := himg.1 c0 (by simp)
          unfold psB.L167
          have hF₃ := ‹Fr _ _ _ _ _›
          have hb2' : b2 < m₀.next := Nat.lt_of_lt_of_le hb2 hc.next_le
          have he := hF₃.base.chain.blocks_lt hb2'
          have hC3 := hC2.of_blocks he
          refine reach_vcg_compoundLt (b := b2) (off := o2) (n := 8) (s := false) (al := 8) (x := (c0 : Int))
            (kl := .ulong) hIK hF₃
            ⟨locVal_derefV (q := .blk b2 o2 .whole) (by c_val), by c_side, by c_side, rfl, by c_side,
              by simpa using hC3.slotAt (hW2.of_blocks he) (by simp) (by decide) hA.al2 (i := 0) (by simp),
              by simpa using hC3.2 0 (by simp), by c_val, ⟨rfl, rfl⟩, .ulong, false, 64, rfl, rfl,
              by rw [convU64_nat hT hc0]; exact ia_or_u hc0 (bitN_lt _)⟩
            hb2' hA.notK ‹∀ b, K b → b < _› (by assumption) ?cont3
          intro M₄ hF₄ hK₄ hI₄
          c_vcg
          have hor : c0 ||| bitN (ps.getD (fbN x) 0) < 2 ^ 64 := Nat.or_lt_two_pow hc0 (bitN_lt _)
          have e : convInt L.target IntKind.ulong ((c0 ||| bitN ((ps.getD (fbN x) 0 : Nat) : Int).toNat : Nat) : Int)
              = ((c0 ||| bitN (ps.getD (fbN x) 0) : Nat) : Int) := by
            simp only [Int.toNat_natCast]; exact convU64_nat hT hor
          rw [e] at hF₄ hK₄
          refine ih (x ^^^ bitN (fbN x), [c0 ||| bitN (ps.getD (fbN x) 0)]) _ _
            ⟨rfl, _, _, hF₄, hK₄, hc.setMem (Nat.le_refl _) (by simp [cpdLBytes, bytesOfInt]), ?_, hW2.setMem _ _, rfl, hx', sub_step ‹¬x = 0› hx hsub, ?_⟩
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
        · obtain ⟨hkp, hok'⟩ := FrB.ret hF (k := .stop) rfl
          replace hkp := hkp.keepsH
          have hb2' : b2 < m₀.next := Nat.lt_of_lt_of_le hb2 hc.next_le
          have hcm : cs = permsetModel n 1 ws ps := img_model hcl ⟨himg.1, fun v hv => by
            rw [himg.2 v hv, ‹x = 0›]; exact imgUpTo_congr (fun i hs => by
              rw [done_end]; have := hA.set1lt i hs; have := hA.n_le; simp; omega) v⟩
          subst hcm
          exact hk _ _ rfl rfl (hc.changes.keeps hkp) (hc.keepsOn_ret hkp) (hc.keptOutside_ret hkp hb2') (hC2.of_blocks (hkp.old b2 hb2')) hok' ‹_›
  exact absurd (by simp [h1]) ‹¬(mw : Int) = 1›

theorem wrapS4_nat {x : Nat} (h : x < 2 ^ 31) : wrapInt true 4 (x : Int) = x := by
  show wrapS 32 (x : Int) = x
  exact wrapS_of_fits (by decide) (by omega) (by simp only [show 32 - 1 = 31 from rfl]; omega)

theorem idx_lt {w x n : Nat} (h : ¬x = 0 → 64 * w + fbN x < n) (h0 : ¬x = 0) : w * 2 ^ Int.toNat 6 + fbN x < n := by
  have := h h0; simp only [show Int.toNat 6 = 6 from rfl]; omega

macro_rules | `(tactic| c_side_ext) => `(tactic| exact idx_lt ‹_› ‹_›)
macro_rules | `(tactic| c_side_ext) => `(tactic| (simp only [show Int.toNat 6 = 6 from rfl]; omega))

set_option maxHeartbeats 4000000 in
/-- **`permset` on one word** (`m == 1`, the first branch): run from its
entry, the body writes into `set2`'s word the model's image of `set1` under
`perm`, and changes no block before the frame but `set2`'s. -/
theorem permset_many {L : Linked} {E : EnvSpec} {u : Nat}
    {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : IKeep I K) {log : List Event} {stk : List Frame}
    {m : Mem} {b1 b2 bp bl bb : BlockId} {o1 o2 : Nat} {n mw : Nat} {ws ps : List Nat}
    (hA : PsArgs L u K m n mw ws ps b1 b2 bp bl bb o1 o2) (h1 : mw ≠ 1)
    (hk : ∀ (a' : Act) M', a'.fn = psDecl → a'.unit = u → ChangesOnly m M' [b2] → (∃ cs, KeepsOn m M' [b2] cs) →
      KeptOutside m M' b2 o2 (8 * mw) → CellsAt M' b2 o2 8 false ((permsetModel n mw ws ps).map Int.ofNat) → MemOK M' →
      I (.stmt .null .stop a' stk M', log) → Reach (openLTS L E) I W Q (.stmt .null .stop a' stk M', log))
    (hI : I (.stmt psBody.body (.endBlock (List.range' m.next 4) .stop) (psAct u m.next) stk (pushArgs (L.declTy u) m psBody.params.toList
      [.ptr (.blk b1 o1 .whole), .ptr (.blk b2 o2 .whole), .int mw, .ptr (.blk bp 0 .whole)]), log)) :
    Reach (openLTS L E) I W Q (.stmt psBody.body (.endBlock (List.range' m.next 4) .stop) (psAct u m.next) stk (pushArgs (L.declTy u) m psBody.params.toList
      [.ptr (.blk b1 o1 .whole), .ptr (.blk b2 o2 .whole), .int mw, .ptr (.blk bp 0 .whole)]), log) := by
  have hT : L.target = .x86_64_linux := hA.target
  have hok := hA.ok
  have hK := hA.protect
  have hmw : mw < 2 ^ 31 := by have := hA.mwlt; omega
  have hb2 : b2 < m.next := hA.live2.lt_next hok.minv
  obtain ⟨p, hp⟩ := psB.eq
  rw [hp] at hI ⊢
  ps_ghost (GhostW.refl (m := m) (b := b2) (o := o2) (len := 8 * mw))
  c_vcg
  · exact absurd (by exact_mod_cast ‹(mw : Int) = 1›) h1
  · c_vcg
    unfold psB.L172
    have hF₀ := ‹Fr _ _ _ _ _›
    have hne1 : mw ≠ 1 := h1
    obtain ⟨blk, hblk, hal, hobj, hsz, -⟩ := hA.live2.of_blocks (hF₀.base.chain.blocks_lt hb2)
    have hlo14 : LayOK L (bindFrom (bindFrom (psAct u m.next) ["setw", "pos", "b", "w"] M.next) ["es_"] M_5.next)
        psB.ty14 .ptr := by c_side
    refine reach_vcg_assignPtr hIK hF₀ rfl rfl hlo14 (q := .blk b2 (o2 + 8 * mw) .whole) ?hv hK (by assumption) ?cont
    case hv =>
      rw [show o2 + 8 * mw = (((o2 : Nat) : Int) + (mw : Int) * ((8 : Nat) : Int)).toNat by omega]
      exact ptrVal_ptrAdd (ptv_cast (by c_val) (by rfl)) (by c_val) hblk hal hobj (by omega) (by omega) (by omega)
    case cont =>
      intro M' hF' hI'
      c_vcg
      c_loop (fun (e : Nat) A₁ M₁ => A₁ = bindFrom (bindFrom (psAct u m.next) ["setw", "pos", "b", "w"] M.next) ["es_"] M_5.next ∧
          ∃ m₀, Fr L m₀ A₁ (⟨M_5.next, 1, [⟨"es_", M_5.next, .ptr, .ptr (.blk b2 (o2 + 8 * e) .whole)⟩]⟩ ::
            psS M.next m.next b1 b2 bp o1 o2 mw .undef .undef .undef .undef) M₁ ∧ (∀ b, K b → b < m₀.next) ∧
            GhostW m b2 o2 (8 * mw) m₀ ∧ CellsAt m₀ b2 (o2 + 8 * e) 8 false (List.replicate (mw - e) 0) ∧
            Writable m₀ b2 (o2 + 8 * mw) ∧ e ≤ mw) (fun e => e) mw
      case start =>
        exact ⟨rfl, m, hF', hK, GhostW.refl, by simpa using CellsAt.nil hA.live2, hA.wr2, Nat.le_refl _⟩
      case pass =>
        rintro e A₁ M₁ ⟨rfl, m₀, hF₁, hK₁, hc, hC, hW, hle⟩ hI ih
        have hb2' : b2 < m₀.next := Nat.lt_of_lt_of_le hb2 hc.next_le
        have he₁ := hF₁.base.chain.blocks_lt hb2'
        have hL₀ : LiveAt m₀ b2 (o2 + 8 * mw) 8 := by
          have := hC.1; simp only [List.length_replicate] at this
          rwa [show o2 + 8 * e + 8 * (mw - e) = o2 + 8 * mw by omega] at this
        have hL₁ : LiveAt M₁ b2 (o2 + 8 * mw) 8 := hL₀.of_blocks he₁
        have hlo : M₁.isLiveObject b2 := by
          obtain ⟨blk, h1, h2, h3, -⟩ := hL₁; exact ⟨blk, h1, h2, h3⟩
        c_enter
        · have hF₂ := hF
          rename ∀ b, K b → b < (addCons m₀ _).next => hKe
          have hpos : 0 < e := by omega
          obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
          have hc' := hc.addCons h_1
          have he₂ := hF₂.base.chain.blocks_lt (show b2 < (addCons m₀ h_1).next from hb2')
          have hW₂ : Writable M_8 b2 (o2 + 8 * mw) := (hW.of_blocks (M := addCons m₀ h_1) rfl).of_blocks he₂
          have hL₂ : LiveAt M_8 b2 (o2 + 8 * mw) 8 := (hL₀.of_blocks (M := addCons m₀ h_1) rfl).of_blocks he₂
          obtain ⟨blk, hblk, hal, hobj, hsz, -⟩ := id hL₂
          have hge := FrB.slot_ge hF₂ (s := ⟨"es_", M_5.next, .ptr, .ptr (.blk b2 (o2 + 8 * (e' + 1)) .whole)⟩) (by simp [flat])
          unfold psB.L172_2
          refine reach_vcg_asgPIncLt (P := ⟨_, _, true, false, 8, _, _, _, false, _, _, _, _, _, M_5.next, 8,
              .blk b2 (o2 + 8 * (e' + 1)) .whole, .blk b2 (o2 + 8 * e') .whole, b2, o2 + 8 * e', .int 8 false, 8, .int 0,
              (bytesOfInt 8 0).map AByte.int⟩)
            (x := "es_") (s := ⟨"es_", M_5.next, .ptr, .ptr (.blk b2 (o2 + 8 * (e' + 1)) .whole)⟩) hIK hF₂ rfl rfl ?ok rfl hb2' StoreOK.ints hKe hA.notK (by assumption) ?cont
          case ok =>
            exact ⟨Fr.pinc hF₂ (x := "es_") (s := ⟨"es_", M_5.next, .ptr, .ptr (.blk b2 (o2 + 8 * (e' + 1)) .whole)⟩) (l := p 187)
              (q := .blk b2 (o2 + 8 * (e' + 1)) .whole) rfl rfl rfl hlo14 rfl
              (by rw [show o2 + 8 * (e' + 1) = o2 + 8 * e' + 8 by omega]; exact addPtr_dec hblk hal hobj (by omega)),
              rfl, Nat.ne_of_lt (Nat.lt_of_lt_of_le hb2' hge), by c_side, by c_side,
              slotAt_of_live (by decide) hL₂ hW₂ (by show o2 + 8 * e' + 8 ≤ o2 + 8 * mw; omega) (Nat.dvd_add hA.al2 (Nat.dvd_mul_right 8 e')), rfl,
              .inl ⟨8, false, 0, rfl, rfl, rfl, by c_val⟩,
              allSub_conv (by simp [ValsAgree, VerifiedCC.Logic.pureVal, VerifiedCC.Logic.ptrVal, locVal]) (allSub_const va_const),
              loadsAvoid_of (allSub_conv (fun _ _ _ _ _ _ _ h => by cases h) (allSub_const (fun _ _ _ _ _ _ _ h => by cases h)))⟩
          case cont =>
            intro M₃ hF₃ hI₃
            c_vcg
            have hC' : CellsAt (setMem (addCons m₀ h_1) b2 (o2 + 8 * e') ((bytesOfInt 8 0).map AByte.int)) b2 (o2 + 8 * e') 8
                false (List.replicate (mw - e') 0) := by
              have h0 := CellsAt.cons (cs := List.replicate (mw - (e' + 1)) 0) (o := o2 + 8 * e') (sg := false) (by decide)
                (by rw [show o2 + 8 * e' + 8 = o2 + 8 * (e' + 1) by omega]; exact hC.of_blocks (M := addCons m₀ h_1) rfl)
                ((hW.of_blocks (M := addCons m₀ h_1) rfl).mono (by simp; omega)) (Nat.dvd_add hA.al2 (Nat.dvd_mul_right 8 e')) 0
              rw [show mw - e' = (mw - (e' + 1)) + 1 by omega, List.replicate_succ]
              rw [show wrapInt false 8 0 = 0 by decide] at h0
              exact h0
            exact ih e' _ _ ⟨rfl, _, hF₃, by simpa using hKe, hc'.setMem (off := o2 + 8 * e') (Nat.le_add_right _ _) (by simp [bytesOfInt]; omega), hC',
              (hW.of_blocks (M := addCons m₀ h_1) rfl).setMem _ _, by omega⟩ (by omega) (by assumption)
        · have hF₂ := hF
          rename ∀ b, K b → b < (addCons m₀ _).next => hKe
          have he0 : e = 0 := by omega
          subst he0
          c_loop (fun (w : Nat) A₁ M₁ => A₁ = bindFrom (bindFrom (psAct u m.next) ["setw", "pos", "b", "w"] M.next) ["es_"] M_5.next ∧
              w ≤ mw ∧ ∃ m₀ vs vpos vb, ∃ cs : List Nat, Fr L m₀ A₁ (psS M.next m.next b1 b2 bp o1 o2 mw vs vpos vb (.int w)) M₁ ∧
              (∀ b, K b → b < m₀.next) ∧ GhostW m b2 o2 (8 * mw) m₀ ∧ CellsAt m₀ b2 o2 8 false (cs.map Int.ofNat) ∧
              cs.length = mw ∧ Writable m₀ b2 (o2 + 8 * mw) ∧ Img n ws ps (fun i => decide (i / 64 < w)) cs) (fun w => mw - w) 0
          case start =>
            refine ⟨rfl, Nat.zero_le _, _, _, _, _, List.replicate mw 0, hF₂, by simpa using hKe, hc.addCons h_1,
              by simpa using hC.of_blocks (M := addCons m₀ h_1) rfl, by simp, hW.of_blocks (M := addCons m₀ h_1) rfl,
              img_empty (fun i _ => by simp) mw⟩
          case pass =>
            rintro w A₁ M₁ ⟨rfl, hwle, m₀, vs, vpos, vb, cs, hF, hK', hc, hC, hcl, hW, himg⟩ hI ih
            ps_ghost hc
            have hu := hA.unit
            have hlb := hA.lb
            have hbt := hA.bt
            c_enter
            · rename FrB false L m₀ _ _ _ => hFe
              have hF₅ := hFe
              have hwlt : w < mw := by omega
              rw [wrapU8_nat (getD_lt hA.set1w (by decide) w)] at hF₅
              clear hFe
              have himg0 : Img n ws ps (done w (ws.getD w 0)) cs := img_congr (fun i hs => (done_start w i hs).symm) himg
              c_loop (fun (a : Nat × List Nat) A₂ M₂ => A₂ = bindFrom (bindFrom (psAct u m.next) ["setw", "pos", "b", "w"] M.next) ["es_"] M_5.next ∧
                ∃ m₀ vpos vb, Fr L m₀ A₂ (psS M.next m.next b1 b2 bp o1 o2 mw (.int a.1) vpos vb (.int w)) M₂ ∧ (∀ b, K b → b < m₀.next) ∧
                  GhostW m b2 o2 (8 * mw) m₀ ∧ CellsAt m₀ b2 o2 8 false (a.2.map Int.ofNat) ∧ Writable m₀ b2 (o2 + 8 * mw) ∧
                  a.2.length = mw ∧ a.1 < 2 ^ 64 ∧
                  (∀ k, wBit a.1 k = true → wBit (ws.getD w 0) k = true) ∧ Img n ws ps (done w a.1) a.2)
                (fun a => a.1) (ws.getD w 0, cs)
              case start =>
                exact ⟨rfl, _, _, _, hF₅, hK', hc, hC, hW, hcl, getD_lt hA.set1w (by decide) w, fun _ h => h, himg0⟩
              case pass =>
                rintro ⟨x, cs₁⟩ A₂ M₂ ⟨rfl, m₁, vpos₁, vb₁, hF₆, hK₆, hc₆, hC₆, hW₆, hcl₆, hx, hsub, himg₆⟩ hI₆ ih₆
                ps_ghost hc₆
                have hmwl := hA.mwlt
                have hfle := fbN_le x
                have hfnC : ¬x = 0 → 64 * w + fbN x < n := fun h0 => hA.set1lt _ (by
                  have := (fbN_spec h0 hx).1
                  unfold sMem; rw [show (64 * w + fbN x) / 64 = w by omega, show (64 * w + fbN x) % 64 = fbN x by omega]
                  exact hsub _ (fbN_spec h0 hx).2)
                c_enter
                · have hfb : fbN x < 64 := (fbN_spec ‹¬x = 0› hx).1
                  have hfn : 64 * w + fbN x < n := hA.set1lt _ (by
                    unfold sMem; rw [show (64 * w + fbN x) / 64 = w by omega, show (64 * w + fbN x) % 64 = fbN x by omega]
                    exact hsub _ (fbN_spec ‹¬x = 0› hx).2)
                  have hx' : x ^^^ bitN (fbN x) < 2 ^ 64 := (xor_fb ‹¬x = 0› hx).2.2
                  simp only [convU64_nat hT hx', wrapU8_nat hx'] at *
                  have e6 : w * 2 ^ Int.toNat 6 = 64 * w := by simp only [show Int.toNat 6 = 6 from rfl]; omega
                  rw [e6] at hF
                  have hpn : ps.getD (64 * w + fbN x) 0 < n := by
                    have := hA.permlt _ (by rw [hA.permlen]; exact hfn)
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hA.permlen]; exact hfn)]; simpa using this
                  have hnl := hA.n_le
                  rw [wrapS4_nat (by omega)] at hF
                  generalize hpdef : ps.getD (64 * w + fbN x) 0 = pp at hF hpn
                  unfold psB.L180
                  have hF₃ := hF
                  have hb2' : b2 < m₁.next := Nat.lt_of_lt_of_le hb2 hc₆.next_le
                  have he := hF₃.base.chain.blocks_lt hb2'
                  have hC3 := hC₆.of_blocks he
                  have hW3 := hW₆.of_blocks he
                  have hj : pp / 64 < cs₁.length := by rw [hcl₆]; omega
                  have hcj : cs₁.getD (pp / 64) 0 < 2 ^ 64 := getD_lt himg₆.1 (by decide) _
                  obtain ⟨blk, hblk, hal, hobj, hsz, -⟩ := hC3.1
                  simp only [List.length_map, hcl₆, Nat.zero_add] at hsz
                  refine reach_vcg_compoundLt (b := b2) (off := o2 + 8 * (pp / 64)) (n := 8) (s := false) (al := 8)
                    (x := ((cs₁.getD (pp / 64) 0 : Nat) : Int)) (kl := .ulong) hIK hF₃
                    ⟨locVal_derefV (q := .blk b2 (o2 + 8 * (pp / 64)) .whole) ?ptr, by c_side, by c_side, rfl, by c_side,
                      by simpa using hC3.slotAt hW3 (by simp [hcl₆]) (by decide) hA.al2 (i := pp / 64) (by simpa using hj),
                      by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; have hcv := hC3.2 (pp / 64) (by simpa using hj); rw [List.getElem_map] at hcv; simpa using hcv, by c_val, ⟨rfl, rfl⟩, .ulong, false, 64, rfl, rfl,
                      by rw [convU64_nat hT hcj]; exact ia_or_u hcj (bitN_lt _)⟩
                    hb2' hA.notK ‹∀ b, K b → b < _› (by assumption) ?cont3
                  case ptr =>
                    refine (ptrVal_ptrAdd (k := ((pp / 64 : Nat) : Int)) (by c_val) ?_ hblk hal hobj (by omega) (by omega)
                      (by omega)).trans ?_
                    · rw [show ((pp / 64 : Nat) : Int) = (pp : Int) / 2 ^ Int.toNat 6 by simp only [show Int.toNat 6 = 6 from rfl]; omega]
                      c_val
                    · congr 2; omega
                  case cont3 =>
                    intro M₄ hF₄ hK₄ hI₄
                    c_vcg
                    have e63 : pp &&& 63 = pp % 64 := Nat.and_two_pow_sub_one_eq_mod pp 6
                    rw [e63] at hF₄ hK₄
                    have hor : cs₁.getD (pp / 64) 0 ||| bitN (pp % 64) < 2 ^ 64 := Nat.or_lt_two_pow hcj (bitN_lt _)
                    rw [convU64_nat hT hor] at hF₄ hK₄
                    refine ih₆ (x ^^^ bitN (fbN x), cs₁.set (pp / 64) (cs₁.getD (pp / 64) 0 ||| bitN (pp % 64))) _ _
                      ⟨rfl, _, _, _, hF₄, hK₄, hc₆.setMem (by omega) (by simp [cpdLBytes, bytesOfInt]; omega), ?_, hW₆.setMem _ _, by simp [hcl₆], hx',
                        sub_step ‹¬x = 0› hx hsub, ?_⟩
                      (xor_fb ‹¬x = 0› hx).2.1 (by assumption)
                    · have h1 := hC₆.set (i := pp / 64) (by simpa using hj)
                        (((cs₁.getD (pp / 64) 0 ||| bitN (pp % 64) : Nat) : Int))
                      rw [wrapU8_nat hor] at h1
                      simpa [cpdLBytes, List.map_set] using h1
                    · have h2 := img_step (mw := mw) (w := w) himg₆ hcl₆ ‹¬x = 0› hx hsub (fun v hv => hA.set1lt v hv)
                        (fun i hi => by
                          have := hA.permlt i (by rw [hA.permlen]; exact hi)
                          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hA.permlen]; exact hi)]; simp; omega)
                      rw [hpdef] at h2
                      exact h2
                · have hx0 : x = 0 := by assumption
                  subst hx0
                  refine ih (w + 1) _ _ ⟨rfl, by omega, m₁, _, vpos₁, vb₁, cs₁,
                    (by rw [show ((w + 1 : Nat) : Int) = (w : Int) + 1 by omega]; exact hF), hK₆, hc₆, hC₆, hcl₆, hW₆,
                    img_congr (fun i _ => done_end w i) himg₆⟩ (by omega) (by assumption)
            · obtain ⟨hkp, hok'⟩ := FrB.ret hF (k := .stop) rfl
              replace hkp := hkp.keepsH
              have hb2' : b2 < m₀.next := Nat.lt_of_lt_of_le hb2 hc.next_le
              rw [show w = mw by omega] at himg
              have hcm : cs = permsetModel n mw ws ps :=
                img_model hcl (img_congr (fun i hs => done_all hA.set1len i hs) himg)
              subst hcm
              exact hk _ _ rfl rfl (hc.changes.keeps hkp) (hc.keepsOn_ret hkp) (hc.keptOutside_ret hkp hb2') (hC.of_blocks (hkp.old b2 hb2')) hok' ‹_›
/-- **`permset`'s body**, for any number `mw ≥ 1` of words: it ends at
`set2`'s block holding the pure model's words (`permsetModel`), having
changed only that block. -/
theorem permset_body {L : Linked} {E : EnvSpec} {u : Nat}
    {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : IKeep I K) {log : List Event} {stk : List Frame}
    {m : Mem} {b1 b2 bp bl bb : BlockId} {o1 o2 : Nat} {n mw : Nat} {ws ps : List Nat}
    (hA : PsArgs L u K m n mw ws ps b1 b2 bp bl bb o1 o2)
    (hk : ∀ (a' : Act) M', a'.fn = psDecl → a'.unit = u → ChangesOnly m M' [b2] → (∃ cs, KeepsOn m M' [b2] cs) →
      KeptOutside m M' b2 o2 (8 * mw) → CellsAt M' b2 o2 8 false ((permsetModel n mw ws ps).map Int.ofNat) → MemOK M' →
      I (.stmt .null .stop a' stk M', log) → Reach (openLTS L E) I W Q (.stmt .null .stop a' stk M', log))
    (hI : I (.stmt psBody.body (.endBlock (List.range' m.next 4) .stop) (psAct u m.next) stk (pushArgs (L.declTy u) m psBody.params.toList
      [.ptr (.blk b1 o1 .whole), .ptr (.blk b2 o2 .whole), .int mw, .ptr (.blk bp 0 .whole)]), log)) :
    Reach (openLTS L E) I W Q (.stmt psBody.body (.endBlock (List.range' m.next 4) .stop) (psAct u m.next) stk (pushArgs (L.declTy u) m psBody.params.toList
      [.ptr (.blk b1 o1 .whole), .ptr (.blk b2 o2 .whole), .int mw, .ptr (.blk bp 0 .whole)]), log) := by
  by_cases h1 : mw = 1
  · exact permset_one hIK hA h1 hk hI
  · exact permset_many hIK hA h1 hk hI

end VerifiedCC.Logic.VCG.Examples
