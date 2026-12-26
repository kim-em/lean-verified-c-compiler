import TrackerTheorems.VCG.Examples.Permset
import TrackerTheorems.Graphs
import TrackerTheorems.VCG.Spec

/-!
# `permset` as an open specification (untrusted)

nautil.c's `permset(set1, set2, m, perm)`, as lvcc's frontend elaborates
it, against the pure model `permsetModel` (`PermsetModel.lean`): an
`OpenSpec` whose precondition `PsPre` states, in lvcc's own terms, the
conjuncts of lvcc-nauty-proofs' `PermsetSpec` (spec v16) that this proof
uses, projected to lvcc's predicates:

* `AllTables`, for the calling unit: `bit` (`bitLive`, `bitV`) and
  `leftbit` (`lbBlk`, `lbV`) hold their values, and the constant blocks
  `cb` (`constBlocks`) are below `next`;
* `n ≤ nMax` and `m = words n`; `SetAt m n b1 o1 s` as `setword` cells
  `ws` of `words n` entries whose members are below `n` (`Rep`);
* `NatsAt m bp 0 perm`, `perm.size = n` and its entries below `n`;
* `LiveAt m b2 (o2 + 8 * words n) 8`, `8 ∣ o2` and `Writes S m [b2]`
  (`Writable`, not a constant block); `b2 ≠ b1`, `b2 ≠ bp`.

`set1` and `set2` may point inside their blocks, at offsets `o1` and `o2`
(a graph's rows, as `testcanlab` and `updatecan` pass them).

`hKc` is `IFits`'s bound of the protected blocks `K` by the constant
blocks. Every other fact the body proof needs (`PsArgs`) is derived here
(`PsPre.args`). The arguments are the literal pointers `.blk b o`.

The postcondition gives the result row's cells at `o2`, `set2`'s bytes
outside that row as they were (`KeptOutside`, v16's text), the return's
frame in `KeepsOn` form (`∃ cs, KeepsOn m M [b2] cs`, from which v16's
`ChangesOnly` follows), and the block-level `ChangesOnly m M [b2]`.
-/

namespace VerifiedCC.Logic.VCG.Examples
open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.NautyCanonIO TrackerTheorems.Run

/-- `permset`'s precondition (module documentation). -/
structure PsPre (L : Linked) (u : Nat) (K : BlockId → Prop) (m : Mem) (n : Nat) (ws : List (BitVec 64)) (ps : List Nat)
    (b1 b2 bp bl bb : BlockId) (o1 o2 : Nat) (cb : List BlockId) : Prop where
  target : L.target = .x86_64_linux
  unit : L.units[u]? = some nautil
  lb : L.resolve u "leftbit" = some bl
  bt : L.resolve u "bit" = some bb
  bitLive : ∃ blk, m.blocks bb = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ 8 * 64 ≤ blk.size
  bitV : ∀ i, i < 64 → cellValAt m bb (8 * i) 8 false 8 = some ((2 ^ (63 - i) : Nat) : Int)
  lbBlk : ∃ blk, m.blocks bl = some blk ∧ DecayOK blk 0 4 ∧ 1024 ≤ blk.size
  lbV : ∀ j, j < 256 → cellValAt m bl (4 * j) 4 true 4 = some (lbN j : Int)
  lbC : bl ∈ cb
  btC : bb ∈ cb
  cbLt : ∀ b ∈ cb, b < m.next
  hKc : ∀ b, K b → b ∈ cb
  nMax : n ≤ 2 ^ 23
  set1 : CellsAt m b1 o1 8 false (ws.map fun w => (w.toNat : Int))
  set1len : ws.length = TrackerTheorems.Graphs.words n
  set1lt : ∀ v, sMem (ws.map BitVec.toNat) v = true → v < n
  perm : CellsAt m bp 0 4 true (ps.map Int.ofNat)
  permlen : ps.length = n
  permlt : ∀ i (h : i < ps.length), ps[i] < n
  live2 : LiveAt m b2 (o2 + 8 * TrackerTheorems.Graphs.words n) 8
  al2 : 8 ∣ o2
  wr2 : Writable m b2 (o2 + 8 * TrackerTheorems.Graphs.words n)
  notC : b2 ∉ cb
  ne1 : b2 ≠ b1
  nep : b2 ≠ bp

theorem PsPre.args {L : Linked} {u : Nat} {K : BlockId → Prop} {m : Mem} {n : Nat} {ws : List (BitVec 64)}
    {ps : List Nat} {b1 b2 bp bl bb : BlockId} {o1 o2 : Nat} {cb : List BlockId}
    (h : PsPre L u K m n ws ps b1 b2 bp bl bb o1 o2 cb) (hm : MemOK m) :
    PsArgs L u K m n (TrackerTheorems.Graphs.words n) (ws.map BitVec.toNat) ps b1 b2 bp bl bb o1 o2 := by
  have hlt : ∀ b blk, m.blocks b = some blk → b < m.next := fun b blk hb =>
    Nat.lt_of_not_le fun hle => by rw [hm.fresh b hle] at hb; cases hb
  obtain ⟨lbk, hlb, ⟨la, lo, -, lal⟩, lsz⟩ := h.lbBlk
  obtain ⟨bbk, hbb, ba, bo, bsz⟩ := h.bitLive
  refine
    { target := h.target, unit := h.unit, lb := h.lb, bt := h.bt
      lbA := ⟨hlt _ _ hlb, ⟨lbk, hlb, la, lo, by omega⟩, fun j hj => by simpa using h.lbV j hj⟩
      lbAl := fun blk hb => by rw [hlb] at hb; cases hb; exact lal
      btA := ⟨hlt _ _ hbb, ⟨bbk, hbb, ba, bo, by omega⟩, fun j hj => by simpa [bitN] using h.bitV j hj⟩
      btAl := fun blk hb => by
        obtain ⟨blk', -, hb', hr, -⟩ := cellValAt_some (h.bitV 0 (by decide))
        rw [hb'] at hb; cases hb; exact hr.2.2.2.2.1
      lb2 := fun e => h.notC (e ▸ h.lbC)
      bt2 := fun e => h.notC (e ▸ h.btC)
      mw1 := by unfold TrackerTheorems.Graphs.words; omega
      mwlt := by have := h.nMax; unfold TrackerTheorems.Graphs.words; omega
      n_le := by unfold TrackerTheorems.Graphs.words; omega
      set1 := by simpa [List.map_map, Function.comp_def] using h.set1
      set1len := by simpa using h.set1len
      set1lt := h.set1lt
      set1w := fun x hx => by obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx; exact w.isLt
      perm := h.perm, permlen := h.permlen, permlt := h.permlt
      live2 := h.live2, al2 := h.al2, wr2 := h.wr2, ne1 := h.ne1, nep := h.nep
      notK := fun hk => h.notC (h.hKc _ hk)
      ok := hm
      protect := fun b hk => h.cbLt b (h.hKc b hk) }

theorem psBody_size : psBody.params.size = 4 := by decide
theorem psBody_names : paramNames psBody = ["set1", "set2", "m", "perm"] := by decide

/-- **`permset` meets its open specification**: on the literal arguments
`set1` at `b1 + o1`, `set2` at `b2 + o2`, `words n`, `perm`, and `PsPre`,
it returns, with the trace unchanged, `set2`'s row at `o2` holding the pure
model `permsetModel` of `{perm[i] | i ∈ set1}`, `set2`'s other bytes as
they were, and every other block below the caller's `next` unchanged
(`KeepsOn`, `ChangesOnly`). -/
theorem permset_open {L : Linked} {E : EnvSpec} {u : Nat} {I W : State × List Event → Prop} {K : BlockId → Prop}
    (hIK : IKeep I K) {n : Nat} {ws : List (BitVec 64)} {ps : List Nat} {b1 b2 bp bl bb : BlockId}
    {cb : List BlockId} {o1 o2 : Nat} :
    OpenSpec L E I W u psDecl psBody
      (fun _ args m => args = [.ptr (.blk b1 o1 .whole), .ptr (.blk b2 o2 .whole), .int (TrackerTheorems.Graphs.words n),
          .ptr (.blk bp 0 .whole)] ∧ PsPre L u K m n ws ps b1 b2 bp bl bb o1 o2 cb)
      (fun log _ m r log' M => r = .void ∧ log' = log ∧ ChangesOnly m M [b2] ∧ (∃ cs, KeepsOn m M [b2] cs) ∧
        KeptOutside m M b2 o2 (8 * TrackerTheorems.Graphs.words n) ∧
        CellsAt M b2 o2 8 false ((permsetModel n (TrackerTheorems.Graphs.words n) (ws.map BitVec.toNat) ps).map Int.ofNat)) := by
  intro log Q m stk args _ hI hm hpre hk
  obtain ⟨hargs, hP⟩ := hpre
  subst hargs
  unfold entryState at hI ⊢
  rw [psBody_size, psBody_names] at hI ⊢
  refine permset_body hIK (hP.args hm) (fun a' M' hfn hu hc hKO hKt hC hok hI' => ?_) hI
  refine Only.reachSame hIK only_nullStop rfl rfl hI' fun hI'' => ?_
  exact hk .stop M' a' .void log hI'' hfn hu (by simpa [Cont.scopes, Mem.freeAll] using hok)
    (by simp only [Cont.scopes, Mem.freeAll]; exact ⟨trivial, trivial, hc, hKO, hKt, hC⟩)

end VerifiedCC.Logic.VCG.Examples
