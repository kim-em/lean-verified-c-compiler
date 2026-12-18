/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.DataLink
import VerifiedCC.Proof.Emit.EmitChecks

/-!
# Our objects are aligned

A defined object's label lies, in its section, at a multiple of
`2 ^ Nat.log2 g.align` (the padding of `emitGlobal`, `lower_emitGlobal`),
which is `g.align` (`unitChecks`' `globalAlignOk`) and divides the
section's alignment (`secAlign_dvd`). The statements place each section at
a multiple of its alignment (`BasesCover`), so the object is aligned in
the linked program (`linked_global_aligned`).
-/

namespace VerifiedCC.Proof.Emit

variable {prof : VerifiedCC.Target.Link.Profile}

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

theorem foldl_max_pow (f : Lc.Global → Nat) :
    ∀ (l : List Lc.Global) (m : Nat),
      ∃ m', l.foldl (fun a g => max a (2 ^ f g)) (2 ^ m) = 2 ^ m' ∧ m ≤ m' ∧ ∀ g ∈ l, f g ≤ m'
  | [], m => ⟨m, rfl, Nat.le_refl _, fun _ h => nomatch h⟩
  | g :: l, m => by
    have hmax : max (2 ^ m) (2 ^ f g) = 2 ^ max m (f g) := by
      rcases Nat.le_total m (f g) with h | h
      · rw [Nat.max_eq_right (Nat.pow_le_pow_right (by decide) h), Nat.max_eq_right h]
      · rw [Nat.max_eq_left (Nat.pow_le_pow_right (by decide) h), Nat.max_eq_left h]
    obtain ⟨m', h1, h2, h3⟩ := foldl_max_pow f l (max m (f g))
    refine ⟨m', ?_, by omega, ?_⟩
    · rw [List.foldl_cons, hmax, h1]
    · intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | hg'
      · omega
      · exact h3 g' hg'

/-- **A defined object's padding divides its section's alignment.** -/
theorem secAlign_dvd {u : Mx.Unit} {g : Lc.Global} {items : Array LeanCFrontend.Ast.DataItem}
    (hg : g ∈ u.globals) (hi : g.init = some items) :
    2 ^ Nat.log2 g.align ∣ secAlign u (globalKind g items) := by
  obtain ⟨m', h1, -, h3⟩ := foldl_max_pow (fun g => Nat.log2 g.align)
    (u.globals.filter fun g' => g'.init.any fun items' => globalKind g' items' == globalKind g items) 0
  unfold secAlign
  rw [show (1 : Nat) = 2 ^ 0 from rfl, h1]
  exact Nat.pow_dvd_pow 2 (h3 g (List.mem_filter.mpr ⟨hg, by simp [hi]⟩))

/-- **A defined object is aligned in the linked program**: with its
section placed at a multiple of the section's alignment (`hbase`) and its
alignment a power of two (`hpow`, `unitChecks_globals`), its label, at
`p.base + sizeOf pre` (`LabelPlacement`), is a multiple of `g.align`. -/
theorem linked_global_aligned {cs : List Link.Component} {envRet : Kraken.Label} {L : Link.Linked}
    (hl : Link.link cs envRet prof = .ok L) {i : Nat} {c : Link.Component} (hc : cs[i]? = some c)
    {o : VerifiedCC.Compile.Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj} {bases : List Nat}
    (hobj : emit o u alloc = .ok obj) (hcomp : c = obj.component bases) (hlen : obj.sections.length ≤ bases.length)
    (hbase : ∀ (k : Nat) (s : ObjSection) (base : Nat), obj.sections[k]? = some s → bases[k]? = some base →
      base % s.align = 0)
    {g : Lc.Global} {items : Array LeanCFrontend.Ast.DataItem} (hg : g ∈ u.globals) (hi : g.init = some items)
    (hkeep : (c.defs.any (·.name == symLabel o g.name) && Link.preempted cs i (symLabel o g.name)) = false) :
    ∃ p ∈ L.pieces, p.foreign = false ∧ p.kind = globalKind g items ∧ ∃ pre post,
      p.dirs = pre ++ ⟨.label (symLabel o g.name), 0⟩ ::
        (globalSds o u g items (globalKind g items == .bss) ++ post) ∧
      0 < g.align ∧ (p.base + sizeOf pre) % g.align = 0 := by
  obtain ⟨p, hp, hf, hk, ⟨j, s, hs, hb, hsa⟩, pre, post, hd, hpre⟩ := linked_global hl hc hobj hcomp hlen hg hi hkeep
  have hpow := unitChecks_globals (emit_unitChecks hobj) g hg items hi
  have hdv := secAlign_dvd hg hi
  rw [← hsa] at hdv
  have hbm := hbase j s p.base hs hb
  refine ⟨p, hp, hf, hk, pre, post, hd, hpow.1, ?_⟩
  rw [← hpow.2]
  apply Nat.mod_eq_zero_of_dvd
  exact Nat.dvd_add (Nat.dvd_trans hdv (Nat.dvd_of_mod_eq_zero hbm)) (Nat.dvd_of_mod_eq_zero hpre)

end VerifiedCC.Proof.Emit
