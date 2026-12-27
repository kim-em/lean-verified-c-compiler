/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Ops
import VerifiedCC.Bridge.LiveOwner
import VerifiedCC.Compile.Opt.PromoteSel

/-!
# Slot promotion's privacy: memory operations (M3-c-2)

docs/design/OPT.md, section 3.3 (M3). A promoted slot's live instance
`b` is **private** while no value the program or the environment can
reach refers to it, but for the address its own accesses compute (a
direct `.slot s` operand of a load, store or initialisation of `b`): no byte of an object that a read can reach holds a
fragment of a pointer to it (`Bytes`), it is neither exposed nor shared
(`Flags`), so no integer converts to a pointer to it (`Mem.IntToPtr`,
`Mem.Cand`) and the environment's ordinary writes reach none of its
bytes (`Mem.EnvOps.write`, `Mem.SharedAt`), and no function block can
hold a whole pointer word (`FunSmall`: a function block has size at most
1, so the sharing closure, `Mem.Reachable`, which reads words of 8
bytes in range, reads none of its bytes). The flags alone do not rule
out the environment's other operations on `b`: `EnvOps.free` needs
the owner `.envHeap` and `loaderWrite` a loader mark
(`Block.loaderData`), and a slot's instance, allocated by the unit, has
neither (owner `.unit`, no mark); `Proof/Opt/PromoteInv.lean`'s
`slot_inst` records this for 2b.

The bytes constrained are those of objects, below their size: the only
bytes any `Cfg` read takes (`Mem.Resolve`: a live object, in bounds;
the environment's reads, `Mem.SharedAt`: a shared live object, in
bounds; the sharing closure's words, in bounds). The bytes past an
object's end and a function block's bytes are not constrained. At
startup a unit's object or string has its whole contents fixed by its
initialiser or string rule, an environment object's bytes in range
satisfy `EnvBytes`, and only an environment object's bytes past its end
and a function block's bytes are constrained by `fragsWhole` alone, so
a fragment naming a block not yet allocated may sit there (`Proof/Opt/StartMem.lean`, `Opt.NoFuture`, which covers
object bytes in range). Those bytes are read only by the C level's
inline-assembly view (`Mem.envView`, passed to `AsmContract.pre`, a
precondition), which `Cfg` has no rule for; external and top-level
contracts see `Mem.sharedView`. A future memory operation that consumed
such a fragment (a rule that read past an object's end or a function
block's bytes and acted on a pointer found there) would break this
argument.

This file states the per-operation facts: each memory operation of the
semantics keeps `MemOK b` (`Bytes`, `Flags`, `FunSmall`) given that its
operands do not refer to `b` (`ValRef`, `ByteRef`; an access of `b`
itself through its own address is the exception the access lemmas
allow), and the values it produces do not refer to `b`. An environment
allocation marks its new block exposed and shared with no operand
referring to it, so `envOps_ok` asks `b` to be outside the blocks the
operations allocate.
-/

namespace VerifiedCC.Proof.Opt.Priv

open VerifiedCC.C VerifiedCC.IR

/-! ### References -/

/-- A byte refers to `b`: a fragment of a pointer into `b` (or an
ambiguity with `b` as a candidate). -/
def ByteRef (b : BlockId) : AByte → Prop
  | .frag p _ => Mem.PtrBlock p b
  | _ => False

/-- A value refers to `b`: a pointer into it, or a value carrying a byte
that does (`mixed`, `agg`). -/
def ValRef (b : BlockId) : Val → Prop
  | .ptr p => Mem.PtrBlock p b
  | .mixed bs => ∃ x ∈ bs, ByteRef b x
  | .agg bs => ∃ x ∈ bs, ByteRef b x
  | _ => False

/-- No in-range byte of an object refers to `b`. -/
def Bytes (m : Mem) (b : BlockId) : Prop :=
  ∀ b' blk i, m.blocks b' = some blk → blk.isObject = true → i < blk.size → ¬ ByteRef b (blk.contents i)

/-- `b`, if it exists, is neither exposed nor shared. -/
def Flags (m : Mem) (b : BlockId) : Prop :=
  ∀ blk, m.blocks b = some blk → blk.exposed = false ∧ blk.shared = false

/-- Every function block has size at most 1. -/
def FunSmall (m : Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → blk.isObject = false → blk.size ≤ 1

/-- **The memory side of `b`'s privacy.** -/
structure MemOK (m : Mem) (b : BlockId) : Prop where
  bytes : Bytes m b
  flags : Flags m b
  small : FunSmall m

theorem ptrBlock_norm {m : Mem} {p : Ptr} {b : BlockId} (h : Mem.PtrBlock (m.norm p) b) : Mem.PtrBlock p b := by
  cases p with
  | amb b₁ b₂ i s =>
    simp only [Mem.norm] at h
    refine .inr ⟨b₁, b₂, i, s, rfl, ?_⟩
    split at h
    · rcases h with ⟨o, s', e⟩ | ⟨_, _, _, _, e, _⟩ <;> cases e; exact .inl rfl
    · rcases h with ⟨o, s', e⟩ | ⟨_, _, _, _, e, _⟩ <;> cases e; exact .inr rfl
    · split at h
      · split at h
        · rcases h with ⟨o, s', e⟩ | ⟨_, _, _, _, e, h⟩
          · cases e
          · cases e; exact h
        · rcases h with ⟨o, s', e⟩ | ⟨_, _, _, _, e, _⟩ <;> cases e; exact .inr rfl
      · rcases h with ⟨o, s', e⟩ | ⟨_, _, _, _, e, _⟩ <;> cases e; exact .inl rfl
  | _ => exact h

theorem not_ptrBlock_addr {a : BitVec 64} {b : BlockId} : ¬ Mem.PtrBlock (.addr a) b := by
  rintro (⟨_, _, e⟩ | ⟨_, _, _, _, e, _⟩) <;> cases e

/-! ### Operations that keep the block table -/

theorem MemOK.of_blocks {m m' : Mem} {b : BlockId} (hb : m'.blocks = m.blocks) (h : MemOK m b) : MemOK m' b :=
  ⟨fun b' blk i h1 => h.bytes b' blk i (hb ▸ h1), fun blk h1 => h.flags blk (hb ▸ h1),
    fun b' blk h1 => h.small b' blk (hb ▸ h1)⟩

/-- Every block after the operation was there before, with the same
contents, size and kind, and `b`'s exposure and sharing kept (other
fields, `alive` and `owner` among them, and blocks that disappear are
not constrained): the reveals and exposures of other blocks. -/
structure Same (b : BlockId) (m m' : Mem) : Prop where
  back : ∀ b' blk', m'.blocks b' = some blk' → ∃ blk, m.blocks b' = some blk ∧ blk'.contents = blk.contents ∧
    blk'.size = blk.size ∧ blk'.kind = blk.kind ∧ (b' = b → blk'.exposed = blk.exposed ∧ blk'.shared = blk.shared)

namespace Same

theorem refl (b : BlockId) (m : Mem) : Same b m m := ⟨fun _ blk h => ⟨blk, h, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩

theorem trans {b : BlockId} {m m₁ m₂ : Mem} (h₁ : Same b m m₁) (h₂ : Same b m₁ m₂) : Same b m m₂ :=
  ⟨fun b' blk₂ h => by
    obtain ⟨blk₁, h1, c1, s1, k1, f1⟩ := h₂.back b' blk₂ h
    obtain ⟨blk, h0, c0, s0, k0, f0⟩ := h₁.back b' blk₁ h1
    exact ⟨blk, h0, c1.trans c0, s1.trans s0, k1.trans k0, fun e =>
      ⟨(f1 e).1.trans (f0 e).1, (f1 e).2.trans (f0 e).2⟩⟩⟩

theorem of_blocks {b : BlockId} {m m' : Mem} (hb : m'.blocks = m.blocks) : Same b m m' :=
  ⟨fun _ blk h => ⟨blk, hb ▸ h, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩

theorem memOK {b : BlockId} {m m' : Mem} (hs : Same b m m') (h : MemOK m b) : MemOK m' b where
  bytes b' blk' i hb ho hi := by
    obtain ⟨blk, h0, c, s, k, -⟩ := hs.back b' blk' hb
    have ho' : blk.isObject = true := by simpa [Block.isObject, k] using ho
    rw [c]; exact h.bytes b' blk i h0 ho' (s ▸ hi)
  flags blk' hb := by
    obtain ⟨blk, h0, -, -, -, f⟩ := hs.back b blk' hb
    rw [(f rfl).1, (f rfl).2]; exact h.flags blk h0
  small b' blk' hb ho := by
    obtain ⟨blk, h0, -, s, k, -⟩ := hs.back b' blk' hb
    have ho' : blk.isObject = false := by simpa [Block.isObject, k] using ho
    rw [s]; exact h.small b' blk h0 ho'

/-- An update of a block's flags and recorded address only (`addr`, which a
reveal sets): of a block other than `b`, or of `b` keeping its exposure
and sharing. -/
theorem update_flags {b b' : BlockId} {m : Mem} {blk : Block} (hb : m.blocks b' = some blk) (addr : Option Nat) (e s : Bool)
    (hne : b' ≠ b ∨ (e = blk.exposed ∧ s = blk.shared)) : Same b m (m.update b' (blk.flags addr e s)) :=
  ⟨fun b'' blk'' h => by
    simp only [Mem.update] at h
    split at h
    · next he =>
      subst he; cases h
      refine ⟨blk, hb, rfl, rfl, rfl, fun e' => ?_⟩
      subst e'
      rcases hne with hne | ⟨rfl, rfl⟩
      · exact absurd rfl hne
      · exact ⟨rfl, rfl⟩
    · exact ⟨blk'', h, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩

end Same

/-! ### Reveals, exposures, sharing -/

theorem reveal_same {b b' : BlockId} {m m' : Mem} {a : Nat} (h : Mem.Reveal m b' m' a) : Same b m m' := by
  cases h with
  | known => exact Same.refl _ _
  | fresh hb _ _ _ => exact Same.update_flags hb _ _ _ (.inr ⟨rfl, rfl⟩)

theorem revealDead_same {b : BlockId} {m m' : Mem} {p : Ptr} (h : Mem.RevealDead m p m') : Same b m m' := by
  cases h with
  | known => exact Same.refl _ _
  | fresh hb _ _ _ => exact Same.update_flags hb _ _ _ (.inr ⟨rfl, rfl⟩)
  | none => exact Same.refl _ _
  | other => exact Same.refl _ _

theorem revealPtr_same {b : BlockId} {m m' : Mem} {p : Ptr} (h : Mem.RevealPtr m p m') : Same b m m' := by
  cases h with
  | blk h => exact reveal_same h
  | addr => exact Same.refl _ _
  | amb h => exact reveal_same h

theorem revealFrags_same {b : BlockId} {m m' : Mem} {bs : List AByte} (h : Mem.RevealFrags m bs m') : Same b m m' := by
  induction h with
  | nil => exact Same.refl _ _
  | fragLive _ hr _ ih => exact (revealPtr_same hr).trans ih
  | fragDead _ hr _ ih => exact (revealDead_same hr).trans ih
  | other _ _ ih => exact ih

theorem revealShared_same {b : BlockId} {m m' : Mem} (h : Mem.RevealShared m m') : Same b m m' := by
  induction h with
  | done => exact Same.refl _ _
  | step _ hr _ ih => exact (revealDead_same hr).trans ih
  | live _ _ hr _ ih => exact (reveal_same hr).trans ih

theorem reveal_blocks {b' : BlockId} {m m' : Mem} {a : Nat} (h : Mem.Reveal m b' m' a) :
    ∀ x, m'.blocks x = none ↔ m.blocks x = none := by
  intro x
  cases h with
  | known => exact Iff.rfl
  | fresh hb =>
    simp only [Mem.update]
    split
    · next e => subst e; simp [hb]
    · exact Iff.rfl

theorem expose_same {b b' : BlockId} {m m' : Mem} {a : Nat} (h : Mem.Expose m b' m' a) (hne : b' ≠ b) : Same b m m' := by
  cases h with
  | @mk m₁ blk _ hr hb => exact (reveal_same hr).trans (Same.update_flags hb blk.addr true blk.shared (.inl hne))

theorem share_same {b b' : BlockId} {m m' : Mem} {a : Nat} (h : Mem.Share m b' m' a) (hne : b' ≠ b) : Same b m m' := by
  cases h with
  | @mk m₁ blk _ hr hb => exact (reveal_same hr).trans (Same.update_flags hb blk.addr true true (.inl hne))

theorem ptrToInt_same {b : BlockId} {m m' : Mem} {p : Ptr} {v : BitVec 64} (h : Mem.PtrToInt m p m' v)
    (hp : ¬ Mem.PtrBlock p b) : Same b m m' := by
  cases h with
  | blk _ _ he => exact expose_same he fun e => hp (.inl ⟨_, _, by rw [e]⟩)
  | addr => exact Same.refl _ _
  | amb he => exact expose_same he fun e => hp (.inr ⟨_, _, _, _, rfl, .inr e.symm⟩)

theorem exposeFrags_same {b : BlockId} {m m' : Mem} {bs : List AByte} (h : Mem.ExposeFrags m bs m')
    (hb : ∀ x ∈ bs, ¬ ByteRef b x) : Same b m m' := by
  induction h with
  | nil => exact Same.refl _ _
  | @fragLive m m₁ m₂ p i bs v _ hp _ ih =>
    refine (ptrToInt_same hp fun h => hb _ (List.mem_cons_self ..) (ptrBlock_norm h)).trans
      (ih fun x hx => hb x (List.mem_cons_of_mem _ hx))
  | fragDead _ hr _ ih => exact (revealDead_same hr).trans (ih fun x hx => hb x (List.mem_cons_of_mem _ hx))
  | other _ _ ih => exact ih fun x hx => hb x (List.mem_cons_of_mem _ hx)

/-- The first byte of a whole pointer's bytes is its fragment. -/
theorem wholePtr_mem {bs : List AByte} {p : Ptr} (h : Mem.wholePtr bs = some p) : AByte.frag p 0 ∈ bs := by
  unfold Mem.wholePtr at h
  split at h
  · next q _ =>
    split at h
    · cases h; exact List.mem_cons_self ..
    · cases h
  · cases h

theorem wholePtr_getBytes {blk : Block} {i : Nat} {p : Ptr} (h : Mem.wholePtr (Mem.getBytes blk i 8) = some p) :
    blk.contents i = .frag p 0 := by
  unfold Mem.wholePtr at h
  split at h
  · next q _ e =>
    split at h
    · cases h
      have : (Mem.getBytes blk i 8).head? = some (blk.contents (i + 0)) := by simp [Mem.getBytes, List.range_succ_eq_map]
      rw [e] at this; simpa using this.symm
    · cases h
  · cases h

/-- **Nothing private is reachable**: `b`, neither exposed nor referred to
by the roots or by a whole pointer in a shared block's bytes. -/
theorem not_reachable {m : Mem} {b : BlockId} {roots : List Val} (h : MemOK m b) (hr : ∀ v ∈ roots, ¬ ValRef b v) :
    ¬ Mem.Reachable m roots b := by
  rintro ⟨⟨blk, hb, -⟩, (⟨blk', hb', he⟩ | ⟨v, hv, hvr⟩ | ⟨b', blk', i, hb', -, -, hi, p, hw, hp⟩)⟩
  · rw [hb'] at hb; cases hb; rw [(h.flags blk hb').1] at he; cases he
  · apply hr v hv
    cases v with
    | ptr p => exact ptrBlock_norm hvr
    | _ => exact hvr.elim
  · have hc := wholePtr_getBytes hw
    cases ho : blk'.isObject
    · have := h.small b' blk' hb' ho; omega
    · exact h.bytes b' blk' i hb' ho (by omega) (by rw [hc]; exact ptrBlock_norm hp)

theorem exposeClosure_same {b : BlockId} {roots : List Val} {m m' : Mem} (h : Mem.ExposeClosure roots m m')
    (hok : MemOK m b) (hr : ∀ v ∈ roots, ¬ ValRef b v) : Same b m m' := by
  induction h with
  | done => exact Same.refl _ _
  | step hs _ ih =>
    cases hs with
    | @mk b' _ _ hR _ _ hsh =>
      have hne : b' ≠ b := fun e => by subst e; exact not_reachable hok hr hR
      have h1 := share_same hsh hne
      exact h1.trans (ih (h1.memOK hok))

/-! ### Conversions -/

theorem intToPtr_unref {m : Mem} {v : BitVec 64} {p : Ptr} {b : BlockId} (hf : Flags m b) (h : Mem.IntToPtr m v p) :
    ¬ Mem.PtrBlock p b := by
  have hc : ∀ blk a, ¬ Mem.Cand m v.toNat b blk a := fun blk a hc => by
    have := (hf blk hc.1).1; rw [hc.2.2.2.1] at this; cases this
  cases h with
  | none => exact not_ptrBlock_addr
  | one hc' _ =>
    rintro (⟨_, _, e⟩ | ⟨_, _, _, _, e, _⟩)
    · cases e; exact hc _ _ hc'
    · cases e
  | two _ h₁ h₂ =>
    rintro (⟨_, _, e⟩ | ⟨_, _, _, _, e, h⟩)
    · cases e
    · cases e
      rcases h with rfl | rfl
      · exact hc _ _ h₁
      · exact hc _ _ h₂

theorem intToFunPtr_unref {m : Mem} {v : BitVec 64} {p : Ptr} {b : BlockId} (hf : Flags m b) (h : Mem.IntToFunPtr m v p) :
    ¬ Mem.PtrBlock p b := by
  cases h with
  | none => exact not_ptrBlock_addr
  | one hc _ =>
    rintro (⟨_, _, e⟩ | ⟨_, _, _, _, e, _⟩)
    · cases e
      obtain ⟨blk, hb, -, -, he, -⟩ := hc
      rw [(hf blk hb).1] at he; cases he
    · cases e


/-! ### Writes -/

theorem not_byteRef_int {b : BlockId} {v : BitVec 8} : ¬ ByteRef b (.int v) := fun h => h
theorem not_byteRef_undef {b : BlockId} : ¬ ByteRef b .undef := fun h => h

/-- An update of block `b'` with a block `blk'` of the size and kind of
`b'`'s block `blk` in `m₀` (and its flags, if it is `b`), whose in-range
bytes do not refer to `b`. -/
theorem memOK_update {m m₀ : Mem} {b b' : BlockId} {blk blk' : Block} (h : MemOK m b) (h₀ : MemOK m₀ b)
    (hb : m₀.blocks b' = some blk)
    (hs : blk'.size = blk.size) (hk : blk'.kind = blk.kind)
    (hf : b' = b → blk'.exposed = blk.exposed ∧ blk'.shared = blk.shared)
    (hc : blk'.isObject = true → ∀ i, i < blk'.size → ¬ ByteRef b (blk'.contents i)) :
    MemOK (m.update b' blk') b where
  bytes b'' x i h1 ho hi := by
    simp only [Mem.update] at h1
    split at h1
    · cases h1; exact hc ho i hi
    · exact h.bytes b'' x i h1 ho hi
  flags x h1 := by
    simp only [Mem.update] at h1
    split at h1
    · next e => cases h1; rw [(hf e.symm).1, (hf e.symm).2]; subst e; exact h₀.flags blk hb
    · exact h.flags x h1
  small b'' x h1 ho := by
    simp only [Mem.update] at h1
    split at h1
    · next e =>
      subst e; cases h1
      have ho' : blk.isObject = false := by simpa [Block.isObject, hk] using ho
      rw [hs]; exact h₀.small _ blk hb ho'
    · exact h.small b'' x h1 ho

theorem setBytes_contents_unref {b : BlockId} {blk : Block} {off : Nat} {bs : List AByte}
    (hbs : ∀ x ∈ bs, ¬ ByteRef b x) {i : Nat} (hi : ¬ ByteRef b (blk.contents i)) :
    ¬ ByteRef b ((Mem.setBytes blk off bs).contents i) := by
  simp only [Mem.setBytes]
  split
  · next h =>
    rw [List.getD_eq_getElem?_getD]
    cases e : bs[i - off]? with
    | none => exact not_byteRef_undef
    | some x => exact hbs x (List.mem_of_getElem? e)
  · exact hi

/-- A write of bytes none of which refers to `b`. -/
theorem memOK_setBytes {m : Mem} {b b' : BlockId} {blk : Block} (h : MemOK m b) (hb : m.blocks b' = some blk)
    (off : Nat) {bs : List AByte} (hbs : ∀ x ∈ bs, ¬ ByteRef b x) : MemOK (m.update b' (Mem.setBytes blk off bs)) b :=
  memOK_update h h hb rfl rfl (fun _ => ⟨rfl, rfl⟩) fun ho i hi =>
    setBytes_contents_unref hbs (h.bytes b' blk i hb ho hi)

theorem bytesOfInt_unref {b : BlockId} {n : Nat} {v : Int} : ∀ x ∈ (bytesOfInt n v).map AByte.int, ¬ ByteRef b x := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact not_byteRef_int

theorem encode_unref {b : BlockId} {c : Chunk} {v : Val} {bs : List AByte} (hv : ¬ ValRef b v)
    (h : Mem.encode c v = some bs) : ∀ x ∈ bs, ¬ ByteRef b x := by
  intro x hx
  unfold Mem.encode at h
  split at h
  all_goals first
    | (cases h; obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact not_byteRef_int)
    | (cases h; simp only [List.mem_map, List.mem_range] at hx; obtain ⟨i, -, rfl⟩ := hx; exact hv)
    | (cases h; simp only [List.mem_replicate] at hx; rw [hx.2]; exact not_byteRef_undef)
    | (split at h
       · cases h; exact fun hr => hv ⟨x, hx, hr⟩
       · cases h)
    | cases h

theorem commit_blocks (m : Mem) (p : Ptr) (s : Bool) : (m.commit p s).blocks = m.blocks :=
  Bridge.LiveOwner.OwnK.commit_blocks m p s

theorem store_ok {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {v : Val} {b b' : BlockId} {off : Nat}
    (hS : Mem.Store m c al p v b' off m') (h : MemOK m b) (hv : ¬ ValRef b v) : MemOK m' b := by
  cases hS with
  | mk _ hb _ he =>
    exact memOK_setBytes (h.of_blocks (commit_blocks _ _ _)) (by rw [commit_blocks]; exact hb) _
      (encode_unref hv he)

theorem initialise_ok {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {v : Val} {b b' : BlockId} {off : Nat}
    (hS : Mem.Initialise m c al p v b' off m') (h : MemOK m b) (hv : ¬ ValRef b v) : MemOK m' b := by
  cases hS with
  | mk _ hb he =>
    exact memOK_setBytes (h.of_blocks (commit_blocks _ _ _)) (by rw [commit_blocks]; exact hb) _
      (encode_unref hv he)

/-! ### Reads -/

theorem getBytes_unref {m : Mem} {b b' : BlockId} {blk : Block} (h : Bytes m b) (hb : m.blocks b' = some blk)
    (ho : blk.isObject = true) {off n : Nat} (hn : off + n ≤ blk.size) : ∀ x ∈ Mem.getBytes blk off n, ¬ ByteRef b x := by
  intro x hx
  simp only [Mem.getBytes, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact h b' blk (off + i) hb ho (by omega)

theorem resolve_obj {m : Mem} {p : Ptr} {n al : Nat} {b : BlockId} {off : Nat} (h : Mem.Resolve m p n al b off) :
    ∃ blk, m.blocks b = some blk ∧ blk.isObject = true ∧ off + n ≤ blk.size := by
  cases h with
  | blk hb _ ho hn => exact ⟨_, hb, ho, hn⟩
  | amb hb _ ho hn => exact ⟨_, hb, ho, by omega⟩

theorem intAByte_unref {b : BlockId} (m : Mem) (x : AByte) : ¬ ByteRef b (m.intAByte x) := by
  unfold Mem.intAByte
  split
  · exact not_byteRef_int
  · exact not_byteRef_undef

theorem mixed_intAByte_unref {b : BlockId} (m : Mem) (bs : List AByte) : ¬ ValRef b (.mixed (bs.map m.intAByte)) := by
  rintro ⟨x, hx, hr⟩
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact intAByte_unref m y hr

/-- **A decode of bytes that do not refer to `b`**: the memory keeps
`MemOK`, and the value does not refer to `b`. -/
theorem decode_ok {m m' : Mem} {c : Chunk} {bs : List AByte} {v : Val} {b : BlockId} (hD : Mem.Decode m c bs m' v)
    (h : MemOK m b) (hbs : ∀ x ∈ bs, ¬ ByteRef b x) : MemOK m' b ∧ ¬ ValRef b v := by
  cases hD with
  | ptrWhole hw => exact ⟨h, fun hr => hbs _ (wholePtr_mem hw) hr⟩
  | ptrInts _ hr _ hi =>
    have h1 := (revealFrags_same hr).memOK h
    exact ⟨⟨h1.1, h1.2, h1.3⟩, intToPtr_unref h1.flags hi⟩
  | int he _ => exact ⟨(exposeFrags_same he hbs).memOK h, fun h => h⟩
  | bool he _ _ => exact ⟨(exposeFrags_same he hbs).memOK h, fun h => h⟩
  | flt he _ =>
    refine ⟨(exposeFrags_same he hbs).memOK h, ?_⟩
    rename_i f _ _
    cases f <;> exact fun h => h
  | cplx he _ =>
    refine ⟨(exposeFrags_same he hbs).memOK h, ?_⟩
    rename_i f _ _
    cases f <;> exact fun h => h
  | indet _ _ he _ =>
    refine ⟨(exposeFrags_same he hbs).memOK h, ?_⟩
    split
    · exact fun h => h
    · exact mixed_intAByte_unref _ _
  | ptrIndet _ hr _ => exact ⟨(revealFrags_same hr).memOK h, mixed_intAByte_unref _ _⟩
  | fnWhole hw => exact ⟨h, fun hr => hbs _ (wholePtr_mem hw) hr⟩
  | fnInts _ hr _ hi =>
    have h1 := (revealFrags_same hr).memOK h
    exact ⟨h1, intToFunPtr_unref h1.flags hi⟩
  | fnIndet _ hr _ => exact ⟨(revealFrags_same hr).memOK h, mixed_intAByte_unref _ _⟩

/-- **A bit-field read of bytes in range of an object** (`Mem.BFRead`):
the memory keeps `MemOK`, and the value, an integer or indeterminate,
does not refer to `b`. -/
theorem bfRead_ok {m m' : Mem} {bf : LeanCFrontend.Ast.BitFieldLayout} {b b' : BlockId} {o : Nat} {v : Val}
    (hB : Mem.BFRead m bf b' o m' v) (h : MemOK m b)
    (hr : ∀ blk, m.blocks b' = some blk → blk.isObject = true ∧ o + bfCoverOff bf + bfCoverLen bf ≤ blk.size) :
    MemOK m' b ∧ ¬ ValRef b v := by
  cases hB with
  | mk hb he =>
    obtain ⟨ho, hn⟩ := hr _ hb
    refine ⟨(exposeFrags_same he (getBytes_unref h.bytes hb ho hn)).memOK h, ?_⟩
    unfold bfVal
    split <;> exact fun h => h

/-- **A bit-field write of bytes in range of an object** (`Mem.BFWrite`)
keeps `MemOK`: it writes integer bytes. -/
theorem bfWrite_ok {m m' : Mem} {bf : LeanCFrontend.Ast.BitFieldLayout} {b b' : BlockId} {o : Nat} {x : Int}
    (hB : Mem.BFWrite m bf b' o x m') (h : MemOK m b)
    (hr : ∀ blk, m.blocks b' = some blk → blk.isObject = true ∧ o + bfCoverOff bf + bfCoverLen bf ≤ blk.size) :
    MemOK m' b := by
  cases hB with
  | mk hb he hb₁ _ =>
    obtain ⟨ho, hn⟩ := hr _ hb
    have h1 := (exposeFrags_same he fun y hy =>
      getBytes_unref h.bytes hb ho hn y (Bridge.mem_of_mem_bfKept hy)).memOK h
    exact memOK_setBytes h1 hb₁ _ fun y hy => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
      exact not_byteRef_int

theorem load_ok {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b b' : BlockId} {off : Nat} {v : Val}
    (hL : Mem.Load m c al p b' off m' v) (h : MemOK m b) : MemOK m' b ∧ ¬ ValRef b v := by
  cases hL with
  | mk hR hb hD =>
    obtain ⟨blk, hb', ho, hn⟩ := resolve_obj hR
    rw [hb] at hb'; cases hb'
    exact decode_ok hD (h.of_blocks (commit_blocks _ _ _)) (getBytes_unref h.bytes hb ho hn)

theorem load_obj {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b' : BlockId} {off : Nat} {v : Val}
    (hL : Mem.Load m c al p b' off m' v) : ∃ blk, m.blocks b' = some blk ∧ blk.isObject = true ∧ off + c.size ≤ blk.size := by
  cases hL with
  | mk hR hb _ => exact resolve_obj hR

theorem loadChar_ok {m m' : Mem} {sg : Bool} {al : Nat} {p : Ptr} {b b' : BlockId} {off : Nat} {v : Val}
    (hL : Mem.LoadChar m sg al p b' off m' v) (h : MemOK m b) : MemOK m' b ∧ ¬ ValRef b v := by
  cases hL with
  | load hl _ => exact load_ok hl h
  | regLike hl _ _ => exact load_ok hl h
  | undef hl _ _ => exact load_ok hl h
  | @pick blk m₁ x hl hb _ _ =>
    obtain ⟨h1, -⟩ := load_ok hl h
    obtain ⟨blk₁, hb₁, ho₁, hs₁⟩ := load_obj hl
    rw [hb] at hb₁; cases hb₁
    refine ⟨memOK_update h1 h hb rfl rfl (fun _ => ⟨rfl, rfl⟩) fun ho i hi =>
      setBytes_contents_unref (by simp [not_byteRef_int]) (h.bytes _ _ i hb ho hi), fun h => h⟩


theorem fillUndef_mem : ∀ {bs : List AByte} {xs : List (BitVec 8)} {y : AByte}, y ∈ Mem.fillUndef bs xs →
    y ∈ bs ∨ ∃ v, y = .int v
  | .undef :: bs, x :: xs, y, h => by
    simp only [Mem.fillUndef, List.mem_cons] at h
    rcases h with rfl | h
    · exact .inr ⟨x, rfl⟩
    · rcases fillUndef_mem h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr h
  | .int v :: bs, x :: xs, y, h => by
    simp only [Mem.fillUndef, List.mem_cons] at h
    rcases h with rfl | h
    · exact .inl (List.mem_cons_self ..)
    · rcases fillUndef_mem h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr h
  | .frag p i :: bs, x :: xs, y, h => by
    simp only [Mem.fillUndef, List.mem_cons] at h
    rcases h with rfl | h
    · exact .inl (List.mem_cons_self ..)
    · rcases fillUndef_mem h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr h
  | [], x :: xs, y, h => by simp [Mem.fillUndef] at h
  | b :: bs, [], y, h => by simp only [Mem.fillUndef] at h; exact .inl h
  | [], [], y, h => by simp [Mem.fillUndef] at h

theorem pickAt_ok {m m' : Mem} {b b' : BlockId} {off : Nat} {xs : List (BitVec 8)} (hP : Mem.PickAt m b' off xs m')
    (h : MemOK m b) (hn : ∀ blk, m.blocks b' = some blk → blk.isObject = true ∧ off + xs.length ≤ blk.size) :
    MemOK m' b := by
  cases hP with
  | mk hb _ _ _ =>
    obtain ⟨ho, hs⟩ := hn _ hb
    refine memOK_setBytes h hb off fun y hy => ?_
    rcases fillUndef_mem hy with hy | ⟨v, rfl⟩
    · exact getBytes_unref h.bytes hb ho hs y hy
    · exact not_byteRef_int

theorem loadV_ok {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b b' : BlockId} {off : Nat} {v : Val}
    (hL : Mem.LoadV m c al p b' off m' v) (h : MemOK m b) : MemOK m' b ∧ ¬ ValRef b v := by
  cases hL with
  | char hc => exact loadChar_ok hc h
  | wide _ hl hx hp hl' =>
    obtain ⟨blk, hb, ho, hs⟩ := load_obj hl
    refine load_ok hl' (pickAt_ok hp h fun blk' hb' => ?_)
    rw [hb] at hb'; cases hb'; exact ⟨ho, by omega⟩
  | other _ hl _ => exact load_ok hl h

theorem loadAt_ok {ch : LoadKind} {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b b' : BlockId} {off : Nat} {v : Val}
    (hL : LoadAt ch m c al p b' off m' v) (h : MemOK m b) : MemOK m' b ∧ ¬ ValRef b v := by
  cases ch
  case plain => exact load_ok hL h
  case fnPtr =>
    rcases hL.fnPtr_cases with hL | hL
    · exact loadV_ok hL h
    · exact load_ok hL h
  all_goals exact loadV_ok hL h

/-! ### Other operations -/

theorem setAt_ok {m : Mem} {b b' : BlockId} {off : Nat} {bs : List AByte} (h : MemOK m b)
    (hbs : ∀ x ∈ bs, ¬ ByteRef b x) : MemOK (m.setAt b' off bs) b := by
  unfold Mem.setAt
  split
  · next blk hb => exact memOK_setBytes h hb off hbs
  · exact h

theorem setLive_ok {m : Mem} {b b' : BlockId} {off : Nat} {x : Bool} (h : MemOK m b) : MemOK (m.setLive b' off x) b :=
  ⟨h.1, h.2, h.3⟩

theorem commitAdd_blocks (m : Mem) (p : Ptr) (k : Int) : (m.commitAdd p k).blocks = m.blocks := by
  unfold Mem.commitAdd; split
  · rfl
  · exact commit_blocks _ _ _

theorem sameObj_blocks {m m' : Mem} {p q : Ptr} {b : BlockId} {o₁ o₂ : Nat} (h : Mem.SameObj m p q m' b o₁ o₂) :
    m'.blocks = m.blocks := by
  cases h <;> simp [Mem.link]

theorem zeroPick_blocks {m m' : Mem} {ok p b} (h : Mem.ZeroPick m ok p b m') : m'.blocks = m.blocks := by
  cases h <;> simp

theorem ptrAdd_unref {m : Mem} {p q : Ptr} {k : Int} {b : BlockId} (h : Mem.PtrAdd m p k q) (hp : ¬ Mem.PtrBlock p b) :
    ¬ Mem.PtrBlock q b := by
  intro hq; apply hp
  cases h with
  | blk => rcases hq with ⟨_, _, e⟩ | ⟨_, _, _, _, e, _⟩ <;> cases e; exact .inl ⟨_, _, rfl⟩
  | ambZero => exact hq
  | ambUp => rcases hq with ⟨_, _, e⟩ | ⟨_, _, _, _, e, _⟩ <;> cases e; exact .inr ⟨_, _, _, _, rfl, .inr rfl⟩
  | ambDown => rcases hq with ⟨_, _, e⟩ | ⟨_, _, _, _, e, _⟩ <;> cases e; exact .inr ⟨_, _, _, _, rfl, .inl rfl⟩

/-- A new object block. -/
theorem alloc_ok {m : Mem} {b : BlockId} (h : MemOK m b) (n al : Nat) (ty : DeclTy) (w : Bool) (o : Owner) (rl : Bool) :
    MemOK (m.alloc n al ty (.object w) o rl).1 b where
  bytes b' blk i h1 ho hi := by
    simp only [Mem.alloc, Mem.update] at h1
    split at h1
    · cases h1; exact not_byteRef_undef
    · exact h.bytes b' blk i h1 ho hi
  flags blk h1 := by
    simp only [Mem.alloc, Mem.update] at h1
    split at h1
    · cases h1; exact ⟨rfl, rfl⟩
    · exact h.flags blk h1
  small b' blk h1 ho := by
    simp only [Mem.alloc, Mem.update] at h1
    split at h1
    · cases h1; simp [Block.isObject] at ho
    · exact h.small b' blk h1 ho

theorem free_ok {m : Mem} {b b' : BlockId} {blk : Block} (h : MemOK m b) (hb : m.blocks b' = some blk) :
    MemOK (m.free b' blk) b := by
  have := memOK_update (blk' := { blk with alive := false, died := some m.clock }) h h hb rfl rfl
    (fun _ => ⟨rfl, rfl⟩) fun ho i hi => h.bytes b' blk i hb ho hi
  exact ⟨this.1, this.2, this.3⟩

theorem freeAll_ok {b : BlockId} : ∀ {m : Mem} (bs : List BlockId), MemOK m b → MemOK (m.freeAll bs) b
  | m, [], h => h
  | m, b' :: bs, h => by
    simp only [Mem.freeAll]
    split
    · next blk hb => exact freeAll_ok bs (free_ok h hb)
    · exact freeAll_ok bs h

theorem allocDyn_ok {m : Mem} {b : BlockId} (h : MemOK m b) (n : Int) (w : Bool) (ty : DeclTy) :
    MemOK (IR.allocDyn m n (.object w) ty).1 b :=
  alloc_ok h _ _ _ _ _ _

theorem vaInstall_ok {b : BlockId} : ∀ {m : Mem} (R O : BlockId) (l : List VaSlot),
    (∀ x ∈ l, ∀ y ∈ x.bytes, ¬ ByteRef b y) → MemOK m b → MemOK (m.vaInstall R O l) b
  | m, R, O, [], _, h => h
  | m, R, O, x :: l, hl, h => by
    simp only [Mem.vaInstall]
    refine vaInstall_ok R O l (fun y hy => hl y (List.mem_cons_of_mem _ hy)) ?_
    have h1 := setAt_ok (b' := (match x.place with
              | VaPlace.reg o => (R, o)
              | VaPlace.ovf o => (O, o)).fst) (off := (match x.place with
              | VaPlace.reg o => (R, o)
              | VaPlace.ovf o => (O, o)).snd) h (hl x (List.mem_cons_self ..))
    exact ⟨h1.1, h1.2, h1.3⟩

theorem vaLayout_bytes {T : LeanCFrontend.Target} {b : BlockId} : ∀ {gp fp o : Nat} {xs : List VaArg} {l : List VaSlot} {n : Nat},
    vaLayout T gp fp o xs = some (l, n) → (∀ x ∈ xs, ¬ ValRef b x.val) → ∀ x ∈ l, ∀ y ∈ x.bytes, ¬ ByteRef b y
  | _, _, _, [], l, n, h, _ => by simp only [vaLayout, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; simp
  | gp, fp, o, a :: xs, l, n, h, hx => by
    simp only [vaLayout] at h
    split at h
    · split at h
      · next bs he =>
        obtain ⟨⟨r, n'⟩, hr, e⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        intro x hxm y hy
        rcases List.mem_cons.1 hxm with rfl | hxm
        · exact encode_unref (hx a (List.mem_cons_self ..)) he y hy
        · exact vaLayout_bytes hr (fun z hz => hx z (List.mem_cons_of_mem _ hz)) x hxm y hy
      · cases h
    · cases h

theorem vaEntry_ok {T : LeanCFrontend.Target} {u : Nat} {va : Option (Nat × Nat × Nat)} {tys : List LeanCFrontend.Ast.CType}
    {vs : List Val} {m : Mem} {bs : List BlockId} {vf : Option VaFrame} {bs' : List BlockId} {m' : Mem} {b : BlockId}
    (hE : VaEntry T u va tys vs m bs vf bs' m') (h : MemOK m b) (hv : ∀ v ∈ vs, ¬ ValRef b v) : MemOK m' b := by
  cases hE with
  | plain => exact h
  | va hl _ =>
    refine vaInstall_ok _ _ _ (vaLayout_bytes hl ?_) ?_
    · intro x hx
      simp only [vaArgsOf, List.mem_map] at hx
      obtain ⟨⟨t, v⟩, hm, rfl⟩ := hx
      exact hv v (List.of_mem_zip hm).2
    · exact alloc_ok (alloc_ok h _ _ _ _ _ _) _ _ _ _ _ _


/-! ### `va_list` reads -/

theorem vaPtrField_ok {m m' : Mem} {bs : List AByte} {q : Ptr} {b : BlockId} (hF : VaPtrField m bs m' q)
    (h : MemOK m b) (hbs : ∀ x ∈ bs, ¬ ByteRef b x) : MemOK m' b ∧ ¬ Mem.PtrBlock q b := by
  cases hF with
  | dec hd => exact decode_ok hd h hbs
  | none => exact ⟨h, not_ptrBlock_addr⟩

theorem getBytes_sub {m : Mem} {b b' : BlockId} {blk : Block} (h : Bytes m b) (hb : m.blocks b' = some blk)
    (ho : blk.isObject = true) {off n k j : Nat} (hn : off + n ≤ blk.size) (hk : k + j ≤ n) :
    ∀ x ∈ Mem.getBytes blk (off + k) j, ¬ ByteRef b x :=
  getBytes_unref h hb ho (by omega)

theorem vaListGet_ok {m m' : Mem} {p : Ptr} {b b' : BlockId} {off gp : Nat} {ovf reg : Ptr}
    (hG : VaListGet m p b' off m' gp ovf reg) (h : MemOK m b) :
    MemOK m' b ∧ ¬ Mem.PtrBlock ovf b ∧ ¬ Mem.PtrBlock reg b := by
  cases hG with
  | mk hR hb hd h₁ h₂ =>
    obtain ⟨blk, hb', ho, hn⟩ := resolve_obj hR
    rw [hb] at hb'; cases hb'
    have hc := h.of_blocks (commit_blocks m p true)
    obtain ⟨hm₁, -⟩ := decode_ok hd hc (getBytes_unref h.bytes hb ho (by simp [vaListSize] at hn ⊢; omega))
    obtain ⟨hm₂, ho'⟩ := vaPtrField_ok h₁ hm₁ (getBytes_sub h.bytes hb ho (k := 8) (j := 8) hn (by simp [vaListSize]))
    obtain ⟨hm₃, hr⟩ := vaPtrField_ok h₂ hm₂ (getBytes_sub h.bytes hb ho (k := 16) (j := 8) hn (by simp [vaListSize]))
    exact ⟨hm₃, ho', hr⟩

theorem vaListGetFp_ok {m m' : Mem} {p : Ptr} {b b' : BlockId} {off fo : Nat} {ovf reg : Ptr}
    (hG : VaListGetFp m p b' off m' fo ovf reg) (h : MemOK m b) :
    MemOK m' b ∧ ¬ Mem.PtrBlock ovf b ∧ ¬ Mem.PtrBlock reg b := by
  cases hG with
  | mk hR hb hd h₁ h₂ =>
    obtain ⟨blk, hb', ho, hn⟩ := resolve_obj hR
    rw [hb] at hb'; cases hb'
    have hc := h.of_blocks (commit_blocks m p true)
    obtain ⟨hm₁, -⟩ := decode_ok hd hc (getBytes_sub h.bytes hb ho (k := 4) (j := 4) hn (by simp [vaListSize]))
    obtain ⟨hm₂, ho'⟩ := vaPtrField_ok h₁ hm₁ (getBytes_sub h.bytes hb ho (k := 8) (j := 8) hn (by simp [vaListSize]))
    obtain ⟨hm₃, hr⟩ := vaPtrField_ok h₂ hm₂ (getBytes_sub h.bytes hb ho (k := 16) (j := 8) hn (by simp [vaListSize]))
    exact ⟨hm₃, ho', hr⟩

theorem vaCursor_ne {m : Mem} {p : Ptr} {bo : BlockId} {oo : Nat} {b : BlockId} (hC : VaCursor m p bo oo)
    (hp : ¬ Mem.PtrBlock p b) : bo ≠ b := by
  rintro rfl
  apply hp
  cases hC with
  | blk e => exact ptrBlock_norm (m := m) (by rw [e]; exact .inl ⟨_, _, rfl⟩)
  | ambLo e => exact ptrBlock_norm (m := m) (by rw [e]; exact .inr ⟨_, _, _, _, rfl, .inl rfl⟩)
  | ambHi e => exact ptrBlock_norm (m := m) (by rw [e]; exact .inr ⟨_, _, _, _, rfl, .inr rfl⟩)

theorem vaOvfNext_ok {m m' : Mem} {bo : BlockId} {o : Nat} {np : Ptr} {b : BlockId} (hN : VaOvfNext m bo o m' np)
    (h : MemOK m b) (hne : bo ≠ b) : MemOK m' b ∧ ¬ Mem.PtrBlock np b := by
  cases hN with
  | inBlock =>
    refine ⟨h, ?_⟩
    rintro (⟨_, _, e⟩ | ⟨_, _, _, _, e, _⟩) <;> cases e; exact hne rfl
  | past _ _ hr => exact ⟨(reveal_same hr).memOK h, not_ptrBlock_addr⟩

theorem ptrFrags_unref {p : Ptr} {b : BlockId} (hp : ¬ Mem.PtrBlock p b) : ∀ x ∈ ptrFrags p, ¬ ByteRef b x := by
  intro x hx
  simp only [ptrFrags, List.mem_map, List.mem_range] at hx
  obtain ⟨i, -, rfl⟩ := hx
  exact hp

/-! ### Volatile events and the ABI -/

theorem volVal_ok {m m' : Mem} {t : Sty} {v : Val} {x : BitVec t.width} {b : BlockId} (hV : VolVal m t v m' x)
    (h : MemOK m b) : MemOK m' b := by
  cases hV with
  | ptr _ hr _ => exact (revealPtr_same hr).memOK h
  | _ => exact h

theorem toAbi_ok {m m' : Mem} {t : Sty} {v : Val} {a : AbiVal} {b : BlockId} (hT : Cfg.ToAbi m t v m' a)
    (h : MemOK m b) (hv : ¬ ValRef b v) : MemOK m' b := by
  cases hT with
  | ptr _ hp => exact (ptrToInt_same hp fun e => hv (ptrBlock_norm e)).memOK h
  | _ => exact h

theorem toAbiList_ok {b : BlockId} {m m' : Mem} {tvs : List (Sty × Val)} {as : List AbiVal}
    (hT : Cfg.ToAbiList m tvs m' as) (h : MemOK m b) (hv : ∀ tv ∈ tvs, ¬ ValRef b tv.2) : MemOK m' b := by
  induction hT with
  | nil => exact h
  | cons ht _ ih =>
    exact ih (toAbi_ok ht h (hv _ (List.mem_cons_self ..))) fun tv h' => hv tv (List.mem_cons_of_mem _ h')

theorem toAbiRet_ok {m m' : Mem} {t : Option Sty} {v : Val} {a : Option AbiVal} {b : BlockId}
    (hT : Cfg.ToAbiRet m t v m' a) (h : MemOK m b) (hv : ¬ ValRef b v) : MemOK m' b := by
  cases hT with
  | val ht => exact toAbi_ok ht h hv
  | _ => exact h

/-- The exposure of a result returned in memory (`Cfg.RetExpose`): it runs
the bytes of a live object in range through `Mem.ExposeFrags`, none of
which refers to `b`. -/
theorem retExpose_ok {rb : Option Nat} {m m' : Mem} {v : Val} {b : BlockId} (hE : Cfg.RetExpose rb m v m')
    (h : MemOK m b) : MemOK m' b := by
  cases hE with
  | plain => exact h
  | missing => exact h
  | @expose n _ pp b' off sub blk _ _ hb _ ho hn hf =>
    refine (exposeFrags_same hf fun x hx => ?_).memOK h
    simp only [Mem.getBytes, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact h.bytes b' blk (off + i) hb ho (by omega)

/-- **The preparation of a return to the environment** (`Cfg.RetPrep`). -/
theorem retPrep_ok {rb : Option Nat} {m m' : Mem} {t : Option Sty} {v : Val} {a : Option AbiVal} {b : BlockId}
    (hT : Cfg.RetPrep rb t m v m' a) (h : MemOK m b) (hv : ¬ ValRef b v) : MemOK m' b := by
  obtain ⟨m₀, he, ht⟩ := hT
  exact toAbiRet_ok ht (retExpose_ok he h) hv

theorem ofAbi_ok {m m' : Mem} {t : AbiTy} {a : AbiVal} {v : Val} {b : BlockId} (hO : Cfg.OfAbi m t a m' v)
    (h : MemOK m b) : MemOK m' b ∧ ¬ ValRef b v := by
  cases hO with
  | int => exact ⟨h, fun h => h⟩
  | ptr hi => exact ⟨⟨h.1, h.2, h.3⟩, intToPtr_unref h.flags hi⟩
  | fnPtr hi => exact ⟨h, intToFunPtr_unref h.flags hi⟩
  | f32 => exact ⟨h, fun h => h⟩
  | f64 => exact ⟨h, fun h => h⟩

theorem ofAbiList_ok {b : BlockId} {m m' : Mem} {ts : List AbiTy} {as : List AbiVal} {vs : List Val}
    (hO : Cfg.OfAbiList m ts as m' vs) (h : MemOK m b) : MemOK m' b ∧ ∀ v ∈ vs, ¬ ValRef b v := by
  induction hO with
  | nil => exact ⟨h, fun _ h => by cases h⟩
  | cons ho _ ih =>
    obtain ⟨h1, hv⟩ := ofAbi_ok ho h
    obtain ⟨h2, hvs⟩ := ih h1
    refine ⟨h2, fun v hm => ?_⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hv
    · exact hvs v hm

theorem ofAbiRet_ok {m m' : Mem} {t : Option AbiTy} {a : Option AbiVal} {v : Val} {b : BlockId}
    (hO : Cfg.OfAbiRet m t a m' v) (h : MemOK m b) : MemOK m' b ∧ ¬ ValRef b v := by
  cases hO with
  | void => exact ⟨h, fun h => h⟩
  | val ho => exact ofAbi_ok ho h

/-! ### The environment's operations -/

theorem readOK_ok {m m' : Mem} {a : Nat} {v : BitVec 8} {b : BlockId} (hR : Mem.ReadOK m a v m') (h : MemOK m b) :
    MemOK m' b := by
  obtain ⟨b', blk, base, m₁, ⟨hb, -, ho, -, -, h1, h2⟩, he, -, hc⟩ := hR
  have h₁ := (exposeFrags_same he (by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact h.bytes b' blk _ hb ho (by omega))).memOK h
  exact (exposeClosure_same hc h₁ (by simp)).memOK h₁

/-- **The environment's operations keep `b` private**, for a block outside
`[m.next, m'.next)`, the blocks the operations' allocations take,
exposed and shared. -/
theorem envOps_ok {A : Nat → Prop} {m m' : Mem} {ops : List EnvOp} {b : BlockId} (hE : Mem.EnvOps A m ops m')
    (h : MemOK m b) (hb : b < m.next ∨ m'.next ≤ b) : MemOK m' b := by
  revert h hb
  induction hE with
  | nil => exact fun h _ => h
  | read hr _ ih =>
    intro h hb
    have h1 := readOK_ok hr h
    have := (Bridge.LiveOwner.OwnK.readOK hr).next
    refine ih h1 ?_
    rcases hb with hb | hb
    · exact .inl (Nat.lt_of_lt_of_le hb this)
    · exact .inr hb
  | write hs _ _ ih =>
    intro h hb
    obtain ⟨hb', -, ho, -, -, -, -⟩ := hs
    exact ih (memOK_setBytes h hb' _ (by simp [not_byteRef_int])) hb
  | @alloc m m₁ a n ops blk _ _ hb' _ _ hrest ih =>
    intro h hb
    have hn0 := (Bridge.LiveOwner.OwnK.envOps hrest).next
    have hn1 : (m.alloc n 1 .unknown (.object true) .envHeap false).1.next = m.next + 1 := rfl
    have hn2 : ((m.alloc n 1 .unknown (.object true) .envHeap false).1.update m.next
        { blk with addr := some a, exposed := true, shared := true }).next = m.next + 1 := rfl
    rw [hn2] at hn0
    have hne : m.next ≠ b := by
      rcases hb with hb | hb
      · exact Nat.ne_of_gt hb
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans hn0 hb))
    have h1 := alloc_ok h n 1 .unknown true .envHeap false
    refine ih ?_ (by
      rw [hn2]
      rcases hb with hb | hb
      · exact .inl (Nat.lt_succ_of_lt hb)
      · exact .inr hb)
    refine memOK_update h1 h1 hb' rfl rfl (fun e => absurd e hne) fun ho i hi => ?_
    exact h1.bytes _ blk i hb' ho hi
  | free hb' _ _ _ _ ih =>
    intro h hb
    exact ih (free_ok h hb') hb
  | output _ ih => exact ih
  | input _ ih => exact ih
  | loaderWrite _ hb' _ _ _ _ _ ih =>
    intro h hb
    exact ih (memOK_setBytes h hb' _ (by simp [not_byteRef_int])) hb
  | handoff _ _ _ ih => exact fun h hb => ih ⟨h.1, h.2, h.3⟩ hb


/-! ### Allocation and parameters -/

theorem allocSlots_ok {f : Cfg.Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ss : List SlotId}
    {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId} {b : BlockId}
    (hA : Cfg.AllocSlots f u σ m ss σ' m' bs) (h : MemOK m b) : MemOK m' b := by
  induction hA with
  | nil => exact h
  | cons _ _ _ ih => exact ih (alloc_ok h _ _ _ _ _ _)

theorem bindParams_ok {f : Cfg.Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ps : List (SlotId × Sty)}
    {vs : List Val} {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId} {b : BlockId}
    (hB : Cfg.BindParams f u σ m ps vs σ' m' bs) (h : MemOK m b) (hv : ∀ v ∈ vs, ¬ ValRef b v) : MemOK m' b := by
  induction hB with
  | nil => exact h
  | cons _ _ hI _ ih =>
    exact ih (initialise_ok hI (alloc_ok h _ _ _ _ _ _) (hv _ (List.mem_cons_self ..)))
      fun v hm => hv v (List.mem_cons_of_mem _ hm)

/-! ### Expressions -/

/-- The slot an expression is the address of, if it is one. -/
def topSlot : {t : Sty} → Expr t → Option SlotId
  | _, .slot s => some s
  | _, _ => none

/-- **An expression's value refers to `b` only if it is a temporary that
does, or the address of a symbol or slot whose block is `b`.** -/
theorem eval_unref {X : Cfg.Ctx} {ρ : Cfg.Temps} {b : BlockId} (hρ : ∀ x, ¬ ValRef b (ρ x))
    (hsym : ∀ g bb, X.sym g = some bb → bb ≠ b) :
    ∀ {t : Sty} (e : Expr t) {v : Val}, (∀ s bb, topSlot e = some s → X.slot s = some bb → bb ≠ b) →
      e.eval X ρ = some v → ¬ ValRef b v
  | _, .temp x, v, _, he => by simp only [Expr.eval, Option.some.injEq] at he; subst he; exact hρ _
  | _, .const _, v, _, he => by simp only [Expr.eval, Option.some.injEq] at he; subst he; exact fun h => h
  | _, .sym g, v, _, he => by
    simp only [Expr.eval, Option.map_eq_some_iff] at he
    obtain ⟨bb, hb, rfl⟩ := he
    rintro (⟨_, _, e⟩ | ⟨_, _, _, _, e, _⟩) <;> cases e; exact hsym g _ hb rfl
  | _, .slot s, v, hs, he => by
    simp only [Expr.eval, Option.map_eq_some_iff] at he
    obtain ⟨bb, hb, rfl⟩ := he
    rintro (⟨_, _, e⟩ | ⟨_, _, _, _, e, _⟩) <;> cases e; exact hs s _ rfl hb rfl
  | _, .null, v, _, he => by
    simp only [Expr.eval, Option.some.injEq] at he; subst he; exact not_ptrBlock_addr
  | _, .fconst (f := f) _, v, _, he => by
    simp only [Expr.eval, Option.some.injEq] at he; subst he; cases f <;> exact fun h => h
  | _, .bin .., v, _, he | _, .shift .., v, _, he => by
    simp only [Expr.eval] at he
    split at he
    · simp only [Option.map_eq_some_iff] at he; obtain ⟨_, -, rfl⟩ := he; exact fun h => h
    · cases he
  | _, .un .., v, _, he => by
    simp only [Expr.eval] at he
    split at he
    · simp only [Option.map_eq_some_iff] at he; obtain ⟨_, -, rfl⟩ := he; exact fun h => h
    · cases he
  | _, .cmp .., v, _, he => by
    simp only [Expr.eval] at he
    split at he
    · cases he; exact fun h => h
    · cases he
  | _, .lnot _, v, _, he | _, .conv _, v, _, he => by
    simp only [Expr.eval] at he
    split at he
    · cases he; exact fun h => h
    · cases he
  | _, .fneg (f := f) a, v, _, he => by
    simp only [Expr.eval, Option.bind_eq_some_iff] at he
    obtain ⟨x, -, hx⟩ := he
    cases f <;> cases x <;> simp [C.fltNeg] at hx <;> (subst hx; exact fun h => h)
  | _, .fcmp .., v, _, he => by
    simp only [Expr.eval] at he
    split at he
    · simp only [Option.map_eq_some_iff] at he; obtain ⟨_, -, rfl⟩ := he; exact fun h => h
    · cases he
  | _, .ftruth _, v, _, he => by
    simp only [Expr.eval] at he
    split at he
    · split at he
      · simp only [Option.map_eq_some_iff] at he; obtain ⟨_, -, rfl⟩ := he; exact fun h => h
      · cases he
    · cases he
  | _, .itof (f := f) _, v, _, he => by
    simp only [Expr.eval] at he
    split at he
    · cases he; cases f <;> exact fun h => h
    · cases he
  | _, .ftoi _, v, _, he => by
    simp only [Expr.eval] at he
    split at he
    · simp only [Option.map_eq_some_iff] at he; obtain ⟨_, -, rfl⟩ := he; exact fun h => h
    · cases he


/-! ### Instructions -/

open VerifiedCC.Compile.Opt (instrSlots slotsOf)

/-- The slot occurrences of an instruction through which an address may
escape: all of them but an access's own address (`accessOf`). -/
def escSlots (i : Instr) : List SlotId :=
  match Compile.Opt.accessOf i with
  | some (_, _, _, rest) => rest
  | none => instrSlots i

theorem topSlot_mem {t : Sty} {e : Expr t} {s : SlotId} (h : topSlot e = some s) : s ∈ slotsOf e := by
  cases e <;> simp [topSlot] at h; subst h; simp [slotsOf]

theorem Temps.set_unref {ρ : Cfg.Temps} {b : BlockId} (hρ : ∀ x, ¬ ValRef b (ρ x)) (x : ATemp) {v : Val}
    (hv : ¬ ValRef b v) : ∀ y, ¬ ValRef b (ρ.set x v y) := by
  intro y; simp only [Cfg.Temps.set]; split
  · exact hv
  · exact hρ y

theorem zeroPad_mem {pad : List Nat} {bs : List AByte} {y : AByte} (h : y ∈ zeroPad pad bs) :
    y ∈ bs ∨ y = .int 0 := by
  simp only [zeroPad, List.mem_mapIdx] at h
  obtain ⟨i, hi, e⟩ := h
  split at e
  · exact .inr e.symm
  · exact .inl (e ▸ List.getElem_mem hi)

theorem escSlots_store {t : Sty} {p : Expr .ptr} {v : Expr t} {al : Nat} : ∀ s ∈ slotsOf v, s ∈ escSlots (.store p v al) := by
  intro s hs
  unfold escSlots Compile.Opt.accessOf
  cases p <;> simp [instrSlots, hs]

theorem escSlots_init {t : Sty} {p : Expr .ptr} {v : Expr t} {al : Nat} : ∀ s ∈ slotsOf v, s ∈ escSlots (.init p v al) := by
  intro s hs
  unfold escSlots Compile.Opt.accessOf
  cases p <;> simp [instrSlots, hs]

/-- The context's facts about `b`: no symbol's block, and no `va` area. -/
structure CtxOK (X : Cfg.Ctx) (b : BlockId) : Prop where
  sym : ∀ g bb, X.sym g = some bb → bb ≠ b
  va : ∀ vf, X.va = some vf → vf.reg ≠ b ∧ vf.ovf ≠ b

/-- **An instruction keeps `b` private** where no slot occurrence through
which an address may escape (`escSlots`) is `b`'s: the memory keeps
`MemOK b`, and no temporary comes to refer to `b`. -/
theorem instr_ok {X : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {i : Instr} {m m' : Mem} {b : BlockId}
    (hI : InstrStep X ρ i m ρ' m') (h : MemOK m b) (hρ : ∀ x, ¬ ValRef b (ρ x)) (hX : CtxOK X b)
    (hesc : ∀ s ∈ escSlots i, ∀ bb, X.slot s = some bb → bb ≠ b) :
    MemOK m' b ∧ ∀ x, ¬ ValRef b (ρ' x) := by
  have ev : ∀ {t : Sty} (e : Expr t) {v : Val}, (∀ s ∈ slotsOf e, s ∈ escSlots i) → e.eval X ρ = some v →
      ¬ ValRef b v := by
    intro t e v hs he
    exact eval_unref hρ hX.sym e (fun s bb ht hb => hesc s (hs s (topSlot_mem ht)) bb hb) he
  have pv : ∀ (e : Expr .ptr) {q : Ptr}, (∀ s ∈ slotsOf e, s ∈ escSlots i) → e.eval X ρ = some (.ptr q) →
      ¬ Mem.PtrBlock q b := by
    intro e q hs he
    exact ev e hs he
  have pn : ∀ {q : Ptr}, ¬ Mem.PtrBlock q b → ¬ Mem.PtrBlock (m.norm q) b := fun hq h => hq (ptrBlock_norm h)
  cases hI with
  | set he => exact ⟨h, Temps.set_unref hρ _ (ev _ (fun s hs => by simpa [escSlots, Compile.Opt.accessOf, instrSlots] using hs) he)⟩
  | load _ hL _ =>
    obtain ⟨h1, hv⟩ := loadAt_ok hL h
    exact ⟨h1, Temps.set_unref hρ _ hv⟩
  | store _ he hS _ => exact ⟨store_ok hS h (ev _ escSlots_store he), hρ⟩
  | init _ he hS _ _ => exact ⟨initialise_ok hS h (ev _ escSlots_init he), hρ⟩
  | ptrAdd hp _ _ hA =>
    have hq := pv _ (fun s hs => by simp [escSlots, Compile.Opt.accessOf, instrSlots, hs]) hp
    exact ⟨h.of_blocks (commitAdd_blocks _ _ _), Temps.set_unref hρ _ (ptrAdd_unref hA (pn hq))⟩
  | ptrEq => exact ⟨⟨h.1, h.2, h.3⟩, Temps.set_unref hρ _ fun h => h⟩
  | ptrRel _ _ _ hS => exact ⟨h.of_blocks (sameObj_blocks hS), Temps.set_unref hρ _ fun h => h⟩
  | ptrDiff _ _ hS => exact ⟨h.of_blocks (sameObj_blocks hS), Temps.set_unref hρ _ fun h => h⟩
  | ptrToInt hp _ hP _ =>
    have hq := pv _ (fun s hs => by simp [escSlots, Compile.Opt.accessOf, instrSlots, hs]) hp
    exact ⟨(ptrToInt_same hP (pn hq)).memOK h, Temps.set_unref hρ _ fun h => h⟩
  | intToPtr _ hi => exact ⟨⟨h.1, h.2, h.3⟩, Temps.set_unref hρ _ (intToPtr_unref h.flags hi)⟩
  | ptrTruth => exact ⟨h, Temps.set_unref hρ _ fun h => h⟩
  | @copy _ _ _ pd ps bd od bs os blkd blks n pad _ _ _ _ _ hRs hbd _ hbs =>
    obtain ⟨blk, hb', ho, hn⟩ := resolve_obj hRs
    rw [hbs] at hb'; cases hb'
    have hc : MemOK ((m.commit pd true).commit ps true) b := by
      exact h.of_blocks (by rw [commit_blocks, commit_blocks])
    refine ⟨memOK_setBytes hc (by rw [commit_blocks, commit_blocks]; exact hbd) od fun y hy => ?_, hρ⟩
    rcases zeroPad_mem hy with hy | rfl
    · exact getBytes_unref h.bytes hbs ho hn y hy
    · exact not_byteRef_int
  | copyZero _ _ hZ1 hZ2 => exact ⟨h.of_blocks ((zeroPick_blocks hZ2).trans (zeroPick_blocks hZ1)), hρ⟩
  | farith _ _ hF => exact ⟨h, Temps.set_unref hρ _ (by cases hF <;> exact fun h => h)⟩
  | fconv _ hF => exact ⟨h, Temps.set_unref hρ _ (by cases hF <;> exact fun h => h)⟩
  | ptrAddDyn hp _ _ hA =>
    have hq := pv _ (fun s hs => by simp [escSlots, Compile.Opt.accessOf, instrSlots, hs]) hp
    exact ⟨h.of_blocks (commitAdd_blocks _ _ _), Temps.set_unref hρ _ (ptrAdd_unref hA (pn hq))⟩
  | ptrDiffDyn _ _ _ hS => exact ⟨h.of_blocks (sameObj_blocks hS), Temps.set_unref hρ _ fun h => h⟩
  | aload _ hL _ =>
    obtain ⟨h1, hv⟩ := loadAt_ok hL h
    exact ⟨h1, Temps.set_unref hρ _ hv⟩
  | astore _ he hS _ =>
    exact ⟨store_ok hS h (ev _ (fun s hs => by simp [escSlots, Compile.Opt.accessOf, instrSlots, hs]) he), hρ⟩
  | armw _ he hL hap hS _ =>
    obtain ⟨h1, hv⟩ := loadAt_ok hL h
    have hy := ev _ (fun s hs => by simp [escSlots, Compile.Opt.accessOf, instrSlots, hs]) he
    refine ⟨store_ok hS h1 ?_, Temps.set_unref hρ _ hv⟩
    unfold ARmwOp.apply at hap
    split at hap <;> (try cases hap) <;> first | exact hy | exact fun h => h
  | afence | asfence => exact ⟨h, hρ⟩
  | bfload hok _ _ hR _ hB =>
    obtain ⟨blk, hb, ho, hn⟩ := resolve_obj hR
    obtain ⟨h1, hv⟩ := bfRead_ok hB (h.of_blocks (commit_blocks _ _ _)) fun blk' hb' => by
      rw [commit_blocks, hb] at hb'; cases hb'; exact ⟨ho, by have := hok.2; omega⟩
    exact ⟨h1, Temps.set_unref hρ _ hv⟩
  | bfstore hok _ _ _ hR _ _ _ hB =>
    obtain ⟨blk, hb, ho, hn⟩ := resolve_obj hR
    exact ⟨bfWrite_ok hB (h.of_blocks (commit_blocks _ _ _)) fun blk' hb' => by
      rw [commit_blocks, hb] at hb'; cases hb'; exact ⟨ho, by have := hok.2; omega⟩, hρ⟩
  | bfinit hok _ _ _ hR _ _ hB =>
    obtain ⟨blk, hb, ho, hn⟩ := resolve_obj hR
    exact ⟨bfWrite_ok hB (h.of_blocks (commit_blocks _ _ _)) fun blk' hb' => by
      rw [commit_blocks, hb] at hb'; cases hb'; exact ⟨ho, by have := hok.2; omega⟩, hρ⟩
  | vaStart hva _ _ _ _ _ =>
    obtain ⟨hr, ho⟩ := hX.va _ hva
    refine ⟨setLive_ok (setAt_ok (h.of_blocks (commit_blocks _ _ _)) ?_), hρ⟩
    intro y hy
    simp only [vaListBytes, List.mem_append] at hy
    rcases hy with ((hy | hy) | hy) | hy
    · exact bytesOfInt_unref y hy
    · exact bytesOfInt_unref y hy
    · exact ptrFrags_unref (by rintro (⟨_, _, e⟩ | ⟨_, _, _, _, e, _⟩) <;> cases e; exact ho rfl) y hy
    · exact ptrFrags_unref (by rintro (⟨_, _, e⟩ | ⟨_, _, _, _, e, _⟩) <;> cases e; exact hr rfl) y hy
  | vaEnd => exact ⟨setLive_ok (h.of_blocks (commit_blocks _ _ _)), hρ⟩
  | vaCopy _ _ hRs hbs _ _ _ _ _ =>
    obtain ⟨blk, hb', ho, hn⟩ := resolve_obj hRs
    rw [hbs] at hb'; cases hb'
    refine ⟨setLive_ok (setAt_ok (h.of_blocks (by rw [commit_blocks, commit_blocks])) ?_), hρ⟩
    exact getBytes_unref h.bytes hbs ho hn
  | vaArgReg _ hp hG _ hA hL =>
    obtain ⟨h1, -, hr⟩ := vaListGet_ok hG h
    obtain ⟨h2, hv⟩ := load_ok hL (h1.of_blocks (commitAdd_blocks _ _ _))
    exact ⟨setAt_ok h2 bytesOfInt_unref, Temps.set_unref hρ _ hv⟩
  | vaArgOvf _ hp hG _ hC hL _ _ _ _ hN =>
    obtain ⟨h1, ho, -⟩ := vaListGet_ok hG h
    have hne := vaCursor_ne hC ho
    obtain ⟨h2, hv⟩ := load_ok hL (h1.of_blocks (commit_blocks _ _ _))
    obtain ⟨h3, hnp⟩ := vaOvfNext_ok hN h2 hne
    exact ⟨setAt_ok h3 (ptrFrags_unref hnp), Temps.set_unref hρ _ hv⟩
  | vaArgSse _ hp hG _ hA hL =>
    obtain ⟨h1, -, hr⟩ := vaListGetFp_ok hG h
    obtain ⟨h2, hv⟩ := load_ok hL (h1.of_blocks (commitAdd_blocks _ _ _))
    exact ⟨setAt_ok h2 bytesOfInt_unref, Temps.set_unref hρ _ hv⟩
  | vaArgSseOvf _ hp hG _ hC hL _ _ _ _ hN =>
    obtain ⟨h1, ho, -⟩ := vaListGetFp_ok hG h
    have hne := vaCursor_ne hC ho
    obtain ⟨h2, hv⟩ := load_ok hL (h1.of_blocks (commit_blocks _ _ _))
    obtain ⟨h3, hnp⟩ := vaOvfNext_ok hN h2 hne
    exact ⟨setAt_ok h3 (ptrFrags_unref hnp), Temps.set_unref hρ _ hv⟩

/-- **A volatile access keeps `b` private**, as `instr_ok`. -/
theorem vinstr_ok {X : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {i : Instr} {m m' : Mem} {ev : Event} {b : BlockId}
    (hI : VolInstrStep X ρ i m ev ρ' m') (h : MemOK m b) (hρ : ∀ x, ¬ ValRef b (ρ x)) (hX : CtxOK X b)
    (hesc : ∀ s ∈ instrSlots i, ∀ bb, X.slot s = some bb → bb ≠ b) :
    MemOK m' b ∧ ∀ x, ¬ ValRef b (ρ' x) := by
  cases hI with
  | load _ _ hL hR hV =>
    obtain ⟨h1, hv⟩ := loadAt_ok hL h
    exact ⟨volVal_ok hV ((reveal_same hR).memOK h1), Temps.set_unref hρ _ hv⟩
  | store _ he hS hR hV =>
    have hv := eval_unref hρ hX.sym _ (fun s bb ht hb => hesc s (by simp [instrSlots, topSlot_mem ht]) bb hb) he
    exact ⟨volVal_ok hV ((reveal_same hR).memOK (store_ok hS h hv)), hρ⟩

/-- **An atomic access that hits a volatile bit keeps a block private**
(`AtomVolInstrStep`), as its ordinary step does (`instr_ok`'s `aload`,
`astore` and `armw`), its reveal and its ABI values too (`volVal_ok`). -/
theorem avinstr_ok {X : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {i : Instr} {m m' : Mem} {ev : Event} {b : BlockId}
    (hI : AtomVolInstrStep X ρ i m ev ρ' m') (h : MemOK m b) (hρ : ∀ x, ¬ ValRef b (ρ x)) (hX : CtxOK X b)
    (hesc : ∀ s ∈ escSlots i, ∀ bb, X.slot s = some bb → bb ≠ b) :
    MemOK m' b ∧ ∀ x, ¬ ValRef b (ρ' x) := by
  have ev : ∀ {t : Sty} (e : Expr t) {v : Val}, (∀ s ∈ slotsOf e, s ∈ escSlots i) → e.eval X ρ = some v →
      ¬ ValRef b v := by
    intro t e v hs he
    exact eval_unref hρ hX.sym e (fun s bb ht hb => hesc s (hs s (topSlot_mem ht)) bb hb) he
  cases hI with
  | load _ hL _ hR hV =>
    obtain ⟨h1, hv⟩ := loadAt_ok hL h
    exact ⟨volVal_ok hV ((reveal_same hR).memOK h1), Temps.set_unref hρ _ hv⟩
  | store _ he hS _ hR hV =>
    have hv := ev _ (fun s hs => by simp [escSlots, Compile.Opt.accessOf, instrSlots, hs]) he
    exact ⟨volVal_ok hV ((reveal_same hR).memOK (store_ok hS h hv)), hρ⟩
  | @rmw t op x p e al o k m q y bb off m₁ v z m₂ base m₃ m₄ bits₁ m₅ bits₂ _ he hL hap hS _ hR hV₁ hV₂ =>
    obtain ⟨h1, hv⟩ := loadAt_ok hL h
    have hy := ev _ (fun s hs => by simp [escSlots, Compile.Opt.accessOf, instrSlots, hs]) he
    have hz : ¬ ValRef b z := by
      unfold ARmwOp.apply at hap
      split at hap <;> (try cases hap) <;> first | exact hy | exact fun h => h
    exact ⟨volVal_ok hV₂ (volVal_ok hV₁ ((reveal_same hR).memOK (store_ok hS h1 hz))), Temps.set_unref hρ _ hv⟩

end VerifiedCC.Proof.Opt.Priv
