/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Revcast.Main
import TrackerTheorems.Revcast.Link
import TrackerTheorems.Top.Startup
import TrackerTheorems.Says

/-!
# revcast: the link and the memory at `main`'s entry

What the proofs of `main` and `reverse` assume of the linked unit
(`MLink`, `RvLink`), computed (`link_main`): `text`, `putchar` and
`reverse` are blocks 0, 1 and 2 (`Link.lean`, `Start.lean`), `reverse`
is the unit's definition, and `putchar` has its contract in
`Common.env A`. The environment's operations before the call in, which
make no reads of modeled memory (`Libc.NoReads`), leave `main`'s
precondition (`MainPre`, `mainPre_start`): any fixed definition of
`putchar` one the calls agree with (`ExtInv`; at the actual startup none
is fixed), the blocks of `putchar` and `reverse` alive, `text`'s block
as at startup (`init_text`; private, so the environment writes none of
it, and owned by the unit, so it frees none of it: kept,
`Top.keep_after`), so holding `text`'s bytes (`TxHas`, `tx₀`), and the
next block id past the symbols'.
-/

namespace TrackerTheorems.Revcast

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast

/-- **What the proofs of `main` and `reverse` assume of the link**, in
the environment `Common.env A`. -/
theorem link_main (o : Compile.Opts) (A : Nat → Prop) : MLink (linked o) (Common.env A) 0 where
  rv := {
    target := rfl
    defn := by rfl
    compat := Linked.compatTy_none rfl
    argCompatP := Linked.compatTy_none rfl
    argCompatI := Linked.compatTy_none rfl }
  txUnit := ⟨program, staticDef "text", rfl, rfl, rfl⟩
  resolveTx := by rfl
  resolvePc := by rfl
  resolveRv := by rfl
  contract := by simp [Common.env]
  noret := by rw [funDecls_putchar]; simp [pcDecl_noreturn]
  pre := ⟨fun _ _ _ _ _ => by simp only [Common.env]; split <;> trivial⟩
  d₀ := by
    have h₀ : 0 < (linked o).units.length := by rw [linked_units]; decide
    have h₁ : (pcFty.ret :: pcFty.params).all
      (fun q => byValComplete ((linked o).comps 0) ((linked o).enums 0) q.ty) = true := by rfl
    refine ⟨(0, pcFty, false), ⟨h₀, rfl, h₁, ?_, ?_⟩, Linked.compatTy_none rfl, fun _ => ?_⟩
    · simp only [Common.env, Libc.putchar]; rintro h' t' ⟨⟩; exact ⟨rfl, rfl, rfl⟩
    · rw [funDecls_putchar]; simp only [List.mem_singleton, forall_eq, pcDecl_type]
      exact Linked.compatTy_none rfl
    · exact .cons (.inl (Linked.compatTy_none rfl)) .nil

/-- The bytes of `text` and its null. -/
def txByte (x : Nat) : BitVec 8 := BitVec.ofNat 8 ((text.map Char.toNat ++ [0]).getD x 0)

theorem txBytes_getD : ∀ x, x < 31 → txBytes.getD x .undef = .int (txByte x) := by decide

theorem txByte_val : ∀ x, x < 31 → intOfBytes true [txByte x] = tx₀ x := by decide

/-- **`main`'s precondition at its entry** (module documentation). -/
def MainPre (o : Compile.Opts) (A : Nat → Prop) (m : Mem) : Prop :=
  ExtInv (linked o) (Common.env A) 0 pcFty m ∧ PcBlock m ∧ RvBlock 0 2 m ∧ TxBlk m ∧ TxHas m tx₀ ∧ 4 ≤ m.next

/-- **`text`'s block at `main`'s entry** is the startup one (`init_text`),
kept whole, since the environment's operations before the call in,
which make no reads of modeled memory, keep a private block that the
unit owns (`Top.keep_after`): `TxBlk`, holding `tx₀`. -/
theorem text_after {o : Compile.Opts} {A : Nat → Prop} {m : Mem} {cs : List PlaceCon} {ops : List EnvOp}
    {m₁ : Mem} (hm : InitMem (linked o) m) (hok : MemOK { m with constraints := cs })
    (hops : Mem.EnvOps A { m with constraints := cs } ops m₁) (hr : Libc.NoReads ops) : TxBlk m₁ ∧ TxHas m₁ tx₀ := by
  obtain ⟨blk, hb, hi, -, hk, -, hsh, -, hcf⟩ := init_text hm
  have hb₁ := Top.keep_after hok hops hr hb (.inr ⟨hsh, Top.loaderData_none hm hb⟩) (by rw [hi.owner]; simp)
  refine ⟨⟨blk, hb₁, hi.alive, hk, hi.size, hi.vol, hsh, hcf⟩, fun x hx => ?_⟩
  rw [cellValAt_oneByte hb₁ hi.alive (by simp [Block.isObject, hk]) (by rw [hi.size]; omega) hi.vol
    (by rw [hi.contents, txBytes_getD x hx]), txByte_val x hx]

/-- **The memory at `main`'s entry**: the environment's operations on a
startup memory before the call in leave `main`'s precondition. -/
theorem mainPre_start {o : Compile.Opts} {A : Nat → Prop} {m : Mem} {cs : List PlaceCon} {ops : List EnvOp} {m₁ : Mem}
    (hm : InitMem (linked o) m) (hok : MemOK { m with constraints := cs })
    (hops : Mem.EnvOps A { m with constraints := cs } ops m₁) (hr : Libc.NoReads ops) : MainPre o A m₁ := by
  have ht := text_after hm hok hops hr
  refine ⟨Top.extInv_after hm hok hops hr,
    Top.extBlock_after hm hok hops hr (b := 1) (by rw [linked_syms]; rfl) (by rfl) (funDefs_putchar o),
    Top.defBlock_after hm hok hops hr (b := 2) (by rw [linked_syms]; rfl) (by rfl) (funDefs_rv o),
    ht.1, ht.2, ?_⟩
  have := Top.next_after hm hok hops hr; rw [blocks_eq] at this; exact this

end TrackerTheorems.Revcast
