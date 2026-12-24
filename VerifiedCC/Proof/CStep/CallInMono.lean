/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.Mem

/-!
# A call in's target survives the environment's operations (issue #487)

`CallInTarget` reads a function block's liveness, sharing, address and
kind. From a memory with `MInv`, the environment's operations
(`Mem.EnvOps`) keep each of these for every live, shared, revealed block
whose owner is not `.envHeap` (`FunKeep`, `funKeep_envOps`): reads
reveal, expose and share (they never clear a flag); writes change
contents; an allocation takes a fresh block id (`MInv.bounded`); and a
free needs a block with owner `.envHeap` (`EnvOps.free`). So a target before the operations is a target
after them (`callInTarget_envOps`, `callInTarget_envOps_block`; see
their premises).
-/

namespace VerifiedCC.Proof.CStep

open VerifiedCC.C VerifiedCC.C.Mem

/-- Every live, shared, revealed block of `m` whose owner is not `.envHeap`
is a block of `m'` with the same liveness, sharing, address, kind
and owner. -/
def FunKeep (m m' : Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → blk.owner ≠ .envHeap → blk.alive = true → blk.shared = true →
    (∃ a, blk.addr = some a) → ∃ blk', m'.blocks b = some blk' ∧ blk'.alive = true ∧ blk'.shared = true ∧
      blk'.addr = blk.addr ∧ blk'.kind = blk.kind ∧ blk'.owner = blk.owner

theorem FunKeep.refl (m : Mem) : FunKeep m m := fun _ blk h _ ha hs _ => ⟨blk, h, ha, hs, rfl, rfl, rfl⟩

theorem FunKeep.trans {m₁ m₂ m₃ : Mem} (h₁ : FunKeep m₁ m₂) (h₂ : FunKeep m₂ m₃) : FunKeep m₁ m₃ := by
  intro b blk hb ho ha hs hr
  obtain ⟨blk₂, hb₂, ha₂, hs₂, hr₂, hk₂, ho₂⟩ := h₁ b blk hb ho ha hs hr
  obtain ⟨blk₃, hb₃, ha₃, hs₃, hr₃, hk₃, ho₃⟩ := h₂ b blk₂ hb₂ (ho₂ ▸ ho) ha₂ hs₂ (hr₂ ▸ hr)
  exact ⟨blk₃, hb₃, ha₃, hs₃, hr₃.trans hr₂, hk₃.trans hk₂, ho₃.trans ho₂⟩

/-- An update of block `x` that keeps its liveness, address, kind and
owner, and does not clear its sharing. -/
theorem funKeep_update {m : Mem} {x : BlockId} {bx bx' : Block} (hx : m.blocks x = some bx)
    (ha : bx'.alive = bx.alive) (hs : bx.shared = true → bx'.shared = true) (hr : bx'.addr = bx.addr)
    (hk : bx'.kind = bx.kind) (ho : bx'.owner = bx.owner) : FunKeep m (m.update x bx') := by
  intro b blk hb _ hal hsh _
  by_cases hbx : b = x
  · subst hbx; rw [hx] at hb; cases hb
    exact ⟨bx', update_self _ _ _, ha ▸ hal, hs hsh, hr, hk, ho⟩
  · exact ⟨blk, by rw [update_ne _ _ hbx]; exact hb, hal, hsh, rfl, rfl, rfl⟩

theorem funKeep_reveal {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) : FunKeep m m' := by
  cases h with
  | known => exact FunKeep.refl m
  | @fresh blk _ hb _ hn _ =>
    intro b' blk' hb' _ hal hsh hr
    by_cases hbb : b' = b
    · subst hbb; rw [hb] at hb'; cases hb'; obtain ⟨_, ha⟩ := hr; rw [hn] at ha; cases ha
    · exact ⟨blk', by rw [update_ne _ _ hbb]; exact hb', hal, hsh, rfl, rfl, rfl⟩

theorem funKeep_expose {m m' : Mem} {b : BlockId} {a : Nat} (h : Expose m b m' a) : FunKeep m m' := by
  cases h with
  | mk hr hb => exact (funKeep_reveal hr).trans (funKeep_update hb rfl id rfl rfl rfl)

theorem funKeep_share {m m' : Mem} {b : BlockId} {a : Nat} (h : Share m b m' a) : FunKeep m m' := by
  cases h with
  | mk hr hb => exact (funKeep_reveal hr).trans (funKeep_update hb rfl (fun _ => rfl) rfl rfl rfl)

theorem funKeep_ptrToInt {m m' : Mem} {p : Ptr} {v : BitVec 64} (h : PtrToInt m p m' v) : FunKeep m m' := by
  cases h with
  | blk _ _ he => exact funKeep_expose he
  | addr => exact FunKeep.refl m
  | amb he => exact funKeep_expose he

theorem funKeep_revealDead {m m' : Mem} {p : Ptr} (h : RevealDead m p m') : FunKeep m m' := by
  cases h with
  | @fresh b _ _ blk _ hb _ hn _ =>
    intro b' blk' hb' _ hal hsh hr
    by_cases hbb : b' = b
    · subst hbb; rw [hb] at hb'; cases hb'; obtain ⟨_, ha⟩ := hr; rw [hn] at ha; cases ha
    · exact ⟨blk', by rw [update_ne _ _ hbb]; exact hb', hal, hsh, rfl, rfl, rfl⟩
  | _ => exact FunKeep.refl m

theorem funKeep_exposeFrags {m m' : Mem} {bs : List AByte} (h : ExposeFrags m bs m') : FunKeep m m' := by
  induction h with
  | nil => exact FunKeep.refl _
  | fragLive _ hp _ ih => exact (funKeep_ptrToInt hp).trans ih
  | fragDead _ hd _ ih => exact (funKeep_revealDead hd).trans ih
  | other _ _ ih => exact ih

theorem funKeep_exposeClosure {roots : List Val} {m m' : Mem} (h : ExposeClosure roots m m') :
    FunKeep m m' := by
  induction h with
  | done => exact FunKeep.refl _
  | step hs _ ih => cases hs with | mk _ _ _ hsh => exact (funKeep_share hsh).trans ih

theorem funKeep_readOK {m m' : Mem} {a : Nat} {v : BitVec 8} (h : ReadOK m a v m') : FunKeep m m' := by
  obtain ⟨_, _, _, _, -, he, -, hc⟩ := h
  exact (funKeep_exposeFrags he).trans (funKeep_exposeClosure hc)

/-- **The environment's operations keep `FunKeep`**, from a memory with the
invariant (`MInv`: an allocation takes a fresh block id). -/
theorem funKeep_envOps {A : Nat → Prop} {m m' : Mem} {ops : List EnvOp} (h : EnvOps A m ops m')
    (hw : MInv m) : FunKeep m m' := by
  induction h with
  | nil => exact FunKeep.refl _
  | @read m m₁ _ a v ops hr hrest ih =>
    exact (funKeep_readOK hr).trans (ih ((readOK_pres hr) hw).1)
  | @write m _ a v ops b blk base hs hwr hrest ih =>
    have h₁ : EnvOps A m [.write a v] (m.update b (setBytes blk (a - base) [.int v])) := .write hs hwr .nil
    exact (funKeep_update (bx' := setBytes blk (a - base) [.int v]) hs.1 rfl id rfl rfl rfl).trans
      (ih ((envOps_pres h₁) hw).1)
  | @alloc m _ a n ops blk hn ha hb hv hk hrest ih =>
    have h₁ : EnvOps A m [.alloc a n] ((m.alloc n 1 .unknown (.object true) .envHeap false).1.update m.next
        { blk with addr := some a, exposed := true, shared := true }) := .alloc hn ha hb hv hk .nil
    refine FunKeep.trans ?_ (ih ((envOps_pres h₁) hw).1)
    intro b' blk' hb' _ hal hsh _
    have hne : b' ≠ m.next := fun e => by subst e; rw [hw.bounded _ (Nat.le_refl _)] at hb'; cases hb'
    refine ⟨blk', ?_, hal, hsh, rfl, rfl, rfl⟩
    rw [update_ne _ _ hne]
    simp only [Mem.alloc, Mem.update, hne, ↓reduceIte]; exact hb'
  | @free m _ a ops b blk hb hal ho _ hrest ih =>
    have h₁ : EnvOps A m [.free a] (m.free b blk) := .free hb hal ho ‹_› .nil
    refine FunKeep.trans ?_ (ih ((envOps_pres h₁) hw).1)
    intro b' blk' hb' ho' hal' hsh' _
    by_cases hbb : b' = b
    · subst hbb; rw [hb] at hb'; cases hb'; exact absurd ho ho'
    · exact ⟨blk', by rw [free_blocks]; simp only [hbb, ↓reduceIte]; exact hb', hal', hsh', rfl, rfl, rfl⟩
  | @loaderWrite m _ s off v ops b blk h0 hb hd hal ho hwr hrest ih =>
    have h₁ : EnvOps A m [.loaderWrite s off v] (m.update b (setBytes blk off [.int v])) :=
      .loaderWrite h0 hb hd hal ho hwr .nil
    exact (funKeep_update (bx' := setBytes blk off [.int v]) hb rfl id rfl rfl rfl).trans
      (ih ((envOps_pres h₁) hw).1)
  | handoff _ _ _ ih => exact ih ⟨hw.bounded, hw.died, hw.consistent⟩
  | output _ ih => exact ih hw
  | input _ ih => exact ih hw

/-- **A call in's target before the environment's operations is one after
them** (issue #487), under `MInv` and when no block at the address has
owner `.envHeap` (for the target's block alone, see
`callInTarget_envOps_block`). -/
theorem callInTarget_envOps {L : Linked} {A : Nat → Prop} {m m₁ : Mem} {ops : List EnvOp} {fa u : Nat}
    {d : LeanCFrontend.Ast.FunctionDecl} {body : LeanCFrontend.Ast.FunctionBody}
    (hops : EnvOps A m ops m₁) (hw : MInv m)
    (hown : ∀ b blk, m.blocks b = some blk → blk.addr = some fa → blk.owner ≠ .envHeap)
    (ht : CallInTarget L m fa u d body) : CallInTarget L m₁ fa u d body := by
  obtain ⟨b, blk, f, hb, hal, hsh, hr, hk, hdef, hv⟩ := ht
  obtain ⟨blk', hb', hal', hsh', hr', hk', -⟩ :=
    funKeep_envOps hops hw b blk hb (hown b blk hb hr) hal hsh ⟨fa, hr⟩
  exact ⟨b, blk', f, hb', hal', hsh', hr'.trans hr, hk'.trans hk, hdef, hv⟩

/-- `callInTarget_envOps` for one block: from a memory with `MInv`, a
live, shared function block at `fa` whose owner is not `.envHeap`,
defining a non-variadic function, is a target at `fa` after the
environment's operations. -/
theorem callInTarget_envOps_block {L : Linked} {A : Nat → Prop} {m m₁ : Mem} {ops : List EnvOp} {fa u : Nat}
    {b : BlockId} {blk : Block} {x : String} {d : LeanCFrontend.Ast.FunctionDecl}
    {body : LeanCFrontend.Ast.FunctionBody} (hops : EnvOps A m ops m₁) (hw : MInv m)
    (hb : m.blocks b = some blk) (hal : blk.alive) (hsh : blk.shared) (hr : blk.addr = some fa)
    (hk : blk.kind = .function (some u) x) (ho : blk.owner ≠ .envHeap)
    (hdef : L.funDefIn u x = some (d, body)) (hv : d.type.variadic = false) : CallInTarget L m₁ fa u d body := by
  obtain ⟨blk', hb', hal', hsh', hr', hk', -⟩ := funKeep_envOps hops hw b blk hb ho hal hsh ⟨fa, hr⟩
  exact ⟨b, blk', x, hb', hal', hsh', hr'.trans hr, hk'.trans hk, hdef, hv⟩

end VerifiedCC.Proof.CStep
