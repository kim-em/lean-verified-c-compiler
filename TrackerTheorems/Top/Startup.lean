/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Top
import TrackerTheorems.Logic.PutcharCall
import TrackerTheorems.Logic.InitStatic

/-!
# The memory at `main`'s entry, for any link

Before it calls `main` in, the environment makes operations on a startup
memory (`C.InitMem`) with recorded comparisons `cs`, which read nothing
(`Libc.NoReads`, as `Libc.hostedTop` asks). What `main`'s proof assumes
of the memory they leave, for any link: a block they keep (`keep_after`:
one not writable, such as a function's or a read-only object's, or not
shared, such as a private static, and no loader data object, and not on
the environment's heap) is
as at startup; a symbol with no object declaration has a function's
block (`init_fn`), kept (`fnBlock_after`), for a definition
(`defBlock_after`) or an external function (`extBlock_after`); no
definition of `putchar` is fixed (`extInv_after`); and the next block id
is past the startup blocks of the symbols and string literals
(`next_after`). A definition the environment can call in to there
(`CallInTarget`: its block shared) is that of a symbol with external
linkage, when no unit object's initialiser holds an address
(`callIn_ext_after`: a static function's block is private at startup and
stays so). Each program's facts about its own objects at startup
are its own (`Top.Facts.start`).
-/

namespace TrackerTheorems.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

section
variable {L : Linked} {A : Nat → Prop} {m m₁ : Mem} {cs : List PlaceCon} {ops : List EnvOp}

/-- **A symbol's block at startup**, for a symbol with no object
declaration: its function's. -/
theorem init_fn (hm : InitMem L m) {b : Nat} {s : Sym} (hs : L.syms[b]? = some s) (hod : L.objDecls s = []) :
    ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.died = none ∧ blk.size = 1 ∧ blk.isWritable = false ∧
      blk.owner ≠ .envHeap ∧ ((∃ u f body, L.funDefs s = [(u, f, body)] ∧ blk.kind = .function (some u) s.name) ∨
        (L.funDefs s = [] ∧ blk.kind = .function none s.name)) := by
  obtain ⟨blk, hb, hi, hal, -, hd⟩ := hm.blocks b s hs
  refine ⟨blk, hb, hal, hd, ?_⟩
  cases hi with
  | fnUnit hf hk ho hsz => exact ⟨hsz, by simp [Block.isWritable, hk], by simp [ho], .inl ⟨_, _, _, hf, hk⟩⟩
  | fnEnv _ hf hk ho hsz => exact ⟨hsz, by simp [Block.isWritable, hk], by simp [ho], .inr ⟨hf, hk⟩⟩
  | objUnit hd' => unfold Linked.objDefs at hd'; rw [hod] at hd'; cases hd'
  | objEnv hd' => rw [hod] at hd'; cases hd'

/-- A startup block of a link that lists no loader data object
(`Linked.loaderObjs`) is no loader data object (`Block.loaderData`). -/
theorem loaderData_none (hm : InitMem L m) {b : Nat} {blk : Block} (hb : m.blocks b = some blk)
    (hlo : L.loaderObjs = [] := by rfl) : blk.loaderData = none :=
  (hm.loaderData b blk hb).trans (Linked.loaderDataOf_nil hlo b)

/-- **The environment's operations before the call in keep a block**
that is not writable, or not shared and no loader data object, and not
on its heap. -/
theorem keep_after (hok : MemOK { m with constraints := cs }) (he : Mem.EnvOps A { m with constraints := cs } ops m₁)
    (hr : Libc.NoReads ops) {b : Nat} {blk : Block} (hb : m.blocks b = some blk)
    (hw : blk.isWritable = false ∨ (blk.shared = false ∧ blk.loaderData = none)) (ho : blk.owner ≠ .envHeap) :
    m₁.blocks b = some blk :=
  (envOps_keep he hr hok.minv).1 b blk hb hw ho

/-- A function's block at startup, kept by the environment's operations
that read nothing. -/
theorem fnBlock_after (hm : InitMem L m) (hok : MemOK { m with constraints := cs })
    (he : Mem.EnvOps A { m with constraints := cs } ops m₁) (hr : Libc.NoReads ops) {b : Nat} {s : Sym}
    (hs : L.syms[b]? = some s) (hod : L.objDecls s = []) :
    ∃ blk, m₁.blocks b = some blk ∧ blk.alive = true ∧
      ((∃ u f body, L.funDefs s = [(u, f, body)] ∧ blk.kind = .function (some u) s.name) ∨
        (L.funDefs s = [] ∧ blk.kind = .function none s.name)) := by
  obtain ⟨blk, hb, hal, -, -, hw, ho, hk⟩ := init_fn hm hs hod
  exact ⟨blk, keep_after hok he hr hb (.inl hw) ho, hal, hk⟩

/-- **A defined function's block at `main`'s entry**: alive, of its unit. -/
theorem defBlock_after (hm : InitMem L m) (hok : MemOK { m with constraints := cs })
    (he : Mem.EnvOps A { m with constraints := cs } ops m₁) (hr : Libc.NoReads ops) {b : Nat} {s : Sym}
    (hs : L.syms[b]? = some s) (hod : L.objDecls s = []) {u : Nat} {f : FunctionDecl} {body : FunctionBody}
    (hf : L.funDefs s = [(u, f, body)]) :
    ∃ blk, m₁.blocks b = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) s.name := by
  obtain ⟨blk, hb, hal, ⟨u', f', body', hf', hk⟩ | ⟨hf', -⟩⟩ := fnBlock_after hm hok he hr hs hod
  · rw [hf] at hf'; cases hf'; exact ⟨blk, hb, hal, hk⟩
  · rw [hf] at hf'; cases hf'

/-- **An external function's block at `main`'s entry**: alive, of no
unit. -/
theorem extBlock_after (hm : InitMem L m) (hok : MemOK { m with constraints := cs })
    (he : Mem.EnvOps A { m with constraints := cs } ops m₁) (hr : Libc.NoReads ops) {b : Nat} {s : Sym}
    (hs : L.syms[b]? = some s) (hod : L.objDecls s = []) (hf : L.funDefs s = []) :
    ∃ blk, m₁.blocks b = some blk ∧ blk.alive = true ∧ blk.kind = .function none s.name := by
  obtain ⟨blk, hb, hal, ⟨u', f', body', hf', -⟩ | ⟨-, hk⟩⟩ := fnBlock_after hm hok he hr hs hod
  · rw [hf] at hf'; cases hf'
  · exact ⟨blk, hb, hal, hk⟩

/-- **No definition of `putchar` is fixed at `main`'s entry**: the
operations keep the startup memory's, none. -/
theorem extInv_after {E : EnvSpec} {u : Nat} {fty : FunType} (hm : InitMem L m)
    (hok : MemOK { m with constraints := cs }) (he : Mem.EnvOps A { m with constraints := cs } ops m₁)
    (hr : Libc.NoReads ops) : ExtInv L E u fty m₁ := fun d hd => by
  rw [(envOps_keep he hr hok.minv).2.2] at hd
  have := hm.extCalls "putchar"
  simp only at hd; rw [this] at hd; cases hd

/-- **A definition the environment can call in to at `main`'s entry**
is that of a symbol with external linkage, when no unit object's
initialiser holds an address: the operations keep function blocks with
their sharing (`envOps_fnBlock`), the startup's function blocks are its
symbols', and a static function's is private (`init_private`). -/
theorem callIn_ext_after (hm : InitMem L m) (hna : noInitAddrs L = true)
    (he : Mem.EnvOps A { m with constraints := cs } ops m₁) (hr : Libc.NoReads ops) {fa u : Nat} {d : FunctionDecl}
    {body : FunctionBody} (ht : CallInTarget L m₁ fa u d body) :
    ∃ s ∈ L.syms, s.unit = none ∧ L.funDefIn u s.name = some (d, body) := by
  obtain ⟨b, blk', f, hb', -, hsh', -, hk', hdef, -⟩ := ht
  obtain ⟨blk, hb, hk, hsh⟩ := envOps_fnBlock he hr b blk' hb' (by simp [Block.isObject, hk'])
  rw [hk'] at hk
  rw [← hsh] at hsh'
  simp only at hb
  by_cases h1 : b < L.syms.length
  · obtain ⟨blk₀, hb₀, hi, -⟩ := hm.blocks b _ (List.getElem?_eq_getElem h1)
    rw [hb] at hb₀; cases hb₀
    have hs : L.syms[b]? = some L.syms[b] := List.getElem?_eq_getElem h1
    cases hi with
    | fnUnit _ hkd ho =>
      rw [hk] at hkd; cases hkd
      refine ⟨L.syms[b], List.getElem_mem h1, ?_, hdef⟩
      cases e : L.syms[b].unit with
      | none => rfl
      | some _ =>
        have := (init_private hm hna hs (by simp [e]) hb ho).1
        rw [this] at hsh'; cases hsh'
    | fnEnv _ _ hkd => rw [hk] at hkd; cases hkd
    | objUnit _ _ _ _ _ hkd => rw [hk] at hkd; cases hkd
    | objEnv _ _ _ _ _ hkd => rw [hk] at hkd; cases hkd
  · exfalso
    by_cases h2 : b < L.syms.length + L.strs.length
    · obtain ⟨blk₀, hb₀, hsb, -⟩ := hm.strs (b - L.syms.length) _ (List.getElem?_eq_getElem (by bomega))
      rw [show L.syms.length + (b - L.syms.length) = b by bomega, hb] at hb₀; cases hb₀
      rw [hsb.kind] at hk; cases hk
    · by_cases h3 : b < m.next
      · obtain ⟨blk₀, hb₀, hes⟩ := hm.envStatic b (by bomega) h3
        rw [hb] at hb₀; cases hb₀
        have := hes.1; simp [Block.isObject, hk] at this
      · rw [hm.noOther b (by bomega)] at hb; cases hb

/-- **The next block id at `main`'s entry** is past the startup blocks
of the symbols and string literals. -/
theorem next_after (hm : InitMem L m) (hok : MemOK { m with constraints := cs })
    (he : Mem.EnvOps A { m with constraints := cs } ops m₁) (hr : Libc.NoReads ops) :
    L.syms.length + L.strs.length ≤ m₁.next :=
  Nat.le_trans hm.next (envOps_keep he hr hok.minv).2.1

end

end TrackerTheorems.Top
