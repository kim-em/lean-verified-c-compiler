/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Putchar
import VerifiedCCSpec.C.Libc.Stdio

/-!
# Waiting in an output call

The steps of the waiting state of a pending call whose contract admits
only the responses of an output call (`printf`, `puts`, `fputs`:
`Libc.OutResp`, an `envStep` or an `extRet`), in a closed memory whose
admitted reads are settled and with no `_Noreturn` declaration of the
function linked (the premises of `step_outWait`): the environment idles,
breaks its contract, makes a partial response (`envStep`), the call
staying pending with the response in its history, or returns
(`step_outWait`).

A response's operations are outputs and reads (`Libc.OutOps`) of the
addresses `R` the contract admits. A read of a fragment exposes the normalized pointer
(`Mem.ExposeFrags`): a live block pointer's block is revealed and
exposed (`Mem.PtrToInt`, which leaves an address such as `.addr 0`
alone); a non-live one is judged by `Mem.RevealDead`, which may record
the address of a dead block without exposing it, or leave the memory
as it was (`RevealDead.other`, for instance an unresolved `.amb`). The
revealing constructors may change the memory or have no placement
(`Step.envPlaceUB`). The read-specific placement premise of
docs/design/TRACKER-THEOREMS.md section 10.2 is `ReadsSettled`: every
shared byte at an address of `R` is no fragment, or a fragment of a
pointer whose blocks already have addresses and, if alive, are exposed
(as `stdout`'s stream pointer may be at startup). `NoFragsAt`, no
fragment at all, is a sufficient condition. With `ReadsSettled`, in a closed memory
(`Mem.EnvClosed`), the operations leave the memory as it was
(`envOps_outOps`), and no response reaches the placement fallback
(`not_placeFail_outOps`). `Mem.EnvClosed` at the yield is not enough
on its own (section 10.2): a fragment of a pointer to a block not yet
revealed, read as an integer, reveals and exposes it.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- **A pointer whose blocks are settled**: each block it may designate
(`Mem.PtrBlock`) has an address, and if alive is exposed. Exposing it
(`Mem.PtrToInt`) or revealing it dead (`Mem.RevealDead`) then changes
nothing. -/
def FragSettled (m : Mem) (q : Ptr) : Prop :=
  ∀ b blk, Mem.PtrBlock q b → m.blocks b = some blk → (∃ a, blk.addr = some a) ∧ (blk.alive = true → blk.exposed = true)

/-- A byte that is no pointer fragment, or a fragment of a pointer whose
blocks are settled (`FragSettled`). -/
def SettledByte (m : Mem) (x : AByte) : Prop := ∀ p i, x = .frag p i → FragSettled m (m.norm p)

/-- **Every shared byte at an address `R` admits is settled** in `m`
(`SettledByte`, module documentation): the read-specific placement
premise. A byte that is no fragment is settled (`NoFragsAt`), and so is
a fragment of `stdout`'s stream pointer whose pointee is already placed
and exposed. -/
def ReadsSettled (m : Mem) (R : Nat → Prop) : Prop :=
  ∀ a b blk base, R a → m.SharedAt a b blk base → SettledByte m (blk.contents (a - base))

/-- **No shared byte at an address `R` admits is a pointer fragment**
in `m`: a sufficient condition for `ReadsSettled`. -/
def NoFragsAt (m : Mem) (R : Nat → Prop) : Prop :=
  ∀ a b blk base, R a → m.SharedAt a b blk base → ∀ p i, blk.contents (a - base) ≠ .frag p i

theorem NoFragsAt.settled {m : Mem} {R : Nat → Prop} (h : NoFragsAt m R) : ReadsSettled m R :=
  fun a b blk base ha hs p i hx => absurd hx (h a b blk base ha hs p i)

theorem ReadsSettled.mono {m : Mem} {R R' : Nat → Prop} (h : ReadsSettled m R) (hR : ∀ x, R' x → R x) :
    ReadsSettled m R' :=
  fun a b blk base ha => h a b blk base (hR a ha)

/-- In a closed memory, sharing what the environment reaches already
changes nothing. -/
theorem exposeClosure_nil_eq {m m' : Mem} (hcl : m.EnvClosed) (h : m.ExposeClosure [] m') : m' = m :=
  exposeClosure_ints (vs := []) (by simp) hcl h

theorem update_same {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) : m.update b blk = m := by
  cases m
  simp only [Mem.update, Mem.mk.injEq, and_true]
  funext b'
  split <;> simp_all

theorem update_exposed {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk)
    (hx : blk.exposed = true) : m.update b { blk with exposed := true } = m := by
  have : ({ blk with exposed := true } : Block) = blk := by cases blk; subst hx; rfl
  rw [this]; exact update_same hb

/-- Exposing a settled block changes nothing. -/
theorem expose_settled {m m' : Mem} {b : BlockId} {a : Nat} (hs : ∀ blk, m.blocks b = some blk →
    (∃ a, blk.addr = some a) ∧ (blk.alive = true → blk.exposed = true)) (h : m.Expose b m' a) : m' = m := by
  cases h with
  | mk hr hb =>
    cases hr with
    | known hb' hal _ =>
      rw [hb] at hb'; cases hb'
      exact update_exposed hb ((hs _ hb).2 hal)
    | fresh hb' _ hna _ =>
      obtain ⟨⟨_, ha⟩, -⟩ := hs _ hb'
      rw [hna] at ha; cases ha

/-- **Exposing the fragments of a settled byte changes nothing.** -/
theorem exposeFrags_single_eq {m m₁ : Mem} {x : AByte} (hx : SettledByte m x) (h : m.ExposeFrags [x] m₁) :
    m₁ = m := by
  cases h with
  | @fragLive _ _ _ p i _ v _ hpi hr =>
    cases hr
    have hs := hx _ _ rfl
    generalize m.norm p = q at hs hpi
    cases hpi with
    | blk _ _ he => exact expose_settled (fun blk hb => hs _ blk (.inl ⟨_, _, rfl⟩) hb) he
    | addr => rfl
    | amb he => exact expose_settled (fun blk hb => hs _ blk (.inr ⟨_, _, _, _, rfl, .inr rfl⟩) hb) he
  | @fragDead _ _ _ p i _ _ hrd hr =>
    cases hr
    have hs := hx _ _ rfl
    generalize m.norm p = q at hs hrd
    cases hrd with
    | known => rfl
    | fresh hb _ hna =>
      obtain ⟨⟨_, ha⟩, -⟩ := hs _ _ (.inl ⟨_, _, rfl⟩) hb
      rw [hna] at ha; cases ha
    | none => rfl
    | other => rfl
  | other _ h => cases h; rfl

/-- **The fragments of a settled byte can be exposed**, where a live
one points within or one past its block (`Mem.FragsInBlock`, the premise of
`EnvPlaceFail.readExpose`). -/
theorem exposeFrags_settled_exists {m : Mem} {x : AByte} (hx : SettledByte m x) (hin : m.FragsInBlock [x]) :
    ∃ m₁, m.ExposeFrags [x] m₁ := by
  by_cases hf : ∃ p i, x = .frag p i
  · obtain ⟨p, i, rfl⟩ := hf
    have hs := hx _ _ rfl
    by_cases hl : m.LivePtr (m.norm p)
    · have hpi := hin p i (by simp) hl
      obtain ⟨v, hv⟩ : ∃ v, m.PtrToInt (m.norm p) m v := by
        generalize m.norm p = q at hs hl hpi
        cases q with
        | blk b off sb =>
          obtain ⟨blk, hb, hal⟩ := hl
          obtain ⟨blk', hb', hoff⟩ := hpi
          rw [hb] at hb'; cases hb'
          obtain ⟨⟨a, ha⟩, hx'⟩ := hs b blk (.inl ⟨_, _, rfl⟩) hb
          have := Mem.PtrToInt.blk (m := m) (s := sb) hb hoff (.mk (.known hb hal ha) hb)
          rw [update_exposed hb (hx' hal)] at this
          exact ⟨_, this⟩
        | addr a => exact ⟨_, .addr⟩
        | amb b₁ b₂ j sb =>
          obtain ⟨blk, hb, hal⟩ := hl
          obtain ⟨⟨a, ha⟩, hx'⟩ := hs b₂ blk (.inr ⟨_, _, _, _, rfl, .inr rfl⟩) hb
          have := Mem.PtrToInt.amb (m := m) (b₁ := b₁) (i := j) (s := sb) (.mk (.known hb hal ha) hb)
          rw [update_exposed hb (hx' hal)] at this
          exact ⟨_, this⟩
      exact ⟨m, .fragLive hl hv .nil⟩
    · have hrd : m.RevealDead (m.norm p) m := by
        generalize m.norm p = q at hs hl
        cases q with
        | blk b off =>
          cases hb : m.blocks b with
          | none => exact .none hb
          | some blk =>
            have hal : blk.alive = false := by
              cases h : blk.alive
              · rfl
              · exact absurd ⟨blk, hb, h⟩ hl
            obtain ⟨⟨a, ha⟩, -⟩ := hs b blk (.inl ⟨_, _, rfl⟩) hb
            exact .known hb hal ha
        | addr a => exact .other (by simp)
        | amb b₁ b₂ j => exact .other (by simp)
      exact ⟨m, .fragDead hl hrd .nil⟩
  · exact ⟨m, .other (fun p i h => hf ⟨p, i, h⟩) .nil⟩

/-- A read at a settled address, in a closed memory, leaves it as it was. -/
theorem readOK_eq {m m' : Mem} {R : Nat → Prop} {a : Nat} {v : BitVec 8} (hcl : m.EnvClosed)
    (hnf : ReadsSettled m R) (ha : R a) (h : m.ReadOK a v m') : m' = m := by
  obtain ⟨b, blk, base, m₁, hsh, hf, -, hc⟩ := h
  have := exposeFrags_single_eq (hnf a b blk base ha hsh) hf; subst this
  exact exposeClosure_nil_eq hcl hc

/-- **An output call's operations leave the memory as it was**, in a
closed memory (`Mem.EnvClosed`: otherwise the closure of a read may
share a reachable private block) where every byte they may read is
settled. -/
theorem envOps_outOps {A R : Nat → Prop} {m m' : Mem} {ops : List EnvOp} (hcl : m.EnvClosed)
    (hnf : ReadsSettled m R) (hops : Libc.OutOps R ops) (h : m.EnvOps A ops m') : m' = m := by
  induction ops generalizing m with
  | nil => cases h; rfl
  | cons op ops ih =>
    have hops' : Libc.OutOps R ops := fun o ho => hops o (List.mem_cons_of_mem _ ho)
    rcases hops op List.mem_cons_self with ⟨v, rfl⟩ | ⟨a, v, rfl, ha⟩
    · cases h with | output h => exact ih hcl hnf hops' h
    · cases h with
      | read hr h =>
        have := readOK_eq hcl hnf ha hr; subst this
        exact ih hcl hnf hops' h

/-- **An output call's operations never reach the placement fallback**
(`Step.envPlaceUB`), in a closed memory (`Mem.EnvClosed`: otherwise
the closure of a read may need a placement it lacks) where every byte
they may read is settled. -/
theorem not_placeFail_outOps {A R : Nat → Prop} {m : Mem} {ops : List EnvOp} (hcl : m.EnvClosed)
    (hnf : ReadsSettled m R) (hops : Libc.OutOps R ops) : ¬ m.EnvPlaceFail A ops := by
  intro hf
  induction ops generalizing m with
  | nil => cases hf
  | cons op ops ih =>
    have hops' : Libc.OutOps R ops := fun o ho => hops o (List.mem_cons_of_mem _ ho)
    rcases hops op List.mem_cons_self with ⟨v, rfl⟩ | ⟨a, v, rfl, ha⟩
    · cases hf with | output hf => exact ih hcl hnf hops' hf
    · cases hf with
      | readExpose hsh hin _ hne => exact hne (exposeFrags_settled_exists (hnf _ _ _ _ ha hsh) hin)
      | readClosure hsh hf' _ hne =>
        have := exposeFrags_single_eq (hnf _ _ _ _ ha hsh) hf'; subst this
        exact hne ⟨_, .done hcl⟩
      | read hr hf =>
        have := readOK_eq hcl hnf ha hr; subst this
        exact ih hcl hnf hops' hf

/-- A response of an output call: a partial one (`envStep`) or the
return (`extRet`). -/
def IsResp : Event → Prop
  | .envStep _ => True
  | .extRet _ _ => True
  | _ => False

/-- `Libc.OutResp` admits only the responses of an output call. -/
theorem OutResp.isResp {R : Nat → Prop} {ok bad : BitVec 32 → Prop} {text : List (BitVec 8)} {hist : List Event}
    {ev : Event} (h : Libc.OutResp R ok bad text hist ev) : IsResp ev := by
  cases ev <;> simp_all [Libc.OutResp, IsResp]

theorem envRespOps_erase (ev : Event) : envRespOps ev.erase = envRespOps ev := by
  cases ev <;> rfl

/-- **The steps of a pending output call** (module documentation), its
contract admitting only `IsResp` responses (`hshape`), whose operations
are `Libc.OutOps R` (`hreads`), in a closed memory whose bytes at `R`
are settled (`ReadsSettled`), and with no `_Noreturn` declaration of the function
linked (`hnr`, `Step.extRetNoreturnUB`, C17 6.7.4p8). -/
theorem step_outWait {L : Linked} {E : EnvSpec} {log : List Event} {f : String} {args : List AbiVal}
    {hist : List Event} {rt : QualType} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} {R : Nat → Prop}
    (hshape : ∀ std hl args' hist' V₀ V ev, (E.contract f).allowed std hl args' hist' V₀ V ev → IsResp ev)
    (hreads : ∀ ev ops, (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView log)) args
      (Event.eraseLog hist) m.lastView m.sharedView ev → envRespOps ev = some ops → Libc.OutOps R ops)
    (hnr : ¬ ∃ d ∈ L.funDecls ⟨none, f⟩, d.2.noreturn = true)
    (hcl : m.EnvClosed) (hnf : ReadsSettled m R)
    {l : Option Event} {s : State} (hs : Step L E log (.wait (.pending f args hist rt e c k a :: stk) m) l s) :
    (l = none ∧ s = .wait (.pending f args hist rt e c k a :: stk) m) ∨
      (∃ ev, l = some ev ∧ s = .envWrong) ∨
      (∃ ops, l = some (.envStep ops) ∧
        (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView log)) args
          (Event.eraseLog hist) m.lastView m.sharedView (.envStep ops) ∧
        s = .wait (.pending f args (hist ++ [.envStep ops]) rt e c k a :: stk) m) ∨
      ∃ r ops m₂ v fp e', l = some (.extRet r ops) ∧
        (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView log)) args
          (Event.eraseLog hist) m.lastView m.sharedView (.extRet r ops) ∧
        ExtRetVal L m a rt r m₂ v ∧
        PlugRet e (.hole fp) (.val v fp.settleCall) e' ∧
        s = .expr e' c k { a with outDest := none } stk (m₂.endEnvWrite a.outDest).popView := by
  cases hs with
  | envIdle => exact .inl ⟨rfl, rfl⟩
  | envBad => exact .inr (.inl ⟨_, rfl, rfl⟩)
  | asmBad => exact .inr (.inl ⟨_, rfl, rfl⟩)
  | extRet hal hops hof hp =>
    have := envOps_outOps hcl hnf (hreads _ _ hal rfl) hops; subst this
    exact .inr (.inr (.inr ⟨_, _, _, _, _, _, rfl, hal, hof, hp, rfl⟩))
  | envStep hal hops =>
    have := envOps_outOps hcl hnf (hreads _ _ hal rfl) hops; subst this
    exact .inr (.inr (.inl ⟨_, rfl, hal, rfl⟩))
  | callIn hok => simp only [ContractOK] at hok; exact absurd (hshape _ _ _ _ _ _ _ hok) (by simp [IsResp])
  | callInVol hok => simp only [ContractOK] at hok; exact absurd (hshape _ _ _ _ _ _ _ hok) (by simp [IsResp])
  | callInUB hok => simp only [ContractOK] at hok; exact absurd (hshape _ _ _ _ _ _ _ hok) (by simp [IsResp])
  | exit hok => simp only [ContractOK] at hok; exact absurd (hshape _ _ _ _ _ _ _ hok) (by simp [IsResp])
  | abort hok => simp only [ContractOK] at hok; exact absurd (hshape _ _ _ _ _ _ _ hok) (by simp [IsResp])
  | envPlaceUB hro hok _ hpf =>
    simp only [ContractOK] at hok
    rw [← envRespOps_erase] at hro
    exact absurd hpf (not_placeFail_outOps hcl hnf (hreads _ _ hok hro))
  | extRetNoreturnUB _ _ _ hd => exact absurd hd hnr

/-! ### The stdio contracts' responses -/

theorem printf_isResp {so : Option Nat} {std hl args hist V₀ V} {ev : Event}
    (h : (Libc.printf so).allowed std hl args hist V₀ V ev) : IsResp ev := by
  obtain ⟨_, _, -, _, _, _, _, -, -, -, -, h⟩ := h
  exact OutResp.isResp h

theorem puts_isResp {so : Option Nat} {std hl args hist V₀ V} {ev : Event}
    (h : (Libc.puts so).allowed std hl args hist V₀ V ev) : IsResp ev := by
  obtain ⟨_, -, _, -, h⟩ := h
  exact OutResp.isResp h

theorem fputs_isResp {so : Nat} {std hl args hist V₀ V} {ev : Event}
    (h : (Libc.fputs so).allowed std hl args hist V₀ V ev) : IsResp ev := by
  obtain ⟨_, _, -, -, _, -, h⟩ := h
  exact OutResp.isResp h

end VerifiedCC.Logic
