/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Vol

/-!
# The backward simulation of selection: atomic operations

docs/design/ATOMICS.md, PR A4. An atomic operation the checker admits
(`atomSelB`, `item_atom`'s subset: a load, a store, an exchange, an add
or sub, a `seq_cst` fence; and, PR A4d, `item_alock`'s: a bitwise
read-modify-write whose destination is write-only, `wonlyB`) is lowered by its fixed rule (`Rules.aloadRule`, `astoreRule`,
`armwRule`, `afenceRule`): a load's address (`selAddr`), or a store's or
read-modify-write's address and then its value in a register, code which
runs silently, then one `Mx` atomic instruction; a `seq_cst` fence is
`Mx.afence` alone. A fence weaker than `seq_cst` has no code; `itemOK`
steps over it. A bitwise one whose destination is not write-only is
selected as `aloop` (PR A7), which the checker refuses (ledger 233);
`item_aloop` proves its step where it hits no volatile byte, outside
the checked dispatch.

* `selAtom_flat`: where the flat machine runs the operation as an
  ordinary one (`Cfg.FAct.instr`: an access, or the fence, which does
  nothing), the code before it runs to the same memory and its
  `Mx.exec` gives the flat memory and temporaries;
* `selAtomHit_flat`: where the flat machine's event evaluator succeeds
  (`Cfg.FAct.avinstr`), `Mx.aexec` gives the flat event, memory and
  temporaries, and the `Mx` hit predicate (`Mx.atomHit`) equals the
  flat one where both judge the same bytes (`Mx.volByte`, the static
  objects' and the live frames' volatile bytes, as `Cfg.volAllB`;
  `volByte_eq`); `item_atom` uses it where the flat access hits, and
  `selAtom_flat`'s, where it does not, for `Step.exec`'s no-hit premise;
* `step_atomVol_det`: the only step of a hit whose `aexec` succeeds is
  `Step.atomVol`;
* `item_atom`: the boundary before a selected atomic operation has its
  `ItemOK`. An undefined flat access goes wrong silently, and nothing
  is matched;
* `selAlock_on`, `selAlockHit_on`, `item_alock`: the same for a bitwise
  read-modify-write, selected as `alock`, which stores the flat word and
  writes no register, its destination being outside the related
  registers (`selTemps`).
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx
open VerifiedCC.Backend.X64.Rules

/-- The atomic operations `item_atom` takes: a load, a store, a
read-modify-write that `armwSel` takes, a `seq_cst` fence (a bitwise one
the checker admits is `item_alock`'s). -/
def atomSelB : IR.Instr → Bool
  | .aload .. | .astore .. => true
  | .armw op .. => armwSel op
  | .afence .seqCst => true
  | _ => false

theorem tileHoles_aop (T : ETiler) {t : Sty} (p : Expr .ptr) (v : Expr t) (k : Nat) :
    tileHoles T [.addr p, .expr t v true] k =
      ((selAddr T p k).1 ++ ((toReg (T t v (selAddr T p k).2.2)).1 ++ []),
        [.addr (selAddr T p k).2.1, .opnd (.reg (toReg (T t v (selAddr T p k).2.2)).2.1)],
        (toReg (T t v (selAddr T p k).2.2)).2.2) := by
  simp only [tileHoles, tileHolesR]
  rw [show tileHole T (.addr p) k = _ from tileHole_addr T p k]
  rfl

theorem toW_add {t : Sty} (x y : BitVec t.width) : toW (x + y) = toW x + toW y := by
  rcases t with ⟨w, s⟩ | _ | f
  · rfl
  · rfl
  · cases f <;> rfl

theorem toW_sub {t : Sty} (x y : BitVec t.width) : toW (x - y) = toW x - toW y := by
  rcases t with ⟨w, s⟩ | _ | f
  · rfl
  · rfl
  · cases f <;> rfl

theorem toW_and {t : Sty} (x y : BitVec t.width) : toW (x &&& y) = toW x &&& toW y := by
  rcases t with ⟨w, s⟩ | _ | f
  · rfl
  · rfl
  · cases f <;> rfl

theorem toW_or {t : Sty} (x y : BitVec t.width) : toW (x ||| y) = toW x ||| toW y := by
  rcases t with ⟨w, s⟩ | _ | f
  · rfl
  · rfl
  · cases f <;> rfl

theorem toW_xor {t : Sty} (x y : BitVec t.width) : toW (x ^^^ y) = toW x ^^^ toW y := by
  rcases t with ⟨w, s⟩ | _ | f
  · rfl
  · rfl
  · cases f <;> rfl

section Flat

variable {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool} {m : FMem} {opt : List Rule}

/-- An atomic load's code before the access: its address. -/
theorem selAload_pre {R' : Nat → Bool} {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) (p : Expr .ptr)
    {addr : BitVec 64} (hp : fa.eval FL p = some addr) (k : Nat) :
    ∃ ρs, execs P FL R' a m (selAddr (ET opt) p k).1 = .ok (ρs, m) ∧ RegsHold (ofFTemps fa.temps) ρs ∧
      addrOf FL { a with regs := ρs } (selAddr (ET opt) p k).2.1 = some addr.toNat := by
  obtain ⟨ρ₁, he₁, hf₁, -, hh₁⟩ := tileHoles_ok (P := P) (R := R') (ET opt) [.addr p]
    (fun _ _ => tilerOK opt _) (by simpa [Bound.Defined] using ⟨addr, hp⟩) (m := m) h k
  rw [tileHoles_vload] at he₁ hf₁ hh₁
  have hA := hh₁ _ ρ₁ (Nat.le_refl _) (.refl _ _ _)
  simp only [forall2_cons_left, forall2_nil_left] at hA
  obtain ⟨_, _, hq, hA, -⟩ := hA
  simp only [List.cons.injEq] at hq
  obtain ⟨rfl, -⟩ := hq
  exact ⟨ρ₁, by simpa using he₁, hf₁.regsHold h.regs, hA addr hp⟩

/-- An atomic store's or read-modify-write's code before the access: its
address, then its operand in a register. -/
theorem selAop_pre {R' : Nat → Bool} {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) {t : Sty} (p : Expr .ptr)
    (v : Expr t) {addr : BitVec 64} {y : BitVec t.width} (hp : fa.eval FL p = some addr) (hv : fa.eval FL v = some y)
    (k : Nat) :
    ∃ ρs, execs P FL R' a m ((selAddr (ET opt) p k).1 ++ (toReg (ET opt t v (selAddr (ET opt) p k).2.2)).1) =
        .ok (ρs, m) ∧ RegsHold (ofFTemps fa.temps) ρs ∧
      addrOf FL { a with regs := ρs } (selAddr (ET opt) p k).2.1 = some addr.toNat ∧
      low (width t) (ρs (toReg (ET opt t v (selAddr (ET opt) p k).2.2)).2.1) = toW y := by
  obtain ⟨ρ₁, he₁, hf₁, -, hh₁⟩ := tileHoles_ok (P := P) (R := R') (ET opt) [.addr p, .expr t v true]
    (fun _ _ => tilerOK opt _) (by simpa [Bound.Defined] using ⟨⟨addr, hp⟩, ⟨y, hv⟩⟩) (m := m) h k
  rw [tileHoles_aop] at he₁ hf₁ hh₁
  have hA := hh₁ _ ρ₁ (Nat.le_refl _) (.refl _ _ _)
  simp only [forall2_cons_left, forall2_nil_left] at hA
  obtain ⟨_, _, hq, hA, _, _, hq', hV, -⟩ := hA
  simp only [List.cons.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  simp only [List.cons.injEq] at hq'
  obtain ⟨rfl, -⟩ := hq'
  exact ⟨ρ₁, by simpa using he₁, hf₁.regsHold h.regs, hA addr hp, hV y hv⟩

/-- The new word of a selected read-modify-write, at `Mx`'s width: the
bytes `axchg` and `axadd` store are the flat ones. -/
theorem armw_bytes (t : Sty) (op : ARmwOp) (hs : armwSel op = true) (bs : List (BitVec 8)) (src : BitVec 64)
    {y : BitVec t.width} (hy : low (width t) src = toW y) :
    (match op with
      | .xchg => Mx.bytesOf (width t) src
      | .sub => Mx.bytesOf (width t) ((low (width t) (Mx.ofBytes bs) - low (width t) src).setWidth 64)
      | _ => Mx.bytesOf (width t) ((low (width t) (Mx.ofBytes bs) + low (width t) src).setWidth 64)) =
      Flat.bytesOf (op.bits (Flat.ofBytes t.width bs) y) (t.width / 8) := by
  cases op <;> simp only [armwSel, Bool.false_eq_true] at hs
  · exact bytesOf_low t _ y hy
  · exact bytesOf_low t _ _ (by rw [low_setWidth, low_ofBytes, hy, ← toW_add]; rfl)
  · exact bytesOf_low t _ _ (by rw [low_setWidth, low_ofBytes, hy, ← toW_sub]; rfl)

/-- **A selected atomic operation's code**, where the flat machine runs
it as an ordinary one (an access, or the `seq_cst` fence, which does
nothing and has no code before it): the code before the instruction
(its operands') runs to the same memory, the instruction's `Mx` hit
predicate equals the flat one wherever both judge the same bytes (so it
does not hit where the flat access does not, as `Step.exec` asks), and
its `exec` gives the flat memory, with the registers holding the new
temporaries. -/
theorem selAtom_flat {R' : Nat → Bool} {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) (i : IR.Instr)
    (hs : atomSelB i = true) {temps : FTemps} {m' : FMem}
    (hi : fa.instr FL R (fun x => !writable P FL a.heap x) m i = some (temps, m')) (k : Nat) :
    ∃ pre ai ρs ρ', (selInstr opt fa.fn i k).1 = pre ++ [ai] ∧ execs P FL R' a m pre = .ok (ρs, m) ∧
      (∀ stk fstk, volByte FL a stk = Cfg.volAllB FL fa fstk →
        atomHit FL { a with regs := ρs } stk ai = fa.atomHit FL fstk i) ∧
      exec P FL R { a with regs := ρs } m ai = .ok (ρ', m') ∧ RegsHold (ofFTemps temps) ρ' := by
  cases i with
  | @aload t x p al o kd =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨addr, hev, bs, hb, rfl, rfl⟩ := hi
    obtain ⟨ρs, he, hρ, hA⟩ := selAload_pre (P := P) (R' := R') (m := m) (opt := opt) h p hev k
    rw [← width_bytes] at hb
    refine ⟨_, _, ρs, _, by rw [selInstr_aload], he, fun stk fstk hv => ?_, ?_, hρ.setFlat x (Flat.ofBytes t.width bs)⟩
    · simp only [atomHit, hA, Cfg.FAct.atomHit, hev, width_bytes, ← hv]; rfl
    simp only [exec, readOp, hA, Res.ofOption_some, Res.ok_bind, loadBytes_ok hb, Res.pure_eq, low_ofBytes]
  | @astore t p v al o =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨addr, hev, xv, hx, m₁, hm, rfl, rfl⟩ := hi
    obtain ⟨ρs, he, hρ, hA, hV⟩ := selAop_pre (P := P) (R' := R') (m := m) (opt := opt) h p v hev hx k
    refine ⟨_, _, ρs, ρs, by rw [selInstr_astore], he, fun stk fstk hv => ?_, ?_, hρ⟩
    · simp only [atomHit, hA, Cfg.FAct.atomHit, hev, width_bytes, ← hv]; rfl
    simp only [exec, hA, Res.ofOption_some, Res.ok_bind, bytesOf_low t _ xv hV, storeBytes_ok hm, Res.pure_eq]
  | @armw t op x p v al o kd =>
    simp only [atomSelB] at hs
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨addr, hev, y, hy, bs, hb, m₁, hm, rfl, rfl⟩ := hi
    obtain ⟨ρs, he, hρ, hA, hV⟩ := selAop_pre (P := P) (R' := R') (m := m) (opt := opt) h p v hev hy k
    rw [← width_bytes] at hb
    have hbytes := armw_bytes t op hs bs _ hV
    refine ⟨_, _, ρs, ρs.setW (width t) (tempReg x) (toW (Flat.ofBytes t.width bs)),
      by rw [selInstr_armw], he, fun stk fstk hv => ?_, ?_, hρ.setFlat x _⟩
    · cases op <;> simp only [armwSel, Bool.false_eq_true] at hs <;>
        simp only [armwInstr, atomHit, hA, Cfg.FAct.atomHit, hev, width_bytes, ← hv] <;> rfl
    cases op <;> simp only [armwSel, Bool.false_eq_true] at hs <;>
      simp only [IR.ARmwOp.bits] at hm hbytes <;>
      simp only [armwInstr, exec, hA, Res.ofOption_some, Res.ok_bind, loadBytes_ok hb] at hbytes ⊢ <;>
      simp only [low_ofBytes, hV, ← toW_add, ← toW_sub] at hbytes ⊢ <;>
      simp only [hbytes, storeBytes_ok hm, Res.ok_bind, Res.pure_eq, Bool.false_eq_true, ↓reduceIte]
  | afence o =>
    cases o <;> simp only [atomSelB, Bool.false_eq_true] at hs
    simp only [Cfg.FAct.instr, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨[], .afence, a.regs, a.regs, rfl, rfl, fun _ _ _ => rfl, rfl, h.regs⟩
  | _ => simp [atomSelB] at hs

/-- **A selected atomic access, by the event evaluator**: where the flat
`avinstr` succeeds, the code before the access runs to the same memory,
the `Mx` hit predicate of the access equals the flat one (so the `Mx`
access hits where the flat one does, which `item_atom` asks), and its
`aexec` gives the flat event and memory, with the registers holding the
new temporaries; the hit predicates agree wherever both judge the same
bytes. -/
theorem selAtomHit_flat {R' : Nat → Bool} {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) (i : IR.Instr)
    (hs : atomSelB i = true) {ev : C.Event} {temps : FTemps} {m' : FMem}
    (hi : fa.avinstr FL R (fun x => !writable P FL a.heap x) m i = some (ev, temps, m')) (k : Nat) :
    ∃ pre ai ρs ρ', (selInstr opt fa.fn i k).1 = pre ++ [ai] ∧ execs P FL R' a m pre = .ok (ρs, m) ∧
      (∀ stk fstk, volByte FL a stk = Cfg.volAllB FL fa fstk →
        atomHit FL { a with regs := ρs } stk ai = fa.atomHit FL fstk i) ∧
      aexec P FL R { a with regs := ρs } m ai = .ok (ev, ρ', m') ∧ RegsHold (ofFTemps temps) ρ' := by
  cases i with
  | @aload t x p al o kd =>
    simp only [Cfg.FAct.avinstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨addr, hev, bs, hb, rfl, rfl, rfl⟩ := hi
    obtain ⟨ρs, he, hρ, hA⟩ := selAload_pre (P := P) (R' := R') (m := m) (opt := opt) h p hev k
    rw [← width_bytes] at hb
    refine ⟨_, _, ρs, _, by rw [selInstr_aload], he, fun stk fstk hv => ?_, ?_, hρ.setFlat x (Flat.ofBytes t.width bs)⟩
    · simp only [atomHit, hA, Cfg.FAct.atomHit, hev, width_bytes, ← hv]; rfl
    · simp only [aexec, hA, Res.ofOption_some, Res.ok_bind, loadBytes_ok hb, Res.pure_eq, low_ofBytes, abiMk_toW]
  | @astore t p v al o =>
    simp only [Cfg.FAct.avinstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨addr, hev, xv, hx, m₁, hm, rfl, rfl, rfl⟩ := hi
    obtain ⟨ρs, he, hρ, hA, hV⟩ := selAop_pre (P := P) (R' := R') (m := m) (opt := opt) h p v hev hx k
    refine ⟨_, _, ρs, ρs, by rw [selInstr_astore], he, fun stk fstk hv => ?_, ?_, hρ⟩
    · simp only [atomHit, hA, Cfg.FAct.atomHit, hev, width_bytes, ← hv]; rfl
    · simp only [aexec, hA, Res.ofOption_some, Res.ok_bind, bytesOf_low t _ xv hV, storeBytes_ok hm, Res.pure_eq,
        hV, abiMk_toW]
  | @armw t op x p v al o kd =>
    simp only [atomSelB] at hs
    simp only [Cfg.FAct.avinstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨addr, hev, y, hy, bs, hb, m₁, hm, rfl, rfl, rfl⟩ := hi
    obtain ⟨ρs, he, hρ, hA, hV⟩ := selAop_pre (P := P) (R' := R') (m := m) (opt := opt) h p v hev hy k
    rw [← width_bytes] at hb
    have hbytes := armw_bytes t op hs bs _ hV
    refine ⟨_, _, ρs, ρs.setW (width t) (tempReg x) (toW (Flat.ofBytes t.width bs)),
      by rw [selInstr_armw], he, fun stk fstk hv => ?_, ?_, hρ.setFlat x _⟩
    · cases op <;> simp only [armwSel, Bool.false_eq_true] at hs <;>
        simp only [armwInstr, atomHit, hA, Cfg.FAct.atomHit, hev, width_bytes, ← hv] <;> rfl
    · cases op <;> simp only [armwSel, Bool.false_eq_true] at hs <;>
        simp only [IR.ARmwOp.bits] at hm hbytes <;>
        simp only [armwInstr, aexec, hA, Res.ofOption_some, Res.ok_bind, loadBytes_ok hb] at hbytes ⊢ <;>
        simp only [low_ofBytes, hV, ← toW_add, ← toW_sub] at hbytes ⊢ <;>
        simp only [hbytes, storeBytes_ok hm, Res.ok_bind, Res.pure_eq, Bool.false_eq_true, ↓reduceIte, abiMk_toW,
          IR.ARmwOp.bits]
  | _ => simp [Cfg.FAct.avinstr] at hi

/-- A hitting atomic access changes memory only where it writes, mapped
bytes: the domain is the same. -/
theorem avinstr_dom {fa : Cfg.FAct} {R W : Nat → Bool} {m m' : FMem} {i : IR.Instr} {ev : C.Event}
    {temps : FTemps} (h : fa.avinstr FL R W m i = some (ev, temps, m')) : SameDom m m' := by
  cases i <;> simp only [Cfg.FAct.avinstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  case aload => obtain ⟨_, _, _, _, -, -, rfl⟩ := h; exact .refl _
  case astore => obtain ⟨_, _, _, _, m₁, hm, -, -, rfl⟩ := h; exact storeBytes_dom hm
  case armw => obtain ⟨_, _, _, _, _, _, m₁, hm, -, -, rfl⟩ := h; exact storeBytes_dom hm

/-- A hitting atomic access sees only the temporaries it mentions. -/
theorem avinstr_congr {S : List (Nat × Sty)} {fa : Cfg.FAct} {e₂ : FTemps} (hA : Agree S fa.temps e₂)
    {i : IR.Instr} (hS : ∀ p ∈ i.temps, p ∈ S) {W : Nat → Bool} {m' : FMem} {ev : C.Event} {temps : FTemps}
    (h : fa.avinstr FL R W m i = some (ev, temps, m')) :
    ∃ temps', ({ fa with temps := e₂ } : Cfg.FAct).avinstr FL R W m i = some (ev, temps', m') ∧
      Agree S temps temps' := by
  cases i with
  | aload x p al o kd =>
    simp only [Cfg.FAct.avinstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, bs, hb, rfl, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set x _⟩
    simp only [Cfg.FAct.avinstr, eval_congr hA (e := p) (fun q hq => hS q (by simp [Instr.temps, hq])), hv,
      Option.bind_eq_bind, Option.bind_some, hb]; rfl
  | astore p e al o =>
    simp only [Cfg.FAct.avinstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, x, hx, m₁, hm, rfl, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA⟩
    simp only [Cfg.FAct.avinstr, eval_congr hA (e := p) (fun q hq => hS q (by simp [Instr.temps, hq])),
      eval_congr hA (e := e) (fun q hq => hS q (by simp [Instr.temps, hq])), hv, hx,
      Option.bind_eq_bind, Option.bind_some, hm]; rfl
  | armw op x p e al o kd =>
    simp only [Cfg.FAct.avinstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, y, hy, bs, hb, m₁, hm, rfl, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set x _⟩
    simp only [Cfg.FAct.avinstr, eval_congr hA (e := p) (fun q hq => hS q (by simp [Instr.temps, hq])),
      eval_congr hA (e := e) (fun q hq => hS q (by simp [Instr.temps, hq])), hv, hy,
      Option.bind_eq_bind, Option.bind_some, hb, hm]; rfl
  | _ => simp [Cfg.FAct.avinstr] at h

/-- Whether an atomic access hits depends only on the temporaries it
mentions. -/
theorem atomHit_congr {S : List (Nat × Sty)} {fa : Cfg.FAct} {e₂ : FTemps} (hA : Agree S fa.temps e₂)
    {i : IR.Instr} (hS : ∀ p ∈ i.temps, p ∈ S) (stk : List Cfg.FFrame) :
    ({ fa with temps := e₂ } : Cfg.FAct).atomHit FL stk i = fa.atomHit FL stk i := by
  cases i with
  | aload x p al o kd | astore p _ al o | armw op x p _ al o kd =>
    simp only [Cfg.FAct.atomHit, eval_congr hA (e := p) (fun q hq => hS q (by simp [Instr.temps, hq]))]; rfl
  | _ => rfl

/-- `selAtom_flat`, for registers related on a set `S` of temporaries
holding every one the operation mentions. -/
theorem selAtom_on {R' : Nat → Bool} {S : List (Nat × Sty)} {fa : Cfg.FAct} {a : Act} (h : ActOn S fa a)
    (i : IR.Instr) (hs : atomSelB i = true) (hS : ∀ p ∈ i.temps, p ∈ S) {temps : FTemps} {m' : FMem}
    (hi : fa.instr FL R (fun x => !writable P FL a.heap x) m i = some (temps, m')) (k : Nat) :
    ∃ pre ai ρs ρ', (selInstr opt fa.fn i k).1 = pre ++ [ai] ∧ execs P FL R' a m pre = .ok (ρs, m) ∧
      (∀ stk fstk, volByte FL a stk = Cfg.volAllB FL fa fstk →
        atomHit FL { a with regs := ρs } stk ai = fa.atomHit FL fstk i) ∧
      exec P FL R { a with regs := ρs } m ai = .ok (ρ', m') ∧ RegsOn S (ofFTemps temps) ρ' := by
  obtain ⟨temps', hi', hA⟩ := instr_congr (mergeT_agree S fa.temps a.regs) hS hi
  obtain ⟨pre, ai, ρs, ρ', hc, he, hh, hx, hρ⟩ := selAtom_flat (R' := R') (opt := opt) h.merged i hs hi' k
  refine ⟨pre, ai, ρs, ρ', hc, he, fun stk fstk hv => ?_, hx, hρ.regsOn_of_agree hA⟩
  rw [hh stk fstk hv]
  exact atomHit_congr (mergeT_agree S fa.temps a.regs) hS fstk

/-- `selAtomHit_flat`, for registers related on a set `S` of temporaries
holding every one the access mentions. -/
theorem selAtomHit_on {R' : Nat → Bool} {S : List (Nat × Sty)} {fa : Cfg.FAct} {a : Act} (h : ActOn S fa a)
    (i : IR.Instr) (hs : atomSelB i = true) (hS : ∀ p ∈ i.temps, p ∈ S) {ev : C.Event} {temps : FTemps}
    {m' : FMem} (hi : fa.avinstr FL R (fun x => !writable P FL a.heap x) m i = some (ev, temps, m')) (k : Nat) :
    ∃ pre ai ρs ρ', (selInstr opt fa.fn i k).1 = pre ++ [ai] ∧ execs P FL R' a m pre = .ok (ρs, m) ∧
      (∀ stk fstk, volByte FL a stk = Cfg.volAllB FL fa fstk →
        atomHit FL { a with regs := ρs } stk ai = fa.atomHit FL fstk i) ∧
      aexec P FL R { a with regs := ρs } m ai = .ok (ev, ρ', m') ∧ RegsOn S (ofFTemps temps) ρ' := by
  obtain ⟨temps', hi', hA⟩ := avinstr_congr (mergeT_agree S fa.temps a.regs) hS hi
  obtain ⟨pre, ai, ρs, ρ', hc, he, hh, hx, hρ⟩ := selAtomHit_flat (R' := R') (opt := opt) h.merged i hs hi' k
  refine ⟨pre, ai, ρs, ρ', hc, he, fun stk fstk hv => ?_, hx, hρ.regsOn_of_agree hA⟩
  rw [hh stk fstk hv]
  exact atomHit_congr (mergeT_agree S fa.temps a.regs) hS fstk

/-! ### A bitwise read-modify-write: `alock`

A bitwise read-modify-write (not `armwSel`) is selected as `alock` only
where its destination is write-only (`wonlyB`), so outside the related registers
(`selTemps`): its code is its operands' code, then `alock`, which stores
the flat word and writes no register. -/

/-- `Mx.bytesOf` of a flat word's register image is the flat bytes. -/
theorem bytesOf_toW (t : Sty) (z : BitVec t.width) :
    Mx.bytesOf (width t) ((toW z).setWidth 64) = Flat.bytesOf z (t.width / 8) :=
  bytesOf_low t _ z (low_setWidth _ _)

/-- **A bitwise read-modify-write's code**, where the flat machine runs it
as an ordinary access: `selAtom_on`'s conclusion, for registers related
on a set `S` holding its address's and operand's temporaries but not its
destination. -/
theorem selAlock_on {R' : Nat → Bool} {S : List (Nat × Sty)} {fa : Cfg.FAct} {a : Act} (h : ActOn S fa a)
    {t : Sty} {op : ARmwOp} (hs : armwSel op = false) (x : Temp t) (p : Expr .ptr) (v : Expr t) (al : Nat)
    (o : LeanCFrontend.Ast.MemOrder) (kd : LoadKind) (hS : ∀ q ∈ p.temps ++ v.temps, q ∈ S) (hx : (x.idx, t) ∉ S)
    (hw : wonlyB fa.fn (x.idx, t) = true) {temps : FTemps} {m' : FMem}
    (hi : fa.instr FL R (fun x => !writable P FL a.heap x) m (.armw op x p v al o kd) = some (temps, m'))
    (k : Nat) :
    ∃ pre ai ρs ρ', (selInstr opt fa.fn (.armw op x p v al o kd) k).1 = pre ++ [ai] ∧
      execs P FL R' a m pre = .ok (ρs, m) ∧
      (∀ stk fstk, volByte FL a stk = Cfg.volAllB FL fa fstk →
        atomHit FL { a with regs := ρs } stk ai = fa.atomHit FL fstk (.armw op x p v al o kd)) ∧
      exec P FL R { a with regs := ρs } m ai = .ok (ρ', m') ∧ RegsOn S (ofFTemps temps) ρ' := by
  have hA := mergeT_agree S fa.temps a.regs
  simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at hi
  obtain ⟨addr, hev, y, hy, bs, hb, m₁, hm, rfl, rfl⟩ := hi
  have hev' := (eval_congr (FL := FL) hA (e := p) (fun q hq => hS q (List.mem_append_left _ hq))).trans hev
  have hy' := (eval_congr (FL := FL) hA (e := v) (fun q hq => hS q (List.mem_append_right _ hq))).trans hy
  obtain ⟨ρs, he, hρ, hAd, hV⟩ := selAop_pre (P := P) (R' := R') (m := m) (opt := opt) h.merged p v hev' hy' k
  rw [← width_bytes] at hb
  refine ⟨_, _, ρs, ρs, by rw [selInstr_armw], he, fun stk fstk hv => ?_, ?_, ?_⟩
  · cases op <;> simp only [armwSel, Bool.true_eq_false] at hs <;>
      simp only [armwInstr, bitInstr, hw, ↓reduceIte, atomHit, hAd, Cfg.FAct.atomHit, hev, width_bytes, ← hv] <;> rfl
  · cases op <;> simp only [armwSel, Bool.true_eq_false] at hs <;>
      simp only [IR.ARmwOp.bits] at hm <;>
      simp only [armwInstr, bitInstr, hw, ↓reduceIte, exec, hAd, Res.ofOption_some, Res.ok_bind, loadBytes_ok hb, LockOp.eval,
        low_ofBytes, hV, ← toW_and, ← toW_or, ← toW_xor, bytesOf_toW, storeBytes_ok hm, Res.pure_eq]
  · refine hρ.regsOn_of_agree fun j t' hj => ?_
    have hne : ¬ (t' = t ∧ j = x.idx) := fun ⟨h1, h2⟩ => hx (by subst h1; subst h2; exact hj)
    simp only [FTemps.set, hne, ↓reduceDIte]
    exact hA j t' hj

/-- **A bitwise read-modify-write that hits a volatile byte**:
`selAtomHit_on`'s conclusion, for registers related as in
`selAlock_on`. -/
theorem selAlockHit_on {R' : Nat → Bool} {S : List (Nat × Sty)} {fa : Cfg.FAct} {a : Act} (h : ActOn S fa a)
    {t : Sty} {op : ARmwOp} (hs : armwSel op = false) (x : Temp t) (p : Expr .ptr) (v : Expr t) (al : Nat)
    (o : LeanCFrontend.Ast.MemOrder) (kd : LoadKind) (hS : ∀ q ∈ p.temps ++ v.temps, q ∈ S) (hx : (x.idx, t) ∉ S)
    (hw : wonlyB fa.fn (x.idx, t) = true) {ev : C.Event} {temps : FTemps} {m' : FMem}
    (hi : fa.avinstr FL R (fun x => !writable P FL a.heap x) m (.armw op x p v al o kd) = some (ev, temps, m'))
    (k : Nat) :
    ∃ pre ai ρs ρ', (selInstr opt fa.fn (.armw op x p v al o kd) k).1 = pre ++ [ai] ∧
      execs P FL R' a m pre = .ok (ρs, m) ∧
      (∀ stk fstk, volByte FL a stk = Cfg.volAllB FL fa fstk →
        atomHit FL { a with regs := ρs } stk ai = fa.atomHit FL fstk (.armw op x p v al o kd)) ∧
      aexec P FL R { a with regs := ρs } m ai = .ok (ev, ρ', m') ∧ RegsOn S (ofFTemps temps) ρ' := by
  have hA := mergeT_agree S fa.temps a.regs
  simp only [Cfg.FAct.avinstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at hi
  obtain ⟨addr, hev, y, hy, bs, hb, m₁, hm, rfl, rfl, rfl⟩ := hi
  have hev' := (eval_congr (FL := FL) hA (e := p) (fun q hq => hS q (List.mem_append_left _ hq))).trans hev
  have hy' := (eval_congr (FL := FL) hA (e := v) (fun q hq => hS q (List.mem_append_right _ hq))).trans hy
  obtain ⟨ρs, he, hρ, hAd, hV⟩ := selAop_pre (P := P) (R' := R') (m := m) (opt := opt) h.merged p v hev' hy' k
  rw [← width_bytes] at hb
  refine ⟨_, _, ρs, ρs, by rw [selInstr_armw], he, fun stk fstk hv => ?_, ?_, ?_⟩
  · cases op <;> simp only [armwSel, Bool.true_eq_false] at hs <;>
      simp only [armwInstr, bitInstr, hw, ↓reduceIte, atomHit, hAd, Cfg.FAct.atomHit, hev, width_bytes, ← hv] <;> rfl
  · cases op <;> simp only [armwSel, Bool.true_eq_false] at hs <;>
      simp only [IR.ARmwOp.bits] at hm ⊢ <;>
      simp only [armwInstr, bitInstr, hw, ↓reduceIte, aexec, hAd, Res.ofOption_some, Res.ok_bind, loadBytes_ok hb, LockOp.eval,
        low_ofBytes, hV, ← toW_and, ← toW_or, ← toW_xor, bytesOf_toW, storeBytes_ok hm, Res.pure_eq, abiMk_toW]
  · refine hρ.regsOn_of_agree fun j t' hj => ?_
    have hne : ¬ (t' = t ∧ j = x.idx) := fun ⟨h1, h2⟩ => hx (by subst h1; subst h2; exact hj)
    simp only [FTemps.set, hne, ↓reduceDIte]
    exact hA j t' hj

/-! ### A bitwise read-modify-write whose destination is not write-only: `aloop`

A bitwise read-modify-write whose destination is not write-only is
selected as the `cmpxchg` loop `aloop` (PR A7), which stores the flat
word and writes the old one to the destination, as `axadd` does. Only an
access that hits no volatile byte is simulated here: `Mx.aexec` has no
`aloop` case, so where the flat access hits, `Mx` has no step, and how
such a hit of the loop (whose emitted code also loads the object first)
matches the source is ledger 233's (docs/design/ATOMICS.md, A7). So
`scaleOkB` still refuses this case, and `item_aloop` is not in
`Correct`'s dispatch. -/

/-- **A bitwise read-modify-write's `aloop` code**, where the flat
machine runs it as an ordinary access: `selAtom_flat`'s conclusion. -/
theorem selAloop_flat {R' : Nat → Bool} {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) {t : Sty} {op : ARmwOp}
    (hs : armwSel op = false) (x : Temp t) (p : Expr .ptr) (v : Expr t) (al : Nat) (o : LeanCFrontend.Ast.MemOrder)
    (kd : LoadKind) (hw : wonlyB fa.fn (x.idx, t) = false) {temps : FTemps} {m' : FMem}
    (hi : fa.instr FL R (fun x => !writable P FL a.heap x) m (.armw op x p v al o kd) = some (temps, m'))
    (k : Nat) :
    ∃ pre ai ρs ρ', (selInstr opt fa.fn (.armw op x p v al o kd) k).1 = pre ++ [ai] ∧
      execs P FL R' a m pre = .ok (ρs, m) ∧
      (∀ stk fstk, volByte FL a stk = Cfg.volAllB FL fa fstk →
        atomHit FL { a with regs := ρs } stk ai = fa.atomHit FL fstk (.armw op x p v al o kd)) ∧
      exec P FL R { a with regs := ρs } m ai = .ok (ρ', m') ∧ RegsHold (ofFTemps temps) ρ' := by
  simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at hi
  obtain ⟨addr, hev, y, hy, bs, hb, m₁, hm, rfl, rfl⟩ := hi
  obtain ⟨ρs, he, hρ, hA, hV⟩ := selAop_pre (P := P) (R' := R') (m := m) (opt := opt) h p v hev hy k
  rw [← width_bytes] at hb
  refine ⟨_, _, ρs, ρs.setW (width t) (tempReg x) (toW (Flat.ofBytes t.width bs)),
    by rw [selInstr_armw], he, fun stk fstk hv => ?_, ?_, hρ.setFlat x _⟩
  · cases op <;> simp only [armwSel, Bool.true_eq_false] at hs <;>
      simp only [armwInstr, bitInstr, hw, Bool.false_eq_true, ↓reduceIte, atomHit, hA, Cfg.FAct.atomHit, hev,
        width_bytes, ← hv] <;> rfl
  · cases op <;> simp only [armwSel, Bool.true_eq_false] at hs <;>
      simp only [IR.ARmwOp.bits] at hm <;>
      simp only [armwInstr, bitInstr, hw, Bool.false_eq_true, ↓reduceIte, exec, hA, Res.ofOption_some,
        Res.ok_bind, loadBytes_ok hb, LockOp.eval, low_ofBytes, hV, ← toW_and, ← toW_or, ← toW_xor, bytesOf_toW,
        storeBytes_ok hm, Res.pure_eq]

/-- `selAloop_flat`, for registers related on a set `S` of temporaries
holding every one the operation mentions, its destination included. -/
theorem selAloop_on {R' : Nat → Bool} {S : List (Nat × Sty)} {fa : Cfg.FAct} {a : Act} (h : ActOn S fa a)
    {t : Sty} {op : ARmwOp} (hs : armwSel op = false) (x : Temp t) (p : Expr .ptr) (v : Expr t) (al : Nat)
    (o : LeanCFrontend.Ast.MemOrder) (kd : LoadKind) (hS : ∀ q ∈ (IR.Instr.armw op x p v al o kd).temps, q ∈ S)
    (hw : wonlyB fa.fn (x.idx, t) = false) {temps : FTemps} {m' : FMem}
    (hi : fa.instr FL R (fun x => !writable P FL a.heap x) m (.armw op x p v al o kd) = some (temps, m'))
    (k : Nat) :
    ∃ pre ai ρs ρ', (selInstr opt fa.fn (.armw op x p v al o kd) k).1 = pre ++ [ai] ∧
      execs P FL R' a m pre = .ok (ρs, m) ∧
      (∀ stk fstk, volByte FL a stk = Cfg.volAllB FL fa fstk →
        atomHit FL { a with regs := ρs } stk ai = fa.atomHit FL fstk (.armw op x p v al o kd)) ∧
      exec P FL R { a with regs := ρs } m ai = .ok (ρ', m') ∧ RegsOn S (ofFTemps temps) ρ' := by
  obtain ⟨temps', hi', hA⟩ := instr_congr (mergeT_agree S fa.temps a.regs) hS hi
  obtain ⟨pre, ai, ρs, ρ', hc, he, hh, hx, hρ⟩ :=
    selAloop_flat (R' := R') (opt := opt) h.merged hs x p v al o kd hw hi' k
  refine ⟨pre, ai, ρs, ρ', hc, he, fun stk fstk hv => ?_, hx, hρ.regsOn_of_agree hA⟩
  rw [hh stk fstk hv]
  exact atomHit_congr (mergeT_agree S fa.temps a.regs) hS fstk

end Flat

/-- The only step of an atomic access that hits, and whose `aexec`
succeeds, is its labelled `Step.atomVol`. -/
theorem step_atomVol_det {P : List Mx.Unit} {FL : FlatLayout} {a : Act} {i : Mx.Instr} {is : List Mx.Instr}
    {t : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem} {ev : C.Event} {ρ : Regs} {m' : Mx.FMem}
    {l : Option C.Event} {t' : Mx.State} (hh : atomHit FL a stk i = true)
    (he : aexec P FL (vrsv FL a stk) a m i = .ok (ev, ρ, m'))
    (hs : Step P FL (.windows FL) (.run a (i :: is) t stk m) l t') :
    l = some ev ∧ t' = .run { a with regs := ρ } is t stk m' := by
  cases hs with
  | atomVol _ h =>
      have : aexec P FL (vrsv FL a stk) a m i = _ := h
      rw [he] at this; cases this; exact ⟨rfl, rfl⟩
  | atomVolWrong _ h =>
      have : aexec P FL (vrsv FL a stk) a m i = _ := h
      rw [he] at this; cases this
  | exec _ h0 => rw [hh] at h0; cases h0
  | execWrong h0 _ => rw [hh] at h0; cases h0
  | vol h | volWrong h => cases i <;> simp [atomHit] at hh <;> simp [vexec] at h
  | dynFault h0 _ _ | dynWrong h0 _ => cases i <;> simp [Instr.dynSizeReg] at h0 <;> simp [atomHit] at hh
  | _ => simp [atomHit] at hh

section Item

variable {gs : List Cfg.Unit} {O : Nat → List Rules.Rule × Bool} {opt : List Rules.Rule} {cb : Bool} {FL : FlatLayout}

/-- **A selected atomic operation** at a tile boundary: its operands'
code runs silently, then the access's step is the flat step's, silent
for an ordinary access and labelled with the flat event for a hit of a
volatile byte; an undefined flat access goes wrong silently. -/
theorem item_atom {a : Act} {code : List Mx.Instr} {term : Mx.Term}
    {stk : List Mx.Frame} {m : Mx.FMem} {fa : Cfg.FAct} {i : IR.Instr} {b : List Cfg.Inst} {fterm : Cfg.Term}
    {fstk : List Cfg.FFrame} {k : Nat} (hB : Bnd gs opt cb FL k a code term stk m fa (.op i :: b) fterm fstk)
    (hs : atomSelB i = true) :
    ItemOK gs O opt cb FL k a code term stk m fa (.op i :: b) fterm fstk := by
  obtain ⟨l, blk, hlb, hib⟩ := hB.body.head
  have hS : ∀ p ∈ i.temps, p ∈ selTemps fa.fn := fun p hp =>
    mem_selTemps_inst hlb hib hp (by cases i <;> simp_all [wonlyAt, atomSelB])
  have hve : ∀ p, i ≠ .vaEnd p := by rintro p rfl; cases hs
  have hf : ∀ o, i = .afence o → o = .seqCst := by rintro o rfl; cases o <;> simp_all [atomSelB]
  have hsf : ∀ o, i ≠ .asfence o := by rintro o rfl; cases hs
  have hnc : ∀ dst f sig args, i ≠ .call dst f sig args := by rintro _ _ _ _ rfl; cases hs
  have hnv : Cfg.isVol i = false := by cases i <;> simp_all [atomSelB, Cfg.isVol]
  have hvb := volByte_eq hB.act hB.srel
  cases hh : fa.atomHit FL fstk i with
  | false =>
    cases hfi : fa.instr FL (Cfg.instrReserved FL fa fstk i) (fun x => !Cfg.writableB gs FL fa.heap x) m i with
    | none => exact .inl (silentBad_wrong (Cfg.FStep.instrWrong hnc hnv hh hfi))
    | some r =>
    obtain ⟨temps, m'⟩ := r
    have hfi' : fa.instr FL (rsv FL a stk) (fun x => !writable (selUnits O gs) FL a.heap x) m i =
        some (temps, m') := by
      rw [writable_selUnits, hB.act.heap]; exact Cfg.FAct.instr_mono (rsv_le hB.act hB.srel i) hfi
    obtain ⟨pre, ai, ρs, ρ', hc, he, hhit, hx, hρ⟩ :=
      selAtom_on (R' := rsv FL a stk) (opt := opt) hB.act.on i hs hS hfi' k
    have hhm : atomHit FL { a with regs := ρs } stk ai = false := (hhit stk fstk hvb).trans hh
    have hstut : stut opt cb fa.fn k (.op i :: b) fterm = pre := by
      rw [stut_op _ _ _ _ _ _ hve hf hsf, hc, List.dropLast_concat]
    refine .inr ⟨ρs, m, ai :: selRest opt cb fa.fn (selInstr opt fa.fn i k).2 b fterm, ?_, hstut ▸ he, ?_, ?_⟩
    · rw [hB.code, hstut]
      simp only [selRest, selBody_cons, selInst, hc]
      simp
    · exact ⟨none, _, Step.exec hx hhm⟩
    · intro l' t' hs'
      obtain ⟨rfl, rfl⟩ := step_exec_det hx hhm hs'
      exact ⟨_, _, Plus.single' (Cfg.FStep.instr hfi), R.bnd (a := { a with regs := ρ' })
        (k := (selInstr opt fa.fn i k).2)
        { code := rfl, term := by rw [hB.term]; rfl, act := hB.act.update hρ, body := hB.body.tail, srel := hB.srel,
          sinv := hB.sinv, ainv := hB.ainv, out := hB.out, mem := hB.mem.dom (instr_dom hfi) } |>.rs⟩
  | true =>
    cases hfi : fa.avinstr FL (Cfg.accReserved FL fa fstk) (fun x => !Cfg.writableB gs FL fa.heap x) m i with
    | none => exact .inl (silentBad_wrong (Cfg.FStep.atomVolWrong hh hfi))
    | some r =>
    obtain ⟨ev, temps, m'⟩ := r
    have hfi' : fa.avinstr FL (vrsv FL a stk) (fun x => !writable (selUnits O gs) FL a.heap x) m i =
        some (ev, temps, m') := by
      rw [vrsv_eq hB.act hB.srel, writable_selUnits, hB.act.heap]; exact hfi
    obtain ⟨pre, ai, ρs, ρ', hc, he, hhit, hx, hρ⟩ :=
      selAtomHit_on (R' := rsv FL a stk) (opt := opt) hB.act.on i hs hS hfi' k
    have hhm : atomHit FL { a with regs := ρs } stk ai = true := (hhit stk fstk hvb).trans hh
    have hstut : stut opt cb fa.fn k (.op i :: b) fterm = pre := by
      rw [stut_op _ _ _ _ _ _ hve hf hsf, hc, List.dropLast_concat]
    refine .inr ⟨ρs, m, ai :: selRest opt cb fa.fn (selInstr opt fa.fn i k).2 b fterm, ?_, hstut ▸ he, ?_, ?_⟩
    · rw [hB.code, hstut]
      simp only [selRest, selBody_cons, selInst, hc]
      simp
    · exact ⟨some ev, _, Step.atomVol hhm hx⟩
    · intro l' t' hs'
      obtain ⟨rfl, rfl⟩ := step_atomVol_det hhm hx hs'
      exact ⟨_, _, Plus.single' (Cfg.FStep.atomVol hh hfi), R.bnd (a := { a with regs := ρ' })
        (k := (selInstr opt fa.fn i k).2)
        { code := rfl, term := by rw [hB.term]; rfl, act := hB.act.update hρ, body := hB.body.tail, srel := hB.srel,
          sinv := hB.sinv, ainv := hB.ainv, out := hB.out, mem := hB.mem.dom (avinstr_dom hfi) } |>.rs⟩

/-- **A selected bitwise read-modify-write** (not `armwSel`) at a tile
boundary, whose destination is write-only (`wonlyB`, which `scaleOkB`
asks): as `item_atom`, by `selAlock_on` and `selAlockHit_on`; its
destination is outside the related registers (`selTemps`). -/
theorem item_alock {a : Act} {code : List Mx.Instr} {term : Mx.Term}
    {stk : List Mx.Frame} {m : Mx.FMem} {fa : Cfg.FAct} {i : IR.Instr} {b : List Cfg.Inst} {fterm : Cfg.Term}
    {fstk : List Cfg.FFrame} {k : Nat} {t : Sty} {op : ARmwOp} {x : Temp t} {p : Expr .ptr} {v : Expr t} {al : Nat}
    {o : LeanCFrontend.Ast.MemOrder} {kd : LoadKind} (hi : i = .armw op x p v al o kd)
    (hB : Bnd gs opt cb FL k a code term stk m fa (.op i :: b) fterm fstk)
    (hs : armwSel op = false) (hw : wonlyB fa.fn (x.idx, t) = true) :
    ItemOK gs O opt cb FL k a code term stk m fa (.op i :: b) fterm fstk := by
  subst hi
  obtain ⟨l, blk, hlb, hib⟩ := hB.body.head
  have hS : ∀ q ∈ p.temps ++ v.temps, q ∈ selTemps fa.fn := fun q hq =>
    mem_selTemps_inst hlb hib (by
        simp only [instTemps, IR.Instr.temps, List.mem_append, List.mem_cons] at hq ⊢
        rcases hq with hq | hq <;> simp [hq])
      (by simp [wonlyAt, hq])
  have hxS : (x.idx, t) ∉ selTemps fa.fn := by simp [selTemps, hw]
  have hve : ∀ q, IR.Instr.armw op x p v al o kd ≠ .vaEnd q := by intro q h; cases h
  have hf : ∀ o', IR.Instr.armw op x p v al o kd = .afence o' → o' = .seqCst := by intro o' h; cases h
  have hnc : ∀ dst f sig args, IR.Instr.armw op x p v al o kd ≠ .call dst f sig args := by
    intro _ _ _ _ h; cases h
  have hnv : Cfg.isVol (IR.Instr.armw op x p v al o kd) = false := rfl
  have hvb := volByte_eq hB.act hB.srel
  cases hh : fa.atomHit FL fstk (IR.Instr.armw op x p v al o kd) with
  | false =>
    cases hfi : fa.instr FL (Cfg.instrReserved FL fa fstk (IR.Instr.armw op x p v al o kd)) (fun x => !Cfg.writableB gs FL fa.heap x) m (IR.Instr.armw op x p v al o kd) with
    | none => exact .inl (silentBad_wrong (Cfg.FStep.instrWrong hnc hnv hh hfi))
    | some r =>
    obtain ⟨temps, m'⟩ := r
    have hfi' : fa.instr FL (rsv FL a stk) (fun x => !writable (selUnits O gs) FL a.heap x) m (IR.Instr.armw op x p v al o kd) =
        some (temps, m') := by
      rw [writable_selUnits, hB.act.heap]; exact Cfg.FAct.instr_mono (rsv_le hB.act hB.srel (IR.Instr.armw op x p v al o kd)) hfi
    obtain ⟨pre, ai, ρs, ρ', hc, he, hhit, hx, hρ⟩ :=
      selAlock_on (R' := rsv FL a stk) (opt := opt) hB.act.on hs x p v al o kd hS hxS hw hfi' k
    have hhm : atomHit FL { a with regs := ρs } stk ai = false := (hhit stk fstk hvb).trans hh
    have hstut : stut opt cb fa.fn k (.op (IR.Instr.armw op x p v al o kd) :: b) fterm = pre := by
      rw [stut_op _ _ _ _ _ _ hve hf, hc, List.dropLast_concat]
    refine .inr ⟨ρs, m, ai :: selRest opt cb fa.fn (selInstr opt fa.fn (IR.Instr.armw op x p v al o kd) k).2 b fterm, ?_, hstut ▸ he, ?_, ?_⟩
    · rw [hB.code, hstut]
      simp only [selRest, selBody_cons, selInst, hc]
      simp
    · exact ⟨none, _, Step.exec hx hhm⟩
    · intro l' t' hs'
      obtain ⟨rfl, rfl⟩ := step_exec_det hx hhm hs'
      exact ⟨_, _, Plus.single' (Cfg.FStep.instr hfi), R.bnd (a := { a with regs := ρ' })
        (k := (selInstr opt fa.fn (IR.Instr.armw op x p v al o kd) k).2)
        { code := rfl, term := by rw [hB.term]; rfl, act := hB.act.update hρ, body := hB.body.tail, srel := hB.srel,
          sinv := hB.sinv, ainv := hB.ainv, out := hB.out, mem := hB.mem.dom (instr_dom hfi) } |>.rs⟩
  | true =>
    cases hfi : fa.avinstr FL (Cfg.accReserved FL fa fstk) (fun x => !Cfg.writableB gs FL fa.heap x) m (IR.Instr.armw op x p v al o kd) with
    | none => exact .inl (silentBad_wrong (Cfg.FStep.atomVolWrong hh hfi))
    | some r =>
    obtain ⟨ev, temps, m'⟩ := r
    have hfi' : fa.avinstr FL (vrsv FL a stk) (fun x => !writable (selUnits O gs) FL a.heap x) m (IR.Instr.armw op x p v al o kd) =
        some (ev, temps, m') := by
      rw [vrsv_eq hB.act hB.srel, writable_selUnits, hB.act.heap]; exact hfi
    obtain ⟨pre, ai, ρs, ρ', hc, he, hhit, hx, hρ⟩ :=
      selAlockHit_on (R' := rsv FL a stk) (opt := opt) hB.act.on hs x p v al o kd hS hxS hw hfi' k
    have hhm : atomHit FL { a with regs := ρs } stk ai = true := (hhit stk fstk hvb).trans hh
    have hstut : stut opt cb fa.fn k (.op (IR.Instr.armw op x p v al o kd) :: b) fterm = pre := by
      rw [stut_op _ _ _ _ _ _ hve hf, hc, List.dropLast_concat]
    refine .inr ⟨ρs, m, ai :: selRest opt cb fa.fn (selInstr opt fa.fn (IR.Instr.armw op x p v al o kd) k).2 b fterm, ?_, hstut ▸ he, ?_, ?_⟩
    · rw [hB.code, hstut]
      simp only [selRest, selBody_cons, selInst, hc]
      simp
    · exact ⟨some ev, _, Step.atomVol hhm hx⟩
    · intro l' t' hs'
      obtain ⟨rfl, rfl⟩ := step_atomVol_det hhm hx hs'
      exact ⟨_, _, Plus.single' (Cfg.FStep.atomVol hh hfi), R.bnd (a := { a with regs := ρ' })
        (k := (selInstr opt fa.fn (IR.Instr.armw op x p v al o kd) k).2)
        { code := rfl, term := by rw [hB.term]; rfl, act := hB.act.update hρ, body := hB.body.tail, srel := hB.srel,
          sinv := hB.sinv, ainv := hB.ainv, out := hB.out, mem := hB.mem.dom (avinstr_dom hfi) } |>.rs⟩

/-- **A selected bitwise read-modify-write whose destination is not
write-only** (`aloop`, PR A7) at a tile boundary, where its access hits
no volatile byte (`hnh`): as `item_atom`'s ordinary case, by
`selAloop_on`; its destination is a related register (`selTemps`), which
`aloop` writes with the old word. A hit is not simulated: `Mx.aexec` has
no `aloop` case, and how the loop's hit matches the source is ledger
233's (docs/design/ATOMICS.md, A7). So this lemma is not in `Correct`'s
dispatch, and `scaleOkB` refuses the case. -/
theorem item_aloop {a : Act} {code : List Mx.Instr} {term : Mx.Term}
    {stk : List Mx.Frame} {m : Mx.FMem} {fa : Cfg.FAct} {i : IR.Instr} {b : List Cfg.Inst} {fterm : Cfg.Term}
    {fstk : List Cfg.FFrame} {k : Nat} {t : Sty} {op : ARmwOp} {x : Temp t} {p : Expr .ptr} {v : Expr t} {al : Nat}
    {o : LeanCFrontend.Ast.MemOrder} {kd : LoadKind} (hi : i = .armw op x p v al o kd)
    (hB : Bnd gs opt cb FL k a code term stk m fa (.op i :: b) fterm fstk)
    (hs : armwSel op = false) (hw : wonlyB fa.fn (x.idx, t) = false) (hnh : fa.atomHit FL fstk i = false) :
    ItemOK gs O opt cb FL k a code term stk m fa (.op i :: b) fterm fstk := by
  subst hi
  obtain ⟨l, blk, hlb, hib⟩ := hB.body.head
  have hS : ∀ q ∈ (IR.Instr.armw op x p v al o kd).temps, q ∈ selTemps fa.fn := fun q hq => by
    by_cases hqx : q = (x.idx, t)
    · subst hqx
      exact mem_selTemps hlb (by
        simp only [blockTemps, List.mem_append, List.mem_flatMap]
        exact .inl (.inr ⟨_, hib, by simpa [instTemps] using hq⟩)) hw
    · exact mem_selTemps_inst hlb hib (by simpa [instTemps] using hq)
        (by simp only [wonlyAt, beq_iff_eq]; simp [Ne.symm hqx])
  have hve : ∀ q, IR.Instr.armw op x p v al o kd ≠ .vaEnd q := by intro q h; cases h
  have hf : ∀ o', IR.Instr.armw op x p v al o kd = .afence o' → o' = .seqCst := by intro o' h; cases h
  have hsf : ∀ o', IR.Instr.armw op x p v al o kd ≠ .asfence o' := by intro o' h; cases h
  have hnc : ∀ dst f sig args, IR.Instr.armw op x p v al o kd ≠ .call dst f sig args := by
    intro _ _ _ _ h; cases h
  have hnv : Cfg.isVol (IR.Instr.armw op x p v al o kd) = false := rfl
  have hvb := volByte_eq hB.act hB.srel
  cases hfi : fa.instr FL (Cfg.instrReserved FL fa fstk (IR.Instr.armw op x p v al o kd)) (fun x => !Cfg.writableB gs FL fa.heap x) m (IR.Instr.armw op x p v al o kd) with
  | none => exact .inl (silentBad_wrong (Cfg.FStep.instrWrong hnc hnv hnh hfi))
  | some r =>
  obtain ⟨temps, m'⟩ := r
  have hfi' : fa.instr FL (rsv FL a stk) (fun x => !writable (selUnits O gs) FL a.heap x) m (IR.Instr.armw op x p v al o kd) =
      some (temps, m') := by
    rw [writable_selUnits, hB.act.heap]; exact Cfg.FAct.instr_mono (rsv_le hB.act hB.srel (IR.Instr.armw op x p v al o kd)) hfi
  obtain ⟨pre, ai, ρs, ρ', hc, he, hhit, hx, hρ⟩ :=
    selAloop_on (R' := rsv FL a stk) (opt := opt) hB.act.on hs x p v al o kd hS hw hfi' k
  have hhm : atomHit FL { a with regs := ρs } stk ai = false := (hhit stk fstk hvb).trans hnh
  have hstut : stut opt cb fa.fn k (.op (IR.Instr.armw op x p v al o kd) :: b) fterm = pre := by
    rw [stut_op _ _ _ _ _ _ hve hf hsf, hc, List.dropLast_concat]
  refine .inr ⟨ρs, m, ai :: selRest opt cb fa.fn (selInstr opt fa.fn (IR.Instr.armw op x p v al o kd) k).2 b fterm, ?_, hstut ▸ he, ?_, ?_⟩
  · rw [hB.code, hstut]
    simp only [selRest, selBody_cons, selInst, hc]
    simp
  · exact ⟨none, _, Step.exec hx hhm⟩
  · intro l' t' hs'
    obtain ⟨rfl, rfl⟩ := step_exec_det hx hhm hs'
    exact ⟨_, _, Plus.single' (Cfg.FStep.instr hfi), R.bnd (a := { a with regs := ρ' })
      (k := (selInstr opt fa.fn (IR.Instr.armw op x p v al o kd) k).2)
      { code := rfl, term := by rw [hB.term]; rfl, act := hB.act.update hρ, body := hB.body.tail, srel := hB.srel,
        sinv := hB.sinv, ainv := hB.ainv, out := hB.out, mem := hB.mem.dom (instr_dom hfi) } |>.rs⟩

end Item

end VerifiedCC.Backend.X64.Select
