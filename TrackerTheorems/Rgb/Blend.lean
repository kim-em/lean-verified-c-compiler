/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Rgb.BlendBody
import TrackerTheorems.Rgb.Model
import TrackerTheorems.Logic.Nodes

/-!
# A call of `blend`

**A call of `blend(r1, g1, b1, r2, g2, b2, alpha)` returns
`Rgb.blend r1 g1 b1 r2 g2 b2 alpha`** (`body_spec`, `exec_blendRet`): for
seven `unsigned` arguments (values below `2 ^ 32`), from a memory placed
with its live blocks below a stack slot (`CallSlot`), every execution of
the body binds the parameters (`bindParams_blend`), allocates and
initialises the locals `r`, `g` and `b` (`exec_initInt`, the channels'
values by `pv_chan`), and returns the packed value (`pv_pack`), its
blocks to die keeping the caller's memory (`Keeps`) and a placement
agreeing with the caller's (`Post`).

For a caller, a ready call of `blend` in an expression has a call step
(`callStep_blend`), into the units (`BlendBlock.internal`), and every
execution from that step returns into the caller's expression the value
`blend …`, the memory kept (`exec_blendRet`): the form `exec_calls`'s
premise for a call takes.
-/

namespace TrackerTheorems.Rgb

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The values -/

theorem uint_ne_bool : (IntKind.uint != IntKind.bool) = true := rfl
theorem int_ne_bool : (IntKind.int != IntKind.bool) = true := rfl

theorem chan_lt (c1 c2 alpha : Nat) : chan c1 c2 alpha < 2 ^ 32 := by
  unfold chan u32; omega

/-- **A channel's initialiser** has the value `chan`. -/
theorem pv_chan {X : Ctx} {M : Mem} {c1 c2 : String} {x1 x2 al : Nat}
    (h1 : readVal X M (.local c1) tU = some (x1 : Int)) (h2 : readVal X M (.local c2) tU = some (x2 : Int))
    (ha : readVal X M (.local "alpha") tU = some (al : Int)) (hal : al < 2 ^ 32) (l : List SrcPos) :
    pureVal X M (chanE c1 c2 l) = some (chan x1 x2 al : Nat) := by
  simp [pureVal, intTy, arithIntOf, intArith, h1, h2, ha, Expr.ty, QualType.ty, QualType.quals, wrapU, uint_ne_bool]
  have e1 : ((255 - (al : Int)) % 4294967296) = (((255 + 2 ^ 32 - al) % 2 ^ 32 : Nat) : Int) := by omega
  unfold chan u32
  rw [e1]
  generalize (255 + 2 ^ 32 - al) % 2 ^ 32 = w
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_emod, Int.natCast_ediv, Int.natCast_pow]
  generalize (x1 : Int) * al = A
  generalize (x2 : Int) * w = B
  omega

/-- **The returned expression** has the value of the channels packed. -/
theorem pv_pack {X : Ctx} {M : Mem} {r g b : Nat}
    (h1 : readVal X M (.local "r") tU = some (r : Int)) (h2 : readVal X M (.local "g") tU = some (g : Int))
    (h3 : readVal X M (.local "b") tU = some (b : Int)) (hb : b < 2 ^ 32) (l : List SrcPos) :
    pureVal X M (packE l) = some (u32 (r <<< 16) ||| u32 (g <<< 8) ||| b : Nat) := by
  simp [pureVal, intTy, arithIntOf, intArith, h1, h2, h3, Expr.ty, QualType.ty, QualType.quals, wrapU, uint_ne_bool,
    int_ne_bool]
  have e1 : ((r : Int) * 65536 % 4294967296).toNat % 4294967296 = u32 (r <<< 16) := by
    rw [Nat.shiftLeft_eq]; unfold u32; omega
  have e2 : ((g : Int) * 256 % 4294967296).toNat % 4294967296 = u32 (g <<< 8) := by
    rw [Nat.shiftLeft_eq]; unfold u32; omega
  rw [e1, e2, Nat.mod_eq_of_lt hb]

/-! ### The link and the frame -/

/-- What the proof of `blend` assumes of the link: unit `u` defines
`blend`, whose block is `bb`, and its globals are below `N`. -/
structure Link (L : Linked) (u : Nat) (bb N : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  defn : L.funDefIn u "blend" = some (blendDecl, blendBody)
  compat : L.CompatTy u u (.function blendFty) (.function blendFty)
  argCompat : L.CompatTy u u (.int .uint) (.int .uint)
  resolve : L.resolve u "blend" = some bb
  globals : ∀ s b, L.resolve u s = some b → b < N

theorem Link.bb_lt {L : Linked} {u bb N : Nat} (hL : Link L u bb N) : bb < N := hL.globals _ _ hL.resolve

/-- `blend`'s block, live, in `m`. -/
abbrev BlendBlock (u : Nat) (bb : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks bb = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "blend"

/-- `blend`'s block is a definition of the units, not variadic, with no
volatile parameter (what `CallsInternal` asks of a call of it). -/
theorem BlendBlock.internal {L : Linked} {u bb N : Nat} (hL : Link L u bb N) {m : Mem} (hfb : BlendBlock u bb m)
    {blk : Block} (hb : m.blocks bb = some blk) :
    ∃ u' sym d body, blk.kind = .function (some u') sym ∧ L.funDefIn u' sym = some (d, body) ∧
      d.type.variadic = false ∧ hasVolParam body = false ∧
      retInMem L.target (L.comps u') (L.enums u') d.type.ret.ty = false := by
  obtain ⟨blk', hb', -, hkd⟩ := hfb
  rw [hb] at hb'; cases hb'
  exact ⟨u, "blend", blendDecl, blendBody, hkd, hL.defn, blendDecl_variadic, blendBody_hasVolParam, rfl⟩

/-- The arguments `r1, g1, b1, r2, g2, b2, alpha`, as `unsigned` values. -/
abbrev bArgs (r1 g1 b1 r2 g2 b2 alpha : Nat) : List Int :=
  [(r1 : Int), (g1 : Int), (b1 : Int), (r2 : Int), (g2 : Int), (b2 : Int), (alpha : Int)]

/-- `blend`'s activation, its parameters in the blocks `b` to `b + 6`. -/
abbrev bAct (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u blendDecl blendBody) bNames b

/-- The activation of `blend`'s block, its locals in the blocks `b + 7`
to `b + 9`. -/
abbrev bodyAct (u : Nat) (b : BlockId) : Act := bindFrom (bAct u b) lNames (b + 7)

/-- The continuation of `blend`'s `return`: the end of its block, then
of its body. -/
abbrev retK (b : BlockId) : Cont := .seq [] (.endBlock (List.range' (b + 7) 3) (.endBlock (List.range' b 7) .stop))

/-- The memory at `blend`'s entry from `m`, its parameters pushed. -/
abbrev bEntry (L : Linked) (u : Nat) (m : Mem) (xs : List Int) : Mem :=
  pushArgs (L.declTy u) m blendBody.params.toList (xs.map .int)

/-- **What a call of `blend` from `m` ends in**: its return of `v`, in a
memory whose blocks, once the frame's die, keep `m`, with a placement
agreeing with `m`'s, `pl`. -/
def Post (u : Nat) (m : Mem) (pl : BlockId → Nat) (v : Nat) (stk : List Frame) (s : State) : Prop :=
  ∃ m₂, s = .ret (.int v) (retK m.next) (bodyAct u m.next) stk m₂ ∧ Keeps m (m₂.freeAll (retK m.next).scopes) ∧
    ∃ pl₂, Consistent (m₂.freeAll (retK m.next).scopes) pl₂ ∧ ∀ b, b < m.next → pl₂ b = pl b

section
variable {L : Linked} {u : Nat} {r1 g1 b1 r2 g2 b2 alpha : Nat}

theorem args_fit (hT : L.target = Target.x86_64_linux) (hlt : ∀ x ∈ [r1, g1, b1, r2, g2, b2, alpha], x < 2 ^ 32) :
    ArgsFit L.target blendBody.params.toList ((bArgs r1 g1 b1 r2 g2 b2 alpha).map .int) := by
  refine ArgsFit.of_ints (bP_int hT) (fun x hx => ?_) rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact fits_unsigned (by simpa using hlt _ (by simp))

/-- **`blend`'s parameters bound**: seven `unsigned` cells, at the next
blocks. -/
theorem bindParams_blend (hT : L.target = Target.x86_64_linux)
    (hlt : ∀ x ∈ [r1, g1, b1, r2, g2, b2, alpha], x < 2 ^ 32) {m : Mem} {pl : BlockId → Nat} {X : Nat}
    (hs : CallSlot m pl X) :
    BindParams L (Act.start u blendDecl blendBody) m blendBody.params.toList
      ((bArgs r1 g1 b1 r2 g2 b2 alpha).map Val.int) (bAct u m.next) (bEntry L u m (bArgs r1 g1 b1 r2 g2 b2 alpha))
      (List.range' m.next 7) := by
  have := bindParams_args (args_fit hT hlt) (a := Act.start u blendDecl blendBody) hs
  rwa [blendBody_names] at this

theorem bindParams_blend_inv (hT : L.target = Target.x86_64_linux)
    (hlt : ∀ x ∈ [r1, g1, b1, r2, g2, b2, alpha], x < 2 ^ 32) {m : Mem} {a' : Act} {m' : Mem} {bs : List BlockId}
    (h : BindParams L (Act.start u blendDecl blendBody) m blendBody.params.toList
      ((bArgs r1 g1 b1 r2 g2 b2 alpha).map Val.int) a' m' bs) :
    bs = List.range' m.next 7 ∧ a' = bAct u m.next ∧ m' = bEntry L u m (bArgs r1 g1 b1 r2 g2 b2 alpha) := by
  have := bindParams_args_inv (args_fit hT hlt) h
  rwa [blendBody_names] at this
end

/-! ### The body -/

section
variable {L : Linked} {u : Nat}

/-- **`blend`'s body returns `blend r1 g1 b1 r2 g2 b2 alpha`**: from a
call with seven `unsigned` arguments, in a memory `m` placed by `pl`
with its live blocks below the stack slot `X`, every execution of the
body returns that value (`Post`). -/
theorem body_spec (hT : L.target = Target.x86_64_linux) (E : EnvSpec) (log : List Event)
    {r1 g1 b1 r2 g2 b2 alpha : Nat} (hlt : ∀ x ∈ [r1, g1, b1, r2, g2, b2, alpha], x < 2 ^ 32)
    {m : Mem} {pl : BlockId → Nat} {X : Nat} (stk : List Frame) (hs : CallSlot m pl X) :
    Exec L E log (Post u m pl (blend r1 g1 b1 r2 g2 b2 alpha) stk)
      (.stmt blendBody.body (.endBlock (List.range' m.next 7) .stop) (bAct u m.next) stk
        (bEntry L u m (bArgs r1 g1 b1 r2 g2 b2 alpha))) := by
  have hargs := args_fit hT hlt
  have hp₀ := pushArgs_pushed (dt := L.declTy u) hargs m
  have hn₀ : (bEntry L u m (bArgs r1 g1 b1 r2 g2 b2 alpha)).next = m.next + 7 := pushArgs_next hargs m
  obtain ⟨pl₀, hs₀, hag₀⟩ := hs.pushArgs (dt := L.declTy u) hargs
  have hpc : ∀ i (hi : i < 7), cellVal (bEntry L u m (bArgs r1 g1 b1 r2 g2 b2 alpha)) (m.next + i) 4 false 4 =
      some (bArgs r1 g1 b1 r2 g2 b2 alpha)[i] :=
    fun i hi => pushArgs_cell hargs m i (by simpa using hi) (List.getElem_map ..) (bP_int hT _ (List.getElem_mem _))
  obtain ⟨l₁, l₂, l₃, l₄, hb⟩ := blendBody_body
  rw [hb]
  obtain ⟨m₁, hal, hp₁, hc₁, pl₁, hs₁, hag₁⟩ := allocLocals_objs (L := L) (xs := lNames) (a := bAct u m.next)
    (fun x hx => ⟨bVar x, 4, localVar_blend (by simp [Act.start]) (.inr hx), (bVar_int hT (.inr hx)).obj⟩) hs₀
  rw [hn₀] at hal hc₁
  refine exec_block hal ?_
  -- The variables: their blocks and reads.
  have hbody : (bodyAct u m.next).body = blendBody := by simp [Act.start]
  have hrd : ∀ {M : Mem} {x : String} {bk : BlockId} {v : Nat}, (x ∈ bNames ∨ x ∈ lNames) →
      (bodyAct u m.next).locals x = some bk → cellVal M bk 4 false 4 = some (v : Int) →
      readVal ⟨L, bodyAct u m.next⟩ M (.local x) tU = some (v : Int) := by
    intro M x bk v hx hbk hc
    have := readVal_intVar (L := L) hbk (localVar_blend hbody hx) (bVar_int hT hx) hc
    rwa [bVar_type x hx] at this
  have hpar : ∀ i (hi : i < 7), cellVal m₁ (m.next + i) 4 false 4 = some (bArgs r1 g1 b1 r2 g2 b2 alpha)[i] := by
    intro i hi
    rw [← hpc i hi]
    simp only [cellVal, hp₁.old _ (show m.next + i < (bEntry L u m (bArgs r1 g1 b1 r2 g2 b2 alpha)).next by
      rw [hn₀]; bomega)]
  have hl : ∀ {i : Nat} (hi : i < 7), (bodyAct u m.next).locals bNames[i] = some (m.next + i) := by
    intro i hi
    rw [bodyAct, bindFrom_locals_not _ (by revert hi i; decide)]
    exact bindFrom_locals (xs := bNames) _ i hi (by decide)
  have l_r : (bodyAct u m.next).locals "r" = some (m.next + 7) :=
    bindFrom_locals (xs := lNames) _ 0 (by decide) (by decide)
  have l_g : (bodyAct u m.next).locals "g" = some (m.next + 7 + 1) :=
    bindFrom_locals (xs := lNames) _ 1 (by decide) (by decide)
  have l_b : (bodyAct u m.next).locals "b" = some (m.next + 7 + 2) :=
    bindFrom_locals (xs := lNames) _ 2 (by decide) (by decide)
  have hparams : ∀ {M : Mem},
      (∀ j (hj : j < 7), cellVal M (m.next + j) 4 false 4 = some (bArgs r1 g1 b1 r2 g2 b2 alpha)[j]) →
      readVal ⟨L, bodyAct u m.next⟩ M (.local "r1") tU = some (r1 : Int) ∧
      readVal ⟨L, bodyAct u m.next⟩ M (.local "g1") tU = some (g1 : Int) ∧
      readVal ⟨L, bodyAct u m.next⟩ M (.local "b1") tU = some (b1 : Int) ∧
      readVal ⟨L, bodyAct u m.next⟩ M (.local "r2") tU = some (r2 : Int) ∧
      readVal ⟨L, bodyAct u m.next⟩ M (.local "g2") tU = some (g2 : Int) ∧
      readVal ⟨L, bodyAct u m.next⟩ M (.local "b2") tU = some (b2 : Int) ∧
      readVal ⟨L, bodyAct u m.next⟩ M (.local "alpha") tU = some (alpha : Int) := by
    intro M h
    exact ⟨hrd (by simp) (hl (i := 0) (by decide)) (h 0 (by decide)),
      hrd (by simp) (hl (i := 1) (by decide)) (h 1 (by decide)),
      hrd (by simp) (hl (i := 2) (by decide)) (h 2 (by decide)),
      hrd (by simp) (hl (i := 3) (by decide)) (h 3 (by decide)),
      hrd (by simp) (hl (i := 4) (by decide)) (h 4 (by decide)),
      hrd (by simp) (hl (i := 5) (by decide)) (h 5 (by decide)),
      hrd (by simp) (hl (i := 6) (by decide)) (h 6 (by decide))⟩
  have hlv : ∀ {x : String}, x ∈ lNames → (bAct u m.next).localVar x = some (bVar x) :=
    fun hx => localVar_blend (by simp [Act.start]) (.inr hx)
  have hlv' : ∀ {x : String}, x ∈ lNames → (bodyAct u m.next).localVar x = some (bVar x) :=
    fun hx => localVar_blend hbody (.inr hx)
  have hiv : ∀ {x : String}, x ∈ lNames → IntVar L.target (bVar x) 4 false := fun hx => bVar_int hT (.inr hx)
  have hal : alpha < 2 ^ 32 := hlt alpha (by simp)
  -- `unsigned r = …;`
  have hcr := chan_lt r1 r2 alpha
  have hcg := chan_lt g1 g2 alpha
  have hcb := chan_lt b1 b2 alpha
  have hr₀ : CellAt m₁ (m.next + 7) 4 4 := hc₁ 0 (by decide) (hlv (by simp)) (hiv (by simp)).obj
  obtain ⟨p1, -, -, p4, -, -, p7⟩ := hparams hpar
  refine exec_nullSeq (exec_initInt l_r (hlv' (by simp)) (hiv (by simp)) hr₀ (pv_chan p1 p4 p7 hal l₁) ?_)
  -- `unsigned g = …;`
  have hne : ∀ {i j : Nat}, i < 7 → m.next + i ≠ m.next + 7 + j := fun _ => by bomega
  have hpar₂ : ∀ i (hi : i < 7), cellVal (storeMem m₁ (m.next + 7) 4 (chan r1 r2 alpha : Nat)) (m.next + i) 4 false 4 =
      some (bArgs r1 g1 b1 r2 g2 b2 alpha)[i] := fun i hi => by
    rw [cellVal_storeMem_ne (by have := hne (j := 0) hi; simpa using this)]; exact hpar i hi
  have hg₀ : CellAt (storeMem m₁ (m.next + 7) 4 (chan r1 r2 alpha : Nat)) (m.next + 7 + 1) 4 4 :=
    cellAt_storeMem_ne (by bomega) (hc₁ 1 (by decide) (hlv (by simp)) (hiv (by simp)).obj)
  obtain ⟨-, q2, -, -, q5, -, q7⟩ := hparams hpar₂
  refine exec_nullSeq (exec_initInt l_g (hlv' (by simp)) (hiv (by simp)) hg₀ (pv_chan q2 q5 q7 hal l₂) ?_)
  -- `unsigned b = …;`
  have hpar₃ : ∀ i (hi : i < 7), cellVal (storeMem (storeMem m₁ (m.next + 7) 4 (chan r1 r2 alpha : Nat))
      (m.next + 7 + 1) 4 (chan g1 g2 alpha : Nat)) (m.next + i) 4 false 4 = some (bArgs r1 g1 b1 r2 g2 b2 alpha)[i] :=
    fun i hi => by rw [cellVal_storeMem_ne (hne hi)]; exact hpar₂ i hi
  have hb₀ : CellAt (storeMem (storeMem m₁ (m.next + 7) 4 (chan r1 r2 alpha : Nat)) (m.next + 7 + 1) 4
      (chan g1 g2 alpha : Nat)) (m.next + 7 + 2) 4 4 :=
    cellAt_storeMem_ne (by bomega) (cellAt_storeMem_ne (by bomega) (hc₁ 2 (by decide) (hlv (by simp)) (hiv (by simp)).obj))
  obtain ⟨-, -, s3, -, -, s6, s7⟩ := hparams hpar₃
  refine exec_nullSeq (exec_initInt l_b (hlv' (by simp)) (hiv (by simp)) hb₀ (pv_chan s3 s6 s7 hal l₃) ?_)
  -- `return r << 16 | g << 8 | b;`
  have hw : ∀ {c : Nat}, c < 2 ^ 32 → wrapInt false 4 (c : Int) = c :=
    fun hc => (hiv (x := "r") (by simp)).wrap (fits_unsigned hc)
  have hrv : cellVal (storeMem (storeMem (storeMem m₁ (m.next + 7) 4 (chan r1 r2 alpha : Nat)) (m.next + 7 + 1) 4
      (chan g1 g2 alpha : Nat)) (m.next + 7 + 2) 4 (chan b1 b2 alpha : Nat)) (m.next + 7) 4 false 4 =
      some ((chan r1 r2 alpha : Nat) : Int) := by
    rw [cellVal_storeMem_ne (by bomega), cellVal_storeMem_ne (by bomega), cellVal_storeMem' hr₀, hw hcr]
  have hgv : cellVal (storeMem (storeMem (storeMem m₁ (m.next + 7) 4 (chan r1 r2 alpha : Nat)) (m.next + 7 + 1) 4
      (chan g1 g2 alpha : Nat)) (m.next + 7 + 2) 4 (chan b1 b2 alpha : Nat)) (m.next + 7 + 1) 4 false 4 =
      some ((chan g1 g2 alpha : Nat) : Int) := by
    rw [cellVal_storeMem_ne (by bomega), cellVal_storeMem' hg₀, hw hcg]
  have hbv : cellVal (storeMem (storeMem (storeMem m₁ (m.next + 7) 4 (chan r1 r2 alpha : Nat)) (m.next + 7 + 1) 4
      (chan g1 g2 alpha : Nat)) (m.next + 7 + 2) 4 (chan b1 b2 alpha : Nat)) (m.next + 7 + 2) 4 false 4 =
      some ((chan b1 b2 alpha : Nat) : Int) := by
    rw [cellVal_storeMem' hb₀, hw hcb]
  refine exec_nullSeq (exec_ret (pv_pack (hrd (by simp) l_r hrv) (hrd (by simp) l_g hgv) (hrd (by simp) l_b hbv) hcb l₄)
    (.done ⟨_, rfl, ?_⟩))
  -- The frame's blocks die.
  have hp₄ := ((hp₁.store (b := m.next + 7) (by rw [hn₀]; bomega) 4 (chan r1 r2 alpha : Nat)).store
    (b := m.next + 7 + 1) (by rw [hn₀]; bomega) 4 (chan g1 g2 alpha : Nat)).store (b := m.next + 7 + 2)
    (by rw [hn₀]; bomega) 4
    (chan b1 b2 alpha : Nat)
  have hs₄ := ((hs₁.store (m.next + 7) 4 (chan r1 r2 alpha : Nat)).store (m.next + 7 + 1) 4
    (chan g1 g2 alpha : Nat)).store (m.next + 7 + 2) 4 (chan b1 b2 alpha : Nat)
  have hsc : ∀ M : Mem, M.freeAll (retK m.next).scopes = (M.freeAll (List.range' (m.next + 7) 3)).freeAll
      (List.range' m.next 7) := fun M => by
    simp only [Cont.scopes, List.append_nil, freeAll_append]
  rw [hsc]
  have hk := Keeps.frame hs.fresh hs₀.fresh hp₀ hp₄ (Keeps.refl hs₄.fresh)
  have hc := Keeps.frame_consistent hs₀.fresh hp₀ hp₄ (Keeps.refl hs₄.fresh) hs₄.cons
  rw [hn₀] at hk hc
  exact ⟨hk, pl₁, hc, fun b hb => by rw [hag₁ b (by rw [hn₀]; bomega), hag₀ b hb]⟩
end

/-! ### A call -/

section
variable {L : Linked} {u bb N : Nat} {r1 g1 b1 r2 g2 b2 alpha : Nat}

/-- **A ready call of `blend` has a step**: into the body, from a
memory with a stack slot (`CallSlot`) and `blend`'s block live, its
seven arguments `unsigned` values below `2 ^ 32`. -/
theorem callStep_blend (hL : Link L u bb N) {E : EnvSpec} {log : List Event} {a : Act} (ha : a.unit = u)
    {m : Mem} {pl : BlockId → Nat} {X : Nat} (hs : CallSlot m pl X) (hfb : BlendBlock u bb m)
    (hlt : ∀ x ∈ [r1, g1, b1, r2, g2, b2, alpha], x < 2 ^ 32) {r : RExpr} {c : ExprCont} {k : Cont}
    {stk : List Frame} {fn : Ast.Expr} {args : Array Ast.Expr} {gen : Bool} {ty : QualType} {kids : List RExpr}
    {x e' : RExpr} {fps : List Footprint} (hplug : Plug r (.op (.call fn args blendFty gen) ty kids) x e')
    (hv : valsOf kids = some (.ptr (.blk bb 0 .whole) :: (bArgs r1 g1 b1 r2 g2 b2 alpha).map Val.int, fps))
    (hfps : ∀ f ∈ fps, Reads f) (hty : args.toList.map (·.ty.ty) = List.replicate 7 (.int .uint)) :
    ∃ s, CallStep L E log r c k a stk m none s := by
  obtain ⟨e'', hp'⟩ := VerifiedCC.Logic.Plug.any hplug (.hole fps.flatten)
  obtain ⟨blk, hblk, hal, hkd⟩ := hfb
  have hc : L.CompatTy a.unit u (.int .uint) (.int .uint) := by rw [ha]; exact hL.argCompat
  refine ⟨_, .internal hp' hv (noConflict_reads hfps) rfl hblk hal hkd hL.defn blendDecl_variadic
    (by rw [ha, blendDecl_type]; exact hL.compat) ?_ ?_ blendBody_hasVolParam rfl (bindParams_blend hL.target hlt hs)⟩
  · rw [hty, blendBody_incoming]
    exact .cons (.inl hc) (.cons (.inl hc) (.cons (.inl hc) (.cons (.inl hc) (.cons (.inl hc) (.cons (.inl hc)
      (.cons (.inl hc) .nil))))))
  · intro w hw
    simp only [List.mem_map] at hw
    obtain ⟨y, -, rfl⟩ := hw
    simp [Passable, Val.Indet]

/-- **A call of `blend` returns `blend r1 g1 b1 r2 g2 b2 alpha`** into
its caller's expression: from the state a call step of a caller's
expression `e` enters (`CallStep.internal`, with `blend`'s parameters
bound to seven `unsigned` values below `2 ^ 32`), in a memory `m` with
a stack slot, every execution returns the value into `e` (`PlugRet`),
in a memory `M` that keeps `m` (`Keeps`) and has a placement agreeing
with `m`'s, and goes on as `hk` says. -/
theorem exec_blendRet (hL : Link L u bb N) {E : EnvSpec} {log : List Event} {Q : State → Prop}
    (hlt : ∀ x ∈ [r1, g1, b1, r2, g2, b2, alpha], x < 2 ^ 32) {m : Mem} {pl : BlockId → Nat} {X : Nat}
    (hs : CallSlot m pl X) {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {a' : Act} {m' : Mem}
    {bs : List BlockId}
    (hbind : BindParams L (Act.start u blendDecl blendBody) m blendBody.params.toList
      ((bArgs r1 g1 b1 r2 g2 b2 alpha).map Val.int) a' m' bs)
    (hex : ∃ fp e', PlugRet e (.hole fp) (.val (.int (blend r1 g1 b1 r2 g2 b2 alpha)) fp.settleCall) e')
    (hk : ∀ M fp e', Keeps m M → (∃ pl₂, Consistent M pl₂ ∧ ∀ b, b < m.next → pl₂ b = pl b) →
      PlugRet e (.hole fp) (.val (.int (blend r1 g1 b1 r2 g2 b2 alpha)) fp.settleCall) e' →
      Exec L E log Q (.expr e' c k a stk M)) :
    Exec L E log Q (.stmt blendBody.body (.endBlock bs .stop) a' (.internal e c k a :: stk) m') := by
  obtain ⟨rfl, rfl, rfl⟩ := bindParams_blend_inv hL.target hlt hbind
  refine (body_spec (u := u) hL.target E log hlt _ hs).bind ?_
  rintro s ⟨m₂, rfl, hk₂, pl₂, hc₂, hag₂⟩
  have hnr : ¬ L.NoreturnFn (bodyAct u m.next).fn := by simpa [Act.start] using blendDecl_noreturn L
  exact exec_retInternal rfl (by simp [Passable, Val.Indet]) hnr hex
    fun fp e' hpr => hk _ fp e' hk₂ ⟨pl₂, hc₂, hag₂⟩ hpr
end

end TrackerTheorems.Rgb
