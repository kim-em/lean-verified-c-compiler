/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Stmt
import VerifiedCC.Frontend.Bounds1

/-!
# The lowering succeeds on the source domain

`lower_succeeds`: the success half of `Lower.total`
(`docs/design/COMPILER-ARCH.md`, *Lowering*, *Totality*): `lower`
succeeds on every unit in the first slice (`Slice1.InSlice1`), within the
bounds of `Bounds1`, with the typing facts of `Typed1`.

Owner: lane A.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend

/-! ### `Except` lists -/

theorem ex_mapM {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = .ok b) → ∃ bs, l.mapM f = .ok bs
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (by simp)
    obtain ⟨bs, hbs⟩ := ex_mapM (l := l) fun a' ha' => h a' (by simp [ha'])
    exact ⟨b :: bs, by rw [List.mapM_cons, hb]; show (do let bs ← l.mapM f; pure (b :: bs)) = _; rw [hbs]; rfl⟩

theorem ex_filterMapM {α β ε : Type} {f : α → Except ε (Option β)} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ o, f a = .ok o) → ∃ bs, l.filterMapM f = .ok bs
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨o, ho⟩ := h a (by simp)
    obtain ⟨bs, hbs⟩ := ex_filterMapM (l := l) fun a' ha' => h a' (by simp [ha'])
    rw [List.filterMapM_cons, ho]
    cases o with
    | none => exact ⟨bs, hbs⟩
    | some b => exact ⟨b :: bs, by show (do let bs ← l.filterMapM f; pure (b :: bs)) = _; rw [hbs]; rfl⟩

theorem fst_mem_of_mem_zipIdx {α : Type} {l : List α} {x : α × Nat} (h : x ∈ l.zipIdx) : x.1 ∈ l :=
  List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h)

/-! ### Functions -/

theorem run_ok {α : Type} {x : LM α} (h : Succ x (fun _ => True)) : ∃ a, run x = .ok a := by
  obtain ⟨a, s', h1, -⟩ := h {}
  exact ⟨a, by simp [run, h1]; rfl⟩

theorem func_ok {P : Program} {f : FunctionDecl} {b : FunctionBody}
    (h : Typed1.func Target.x86_64_linux P f b = true) : ∃ fn, Lower.func Target.x86_64_linux P f b = .ok fn := by
  simp only [Typed1.func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨-, hsz⟩, hps⟩, -⟩, hft⟩, -⟩, hst⟩ := h
  unfold Lower.func
  dsimp only
  obtain ⟨slots, hslots⟩ := ex_mapM (f := fun (x : LocalVar × Nat) => do
      let size ← liftOpt (toString "the object '" ++ toString x.fst.name ++ toString "' has a type of no size")
          (VerifiedCC.C.sizeOf Target.x86_64_linux x.fst.type.ty)
      pure ({ id := x.snd, size := size, align := x.fst.align } : SlotDecl))
    (l := (List.map (fun x => x.var) b.params.toList ++ b.locals.toList).zipIdx) fun x hx => by
      obtain ⟨sz, hsz'⟩ := Option.isSome_iff_exists.mp (hsz x.1 (fst_mem_of_mem_zipIdx hx)).1
      exact ⟨_, by rw [hsz']; rfl⟩
  rw [hslots]
  obtain ⟨params, hparams⟩ := ex_mapM (f := fun (x : Param × Nat) => do
      let t ← liftOpt (toString "the parameter '" ++ toString x.fst.var.name ++
            toString "' has a type outside the lowering's") (styOf? Target.x86_64_linux x.fst.var.type.ty)
      pure (x.snd, t))
    (l := b.params.toList.zipIdx) fun x hx => by
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp (hps x.1 (fst_mem_of_mem_zipIdx hx))
      exact ⟨_, by rw [styOf?_slice hτ]; rfl⟩
  rw [hparams]
  obtain ⟨sig, hsig, -⟩ := sigOf?_ok hft
  rw [hsig]
  have hc : SCompat
      { E := { T := Target.x86_64_linux, P := P, slotOf := fun x => List.findIdx? (fun y => y.name == x) (List.map (fun x => x.var) b.params.toList ++ b.locals.toList) }, vars := List.map (fun x => x.var) b.params.toList ++ b.locals.toList }
      { T := Target.x86_64_linux, P := P, vars := List.map (fun x => x.var) b.params.toList ++ b.locals.toList } := by
    refine ⟨⟨rfl, rfl, fun x hx => ?_⟩, rfl, rfl⟩
    simp only [Typed1.Ctx.varTy, Option.isSome_map] at hx
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact List.find?_isSome.mp hx
  obtain ⟨body, hbody⟩ := run_ok (stmt_succ _ b.body hc hst)
  exact ⟨_, by rw [hbody]; rfl⟩

/-! ### Units -/

theorem ex_bind {ε α β : Type} {x : Except ε α} {g : α → Except ε β} (hx : ∃ a, x = .ok a)
    (hg : ∀ a, ∃ b, g a = .ok b) : ∃ b, (x >>= g) = .ok b := by
  obtain ⟨a, rfl⟩ := hx
  exact hg a

theorem unit_ok {p : Program} (h : Frontend.Typed1 p) : ∃ q, Lower.unit Target.x86_64_linux p = .ok q := by
  simp only [Frontend.Typed1, Typed1.check, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hg, hf⟩ := h
  unfold Lower.unit
  dsimp only
  obtain ⟨gs, hgs⟩ := ex_mapM (f := Lower.global Target.x86_64_linux) (l := p.globals.toList) fun g hg' => by
    obtain ⟨sz, hsz⟩ := Option.isSome_iff_exists.mp (hg g hg')
    exact ⟨_, by unfold Lower.global; rw [hsz]; rfl⟩
  refine ex_bind ⟨gs, hgs⟩ fun _ => ?_
  refine ex_bind (ex_filterMapM fun f hf' => ?_) fun _ => ⟨_, rfl⟩
  have := hf f hf'
  split at this
  · rename_i b hb
    obtain ⟨fn, hfn⟩ := func_ok this
    exact ⟨some fn, by simp only [hb, hfn]; rfl⟩
  · rename_i hb
    exact ⟨none, by simp only [hb]; rfl⟩

/-- **The success half of `Lower.total`**: `lower` succeeds on every unit
in the first slice, within `Bounds1`, with the typing facts of `Typed1`. -/
theorem lower_succeeds {p : Program} (h1 : Slice1.InSlice1 p) (h2 : Frontend.Bounds1 p) (h3 : Frontend.Typed1 p) :
    ∃ q, lower p = .ok q := by
  have he : (sourceRejections p).isEmpty = true := by
    simp only [Slice1.InSlice1, Frontend.Bounds1, Array.isEmpty_iff_size_eq_zero] at h1 h2
    simp only [sourceRejections, Array.isEmpty_iff_size_eq_zero, Array.size_append, h1, h2]
  unfold lower
  simp only [he, ite_true]
  exact unit_ok h3

end VerifiedCC.Proof.Lower
