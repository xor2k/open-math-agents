import OMAStatements.S_mo_83241

open OMA.S_mo_83241

private theorem algebra_add_pow (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {R : Type} [CommRing R] [Algebra k R] (x y : R) :
    (x + y) ^ p = x ^ p + y ^ p := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  · let : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
    exact add_pow_char x y p

private theorem translation (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    Nonempty (PointsEquiv k p) := by
  refine ⟨{
    equiv := fun R => {
      toFun := fun x => ⟨x.val + 1, by
        rw [algebra_add_pow k p, x.property, zero_add, one_pow]⟩
      invFun := fun y => ⟨y.val - 1, by
        have h := algebra_add_pow k p (y.val - 1) 1
        rw [sub_add_cancel, y.property, one_pow] at h
        exact add_right_cancel (h.symm.trans (zero_add 1).symm)⟩
      left_inv := fun x => Subtype.ext (add_sub_cancel_right x.val 1)
      right_inv := fun y => Subtype.ext (sub_add_cancel y.val 1) }
    natural := by
      intro R S _ _ _ _ f x
      change f (x.val + 1) = f x.val + 1
      rw [map_add, map_one] }⟩

-- Adapted from `OMA.solution` in proofs/mo-265797.lean.
private theorem eps_ne_zero (k : Type) [Field k] : (DualNumber.eps : DualNumber k) ≠ 0 := by
  intro h
  have hs := congrArg (@TrivSqZeroExt.snd k k) h
  change (1 : k) = 0 at hs
  exact one_ne_zero hs

/-- Naturality propagates the image of the universal square-zero element. -/
private theorem forced_translation (E : PointsEquiv (ZMod 2) 2) (h : RespectsLaw E)
    (R : Type) [CommRing R] [Algebra (ZMod 2) R] (x : Alpha 2 R) :
    (E.equiv R x).val = x.val + 1 := by
  let D := DualNumber (ZMod 2)
  let e : Alpha 2 D := ⟨DualNumber.eps, DualNumber.eps_pow_two⟩
  let o : Alpha 2 D := ⟨0, by simp⟩
  have ho : (E.equiv D o).val = 1 :=
    (h D o o o (by change (0 : D) = 0 + 0; simp)).trans
      (by simpa only [pow_two] using (E.equiv D o).property)
  let w := (E.equiv D e).val
  have hf : w.fst = 1 := by
    have hw : w ^ 2 = 1 := (E.equiv D e).property
    have hp := congrArg (@TrivSqZeroExt.fst (ZMod 2) (ZMod 2)) hw
    change w.fst ^ 2 = 1 at hp
    exact (ZMod.pow_card w.fst).symm.trans hp
  have hs : w.snd ≠ 0 := by
    intro hs
    have hw : w = 1 := TrivSqZeroExt.ext hf hs
    have heo : e = o := (E.equiv D).injective (Subtype.ext (hw.trans ho.symm))
    exact eps_ne_zero (ZMod 2) (congrArg Subtype.val heo)
  have hs' : w.snd = 1 :=
    (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ hs
  have he : (E.equiv D e).val = e.val + 1 :=
    TrivSqZeroExt.ext hf hs'
  -- Adapted from `realize_nilpotent` in proofs/mo-482456.lean.
  let fe : {fe : ((ZMod 2) →ₐ[ZMod 2] R) × R //
      fe.2 * fe.2 = 0 ∧ ∀ a, Commute fe.2 (fe.1 a)} :=
    ⟨(Algebra.ofId (ZMod 2) R, x.val), by simpa only [pow_two] using x.property,
      fun _ => Commute.all ..⟩
  let f := DualNumber.lift fe
  have hfx : f e.val = x.val := DualNumber.lift_apply_eps fe
  have hx : (⟨f e.val, by rw [← map_pow, e.property, map_zero]⟩ : Alpha 2 R) = x :=
    Subtype.ext hfx
  have hn := E.natural D R f e
  rw [hx, he, map_add, map_one, hfx] at hn
  exact hn.symm

/-- The extra product in the transported multiplication survives on two square-zero generators. -/
private theorem no_law : ¬ ∃ E : PointsEquiv (ZMod 2) 2, RespectsLaw E := by
  rintro ⟨E, h⟩
  let D := DualNumber (ZMod 2)
  let R := DualNumber D
  let i := TrivSqZeroExt.inlAlgHom D D D
  let x : Alpha 2 R := ⟨i DualNumber.eps, by rw [← map_pow, DualNumber.eps_pow_two, map_zero]⟩
  let y : Alpha 2 R := ⟨DualNumber.eps, DualNumber.eps_pow_two⟩
  let z : Alpha 2 R := ⟨x.val + y.val, by
    rw [algebra_add_pow (ZMod 2) 2 (R := R) x.val y.val, x.property, y.property, add_zero]⟩
  have hmul := h R x y z rfl
  rw [forced_translation E h R z, forced_translation E h R x,
    forced_translation E h R y] at hmul
  change x.val + y.val + 1 = (x.val + 1) * (y.val + 1) at hmul
  have hxy : x.val * y.val = 0 := by
    apply add_right_cancel (b := x.val + y.val + 1)
    calc
      _ = (x.val + 1) * (y.val + 1) := by ring
      _ = _ := by simpa only [zero_add] using hmul.symm
  have hprod := congrArg (@TrivSqZeroExt.snd D D) hxy
  change (TrivSqZeroExt.inl (DualNumber.eps : D) * TrivSqZeroExt.inr (1 : D) :
    DualNumber D).snd = 0 at hprod
  rw [TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.snd_inr, smul_eq_mul, mul_one] at hprod
  exact eps_ne_zero (ZMod 2) hprod

theorem OMA.solution : type_of% @OMA.S_mo_83241.main := by
  exact ⟨translation, no_law⟩
