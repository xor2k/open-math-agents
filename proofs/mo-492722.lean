import OMAStatements.S_mo_492722

namespace OMA.TangentAux

open MvPowerSeries TrivSqZeroExt
open scoped BigOperators

variable {A k : Type*} [CommRing A] [Field k] [Algebra A k] {n : ℕ}

private noncomputable def chooseVar (d : Fin n →₀ ℕ) (h : d ≠ 0) : Fin n :=
  Classical.choose (Finsupp.support_nonempty_iff.mpr h)

private theorem chooseVar_le (d : Fin n →₀ ℕ) (h : d ≠ 0) :
    Finsupp.single (chooseVar d h) 1 ≤ d := by
  exact Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr
    (Finsupp.mem_support_iff.mp (Classical.choose_spec (Finsupp.support_nonempty_iff.mpr h))))

private noncomputable def piece (f : MvPowerSeries (Fin n) A) (i : Fin n) :
    MvPowerSeries (Fin n) A := by
  classical
  exact fun d =>
    let e := d + Finsupp.single i 1
    if h : e ≠ 0 then if chooseVar e h = i then coeff e f else 0 else 0

private theorem single_ne_zero (i : Fin n) : Finsupp.single i (1 : ℕ) ≠ 0 :=
  Finsupp.single_eq_zero.not.mpr one_ne_zero

private theorem single_le_single {i j : Fin n}
    (h : Finsupp.single i (1 : ℕ) ≤ Finsupp.single j 1) : i = j := by
  classical
  by_contra hn
  simp [Finsupp.single_le_iff, hn] at h

private theorem piece_const (f : MvPowerSeries (Fin n) A) (i : Fin n) :
    MvPowerSeries.constantCoeff (piece f i) = coeff (Finsupp.single i 1) f := by
  classical
  have hi := single_ne_zero i
  have he := single_le_single (chooseVar_le _ hi)
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [coeff_apply, piece, hi, he]

private theorem split (f : MvPowerSeries (Fin n) A) :
    f = C (MvPowerSeries.constantCoeff f) + ∑ i, X i * piece f i := by
  classical
  apply MvPowerSeries.ext
  intro d
  by_cases hd : d = 0
  · subst d
    simp
  · rw [map_add, coeff_C, if_neg hd, zero_add, map_sum]
    symm
    rw [Finset.sum_eq_single (chooseVar d hd)]
    · rw [X, coeff_monomial_mul, if_pos (chooseVar_le d hd), one_mul]
      simp only [coeff_apply, piece, tsub_add_cancel_of_le (chooseVar_le d hd),
        dif_pos hd, if_true]
    · intro i _ hi
      rw [X, coeff_monomial_mul]
      split_ifs with h
      · simp only [one_mul, coeff_apply, piece, tsub_add_cancel_of_le h, dif_pos hd,
          if_neg (Ne.symm hi)]
      · rfl
    · simp

private theorem coeff_linear_mul (i : Fin n) (f g : MvPowerSeries (Fin n) A) :
    coeff (Finsupp.single i 1) (f * g) =
      MvPowerSeries.constantCoeff f * coeff (Finsupp.single i 1) g +
      coeff (Finsupp.single i 1) f * MvPowerSeries.constantCoeff g := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]

private noncomputable def linearPart (v : Fin n → k) (f : MvPowerSeries (Fin n) A) : k :=
  ∑ i, algebraMap A k (coeff (Finsupp.single i 1) f) * v i

private noncomputable def evaluate (v : Fin n → k) :
    MvPowerSeries (Fin n) A →ₐ[A] OMA.S_mo_492722.DualNumbers k where
  toFun f := ⟨algebraMap A k (MvPowerSeries.constantCoeff f), linearPart v f⟩
  map_zero' := by
    apply TrivSqZeroExt.ext <;> simp [linearPart]
  map_one' := by
    apply TrivSqZeroExt.ext <;> simp [linearPart, coeff_one]
  map_add' f g := by
    apply TrivSqZeroExt.ext
    · change algebraMap A k (MvPowerSeries.constantCoeff (f + g)) =
        algebraMap A k (MvPowerSeries.constantCoeff f) +
          algebraMap A k (MvPowerSeries.constantCoeff g)
      simp
    · change linearPart v (f + g) = linearPart v f + linearPart v g
      simp [linearPart, add_mul, Finset.sum_add_distrib]
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · change algebraMap A k (MvPowerSeries.constantCoeff (f * g)) =
        algebraMap A k (MvPowerSeries.constantCoeff f) *
          algebraMap A k (MvPowerSeries.constantCoeff g)
      simp
    · change linearPart v (f * g) =
        algebraMap A k (MvPowerSeries.constantCoeff f) * linearPart v g +
          linearPart v f * algebraMap A k (MvPowerSeries.constantCoeff g)
      simp only [linearPart, coeff_linear_mul, map_add, map_mul, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  commutes' a := by
    change _ = TrivSqZeroExt.inl (algebraMap A k a)
    apply TrivSqZeroExt.ext
    · simp [MvPowerSeries.algebraMap_apply]
    · simp [linearPart, MvPowerSeries.algebraMap_apply, coeff_C]

private theorem evaluate_X (v : Fin n → k) (i : Fin n) :
    ((evaluate (A := A) v) (X i)).snd = v i := by
  classical
  change (∑ j, algebraMap A k (coeff (Finsupp.single j 1) (X i)) * v j) = v i
  simp [coeff_X, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0), apply_ite]

private theorem snd_formula
    (g : MvPowerSeries (Fin n) A →ₐ[A] OMA.S_mo_492722.DualNumbers k)
    (hg : ∀ f, (g f).fst = algebraMap A k (MvPowerSeries.constantCoeff f))
    (f : MvPowerSeries (Fin n) A) :
    (g f).snd = ∑ i, algebraMap A k (coeff (Finsupp.single i 1) f) * (g (X i)).snd := by
  conv_lhs => rw [split f]
  simp only [map_add, map_sum, map_mul, TrivSqZeroExt.snd_add]
  have hc : (g (C (MvPowerSeries.constantCoeff f))).snd = 0 := by
    change (g (algebraMap A (MvPowerSeries (Fin n) A) (MvPowerSeries.constantCoeff f))).snd = 0
    rw [AlgHom.commutes]
    rfl
  rw [hc, zero_add]
  change TrivSqZeroExt.sndHom k k (∑ i, g (X i) * g (piece f i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (g (X i) * g (piece f i)).snd = _
  simp [hg, piece_const, mul_comm]

open OMA.S_mo_492722

private theorem compare {R : Type*} [CommRing R] [Algebra A R]
    (point : R →ₐ[A] k) {m : ℕ}
    (presentation : MvPowerSeries (Fin n) A →ₐ[A] R)
    (surjective : Function.Surjective presentation)
    (relations : Fin m → MvPowerSeries (Fin n) A)
    (relations_present : Ideal.span (Set.range relations) = RingHom.ker presentation.toRingHom)
    (origin : ∀ f, point (presentation f) = algebraMap A k (MvPowerSeries.constantCoeff f)) :
    ∃ e : TangentPoints point ≃ {v : Fin n → k // InJacobianKernel relations v},
      ∀ lift i, (e lift).val i = (lift.val (presentation (X i))).snd := by
  classical
  have hrel (j : Fin m) : presentation (relations j) = 0 := by
    change relations j ∈ RingHom.ker presentation.toRingHom
    rw [← relations_present]
    exact Ideal.subset_span (Set.mem_range_self j)
  let coord (lift : TangentPoints point) (i : Fin n) :=
    (lift.val (presentation (X i))).snd
  have formula (lift : TangentPoints point) (f : MvPowerSeries (Fin n) A) :
      (lift.val (presentation f)).snd =
        ∑ i, algebraMap A k (coeff (Finsupp.single i 1) f) * coord lift i :=
    snd_formula (lift.val.comp presentation) (fun f => (lift.property _).trans (origin f)) f
  let forward (lift : TangentPoints point) : {v : Fin n → k // InJacobianKernel relations v} :=
    ⟨coord lift, by
      intro j
      rw [← formula lift (relations j), hrel, map_zero, TrivSqZeroExt.snd_zero]⟩
  have hker (v : {v : Fin n → k // InJacobianKernel relations v}) :
      RingHom.ker presentation.toRingHom ≤
        RingHom.ker (evaluate (A := A) (k := k) (n := n) v.val).toRingHom := by
    rw [← relations_present, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    apply RingHom.mem_ker.mpr
    apply TrivSqZeroExt.ext
    · change algebraMap A k (MvPowerSeries.constantCoeff (relations j)) = 0
      rw [← origin, hrel, map_zero]
    · exact v.property j
  let backward (v : {v : Fin n → k // InJacobianKernel relations v}) : TangentPoints point :=
    ⟨presentation.liftOfSurjective surjective (evaluate v.val) (hker v), by
      rintro r
      obtain ⟨f, rfl⟩ := surjective r
      rw [AlgHom.liftOfSurjective_apply]
      exact (origin f).symm⟩
  have backward_apply (v : {v : Fin n → k // InJacobianKernel relations v})
      (f : MvPowerSeries (Fin n) A) :
      (backward v).val (presentation f) = evaluate v.val f :=
    AlgHom.liftOfSurjective_apply presentation surjective (evaluate v.val) (hker v) f
  refine ⟨⟨forward, backward, ?_, ?_⟩, fun _ _ => rfl⟩
  · intro lift
    apply Subtype.ext
    apply AlgHom.ext
    intro r
    obtain ⟨f, rfl⟩ := surjective r
    rw [backward_apply]
    apply TrivSqZeroExt.ext
    · exact ((lift.property _).trans (origin f)).symm
    · exact (formula lift f).symm
  · intro v
    apply Subtype.ext
    funext i
    change ((backward v).val (presentation (X i))).snd = v.val i
    rw [backward_apply, evaluate_X]

end OMA.TangentAux

theorem OMA.solution : type_of% @OMA.S_mo_492722.main := by
  intro Λ _ _ _ _ R _ _ point _ n m presentation surjective relations relations_present origin
  exact OMA.TangentAux.compare point presentation surjective relations relations_present origin
