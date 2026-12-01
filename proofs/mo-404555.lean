import OMAStatements.S_mo_404555

open OMA.S_mo_404555
open scoped BigOperators Matrix

private lemma bitMass_sum (ρ : ℝ) : ∑ b : Bool, bitMass ρ b = 1 := by
  simp [Fintype.univ_bool, bitMass]

private lemma bitCentered_mean (ρ : ℝ) :
    ∑ b : Bool, bitMass ρ b * bitCentered ρ b = 0 := by
  simp [Fintype.univ_bool, bitMass, bitCentered]
  ring

private lemma bitCentered_secondMoment (ρ : ℝ) :
    ∑ b : Bool, bitMass ρ b * (bitCentered ρ b * bitCentered ρ b) = ρ * (1 - ρ) := by
  simp [Fintype.univ_bool, bitMass, bitCentered]
  ring

-- A product of site observables can be summed one site at a time.
private lemma sum_productMass_mul_prod {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : ℝ) (f : V → Bool → ℝ) :
    (∑ η : Config V, productMass ρ η * ∏ z, f z (η z)) =
      ∏ z, ∑ b : Bool, bitMass ρ b * f z b := by
  simp only [productMass, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun z b => bitMass ρ b * f z b)).symm

private def marked {V : Type*} [DecidableEq V] (ρ : ℝ) (x z : V) (b : Bool) : ℝ :=
  if z = x then bitCentered ρ b else 1

private lemma prod_marked {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : ℝ) (x : V) (η : Config V) :
    (∏ z, marked ρ x z (η z)) = coordinate ρ η x :=
  Fintype.prod_ite_eq' x (fun z => bitCentered ρ (η z))

private lemma coordinate_mean {V : Type*} [Fintype V] [DecidableEq V] (ρ : ℝ) (x : V) :
    (∑ η : Config V, productMass ρ η * coordinate ρ η x) = 0 := by
  simp only [← prod_marked, sum_productMass_mul_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ x)
  simpa [marked] using bitCentered_mean ρ

-- For two sites, the partition by common initial sites in Erhard and Hairer
-- (arXiv:2103.13479v1, Proposition 3.21) reduces to equality of the two sites.
private lemma coordinate_covariance {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : ℝ) (x y : V) :
    (∑ η : Config V, productMass ρ η * (coordinate ρ η x * coordinate ρ η y)) =
      ρ * (1 - ρ) * (if x = y then 1 else 0) := by
  simp only [← prod_marked, ← Finset.prod_mul_distrib]
  rw [sum_productMass_mul_prod ρ (fun z b => marked ρ x z b * marked ρ y z b)]
  by_cases h : x = y
  · subst y
    rw [if_pos rfl, mul_one, Fintype.prod_eq_single x]
    · simpa [marked] using bitCentered_secondMoment ρ
    · intro z hz
      simpa [marked, hz] using bitMass_sum ρ
  · rw [if_neg h, mul_zero]
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    simpa [marked, h] using bitCentered_mean ρ

private lemma sum_jump_mul {A I : Type*} [Fintype A] [Fintype I]
    (rate : I → ℝ) (move : I → A → A) (a : A) (f : A → ℝ) :
    (∑ b, jump rate move a b * f b) = ∑ i, rate i * (f (move i a) - f a) := by
  classical
  simp only [jump, Finset.sum_mul, mul_assoc, sub_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Fintype.sum_ite_eq']

theorem OMA.solution : type_of% @OMA.S_mo_404555.main := by
  intro V _ _ ρ
  refine ⟨?_, ?_, coordinate_mean ρ, ?_, ?_⟩
  · simpa only [Finset.prod_const_one, mul_one, bitMass_sum] using
      sum_productMass_mul_prod (V := V) ρ (fun _ _ => 1)
  · intro σ η
    exact Equiv.prod_comp σ (fun z => bitMass ρ (η z))
  · intro w x y
    simp only [coordinate_covariance, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    ring
  · intro I _ rate σ n L Q
    let C : Matrix (Config V) V ℝ := coordinate ρ
    change (L ^ n * C : Matrix (Config V) V ℝ) = C * (Qᵀ) ^ n
    have intertwine : (L * C : Matrix (Config V) V ℝ) = C * Qᵀ := by
      apply Matrix.ext
      intro η x
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      change (∑ ζ, jump rate (fun i (ζ : Config V) => ζ ∘ σ i) η ζ * coordinate ρ ζ x) =
        ∑ y, coordinate ρ η y * jump rate (fun i (y : V) => σ i y) x y
      simp only [mul_comm (coordinate ρ η _), sum_jump_mul]
      simp only [coordinate, Function.comp_apply]
    induction n with
    | zero => simp only [pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ n ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, intertwine,
        Matrix.mul_assoc, ← pow_succ']
