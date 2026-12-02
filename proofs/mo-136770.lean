import OMAStatements.S_mo_136770

/-!
# Is a circle action on `M_n` necessarily inner?

For `n = 0`, `M_0(ℂ)` is trivial and the trivial homomorphism `u = 1` suffices.
For `n ≥ 1`, we decompose `M_n(ℂ)` into finitely many Fourier weight spaces
`V k = {X | ∀ ζ, α ζ X = ζ ^ k • X}` using entrywise Fourier projections `P k` and
completeness of the Fourier series on `AddCircle (2 * π)`. Selecting a nonzero
highest-weight matrix `X₀ ∈ V M` and a nonzero column vector `v₀` of `X₀`, the
subspaces `W k = (V k) v₀ ⊆ ℂ^n` are pairwise orthogonal and span `ℂ^n`. Their
orthogonal projections `Q k` sum to `1` and intertwine the weight-space action, so
`u ζ = ∑ k ∈ S, ζ ^ k • Q k` defines a continuous unitary homomorphism implementing `α`.
-/

namespace OMA.P_mo_136770

open MeasureTheory Complex
open scoped Matrix

section CircleFacts

lemma circle_coe_ne_zero (ζ : Circle) : (ζ : ℂ) ≠ 0 := ζ.coe_ne_zero

lemma circle_star_coe (ζ : Circle) : star (ζ : ℂ) = ((ζ⁻¹ : Circle) : ℂ) := by
  rw [Circle.coe_inv_eq_conj, starRingEnd_apply]

lemma circle_coe_zpow_star (ζ : Circle) (k : ℤ) :
    star ((ζ : ℂ) ^ k) = ((ζ : ℂ) ^ (-k)) := by
  rw [star_zpow₀, circle_star_coe, Circle.coe_inv, inv_zpow, zpow_neg]

lemma addCircle_toCircle_coe (θ : ℝ) :
    @AddCircle.toCircle (2 * Real.pi) (θ : AddCircle (2 * Real.pi)) = Circle.exp θ := by
  rw [AddCircle.toCircle_apply_mk]
  have hpi : (2 * Real.pi) / (2 * Real.pi) = 1 := div_self (by positivity)
  rw [hpi, one_mul]

lemma fourier_two_pi_apply (m : ℤ) (θ : ℝ) :
    (@fourier (2 * Real.pi) m (θ : AddCircle (2 * Real.pi)) : ℂ) = (Circle.exp θ : ℂ) ^ m := by
  rw [fourier_apply, ← QuotientAddGroup.mk_zsmul, addCircle_toCircle_coe, Circle.exp_zsmul]
  rfl

lemma circle_exp_zpow_integral (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ((Circle.exp θ : ℂ) ^ m) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  have hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hfc := congrFun (fourierCoeff_fourier (T := 2 * Real.pi) m) 0
  rw [fourierCoeff_eq_intervalIntegral _ 0 0] at hfc
  simp only [neg_zero, zero_add, fourier_zero, one_smul, Pi.single_apply] at hfc
  have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi), @fourier (2 * Real.pi) m (θ : AddCircle (2 * Real.pi)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ((Circle.exp θ : ℂ) ^ m) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    exact fourier_two_pi_apply m θ
  rw [hint, one_div] at hfc
  have hmul := congrArg (fun z : ℂ => (2 * Real.pi : ℝ) • z) hfc
  rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ (by positivity), one_smul] at hmul
  rw [hmul]
  by_cases hm : m = 0
  · subst hm; simp [Complex.real_smul]
  · simp [hm, Ne.symm hm]

end CircleFacts

section WeightSpaces

variable {n : ℕ}
variable (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ))

def weightSpace (k : ℤ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | ∀ ζ : Circle, α ζ X = ((ζ : ℂ) ^ k) • X}
  add_mem' {X Y} hX hY ζ := by
    rw [map_add, hX ζ, hY ζ, smul_add]
  zero_mem' ζ := by
    rw [map_zero, smul_zero]
  smul_mem' c {X} hX ζ := by
    rw [map_smul, hX ζ, smul_comm]

noncomputable def proj (k : ℤ) (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ((2 * Real.pi : ℂ)⁻¹) • Matrix.of fun i j =>
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ((Circle.exp θ : ℂ) ^ (-k)) * α (Circle.exp θ) A i j

lemma proj_entry (k : ℤ) (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    proj α k A i j = ((2 * Real.pi : ℂ)⁻¹) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ((Circle.exp θ : ℂ) ^ (-k)) * α (Circle.exp θ) A i j :=
  rfl

lemma proj_continuous_integrand (hcont : ∀ A, Continuous fun ζ : Circle => α ζ A)
    (k : ℤ) (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    Continuous fun θ : ℝ => ((Circle.exp θ : ℂ) ^ (-k)) * α (Circle.exp θ) A i j := by
  have h1 : Continuous fun θ : ℝ => (Circle.exp θ : ℂ) :=
    continuous_subtype_val.comp Circle.exp.continuous
  have h2 : Continuous fun θ : ℝ => (Circle.exp θ : ℂ) ^ (-k) :=
    h1.zpow₀ _ (fun θ => Or.inl (circle_coe_ne_zero (Circle.exp θ)))
  have h3 : Continuous fun θ : ℝ => α (Circle.exp θ) A i j := by
    have ha : Continuous fun M : Matrix (Fin n) (Fin n) ℂ => M i := continuous_apply i
    have hb : Continuous fun r : Fin n → ℂ => r j := continuous_apply j
    exact (hb.comp ha).comp ((hcont A).comp Circle.exp.continuous)
  exact h2.mul h3

lemma proj_linear_apply (hcont : ∀ A, Continuous fun ζ : Circle => α ζ A)
    (L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (k : ℤ) (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (L (proj α k A)) i j = ((2 * Real.pi : ℂ)⁻¹) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((Circle.exp θ : ℂ) ^ (-k)) * (L (α (Circle.exp θ) A)) i j := by
  have hL : ∀ B : Matrix (Fin n) (Fin n) ℂ,
      (L B) i j = ∑ p : Fin n, ∑ q : Fin n, B p q * L (Matrix.single p q 1) i j := by
    intro B
    conv_lhs => rw [Matrix.matrix_eq_sum_single B]
    have hsingle : ∀ p q : Fin n, Matrix.single p q (B p q) = B p q • Matrix.single p q (1 : ℂ) :=
      fun p q => by rw [Matrix.smul_single, smul_eq_mul, mul_one]
    simp only [hsingle, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hL (proj α k A)]
  simp_rw [proj_entry, mul_assoc, ← Finset.mul_sum]
  congr 1
  have hint : ∀ p q : Fin n, IntervalIntegrable
      (fun θ : ℝ => ((Circle.exp θ : ℂ) ^ (-k)) * α (Circle.exp θ) A p q *
        L (Matrix.single p q 1) i j) volume 0 (2 * Real.pi) := fun p q =>
    ((proj_continuous_integrand α hcont k A p q).mul continuous_const).intervalIntegrable _ _
  have hsum_q : ∀ p : Fin n,
      (∑ q : Fin n, (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((Circle.exp θ : ℂ) ^ (-k)) * α (Circle.exp θ) A p q) *
          L (Matrix.single p q 1) i j) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑ q : Fin n, ((Circle.exp θ : ℂ) ^ (-k)) * α (Circle.exp θ) A p q *
          L (Matrix.single p q 1) i j := by
    intro p
    simp_rw [← intervalIntegral.integral_mul_const]
    exact (intervalIntegral.integral_finsetSum fun q _ => hint p q).symm
  simp_rw [hsum_q]
  have hint_p : ∀ p ∈ (Finset.univ : Finset (Fin n)), IntervalIntegrable
      (fun θ : ℝ => ∑ q : Fin n, ((Circle.exp θ : ℂ) ^ (-k)) * α (Circle.exp θ) A p q *
        L (Matrix.single p q 1) i j) volume 0 (2 * Real.pi) := by
    intro p _
    exact (continuous_finsetSum _ fun q _ =>
      (proj_continuous_integrand α hcont k A p q).mul continuous_const).intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum hint_p]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [hL (α (Circle.exp θ) A)]
  simp only [Finset.mul_sum, mul_assoc]

lemma proj_mem_weightSpace (hcont : ∀ A, Continuous fun ζ : Circle => α ζ A)
    (k : ℤ) (A : Matrix (Fin n) (Fin n) ℂ) : proj α k A ∈ weightSpace α k := by
  intro ζ
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective ζ
  ext i j
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    (α (Circle.exp φ)).toAlgEquiv.toLinearMap
  change (L (proj α k A)) i j = ((Circle.exp φ : ℂ) ^ k) * proj α k A i j
  rw [proj_linear_apply α hcont L k A i j]
  have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((Circle.exp θ : ℂ) ^ (-k)) * (L (α (Circle.exp θ) A)) i j) =
      ((Circle.exp φ : ℂ) ^ k) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((Circle.exp (φ + θ) : ℂ) ^ (-k)) * α (Circle.exp (φ + θ)) A i j := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hmul : L (α (Circle.exp θ) A) = α (Circle.exp (φ + θ)) A := by
      change (α (Circle.exp φ) * α (Circle.exp θ)) A = α (Circle.exp (φ + θ)) A
      rw [← map_mul, Circle.exp_add]
    rw [hmul, ← mul_assoc]
    congr 1
    rw [Circle.exp_add, Circle.coe_mul, mul_zpow, ← mul_assoc,
      ← zpow_add₀ (circle_coe_ne_zero (Circle.exp φ)), add_neg_cancel, zpow_zero, one_mul]
  let f : ℝ → ℂ := fun t => ((Circle.exp t : ℂ) ^ (-k)) * α (Circle.exp t) A i j
  have hf_per : Function.Periodic f (2 * Real.pi) := by
    intro t
    change ((Circle.exp (t + 2 * Real.pi) : ℂ) ^ (-k)) * α (Circle.exp (t + 2 * Real.pi)) A i j =
      ((Circle.exp t : ℂ) ^ (-k)) * α (Circle.exp t) A i j
    rw [Circle.periodic_exp t]
  have hper_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), f (φ + θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
    rw [intervalIntegral.integral_comp_add_left f φ]
    simpa [add_comm] using hf_per.intervalIntegral_add_eq φ 0
  rw [h1, proj_entry]
  change ((2 * Real.pi : ℂ)⁻¹) * (((Circle.exp φ : ℂ) ^ k) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (φ + θ)) =
    ((Circle.exp φ : ℂ) ^ k) * (((2 * Real.pi : ℂ)⁻¹) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ)
  rw [hper_eq]
  ring

lemma proj_add (hcont : ∀ A, Continuous fun ζ : Circle => α ζ A)
    (k : ℤ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    proj α k (A + B) = proj α k A + proj α k B := by
  ext i j
  rw [Matrix.add_apply, proj_entry, proj_entry, proj_entry]
  have ha : IntervalIntegrable
      (fun θ : ℝ => ((Circle.exp θ : ℂ) ^ (-k)) * α (Circle.exp θ) A i j) volume 0 (2 * Real.pi) :=
    (proj_continuous_integrand α hcont k A i j).intervalIntegrable _ _
  have hb : IntervalIntegrable
      (fun θ : ℝ => ((Circle.exp θ : ℂ) ^ (-k)) * α (Circle.exp θ) B i j) volume 0 (2 * Real.pi) :=
    (proj_continuous_integrand α hcont k B i j).intervalIntegrable _ _
  simp only [map_add, Matrix.add_apply, mul_add]
  rw [intervalIntegral.integral_add ha hb]
  ring

lemma proj_smul (k : ℤ) (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    proj α k (c • A) = c • proj α k A := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, proj_entry, proj_entry]
  simp only [map_smul, Matrix.smul_apply, smul_eq_mul]
  have : (fun θ : ℝ => ((Circle.exp θ : ℂ) ^ (-k)) * (c * α (Circle.exp θ) A i j)) =
      fun θ : ℝ => c * (((Circle.exp θ : ℂ) ^ (-k)) * α (Circle.exp θ) A i j) := by
    ext θ; ring
  rw [this, intervalIntegral.integral_const_mul]
  ring

lemma proj_sub (hcont : ∀ A, Continuous fun ζ : Circle => α ζ A)
    (k : ℤ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    proj α k (A - B) = proj α k A - proj α k B := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B, proj_add α hcont, proj_smul, neg_one_smul, ← sub_eq_add_neg]

lemma proj_sum {ι : Type*} (hcont : ∀ A, Continuous fun ζ : Circle => α ζ A)
    (k : ℤ) (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) ℂ) :
    proj α k (∑ x ∈ s, f x) = ∑ x ∈ s, proj α k (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext i j
    rw [proj_entry]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, proj_add α hcont, ih]

lemma proj_eq_of_mem_weightSpace {j : ℤ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ weightSpace α j) (k : ℤ) :
    proj α k X = if k = j then X else 0 := by
  ext i l
  rw [proj_entry]
  have hact : ∀ θ : ℝ, ((Circle.exp θ : ℂ) ^ (-k)) * α (Circle.exp θ) X i l =
      ((Circle.exp θ : ℂ) ^ (-k + j)) * X i l := by
    intro θ
    rw [hX (Circle.exp θ), Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      ← zpow_add₀ (circle_coe_ne_zero (Circle.exp θ))]
  simp_rw [hact, intervalIntegral.integral_mul_const, circle_exp_zpow_integral]
  by_cases hkj : k = j
  · subst hkj
    simp only [neg_add_cancel, ↓reduceIte]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]
  · have hne : -k + j ≠ 0 := by omega
    simp [hkj, hne]

end WeightSpaces

section FourierCompleteness

variable {n : ℕ}
variable (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ))

lemma weightSpaces_finite (hcont : ∀ A, Continuous fun ζ : Circle => α ζ A) :
    {k : ℤ | weightSpace α k ≠ ⊥}.Finite := by
  by_contra hinf
  have hinf' : Set.Infinite {k : ℤ | weightSpace α k ≠ ⊥} := hinf
  let N := Module.finrank ℂ (Matrix (Fin n) (Fin n) ℂ) + 1
  obtain ⟨s, hs_sub, hs_card⟩ := hinf'.exists_subset_card_eq N
  have hne : ∀ k : s, ∃ X : Matrix (Fin n) (Fin n) ℂ, X ∈ weightSpace α k.1 ∧ X ≠ 0 := by
    intro k
    exact Submodule.exists_mem_ne_zero_of_ne_bot (hs_sub k.2)
  choose X hX_mem hX_ne using hne
  have hli : LinearIndependent ℂ X := by
    rw [linearIndependent_iff]
    intro l hl
    ext j
    have hproj := congrArg (proj α j.1) hl
    rw [Finsupp.linearCombination_apply] at hproj
    have h0 : proj α j.1 (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
      ext a b; rw [proj_entry]; simp
    rw [h0, Finsupp.sum, proj_sum α hcont] at hproj
    have hterm : ∀ k ∈ l.support, proj α j.1 (l k • X k) =
        if k = j then l j • X j else 0 := by
      intro k _
      rw [proj_smul, proj_eq_of_mem_weightSpace α (hX_mem k) j.1]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hval : j.1 ≠ k.1 := fun h => hkj (Subtype.ext h.symm)
        simp [hkj, hval]
    have hsum_eq : (∑ k ∈ l.support, proj α j.1 (l k • X k)) = l j • X j := by
      rw [Finset.sum_congr rfl hterm]
      by_cases hj : j ∈ l.support
      · rw [Finset.sum_eq_single j (fun k _ hkj => by simp [hkj]) (fun h => absurd hj h)]
        simp
      · simp [Finsupp.notMem_support_iff.mp hj]
    rw [hsum_eq] at hproj
    rcases smul_eq_zero.mp hproj with hlj | hXj
    · exact hlj
    · exact absurd hXj (hX_ne j)
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, hs_card] at hle
  omega

lemma sum_proj_eq_self (hcont : ∀ A, Continuous fun ζ : Circle => α ζ A)
    {S : Finset ℤ} (hS : ∀ k : ℤ, k ∉ S → weightSpace α k = ⊥)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ∑ k ∈ S, proj α k A = A := by
  let B := A - ∑ k ∈ S, proj α k A
  have hproj_B : ∀ j : ℤ, proj α j B = 0 := by
    intro j
    by_cases hj : j ∈ S
    · dsimp [B]
      rw [proj_sub α hcont, proj_sum α hcont]
      have hterm : ∀ k ∈ S, proj α j (proj α k A) = if k = j then proj α j A else 0 := by
        intro k _
        rw [proj_eq_of_mem_weightSpace α (proj_mem_weightSpace α hcont k A) j]
        by_cases hkj : k = j
        · subst hkj; simp
        · rw [if_neg (Ne.symm hkj), if_neg hkj]
      rw [Finset.sum_congr rfl hterm]
      simp [hj]
    · have hmem : proj α j B ∈ weightSpace α j := proj_mem_weightSpace α hcont j B
      rw [hS j hj] at hmem
      exact hmem
  have hB : B = 0 := by
    ext i l
    let f : C(AddCircle (2 * Real.pi), ℂ) :=
      { toFun := fun t => α (AddCircle.toCircle t) B i l
        continuous_toFun := by
          have ha : Continuous fun M : Matrix (Fin n) (Fin n) ℂ => M i := continuous_apply i
          have hb : Continuous fun r : Fin n → ℂ => r l := continuous_apply l
          exact (hb.comp ha).comp ((hcont B).comp AddCircle.continuous_toCircle) }
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have : Fact (0 < 2 * Real.pi) := ⟨h2pi_pos⟩
    have hfc_zero : ∀ k : ℤ, fourierCoeff f k = 0 := by
      intro k
      rw [fourierCoeff_eq_intervalIntegral f k 0, zero_add]
      have hint : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          @fourier (2 * Real.pi) (-k) (θ : AddCircle (2 * Real.pi)) • f θ) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ((Circle.exp θ : ℂ) ^ (-k)) * α (Circle.exp θ) B i l := by
        refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [smul_eq_mul, fourier_two_pi_apply (-k) θ]
        dsimp [f]
        rw [addCircle_toCircle_coe]
      rw [hint, one_div]
      have hpb : proj α k B i l = 0 := by rw [hproj_B k]; rfl
      rw [proj_entry] at hpb
      have : ((2 * Real.pi)⁻¹ : ℝ) •
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ((Circle.exp θ : ℂ) ^ (-k)) * α (Circle.exp θ) B i l =
          ((2 * Real.pi : ℂ)⁻¹) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ((Circle.exp θ : ℂ) ^ (-k)) * α (Circle.exp θ) B i l := by
        simp [Complex.real_smul]
      rw [this, hpb]
    have hsumm : Summable (fourierCoeff f) := by
      rw [show fourierCoeff f = 0 from funext hfc_zero]
      exact summable_zero
    have hs := has_pointwise_sum_fourier_series_of_summable hsumm (0 : AddCircle (2 * Real.pi))
    have hsum0 : HasSum (fun k : ℤ => fourierCoeff f k • fourier k (0 : AddCircle (2 * Real.pi))) 0 := by
      simp [hfc_zero, hasSum_zero]
    have hf0 : f 0 = 0 := hs.unique hsum0
    dsimp [f] at hf0
    rw [AddCircle.toCircle_zero, map_one] at hf0
    exact hf0
  dsimp [B] at hB
  exact (sub_eq_zero.mp hB).symm

end FourierCompleteness

section HighestWeight

variable {n : ℕ}
variable (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ))

lemma one_mem_weightSpace_zero : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ weightSpace α 0 := by
  intro ζ
  rw [map_one, zpow_zero, one_smul]

lemma mul_mem_weightSpace {j k : ℤ} {X Y : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ weightSpace α j) (hY : Y ∈ weightSpace α k) :
    X * Y ∈ weightSpace α (j + k) := by
  intro ζ
  rw [map_mul, hX ζ, hY ζ, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← zpow_add₀ (circle_coe_ne_zero ζ)]

lemma conjTranspose_mem_weightSpace {j : ℤ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ weightSpace α j) :
    Xᴴ ∈ weightSpace α (-j) := by
  intro ζ
  show α ζ (Xᴴ) = ((ζ : ℂ) ^ (-j)) • Xᴴ
  have hstar : Xᴴ = star X := (Matrix.star_eq_conjTranspose X).symm
  rw [hstar, map_star, hX ζ, star_smul, circle_coe_zpow_star]

lemma inner_mulVec_conjTranspose (A : Matrix (Fin n) (Fin n) ℂ)
    (u v : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (WithLp.toLp 2 (A *ᵥ u.ofLp)) v =
      inner ℂ u (WithLp.toLp 2 (Aᴴ *ᵥ v.ofLp)) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, starRingEnd_apply]
  simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

def actOnVec (v₀ : EuclideanSpace ℂ (Fin n)) (k : ℤ) :
    weightSpace α k →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun X := WithLp.toLp 2 (X.1 *ᵥ v₀.ofLp)
  map_add' X Y := by
    ext i
    simp [Matrix.add_mulVec]
  map_smul' c X := by
    ext i
    simp [Matrix.smul_mulVec]

def W (v₀ : EuclideanSpace ℂ (Fin n)) (k : ℤ) : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
  LinearMap.range (actOnVec α v₀ k)

lemma W_mem_iff (v₀ : EuclideanSpace ℂ (Fin n)) (k : ℤ) (w : EuclideanSpace ℂ (Fin n)) :
    w ∈ W α v₀ k ↔ ∃ X ∈ weightSpace α k, w = WithLp.toLp 2 (X *ᵥ v₀.ofLp) := by
  simp only [W, LinearMap.mem_range, actOnVec, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨⟨X, hX⟩, rfl⟩
    exact ⟨X, hX, rfl⟩
  · rintro ⟨X, hX, rfl⟩
    exact ⟨⟨X, hX⟩, rfl⟩

lemma W_mulVec_mem (v₀ : EuclideanSpace ℂ (Fin n)) {m k : ℤ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ weightSpace α m)
    {w : EuclideanSpace ℂ (Fin n)} (hw : w ∈ W α v₀ k) :
    WithLp.toLp 2 (A *ᵥ w.ofLp) ∈ W α v₀ (m + k) := by
  rw [W_mem_iff] at hw ⊢
  rcases hw with ⟨X, hX, rfl⟩
  refine ⟨A * X, mul_mem_weightSpace α hA hX, ?_⟩
  ext i
  simp [Matrix.mulVec_mulVec]

lemma W_ortho_aux {M : ℤ} {X₀ : Matrix (Fin n) (Fin n) ℂ} (hX₀ : X₀ ∈ weightSpace α M)
    (j₀ : Fin n) (hmax : ∀ r : ℤ, M < r → weightSpace α r = ⊥)
    {j k : ℤ} (hjk : j < k) :
    ∀ u ∈ W α (WithLp.toLp 2 (X₀ *ᵥ Pi.single j₀ 1)) j,
      ∀ w ∈ W α (WithLp.toLp 2 (X₀ *ᵥ Pi.single j₀ 1)) k,
      inner ℂ u w = 0 := by
  let v₀ := WithLp.toLp 2 (X₀ *ᵥ Pi.single j₀ 1)
  intro u hu w hw
  rw [W_mem_iff] at hu hw
  rcases hu with ⟨X, hX, rfl⟩
  rcases hw with ⟨Y, hY, rfl⟩
  rw [inner_mulVec_conjTranspose]
  have h1 : (Xᴴ *ᵥ (Y *ᵥ v₀.ofLp)) = (Xᴴ * Y * X₀) *ᵥ Pi.single j₀ 1 := by
    dsimp [v₀]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hmem : Xᴴ * Y * X₀ ∈ weightSpace α (-j + k + M) :=
    mul_mem_weightSpace α (mul_mem_weightSpace α (conjTranspose_mem_weightSpace α hX) hY) hX₀
  have hbot : weightSpace α (-j + k + M) = ⊥ := hmax (-j + k + M) (by omega)
  rw [hbot] at hmem
  have hzero : Xᴴ * Y * X₀ = 0 := hmem
  have hvec : WithLp.toLp 2 (Xᴴ *ᵥ (WithLp.toLp 2 (Y *ᵥ v₀.ofLp)).ofLp) = 0 := by
    ext i
    simp [h1, hzero]
  rw [hvec, inner_zero_right]

lemma W_ortho {M : ℤ} {X₀ : Matrix (Fin n) (Fin n) ℂ} (hX₀ : X₀ ∈ weightSpace α M)
    (j₀ : Fin n) (hmax : ∀ r : ℤ, M < r → weightSpace α r = ⊥)
    {j k : ℤ} (hjk : j ≠ k) :
    W α (WithLp.toLp 2 (X₀ *ᵥ Pi.single j₀ 1)) j ⟂
      W α (WithLp.toLp 2 (X₀ *ᵥ Pi.single j₀ 1)) k := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu w hw
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact W_ortho_aux α hX₀ j₀ hmax hlt u hu w hw
  · exact absurd rfl hjk
  · have := W_ortho_aux α hX₀ j₀ hmax hgt w hw u hu
    rw [← inner_conj_symm, this, map_zero]

lemma iSup_W_eq_top (hcont : ∀ A, Continuous fun ζ : Circle => α ζ A)
    {S : Finset ℤ} (hS : ∀ k : ℤ, k ∉ S → weightSpace α k = ⊥)
    (v₀ : EuclideanSpace ℂ (Fin n)) (hv₀ : v₀ ≠ 0) :
    ⨆ k ∈ S, W α v₀ k = ⊤ := by
  have hi₀ : ∃ i₀ : Fin n, v₀ i₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hv₀
    ext i
    exact h i
  rcases hi₀ with ⟨i₀, hi₀⟩
  rw [eq_top_iff]
  intro w _
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if j = i₀ then w i / v₀ i₀ else 0
  have hAw : A *ᵥ v₀.ofLp = w.ofLp := by
    ext i
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact div_mul_cancel₀ _ hi₀
  have hA_sum : ∑ k ∈ S, proj α k A = A := sum_proj_eq_self α hcont hS A
  have hw_sum : w = ∑ k ∈ S, actOnVec α v₀ k ⟨proj α k A, proj_mem_weightSpace α hcont k A⟩ := by
    ext i
    simp only [actOnVec, LinearMap.coe_mk, AddHom.coe_mk]
    have : (∑ k ∈ S, WithLp.toLp 2 (proj α k A *ᵥ v₀.ofLp)).ofLp i =
        (∑ k ∈ S, proj α k A *ᵥ v₀.ofLp) i := by
      have hsum_vec : ∀ T : Finset ℤ,
          (∑ k ∈ T, WithLp.toLp 2 (proj α k A *ᵥ v₀.ofLp)) =
            WithLp.toLp 2 (∑ k ∈ T, proj α k A *ᵥ v₀.ofLp) := by
        intro T
        induction T using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
          rfl
      rw [hsum_vec S]
    rw [this, ← Matrix.sum_mulVec, hA_sum, hAw]
  rw [hw_sum]
  refine Submodule.sum_mem _ fun k hk => ?_
  exact Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hk (LinearMap.mem_range_self _ _))

end HighestWeight

section Projections

variable {n : ℕ}

noncomputable def orthProjMat (U : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis U.starProjection.toLinearMap

lemma orthProjMat_mulVec (U : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (w : EuclideanSpace ℂ (Fin n)) :
    WithLp.toLp 2 (orthProjMat U *ᵥ w.ofLp) = U.starProjection w := by
  have hlin : Matrix.toEuclideanLin (orthProjMat U) = U.starProjection.toLinearMap := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_toMatrix _ _ _
  have := congrArg (fun f : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) => f w) hlin
  exact this

lemma orthProjMat_conjTranspose (U : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    (orthProjMat U)ᴴ = orthProjMat U := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro u
  show WithLp.toLp 2 ((orthProjMat U)ᴴ *ᵥ u.ofLp) =
      WithLp.toLp 2 (orthProjMat U *ᵥ u.ofLp)
  apply ext_inner_left ℂ
  intro v
  rw [← inner_mulVec_conjTranspose (orthProjMat U) v u,
    orthProjMat_mulVec U v, Submodule.inner_starProjection_left_eq_right, ← orthProjMat_mulVec U u]

lemma orthProjMat_mul_self (U : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    orthProjMat U * orthProjMat U = orthProjMat U := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro u
  show WithLp.toLp 2 ((orthProjMat U * orthProjMat U) *ᵥ u.ofLp) =
      WithLp.toLp 2 (orthProjMat U *ᵥ u.ofLp)
  rw [← Matrix.mulVec_mulVec]
  have h2 : orthProjMat U *ᵥ (orthProjMat U *ᵥ u.ofLp) =
      orthProjMat U *ᵥ (WithLp.toLp 2 (orthProjMat U *ᵥ u.ofLp)).ofLp := rfl
  rw [h2, orthProjMat_mulVec U u, orthProjMat_mulVec U (U.starProjection u),
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem U u)]

lemma orthProjMat_mul_ortho {U V : Submodule ℂ (EuclideanSpace ℂ (Fin n))} (hUV : U ⟂ V) :
    orthProjMat U * orthProjMat V = 0 := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro u
  show WithLp.toLp 2 ((orthProjMat U * orthProjMat V) *ᵥ u.ofLp) =
      WithLp.toLp 2 ((0 : Matrix (Fin n) (Fin n) ℂ) *ᵥ u.ofLp)
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  have h2 : orthProjMat U *ᵥ (orthProjMat V *ᵥ u.ofLp) =
      orthProjMat U *ᵥ (WithLp.toLp 2 (orthProjMat V *ᵥ u.ofLp)).ofLp := rfl
  rw [h2, orthProjMat_mulVec V u, orthProjMat_mulVec U (V.starProjection u)]
  have hzero : U.starProjection (V.starProjection u) = 0 := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (zero_mem U) fun w hw => ?_
    rw [sub_zero]
    exact inner_eq_zero_symm.mp
      (Submodule.isOrtho_iff_inner_eq.mp hUV w hw _ (Submodule.starProjection_apply_mem V u))
  rw [hzero]
  rfl

lemma sum_starProjection_eq_self {S : Finset ℤ}
    (U : ℤ → Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (h_orth : ∀ j k : ℤ, j ≠ k → U j ⟂ U k)
    (h_top : ⨆ k ∈ S, U k = ⊤) (w : EuclideanSpace ℂ (Fin n)) :
    ∑ k ∈ S, (U k).starProjection w = w := by
  let r := w - ∑ k ∈ S, (U k).starProjection w
  have hr_orth : ∀ j ∈ S, ∀ u ∈ U j, inner ℂ u r = 0 := by
    intro j hj u hu
    dsimp [r]
    rw [inner_sub_right, inner_sum]
    have hterm : ∀ k ∈ S, inner ℂ u ((U k).starProjection w) =
        if k = j then inner ℂ u w else 0 := by
      intro k _
      by_cases hkj : k = j
      · subst hkj
        rw [if_pos rfl, ← Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr hu]
      · rw [if_neg hkj]
        exact (Submodule.isOrtho_iff_inner_eq.mp (h_orth j k (Ne.symm hkj))) u hu _
          (Submodule.starProjection_apply_mem (U k) w)
    rw [Finset.sum_congr rfl hterm]
    simp [hj]
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
    { carrier := {z | inner ℂ r z = 0}
      zero_mem' := inner_zero_right r
      add_mem' := fun {x y} hx hy => by
        show inner ℂ r (x + y) = 0
        rw [inner_add_right, hx, hy, add_zero]
      smul_mem' := fun c {x} hx => by
        show inner ℂ r (c • x) = 0
        rw [inner_smul_right, hx, mul_zero] }
  have hle : ⨆ k ∈ S, U k ≤ K := iSup₂_le fun k hk u hu =>
    inner_eq_zero_symm.mp (hr_orth k hk u hu)
  have hr_mem : r ∈ K := hle (by rw [h_top]; trivial)
  have hrr : inner ℂ r r = 0 := hr_mem
  have hr0 : r = 0 := inner_self_eq_zero.mp hrr
  exact (sub_eq_zero.mp hr0).symm

lemma sum_orthProjMat_eq_one {S : Finset ℤ}
    (U : ℤ → Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (h_orth : ∀ j k : ℤ, j ≠ k → U j ⟂ U k)
    (h_top : ⨆ k ∈ S, U k = ⊤) :
    ∑ k ∈ S, orthProjMat (U k) = 1 := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro u
  show WithLp.toLp 2 ((∑ k ∈ S, orthProjMat (U k)) *ᵥ u.ofLp) =
      WithLp.toLp 2 ((1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ u.ofLp)
  rw [Matrix.sum_mulVec, Matrix.one_mulVec]
  have hsum : ∀ T : Finset ℤ,
      WithLp.toLp 2 (∑ k ∈ T, orthProjMat (U k) *ᵥ u.ofLp) =
        ∑ k ∈ T, WithLp.toLp 2 (orthProjMat (U k) *ᵥ u.ofLp) := by
    intro T
    induction T using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl
  rw [hsum S]
  simp_rw [orthProjMat_mulVec]
  exact sum_starProjection_eq_self U h_orth h_top u

noncomputable def uMat (S : Finset ℤ)
    (U : ℤ → Submodule ℂ (EuclideanSpace ℂ (Fin n))) (ζ : Circle) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ k ∈ S, (ζ : ℂ) ^ k • orthProjMat (U k)

lemma uMat_one {S : Finset ℤ}
    (U : ℤ → Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (h_orth : ∀ j k : ℤ, j ≠ k → U j ⟂ U k)
    (h_top : ⨆ k ∈ S, U k = ⊤) :
    uMat S U 1 = 1 := by
  simp only [uMat, Circle.coe_one, one_zpow, one_smul]
  exact sum_orthProjMat_eq_one U h_orth h_top

lemma uMat_mul {S : Finset ℤ}
    (U : ℤ → Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (h_orth : ∀ j k : ℤ, j ≠ k → U j ⟂ U k)
    (ζ₁ ζ₂ : Circle) :
    uMat S U (ζ₁ * ζ₂) = uMat S U ζ₁ * uMat S U ζ₂ := by
  dsimp [uMat]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hterm : ∀ j ∈ S, ∑ k ∈ S, ((ζ₁ : ℂ) ^ j * (ζ₂ : ℂ) ^ k) • (orthProjMat (U j) * orthProjMat (U k)) =
      ((ζ₁ : ℂ) ^ j * (ζ₂ : ℂ) ^ j) • orthProjMat (U j) := by
    intro j hj
    have hinner : ∀ k ∈ S, ((ζ₁ : ℂ) ^ j * (ζ₂ : ℂ) ^ k) • (orthProjMat (U j) * orthProjMat (U k)) =
        if k = j then ((ζ₁ : ℂ) ^ j * (ζ₂ : ℂ) ^ j) • orthProjMat (U j) else 0 := by
      intro k _
      by_cases hkj : k = j
      · subst hkj
        rw [if_pos rfl, orthProjMat_mul_self]
      · rw [if_neg hkj, orthProjMat_mul_ortho (h_orth j k (Ne.symm hkj)), smul_zero]
    rw [Finset.sum_congr rfl hinner]
    simp [hj]
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_zpow]

lemma uMat_conjTranspose {S : Finset ℤ}
    (U : ℤ → Submodule ℂ (EuclideanSpace ℂ (Fin n))) (ζ : Circle) :
    (uMat S U ζ)ᴴ = uMat S U ζ⁻¹ := by
  simp only [uMat, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, orthProjMat_conjTranspose]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [circle_coe_zpow_star, zpow_neg, Circle.coe_inv, inv_zpow]

lemma uMat_mem_unitaryGroup {S : Finset ℤ}
    (U : ℤ → Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (h_orth : ∀ j k : ℤ, j ≠ k → U j ⟂ U k)
    (h_top : ⨆ k ∈ S, U k = ⊤) (ζ : Circle) :
    uMat S U ζ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  rw [Matrix.star_eq_conjTranspose, uMat_conjTranspose, ← uMat_mul U h_orth, inv_mul_cancel,
    uMat_one U h_orth h_top]

lemma uMat_continuous {S : Finset ℤ}
    (U : ℤ → Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    Continuous fun ζ : Circle => uMat S U ζ := by
  refine continuous_finsetSum S fun k _ => ?_
  exact (Continuous.zpow₀ continuous_subtype_val k fun ζ => Or.inl (circle_coe_ne_zero ζ)).smul
    continuous_const

lemma uMat_conj_eq (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ))
    (hcont : ∀ A, Continuous fun ζ : Circle => α ζ A)
    {S : Finset ℤ} (hS : ∀ k : ℤ, k ∉ S → weightSpace α k = ⊥)
    (v₀ : EuclideanSpace ℂ (Fin n))
    (h_orth : ∀ j k : ℤ, j ≠ k → W α v₀ j ⟂ W α v₀ k)
    (h_top : ⨆ k ∈ S, W α v₀ k = ⊤)
    (ζ : Circle) (A : Matrix (Fin n) (Fin n) ℂ) :
    α ζ A = uMat S (W α v₀) ζ * A * star (uMat S (W α v₀) ζ) := by
  have hunit : uMat S (W α v₀) ζ * star (uMat S (W α v₀) ζ) = 1 := by
    rw [Matrix.star_eq_conjTranspose, uMat_conjTranspose, ← uMat_mul (W α v₀) h_orth, mul_inv_cancel,
      uMat_one (W α v₀) h_orth h_top]
  have hU_mem : ∀ k ∈ S, ∀ Y : weightSpace α k,
      uMat S (W α v₀) ζ *ᵥ (actOnVec α v₀ k Y).ofLp =
        (ζ : ℂ) ^ k • (actOnVec α v₀ k Y).ofLp := by
    intro k hk Y
    dsimp [uMat]
    rw [Matrix.sum_mulVec]
    have hterm : ∀ j ∈ S, ((ζ : ℂ) ^ j • orthProjMat (W α v₀ j)) *ᵥ (actOnVec α v₀ k Y).ofLp =
        if j = k then (ζ : ℂ) ^ k • (actOnVec α v₀ k Y).ofLp else 0 := by
      intro j _
      rw [Matrix.smul_mulVec]
      by_cases hjk : j = k
      · subst hjk
        have hproj_eq : orthProjMat (W α v₀ j) *ᵥ (actOnVec α v₀ j Y).ofLp =
            (actOnVec α v₀ j Y).ofLp := by
          have hveq := orthProjMat_mulVec (W α v₀ j) (actOnVec α v₀ j Y)
          have hmem : actOnVec α v₀ j Y ∈ W α v₀ j := LinearMap.mem_range_self _ _
          rw [Submodule.starProjection_eq_self_iff.mpr hmem] at hveq
          exact congrArg WithLp.ofLp hveq
        rw [if_pos rfl, hproj_eq]
      · have hproj0 : orthProjMat (W α v₀ j) *ᵥ (actOnVec α v₀ k Y).ofLp = 0 := by
          have hv0 := orthProjMat_mulVec (W α v₀ j) (actOnVec α v₀ k Y)
          have hz : (W α v₀ j).starProjection (actOnVec α v₀ k Y) = 0 := by
            refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (zero_mem _) fun w hw => ?_
            rw [sub_zero]
            have hmem : actOnVec α v₀ k Y ∈ W α v₀ k := LinearMap.mem_range_self _ _
            exact inner_eq_zero_symm.mp
              (Submodule.isOrtho_iff_inner_eq.mp (h_orth j k hjk) w hw _ hmem)
          rw [hz] at hv0
          exact congrArg WithLp.ofLp hv0
        rw [if_neg hjk, hproj0, smul_zero]
    rw [Finset.sum_congr rfl hterm]
    simp [hk]
  have hwt : ∀ m : ℤ, ∀ X ∈ weightSpace α m,
      uMat S (W α v₀) ζ * X = α ζ X * uMat S (W α v₀) ζ := by
    intro m X hX
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro w
    show WithLp.toLp 2 ((uMat S (W α v₀) ζ * X) *ᵥ w.ofLp) =
        WithLp.toLp 2 ((α ζ X * uMat S (W α v₀) ζ) *ᵥ w.ofLp)
    apply congrArg (WithLp.toLp 2)
    have hmul_w : ∀ k ∈ S, ∀ y ∈ W α v₀ k,
        uMat S (W α v₀) ζ *ᵥ (X *ᵥ y.ofLp) = (α ζ X * uMat S (W α v₀) ζ) *ᵥ y.ofLp := by
      intro k hk y hy
      rcases hy with ⟨Y, rfl⟩
      have hUy := hU_mem k hk Y
      have hRHS : (α ζ X * uMat S (W α v₀) ζ) *ᵥ (actOnVec α v₀ k Y).ofLp =
          (ζ : ℂ) ^ (m + k) • (X *ᵥ (actOnVec α v₀ k Y).ofLp) := by
        rw [← Matrix.mulVec_mulVec, hUy, hX ζ, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
          ← zpow_add₀ (circle_coe_ne_zero ζ)]
      rw [hRHS]
      have hXY : X * Y.1 ∈ weightSpace α (m + k) := mul_mem_weightSpace α hX Y.2
      have hactXY : X *ᵥ (actOnVec α v₀ k Y).ofLp = (actOnVec α v₀ (m + k) ⟨X * Y.1, hXY⟩).ofLp := by
        simp [actOnVec, Matrix.mulVec_mulVec]
      by_cases hmk : m + k ∈ S
      · rw [hactXY, hU_mem (m + k) hmk ⟨X * Y.1, hXY⟩]
      · have hXY0 : X * Y.1 = 0 := by
          rw [hS (m + k) hmk] at hXY
          exact hXY
        rw [hactXY]
        have hzero : (actOnVec α v₀ (m + k) ⟨X * Y.1, hXY⟩).ofLp = 0 := by
          simp [actOnVec, hXY0]
        rw [hzero, Matrix.mulVec_zero, smul_zero]
    let E : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
      { carrier := {z | uMat S (W α v₀) ζ *ᵥ (X *ᵥ z.ofLp) =
          (α ζ X * uMat S (W α v₀) ζ) *ᵥ z.ofLp}
        zero_mem' := by simp
        add_mem' := fun {x y} hx hy => by
          show uMat S (W α v₀) ζ *ᵥ (X *ᵥ (x.ofLp + y.ofLp)) =
            (α ζ X * uMat S (W α v₀) ζ) *ᵥ (x.ofLp + y.ofLp)
          rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, hx, hy]
        smul_mem' := fun c {x} hx => by
          show uMat S (W α v₀) ζ *ᵥ (X *ᵥ (c • x.ofLp)) =
            (α ζ X * uMat S (W α v₀) ζ) *ᵥ (c • x.ofLp)
          rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hx] }
    have hle : ⨆ k ∈ S, W α v₀ k ≤ E := iSup₂_le hmul_w
    have hw_mem : w ∈ E := hle (by rw [h_top]; trivial)
    rw [← Matrix.mulVec_mulVec]
    exact hw_mem
  have hmul_A : uMat S (W α v₀) ζ * A = α ζ A * uMat S (W α v₀) ζ := by
    rw [← sum_proj_eq_self α hcont hS A]
    rw [Matrix.mul_sum, map_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact hwt m (proj α m A) (proj_mem_weightSpace α hcont m A)
  rw [hmul_A, Matrix.mul_assoc, hunit, Matrix.mul_one]

end Projections

end OMA.P_mo_136770

open OMA.P_mo_136770
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_136770.main := by
  intro n α hcont
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, continuous_const, fun ζ A => ?_⟩
    exact Subsingleton.elim _ _
  · have : NeZero n := ⟨hn⟩
    have hfin : {k : ℤ | weightSpace α k ≠ ⊥}.Finite := weightSpaces_finite α hcont
    let S : Finset ℤ := insert 0 hfin.toFinset
    have hS : ∀ k : ℤ, k ∉ S → weightSpace α k = ⊥ := by
      intro k hk
      by_contra hne
      apply hk
      exact Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hne)
    have hS0 : (0 : ℤ) ∈ S := Finset.mem_insert_self 0 _
    obtain ⟨m, hmS, hm_ne⟩ : ∃ m : ℤ, m ∈ S ∧ weightSpace α m ≠ ⊥ :=
      ⟨0, hS0, fun hbot => by
        have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ weightSpace α 0 := one_mem_weightSpace_zero α
        rw [hbot] at h1
        exact one_ne_zero h1⟩
    let T : Finset ℤ := S.filter fun k => weightSpace α k ≠ ⊥
    have hT_ne : T.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hmS, hm_ne⟩⟩
    let M₀ : ℤ := T.max' hT_ne
    have hM₀_mem : M₀ ∈ T := Finset.max'_mem T hT_ne
    have hM₀_ne : weightSpace α M₀ ≠ ⊥ := (Finset.mem_filter.mp hM₀_mem).2
    have hM₀_max : ∀ k : ℤ, weightSpace α k ≠ ⊥ → k ≤ M₀ := by
      intro k hk
      have hkT : k ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hk), hk⟩
      exact Finset.le_max' T k hkT
    obtain ⟨X₀, hX₀_mem, hX₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM₀_ne
    obtain ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀ : Fin n, X₀ i₀ j₀ ≠ 0 := by
      by_contra h
      push Not at h
      apply hX₀_ne
      ext i j
      exact h i j
    let v₀ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (X₀ *ᵥ Pi.single j₀ 1)
    have hv₀_ne : v₀ ≠ 0 := by
      intro hzero
      apply hij₀
      have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin n) => x.ofLp i₀) hzero
      simp only [v₀, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PiLp.zero_apply] at h0
      exact h0
    have h_orth : ∀ j k : ℤ, j ≠ k → W α v₀ j ⟂ W α v₀ k := fun j k hjk =>
      W_ortho α hX₀_mem j₀
        (fun r hr => by_contra fun hne => absurd (hM₀_max r hne) (not_le_of_gt hr)) hjk
    have h_top : ⨆ k ∈ S, W α v₀ k = ⊤ := iSup_W_eq_top α hcont hS v₀ hv₀_ne
    let uFun : Circle → Matrix.unitaryGroup (Fin n) ℂ :=
      fun ζ => ⟨uMat S (W α v₀) ζ, uMat_mem_unitaryGroup (W α v₀) h_orth h_top ζ⟩
    let u : Circle →* Matrix.unitaryGroup (Fin n) ℂ :=
      { toFun := uFun
        map_one' := by
          ext i j
          exact congrArg (fun m : Matrix (Fin n) (Fin n) ℂ => m i j)
            (uMat_one (W α v₀) h_orth h_top)
        map_mul' := fun ζ₁ ζ₂ => by
          ext i j
          exact congrArg (fun m : Matrix (Fin n) (Fin n) ℂ => m i j)
            (uMat_mul (W α v₀) h_orth ζ₁ ζ₂) }
    refine ⟨u, ?_, fun ζ A => ?_⟩
    · exact (uMat_continuous (W α v₀)).subtype_mk _
    · exact uMat_conj_eq α hcont hS v₀ h_orth h_top ζ A

