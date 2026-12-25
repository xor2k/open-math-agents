import OMAStatements.S_mo_240074

open OMA.S_mo_240074

namespace O280Hida

variable {p : ℕ} [Fact p.Prime]

lemma ultra_sum {ι : Type} (s : Finset ι) (b : ι → ℚ_[p]) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ i, ‖b i‖ ≤ C) : ‖∑ i ∈ s, b i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hb a) ih)

lemma ultra_hasSum (b : ℕ → ℚ_[p]) (a : ℚ_[p]) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ i, ‖b i‖ ≤ C)
    (h : HasSum b a) : ‖a‖ ≤ C :=
  le_of_tendsto' ((continuous_norm.tendsto a).comp h) (fun s => ultra_sum s b C hC hb)

lemma pow_sub_pow_le (x y : ℚ_[p]) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  have : ‖∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)‖ ≤ 1 := by
    apply ultra_sum _ _ 1 zero_le_one
    intro i
    rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hx) (by positivity)
      (pow_le_one₀ (norm_nonneg _) hy)
  calc _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = ‖x - y‖ := one_mul _

lemma coe_norm_le (a : ℤ_[p]) : ‖(a : ℚ_[p])‖ ≤ 1 := a.2

lemma hC (ν : Lambda p →ₐ[ℤ_[p]] ℚ_[p]) (a : ℤ_[p]) :
    ν (PowerSeries.C a) = (a : ℚ_[p]) := by
  have h := ν.commutes a
  rw [PadicInt.algebraMap_apply] at h
  rw [← h]
  rfl

lemma one_sub_unit (w : ℤ_[p]) (hw : ‖w‖ < 1) : IsUnit (1 - w) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_one]
  have hw' : ‖(w : ℚ_[p])‖ < 1 := hw
  apply le_antisymm
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) ?_)
    rw [norm_neg]; exact hw'.le
  · by_contra hc
    push Not at hc
    have e : (1 : ℚ_[p]) = (1 - (w : ℚ_[p])) + w := by ring
    have := IsUltrametricDist.norm_add_le_max (1 - (w : ℚ_[p])) (w : ℚ_[p])
    rw [← e, norm_one] at this
    have := max_lt hc hw'
    linarith

lemma unit_series (u : Lambda p) (hu : IsUnit (PowerSeries.constantCoeff u)) : IsUnit u :=
  PowerSeries.isUnit_iff_constantCoeff.mpr hu

lemma norm_X_lt (ν : Lambda p →ₐ[ℤ_[p]] ℚ_[p]) : ‖ν PowerSeries.X‖ < 1 := by
  by_contra h
  push Not at h
  set x := ν PowerSeries.X with hx
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; linarith
  let c : ℤ_[p] := ⟨x⁻¹, by rw [norm_inv]; exact inv_le_one_of_one_le₀ h⟩
  have hu : IsUnit (1 - PowerSeries.C c * PowerSeries.X : Lambda p) := by
    apply unit_series
    simp
  have := hu.map ν
  rw [map_sub, map_one, map_mul, hC, ← hx] at this
  have hc : ((c : ℚ_[p])) = x⁻¹ := rfl
  rw [hc, inv_mul_cancel₀ hx0, sub_self] at this
  exact not_isUnit_zero this

lemma norm_le_one (ν : Lambda p →ₐ[ℤ_[p]] ℚ_[p]) (g : Lambda p) : ‖ν g‖ ≤ 1 := by
  by_contra h
  push Not at h
  set y := ν g with hy
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; linarith
  have hlt : ‖y⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
  let c : ℤ_[p] := ⟨y⁻¹, hlt.le⟩
  have hu : IsUnit (1 - PowerSeries.C c * g : Lambda p) := by
    apply unit_series
    rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C]
    apply one_sub_unit
    rw [norm_mul]
    calc ‖c‖ * ‖PowerSeries.constantCoeff g‖ ≤ ‖c‖ * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt
  have := hu.map ν
  rw [map_sub, map_one, map_mul, hC, ← hy] at this
  have hc : ((c : ℚ_[p])) = y⁻¹ := rfl
  rw [hc, inv_mul_cancel₀ hy0, sub_self] at this
  exact not_isUnit_zero this

lemma summable_terms (f : Lambda p) (x : ℚ_[p]) (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ => ‖((PowerSeries.coeff n f : ℤ_[p]) : ℚ_[p]) * x ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (norm_nonneg _) hx)
  rw [norm_mul, norm_pow]
  calc _ ≤ 1 * ‖x‖ ^ n := mul_le_mul_of_nonneg_right (coe_norm_le _) (by positivity)
    _ = ‖x‖ ^ n := one_mul _

lemma hasSum_eval (ν : Lambda p →ₐ[ℤ_[p]] ℚ_[p]) (f : Lambda p) :
    HasSum (fun n : ℕ => ((PowerSeries.coeff n f : ℤ_[p]) : ℚ_[p]) * ν PowerSeries.X ^ n)
      (ν f) := by
  set x := ν PowerSeries.X with hx
  have hx1 : ‖x‖ < 1 := norm_X_lt ν
  have hs : Summable (fun n : ℕ => ((PowerSeries.coeff n f : ℤ_[p]) : ℚ_[p]) * x ^ n) :=
    (summable_terms f x hx1).of_norm
  rw [hs.hasSum_iff_tendsto_nat, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun N => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hx1)
  -- f minus its truncation is divisible by X^N
  set S : Lambda p := ∑ n ∈ Finset.range N, PowerSeries.C (PowerSeries.coeff n f) *
    PowerSeries.X ^ n with hS
  have hdvd : (PowerSeries.X : Lambda p) ^ N ∣ f - S := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, hS, map_sum]
    simp only [PowerSeries.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range.mpr hm]
  obtain ⟨h, hh⟩ := hdvd
  have hνS : ν S = ∑ n ∈ Finset.range N, ((PowerSeries.coeff n f : ℤ_[p]) : ℚ_[p]) * x ^ n := by
    rw [hS, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, map_pow, hC]
  have hf : ν f = ν S + x ^ N * ν h := by
    have := congrArg ν hh
    rw [map_sub, map_mul, map_pow] at this
    rw [← hx] at this
    linear_combination this
  rw [hf, hνS]
  have : ∑ n ∈ Finset.range N, ((PowerSeries.coeff n f : ℤ_[p]) : ℚ_[p]) * x ^ n -
      (∑ n ∈ Finset.range N, ((PowerSeries.coeff n f : ℤ_[p]) : ℚ_[p]) * x ^ n + x ^ N * ν h)
      = -(x ^ N * ν h) := by ring
  rw [this, norm_neg, norm_mul, norm_pow]
  calc _ ≤ ‖x‖ ^ N * 1 := mul_le_mul_of_nonneg_left (norm_le_one ν h) (by positivity)
    _ = ‖x‖ ^ N := mul_one _

/-- Evaluation of power series at a point of the open unit disc. -/
noncomputable def evF (x : ℚ_[p]) (f : Lambda p) : ℚ_[p] :=
  ∑' n : ℕ, ((PowerSeries.coeff n f : ℤ_[p]) : ℚ_[p]) * x ^ n

lemma coe_sum {ι : Type} (s : Finset ι) (g : ι → ℤ_[p]) :
    ((∑ i ∈ s, g i : ℤ_[p]) : ℚ_[p]) = ∑ i ∈ s, (g i : ℚ_[p]) := by
  have := map_sum (algebraMap ℤ_[p] ℚ_[p]) g s
  simpa [PadicInt.algebraMap_apply] using this

lemma evF_single (x : ℚ_[p]) (f : Lambda p) (k : ℕ)
    (h : ∀ n, n ≠ k → PowerSeries.coeff n f = 0) :
    evF x f = ((PowerSeries.coeff k f : ℤ_[p]) : ℚ_[p]) * x ^ k := by
  unfold evF
  rw [tsum_eq_single k]
  intro n hn
  rw [h n hn]
  simp

/-- The evaluation homomorphism at x. -/
noncomputable def ev (x : ℚ_[p]) (hx : ‖x‖ < 1) : Lambda p →ₐ[ℤ_[p]] ℚ_[p] where
  toFun := evF x
  map_one' := by
    rw [evF_single x 1 0 (fun n hn => by rw [PowerSeries.coeff_one, if_neg hn])]
    simp
  map_mul' f g := by
    unfold evF
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_terms f x hx)
      (summable_terms g x hx)]
    refine tsum_congr fun n => ?_
    rw [PowerSeries.coeff_mul, coe_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hkl, pow_add, PadicInt.coe_mul]
    ring
  map_zero' := by
    unfold evF
    simp
  map_add' f g := by
    unfold evF
    rw [← (summable_terms f x hx).of_norm.tsum_add (summable_terms g x hx).of_norm]
    refine tsum_congr fun n => ?_
    rw [map_add, PadicInt.coe_add]
    ring
  commutes' a := by
    show evF x _ = _
    rw [PadicInt.algebraMap_apply]
    have e : (algebraMap ℤ_[p] (Lambda p) a) = PowerSeries.C a := rfl
    rw [e, evF_single x _ 0 (fun n hn => by rw [PowerSeries.coeff_C, if_neg hn])]
    simp

lemma ev_X (x : ℚ_[p]) (hx : ‖x‖ < 1) : ev x hx PowerSeries.X = x := by
  show evF x _ = _
  rw [evF_single x _ 1 (fun n hn => by rw [PowerSeries.coeff_X, if_neg hn])]
  simp

lemma part2 (x : ℚ_[p]) (hx : ‖x‖ < 1) :
    ∃! ν : Lambda p →ₐ[ℤ_[p]] ℚ_[p], ν PowerSeries.X = x := by
  refine ⟨ev x hx, ev_X x hx, fun μ hμ => ?_⟩
  ext f
  have h1 := hasSum_eval μ f
  rw [hμ] at h1
  rw [← h1.tsum_eq]
  rfl

lemma lip (ν μ : Lambda p →ₐ[ℤ_[p]] ℚ_[p]) (f : Lambda p) :
    ‖ν f - μ f‖ ≤ ‖ν PowerSeries.X - μ PowerSeries.X‖ := by
  have h := (hasSum_eval ν f).sub (hasSum_eval μ f)
  refine ultra_hasSum _ _ _ (norm_nonneg _) (fun n => ?_) h
  rw [← mul_sub, norm_mul]
  calc _ ≤ 1 * ‖ν PowerSeries.X ^ n - μ PowerSeries.X ^ n‖ :=
        mul_le_mul_of_nonneg_right (coe_norm_le _) (norm_nonneg _)
    _ = ‖ν PowerSeries.X ^ n - μ PowerSeries.X ^ n‖ := one_mul _
    _ ≤ ‖ν PowerSeries.X - μ PowerSeries.X‖ :=
        pow_sub_pow_le _ _ (norm_X_lt ν).le (norm_X_lt μ).le n

end O280Hida

open O280Hida in
theorem OMA.solution : type_of% @OMA.S_mo_240074.main := by
  intro p _
  refine ⟨fun ν => ⟨norm_X_lt ν, norm_le_one ν, hasSum_eval ν⟩, part2, lip, ?_, ?_⟩
  · intro ν νs
    constructor
    · intro h
      exact h PowerSeries.X
    · intro h f
      rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
      exact squeeze_zero (fun k => norm_nonneg _) (fun k => lip _ _ f) h
  · intro k
    have hp1 : ‖(1 + (p : ℚ_[p]))‖ ≤ 1 := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) ?_)
      exact Padic.norm_p_lt_one.le
    have hx : ‖(1 + (p : ℚ_[p])) ^ k - 1‖ < 1 := by
      have := pow_sub_pow_le (1 + (p : ℚ_[p])) 1 hp1 (by simp) k
      rw [one_pow, add_sub_cancel_left] at this
      exact lt_of_le_of_lt this Padic.norm_p_lt_one
    obtain ⟨ν, hν, huniq⟩ := part2 _ hx
    refine ⟨ν, ?_, fun μ hμ => huniq μ ?_⟩
    · show ν (1 + PowerSeries.X) = _
      rw [map_add, map_one, hν]; ring
    · show μ PowerSeries.X = _
      have hμ' : μ (1 + PowerSeries.X) = (1 + (p : ℚ_[p])) ^ k := hμ
      rw [map_add, map_one] at hμ'
      linear_combination hμ'
