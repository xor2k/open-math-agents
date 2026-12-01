import OMAStatements.S_mo_424659
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_424659.main := by
  intro N hN S a γ p q hγ hγS hγp hpa hγq hqm r hr0 hr F D
  have hN' : (2:ℝ) < N := by exact_mod_cast hN
  have hN2 : (0:ℝ) < (N:ℝ) - 2 := by linarith
  have ha : a = N / ((N:ℝ) - 2) := by
    simp only [a, S]; field_simp
  have ha1 : 1 < a := by
    rw [ha, lt_div_iff₀ hN2]; linarith
  have ha0 : 0 < a := by linarith
  have ha1' : a - 1 ≠ 0 := by linarith
  have ha1p : 0 < a - 1 := by linarith
  have hqS : q < S := lt_of_lt_of_le hqm (min_le_right _ _)
  have hSa : S * (a - 1) = a * (S - 2) := by simp only [a]; ring
  have hD : 0 < D := by
    have hFS : F < S := by
      simp only [F]
      rw [div_lt_iff₀ ha1p, hSa]
      nlinarith
    simp only [D]; linarith
  have hD0 : D ≠ 0 := hD.ne'
  have hF : a * (F + 2 - q) = F := by
    simp only [F]; field_simp; ring
  have hrk : ∀ k : ℕ, r k = F + a ^ k * D := by
    intro k
    induction k with
    | zero => simp [hr0, D]
    | succ k ih =>
      rw [hr, ih]
      have : a * (F + a ^ k * D + 2 - q) = a * (F + 2 - q) + a * a ^ k * D := by ring
      rw [this, hF]; ring
  have hsum : ∀ k : ℕ, (∑ i ∈ Finset.range k, a ^ (i + 1)) = a * (a ^ k - 1) / (a - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      field_simp; ring
  have hx : Tendsto (fun k : ℕ => (a ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt ha1)
  have hpos : ∀ k : ℕ, 0 < a ^ k := fun k => pow_pos ha0 k
  refine ⟨hD, hsum, ?_, ?_⟩
  · have hfun : (fun k : ℕ => (∑ i ∈ Finset.range k, a ^ (i + 1)) / r k) =
        fun k : ℕ => (a * (1 - (a ^ k)⁻¹) / (a - 1)) / (F * (a ^ k)⁻¹ + D) := by
      funext k
      have hk := (hpos k).ne'
      rw [hsum, hrk]
      have hden : F * (a ^ k)⁻¹ + D ≠ 0 := by
        intro h
        have : F + a ^ k * D = a ^ k * (F * (a ^ k)⁻¹ + D) := by field_simp
        have h2 : F + a ^ k * D = 0 := by rw [this, h]; ring
        have : 0 < F + a ^ k * D := by
          have hFpos : 0 < F := by
            simp only [F]
            apply div_pos _ ha1p
            apply mul_pos ha0; linarith
          have := hpos k
          positivity
        linarith
      field_simp
    rw [hfun]
    have h1 : Tendsto (fun k : ℕ => a * (1 - (a ^ k)⁻¹) / (a - 1)) atTop (𝓝 (a * (1 - 0) / (a - 1))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hx)).div_const _
    have h2 : Tendsto (fun k : ℕ => F * (a ^ k)⁻¹ + D) atTop (𝓝 (F * 0 + D)) :=
      (tendsto_const_nhds.mul hx).add tendsto_const_nhds
    have := h1.div h2 (by simpa using hD0)
    have e : a / ((a - 1) * D) = a * (1 - 0) / (a - 1) / (F * 0 + D) := by
      simp [div_div]
    rw [e]; exact this
  · have hfun : (fun k : ℕ => a ^ k * r 0 / r k) =
        fun k : ℕ => S / (F * (a ^ k)⁻¹ + D) := by
      funext k
      have hk := (hpos k).ne'
      have hFpos : 0 < F := by
        simp only [F]
        apply div_pos _ ha1p
        apply mul_pos ha0; linarith
      have hden : F * (a ^ k)⁻¹ + D ≠ 0 := by positivity
      rw [hr0, hrk]
      have : F + a ^ k * D = a ^ k * (F * (a ^ k)⁻¹ + D) := by field_simp
      rw [this]
      field_simp
    rw [hfun]
    have h2 : Tendsto (fun k : ℕ => F * (a ^ k)⁻¹ + D) atTop (𝓝 (F * 0 + D)) :=
      (tendsto_const_nhds.mul hx).add tendsto_const_nhds
    have := (tendsto_const_nhds (x := S)).div h2 (by simpa using hD0)
    have e : S / D = S / (F * 0 + D) := by simp
    rw [e]; exact this
