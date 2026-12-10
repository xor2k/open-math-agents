import OMAStatements.S_mo_130670
import Mathlib

open scoped Matrix NNReal

theorem OMA.solution : type_of% @OMA.S_mo_130670.main := by
  intro n β A B p E hE hout hin hne
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin n), v = WithLp.toLp 2 ((B - A) *ᵥ p) := ⟨_, rfl⟩
  rw [← hv]
  have h1 : v = ∑ i, v i • EuclideanSpace.single i (1:ℝ) := by
    ext j
    simp [Pi.single_apply]
  have h2 : ‖v‖ ≤ ∑ i, |v i| := by
    calc ‖v‖ = ‖∑ i, v i • EuclideanSpace.single i (1:ℝ)‖ := by rw [← h1]
      _ ≤ ∑ i, ‖v i • EuclideanSpace.single i (1:ℝ)‖ := norm_sum_le _ _
      _ = ∑ i, |v i| := by
        apply Finset.sum_congr rfl
        intro i _
        simp [norm_smul]
  have h3 : ∀ i, |v i| ≤ ∑ j, |(B - A) i j * p j| := by
    intro i
    have : v i = ∑ j, (B - A) i j * p j := by
      simp [hv, Matrix.mulVec, dotProduct]
    rw [this]
    exact Finset.abs_sum_le_sum_abs _ _
  have h4 : ∀ e : Fin n × Fin n, |(B - A) e.1 e.2 * p e.2| ≤
      if e ∈ E then 2 * |A e.1 e.2 * p e.2| else 0 := by
    intro e
    by_cases he : e ∈ E
    · rw [if_pos he, abs_mul]
      have hb := hin e he
      have : |(B - A) e.1 e.2| ≤ 2 * |A e.1 e.2| := by
        simp only [Matrix.sub_apply]
        rcases hb with hb | hb | hb
        · rw [hb]; simp; linarith [abs_nonneg (A e.1 e.2)]
        · rw [hb]
          have : -A e.1 e.2 - A e.1 e.2 = -(2 * A e.1 e.2) := by ring
          rw [this, abs_neg, abs_mul]; simp
        · rw [hb]
          have : 2 * A e.1 e.2 - A e.1 e.2 = A e.1 e.2 := by ring
          rw [this]; linarith [abs_nonneg (A e.1 e.2)]
      rw [abs_mul (A e.1 e.2) (p e.2)]
      calc |(B - A) e.1 e.2| * |p e.2| ≤ (2 * |A e.1 e.2|) * |p e.2| :=
            mul_le_mul_of_nonneg_right this (abs_nonneg _)
        _ = 2 * (|A e.1 e.2| * |p e.2|) := by ring
    · rw [if_neg he]
      simp [Matrix.sub_apply, hout e he]
  have h5 : ∑ i, ∑ j, |(B - A) i j * p j| ≤ 2 * ∑ e ∈ E, |A e.1 e.2 * p e.2| := by
    rw [← Fintype.sum_prod_type' (f := fun i j => |(B - A) i j * p j|)]
    calc ∑ e : Fin n × Fin n, |(B - A) e.1 e.2 * p e.2|
        ≤ ∑ e : Fin n × Fin n, (if e ∈ E then 2 * |A e.1 e.2 * p e.2| else 0) :=
          Finset.sum_le_sum (fun e _ => h4 e)
      _ = 2 * ∑ e ∈ E, |A e.1 e.2 * p e.2| := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
  have h6 : ∑ e ∈ E, OMA.S_mo_130670.weight A p e ≤ OMA.S_mo_130670.largestWeight A p β := by
    apply Finset.le_sup (f := fun E => ∑ e ∈ E, OMA.S_mo_130670.weight A p e)
    simp [hE]
  have h7 : ((∑ e ∈ E, OMA.S_mo_130670.weight A p e : ℝ≥0) : ℝ) ≤ (OMA.S_mo_130670.largestWeight A p β : ℝ) := by exact_mod_cast h6
  have h8 : ((∑ e ∈ E, OMA.S_mo_130670.weight A p e : ℝ≥0) : ℝ) = ∑ e ∈ E, |A e.1 e.2 * p e.2| := by
    rw [NNReal.coe_sum]; rfl
  have h9 : ‖v‖ ≤ 2 * (OMA.S_mo_130670.largestWeight A p β : ℝ) := by
    calc ‖v‖ ≤ ∑ i, |v i| := h2
      _ ≤ ∑ i, ∑ j, |(B - A) i j * p j| := Finset.sum_le_sum (fun i _ => h3 i)
      _ ≤ 2 * ∑ e ∈ E, |A e.1 e.2 * p e.2| := h5
      _ ≤ 2 * (OMA.S_mo_130670.largestWeight A p β : ℝ) := by rw [← h8]; linarith
  exact h9
