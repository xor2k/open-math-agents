import OMAStatements.S_mo_365403
import Mathlib

open OMA.S_mo_365403

theorem OMA.solution : type_of% @OMA.S_mo_365403.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Dual characterization of DEC against future-directed timelike vectors
    intro n μ S
    set SS : ℝ := ∑ i : Fin n, S i ^ 2
    have hSS_nn : 0 ≤ SS := Finset.sum_nonneg fun i _ => sq_nonneg _
    constructor
    · rintro ⟨hμ, hle⟩ v0 v hv0 hvv
      have hcs : (∑ i : Fin n, S i * v i) ^ 2 ≤ SS * (∑ i : Fin n, v i ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ S v
      have hprod : (∑ i : Fin n, S i * v i) ^ 2 ≤ (μ * v0) ^ 2 := by
        calc (∑ i : Fin n, S i * v i) ^ 2 ≤ SS * ∑ i : Fin n, v i ^ 2 := hcs
          _ ≤ μ ^ 2 * v0 ^ 2 := mul_le_mul hle hvv.le (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg μ)
          _ = (μ * v0) ^ 2 := by ring
      nlinarith [mul_nonneg hμ hv0.le]
    · intro hdual
      have hμ_nn : 0 ≤ μ := by
        have := hdual 1 0 one_pos (by simp)
        simp at this; exact this
      refine ⟨hμ_nn, ?_⟩
      by_cases hSS0 : SS = 0
      · rw [show ∑ i : Fin n, S i ^ 2 = SS from rfl, hSS0]; exact sq_nonneg μ
      · have hSS_pos : 0 < SS := lt_of_le_of_ne hSS_nn (Ne.symm hSS0)
        have hbd : ∀ ε : ℝ, 0 < ε → SS ≤ μ * (Real.sqrt SS + ε) := fun ε hε => by
          have hv0 : 0 < Real.sqrt SS + ε := by linarith [Real.sqrt_nonneg SS]
          have hvv : (∑ i : Fin n, S i ^ 2) < (Real.sqrt SS + ε) ^ 2 := by
            change SS < _
            nlinarith [Real.sq_sqrt hSS_nn, Real.sqrt_nonneg SS]
          have h := hdual (Real.sqrt SS + ε) S hv0 hvv
          have : ∑ i : Fin n, S i * S i = SS := Finset.sum_congr rfl fun i _ => (sq (S i)).symm
          rw [this] at h; linarith
        have hle_sqrt : SS ≤ μ * Real.sqrt SS := by
          by_contra hlt
          push Not at hlt
          have hε : 0 < (SS - μ * Real.sqrt SS) / (2 * (μ + 1)) := by
            exact div_pos (by linarith) (by linarith)
          have hb := hbd _ hε
          have h1 : μ * ((SS - μ * Real.sqrt SS) / (2 * (μ + 1))) < SS - μ * Real.sqrt SS := by
            rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (μ + 1))]
            nlinarith
          linarith
        have hsq_pos : 0 < Real.sqrt SS := Real.sqrt_pos.mpr hSS_pos
        have hrt : Real.sqrt SS ≤ μ := by
          nlinarith [Real.sq_sqrt hSS_nn]
        nlinarith [Real.sq_sqrt hSS_nn]
  · -- (2) Convex cone closure of DEC
    intro n μ1 μ2 c S1 S2 hc ⟨hμ1, hle1⟩ ⟨hμ2, hle2⟩
    refine ⟨⟨by linarith, ?_⟩, ⟨mul_nonneg hc hμ1, ?_⟩⟩
    · have hexp : ∑ i : Fin n, (S1 i + S2 i) ^ 2 =
          (∑ i : Fin n, S1 i ^ 2) + 2 * (∑ i : Fin n, S1 i * S2 i) + ∑ i : Fin n, S2 i ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hcs : (∑ i : Fin n, S1 i * S2 i) ^ 2 ≤ (∑ i : Fin n, S1 i ^ 2) * (∑ i : Fin n, S2 i ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ S1 S2
      have hprod : (∑ i : Fin n, S1 i * S2 i) ^ 2 ≤ (μ1 * μ2) ^ 2 := by
        calc (∑ i : Fin n, S1 i * S2 i) ^ 2
            ≤ (∑ i : Fin n, S1 i ^ 2) * (∑ i : Fin n, S2 i ^ 2) := hcs
          _ ≤ μ1 ^ 2 * μ2 ^ 2 := mul_le_mul hle1 hle2 (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg μ1)
          _ = (μ1 * μ2) ^ 2 := by ring
      have hcross : ∑ i : Fin n, S1 i * S2 i ≤ μ1 * μ2 := by nlinarith [mul_nonneg hμ1 hμ2]
      rw [hexp]; nlinarith
    · have hexp : ∑ i : Fin n, (c * S1 i) ^ 2 = c ^ 2 * ∑ i : Fin n, S1 i ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, mul_pow]
      exact mul_le_mul_of_nonneg_left hle1 (sq_nonneg c)
  · -- (3) Hamiltonian constraint for umbilical k = lam * g
    intro n lam
    have hsum : (∑ _i : Fin n, lam ^ 2) = (n : ℝ) * lam ^ 2 := by simp
    have heq : ((n : ℝ) * lam) ^ 2 - (∑ _i : Fin n, lam ^ 2) = (n : ℝ) * ((n : ℝ) - 1) * lam ^ 2 := by
      rw [hsum]; ring
    have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * lam ^ 2 := by
      by_cases hn : n = 0
      · subst hn; simp
      · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        have h2 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := mul_nonneg (Nat.cast_nonneg n) (by linarith)
        exact mul_nonneg h2 (sq_nonneg lam)
    exact ⟨heq, hnn⟩
  · -- (4) Time-symmetric constraint 16 pi mu = R
    intro R μ h
    have hpi : 0 < 16 * Real.pi := by positivity
    rw [← h]; exact ⟨fun hμ => mul_nonneg hpi.le hμ, fun hR => by nlinarith⟩
  · -- (5) Unique intersection of maximal timelike line with constant-time Cauchy slices
    intro n p0 c1 c2 u0 u hu0 _
    refine ⟨⟨(c1 - p0) / u0, by field_simp [hu0.ne']; ring, fun t ht => ?_⟩,
            ⟨(c2 - p0) / u0, by field_simp [hu0.ne']; ring, fun t ht => ?_⟩⟩
    · field_simp [hu0.ne']; linarith
    · field_simp [hu0.ne']; linarith
