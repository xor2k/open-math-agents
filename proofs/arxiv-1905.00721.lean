import OMAStatements.S_arxiv_1905_00721
import Mathlib

open Filter Topology OMA.S_arxiv_1905_00721 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00721.main := by
  intro d hd
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0:ℝ) < d := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro v hv0 hrec
    have hpos : ∀ k, 0 < v k := by
      intro k
      induction k with
      | zero => linarith
      | succ k ih => rw [hrec]; positivity
    have hc : ((d:ℝ) * ((d:ℝ)+1))⁻¹ = ((d:ℝ) * ((d:ℝ)+1))⁻¹ / ((d:ℝ)+1) + 1 / ((d:ℝ)+1)^2 := by
      field_simp
      ring
    have hstep : ∀ k, (v (k+1))⁻¹ = (v k)⁻¹ / ((d:ℝ)+1) + 1 / ((d:ℝ)+1)^2 := by
      intro k
      have := hpos k
      rw [hrec]
      field_simp
    have hclosed : ∀ k, (v k)⁻¹ = ((d:ℝ) * ((d:ℝ)+1))⁻¹ + ((v 0)⁻¹ - ((d:ℝ) * ((d:ℝ)+1))⁻¹) * (1 / ((d:ℝ)+1))^k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [hstep, ih, pow_succ]
        linear_combination (-1) * hc
    have hgeom : Tendsto (fun k : ℕ => (1 / ((d:ℝ)+1))^k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one (by linarith)).2 (by linarith))
    have hw : Tendsto (fun k => (v k)⁻¹) atTop (𝓝 ((d:ℝ) * ((d:ℝ)+1))⁻¹) := by
      have := (hgeom.const_mul ((v 0)⁻¹ - ((d:ℝ) * ((d:ℝ)+1))⁻¹)).const_add (((d:ℝ) * ((d:ℝ)+1))⁻¹)
      simp only [mul_zero, add_zero] at this
      refine this.congr ?_
      intro k
      exact (hclosed k).symm
    have hne : ((d:ℝ) * ((d:ℝ)+1))⁻¹ ≠ 0 := by positivity
    refine ⟨?_, ?_⟩
    · have h1 := hw.inv₀ hne
      simp only [inv_inv] at h1
      exact h1
    · have h1 := (hw.const_add (1 / ((d:ℝ)+1))).inv₀ (by positivity)
      have h2 : (1 / ((d:ℝ)+1) + ((d:ℝ) * ((d:ℝ)+1))⁻¹)⁻¹ = d := by
        field_simp
      rw [h2] at h1
      refine h1.congr ?_
      intro k
      have := hpos k
      unfold harmonicDegree
      field_simp
      ring
  · have hF : (1:ℝ) ≤ ((d.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero d)
    have hdF : (d:ℝ) ≤ ((d.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.self_le_factorial d
    have hfac : (((d + 1).factorial : ℕ) : ℝ) = ((d:ℝ)+1) * ((d.factorial : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac]
    refine ⟨?_, ?_, ?_⟩
    · unfold harmonicDegree
      field_simp
      ring
    · rw [le_div_iff₀ (by linarith)]
      nlinarith
    · rw [div_lt_iff₀ (by linarith)]
      nlinarith
  · intro n v hn hv
    unfold harmonicDegree
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
