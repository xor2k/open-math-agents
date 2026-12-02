import OMAStatements.S_arxiv_2602_05622
import Mathlib

namespace OMA.S_arxiv_2602_05622_aux

open Filter Topology

lemma harm_bounds (N : ℕ) : 0 ≤ (harmonic N : ℝ) ∧ (harmonic N : ℝ) ≤ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h : (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + ((n + 1 : ℕ) : ℝ)⁻¹ := by
      rw [harmonic_succ]; push_cast; ring
    rw [h]
    have hpos : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hle : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
    refine ⟨by have := inv_nonneg.mpr hpos.le; linarith [ih.1], ?_⟩
    push_cast at *
    linarith [ih.2]

lemma psum (x : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, x ^ (n + 1) * (1 - x) * (harmonic (n + 1) : ℝ)
      = ∑ n ∈ Finset.range N, x ^ (n + 1) / (n + 1) - (harmonic N : ℝ) * x ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h : (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + ((n + 1 : ℕ) : ℝ)⁻¹ := by
      rw [harmonic_succ]; push_cast; ring
    rw [h]
    push_cast
    have : ((n:ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring

lemma hs (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    HasSum (fun n : ℕ => x ^ (n + 1) * (1 - x) * (harmonic (n + 1) : ℝ)) (-Real.log (1 - x)) := by
  have hnn : ∀ n : ℕ, 0 ≤ x ^ (n + 1) * (1 - x) * (harmonic (n + 1) : ℝ) := fun n =>
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (harm_bounds _).1
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  simp only [psum]
  have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_lt]; constructor <;> linarith)).tendsto_sum_nat
  have hz : Tendsto (fun N : ℕ => (harmonic N : ℝ) * x ^ (N + 1)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) * x ^ N * x) atTop (𝓝 0) := by
      simpa using (tendsto_self_mul_const_pow_of_lt_one h0.le h1).mul_const x
    refine squeeze_zero (fun N => mul_nonneg (harm_bounds N).1 (by positivity)) (fun N => ?_) h2
    calc (harmonic N : ℝ) * x ^ (N + 1) ≤ (N : ℝ) * x ^ (N + 1) :=
          mul_le_mul_of_nonneg_right (harm_bounds N).2 (by positivity)
      _ = (N : ℝ) * x ^ N * x := by ring
  simpa using hlog.sub hz

end OMA.S_arxiv_2602_05622_aux

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_05622.main := by
  intro p α τ hp0 hp1 hpa hpa' hα hτ
  have hq : 0 < 1 - p := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 := OMA.S_arxiv_2602_05622_aux.hs p hp0 hp1
    have h2 := OMA.S_arxiv_2602_05622_aux.hs (1 - p) hq (by linarith)
    have h3 := (h1.sub h2).mul_left τ
    have e : τ * (-Real.log (1 - p) - -Real.log (1 - (1 - p))) = τ * Real.log (p / (1 - p)) := by
      rw [Real.log_div hp0.ne' hq.ne']
      have : 1 - (1 - p) = p := by ring
      rw [this]; ring
    rw [e] at h3
    have hf : (fun n : ℕ => τ * (p ^ (n + 1) * (1 - p) - (1 - p) ^ (n + 1) * p) * (harmonic (n + 1) : ℝ))
        = fun i : ℕ => τ * (p ^ (i + 1) * (1 - p) * (harmonic (i + 1) : ℝ)
          - (1 - p) ^ (i + 1) * (1 - (1 - p)) * (harmonic (i + 1) : ℝ)) := by
      funext n; ring
    rw [hf]; exact h3
  · have g1 := (hasSum_geometric_of_lt_one hp0.le hp1).mul_left p
    have g2 := (hasSum_geometric_of_lt_one hq.le (by linarith : 1 - p < 1)).mul_left (1 - p)
    have := g1.add g2
    have e : p * (1 - p)⁻¹ + (1 - p) * (1 - (1 - p))⁻¹ = p / (1 - p) + (1 - p) / p := by
      have : 1 - (1 - p) = p := by ring
      rw [this]; ring
    rw [e] at this
    have hf : (fun n : ℕ => p ^ (n + 1) + (1 - p) ^ (n + 1))
        = fun b : ℕ => p * p ^ b + (1 - p) * (1 - p) ^ b := by
      funext n; ring
    rw [hf]; exact this
  · have hα0 : 0 < α := by linarith
    have h1a : 0 < 1 - α := by linarith
    have hhalf : 1 / 2 ≤ α := by linarith
    rw [add_le_add_iff_left, div_add_div _ _ hq.ne' hp0.ne', div_le_div_iff₀ (by positivity) h1a]
    nlinarith [mul_pos hp0 hq, mul_nonneg (sub_nonneg.2 hpa) (sub_nonneg.2 hpa'), mul_pos hα0 h1a]
