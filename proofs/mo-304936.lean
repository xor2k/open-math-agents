import OMAStatements.S_mo_304936
import Mathlib

open Set OMA.S_mo_304936 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304936.main) := by
  intro h
  have hc : ∀ k : ℝ, |k| ≤ 1 → ∀ Ω' : Set ℝ, Bound (1/2) Ω' 1 (fun _ _ => k) 1 := by
    intro k hk Ω'
    refine ⟨zero_le_one, fun _ _ _ _ => hk, ?_⟩
    intro t _ s _ x _ y _
    simp only [sub_self, abs_zero, one_mul]
    positivity
  have hb := (h (1/2) 1 (Ioo 0 3) (Icc 1 2) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) (fun _ => 1)
    ⟨by norm_num, by norm_num⟩ one_pos isOpen_Ioo (Metric.isBounded_Ioo 0 3)
    (Icc_subset_Ioo (by norm_num) (by norm_num))
    (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨1, hc _ (by norm_num) _⟩)
    ⟨1, one_pos, fun _ _ _ _ => le_rfl⟩
    ⟨1, hc 1 (by norm_num) _⟩).1 (fun _ _ => 0) ⟨1, hc 0 (by norm_num) _⟩
  obtain ⟨M, hM0, -, hM⟩ := hb
  have key : ∀ x, op 1 (Icc 1 2) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1)
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) (fun _ => 1) (fun _ _ => 0) (1/2) x =
      Real.exp (-(1/2 * (Icc (1:ℝ) 2).indicator (fun _ => 1) x)) := by
    intro x
    simp [op, kernel]
    norm_num
  set r : ℝ := 1 / (4 * (M + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 4 := by
    rw [hr, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hMr : M * r < 1 / 4 := by
    rw [hr, mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hy : 1 - r ^ 2 ∈ Ioo (0:ℝ) 3 := ⟨by nlinarith, by nlinarith⟩
  have := hM (1/2) ⟨by norm_num, by norm_num⟩ (1/2) ⟨by norm_num, by norm_num⟩ 1
    ⟨by norm_num, by norm_num⟩ (1 - r ^ 2) hy
  rw [key, key] at this
  have hin : (1:ℝ) ∈ Icc (1:ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have hout : (1 - r ^ 2) ∉ Icc (1:ℝ) 2 := fun hh => by nlinarith [hh.1]
  rw [indicator_of_mem hin, indicator_of_notMem hout] at this
  have e1 : |(1:ℝ) - (1 - r ^ 2)| ^ (1 / 2 : ℝ) = r := by
    rw [show (1:ℝ) - (1 - r ^ 2) = r ^ 2 by ring, abs_of_nonneg (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hr0.le]
  have e2 : |(1 / 2 : ℝ) - 1 / 2| ^ (1 / 2 / 2 : ℝ) = 0 := by
    rw [sub_self, abs_zero, Real.zero_rpow (by norm_num)]
  rw [e1, e2, add_zero] at this
  have hexp : Real.exp (-(1 / 2 * 1)) < 3 / 4 := by
    have h1 := Real.add_one_le_exp (1 / 2 : ℝ)
    rw [show -(1 / 2 * (1:ℝ)) = -(1/2) by ring, Real.exp_neg]
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hpos : 0 < Real.exp (-(1 / 2 * 1)) := Real.exp_pos _
  simp only [mul_zero, neg_zero, Real.exp_zero] at this
  rw [abs_of_neg (by linarith)] at this
  linarith
