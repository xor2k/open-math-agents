import OMAStatements.S_mo_410198
import Mathlib

namespace OMA.P410198

noncomputable def f (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0 * x 1, (x 0 - x 1) * x 2]

lemma f0 (x : EuclideanSpace ℝ (Fin 3)) : f x 0 = x 0 * x 1 := by simp [f]
lemma f1 (x : EuclideanSpace ℝ (Fin 3)) : f x 1 = (x 0 - x 1) * x 2 := by simp [f]

lemma f_affine (j : Fin 3) (u v : EuclideanSpace ℝ (Fin 3))
    (h : ∀ i : Fin 3, i ≠ j → u i = v i) (t : ℝ) :
    f ((1 - t) • u + t • v) = (1 - t) • f u + t • f v := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, f0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases j
    · have h1 := h 1 (by decide)
      rw [h1]; simp; ring
    · have h1 := h 0 (by decide)
      rw [h1]; simp; ring
    · have h1 := h 0 (by decide)
      have h2 := h 1 (by decide)
      rw [h1, h2]; simp; ring
  · simp only [Fin.mk_one, f1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases j
    · have h1 := h 1 (by decide)
      have h2 := h 2 (by decide)
      rw [h1, h2]; simp; ring
    · have h1 := h 0 (by decide)
      have h2 := h 2 (by decide)
      rw [h1, h2]; simp; ring
    · have h1 := h 0 (by decide)
      have h2 := h 1 (by decide)
      rw [h1, h2]; simp; ring

lemma f_surj (u v : ℝ) : ∃ x : EuclideanSpace ℝ (Fin 3), f x = !₂[u, v] := by
  set d : ℝ := |u| + 1 with hd
  have hdpos : 0 < d := by positivity
  have hD : 0 ≤ d ^ 2 + 4 * u := by
    rcases le_or_gt 0 u with hu | hu
    · rw [hd, abs_of_nonneg hu]; nlinarith
    · rw [hd, abs_of_neg hu]; nlinarith [sq_nonneg (u + 1)]
  set r := Real.sqrt (d ^ 2 + 4 * u) with hr
  have hr2 : r ^ 2 = d ^ 2 + 4 * u := Real.sq_sqrt hD
  refine ⟨!₂[(d + r) / 2, (-d + r) / 2, v / d], ?_⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, f0]
    simp
    nlinarith [hr2]
  · simp only [Fin.mk_one, f1]
    simp
    field_simp
    ring

lemma f_ball_zero : ∀ y ∈ f '' Metric.ball (!₂[(0 : ℝ), 0, 1] : EuclideanSpace ℝ (Fin 3)) (1 / 2),
    y 1 = 0 → 0 ≤ y 0 := by
  rintro y ⟨x, hx, rfl⟩ hy
  rw [f0]
  rw [f1] at hy
  rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq] at hx
  have h2 : |x 2 - 1| < 1 / 2 := by
    have : (x 2 - 1) ^ 2 < (1 / 2) ^ 2 := by
      have h3 : Real.sqrt (∑ i, ‖(x - !₂[(0 : ℝ), 0, 1]) i‖ ^ 2) < 1 / 2 := hx
      rw [Real.sqrt_lt' (by norm_num)] at h3
      simp [Fin.sum_univ_three] at h3
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact abs_lt_of_sq_lt_sq this (by norm_num)
  have hx2 : x 2 ≠ 0 := by
    intro h; rw [h] at h2; norm_num [abs_of_neg] at h2
  have : x 0 = x 1 := by
    rcases mul_eq_zero.1 hy with h | h
    · linarith
    · exact absurd h hx2
  rw [this]; exact mul_self_nonneg _

end OMA.P410198

theorem OMA.solution : type_of% @OMA.S_mo_410198.main := by
  refine ⟨2, 3, by norm_num, OMA.P410198.f, OMA.P410198.f_affine, !₂[(0 : ℝ), 0, 1], ?_, 1 / 2, by norm_num, ?_⟩
  · have : Set.range OMA.P410198.f = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      obtain ⟨x, hx⟩ := OMA.P410198.f_surj (y 0) (y 1)
      refine ⟨x, ?_⟩
      rw [hx]
      ext i; fin_cases i <;> simp
    rw [this]; simp
  · rintro ⟨ε, hε, hsub⟩
    have hmem : (!₂[-(ε / 2), 0] : EuclideanSpace ℝ (Fin 2)) ∈
        Metric.ball (OMA.P410198.f !₂[(0 : ℝ), 0, 1]) ε := by
      have h0 : OMA.P410198.f !₂[(0 : ℝ), 0, 1] = 0 := by
        ext i; fin_cases i <;> simp [OMA.P410198.f]
      rw [h0, Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two]
      rw [Real.sqrt_sq (by linarith)]
      linarith
    have := OMA.P410198.f_ball_zero _ (hsub hmem) (by simp)
    simp at this
    linarith
