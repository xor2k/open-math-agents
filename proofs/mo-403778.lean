import OMAStatements.S_mo_403778
import Mathlib

namespace OMA.P_mo_403778

open OMA.S_mo_403778 Finset

/-- transport bound: a signed combination with total weight zero has norm at most the
positive mass times the diameter (here diameter at most one) -/
lemma transport (v : Vertices) (hv : ∀ i j, dist (v i) (v j) ≤ 1) (c : Fin 4 → ℝ)
    (hc : ∑ i, c i = 0) : ‖∑ i, c i • v i‖ ≤ ∑ i, max (c i) 0 := by
  set a : Fin 4 → ℝ := fun i => max (c i) 0
  set b : Fin 4 → ℝ := fun i => max (-c i) 0
  have ha : ∀ i, 0 ≤ a i := fun i => le_max_right _ _
  have hb : ∀ i, 0 ≤ b i := fun i => le_max_right _ _
  have hab : ∀ i, c i = a i - b i := by
    intro i
    simp only [a, b]
    rcases le_total 0 (c i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  set s := ∑ i, a i
  have hs : ∑ i, b i = s := by
    have : ∑ i, c i = ∑ i, a i - ∑ i, b i := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => hab i
    linarith
  have s0 : 0 ≤ s := sum_nonneg fun i _ => ha i
  rcases eq_or_lt_of_le s0 with h0 | hpos
  · have hz : ∀ i, c i = 0 := by
      intro i
      have h1 : a i = 0 := (sum_eq_zero_iff_of_nonneg fun i _ => ha i).1 h0.symm i (mem_univ _)
      have h2 : b i = 0 := (sum_eq_zero_iff_of_nonneg fun i _ => hb i).1 (hs.trans h0.symm) i
        (mem_univ _)
      rw [hab i, h1, h2, sub_zero]
    simp only [hz, zero_smul, sum_const_zero, norm_zero]
    exact s0
  · have key : s • ∑ i, c i • v i = ∑ i, ∑ j, (a i * b j) • (v i - v j) := by
      have e1 : ∑ i, c i • v i = ∑ i, a i • v i - ∑ j, b j • v j := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by rw [hab i, sub_smul]
      simp only [smul_sub, sum_sub_distrib, mul_smul, ← smul_sum, ← sum_smul, e1]
      congr 1
      rw [smul_sum]
      exact sum_congr rfl fun i _ => by rw [hs, smul_comm]
    have hn : s * ‖∑ i, c i • v i‖ ≤ s * s := by
      rw [← abs_of_nonneg s0, ← Real.norm_eq_abs, ← norm_smul, Real.norm_eq_abs, abs_of_nonneg s0,
        key]
      calc ‖∑ i, ∑ j, (a i * b j) • (v i - v j)‖ ≤ ∑ i, ∑ j, ‖(a i * b j) • (v i - v j)‖ :=
            (norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_sum_le _ _)
        _ ≤ ∑ i, ∑ j, a i * b j := by
            refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha i) (hb j)),
              ← dist_eq_norm]
            exact mul_le_of_le_one_right (mul_nonneg (ha i) (hb j)) (hv i j)
        _ = s * s := by rw [← sum_mul_sum, hs]
    exact le_of_mul_le_mul_left hn hpos

lemma maxsum (x0 x1 x2 x3 : ℝ) (a0 : x0 < 1/4) (a1 : x1 < 1/4) (a2 : x2 < 1/4) (a3 : x3 < 1/4)
    (b0 : -1/4 < x0) (b1 : -1/4 < x1) (b2 : -1/4 < x2) (b3 : -1/4 < x3)
    (p01 : x0 + x1 ≤ 1/6) (p02 : x0 + x2 ≤ 1/6) (p03 : x0 + x3 ≤ 1/6) (p12 : x1 + x2 ≤ 1/6)
    (p13 : x1 + x3 ≤ 1/6) (p23 : x2 + x3 ≤ 1/6) (hs : x0 + x1 + x2 + x3 = 0) :
    max x0 0 + max x1 0 + max x2 0 + max x3 0 < 1/4 := by
  simp only [max_def]
  split_ifs <;> linarith

lemma upper (v : Vertices) (hv : unitTetrahedron v) :
    dist (wireCenter v) (solidCenter v) < 1/4 := by
  obtain ⟨hinj, -, hd, -⟩ := hv
  have hp : ∀ i j, i ≠ j → 0 < dist (v i) (v j) := fun i j h => dist_pos.2 (hinj.ne h)
  have I0 : incident v 0 = dist (v 0) (v 1) + dist (v 0) (v 2) + dist (v 0) (v 3) := by
    simp only [incident, Fin.sum_univ_four, dist_self]
    ring
  have I1 : incident v 1 = dist (v 0) (v 1) + dist (v 1) (v 2) + dist (v 1) (v 3) := by
    simp only [incident, Fin.sum_univ_four, dist_self, dist_comm (v 1) (v 0)]
    ring
  have I2 : incident v 2 = dist (v 0) (v 2) + dist (v 1) (v 2) + dist (v 2) (v 3) := by
    simp only [incident, Fin.sum_univ_four, dist_self, dist_comm (v 2) (v 0), dist_comm (v 2) (v 1)]
    ring
  have I3 : incident v 3 = dist (v 0) (v 3) + dist (v 1) (v 3) + dist (v 2) (v 3) := by
    simp only [incident, Fin.sum_univ_four, dist_self, dist_comm (v 3) (v 0), dist_comm (v 3) (v 1), dist_comm (v 3) (v 2)]
    ring
  set T := ∑ i, incident v i with hTdef
  have hT : T = 2 * (dist (v 0) (v 1) + dist (v 0) (v 2) + dist (v 0) (v 3) + dist (v 1) (v 2) + dist (v 1) (v 3) + dist (v 2) (v 3)) := by
    rw [hTdef, Fin.sum_univ_four, I0, I1, I2, I3]; ring
  have T0 : 0 < T := by rw [hT]; linarith [hp 0 1 (by decide), hp 0 2 (by decide), hp 0 3 (by decide), hp 1 2 (by decide), hp 1 3 (by decide), hp 2 3 (by decide)]
  have t012 : dist (v 0) (v 1) ≤ dist (v 0) (v 2) + dist (v 1) (v 2) := by
    have := dist_triangle (v 0) (v 2) (v 1)
    rw [dist_comm (v 2) (v 1)] at this
    exact this
  have t013 : dist (v 0) (v 1) ≤ dist (v 0) (v 3) + dist (v 1) (v 3) := by
    have := dist_triangle (v 0) (v 3) (v 1)
    rw [dist_comm (v 3) (v 1)] at this
    exact this
  have t021 : dist (v 0) (v 2) ≤ dist (v 0) (v 1) + dist (v 1) (v 2) := by
    have := dist_triangle (v 0) (v 1) (v 2)
    exact this
  have t023 : dist (v 0) (v 2) ≤ dist (v 0) (v 3) + dist (v 2) (v 3) := by
    have := dist_triangle (v 0) (v 3) (v 2)
    rw [dist_comm (v 3) (v 2)] at this
    exact this
  have t031 : dist (v 0) (v 3) ≤ dist (v 0) (v 1) + dist (v 1) (v 3) := by
    have := dist_triangle (v 0) (v 1) (v 3)
    exact this
  have t032 : dist (v 0) (v 3) ≤ dist (v 0) (v 2) + dist (v 2) (v 3) := by
    have := dist_triangle (v 0) (v 2) (v 3)
    exact this
  have t120 : dist (v 1) (v 2) ≤ dist (v 0) (v 1) + dist (v 0) (v 2) := by
    have := dist_triangle (v 1) (v 0) (v 2)
    rw [dist_comm (v 1) (v 0)] at this
    exact this
  have t123 : dist (v 1) (v 2) ≤ dist (v 1) (v 3) + dist (v 2) (v 3) := by
    have := dist_triangle (v 1) (v 3) (v 2)
    rw [dist_comm (v 3) (v 2)] at this
    exact this
  have t130 : dist (v 1) (v 3) ≤ dist (v 0) (v 1) + dist (v 0) (v 3) := by
    have := dist_triangle (v 1) (v 0) (v 3)
    rw [dist_comm (v 1) (v 0)] at this
    exact this
  have t132 : dist (v 1) (v 3) ≤ dist (v 1) (v 2) + dist (v 2) (v 3) := by
    have := dist_triangle (v 1) (v 2) (v 3)
    exact this
  have t230 : dist (v 2) (v 3) ≤ dist (v 0) (v 2) + dist (v 0) (v 3) := by
    have := dist_triangle (v 2) (v 0) (v 3)
    rw [dist_comm (v 2) (v 0)] at this
    exact this
  have t231 : dist (v 2) (v 3) ≤ dist (v 1) (v 2) + dist (v 1) (v 3) := by
    have := dist_triangle (v 2) (v 1) (v 3)
    rw [dist_comm (v 2) (v 1)] at this
    exact this
  have key : wireCenter v - solidCenter v = ∑ i, (incident v i / T - 1/4) • v i := by
    simp only [wireCenter, solidCenter, smul_sum, ← sum_sub_distrib, sub_smul, smul_smul,
      div_eq_inv_mul]
    rfl
  rw [dist_eq_norm, key]
  refine (transport v hd _ ?_).trans_lt ?_
  · rw [sum_sub_distrib, ← sum_div, div_self T0.ne']
    norm_num
  rw [Fin.sum_univ_four]
  apply maxsum
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ T0, I0, hT]; linarith [hp 0 1 (by decide), hp 0 2 (by decide), hp 0 3 (by decide), hp 1 2 (by decide), hp 1 3 (by decide), hp 2 3 (by decide)]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ T0, I1, hT]; linarith [hp 0 1 (by decide), hp 0 2 (by decide), hp 0 3 (by decide), hp 1 2 (by decide), hp 1 3 (by decide), hp 2 3 (by decide)]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ T0, I2, hT]; linarith [hp 0 1 (by decide), hp 0 2 (by decide), hp 0 3 (by decide), hp 1 2 (by decide), hp 1 3 (by decide), hp 2 3 (by decide)]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ T0, I3, hT]; linarith [hp 0 1 (by decide), hp 0 2 (by decide), hp 0 3 (by decide), hp 1 2 (by decide), hp 1 3 (by decide), hp 2 3 (by decide)]
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ T0, I0, hT]; linarith [hp 0 1 (by decide), hp 0 2 (by decide), hp 0 3 (by decide), hp 1 2 (by decide), hp 1 3 (by decide), hp 2 3 (by decide)]
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ T0, I1, hT]; linarith [hp 0 1 (by decide), hp 0 2 (by decide), hp 0 3 (by decide), hp 1 2 (by decide), hp 1 3 (by decide), hp 2 3 (by decide)]
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ T0, I2, hT]; linarith [hp 0 1 (by decide), hp 0 2 (by decide), hp 0 3 (by decide), hp 1 2 (by decide), hp 1 3 (by decide), hp 2 3 (by decide)]
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ T0, I3, hT]; linarith [hp 0 1 (by decide), hp 0 2 (by decide), hp 0 3 (by decide), hp 1 2 (by decide), hp 1 3 (by decide), hp 2 3 (by decide)]
  · rw [show incident v 0 / T - 1/4 + (incident v 1 / T - 1/4) = (incident v 0 + incident v 1) / T - 1/2 by ring]
    rw [sub_le_iff_le_add, div_le_iff₀ T0, I0, I1, hT]; linarith [t012, t013, t021, t023, t031, t032, t120, t123, t130, t132, t230, t231]
  · rw [show incident v 0 / T - 1/4 + (incident v 2 / T - 1/4) = (incident v 0 + incident v 2) / T - 1/2 by ring]
    rw [sub_le_iff_le_add, div_le_iff₀ T0, I0, I2, hT]; linarith [t012, t013, t021, t023, t031, t032, t120, t123, t130, t132, t230, t231]
  · rw [show incident v 0 / T - 1/4 + (incident v 3 / T - 1/4) = (incident v 0 + incident v 3) / T - 1/2 by ring]
    rw [sub_le_iff_le_add, div_le_iff₀ T0, I0, I3, hT]; linarith [t012, t013, t021, t023, t031, t032, t120, t123, t130, t132, t230, t231]
  · rw [show incident v 1 / T - 1/4 + (incident v 2 / T - 1/4) = (incident v 1 + incident v 2) / T - 1/2 by ring]
    rw [sub_le_iff_le_add, div_le_iff₀ T0, I1, I2, hT]; linarith [t012, t013, t021, t023, t031, t032, t120, t123, t130, t132, t230, t231]
  · rw [show incident v 1 / T - 1/4 + (incident v 3 / T - 1/4) = (incident v 1 + incident v 3) / T - 1/2 by ring]
    rw [sub_le_iff_le_add, div_le_iff₀ T0, I1, I3, hT]; linarith [t012, t013, t021, t023, t031, t032, t120, t123, t130, t132, t230, t231]
  · rw [show incident v 2 / T - 1/4 + (incident v 3 / T - 1/4) = (incident v 2 + incident v 3) / T - 1/2 by ring]
    rw [sub_le_iff_le_add, div_le_iff₀ T0, I2, I3, hT]; linarith [t012, t013, t021, t023, t031, t032, t120, t123, t130, t132, t230, t231]
  · rw [show incident v 0 / T - 1/4 + (incident v 1 / T - 1/4) + (incident v 2 / T - 1/4) + (incident v 3 / T - 1/4) = (incident v 0 + incident v 1 + incident v 2 + incident v 3) / T - 1 by ring]
    rw [hTdef, Fin.sum_univ_four, div_self (by rw [← Fin.sum_univ_four]; exact T0.ne')]; ring

/-- one vertex at distance one from a tiny cluster of three -/
noncomputable def ex (δ : ℝ) : Vertices :=
  ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![δ, δ, 0], WithLp.toLp 2 ![δ, 0, δ],
    WithLp.toLp 2 ![1, 0, 0]]

lemma ex_dist (δ : ℝ) (i j : Fin 4) : dist (ex δ i) (ex δ j) =
    Real.sqrt ((ex δ i 0 - ex δ j 0) ^ 2 + (ex δ i 1 - ex δ j 1) ^ 2 + (ex δ i 2 - ex δ j 2) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

lemma ex_test (δ : ℝ) : dist (ex δ 0) (ex δ 3) = 1 := by
  rw [ex_dist]
  simp [ex]

lemma ex_good (ε : ℝ) (hε : 0 < ε) : ∃ v : Vertices, unitTetrahedron v ∧
    1/4 - ε < dist (wireCenter v) (solidCenter v) := by
  set δ := min (ε / 8) (1 / 10) with hδ
  have δ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have δ1 : δ ≤ 1/10 := min_le_right _ _
  have δ2 : δ ≤ ε / 8 := min_le_left _ _
  have hdiam : ∀ i j, dist (ex δ i) (ex δ j) ≤ 1 := by
    intro i j
    rw [ex_dist, Real.sqrt_le_one]
    fin_cases i <;> fin_cases j <;> simp [ex] <;> nlinarith
  refine ⟨ex δ, ⟨?_, ?_, hdiam, 0, 3, ex_test δ⟩, ?_⟩
  · intro i j h
    have h0 := congrArg (fun x : Point => x 0) h
    have h1 := congrArg (fun x : Point => x 1) h
    have h2 := congrArg (fun x : Point => x 2) h
    fin_cases i <;> fin_cases j <;> simp [ex] at h0 h1 h2 ⊢ <;> linarith
  · simp [nondegenerate, ex]
    positivity
  set v := ex δ with hv
  have small : ∀ i j : Fin 4, i ≠ 3 → j ≠ 3 → dist (v i) (v j) ≤ 2 * δ := by
    intro i j hi hj
    rw [hv, ex_dist, Real.sqrt_le_left (by positivity)]
    fin_cases i <;> fin_cases j <;> simp [ex] at hi hj ⊢ <;> nlinarith
  have big : ∀ i : Fin 4, i ≠ 3 → 1 - δ ≤ dist (v i) (v 3) := by
    intro i hi
    rw [hv, ex_dist, Real.le_sqrt (by linarith) (by positivity)]
    fin_cases i <;> simp [ex] at hi ⊢ <;>
      first | nlinarith | (rw [abs_le]; constructor <;> linarith)
  have I0 : incident v 0 = dist (v 0) (v 1) + dist (v 0) (v 2) + dist (v 0) (v 3) := by
    simp only [incident, Fin.sum_univ_four, dist_self]
    ring
  have I1 : incident v 1 = dist (v 0) (v 1) + dist (v 1) (v 2) + dist (v 1) (v 3) := by
    simp only [incident, Fin.sum_univ_four, dist_self, dist_comm (v 1) (v 0)]
    ring
  have I2 : incident v 2 = dist (v 0) (v 2) + dist (v 1) (v 2) + dist (v 2) (v 3) := by
    simp only [incident, Fin.sum_univ_four, dist_self, dist_comm (v 2) (v 0), dist_comm (v 2) (v 1)]
    ring
  have I3 : incident v 3 = dist (v 0) (v 3) + dist (v 1) (v 3) + dist (v 2) (v 3) := by
    simp only [incident, Fin.sum_univ_four, dist_self, dist_comm (v 3) (v 0), dist_comm (v 3) (v 1), dist_comm (v 3) (v 2)]
    ring
  set T := ∑ i, incident v i with hTdef
  have hT : T = 2 * (dist (v 0) (v 1) + dist (v 0) (v 2) + dist (v 0) (v 3) + dist (v 1) (v 2) + dist (v 1) (v 3) + dist (v 2) (v 3)) := by
    rw [hTdef, Fin.sum_univ_four, I0, I1, I2, I3]; ring
  have d03 : dist (v 0) (v 3) = 1 := ex_test δ
  have s01 := small 0 1 (by decide) (by decide)
  have s02 := small 0 2 (by decide) (by decide)
  have s12 := small 1 2 (by decide) (by decide)
  have b13 := big 1 (by decide)
  have b23 := big 2 (by decide)
  have u13 := hdiam 1 3
  have u23 := hdiam 2 3
  have n01 := dist_nonneg (x := v 0) (y := v 1)
  have n02 := dist_nonneg (x := v 0) (y := v 2)
  have n12 := dist_nonneg (x := v 1) (y := v 2)
  have T0 : 0 < T := by rw [hT]; linarith
  have hw : (wireCenter v) 0 = (incident v 1 * δ + incident v 2 * δ + incident v 3) / T := by
    simp [wireCenter, Fin.sum_univ_four, hv, ex, T, div_eq_inv_mul]
    ring
  have hs : (solidCenter v) 0 = (1 + 2 * δ) / 4 := by
    simp [solidCenter, Fin.sum_univ_four, hv, ex]
    ring
  have key : 1/2 - 3 * δ ≤ (wireCenter v) 0 := by
    rw [hw, le_div_iff₀ T0, I1, I2, I3, hT]
    nlinarith
  have hc : 1/4 - ε < (wireCenter v - solidCenter v) 0 := by
    rw [PiLp.sub_apply, hs]
    linarith
  rw [dist_eq_norm]
  refine hc.trans_le ((le_abs_self _).trans ?_)
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ 0

end OMA.P_mo_403778

theorem OMA.solution : type_of% @OMA.S_mo_403778.main :=
  ⟨OMA.P_mo_403778.upper, OMA.P_mo_403778.ex_good⟩
