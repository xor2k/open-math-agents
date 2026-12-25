import OMAStatements.S_mo_282460
import Mathlib

namespace OMA.P_mo_282460

open OMA.S_mo_282460

private lemma chebU_eq (n : ℕ) (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    chebU n (2 * Real.cos θ) = Real.sin ((n + 1 : ℕ) * θ) / Real.sin θ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [chebU, div_self hsin]
    | 1 =>
      simp only [chebU, Nat.reduceAdd, Nat.cast_ofNat]
      rw [show (2 : ℝ) * θ = θ + θ by ring, Real.sin_add]
      field_simp [hsin]; ring
    | k + 2 =>
      simp only [chebU]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      field_simp [hsin]
      have h1 : Real.sin (((k + 2 + 1 : ℕ) : ℝ) * θ) =
          Real.sin (((k + 1 + 1 : ℕ) : ℝ) * θ) * Real.cos θ +
          Real.cos (((k + 1 + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
        rw [show ((k + 2 + 1 : ℕ) : ℝ) * θ = ((k + 1 + 1 : ℕ) : ℝ) * θ + θ by push_cast; ring,
          Real.sin_add]
      have h2 : Real.sin (((k + 1 : ℕ) : ℝ) * θ) =
          Real.sin (((k + 1 + 1 : ℕ) : ℝ) * θ) * Real.cos θ -
          Real.cos (((k + 1 + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
        rw [show ((k + 1 : ℕ) : ℝ) * θ = ((k + 1 + 1 : ℕ) : ℝ) * θ - θ by push_cast; ring,
          Real.sin_sub]
      rw [mul_comm θ, mul_comm θ]
      rw [show ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 by push_cast; ring] at h1 h2 ⊢
      rw [show ((k + 2 + 1 : ℕ) : ℝ) = (k : ℝ) + 3 by push_cast; ring] at h1 ⊢
      rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring] at h2 ⊢
      linear_combination -(h1 + h2)

private lemma cos_pi_pos (q : ℕ) (hq : 3 ≤ q) :
    0 < Real.cos (Real.pi / q) := by
  apply Real.cos_pos_of_mem_Ioo
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  constructor
  · linarith [Real.pi_pos, div_pos Real.pi_pos hq_pos]
  · have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
    have : Real.pi / q ≤ Real.pi / 3 := by gcongr
    linarith [Real.pi_pos]

private lemma sin_pi_pos (q : ℕ) (hq : 3 ≤ q) :
    0 < Real.sin (Real.pi / q) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos Real.pi_pos (by exact_mod_cast (by omega : 0 < q))
  · have hq3 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
    exact div_lt_self Real.pi_pos hq3

private lemma jIndex_strict_mono (q₁ q₂ : ℕ) (hq1 : 3 ≤ q₁) (h12 : q₁ < q₂) :
    jIndex q₁ < jIndex q₂ ∧ jIndex q₂ < 4 := by
  have h1_pos : (0 : ℝ) < q₁ := by exact_mod_cast (by omega : 0 < q₁)
  have h2_pos : (0 : ℝ) < q₂ := by exact_mod_cast (by omega : 0 < q₂)
  have h12_r : (q₁ : ℝ) < q₂ := by exact_mod_cast h12
  have hdiv : Real.pi / q₂ < Real.pi / q₁ := div_lt_div_of_pos_left Real.pi_pos h1_pos h12_r
  have hc1_pos : 0 < Real.cos (Real.pi / q₁) := cos_pi_pos q₁ hq1
  have hc2_pos : 0 < Real.cos (Real.pi / q₂) := cos_pi_pos q₂ (by omega)
  have hlt_cos : Real.cos (Real.pi / q₁) < Real.cos (Real.pi / q₂) :=
    Real.strictAntiOn_cos
      ⟨le_of_lt (div_pos Real.pi_pos h2_pos), by
        have h : (2 : ℝ) ≤ q₂ := by exact_mod_cast (by omega : 2 ≤ q₂)
        exact le_trans (div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num : (0 : ℝ) < 2) h)
          (by linarith [Real.pi_pos])⟩
      ⟨le_of_lt (div_pos Real.pi_pos h1_pos), by
        have h : (2 : ℝ) ≤ q₁ := by exact_mod_cast (by omega : 2 ≤ q₁)
        exact le_trans (div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num : (0 : ℝ) < 2) h)
          (by linarith [Real.pi_pos])⟩
      hdiv
  have hcos_lt_one : Real.cos (Real.pi / q₂) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos
      ⟨le_refl 0, le_of_lt Real.pi_pos⟩
      ⟨le_of_lt (div_pos Real.pi_pos h2_pos), by
        have h : (2 : ℝ) ≤ q₂ := by exact_mod_cast (by omega : 2 ≤ q₂)
        exact le_trans (div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) h)
          (by linarith [Real.pi_pos])⟩
      (div_pos Real.pi_pos h2_pos)
  constructor <;> (unfold jIndex; nlinarith)

private lemma wenzl_eq_chebU (n : ℕ) (t : ℝ) (ht : t ≠ 0) :
    wenzl n (t ^ 2)⁻¹ = chebU n t / t ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [wenzl, chebU]
    | 1 => simp [wenzl, chebU, div_self ht]
    | k + 2 =>
      simp only [wenzl, chebU]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      field_simp [ht]
      ring

end OMA.P_mo_282460

open OMA.P_mo_282460 OMA.S_mo_282460 in
theorem OMA.solution : type_of% @OMA.S_mo_282460.main := by
  have hj3 : jIndex 3 = 1 := by
    unfold jIndex; simp only [Nat.cast_ofNat, Real.cos_pi_div_three]; norm_num
  have hj4 : jIndex 4 = 2 := by
    unfold jIndex; simp only [Nat.cast_ofNat, Real.cos_pi_div_four]
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hj5 : jIndex 5 = (3 + Real.sqrt 5) / 2 := by
    unfold jIndex; simp only [Nat.cast_ofNat]
    have hc : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := by
      have hsin : Real.sin (Real.pi / 5) ≠ 0 := ne_of_gt (sin_pi_pos 5 (by norm_num))
      have hU4 : chebU 4 (2 * Real.cos (Real.pi / 5)) = 0 := by
        rw [chebU_eq 4 _ hsin]; simp [show (5 : ℝ) * (Real.pi / 5) = Real.pi by ring]
      set t := 2 * Real.cos (Real.pi / 5)
      have hpoly : t ^ 4 - 3 * t ^ 2 + 1 = 0 := by
        dsimp only [chebU] at hU4; linear_combination hU4
      have hgt1 : 1 < t := by
        dsimp only [t]
        have hlt := (jIndex_strict_mono 3 5 (by norm_num) (by norm_num)).1
        rw [hj3] at hlt; unfold jIndex at hlt
        nlinarith [cos_pi_pos 5 (by norm_num)]
      have hfac : (t ^ 2 - t - 1) * (t ^ 2 + t - 1) = 0 := by linear_combination hpoly
      have hq : t ^ 2 - t - 1 = 0 := by
        exact (mul_eq_zero.mp hfac).resolve_right (by nlinarith)
      have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hroots : (2 * t - 1 - Real.sqrt 5) * (2 * t - 1 + Real.sqrt 5) = 0 := by
        linear_combination 4 * hq - hs5
      have ht_eq : 2 * t - 1 - Real.sqrt 5 = 0 :=
        (mul_eq_zero.mp hroots).resolve_right (by linarith [Real.sqrt_nonneg 5])
      dsimp only [t] at ht_eq; linarith
    rw [hc]
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 4 : ℝ) * hs5
  have hj6 : jIndex 6 = 3 := by
    unfold jIndex; simp only [Nat.cast_ofNat, Real.cos_pi_div_six]
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨⟨hj3, hj4, hj5, hj6⟩, jIndex_strict_mono, ?_, ?_, chebU_eq, ?_, ?_⟩
  · have hdiv : Filter.Tendsto (fun q : ℕ => Real.pi / (q : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hcos : Filter.Tendsto (fun q : ℕ => Real.cos (Real.pi / (q : ℝ))) Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun q : ℕ => Real.cos (Real.pi / (q : ℝ))) Filter.atTop (nhds (Real.cos 0)) :=
        (Real.continuous_cos.tendsto 0).comp hdiv
      rwa [Real.cos_zero] at h1
    have h := (hcos.pow 2).const_mul 4
    change Filter.Tendsto (fun q : ℕ => 4 * Real.cos (Real.pi / (q : ℝ)) ^ 2) Filter.atTop (nhds 4)
    simpa using h
  · intro q hq
    constructor
    · rintro ⟨m, hm⟩
      by_cases h6 : q ≤ 6
      · interval_cases q
        · left; rfl
        · right; left; rfl
        · exfalso; rw [hj5] at hm
          have hs5_lo : (2 : ℝ) < Real.sqrt 5 := by
            nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
          have hs5_hi : Real.sqrt 5 < 3 := by
            nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
          have hlo : (2 : ℝ) < (m : ℝ) := by linarith
          have hhi : (m : ℝ) < 3 := by linarith
          have : (2 : ℤ) < m ∧ m < 3 := ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
          omega
        · right; right; rfl
      · exfalso
        have hlt1 := (jIndex_strict_mono 6 q (by norm_num) (by omega)).1
        have hlt2 := (jIndex_strict_mono 6 q (by norm_num) (by omega)).2
        rw [hj6, hm] at hlt1; rw [hm] at hlt2
        have hlo : (3 : ℝ) < (m : ℝ) := by linarith
        have hhi : (m : ℝ) < 4 := by linarith
        have : (3 : ℤ) < m ∧ m < 4 := ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
        omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, by rw [hj3]; norm_num⟩
      · exact ⟨2, by rw [hj4]; norm_num⟩
      · exact ⟨3, by rw [hj6]; norm_num⟩
  · intro q hq
    have hsin : Real.sin (Real.pi / q) ≠ 0 := ne_of_gt (sin_pi_pos q hq)
    rw [chebU_eq (q - 1) _ hsin]
    have hsub : ((q - 1 + 1 : ℕ) : ℝ) * (Real.pi / q) = Real.pi := by
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]; field_simp [hq_ne]
    rw [hsub, Real.sin_pi, zero_div]
  · intro q hq
    have hc_pos : 0 < Real.cos (Real.pi / q) := cos_pi_pos q hq
    have hs_pos : 0 < Real.sin (Real.pi / q) := sin_pi_pos q hq
    have hform : ∀ n : ℕ, wenzl n (jIndex q)⁻¹ =
        Real.sin ((n + 1 : ℕ) * (Real.pi / q)) / ((2 * Real.cos (Real.pi / q)) ^ n * Real.sin (Real.pi / q)) := by
      intro n
      have ht_eq : (2 * Real.cos (Real.pi / q)) ^ 2 = jIndex q := by unfold jIndex; ring
      rw [← ht_eq, wenzl_eq_chebU n _ (by linarith), chebU_eq n _ (ne_of_gt hs_pos), div_div,
        mul_comm (Real.sin (Real.pi / q))]
    refine ⟨hform, ?_, ?_⟩
    · intro n hn
      rw [hform n]
      apply div_pos
      · apply Real.sin_pos_of_pos_of_lt_pi
        · positivity
        · have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
          have hlt : ((n + 1 : ℕ) : ℝ) < q := by exact_mod_cast (by omega : n + 1 < q)
          calc ((n + 1 : ℕ) : ℝ) * (Real.pi / q) = ((n + 1 : ℕ) : ℝ) / q * Real.pi := by ring
            _ < 1 * Real.pi := by
              apply mul_lt_mul_of_pos_right _ Real.pi_pos
              rwa [div_lt_one hq_pos]
            _ = Real.pi := one_mul _
      · positivity
    · rw [hform (q - 1)]
      have hsub : ((q - 1 + 1 : ℕ) : ℝ) * (Real.pi / q) = Real.pi := by
        have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]; field_simp [hq_ne]
      rw [hsub, Real.sin_pi, zero_div]
