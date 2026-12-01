import OMAStatements.S_mo_369865

/-!
# Logarithmic savings in a weighted summatory convolution

Proof by discrete Abel summation splitting the sum at `⌊√x⌋₊`.
On `1 ≤ d ≤ √x`, `log(2x/d) ≥ (1/2) log(2x)` gives a factor `2^c`, while Abel summation
against `∑_{d ≤ n} ‖a d‖ ≤ A √n` bounds `∑ ‖a d‖ / d ≤ 2A`.
On `√x < d ≤ x`, `log(2x/d) ≥ log 2` and Abel summation gives a tail `2A / x^(1/4)`,
absorbing `(log(2x))^c` by an elementary power bound `log(2x) ≤ 8c x^(1/(4c))`.
-/

namespace MO369865

open Finset
open OMA.S_mo_369865

lemma inv_sqrt_mul_succ_le (d : ℕ) (hd : 1 ≤ d) :
    1 / (Real.sqrt d * ((d : ℝ) + 1)) ≤
      2 * (1 / Real.sqrt d - 1 / Real.sqrt ((d + 1 : ℕ) : ℝ)) := by
  set a : ℝ := Real.sqrt d
  set b : ℝ := Real.sqrt ((d + 1 : ℕ) : ℝ)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hd_pos
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = d := Real.sq_sqrt hd_pos.le
  have hb2 : b ^ 2 = (d : ℝ) + 1 := by
    dsimp only [b]
    push_cast
    exact Real.sq_sqrt (by positivity)
  have h2ab : 2 * (a * b) ≤ 2 * (d : ℝ) + 1 := by
    have hsq : (2 * (a * b)) ^ 2 ≤ (2 * (d : ℝ) + 1) ^ 2 := by
      have : (2 * (a * b)) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
      rw [this, ha2, hb2]
      nlinarith
    have hpos : 0 < 2 * (a * b) + (2 * (d : ℝ) + 1) := by positivity
    nlinarith
  have hdiff : 1 ≤ 2 * b * (b - a) := by
    nlinarith
  rw [show ((d : ℝ) + 1) = b ^ 2 from hb2.symm]
  rw [div_le_iff₀ (by positivity)]
  have hgoal : 1 ≤ 2 * (1 / a - 1 / b) * (a * b ^ 2) := by
    have h_eq : 2 * (1 / a - 1 / b) * (a * b ^ 2) = 2 * b * (b - a) := by
      field_simp
    rw [h_eq]
    exact hdiff
  linarith

lemma sum_inv_sqrt_telescope (L : ℕ) :
    ∀ k : ℕ, ∑ d ∈ Ico L (L + k),
        (1 / Real.sqrt d - 1 / Real.sqrt ((d + 1 : ℕ) : ℝ)) =
      1 / Real.sqrt L - 1 / Real.sqrt ((L + k : ℕ) : ℝ)
  | 0 => by simp
  | k + 1 => by
    rw [show L + (k + 1) = L + k + 1 from by omega]
    rw [Finset.sum_Ico_succ_top (by omega)]
    rw [sum_inv_sqrt_telescope L k]
    ring

lemma abel_identity (u : ℕ → ℝ) (L : ℕ) (hL : 1 ≤ L) :
    let S : ℕ → ℝ := fun n => ∑ d ∈ Icc 1 n, u d
    ∀ k : ℕ, ∑ d ∈ Icc L (L + k), u d / (d : ℝ) =
      S (L + k) / ((L + k : ℕ) : ℝ) - S (L - 1) / (L : ℝ) +
        ∑ d ∈ Ico L (L + k), S d * (1 / (d : ℝ) - 1 / ((d : ℝ) + 1)) := by
  intro S k
  induction k with
  | zero =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self,
      Finset.sum_empty, add_zero]
    have hIcc : Icc 1 L = insert L (Icc 1 (L - 1)) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : L ∉ Icc 1 (L - 1) := by
      simp only [Finset.mem_Icc]
      omega
    have hS : S L = u L + S (L - 1) := by
      dsimp only [S]
      rw [hIcc, Finset.sum_insert hnot]
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hS]
    field_simp
    ring
  | succ k ih =>
    rw [show L + (k + 1) = L + k + 1 from by omega]
    have hIcc_top : Icc L (L + k + 1) = insert (L + k + 1) (Icc L (L + k)) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_top : L + k + 1 ∉ Icc L (L + k) := by
      simp only [Finset.mem_Icc]
      omega
    have hIcc_S : Icc 1 (L + k + 1) = insert (L + k + 1) (Icc 1 (L + k)) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_S : L + k + 1 ∉ Icc 1 (L + k) := by
      simp only [Finset.mem_Icc]
      omega
    have hS_step : u (L + k + 1) = S (L + k + 1) - S (L + k) := by
      dsimp only [S]
      rw [hIcc_S, Finset.sum_insert hnot_S]
      ring
    rw [hIcc_top, Finset.sum_insert hnot_top, ih, Finset.sum_Ico_succ_top (by omega), hS_step]
    push_cast
    ring

lemma abel_sqrt_bound (u : ℕ → ℝ) (A : ℝ) (hu : ∀ d, 0 ≤ u d) (hA : 0 ≤ A)
    (hS : ∀ n : ℕ, ∑ d ∈ Icc 1 n, u d ≤ A * Real.sqrt n) (L R : ℕ) (hL : 1 ≤ L) :
    ∑ d ∈ Icc L R, u d / (d : ℝ) ≤ 2 * A / Real.sqrt L := by
  by_cases hLR : R < L
  · have h_empty : Icc L R = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h_empty, Finset.sum_empty]
    positivity
  · have hle : L ≤ R := Nat.le_of_not_lt hLR
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    set S : ℕ → ℝ := fun n => ∑ d ∈ Icc 1 n, u d
    rw [abel_identity u L hL k]
    have hS_nonneg : ∀ n, 0 ≤ S n := fun n => Finset.sum_nonneg fun d _ => hu d
    have h_drop : 0 ≤ S (L - 1) / (L : ℝ) := by
      have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      exact div_nonneg (hS_nonneg (L - 1)) this
    have hR_pos : (0 : ℝ) < ((L + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hR_sqrt_pos : 0 < Real.sqrt ((L + k : ℕ) : ℝ) := Real.sqrt_pos.mpr hR_pos
    have h_head : S (L + k) / ((L + k : ℕ) : ℝ) ≤ A / Real.sqrt ((L + k : ℕ) : ℝ) := by
      have h1 : S (L + k) ≤ A * Real.sqrt ((L + k : ℕ) : ℝ) := hS (L + k)
      have h2 : S (L + k) / ((L + k : ℕ) : ℝ) ≤
          (A * Real.sqrt ((L + k : ℕ) : ℝ)) / ((L + k : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right h1 hR_pos.le
      have h3 : (A * Real.sqrt ((L + k : ℕ) : ℝ)) / ((L + k : ℕ) : ℝ) =
          A / Real.sqrt ((L + k : ℕ) : ℝ) := by
        have hsq : Real.sqrt ((L + k : ℕ) : ℝ) ^ 2 = ((L + k : ℕ) : ℝ) := Real.sq_sqrt hR_pos.le
        field_simp
        rw [hsq]
      exact h2.trans_eq h3
    have h_sum_le :
        ∑ d ∈ Ico L (L + k), S d * (1 / (d : ℝ) - 1 / ((d : ℝ) + 1)) ≤
        ∑ d ∈ Ico L (L + k),
          (2 * A) * (1 / Real.sqrt d - 1 / Real.sqrt ((d + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd1 : 1 ≤ d := by
        rw [Finset.mem_Ico] at hd
        omega
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
      have h_sub : 1 / (d : ℝ) - 1 / ((d : ℝ) + 1) = 1 / ((d : ℝ) * ((d : ℝ) + 1)) := by
        field_simp
        ring
      have h_sub_nonneg : 0 ≤ 1 / (d : ℝ) - 1 / ((d : ℝ) + 1) := by
        rw [h_sub]
        positivity
      have hSd : S d ≤ A * Real.sqrt d := hS d
      have h_step1 : S d * (1 / (d : ℝ) - 1 / ((d : ℝ) + 1)) ≤
          (A * Real.sqrt d) * (1 / ((d : ℝ) * ((d : ℝ) + 1))) := by
        rw [← h_sub]
        exact mul_le_mul_of_nonneg_right hSd h_sub_nonneg
      have h_eq : (A * Real.sqrt d) * (1 / ((d : ℝ) * ((d : ℝ) + 1))) =
          A * (1 / (Real.sqrt d * ((d : ℝ) + 1))) := by
        have hsq : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
        have hsqrt_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
        field_simp
        rw [hsq]
      rw [h_eq] at h_step1
      have h_step2 : A * (1 / (Real.sqrt d * ((d : ℝ) + 1))) ≤
          A * (2 * (1 / Real.sqrt d - 1 / Real.sqrt ((d + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (inv_sqrt_mul_succ_le d hd1) hA
      linarith
    have h_tel :
        ∑ d ∈ Ico L (L + k), (2 * A) * (1 / Real.sqrt d - 1 / Real.sqrt ((d + 1 : ℕ) : ℝ)) =
        2 * A / Real.sqrt L - 2 * (A / Real.sqrt ((L + k : ℕ) : ℝ)) := by
      rw [← Finset.mul_sum, sum_inv_sqrt_telescope L k]
      ring
    have hA_R_nonneg : 0 ≤ A / Real.sqrt ((L + k : ℕ) : ℝ) := by positivity
    dsimp only [S] at h_drop h_head h_sum_le ⊢
    linarith

lemma head_log_bound {c x : ℝ} (hc : 1 < c) (hx : 2 ≤ x) {d : ℕ}
    (hd1 : 1 ≤ d) (hdm : (d : ℝ) ≤ Real.sqrt x) :
    1 / Real.rpow (Real.log (2 * (x / d))) c ≤
      Real.rpow 2 c / Real.rpow (Real.log (2 * x)) c := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hx_pos : 0 < x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have h_le_sqrt : Real.sqrt (2 * x) ≤ 2 * (x / d) := by
    have h1 : x / Real.sqrt x ≤ x / d := div_le_div_of_nonneg_left hx_pos.le hd_pos hdm
    have h2 : x / Real.sqrt x = Real.sqrt x := by
      have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
      field_simp
      rw [hsq]
    have h3 : Real.sqrt (2 * x) ≤ 2 * Real.sqrt x := by
      rw [show (2 : ℝ) * Real.sqrt x = Real.sqrt (4 * x) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have h_log_2x_pos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have h_log_sqrt : Real.log (Real.sqrt (2 * x)) = Real.log (2 * x) / 2 := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]
    ring
  have h_log_le : Real.log (2 * x) / 2 ≤ Real.log (2 * (x / d)) := by
    rw [← h_log_sqrt]
    exact Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) h_le_sqrt
  have h_half_pos : 0 < Real.log (2 * x) / 2 := by linarith
  have hc_pos : 0 < c := by linarith
  have h_rpow_le : (Real.log (2 * x) / 2) ^ c ≤ (Real.log (2 * (x / d))) ^ c :=
    Real.rpow_le_rpow h_half_pos.le h_log_le hc_pos.le
  have h_rpow_div : (Real.log (2 * x) / 2) ^ c =
      (Real.log (2 * x)) ^ c / (2 : ℝ) ^ c := by
    rw [Real.div_rpow h_log_2x_pos.le (by norm_num)]
  rw [h_rpow_div] at h_rpow_le
  have h2c_pos : 0 < (2 : ℝ) ^ c := Real.rpow_pos_of_pos (by norm_num) c
  have hlogc_pos : 0 < (Real.log (2 * x)) ^ c := Real.rpow_pos_of_pos h_log_2x_pos c
  have hdiv_pos : 0 < (Real.log (2 * x)) ^ c / (2 : ℝ) ^ c := div_pos hlogc_pos h2c_pos
  have hrhs_pos : 0 < (Real.log (2 * (x / d))) ^ c := lt_of_lt_of_le hdiv_pos h_rpow_le
  change 1 / (Real.log (2 * (x / d))) ^ c ≤ (2 : ℝ) ^ c / (Real.log (2 * x)) ^ c
  rw [div_le_div_iff₀ hrhs_pos hlogc_pos]
  calc 1 * (Real.log (2 * x)) ^ c
      = ((Real.log (2 * x)) ^ c / (2 : ℝ) ^ c) * (2 : ℝ) ^ c := by field_simp
    _ ≤ (Real.log (2 * (x / d))) ^ c * (2 : ℝ) ^ c :=
      mul_le_mul_of_nonneg_right h_rpow_le h2c_pos.le
    _ = (2 : ℝ) ^ c * (Real.log (2 * (x / d))) ^ c := by ring

lemma tail_log_bound {c x : ℝ} (hc : 1 < c) {d : ℕ} (hd1 : 1 ≤ d) (hdx : (d : ℝ) ≤ x) :
    1 / Real.rpow (Real.log (2 * (x / d))) c ≤ 1 / Real.rpow (Real.log 2) c := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have h1 : 1 ≤ x / d := (one_le_div hd_pos).mpr hdx
  have h2 : (2 : ℝ) ≤ 2 * (x / d) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log 2 ≤ Real.log (2 * (x / d)) := Real.log_le_log (by norm_num) h2
  have hrpow_le : Real.rpow (Real.log 2) c ≤ Real.rpow (Real.log (2 * (x / d))) c :=
    Real.rpow_le_rpow hlog2_pos.le hlog_le (by linarith)
  have h1' : 0 < Real.rpow (Real.log 2) c := Real.rpow_pos_of_pos hlog2_pos c
  exact one_div_le_one_div_of_le h1' hrpow_le

lemma log_rpow_le_fourth_root {c x : ℝ} (hc : 1 < c) (hx : 2 ≤ x) :
    Real.rpow (Real.log (2 * x)) c ≤ Real.rpow (8 * c) c * Real.sqrt (Real.sqrt x) := by
  have hx_pos : 0 < x := by linarith
  have h2x_le : 2 * x ≤ x ^ 2 := by nlinarith
  have hlog_2x : Real.log (2 * x) ≤ 2 * Real.log x := by
    calc Real.log (2 * x) ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) h2x_le
      _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
  set α : ℝ := 1 / (4 * c)
  have hα_pos : 0 < α := by positivity
  have hxα_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx_pos α
  have hlog_xα : α * Real.log x ≤ x ^ α := by
    have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos hxα_pos
    rw [Real.log_rpow hx_pos] at h1
    linarith
  have hlog_le : Real.log (2 * x) ≤ (8 * c) * x ^ α := by
    have h_eq : (8 * c) * (α * Real.log x) = 2 * Real.log x := by
      dsimp only [α]
      field_simp
      ring
    have h8c : 0 ≤ 8 * c := by positivity
    calc Real.log (2 * x) ≤ 2 * Real.log x := hlog_2x
      _ = (8 * c) * (α * Real.log x) := h_eq.symm
      _ ≤ (8 * c) * x ^ α := mul_le_mul_of_nonneg_left hlog_xα h8c
  have hlog_2x_nonneg : 0 ≤ Real.log (2 * x) := (Real.log_pos (by linarith)).le
  have hc_nonneg : 0 ≤ c := by linarith
  have hpow_le : (Real.log (2 * x)) ^ c ≤ ((8 * c) * x ^ α) ^ c :=
    Real.rpow_le_rpow hlog_2x_nonneg hlog_le hc_nonneg
  have hrhs : ((8 * c) * x ^ α) ^ c =
      (8 * c) ^ c * Real.sqrt (Real.sqrt x) := by
    rw [Real.mul_rpow (by positivity) hxα_pos.le, ← Real.rpow_mul hx_pos.le]
    have hαc : α * c = (1 / 4 : ℝ) := by
      dsimp only [α]
      field_simp
    rw [hαc]
    have hsqrt4 : Real.sqrt (Real.sqrt x) = x ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]
      norm_num
    rw [hsqrt4]
  exact hpow_le.trans_eq hrhs

end MO369865

theorem OMA.solution : type_of% @OMA.S_mo_369865.main := by
  intro c hc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2c_pos : 0 < Real.rpow 2 c := Real.rpow_pos_of_pos (by norm_num) c
  have h8cc_pos : 0 < Real.rpow (8 * c) c := Real.rpow_pos_of_pos (by positivity) c
  have hlog2c_pos : 0 < Real.rpow (Real.log 2) c := Real.rpow_pos_of_pos hlog2_pos c
  refine ⟨2 * Real.rpow 2 c + 2 * Real.rpow (8 * c) c / Real.rpow (Real.log 2) c,
    by positivity, ?_⟩
  intro A B a F hA hB ha hF x hx
  set N : ℕ := ⌊x⌋₊
  set M : ℕ := ⌊Real.sqrt x⌋₊
  have hx_pos : 0 < x := by linarith
  have hsqrt_ge_1 : ((1 : ℕ) : ℝ) ≤ Real.sqrt x := by
    rw [Nat.cast_one, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hM1 : 1 ≤ M := Nat.le_floor hsqrt_ge_1
  have hsqrt_le_x : Real.sqrt x ≤ x := by
    have : Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq hx_pos.le] at this
  have hMN : M ≤ N := Nat.floor_mono hsqrt_le_x
  have h_split_Icc : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have h_disj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [Finset.mem_Icc] at hd1 hd2
    omega
  have h_norm : ‖OMA.S_mo_369865.convolution a F x‖ ≤
      (∑ d ∈ Finset.Icc 1 M, ‖a d‖ * ‖F (x / d)‖) +
      (∑ d ∈ Finset.Icc (M + 1) N, ‖a d‖ * ‖F (x / d)‖) := by
    unfold OMA.S_mo_369865.convolution
    calc ‖∑ d ∈ Finset.Icc 1 N, a d * F (x / d)‖
        ≤ ∑ d ∈ Finset.Icc 1 N, ‖a d * F (x / d)‖ := norm_sum_le _ _
      _ = ∑ d ∈ Finset.Icc 1 N, ‖a d‖ * ‖F (x / d)‖ := by
        refine Finset.sum_congr rfl fun d _ => norm_mul _ _
      _ = (∑ d ∈ Finset.Icc 1 M, ‖a d‖ * ‖F (x / d)‖) +
          (∑ d ∈ Finset.Icc (M + 1) N, ‖a d‖ * ‖F (x / d)‖) := by
        rw [h_split_Icc, Finset.sum_union h_disj]
  have hlog2x_pos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hlog2xc_pos : 0 < Real.rpow (Real.log (2 * x)) c := Real.rpow_pos_of_pos hlog2x_pos c
  have h_abel : ∀ L R : ℕ, 1 ≤ L →
      ∑ d ∈ Finset.Icc L R, ‖a d‖ / (d : ℝ) ≤ 2 * A / Real.sqrt L := fun L R hL =>
    MO369865.abel_sqrt_bound (fun d => ‖a d‖) A (fun d => norm_nonneg _) hA ha L R hL
  have h_head : ∑ d ∈ Finset.Icc 1 M, ‖a d‖ * ‖F (x / d)‖ ≤
      (2 * Real.rpow 2 c) * A * B * OMA.S_mo_369865.scale c x := by
    have h_term : ∀ d ∈ Finset.Icc 1 M, ‖a d‖ * ‖F (x / d)‖ ≤
        (B * x * (Real.rpow 2 c / Real.rpow (Real.log (2 * x)) c)) * (‖a d‖ / (d : ℝ)) := by
      intro d hd
      simp only [Finset.mem_Icc] at hd
      have hd1 : 1 ≤ d := hd.1
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
      have hdm : (d : ℝ) ≤ Real.sqrt x := by
        have h1 : (d : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hd.2
        have h2 : (M : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
        linarith
      have hdx : (d : ℝ) ≤ x := hdm.trans hsqrt_le_x
      have h1xd : 1 ≤ x / d := (one_le_div hd_pos).mpr hdx
      have hFd : ‖F (x / d)‖ ≤ B * OMA.S_mo_369865.scale c (x / d) := hF (x / d) h1xd
      have hlogd := MO369865.head_log_bound hc hx hd1 hdm
      have hscale : OMA.S_mo_369865.scale c (x / d) ≤
          (x / d) * (Real.rpow 2 c / Real.rpow (Real.log (2 * x)) c) := by
        unfold OMA.S_mo_369865.scale
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hlogd (by positivity)
      calc ‖a d‖ * ‖F (x / d)‖
          ≤ ‖a d‖ * (B * OMA.S_mo_369865.scale c (x / d)) :=
        mul_le_mul_of_nonneg_left hFd (norm_nonneg _)
        _ ≤ ‖a d‖ * (B * ((x / d) * (Real.rpow 2 c / Real.rpow (Real.log (2 * x)) c))) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left hscale hB
        _ = (B * x * (Real.rpow 2 c / Real.rpow (Real.log (2 * x)) c)) * (‖a d‖ / (d : ℝ)) := by
          ring
    calc ∑ d ∈ Finset.Icc 1 M, ‖a d‖ * ‖F (x / d)‖
        ≤ ∑ d ∈ Finset.Icc 1 M,
          (B * x * (Real.rpow 2 c / Real.rpow (Real.log (2 * x)) c)) * (‖a d‖ / (d : ℝ)) :=
      Finset.sum_le_sum h_term
      _ = (B * x * (Real.rpow 2 c / Real.rpow (Real.log (2 * x)) c)) *
          ∑ d ∈ Finset.Icc 1 M, ‖a d‖ / (d : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (B * x * (Real.rpow 2 c / Real.rpow (Real.log (2 * x)) c)) *
          (2 * A / Real.sqrt (1 : ℕ)) :=
        mul_le_mul_of_nonneg_left (h_abel 1 M le_rfl) (by positivity)
      _ = (2 * Real.rpow 2 c) * A * B * OMA.S_mo_369865.scale c x := by
        unfold OMA.S_mo_369865.scale
        simp only [Nat.cast_one, Real.sqrt_one, div_one]
        ring
  have h_tail : ∑ d ∈ Finset.Icc (M + 1) N, ‖a d‖ * ‖F (x / d)‖ ≤
      (2 * Real.rpow (8 * c) c / Real.rpow (Real.log 2) c) * A * B * OMA.S_mo_369865.scale c x := by
    have h_term : ∀ d ∈ Finset.Icc (M + 1) N, ‖a d‖ * ‖F (x / d)‖ ≤
        (B * x * (1 / Real.rpow (Real.log 2) c)) * (‖a d‖ / (d : ℝ)) := by
      intro d hd
      simp only [Finset.mem_Icc] at hd
      have hd1 : 1 ≤ d := by omega
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
      have hdx : (d : ℝ) ≤ x := (Nat.cast_le.mpr hd.2).trans (Nat.floor_le hx_pos.le)
      have h1xd : 1 ≤ x / d := (one_le_div hd_pos).mpr hdx
      have hFd : ‖F (x / d)‖ ≤ B * OMA.S_mo_369865.scale c (x / d) := hF (x / d) h1xd
      have hlogd := MO369865.tail_log_bound hc hd1 hdx
      have hscale : OMA.S_mo_369865.scale c (x / d) ≤
          (x / d) * (1 / Real.rpow (Real.log 2) c) := by
        unfold OMA.S_mo_369865.scale
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hlogd (by positivity)
      calc ‖a d‖ * ‖F (x / d)‖
          ≤ ‖a d‖ * (B * OMA.S_mo_369865.scale c (x / d)) :=
        mul_le_mul_of_nonneg_left hFd (norm_nonneg _)
        _ ≤ ‖a d‖ * (B * ((x / d) * (1 / Real.rpow (Real.log 2) c))) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left hscale hB
        _ = (B * x * (1 / Real.rpow (Real.log 2) c)) * (‖a d‖ / (d : ℝ)) := by
          ring
    have h_fourth : Real.sqrt (Real.sqrt x) ≤ Real.sqrt ((M + 1 : ℕ) : ℝ) := by
      apply Real.sqrt_le_sqrt
      have hlt : Real.sqrt x < (M : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt x)
      push_cast
      linarith
    have h_fourth_pos : 0 < Real.sqrt (Real.sqrt x) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos)
    have h_inv_sqrt : 1 / Real.sqrt ((M + 1 : ℕ) : ℝ) ≤
        Real.rpow (8 * c) c / Real.rpow (Real.log (2 * x)) c := by
      have h1 : 1 / Real.sqrt ((M + 1 : ℕ) : ℝ) ≤ 1 / Real.sqrt (Real.sqrt x) :=
        one_div_le_one_div_of_le h_fourth_pos h_fourth
      have h2 : 1 / Real.sqrt (Real.sqrt x) ≤
          Real.rpow (8 * c) c / Real.rpow (Real.log (2 * x)) c := by
        have hle := MO369865.log_rpow_le_fourth_root hc hx
        rw [div_le_div_iff₀ h_fourth_pos hlog2xc_pos]
        linarith
      exact h1.trans h2
    calc ∑ d ∈ Finset.Icc (M + 1) N, ‖a d‖ * ‖F (x / d)‖
        ≤ ∑ d ∈ Finset.Icc (M + 1) N,
          (B * x * (1 / Real.rpow (Real.log 2) c)) * (‖a d‖ / (d : ℝ)) :=
      Finset.sum_le_sum h_term
      _ = (B * x * (1 / Real.rpow (Real.log 2) c)) *
          ∑ d ∈ Finset.Icc (M + 1) N, ‖a d‖ / (d : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (B * x * (1 / Real.rpow (Real.log 2) c)) *
          (2 * A / Real.sqrt ((M + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (h_abel (M + 1) N (by omega)) (by positivity)
      _ = (2 * A * B * x / Real.rpow (Real.log 2) c) * (1 / Real.sqrt ((M + 1 : ℕ) : ℝ)) := by
        ring
      _ ≤ (2 * A * B * x / Real.rpow (Real.log 2) c) *
          (Real.rpow (8 * c) c / Real.rpow (Real.log (2 * x)) c) :=
        mul_le_mul_of_nonneg_left h_inv_sqrt (by positivity)
      _ = (2 * Real.rpow (8 * c) c / Real.rpow (Real.log 2) c) * A * B *
          OMA.S_mo_369865.scale c x := by
        unfold OMA.S_mo_369865.scale
        ring
  calc ‖OMA.S_mo_369865.convolution a F x‖
      ≤ (∑ d ∈ Finset.Icc 1 M, ‖a d‖ * ‖F (x / d)‖) +
        (∑ d ∈ Finset.Icc (M + 1) N, ‖a d‖ * ‖F (x / d)‖) := h_norm
    _ ≤ (2 * Real.rpow 2 c) * A * B * OMA.S_mo_369865.scale c x +
        (2 * Real.rpow (8 * c) c / Real.rpow (Real.log 2) c) * A * B *
          OMA.S_mo_369865.scale c x := add_le_add h_head h_tail
    _ = (2 * Real.rpow 2 c + 2 * Real.rpow (8 * c) c / Real.rpow (Real.log 2) c) *
        A * B * OMA.S_mo_369865.scale c x := by ring
