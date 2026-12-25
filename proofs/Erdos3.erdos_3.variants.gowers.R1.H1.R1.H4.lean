import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1

namespace OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H4

open Real

private theorem h4_proof : OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1.H4 := by
  intro State gap level η C D hη hC hgap hstep
  have hind : ∀ m : ℕ, ∀ s : State, gap s < ((m : ℝ) + 1) * η →
      level s ≤ ((m : ℝ) + 1) * C * (1 + gap s) ^ D := by
    intro m
    induction m with
    | zero =>
      intro s hs
      have hs0 : 0 ≤ gap s := hgap s
      rcases hstep s with hbase | ⟨t, ht, _⟩
      · simpa using hbase
      · exfalso
        have ht0 : 0 ≤ gap t := hgap t
        norm_num at hs
        linarith
    | succ m ih =>
      intro s hs
      have hs0 : 0 ≤ gap s := hgap s
      have hpow_nn : 0 ≤ C * (1 + gap s) ^ D := by positivity
      rcases hstep s with hbase | ⟨t, ht, hlev⟩
      · have hm1 : (1 : ℝ) ≤ (m.succ : ℝ) + 1 := by
          have : (0 : ℝ) ≤ (m.succ : ℝ) := Nat.cast_nonneg _
          linarith
        calc level s ≤ 1 * (C * (1 + gap s) ^ D) := by linarith
          _ ≤ ((m.succ : ℝ) + 1) * (C * (1 + gap s) ^ D) :=
              mul_le_mul_of_nonneg_right hm1 hpow_nn
          _ = ((m.succ : ℝ) + 1) * C * (1 + gap s) ^ D := by ring
      · have ht_lt : gap t < ((m : ℝ) + 1) * η := by
          push_cast at hs
          linarith
        have iht : level t ≤ ((m : ℝ) + 1) * C * (1 + gap t) ^ D := ih t ht_lt
        have ht_le_s : 1 + gap t ≤ 1 + gap s := by linarith
        have ht0 : 0 ≤ 1 + gap t := by linarith [hgap t]
        have hpow_le : (1 + gap t) ^ D ≤ (1 + gap s) ^ D := pow_le_pow_left₀ ht0 ht_le_s D
        have hm_nn : 0 ≤ ((m : ℝ) + 1) * C := by positivity
        have iht' : level t ≤ ((m : ℝ) + 1) * C * (1 + gap s) ^ D :=
          iht.trans (mul_le_mul_of_nonneg_left hpow_le hm_nn)
        push_cast
        linarith
  let A : ℝ := C * (1 / η + 1)
  have hA_pos : 0 < A := by positivity
  let c : ℝ := 1 / (2 * ((D : ℝ) + 1))
  have hc_pos : 0 < c := by positivity
  let B : ℝ := A ^ c
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hA_pos c
  let K : ℝ := Real.exp (1 + B ^ 2 / 4)
  refine ⟨c, K, hc_pos, Real.exp_pos _, fun s => ?_⟩
  have hs0 : 0 ≤ gap s := hgap s
  have h1gs : 1 ≤ 1 + gap s := by linarith
  have h1gs_pos : 0 < 1 + gap s := by linarith
  let m : ℕ := ⌊gap s / η⌋₊
  have hm_le : (m : ℝ) ≤ gap s / η := Nat.floor_le (div_nonneg hs0 hη.le)
  have hgap_lt : gap s < ((m : ℝ) + 1) * η := by
    have hlt : gap s / η < (m : ℝ) + 1 := Nat.lt_floor_add_one (gap s / η)
    exact (div_lt_iff₀ hη).mp hlt
  have hlev : level s ≤ A * (1 + gap s) ^ (D + 1) := by
    have h1 := hind m s hgap_lt
    have hm1_le : (m : ℝ) + 1 ≤ (1 / η + 1) * (1 + gap s) := by
      have hdiv : gap s / η = (1 / η) * gap s := by ring
      rw [hdiv] at hm_le
      nlinarith [one_div_pos.mpr hη]
    calc level s
        ≤ ((m : ℝ) + 1) * C * (1 + gap s) ^ D := h1
      _ = ((m : ℝ) + 1) * (C * (1 + gap s) ^ D) := by ring
      _ ≤ ((1 / η + 1) * (1 + gap s)) * (C * (1 + gap s) ^ D) :=
          mul_le_mul_of_nonneg_right hm1_le (by positivity)
      _ = A * (1 + gap s) ^ (D + 1) := by simp [A, pow_succ]; ring
  have hmax_le : max (level s) 0 ≤ A * (1 + gap s) ^ (D + 1) :=
    max_le hlev (by positivity)
  have hrpow_le : (max (level s) 0) ^ c ≤ B * (1 + gap s) ^ ((1 : ℝ) / 2) := by
    have h1 : (max (level s) 0) ^ c ≤ (A * (1 + gap s) ^ (D + 1)) ^ c :=
      Real.rpow_le_rpow (le_max_right _ _) hmax_le hc_pos.le
    have h2 : (A * (1 + gap s) ^ (D + 1)) ^ c = A ^ c * ((1 + gap s) ^ (D + 1)) ^ c :=
      Real.mul_rpow hA_pos.le (by positivity)
    have h3 : ((1 + gap s) ^ (D + 1)) ^ c = (1 + gap s) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (1 + gap s) (D + 1), ← Real.rpow_mul h1gs_pos.le]
      congr 1
      dsimp only [c]
      push_cast
      field_simp [show (D : ℝ) + 1 ≠ 0 by positivity]
    rwa [h2, h3] at h1
  have hamgm : B * (1 + gap s) ^ ((1 : ℝ) / 2) ≤ (1 + gap s) + B ^ 2 / 4 := by
    have hsq : 0 ≤ ((1 + gap s) ^ ((1 : ℝ) / 2) - B / 2) ^ 2 := sq_nonneg _
    have hpow2 : ((1 + gap s) ^ ((1 : ℝ) / 2)) ^ 2 = 1 + gap s := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1gs_pos.le]
      norm_num
    nlinarith
  have hexp_arg : -gap s ≤ (1 + B ^ 2 / 4) + -(max (level s) 0) ^ c := by linarith
  calc Real.exp (-gap s)
      ≤ Real.exp ((1 + B ^ 2 / 4) + -(max (level s) 0) ^ c) := Real.exp_le_exp.mpr hexp_arg
    _ = K * Real.exp (-(max (level s) 0) ^ c) := Real.exp_add _ _

end OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1.H4 :=
  OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H4.h4_proof
