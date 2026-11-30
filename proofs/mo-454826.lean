import OMAStatements.S_mo_454826
import Mathlib

/-!
Disproof-free solution of mo-454826: for no H in (0,1) and D in (-1,0) is the twisted kernel
positive definite. Times t_i = 2^i, weights a_i = t_i^(-H). The normalised kernel entry is at most
D + q1^|i-j|/2 + q2^|i-j| with q1 = 2^(-H), q2 = 2^(H-1), both below 1, so the quadratic form is
at most m (m D + C), negative for large m.
-/

namespace OMA.P_mo_454826

open Finset

lemma geo_inj {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (hf : Set.InjOn f s) (r : ℝ)
    (h0 : 0 ≤ r) (h1 : r < 1) : ∑ j ∈ s, r ^ (f j) ≤ (1 - r)⁻¹ := by
  have h := Finset.sum_image (s := s) (g := f) (f := fun k : ℕ => r ^ k) hf
  rw [← h, ← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ (fun _ _ => pow_nonneg h0 _)

lemma geo_dist (m : ℕ) (i : Fin m) (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    ∑ j : Fin m, r ^ (((i : ℕ) - (j : ℕ)) + ((j : ℕ) - (i : ℕ))) ≤ 2 * (1 - r)⁻¹ := by
  have hA : ∑ j ∈ (univ : Finset (Fin m)).filter (fun j : Fin m => (j : ℕ) ≤ (i : ℕ)),
      r ^ ((i : ℕ) - (j : ℕ)) ≤ (1 - r)⁻¹ := by
    apply geo_inj _ (fun j : Fin m => (i : ℕ) - (j : ℕ)) _ r h0 h1
    intro a ha b hb hab
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha hb
    apply Fin.ext
    simp only at hab
    omega
  have hB : ∑ j ∈ (univ : Finset (Fin m)).filter (fun j : Fin m => (i : ℕ) ≤ (j : ℕ)),
      r ^ ((j : ℕ) - (i : ℕ)) ≤ (1 - r)⁻¹ := by
    apply geo_inj _ (fun j : Fin m => (j : ℕ) - (i : ℕ)) _ r h0 h1
    intro a ha b hb hab
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha hb
    apply Fin.ext
    simp only at hab
    omega
  rw [Finset.sum_filter] at hA hB
  calc ∑ j : Fin m, r ^ (((i : ℕ) - (j : ℕ)) + ((j : ℕ) - (i : ℕ)))
      ≤ ∑ j : Fin m, ((if (j : ℕ) ≤ (i : ℕ) then r ^ ((i : ℕ) - (j : ℕ)) else 0)
          + (if (i : ℕ) ≤ (j : ℕ) then r ^ ((j : ℕ) - (i : ℕ)) else 0)) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hji : (j : ℕ) ≤ (i : ℕ)
        · have e : (j : ℕ) - (i : ℕ) = 0 := by omega
          rw [e, add_zero, if_pos hji]
          have : (0 : ℝ) ≤ (if (i : ℕ) ≤ (j : ℕ) then r ^ (0 : ℕ) else 0) := by
            split_ifs
            · exact pow_nonneg h0 _
            · exact le_refl _
          linarith
        · have e : (i : ℕ) - (j : ℕ) = 0 := by omega
          have hij : (i : ℕ) ≤ (j : ℕ) := by omega
          rw [e, zero_add, if_neg hji, if_pos hij, zero_add]
    _ ≤ 2 * (1 - r)⁻¹ := by
        rw [Finset.sum_add_distrib]
        linarith

lemma alg (P R u v D : ℝ) (hP : 0 < P) (hR : 0 < R) (hv : 1 - 2 * u ≤ v) :
    P⁻¹ * (P * R)⁻¹ * ((P ^ 2 + (P * R) ^ 2 - (P * R) ^ 2 * v) / 2 + D * P * (P * R))
      ≤ D + R⁻¹ / 2 + R * u := by
  have e : P⁻¹ * (P * R)⁻¹ * ((P ^ 2 + (P * R) ^ 2 - (P * R) ^ 2 * v) / 2 + D * P * (P * R))
      = D + R⁻¹ / 2 + R * (1 - v) / 2 := by
    field_simp
    ring
  rw [e]
  have : R * (1 - v) ≤ R * (2 * u) := mul_le_mul_of_nonneg_left (by linarith) hR.le
  linarith

lemma rpow_pow_two (H : ℝ) (n : ℕ) : ((2 : ℝ) ^ n) ^ H = ((2 : ℝ) ^ H) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
    Real.rpow_mul (by norm_num), Real.rpow_natCast]

lemma rpow_two_mul (x H : ℝ) (hx : 0 ≤ x) : x ^ (2 * H) = (x ^ H) ^ 2 := by
  rw [show 2 * H = H * ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul hx, Real.rpow_natCast]

/-- the ordered pointwise bound -/
lemma entry_le (H D : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (i k : ℕ) :
    (((2 : ℝ) ^ H) ^ i)⁻¹ * (((2 : ℝ) ^ H) ^ (i + k))⁻¹ *
      OMA.S_mo_454826.fbmTwist H D ((2 : ℝ) ^ i) ((2 : ℝ) ^ (i + k))
      ≤ D + (((2 : ℝ) ^ H)⁻¹) ^ k / 2 + ((2 : ℝ) ^ H / 2) ^ k := by
  set p : ℝ := (2 : ℝ) ^ H with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos (by norm_num) H
  have hx0 : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have hy0 : (0 : ℝ) < (2 : ℝ) ^ (i + k) := by positivity
  set u : ℝ := ((1 : ℝ) / 2) ^ k with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hxy : (2 : ℝ) ^ i = (2 : ℝ) ^ (i + k) * u := by
    rw [hu, pow_add, mul_assoc, ← mul_pow]
    norm_num
  have habs : |(2 : ℝ) ^ i - (2 : ℝ) ^ (i + k)| = (2 : ℝ) ^ (i + k) * (1 - u) := by
    rw [abs_sub_comm, abs_of_nonneg]
    · rw [mul_sub, mul_one, ← hxy]
    · have h3 : (2 : ℝ) ^ (i + k) * u ≤ (2 : ℝ) ^ (i + k) * 1 :=
        mul_le_mul_of_nonneg_left hu1 hy0.le
      linarith
  have hv : 1 - 2 * u ≤ (1 - u) ^ (2 * H) := by
    have h1 : (1 - u) ^ (2 : ℝ) ≤ (1 - u) ^ (2 * H) :=
      Real.rpow_le_rpow_of_exponent_ge' (by linarith) (by linarith) (by linarith) (by linarith)
    rw [Real.rpow_two] at h1
    nlinarith [sq_nonneg u]
  unfold OMA.S_mo_454826.fbmTwist
  rw [habs, Real.mul_rpow hy0.le (by linarith), rpow_two_mul _ H hx0.le,
    rpow_two_mul _ H hy0.le, rpow_pow_two, rpow_pow_two, ← hp]
  have hR : 0 < p ^ k := by positivity
  have key := alg (p ^ i) (p ^ k) u ((1 - u) ^ (2 * H)) D (by positivity) hR hv
  have e1 : p ^ (i + k) = p ^ i * p ^ k := pow_add _ _ _
  have e2 : (p⁻¹) ^ k = (p ^ k)⁻¹ := inv_pow _ _
  have e3 : (p / 2) ^ k = p ^ k * u := by
    rw [hu, ← mul_pow]
    congr 1
    ring
  rw [e1, e2, e3]
  exact key

lemma fbm_symm (H D s t : ℝ) :
    OMA.S_mo_454826.fbmTwist H D s t = OMA.S_mo_454826.fbmTwist H D t s := by
  unfold OMA.S_mo_454826.fbmTwist
  rw [abs_sub_comm]
  ring

lemma entry_le' (H D : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (i j : ℕ) :
    (((2 : ℝ) ^ H) ^ i)⁻¹ * (((2 : ℝ) ^ H) ^ j)⁻¹ *
      OMA.S_mo_454826.fbmTwist H D ((2 : ℝ) ^ i) ((2 : ℝ) ^ j)
      ≤ D + (((2 : ℝ) ^ H)⁻¹) ^ ((i - j) + (j - i)) / 2
        + ((2 : ℝ) ^ H / 2) ^ ((i - j) + (j - i)) := by
  rcases le_total i j with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : (i - (i + k)) + ((i + k) - i) = k := by omega
    rw [e]
    exact entry_le H D hH0 hH1 i k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : ((j + k) - j) + (j - (j + k)) = k := by omega
    rw [e, fbm_symm, mul_comm (((2 : ℝ) ^ H) ^ (j + k))⁻¹]
    exact entry_le H D hH0 hH1 j k

end OMA.P_mo_454826

open OMA.P_mo_454826 in
theorem OMA.solution : type_of% @OMA.S_mo_454826.main := by
  rintro ⟨H, hH0, hH1, D, _, hD0, hK⟩
  set p : ℝ := (2 : ℝ) ^ H with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos (by norm_num) H
  have hp1 : 1 < p := Real.one_lt_rpow (by norm_num) hH0
  have hp2 : p < 2 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hH1
    rwa [Real.rpow_one] at this
  have hq1 : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hq1' : 0 ≤ p⁻¹ := (inv_pos.mpr hp0).le
  have hq2 : p / 2 < 1 := by linarith
  have hq2' : 0 ≤ p / 2 := by linarith
  set C : ℝ := (1 - p⁻¹)⁻¹ + 2 * (1 - p / 2)⁻¹ with hC
  have hC0 : 0 < C := by
    have h1 : 0 < (1 - p⁻¹)⁻¹ := inv_pos.mpr (by linarith)
    have h2 : 0 < (1 - p / 2)⁻¹ := inv_pos.mpr (by linarith)
    linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (C / (-D))
  have hmpos : (0 : ℝ) < m := lt_trans (div_pos hC0 (by linarith)) hm
  have hneg : (m : ℝ) * D + C < 0 := by
    rw [div_lt_iff₀ (by linarith)] at hm
    linarith
  have h := hK m (fun i => (2 : ℝ) ^ (i : ℕ)) (fun i => (p ^ (i : ℕ))⁻¹) (fun i => by positivity)
  have hle : ∑ i : Fin m, ∑ j : Fin m, (p ^ (i : ℕ))⁻¹ * (p ^ (j : ℕ))⁻¹ *
      OMA.S_mo_454826.fbmTwist H D ((2 : ℝ) ^ (i : ℕ)) ((2 : ℝ) ^ (j : ℕ))
      ≤ ∑ i : Fin m, ((m : ℝ) * D + C) := by
    apply Finset.sum_le_sum
    intro i _
    calc ∑ j : Fin m, (p ^ (i : ℕ))⁻¹ * (p ^ (j : ℕ))⁻¹ *
          OMA.S_mo_454826.fbmTwist H D ((2 : ℝ) ^ (i : ℕ)) ((2 : ℝ) ^ (j : ℕ))
        ≤ ∑ j : Fin m, (D + (p⁻¹) ^ (((i : ℕ) - (j : ℕ)) + ((j : ℕ) - (i : ℕ))) / 2
            + (p / 2) ^ (((i : ℕ) - (j : ℕ)) + ((j : ℕ) - (i : ℕ)))) := by
          apply Finset.sum_le_sum
          intro j _
          exact entry_le' H D hH0 hH1 i j
      _ ≤ (m : ℝ) * D + C := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
          have g1 := geo_dist m i p⁻¹ hq1' hq1
          have g2 := geo_dist m i (p / 2) hq2' hq2
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hC]
          linarith
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have : (m : ℝ) * ((m : ℝ) * D + C) < 0 := mul_neg_of_pos_of_neg hmpos hneg
  linarith
