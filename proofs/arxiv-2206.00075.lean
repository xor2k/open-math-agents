import OMAStatements.S_arxiv_2206_00075
import Mathlib

open OMA.S_arxiv_2206_00075

private lemma gcd_pos_of_pos_right {M N : ℤ} (hN : 0 < N) : 0 < (M.gcd N : ℤ) := by
  have hne : M.gcd N ≠ 0 := by
    intro h
    rw [Int.gcd_eq_zero_iff] at h
    omega
  exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hne)

private lemma isCoprime_div_gcd {M N : ℤ} (hN : 0 < N) :
    IsCoprime (M / (M.gcd N : ℤ)) (N / (M.gcd N : ℤ)) := by
  set k : ℤ := (M.gcd N : ℤ)
  have hk : 0 < k := gcd_pos_of_pos_right hN
  have hkM : k ∣ M := Int.gcd_dvd_left M N
  have hkN : k ∣ N := Int.gcd_dvd_right M N
  set m := M / k
  set n := N / k
  have hM_eq : M = k * m := (Int.mul_ediv_cancel' hkM).symm
  have hN_eq : N = k * n := (Int.mul_ediv_cancel' hkN).symm
  rw [Int.isCoprime_iff_gcd_eq_one]
  set d : ℕ := m.gcd n
  have hd_dvd_m : (d : ℤ) ∣ m := Int.gcd_dvd_left m n
  have hd_dvd_n : (d : ℤ) ∣ n := Int.gcd_dvd_right m n
  have hkd_dvd_M : k * (d : ℤ) ∣ M := by
    rw [hM_eq]
    exact mul_dvd_mul_left k hd_dvd_m
  have hkd_dvd_N : k * (d : ℤ) ∣ N := by
    rw [hN_eq]
    exact mul_dvd_mul_left k hd_dvd_n
  have hkd_dvd_k_nat : M.gcd N * d ∣ M.gcd N :=
    Int.dvd_gcd (by simpa [k] using hkd_dvd_M) (by simpa [k] using hkd_dvd_N)
  have hkd_dvd_k : k * (d : ℤ) ∣ k := by
    simpa [k, Int.natCast_mul] using Int.ofNat_dvd.mpr hkd_dvd_k_nat
  rcases hkd_dvd_k with ⟨t, ht⟩
  have hdt : (d : ℤ) * t = 1 := by
    have : k * ((d : ℤ) * t) = k * 1 := by linarith
    exact mul_left_cancel₀ (ne_of_gt hk) this
  exact Int.ofNat.inj (Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg d) hdt)

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00075.main := by
  intro M N b hM hN
  set k : ℤ := (M.gcd N : ℤ)
  have hk : 0 < k := gcd_pos_of_pos_right hN
  have hkM : k ∣ M := Int.gcd_dvd_left M N
  have hkN : k ∣ N := Int.gcd_dvd_right M N
  set m := M / k
  set n := N / k
  have hM_eq : M = k * m := (Int.mul_ediv_cancel' hkM).symm
  have hN_eq : N = k * n := (Int.mul_ediv_cancel' hkN).symm
  have hm : 0 < m := by nlinarith
  have hn : 0 < n := by nlinarith
  have hcop : IsCoprime m n := isCoprime_div_gcd hN
  constructor
  · -- Injectivity
    intro c₁ c₂ h_eq
    rcases c₁ with ⟨i₁, ⟨y₁, hy₁⟩, x₁⟩
    rcases c₂ with ⟨i₂, ⟨y₂, hy₂⟩, x₂⟩
    simp only [content] at h_eq
    have hi₁ : (0 : ℤ) ≤ i₁.val ∧ (i₁.val : ℤ) < k := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr i₁.isLt⟩
    have hi₂ : (0 : ℤ) ≤ i₂.val ∧ (i₂.val : ℤ) < k := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr i₂.isLt⟩
    have h_i_diff : (i₁.val : ℤ) - (i₂.val : ℤ) = k * (n * (x₁ - x₂) - m * (y₁ - y₂)) := by
      calc (i₁.val : ℤ) - (i₂.val : ℤ)
          = N * x₁ - M * y₁ - (N * x₂ - M * y₂) := by linarith [h_eq]
        _ = (k * n) * x₁ - (k * m) * y₁ - ((k * n) * x₂ - (k * m) * y₂) := by rw [← hM_eq, ← hN_eq]
        _ = k * (n * (x₁ - x₂) - m * (y₁ - y₂)) := by ring
    have h_i_eq : (i₁.val : ℤ) = (i₂.val : ℤ) := by
      set q := n * (x₁ - x₂) - m * (y₁ - y₂)
      have hq0 : q = 0 := by
        by_contra hq
        rcases lt_or_gt_of_ne hq with hq_neg | hq_pos
        · have : k * q ≤ -k := by nlinarith
          linarith
        · have : k ≤ k * q := by nlinarith
          linarith
      rw [hq0, mul_zero] at h_i_diff
      linarith
    have hi_eq : i₁ = i₂ := Fin.ext (Int.ofNat.inj h_i_eq)
    have h_my_nx : m * (y₁ - y₂) = n * (x₁ - x₂) := by
      have : k * (m * (y₁ - y₂)) = k * (n * (x₁ - x₂)) := by
        nlinarith [hM_eq, hN_eq, h_eq, h_i_eq]
      exact mul_left_cancel₀ (ne_of_gt hk) this
    have hn_dvd : n ∣ (y₁ - y₂) := by
      have h_dvd_mul : n ∣ m * (y₁ - y₂) := ⟨x₁ - x₂, h_my_nx⟩
      exact hcop.symm.dvd_of_dvd_mul_left h_dvd_mul
    rcases hn_dvd with ⟨t, ht⟩
    have ht0 : t = 0 := by
      have hy₁' : b ≤ y₁ ∧ y₁ < b + n := hy₁
      have hy₂' : b ≤ y₂ ∧ y₂ < b + n := hy₂
      by_contra ht_ne
      rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
      · have : n * t ≤ -n := by nlinarith
        linarith
      · have : n ≤ n * t := by nlinarith
        linarith
    have hy_eq : y₁ = y₂ := by
      rw [ht0, mul_zero] at ht
      linarith
    have hx_eq : x₁ = x₂ := by
      rw [hy_eq, sub_self, mul_zero] at h_my_nx
      have : x₁ - x₂ = 0 := (mul_eq_zero.mp h_my_nx.symm).resolve_left (ne_of_gt hn)
      linarith
    subst hi_eq
    have hy_sub_eq : (⟨y₁, hy₁⟩ : Set.Ico b (b + n)) = ⟨y₂, hy₂⟩ := Subtype.ext hy_eq
    rw [hy_sub_eq, hx_eq]
  · -- Surjectivity
    intro z
    have h_rem_nonneg : 0 ≤ z % k := Int.emod_nonneg z (ne_of_gt hk)
    have h_rem_lt : z % k < k := Int.emod_lt_of_pos z hk
    have h_toNat_lt : (z % k).toNat < M.gcd N := by
      rw [← Int.ofNat_lt, Int.toNat_of_nonneg h_rem_nonneg]
      exact h_rem_lt
    let i : Fin (M.gcd N) := ⟨(z % k).toNat, h_toNat_lt⟩
    have hi_val : (i.val : ℤ) = z % k := Int.toNat_of_nonneg h_rem_nonneg
    set q := z / k
    have hz_eq : (i.val : ℤ) + k * q = z := by
      rw [hi_val, add_comm]
      exact Int.mul_ediv_add_emod z k
    rcases hcop with ⟨u, v, huv⟩
    -- u * m + v * n = 1
    set y₀ := q * u
    set r := (y₀ - b) % n
    set t := (y₀ - b) / n
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg (y₀ - b) (ne_of_gt hn)
    have hr_lt : r < n := Int.emod_lt_of_pos (y₀ - b) hn
    set y := b + r
    have hy_mem : y ∈ Set.Ico b (b + n) := ⟨by linarith, by linarith⟩
    have hy₀_eq : y₀ = y + n * t := by
      have h_div : n * t + r = y₀ - b := Int.mul_ediv_add_emod (y₀ - b) n
      linarith
    set x := -(m * t + q * v)
    refine ⟨⟨i, ⟨y, hy_mem⟩, x⟩, ?_⟩
    simp only [content]
    have h_main : m * y - n * x = q := by
      calc m * y - n * x
          = m * y + n * (m * t + q * v) := by simp only [x]; ring
        _ = m * (y + n * t) + n * (q * v) := by ring
        _ = m * y₀ + n * (q * v) := by rw [← hy₀_eq]
        _ = q * (u * m + v * n) := by simp only [y₀]; ring
        _ = q * 1 := by rw [huv]
        _ = q := mul_one q
    calc (i.val : ℤ) + M * y - N * x
        = (i.val : ℤ) + (k * m) * y - (k * n) * x := by rw [← hM_eq, ← hN_eq]
      _ = (i.val : ℤ) + k * (m * y - n * x) := by ring
      _ = (i.val : ℤ) + k * q := by rw [h_main]
      _ = z := hz_eq
