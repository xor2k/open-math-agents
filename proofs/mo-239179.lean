import OMAStatements.S_mo_239179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239179.main := by
  intro p hp
  dsimp only
  have h1add : ∀ x : ℤ_[p], ‖x‖ < 1 → ‖(1 : ℤ_[p]) + x‖ = 1 := fun x hx ↦ by
    have hneq : ‖(1 : ℤ_[p])‖ ≠ ‖x‖ := by rw [norm_one]; exact hx.ne'
    rw [PadicInt.norm_add_eq_max_of_ne hneq, norm_one, max_eq_left hx.le]
  have hFclosed : ∀ x y : ℤ_[p], ‖x‖ < 1 → ‖y‖ < 1 → ‖x + y + x * y‖ < 1 := fun x y hx hy ↦ by
    have hxy : ‖x * y‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg y]
    have h1 : ‖x + y‖ < 1 := lt_of_le_of_lt (PadicInt.nonarchimedean x y) (max_lt hx hy)
    exact lt_of_le_of_lt (PadicInt.nonarchimedean (x + y) (x * y)) (max_lt h1 hxy)
  have hmodp : ∀ x : ℤ_[p], (p : ℤ_[p]) ∣ ((1 + x) ^ p - 1) - x ^ p := by
    intro x
    have hexp : (x + 1) ^ p = x ^ p + ∑ k ∈ Finset.range p, x ^ k * (p.choose k : ℤ_[p]) := by
      rw [add_pow, Finset.sum_range_succ]
      simp [add_comm]
    have hsplit : (1 + x) ^ p - 1 - x ^ p =
        ∑ k ∈ Finset.Ico 1 p, x ^ k * (p.choose k : ℤ_[p]) := by
      rw [add_comm 1 x, hexp]
      have hpos : 0 < p := hp.out.pos
      have hsum : (∑ k ∈ Finset.range p, x ^ k * (p.choose k : ℤ_[p])) =
          1 + ∑ k ∈ Finset.Ico 1 p, x ^ k * (p.choose k : ℤ_[p]) := by
        rw [← Finset.add_sum_erase (Finset.range p) _ (Finset.mem_range.mpr hpos)]
        congr 1
        · simp
        · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext k; simp [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hsum]; ring
    rw [hsplit]
    refine Finset.dvd_sum fun k hk ↦ ?_
    obtain ⟨hk1, hkp⟩ := Finset.mem_Ico.mp hk
    have hd : p ∣ p.choose k := hp.out.dvd_choose_self (by omega) hkp
    obtain ⟨q, hq⟩ := hd
    refine ⟨x ^ k * (q : ℤ_[p]), ?_⟩
    rw [hq]; push_cast; ring
  refine ⟨by simp, hFclosed, fun x y ↦ by ring, fun x y z ↦ by ring, fun x ↦ by ring, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hnx : ‖(1 : ℤ_[p]) + x‖ = 1 := h1add x hx
    refine ⟨-x * ((1 : ℤ_[p]) + x).inv, ?_, ?_⟩
    · rw [norm_mul, norm_neg]
      have hinv_norm : ‖((1 : ℤ_[p]) + x).inv‖ ≤ 1 := PadicInt.norm_le_one _
      nlinarith [norm_nonneg x, norm_nonneg ((1 : ℤ_[p]) + x).inv]
    · have hm : ((1 : ℤ_[p]) + x) * ((1 : ℤ_[p]) + x).inv = 1 := PadicInt.mul_inv hnx
      linear_combination -x * hm
  · intro x y
    calc (1 + (x + y + x * y)) ^ p - 1 = ((1 + x) * (1 + y)) ^ p - 1 := by ring_nf
      _ = (1 + x) ^ p * (1 + y) ^ p - 1 := by rw [mul_pow]
      _ = ((1 + x) ^ p - 1) + ((1 + y) ^ p - 1) + ((1 + x) ^ p - 1) * ((1 + y) ^ p - 1) := by ring
  · intro x hx
    have hd := hmodp x
    have hxp : ‖x ^ p‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx hp.out.ne_zero
    obtain ⟨c, hc⟩ := hd
    have hp_lt : ‖(p : ℤ_[p])‖ < 1 := by
      rw [PadicInt.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    have hdiff : ‖(1 + x) ^ p - 1 - x ^ p‖ < 1 := by
      rw [hc, norm_mul]
      have hcle : ‖c‖ ≤ 1 := PadicInt.norm_le_one c
      nlinarith [norm_nonneg (p : ℤ_[p]), norm_nonneg c]
    have heq : (1 + x) ^ p - 1 = ((1 + x) ^ p - 1 - x ^ p) + x ^ p := by ring
    rw [heq]
    exact lt_of_le_of_lt (PadicInt.nonarchimedean _ _) (max_lt hdiff hxp)
  · intro x
    have hd := hmodp x
    refine ⟨hd, ?_⟩
    obtain ⟨c, hc⟩ := hd
    rw [hc, norm_mul]
    have hcle : ‖c‖ ≤ 1 := PadicInt.norm_le_one c
    nlinarith [norm_nonneg (p : ℤ_[p])]
