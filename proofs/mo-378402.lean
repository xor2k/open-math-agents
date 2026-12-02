import OMAStatements.S_mo_378402
import Mathlib

open ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_mo_378402.main := by
  intro q k n hq hq4 hk4 hcop hodd hperf hdiv
  have hqodd : Odd q := by
    rcases hq.eq_two_or_odd' with h | h
    · subst h; omega
    · exact h
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hodd
    · exact h
  have hcop2 : Nat.Coprime (q ^ k) (n ^ 2) := (hcop.pow k 2)
  have hmul : sigma 1 (q ^ k * n ^ 2) = sigma 1 (q ^ k) * sigma 1 (n ^ 2) :=
    isMultiplicative_sigma.map_mul_of_coprime hcop2
  set A := sigma 1 (q ^ k) with hA
  set B := sigma 1 (n ^ 2) with hB
  have hAB : A * B = 2 * (q ^ k * n ^ 2) := by rw [← hmul]; exact hperf
  have hAsum : A = ∑ j ∈ Finset.range (k+1), q ^ j := by
    rw [hA, sigma_one_apply_prime_pow hq]
  -- A even
  have heven : ∀ m : ℕ, Even (∑ j ∈ Finset.range (2 * m), q ^ j) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have : 2 * (m+1) = 2 * m + 1 + 1 := by ring
      rw [this, Finset.sum_range_succ, Finset.sum_range_succ]
      have h2 : Even (q ^ (2*m) + q ^ (2*m+1)) := by
        have : q ^ (2*m) + q ^ (2*m+1) = q ^ (2*m) * (1 + q) := by ring
        rw [this]
        exact Even.mul_left (by simpa using hqodd.add_one) _ |> fun h => by simpa [add_comm] using h
      have := ih.add h2
      rwa [add_assoc]
  have hAe : Even A := by
    obtain ⟨m, hm⟩ : ∃ m, k + 1 = 2 * m := ⟨(k+1)/2, by omega⟩
    rw [hAsum, hm]; exact heven m
  obtain ⟨A', hA'⟩ := hAe
  have hA2 : A = 2 * A' := by omega
  -- B odd
  have hBodd : Odd B := by
    have h1 : A' * B = q ^ k * n ^ 2 := by
      have : 2 * (A' * B) = 2 * (q ^ k * n ^ 2) := by rw [← hAB, hA2]; ring
      omega
    have : Odd (A' * B) := by rw [h1]; exact hodd
    exact (Nat.odd_mul.mp this).2
  -- coprime A q
  have hAq : Nat.Coprime A (q ^ k) := by
    apply Nat.Coprime.pow_right
    rw [hAsum, Finset.sum_range_succ', Nat.coprime_comm]
    simp only [pow_zero]
    have : ∑ j ∈ Finset.range k, q ^ (j+1) = q * ∑ j ∈ Finset.range k, q ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [this]
    simp
  obtain ⟨j, hj⟩ := hdiv
  have h3 : A * j = 2 * q ^ k * n := by
    have : n * (A * j) = n * (2 * q ^ k * n) := by
      calc n * (A * j) = A * (n * j) := by ring
        _ = A * B := by rw [hj]
        _ = _ := by rw [hAB]; ring
    exact Nat.eq_of_mul_eq_mul_left hnpos this
  have h4 : A ∣ 2 * n := by
    have : A ∣ q ^ k * (2 * n) := ⟨j, by rw [h3]; ring⟩
    exact hAq.dvd_of_dvd_mul_left this
  have h5 : A' ∣ n := by
    rw [hA2] at h4
    exact (Nat.mul_dvd_mul_iff_left (by norm_num)).mp h4
  have h6 : A' ∣ B := h5.trans ⟨j, hj⟩
  have h7 : A' ∣ Nat.gcd A B := Nat.dvd_gcd ⟨2, by rw [hA2]; ring⟩ h6
  have h8 : Nat.gcd A B ∣ A := Nat.gcd_dvd_left _ _
  have h9 : Odd (Nat.gcd A B) := hBodd.of_dvd_nat (Nat.gcd_dvd_right _ _)
  obtain ⟨t, ht⟩ := h7
  have hA'pos : 0 < A' := by
    rcases Nat.eq_zero_or_pos A' with h | h
    · subst h
      have : A = 0 := by omega
      have hApos : 0 < A := by rw [hA]; exact sigma_pos _ _ (pow_pos hq.pos k).ne'
      omega
    · exact h
  rw [ht] at h8 h9
  have h10 : t ∣ 2 := by
    rw [hA2] at h8
    exact (Nat.mul_dvd_mul_iff_left hA'pos).mp (by simpa [mul_comm] using h8)
  have h11 : t = 1 := by
    have : t ≤ 2 := Nat.le_of_dvd (by norm_num) h10
    have h12 : Odd t := (Nat.odd_mul.mp h9).2
    obtain ⟨u, hu⟩ := h12
    omega
  rw [ht, h11]; omega
