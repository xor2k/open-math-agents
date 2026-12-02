import OMAStatements.S_mo_434018
import Mathlib

open ArithmeticFunction

private lemma sum_moebius_divisors (k : ℕ) (hk : 1 ≤ k) :
    ∑ d ∈ k.divisors, (moebius d : ℤ) = if k = 1 then 1 else 0 := by
  have h := congr_arg (fun f : ArithmeticFunction ℤ => f k) moebius_mul_coe_zeta
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  rw [Nat.sum_divisorsAntidiagonal (f := fun d e => (moebius d : ℤ) * ((zeta : ArithmeticFunction ℤ) e))]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors hd
  have hk_ne : k ≠ 0 := by omega
  have hkd_ne : k / d ≠ 0 := by
    intro h0
    have := Nat.mul_div_cancel' hd_dvd
    rw [h0, mul_zero] at this
    exact hk_ne this.symm
  simp [hkd_ne]

private lemma nat_div_eq_sum_ite (N n : ℕ) (hn : 1 ≤ n) :
    ((N / n : ℕ) : ℤ) = ∑ k ∈ Finset.Icc 1 N, if n ∣ k then (1 : ℤ) else 0 := by
  have hIcc : (Finset.Icc 1 (N / n)).card = N / n := by
    simp [Nat.card_Icc]
  have hcard : ((Finset.Icc 1 N).filter (n ∣ ·)).card = N / n := by
    rw [← hIcc]
    symm
    refine Finset.card_bij (fun m _ => n * m) ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right n m⟩
      · exact Nat.mul_pos hn hm.1
      · calc n * m ≤ n * (N / n) := Nat.mul_le_mul_left n hm.2
          _ ≤ N := Nat.mul_div_le N n
    · intro m₁ _ m₂ _ h
      exact Nat.mul_left_cancel (by omega) h
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      refine ⟨k / n, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hk.1.2⟩, Nat.mul_div_cancel' hk.2⟩
      refine Nat.pos_of_ne_zero fun hdiv0 => ?_
      have := Nat.mul_div_cancel' hk.2
      rw [hdiv0, mul_zero] at this
      omega
  rw [← hcard]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_434018.main := by
  intro N hN
  have h_part1 : ∑ n ∈ Finset.Icc 1 N, (moebius n : ℤ) * ((N / n : ℕ) : ℤ) = 1 := by
    calc ∑ n ∈ Finset.Icc 1 N, (moebius n : ℤ) * ((N / n : ℕ) : ℤ)
        = ∑ n ∈ Finset.Icc 1 N, (moebius n : ℤ) *
            ∑ k ∈ Finset.Icc 1 N, (if n ∣ k then (1 : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [nat_div_eq_sum_ite N n (Finset.mem_Icc.mp hn).1]
      _ = ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
            (if n ∣ k then (moebius n : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      _ = ∑ k ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            (if n ∣ k then (moebius n : ℤ) else 0) := Finset.sum_comm
      _ = ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, (moebius d : ℤ) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext n
          rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          have hk_ge : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk_le : k ≤ N := (Finset.mem_Icc.mp hk).2
          constructor
          · rintro ⟨⟨_, _⟩, hnk⟩
            exact ⟨hnk, by omega⟩
          · rintro ⟨hnk, hk0⟩
            have hn_pos : 1 ≤ n := Nat.pos_of_dvd_of_pos hnk (by omega)
            have hn_le : n ≤ k := Nat.le_of_dvd (by omega) hnk
            exact ⟨⟨hn_pos, hn_le.trans hk_le⟩, hnk⟩
      _ = ∑ k ∈ Finset.Icc 1 N, (if k = 1 then (1 : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun k hk => sum_moebius_divisors k (Finset.mem_Icc.mp hk).1
      _ = 1 := by
          rw [Finset.sum_ite_eq']
          simp [Finset.mem_Icc, hN]
  refine ⟨h_part1, ?_⟩
  have h_part1_real : ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * ((N / n : ℕ) : ℝ) = 1 := by
    have := congr_arg (Int.cast : ℤ → ℝ) h_part1
    push_cast at this
    exact this
  set S : ℝ := ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) / (n : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h_diff : (N : ℝ) * S - 1 =
      ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * ((N : ℝ) / (n : ℝ) - ((N / n : ℕ) : ℝ)) := by
    have hNS : (N : ℝ) * S = ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * ((N : ℝ) / (n : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hNS, ← h_part1_real, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  have h_term_one : ((moebius 1 : ℤ) : ℝ) * ((N : ℝ) / ((1 : ℕ) : ℝ) - ((N / 1 : ℕ) : ℝ)) = 0 := by
    simp
  have h_diff_erase : (N : ℝ) * S - 1 =
      ∑ n ∈ (Finset.Icc 1 N).erase 1,
        ((moebius n : ℤ) : ℝ) * ((N : ℝ) / (n : ℝ) - ((N / n : ℕ) : ℝ)) := by
    rw [h_diff]
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    rw [← Finset.add_sum_erase _ _ h1, h_term_one, zero_add]
  have h_bound_diff : |(N : ℝ) * S - 1| ≤ (N : ℝ) - 1 := by
    rw [h_diff_erase]
    calc |∑ n ∈ (Finset.Icc 1 N).erase 1,
            ((moebius n : ℤ) : ℝ) * ((N : ℝ) / (n : ℝ) - ((N / n : ℕ) : ℝ))|
        ≤ ∑ n ∈ (Finset.Icc 1 N).erase 1,
            |((moebius n : ℤ) : ℝ) * ((N : ℝ) / (n : ℝ) - ((N / n : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ (Finset.Icc 1 N).erase 1, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn_mem := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hn)
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have h_mu : |((moebius n : ℤ) : ℝ)| ≤ 1 := by
            exact_mod_cast (abs_moebius_le_one (n := n))
          have h_fract_nonneg : 0 ≤ (N : ℝ) / (n : ℝ) - ((N / n : ℕ) : ℝ) := by
            rw [sub_nonneg, le_div_iff₀ hn_pos]
            exact_mod_cast Nat.div_mul_le_self N n
          have h_fract_le : (N : ℝ) / (n : ℝ) - ((N / n : ℕ) : ℝ) ≤ 1 := by
            rw [sub_le_iff_le_add', div_le_iff₀ hn_pos]
            have hlt : N < (N / n + 1) * n := by
              have hdiv := Nat.div_add_mod N n
              have hmod := Nat.mod_lt N (by omega : 0 < n)
              nlinarith
            exact_mod_cast hlt.le
          have h_fract_abs : |(N : ℝ) / (n : ℝ) - ((N / n : ℕ) : ℝ)| ≤ 1 :=
            abs_le.mpr ⟨by linarith, h_fract_le⟩
          rw [abs_mul]
          calc |((moebius n : ℤ) : ℝ)| * |(N : ℝ) / (n : ℝ) - ((N / n : ℕ) : ℝ)|
              ≤ 1 * 1 := mul_le_mul h_mu h_fract_abs (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = ((N - 1 : ℕ) : ℝ) := by
          have h1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem h1, Nat.card_Icc]
          simp
      _ = (N : ℝ) - 1 := by
          rw [Nat.cast_sub hN, Nat.cast_one]
  have h_abs_NS : |(N : ℝ) * S| ≤ (N : ℝ) := by
    calc |(N : ℝ) * S| = |((N : ℝ) * S - 1) + 1| := by ring_nf
      _ ≤ |(N : ℝ) * S - 1| + |(1 : ℝ)| := abs_add_le _ _
      _ ≤ ((N : ℝ) - 1) + 1 := by linarith [abs_one (α := ℝ)]
      _ = (N : ℝ) := by ring
  rw [abs_mul, abs_of_pos hN_pos] at h_abs_NS
  exact le_of_mul_le_mul_left (by simpa using h_abs_NS) hN_pos
