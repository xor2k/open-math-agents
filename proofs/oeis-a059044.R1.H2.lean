import OMAReductions.R_oeis_a059044_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a059044_R1.H2 := by
  intro L _
  let d := L.factorial
  let B := (L - 1) * d
  have hd : 0 < d := Nat.factorial_pos L
  have hterm (i : ℕ) (hi : i < L) : i * d ≤ B :=
    Nat.mul_le_mul_right d (by omega)
  -- Add a fresh prime for each off-progression offset, preserving the old residue.
  have cover (n : ℕ) (hn : n ≤ B + 1) :
      ∃ a M : ℕ, 0 < M ∧ d ∣ M ∧
        (∀ q : ℕ, q.Prime → q ∣ M → ∀ i < L, ¬ q ∣ a + i * d) ∧
        (∀ j < n, ¬ d ∣ j → ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q ∣ a + j) := by
    induction n with
    | zero =>
      refine ⟨1, d, hd, dvd_rfl, ?_, by omega⟩
      intro q hq hqd i _ hdiv
      have hqi : q ∣ i * d := dvd_mul_of_dvd_right hqd i
      exact hq.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_left hqi).mpr hdiv))
    | succ n ih =>
      obtain ⟨a, M, hM, hdM, hadm, hcover⟩ := ih (by omega)
      by_cases hdn : d ∣ n
      · refine ⟨a, M, hM, hdM, hadm, ?_⟩
        intro j hj hjoff
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjn | rfl
        · exact hcover j hjn hjoff
        · exact (hjoff hdn).elim
      obtain ⟨p, hpbound, hp⟩ := Nat.exists_infinite_primes (max B M + 1)
      have hBp : B < p := (le_max_left B M).trans_lt (by omega)
      have hMp : M < p := (le_max_right B M).trans_lt (by omega)
      have hnp : n < p := by omega
      have hcop : p.Coprime M :=
        (hp.coprime_iff_not_dvd).mpr fun h => hMp.not_ge (Nat.le_of_dvd hM h)
      obtain ⟨b, hbM, hbp⟩ := Nat.chineseRemainder hcop.symm a (p - n)
      have hbn : p ∣ b + n := by
        apply ((hbp.add_right n).dvd_iff dvd_rfl).mpr
        rw [Nat.sub_add_cancel hnp.le]
      refine ⟨b, M * p, mul_pos hM hp.pos, hdM.trans (dvd_mul_right M p), ?_, ?_⟩
      · intro q hq hqMp i hi hqbi
        rcases hq.dvd_mul.mp hqMp with hqM | hqp
        · exact hadm q hq hqM i hi (((hbM.add_right (i * d)).dvd_iff hqM).mp hqbi)
        · have hqp' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
          subst q
          have heq : i * d ≡ n [MOD p] :=
            Nat.ModEq.add_left_cancel' b
              ((Nat.modEq_zero_iff_dvd.mpr hqbi).trans
                (Nat.modEq_zero_iff_dvd.mpr hbn).symm)
          have hin := heq.eq_of_lt_of_lt ((hterm i hi).trans_lt hBp) hnp
          exact hdn (hin ▸ dvd_mul_left d i)
      · intro j hj hjoff
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjn | rfl
        · obtain ⟨q, hq, hqM, hqj⟩ := hcover j hjn hjoff
          exact ⟨q, hq, hqM.trans (dvd_mul_right M p),
            ((hbM.add_right j).dvd_iff hqM).mpr hqj⟩
        · exact ⟨p, hp, dvd_mul_left p M, hbn⟩
  obtain ⟨a, M, hM, hdM, hadm, hcover⟩ := cover (B + 1) le_rfl
  refine ⟨a, M, hM, ?_, hadm, ?_⟩
  · intro q hq hqL
    exact (Nat.dvd_factorial hq.pos hqL).trans hdM
  · intro j hj hjoff
    exact hcover j (Nat.lt_succ_of_le hj) hjoff
