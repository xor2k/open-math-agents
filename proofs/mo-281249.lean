import OMAStatements.S_mo_281249
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_281249.main := by
  rintro ⟨E, hadd, -, hb⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (E (fun n => (2:ℝ≥0)^(n+1)) 0)
  set aN : ℕ → ℝ≥0 := fun n => if n < N then 2^(n+1) else 0 with haN
  set rN : ℕ → ℝ≥0 := fun n => if n < N then 0 else 2^(n+1) with hrN
  have hsum : (fun n => (2:ℝ≥0)^(n+1)) = aN + rN := by
    funext n; simp only [aN, rN, Pi.add_apply]; split_ifs <;> simp
  have hbd : ∃ C : ℝ≥0, ∀ n, aN n ≤ C := ⟨2^N, fun n => by
    simp only [aN]; split_ifs with h
    · exact pow_le_pow_right₀ (by norm_num) h
    · exact bot_le⟩
  have htr : OMA.S_mo_281249.trace aN = N := by
    unfold OMA.S_mo_281249.trace
    rw [tsum_eq_sum (s := Finset.range N)]
    · rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ≥0))]
      · simp
      · intro n hn
        rw [Finset.mem_range] at hn
        simp only [aN, if_pos hn]
        rw [← mul_pow]; simp
    · intro n hn
      rw [Finset.mem_range] at hn
      simp [aN, hn]
  have h1 := congrFun (hadd aN rN) 0
  rw [← hsum, Pi.add_apply, hb aN hbd] at h1
  simp only at h1
  rw [htr] at h1
  have : (N:ℝ≥0) ≤ E (fun n => (2:ℝ≥0)^(n+1)) 0 := by rw [h1]; exact le_self_add
  exact absurd hN (not_lt.mpr this)
