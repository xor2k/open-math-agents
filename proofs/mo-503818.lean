import OMAStatements.S_mo_503818

theorem OMA.solution : type_of% @OMA.S_mo_503818.main := by
  intro n
  refine ⟨?_, ?_⟩
  · rintro Q ⟨c, hc, hQ⟩ N
    obtain ⟨M, hM⟩ := exists_nat_gt (N / c)
    apply Set.Finite.subset
      (Set.finite_Icc (fun _ : Fin n => -(M : ℤ)) (fun _ : Fin n => (M : ℤ)))
    intro l hl
    have hsum : ∑ i, ((l i : ℚ)) ^ 2 ≤ N / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact (hQ l).trans hl
    have hi : ∀ i, |l i| ≤ (M : ℤ) := by
      intro i
      have h1 : ((l i : ℚ)) ^ 2 ≤ ∑ j, ((l j : ℚ)) ^ 2 :=
        Finset.single_le_sum (f := fun j => ((l j : ℚ)) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have h2 : (|l i| : ℤ) ≤ (l i) ^ 2 := by
        have h0 : 0 ≤ |l i| := abs_nonneg (l i)
        have hc : |l i| = 0 ∨ 1 ≤ |l i| := by omega
        rw [← sq_abs]
        rcases hc with hc | hc
        · rw [hc]; norm_num
        · nlinarith
      have h3 : ((|l i| : ℤ) : ℚ) ≤ ((l i : ℚ)) ^ 2 := by exact_mod_cast h2
      have h4 : ((|l i| : ℤ) : ℚ) < (M : ℚ) := by linarith
      have h5 : (|l i| : ℤ) < (M : ℤ) := by exact_mod_cast h4
      exact h5.le
    exact ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩
  · intro d hd
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, one_pos, fun l => by simp⟩
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
      refine ⟨d i0, hd i0, fun l => ?_⟩
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hmin i (Finset.mem_univ i)) (sq_nonneg _)
