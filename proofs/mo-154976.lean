import OMAStatements.S_mo_154976
open OMA.S_mo_154976

theorem OMA.solution : type_of% @OMA.S_mo_154976.main := by
  intro X _ _ _ _ T hT
  let N : X → ℝ := fun x => ∑' k : ℕ, ‖(T ^ k) x‖
  have hs (x : X) : Summable (fun k : ℕ => ‖(T ^ k) x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => (T ^ k).le_opNorm x) (hT.mul_right ‖x‖)
  have hsplit (x : X) : N x = ‖x‖ + N (T x) := by
    have h := (hs x).sum_add_tsum_nat_add 1
    simpa only [N, Finset.sum_range_one, pow_zero, one_apply_eq_self,
      pow_succ, mul_apply_eq_comp] using h.symm
  have hnonneg (x : X) : 0 ≤ N x := tsum_nonneg (fun _ => norm_nonneg _)
  have hsmul (r : ℝ) (x : X) : N (r • x) = |r| * N x := by
    simp only [N, map_smul, norm_smul, Real.norm_eq_abs, tsum_mul_left]
  have hadd (x y : X) : N (x + y) ≤ N x + N y := by
    unfold N
    rw [← (hs x).tsum_add (hs y)]
    exact Summable.tsum_le_tsum
      (fun k => by simpa only [map_add] using norm_add_le ((T ^ k) x) ((T ^ k) y))
      (hs (x + y)) ((hs x).add (hs y))
  refine ⟨N, ∑' k : ℕ, ‖T ^ k‖, ?_, hsmul, hadd, ?_, ?_⟩
  · intro x
    constructor
    · rw [hsplit x]
      exact le_add_of_nonneg_right (hnonneg (T x))
    · unfold N
      rw [← (hT.tsum_mul_right ‖x‖)]
      exact Summable.tsum_le_tsum (fun k => (T ^ k).le_opNorm x)
        (hs x) (hT.mul_right ‖x‖)
  · intro x y hx hy hxy
    have hzero : N 0 = 0 := by simp [N]
    have hx0 : x ≠ 0 := by
      intro he
      rw [he, hzero] at hx
      exact zero_ne_one hx
    have hy0 : y ≠ 0 := by
      intro he
      rw [he, hzero] at hy
      exact zero_ne_one hy
    have hray : ¬ SameRay ℝ x y := by
      intro hr
      obtain ⟨r, hr, he⟩ := hr.exists_pos_left hx0 hy0
      have hr1 : r = 1 := by
        simpa [hsmul, hx, abs_of_pos hr] using (congrArg N he).trans hy
      exact hxy (by simpa [hr1] using he)
    have hhead := norm_add_lt_of_not_sameRay hray
    have htail : N (T (x + y)) ≤ N (T x) + N (T y) := by
      rw [map_add]
      exact hadd _ _
    have hlt : N (x + y) < N x + N y := by
      rw [hsplit (x + y), hsplit x, hsplit y]
      linarith
    rw [hsmul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  · intro x
    rw [hsplit x]
    exact le_add_of_nonneg_left (norm_nonneg x)
