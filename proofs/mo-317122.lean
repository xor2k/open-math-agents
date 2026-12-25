import OMAStatements.S_mo_317122

open OMA.S_mo_317122

theorem OMA.solution : type_of% @OMA.S_mo_317122.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V d adj interior u hharm v hv
    have hcross : ∑ w ∈ adj v, ∑ i : Fin d, 2 * u v i * (u w i - u v i) = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.mul_sum, hharm v hv i, mul_zero]
    calc ∑ w ∈ adj v, (sqNorm (u w) - sqNorm (u v))
        = ∑ w ∈ adj v, ∑ i : Fin d,
            ((u w i - u v i) ^ 2 + 2 * u v i * (u w i - u v i)) := by
          apply Finset.sum_congr rfl
          intro w _
          simp only [sqNorm, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = (∑ w ∈ adj v, ∑ i : Fin d, (u w i - u v i) ^ 2) +
            (∑ w ∈ adj v, ∑ i : Fin d, 2 * u v i * (u w i - u v i)) := by
          simp only [Finset.sum_add_distrib]
      _ = ∑ w ∈ adj v, ∑ i : Fin d, (u w i - u v i) ^ 2 := by
          rw [hcross, add_zero]
  · intro V d adj interior u hharm v hv hmax w hw
    have hboch : ∑ x ∈ adj v, (sqNorm (u x) - sqNorm (u v)) =
        ∑ x ∈ adj v, ∑ i : Fin d, (u x i - u v i) ^ 2 := by
      have hcross : ∑ x ∈ adj v, ∑ i : Fin d, 2 * u v i * (u x i - u v i) = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro i _
        rw [← Finset.mul_sum, hharm v hv i, mul_zero]
      calc ∑ x ∈ adj v, (sqNorm (u x) - sqNorm (u v))
          = ∑ x ∈ adj v, ∑ i : Fin d,
              ((u x i - u v i) ^ 2 + 2 * u v i * (u x i - u v i)) := by
            apply Finset.sum_congr rfl
            intro x _
            simp only [sqNorm, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i _
            ring
        _ = (∑ x ∈ adj v, ∑ i : Fin d, (u x i - u v i) ^ 2) +
              (∑ x ∈ adj v, ∑ i : Fin d, 2 * u v i * (u x i - u v i)) := by
            simp only [Finset.sum_add_distrib]
        _ = ∑ x ∈ adj v, ∑ i : Fin d, (u x i - u v i) ^ 2 := by
            rw [hcross, add_zero]
    have hle0 : ∑ x ∈ adj v, (sqNorm (u x) - sqNorm (u v)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro x hx
      linarith [hmax x hx]
    have hge0 : 0 ≤ ∑ x ∈ adj v, ∑ i : Fin d, (u x i - u v i) ^ 2 := by
      apply Finset.sum_nonneg
      intro x _
      apply Finset.sum_nonneg
      intro i _
      exact sq_nonneg _
    have hzero : ∑ x ∈ adj v, ∑ i : Fin d, (u x i - u v i) ^ 2 = 0 := by
      linarith
    have hw_zero : ∑ i : Fin d, (u w i - u v i) ^ 2 = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
        Finset.sum_nonneg (fun i _ => sq_nonneg _))).mp hzero w hw
    funext i
    have hi_zero : (u w i - u v i) ^ 2 = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hw_zero i
        (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hi_zero]
  · intro V _ _ adj interior u M hharm hreach hbdry v₀
    have hne : (Finset.univ : Finset V).Nonempty := ⟨v₀, Finset.mem_univ v₀⟩
    obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image (Finset.univ : Finset V) u hne
    have hstep : ∀ x y : V, y ∈ adj x → x ∈ interior → u x = u m → u y = u m := by
      intro x y hy hxi hx
      have hle0 : ∑ w ∈ adj x, (u w - u x) = 0 := hharm x hxi
      have hnonpos : ∀ w ∈ adj x, u w - u x ≤ 0 := by
        intro w _
        linarith [hm_max w (Finset.mem_univ w)]
      have hneg_zero : ∑ w ∈ adj x, -(u w - u x) = 0 := by
        rw [Finset.sum_neg_distrib, hle0, neg_zero]
      have hy_zero : -(u y - u x) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun w hw => by linarith [hnonpos w hw])).mp
          hneg_zero y hy
      linarith
    by_cases hmi : m ∈ interior
    · obtain ⟨b, hb_out, hmb⟩ := hreach m hmi
      have hreach_max : ∀ x : V, Relation.ReflTransGen (fun p q => q ∈ adj p) x b →
          u x = u m → b ∉ interior → ∃ c : V, c ∉ interior ∧ u c = u m := by
        intro x hr
        induction hr using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro hx hbo
          exact ⟨b, hbo, hx⟩
        | @head p q hpq _ ih =>
          intro hp hbo
          by_cases hpi : p ∈ interior
          · exact ih (hstep p q hpq hpi hp) hbo
          · exact ⟨p, hpi, hp⟩
      obtain ⟨c, hc_out, hc_eq⟩ := hreach_max m hmb rfl hb_out
      have := hbdry c hc_out
      linarith [hm_max v₀ (Finset.mem_univ v₀)]
    · have := hbdry m hmi
      linarith [hm_max v₀ (Finset.mem_univ v₀)]
