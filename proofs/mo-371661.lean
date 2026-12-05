import OMAStatements.S_mo_371661
import Mathlib

open OMA.S_mo_371661

lemma OMA.mo_371661_two_maxima {α K : Type*} [NormedField K] [IsUltrametricDist K]
    (b : α → K) (hsum : HasSum b 0) {u : α} (hu : b u ≠ 0) :
    ∃ i k, i ≠ k ∧ 0 < ‖b i‖ ∧ ‖b i‖ = ‖b k‖ ∧ ∀ j, ‖b j‖ ≤ ‖b i‖ := by
  classical
  have hsub {v w : K} {r : ℝ} (hv : ‖v‖ < r) (hw : ‖w‖ < r) : ‖v - w‖ < r := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max v (-w)).trans_lt (max_lt hv ?_)
    simpa only [norm_neg] using hw
  have huPos : 0 < ‖b u‖ := norm_pos_iff.mpr hu
  have hlim : Filter.Tendsto (fun s : Finset α => ∑ j ∈ s, b j)
      Filter.atTop (nhds (0 : K)) := hsum
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hlim ‖b u‖ huPos
  have hsmall (v : Finset α) (hv : s ≤ v) : ‖∑ j ∈ v, b j‖ < ‖b u‖ := by
    simpa only [dist_zero_right] using hs v hv
  let t : Finset α := insert u s
  have hut : u ∈ t := Finset.mem_insert_self u s
  have hst : s ≤ t := by
    intro j hj
    exact Finset.mem_insert_of_mem hj
  obtain ⟨i, hit, hmax⟩ := Finset.exists_max_image t (fun j => ‖b j‖) ⟨u, hut⟩
  have hui : ‖b u‖ ≤ ‖b i‖ := hmax u hut
  have hi : 0 < ‖b i‖ := huPos.trans_le hui
  have hglobal (j : α) : ‖b j‖ ≤ ‖b i‖ := by
    by_cases hj : j ∈ t
    · exact hmax j hj
    · have hstj : s ≤ insert j t := by
        intro l hl
        exact Finset.mem_insert_of_mem (hst hl)
      have hdiff : ‖(∑ l ∈ insert j t, b l) - (∑ l ∈ t, b l)‖ < ‖b u‖ :=
        hsub (hsmall _ hstj) (hsmall _ hst)
      rw [Finset.sum_insert hj, add_sub_cancel_right] at hdiff
      exact hdiff.le.trans hui
  have hpartner : ∃ k, i ≠ k ∧ ‖b i‖ = ‖b k‖ := by
    by_contra h
    have hrest : ‖∑ j ∈ t.erase i, b j‖ < ‖b i‖ := by
      refine Finset.sum_induction b (fun v : K => ‖v‖ < ‖b i‖) ?_ ?_ ?_
      · intro v w hv hw
        exact (IsUltrametricDist.norm_add_le_max v w).trans_lt (max_lt hv hw)
      · simpa only [norm_zero] using hi
      · intro j hj
        exact lt_of_le_of_ne (hglobal j) fun he =>
          h ⟨j, (Finset.ne_of_mem_erase hj).symm, he.symm⟩
    have hdiff : ‖(∑ j ∈ t, b j) - (∑ j ∈ t.erase i, b j)‖ < ‖b i‖ :=
      hsub ((hsmall t hst).trans_le hui) hrest
    rw [← Finset.add_sum_erase t b hit, add_sub_cancel_right] at hdiff
    exact (lt_irrefl _) hdiff
  obtain ⟨k, hik, he⟩ := hpartner
  exact ⟨i, k, hik, hi, he, hglobal⟩

theorem OMA.solution : type_of% @OMA.S_mo_371661.main := by
  intro K _ _ n _ a x ha hx hsum
  let b (i : Index n) : K := a i * ∏ j : Fin n, x j ^ i j
  have hprod (i : Index n) : (∏ j : Fin n, x j ^ i j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hx j)
  have hb (i : Index n) (hi : a i ≠ 0) : b i ≠ 0 :=
    mul_ne_zero hi (hprod i)
  have hcoeff (i : Index n) (hi : b i ≠ 0) : a i ≠ 0 := by
    intro hz
    exact hi (by simp [b, hz])
  obtain ⟨u, hu⟩ := ha
  obtain ⟨i, k, hik, hi, he, hmax⟩ := OMA.mo_371661_two_maxima b hsum (hb u hu)
  have hk : 0 < ‖b k‖ := he ▸ hi
  have hai : a i ≠ 0 := hcoeff i (norm_pos_iff.mp hi)
  have hak : a k ≠ 0 := hcoeff k (norm_pos_iff.mp hk)
  have hlevel (t : Index n) (ht : a t ≠ 0) :
      level (height ∘ x) (liftPt a t) = -Real.log ‖b t‖ := by
    change -Real.log ‖a t‖ + (∑ j : Fin n, (t j : ℝ) * (-Real.log ‖x j‖)) =
      -Real.log ‖a t * (∏ j : Fin n, x j ^ t j)‖
    have hlog :
        Real.log (∏ j : Fin n, ‖x j ^ t j‖) =
          ∑ j : Fin n, Real.log ‖x j ^ t j‖ :=
      Real.log_prod (fun j _ => norm_ne_zero_iff.mpr (pow_ne_zero _ (hx j)))
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ht)
      (norm_ne_zero_iff.mpr (hprod t)), norm_prod, hlog]
    simp only [norm_pow, Real.log_pow, mul_neg, Finset.sum_neg_distrib] <;> ring
  refine ⟨i, k, hik, hai, hak, ?_, ?_⟩
  · rw [hlevel i hai, hlevel k hak, he]
  · intro t ht
    rw [hlevel t ht, hlevel i hai]
    exact neg_le_neg (Real.log_le_log (norm_pos_iff.mpr (hb t ht)) (hmax t))
