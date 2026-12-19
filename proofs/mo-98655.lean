import OMAStatements.S_mo_98655

open Set MeasureTheory ProbabilityTheory OMA.S_mo_98655
open scoped ENNReal

namespace OMA_Helpers

lemma pool_le {α : Type*} (s : Finset α) (f : α → ℕ) (p : α → ℝ) (q : ℝ)
    (hf : ∀ a ∈ s, 0 < f a) (hp : ∀ a, 0 < p a) (hq : ∑ a ∈ s, p a ≤ q) :
    term (∑ a ∈ s, f a) q ≤ ∑ a ∈ s, term (f a) (p a) := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h, term]
  let N := ∑ a ∈ s, (f a : ℝ)
  have hn : 0 < N := Finset.sum_pos (fun a ha => by exact_mod_cast hf a ha) h
  have hq' := lt_of_lt_of_le (Finset.sum_pos (fun a _ => hp a) h) hq
  let r := N / q
  have hr : 0 < r := div_pos hn hq'
  have key : ∀ a ∈ s, (f a : ℝ) * Real.log r + (f a - r * p a) ≤ term (f a) (p a) := by
    intro a ha
    have hx : (0 : ℝ) < f a := by exact_mod_cast hf a ha
    have hy := hp a
    have hd := div_pos hx hy
    have ht := Real.one_sub_inv_le_log_of_pos (div_pos hd hr)
    rw [Real.log_div hd.ne' hr.ne', inv_div, div_div_eq_mul_div] at ht
    have he : (f a : ℝ) * (1 - r * p a / f a) = f a - r * p a := by field_simp
    unfold term
    linarith [mul_le_mul_of_nonneg_left ht hx.le]
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hs
  have he : r * q = N := div_mul_cancel₀ _ hq'.ne'
  have hb : r * ∑ a ∈ s, p a ≤ N := (mul_le_mul_of_nonneg_left hq hr.le).trans_eq he
  unfold term at *
  rw [Nat.cast_sum]
  exact le_trans (le_add_of_nonneg_right (sub_nonneg.mpr hb)) hs

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_98655.main := by
  intro α inst dc ms sc μ hμ F n z hp P L E U
  have split (x : Fin n → α) : full μ x =
      (∑ a ∈ (used x).filter (fun a => a ∈ F), term (frequency x a) (μ.real {a})) +
      ∑ a ∈ discarded F x, term (frequency x a) (μ.real {a}) := by
    exact (Finset.sum_filter_add_sum_filter_not (used x) (fun a => a ∈ F)
      (fun a => term (frequency x a) (μ.real {a}))).symm
  refine ⟨measure_mono ?_, le_trans (measure_mono ?_) (measure_union_le L U),
    le_trans (measure_mono (show U ⊆ outside n F from sdiff_subset)) ?_⟩
  · intro x hx
    change z ≤ full μ x
    rw [split]
    refine le_trans (show z ≤ pooled μ F x from hx) (add_le_add le_rfl ?_)
    apply OMA_Helpers.pool_le _ _ _ _ _ hp
    · rw [sum_measureReal_singleton]
      refine measureReal_mono ?_
      intro a ha
      exact (Finset.mem_filter.mp ha).2
    · intro a ha
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).1
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  · intro x hx
    by_cases hl : x ∈ L
    · exact Or.inl hl
    refine Or.inr ⟨?_, hl⟩
    intro hi
    have hd : discarded F x = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨hu, hn⟩ := Finset.mem_filter.mp ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      exact hn (hi i (mem_univ i))
    apply hl
    change z ≤ pooled μ F x
    change z ≤ full μ x at hx
    rw [split, hd] at hx
    simpa [pooled, hd, term] using hx
  · dsimp [outside, P]
    rw [prob_compl_eq_one_sub, Measure.pi_pi]
    · simp
    · exact (Set.to_countable _).measurableSet
