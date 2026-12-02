import OMAStatements.S_mo_332991
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332991.main := by
  intro d n
  refine ⟨⟨fun _ l => EuclideanSpace.single l 1, ?_⟩, ?_⟩
  · intro v v' h
    funext i
    ext l
    have := h i l
    simpa [EuclideanSpace.inner_single_left] using this
  · intro k hk q
    obtain ⟨i, hi⟩ : ∃ i, k i < d := by
      by_contra h
      push Not at h
      have : n * d ≤ ∑ i, k i := by
        calc n * d = ∑ _i : Fin n, d := by simp [mul_comm]
          _ ≤ _ := Finset.sum_le_sum (fun i _ => h i)
      omega
    set K := Submodule.span ℝ (Set.range (q i))
    have hK : Module.finrank ℝ K < d := by
      calc Module.finrank ℝ K ≤ Fintype.card (Fin (k i)) := finrank_range_le_card _
        _ < d := by simpa using hi
    have hKo : Kᗮ ≠ ⊥ := by
      intro h
      have := K.finrank_add_finrank_orthogonal
      rw [h] at this
      simp at this
      omega
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKo
    set W := (ℝ ∙ w)ᗮ
    have hwW : w ∉ W := by
      intro h
      have := Submodule.mem_orthogonal_singleton_iff_inner_right.mp h
      simp_all
    refine ⟨i, W, fun h => hwW (h ▸ Submodule.mem_top), W.reflection, ?_⟩
    intro v hn hinj hvi hne
    have hR : W.reflection (v i) ≠ v i := fun h => hvi ((W.reflection_eq_self_iff _).mp h)
    refine ⟨Function.update v i (W.reflection (v i)), ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases h : j = i
      · subst h; simp [hn]
      · simp [h, hn]
    · intro a b hab
      by_cases ha : a = i <;> by_cases hb : b = i
      · rw [ha, hb]
      · subst ha; simp [hb] at hab; exact absurd hab.symm (hne b hb)
      · subst hb; simp [ha] at hab; exact absurd hab (hne a ha)
      · simp [ha, hb] at hab; exact hinj hab
    · intro h
      apply hR
      have := congrFun h i
      simpa using this
    · intro j l
      by_cases h : j = i
      · subst h
        simp only [Function.update_self]
        have hq : q j l ∈ W := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
          have := (Submodule.mem_orthogonal K w).mp hw _ (Submodule.subset_span ⟨l, rfl⟩)
          rw [real_inner_comm]; exact this
        conv_lhs => rw [← (W.reflection_eq_self_iff _).mpr hq]
        exact (W.reflection).inner_map_map _ _
      · simp [h]
