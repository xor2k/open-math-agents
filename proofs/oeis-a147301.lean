import OMAStatements.S_oeis_a147301
open OMA.S_oeis_a147301

private lemma a147301_score_symm (n m : ℕ) (hm : m ≤ n) :
    score n (n - m) = score n m := by
  have h : n - (n - m) = m := by omega
  unfold score
  rw [h]
  congr 1
  ac_rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a147301.main := by
  intro n hn
  let s := candidates n
  let best := s.sup (score n)
  let t := s.filter (fun m => score n m = best)
  have hs : s.Nonempty := by
    refine ⟨1, ?_⟩
    change 1 ∈ Finset.Icc 1 (n / 2)
    exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image s (score n) hs
  have hsup (m : ℕ) (hm : m ∈ s) : score n m ≤ best :=
    Finset.le_sup (f := score n) hm
  have hkbest : score n k = best := by
    apply le_antisymm (hsup k hk)
    exact Finset.sup_le (fun m hm => hmax m hm)
  have ht : t.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, hkbest⟩⟩
  have ha : a n = t.min' ht := by
    change (if h : t.Nonempty then t.min' h else 0) = t.min' ht
    exact dif_pos ht
  have hamin : a n ∈ t := by
    rw [ha]
    exact Finset.min'_mem t ht
  have ⟨has, habest⟩ := Finset.mem_filter.mp hamin
  have ⟨haone, hahalf⟩ := Finset.mem_Icc.mp has
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro m hm0 hmn
    by_cases hhalf : m ≤ n / 2
    · have hm : m ∈ s := Finset.mem_Icc.mpr ⟨hm0, hhalf⟩
      rw [habest]
      exact hsup m hm
    · have hm : n - m ∈ s := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← a147301_score_symm n m (by omega), habest]
      exact hsup (n - m) hm
  · intro m hm0 _ hscore
    by_cases hhalf : m ≤ n / 2
    · have hm : m ∈ s := Finset.mem_Icc.mpr ⟨hm0, hhalf⟩
      have hmt : m ∈ t := Finset.mem_filter.mpr ⟨hm, hscore.trans habest⟩
      rw [ha]
      exact Finset.min'_le t m hmt
    · omega
