import OMAStatements.S_mo_128672

open OMA.S_mo_128672

private theorem term_strictAntiOn {a : ℝ} (ha : a ≠ 0) :
    StrictAntiOn (fun T => a * Real.exp (a / T)) (Set.Ioi 0) := by
  intro s hs t ht hst
  have hinv : t⁻¹ < s⁻¹ := (inv_lt_inv₀ ht hs).2 hst
  simp only [div_eq_mul_inv]
  rcases lt_or_gt_of_ne ha with h | h
  · exact mul_lt_mul_of_neg_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hinv h)) h
  · exact mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hinv h)) h

private theorem adjacent_bracket {m : ℕ} {f : Fin (m + 2) → ℝ} (hf : Antitone f)
    {C : ℝ} (hlast : f (Fin.last (m + 1)) ≤ C) (hfirst : C ≤ f 0) :
    ∃ j : Fin (m + 1), f j.succ ≤ C ∧ C ≤ f j.castSucc := by
  classical
  let candidates := Finset.univ.filter (fun k => f k ≤ C)
  have hmem {k : Fin (m + 2)} : k ∈ candidates ↔ f k ≤ C := by
    simp [candidates]
  obtain ⟨k, hk, hmin⟩ := candidates.exists_min_image id
    ⟨Fin.last (m + 1), hmem.mpr hlast⟩
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
  · refine ⟨0, ?_, ?_⟩
    · exact (hf (Fin.zero_le _)).trans (hmem.mp hk)
    · simpa only [Fin.castSucc_zero] using hfirst
  · refine ⟨j, hmem.mp hk, le_of_not_ge ?_⟩
    intro hj
    exact (not_le_of_gt Fin.castSucc_lt_succ) (hmin _ (hmem.mpr hj))

theorem OMA.solution : type_of% @OMA.S_mo_128672.main := by
  intro m grid hgrid hmono
  let init : Fin (m + 2) → ℝ := fun _ => 0
  let update (state : Fin (m + 2) → ℝ) (a : ℝ) : Fin (m + 2) → ℝ :=
    fun k => state k + a * Real.exp (a / grid k)
  refine ⟨init, update, ?_⟩
  intro x n C
  have hstate (r : ℕ) (k : Fin (m + 2)) :
      streamState init update x r k = ∑ i ∈ Finset.range r, x i * Real.exp (x i / grid k) := by
    induction r with
    | zero => simp [streamState, init]
    | succ r ih => simp [streamState, update, Finset.sum_range_succ, ih]
  refine ⟨hstate n, ?_⟩
  let f (T : ℝ) := ∑ i ∈ Finset.range n, x i * Real.exp (x i / T)
  have hstate' (k : Fin (m + 2)) : streamState init update x n k = f (grid k) := hstate n k
  simp only [hstate']
  have hterm (a : ℝ) : AntitoneOn (fun T => a * Real.exp (a / T)) (Set.Ioi 0) := by
    by_cases ha : a = 0
    · subst a
      intro s hs t ht hst
      simp
    · exact (term_strictAntiOn ha).antitoneOn
  have hanti : AntitoneOn f (Set.Ioi 0) := by
    intro s hs t ht hst
    exact Finset.sum_le_sum (fun i _ => hterm (x i) hs ht hst)
  have hstrict (hnz : ∃ i < n, x i ≠ 0) : StrictAntiOn f (Set.Ioi 0) := by
    intro s hs t ht hst
    obtain ⟨i, hi, hxi⟩ := hnz
    exact Finset.sum_lt_sum (fun k _ => hterm (x k) hs ht hst.le)
      ⟨i, Finset.mem_range.mpr hi, term_strictAntiOn hxi hs ht hst⟩
  have hcontinuous : ContinuousOn f (Set.Ioi 0) := by
    apply continuousOn_finsetSum
    intro i _
    exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.div continuousOn_id (fun _ ht => ne_of_gt ht)))
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hlast, hfirst⟩
    have hgrid_anti : Antitone (fun k => f (grid k)) :=
      fun i j hij => hanti (hgrid i) (hgrid j) (hmono.monotone hij)
    obtain ⟨j, hjright, hjleft⟩ := adjacent_bracket hgrid_anti hlast hfirst
    have hle : grid j.castSucc ≤ grid j.succ := (hmono Fin.castSucc_lt_succ).le
    have hsub : Set.Icc (grid j.castSucc) (grid j.succ) ⊆ Set.Ioi (0 : ℝ) :=
      fun _ hT => (hgrid j.castSucc).trans_le hT.1
    obtain ⟨T, hT, hroot⟩ := intermediate_value_Icc' hle (hcontinuous.mono hsub)
      (show C ∈ Set.Icc (f (grid j.succ)) (f (grid j.castSucc)) from ⟨hjright, hjleft⟩)
    refine ⟨j, hjright, hjleft, T, hT, hroot, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
    · linarith [hT.1]
    · linarith [hT.2]
    · intro hnz T' hT' hroot'
      exact (hstrict hnz).injOn hT' (hsub hT) (hroot'.trans hroot.symm)
  · intro hC T hT
    exact ne_of_lt ((hanti (hgrid 0) ((hgrid 0).trans_le hT) hT).trans_lt hC)
  · intro hC T hpos hT
    exact ne_of_gt (hC.trans_le (hanti hpos (hgrid _) hT))
