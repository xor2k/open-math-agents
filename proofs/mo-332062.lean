import OMAStatements.S_mo_332062

open OMA.S_mo_332062

private def mo332062Point (q : ENNReal) : lp (fun _ : ℕ => ℝ) q :=
  lp.single q 0 1

private lemma mo332062Point_zero (q : ENNReal) : mo332062Point q 0 = 1 := by
  simp [mo332062Point]

private lemma mo332062Point_ne (q : ENNReal) (i : ℕ) (hi : i ≠ 0) :
    mo332062Point q i = 0 := by
  simp [mo332062Point, hi]

private lemma mo332062Point_norm (q : ENNReal) (hq : 0 < q) :
    ‖mo332062Point q‖ = 1 := by
  unfold mo332062Point
  rw [lp.norm_single]
  · exact norm_one
  · exact hq

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332062.main) := by
  rintro ⟨C, hC, hbound⟩
  let p : lp (fun _ : ℕ => ℝ) 1 := mo332062Point 1
  let b : lp (fun _ : ℕ => ℝ) 2 := mo332062Point 2
  have hp0 : p 0 = 1 := mo332062Point_zero 1
  have hpz (i : ℕ) (hi : i ≠ 0) : p i = 0 := mo332062Point_ne 1 i hi
  have hpnonneg (i : ℕ) : 0 ≤ p i := by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [hp0]
      norm_num
    · simp [hpz i hi]
  have hpanti : Antitone p := by
    intro i j hij
    rcases eq_or_ne j 0 with rfl | hj
    · rw [Nat.eq_zero_of_le_zero hij]
    · rw [hpz j hj]
      exact hpnonneg i
  have hpn : ‖p‖ = 1 := mo332062Point_norm 1 (by norm_num)
  have hbn : ‖b‖ = 1 := mo332062Point_norm 2 (by norm_num)
  have hcut : cutoff p (1 / 2) ≤ 1 := by
    unfold cutoff
    apply Nat.sInf_le
    change (∑' j : ℕ, p (1 + j)) ≤ 1 / 2
    have hz (j : ℕ) : p (1 + j) = 0 := hpz _ (by omega)
    simp [hz]
  have hphi : phi p (1 / 2) = 0 := by
    unfold phi
    have he : Finset.Ico 1 (cutoff p (1 / 2)) = ∅ :=
      Finset.Ico_eq_empty_of_le hcut
    rw [he, Finset.sum_empty, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have hupper (t : ℝ) (ht : 0 ≤ t) : kFunctional p t ≤ t := by
    unfold kFunctional
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro v ⟨a, d, _, rfl⟩
      positivity
    · refine ⟨0, b, ?_, ?_⟩
      · intro i
        change 0 + b i = p i
        rw [zero_add]
        rcases eq_or_ne i 0 with rfl | hi
        · exact (mo332062Point_zero 2).trans hp0.symm
        · exact (mo332062Point_ne 2 i hi).trans (hpz i hi).symm
      · simp [hbn]
  have hlower : 1 ≤ kFunctional p 1 := by
    unfold kFunctional
    apply le_csInf
    · exact ⟨‖p‖ + 1 * ‖(0 : lp (fun _ : ℕ => ℝ) 2)‖, p, 0,
        fun i => by simp, rfl⟩
    · rintro v ⟨a, d, had, rfl⟩
      have ha : ‖a 0‖ ≤ ‖a‖ := lp.norm_apply_le_norm (by norm_num) a 0
      have hd : ‖d 0‖ ≤ ‖d‖ := lp.norm_apply_le_norm (by norm_num) d 0
      have hsum : ‖a 0 + d 0‖ ≤ ‖a 0‖ + ‖d 0‖ := norm_add_le _ _
      rw [had 0, hp0, norm_one] at hsum
      linarith
  have hpsi : (1 / 2 : ℝ) ≤ psi p (1 / 2) := by
    unfold psi
    apply le_csInf
    · refine ⟨1, by norm_num, ?_⟩
      linarith
    · rintro t ⟨ht, hk⟩
      have hu := hupper t ht
      linarith
  have hc := hbound p (1 / 2) hpnonneg hpanti hpn (by norm_num) (by norm_num)
  rw [hphi, mul_zero] at hc
  linarith
