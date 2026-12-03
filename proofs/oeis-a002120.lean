import OMAStatements.S_oeis_a002120

open OMA.S_oeis_a002120

def omaA002120Seq (n : ℕ) : ℤ :=
  if h : 2 < n then
    (if Nat.Prime n then (-1 : ℤ) ^ (n + 1) * n else 0) -
      omaA002120Seq (n - 2) +
        (∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q),
          if hq : q < n ∧ 3 ≤ q then omaA002120Seq (n - q) else 0)
  else if n = 2 then -2 else 0
termination_by n
decreasing_by all_goals omega

lemma omaA002120Seq_step (n : ℕ) (hn : 2 < n) :
    omaA002120Seq n =
      (if Nat.Prime n then (-1 : ℤ) ^ (n + 1) * n else 0) -
        omaA002120Seq (n - 2) +
          (∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q),
            omaA002120Seq (n - q)) := by
  have hsum :
      (∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q),
        if hq : q < n ∧ 3 ≤ q then omaA002120Seq (n - q) else 0) =
      (∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q),
        omaA002120Seq (n - q)) := by
    apply Finset.sum_congr rfl
    intro q hq
    have hmem := Finset.mem_filter.mp hq
    have hbounds : q < n ∧ 3 ≤ q :=
      ⟨Finset.mem_range.mp hmem.1, hmem.2.2⟩
    simp only [dif_pos hbounds, if_pos hbounds]
  conv_lhs => rw [omaA002120Seq]
  simp only [dif_pos hn, if_pos hn, hsum]

lemma omaA002120Seq_spec : IsA002120 omaA002120Seq := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [omaA002120Seq] <;> norm_num
  · rw [omaA002120Seq] <;> norm_num
  · rw [omaA002120Seq] <;> norm_num
  · intro n hn
    have hstep := omaA002120Seq_step n hn
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a002120.main := by
  refine ⟨omaA002120Seq, omaA002120Seq_spec, ?_⟩
  intro a ha
  funext n
  refine Nat.strongRecOn (motive := fun k => a k = omaA002120Seq k) n ?_
  intro k ih
  by_cases hk : 2 < k
  · have hprev : a (k - 2) = omaA002120Seq (k - 2) :=
      ih (k - 2) (by omega)
    have hsum :
        (∑ q ∈ (Finset.range k).filter (fun q => Nat.Prime q ∧ 3 ≤ q),
          a (k - q)) =
        (∑ q ∈ (Finset.range k).filter (fun q => Nat.Prime q ∧ 3 ≤ q),
          omaA002120Seq (k - q)) := by
      apply Finset.sum_congr rfl
      intro q hq
      have hq₃ : 3 ≤ q := (Finset.mem_filter.mp hq).2.2
      exact ih (k - q) (by omega)
    have ha_step := ha.2.2.2 k hk
    have hseq_step := omaA002120Seq_spec.2.2.2 k hk
    rw [hprev, hsum] at ha_step
    omega
  · have hsmall : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hsmall with rfl | rfl | rfl
    · exact ha.1.trans omaA002120Seq_spec.1.symm
    · exact ha.2.1.trans omaA002120Seq_spec.2.1.symm
    · exact ha.2.2.1.trans omaA002120Seq_spec.2.2.1.symm
