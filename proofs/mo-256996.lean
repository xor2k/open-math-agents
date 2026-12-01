import OMAStatements.S_mo_256996

namespace OMA.S_mo_256996

private def lagPrefix (e : ℕ → ℤ) (d k : ℕ) : ℤ :=
  (Finset.range k).sum fun i => e i * e (i + d)

private theorem lagPrefix_succ (e : ℕ → ℤ) (d k : ℕ) :
    lagPrefix e d (k + 1) = lagPrefix e d k + e k * e (k + d) :=
  Finset.sum_range_succ _ _

/-- The scan stores the current prefix sum and the attained extrema of all prefixes so far. -/
private theorem scan_spec (e : ℕ → ℤ) (d k : ℕ) :
    (scan e d k).1 = lagPrefix e d k ∧
    (∀ i ≤ k, (scan e d k).2.1 ≤ lagPrefix e d i ∧
      lagPrefix e d i ≤ (scan e d k).2.2) ∧
    (∃ i ≤ k, lagPrefix e d i = (scan e d k).2.1) ∧
    (∃ i ≤ k, lagPrefix e d i = (scan e d k).2.2) := by
  induction k with
  | zero =>
    simp [scan, lagPrefix]
  | succ k ih =>
    rcases ih with ⟨hs, hbounds, ⟨i, hik, hlo⟩, ⟨j, hjk, hhi⟩⟩
    rcases h : scan e d k with ⟨s, lo, hi⟩
    simp only [h] at hs hbounds hlo hhi
    simp only [scan, h, hs, ← lagPrefix_succ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      rcases Nat.eq_or_lt_of_le ha with rfl | ha
      · exact ⟨min_le_right .., le_max_right ..⟩
      · obtain ⟨hl, hh⟩ := hbounds a (Nat.le_of_lt_succ ha)
        exact ⟨(min_le_left ..).trans hl, hh.trans (le_max_left ..)⟩
    · by_cases hmin : lo ≤ lagPrefix e d (k + 1)
      · exact ⟨i, Nat.le_succ_of_le hik, by rwa [min_eq_left hmin]⟩
      · exact ⟨k + 1, le_rfl, (min_eq_right (le_of_not_ge hmin)).symm⟩
    · by_cases hmax : lagPrefix e d (k + 1) ≤ hi
      · exact ⟨j, Nat.le_succ_of_le hjk, by rwa [max_eq_left hmax]⟩
      · exact ⟨k + 1, le_rfl, (max_eq_right (le_of_not_ge hmax)).symm⟩

private theorem interval_eq_sub (e : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) (m : ℕ) :
    (Finset.range m).sum (fun i => e (i + a) * e (i + b)) =
      lagPrefix e (b - a) (a + m) - lagPrefix e (b - a) a := by
  simp only [lagPrefix]
  rw [Finset.sum_range_add, add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm a i, Nat.add_assoc, Nat.add_sub_of_le hab]

/-- Two distinct ordered prefix endpoints give an admissible interval at lag `d`. -/
private theorem prefix_gap_le_brute (N : ℕ) (e : ℕ → ℤ) {d a b : ℕ}
    (hd : 0 < d) (hab : a < b) (hb : b ≤ N - d) :
    (lagPrefix e d b - lagPrefix e d a).natAbs ≤ brute N e := by
  have hinterval := interval_eq_sub e (a := a) (b := a + d) (by omega) (b - a)
  rw [Nat.add_sub_cancel_left, Nat.add_sub_of_le (Nat.le_of_lt hab)] at hinterval
  unfold brute
  apply Finset.le_sup_of_le (b := a + d) (Finset.mem_range.mpr (by omega))
  apply Finset.le_sup_of_le (b := a) (Finset.mem_range.mpr (by omega))
  apply Finset.le_sup_of_le (b := b - a) (Finset.mem_range.mpr (by omega))
  rw [hinterval]

private theorem brute_eq_fast (N : ℕ) (e : ℕ → ℤ) : brute N e = fast N e := by
  unfold fast
  apply le_antisymm
  · unfold brute
    apply Finset.sup_le
    intro b hb
    apply Finset.sup_le
    intro a ha
    apply Finset.sup_le
    intro m hm
    simp only [Finset.mem_range] at hb ha hm
    let d := b - a
    have hd : d - 1 + 1 = d := by omega
    have hj : d - 1 < N := by omega
    have hstart : a ≤ N - d := by omega
    have hend : a + m ≤ N - d := by omega
    apply Finset.le_sup_of_le (b := d - 1) (Finset.mem_range.mpr hj)
    rw [interval_eq_sub e (Nat.le_of_lt ha)]
    change (lagPrefix e d (a + m) - lagPrefix e d a).natAbs ≤
      ((scan e (d - 1 + 1) (N - (d - 1 + 1))).2.2 -
        (scan e (d - 1 + 1) (N - (d - 1 + 1))).2.1).toNat
    rw [hd]
    have hbounds := (scan_spec e d (N - d)).2.1
    obtain ⟨hl, hh⟩ := hbounds a hstart
    obtain ⟨hl', hh'⟩ := hbounds (a + m) hend
    omega
  · apply Finset.sup_le
    intro j _
    let d := j + 1
    change ((scan e d (N - d)).2.2 - (scan e d (N - d)).2.1).toNat ≤ brute N e
    obtain ⟨_, _, ⟨a, ha, hlo⟩, ⟨b, hb, hhi⟩⟩ := scan_spec e d (N - d)
    rw [← hlo, ← hhi]
    have hd : 0 < d := Nat.succ_pos j
    rcases Nat.lt_trichotomy a b with hab | rfl | hba
    · have hgap := prefix_gap_le_brute N e hd hab hb
      omega
    · simp
    · have hgap := prefix_gap_le_brute N e hd hba ha
      omega

end OMA.S_mo_256996

theorem OMA.solution : type_of% @OMA.S_mo_256996.main :=
  OMA.S_mo_256996.brute_eq_fast
