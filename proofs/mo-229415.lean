import OMAStatements.S_mo_229415

namespace OMA.Helper

open Classical in
private noncomputable def maxVal (g : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => g 1 x
  | 1, x => g 1 x
  | m + 2, x => max (maxVal g (m + 1) x) (g (m + 2) x)

open Classical in
private noncomputable def maxIdx (g : ℕ → ℝ → ℝ) : ℕ → ℝ → ℕ
  | 0, _ => 1
  | 1, _ => 1
  | m + 2, x =>
    if maxVal g (m + 1) x < g (m + 2) x then m + 2 else maxIdx g (m + 1) x

private lemma measurable_maxVal (g : ℕ → ℝ → ℝ) (hg : ∀ N, Measurable (g N)) :
    ∀ m, Measurable (maxVal g m)
  | 0 => hg 1
  | 1 => hg 1
  | m + 2 => (measurable_maxVal g hg (m + 1)).max (hg (m + 2))

open Classical in
private lemma measurable_maxIdx (g : ℕ → ℝ → ℝ) (hg : ∀ N, Measurable (g N)) :
    ∀ m, Measurable (maxIdx g m)
  | 0 => measurable_const
  | 1 => measurable_const
  | m + 2 =>
    Measurable.ite
      (measurableSet_lt (measurable_maxVal g hg (m + 1)) (hg (m + 2)))
      measurable_const
      (measurable_maxIdx g hg (m + 1))

open Classical in
private lemma maxIdx_spec (g : ℕ → ℝ → ℝ) :
    ∀ (m : ℕ) (x : ℝ),
      1 ≤ maxIdx g (m + 1) x ∧
      maxIdx g (m + 1) x ≤ m + 1 ∧
      g (maxIdx g (m + 1) x) x = maxVal g (m + 1) x ∧
      ∀ N, 1 ≤ N → N ≤ m + 1 → g N x ≤ maxVal g (m + 1) x
  | 0, x => by
    refine ⟨le_rfl, le_rfl, rfl, fun N hN1 hN2 => ?_⟩
    have : N = 1 := Nat.le_antisymm hN2 hN1
    subst this
    exact le_rfl
  | m + 1, x => by
    rcases maxIdx_spec g m x with ⟨h1, h2, h3, h4⟩
    dsimp only [maxIdx, maxVal]
    split_ifs with hlt
    · refine ⟨by omega, le_rfl, ?_, fun N hN1 hN2 => ?_⟩
      · exact (max_eq_right hlt.le).symm
      · rcases Nat.eq_or_lt_of_le hN2 with rfl | hltN
        · exact le_max_right _ _
        · exact le_trans (h4 N hN1 (Nat.lt_succ_iff.mp hltN)) (le_max_left _ _)
    · have hle : g (m + 2) x ≤ maxVal g (m + 1) x := not_lt.mp hlt
      refine ⟨h1, Nat.le_succ_of_le h2, ?_, fun N hN1 hN2 => ?_⟩
      · rw [h3, max_eq_left hle]
      · rcases Nat.eq_or_lt_of_le hN2 with rfl | hltN
        · exact le_max_right _ _
        · exact le_trans (h4 N hN1 (Nat.lt_succ_iff.mp hltN)) (le_max_left _ _)

private lemma measurable_norm_fourierPartialSum (c : ℤ → ℂ) (N : ℕ) :
    Measurable (fun x : ℝ => ‖OMA.S_mo_229415.fourierPartialSum c N x‖) := by
  refine Continuous.measurable ?_
  unfold OMA.S_mo_229415.fourierPartialSum
  continuity

end OMA.Helper

theorem OMA.solution : type_of% @OMA.S_mo_229415.main := by
  intro c M hM
  let g : ℕ → ℝ → ℝ := fun N x => ‖OMA.S_mo_229415.fourierPartialSum c N x‖
  have hg : ∀ N, Measurable (g N) := fun N => OMA.Helper.measurable_norm_fourierPartialSum c N
  refine ⟨OMA.Helper.maxIdx g M, OMA.Helper.measurable_maxIdx g hg M, fun x => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  rcases OMA.Helper.maxIdx_spec g m x with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, fun N hN1 hN2 => ?_⟩
  change g N x ≤ g (OMA.Helper.maxIdx g (m + 1) x) x
  rw [h3]
  exact h4 N hN1 hN2
