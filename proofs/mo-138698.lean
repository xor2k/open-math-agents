import OMAStatements.S_mo_138698

open OMA.S_mo_138698

theorem OMA.solution : type_of% @OMA.S_mo_138698.main := by
  intro A _ F val hsat n hn φ edge hedge
  let c := cycleMax (show 0 < n by omega) φ
  let r := sInf (Set.range c)
  have hmax (x : Fin n → A) (b : ℝ) :
      c x ≤ b ↔ ∀ i, (φ (x i) (x (finRotate n i)) : ℝ) ≤ b := by
    change cycleMax _ φ x ≤ b ↔ _
    rw [cycleMax, Finset.max'_le_iff]
    simp
  have hnonneg (x : Fin n → A) : 0 ≤ c x := by
    let i : Fin n := ⟨0, by omega⟩
    exact (φ (x i) (x (finRotate n i))).property.1.trans ((hmax x (c x)).mp le_rfl i)
  have hbounded : BddBelow (Set.range c) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hnonneg x
  have hne := Set.range_nonempty c
  -- Repeat the edge conditions with the infimum as their common bound.
  let index (k : ℕ) : Fin n := ⟨k % n, Nat.mod_lt _ (by omega)⟩
  have happ (s : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ x : Fin n → A, ∀ k ∈ s, (val (edge (index k)) x : ℝ) ≤ r + ε := by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right r hε)
    refine ⟨x, fun k _ => ?_⟩
    rw [hedge]
    exact (hmax x _).mp hx.le (index k)
  obtain ⟨x, hx⟩ := hsat n (fun k => edge (index k)) (fun _ => r) happ
  have hmin : c x = r := by
    refine le_antisymm ((hmax x r).mpr ?_) (csInf_le hbounded ⟨x, rfl⟩)
    intro i
    have hi : index (i : ℕ) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simpa only [hi, hedge] using hx (i : ℕ)
  have hgap : (¬ ∃ y : Fin n → A, ∀ i, (φ (y i) (y (finRotate n i)) : ℝ) = 0) ↔
      0 < r := by
    constructor
    · intro h
      refine lt_of_le_of_ne ((hnonneg x).trans_eq hmin) ?_
      intro hz
      have hzero := (hmax x 0).mp (hmin.trans hz.symm).le
      exact h ⟨x, fun i => le_antisymm (hzero i) (φ (x i) (x (finRotate n i))).property.1⟩
    · rintro h ⟨y, hy⟩
      have hle : r ≤ c y := csInf_le hbounded ⟨y, rfl⟩
      exact (not_lt_of_ge (hle.trans ((hmax y 0).mpr fun i => (hy i).le))) h
  exact exists_congr fun _ => and_congr_right fun _ => hgap
