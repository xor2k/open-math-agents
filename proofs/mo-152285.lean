import OMAStatements.S_mo_152285

open OMA.S_mo_152285

noncomputable def coneLeftRank {R I J : Type*} [Zero R]
    (m : I → I →₀ R) (g : I → J →₀ R)
    (r : I → ℕ) (q : J → ℕ)
    (hm : ∀ i j, m i j ≠ 0 → r j < r i) (i : I) : ℕ :=
  max ((m i).support.attach.sup fun j => coneLeftRank m g r q hm j.1 + 1)
    ((g i).support.sup fun j => q j + 1)
termination_by r i
decreasing_by exact hm i j.1 (Finsupp.mem_support_iff.mp j.2)

theorem OMA.solution : type_of% @OMA.S_mo_152285.main := by
  classical
  intro R inst A I J s t dM dN f _ _ _ _ _ hM hN
  obtain ⟨r, hr⟩ := hM
  obtain ⟨q, hq⟩ := hN
  let m := fun i => dM (Finsupp.single i 1)
  let g := fun i => f (Finsupp.single i 1)
  let l := coneLeftRank m g r q hr
  refine ⟨Sum.elim l q, ?_⟩
  intro i j h
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have hj : j ∈ (m i).support := by
        apply Finsupp.mem_support_iff.mpr
        simpa [coneCol, m] using h
      change l j < l i
      have hle : l j + 1 ≤ (m i).support.attach.sup (fun k => l k.1 + 1) :=
        Finset.le_sup (f := fun k => l k.1 + 1) (Finset.mem_attach _ ⟨j, hj⟩)
      change l j < coneLeftRank m g r q hr i
      rw [coneLeftRank]
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans hle (le_max_left _ _))
    | inr j =>
      have hj : j ∈ (g i).support := by
        apply Finsupp.mem_support_iff.mpr
        simpa [coneCol, g] using h
      change q j < coneLeftRank m g r q hr i
      rw [coneLeftRank]
      have hle : q j + 1 ≤ (g i).support.sup (fun k => q k + 1) :=
        Finset.le_sup (f := fun k => q k + 1) hj
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans hle (le_max_right _ _))
  | inr i =>
    cases j with
    | inl j => simp [coneCol] at h
    | inr j =>
      exact hq i j (by simpa [coneCol] using h)
