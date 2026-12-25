import OMAStatements.S_mo_464089

open OMA.S_mo_464089

theorem OMA.solution : type_of% @OMA.S_mo_464089.main := by
  intro V W _ _ _ _ _ _ ks dim inj n R lower
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim (f := ks)).mp inj
  constructor
  · intro x y e
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have h : ks (x i) + R x i = ks (y i) + R y i := congrFun e i
      rw [lower i x y ih] at h
      exact inj (add_right_cancel h)
  · intro y
    have lifts (k : ℕ) : ∃ x : Fin n → V, ∀ i : Fin n, i.val < k → ks (x i) + R x i = y i := by
      induction k with
      | zero => exact ⟨0, by intro i h; omega⟩
      | succ k ih =>
        obtain ⟨x, hx⟩ := ih
        by_cases hk : k < n
        · let j : Fin n := ⟨k, hk⟩
          obtain ⟨v,hv⟩ := surj (y j - R x j)
          let z := Function.update x j v
          have same (i : Fin n) (hi : i.val < k) : z i = x i :=
            Function.update_of_ne (show i ≠ j by intro e; subst i; exact lt_irrefl _ hi) _ _
          refine ⟨z, ?_⟩
          intro i hi
          have r : R z i = R x i := lower i z x (by intro l hl; exact same l (by omega))
          rw [r]
          by_cases e : i = j
          · subst i
            have zj : z j = v := Function.update_self _ _ _
            rw [zj, hv, sub_add_cancel]
          · have hlt : i.val < k := by
              have : i.val ≠ k := fun he => e (Fin.ext he)
              omega
            rw [same i hlt, hx i hlt]
        · exact ⟨x, fun i _ => hx i (by omega)⟩
    obtain ⟨x,hx⟩ := lifts n
    exact ⟨x, funext fun i => hx i i.isLt⟩
