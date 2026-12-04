import OMAStatements.S_mo_169010

open OMA.S_mo_169010

theorem OMA.solution : type_of% @OMA.S_mo_169010.main := by
  intro A _ _ hcard
  have payoff_eq (p : A → ℝ) (b : A) : payoff p b = p b := by
    simp [payoff, mul_ite]
  have optimal (b : A) : ∃ q : A → ℝ, IsPolicy q ∧ payoff q b = 1 ∧
      ∀ p : A → ℝ, IsPolicy p → payoff p b ≤ payoff q b := by
    let q : A → ℝ := fun a => if a = b then 1 else 0
    have hq : IsPolicy q := by
      constructor
      · intro a
        dsimp [q]
        split <;> norm_num
      · simp [q]
    have hqb : payoff q b = 1 := by
      simp [payoff_eq, q]
    refine ⟨q, hq, hqb, ?_⟩
    intro p hp
    rw [hqb, payoff_eq, ← hp.2]
    exact Finset.single_le_sum (fun a _ => hp.1 a) (Finset.mem_univ b)
  refine ⟨optimal, ?_⟩
  rintro ⟨p, hp, hall⟩
  have hnontrivial : Nontrivial A :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  have hlower (x : A) : 1 ≤ p x := by
    obtain ⟨q, hq, hqx, _⟩ := optimal x
    simpa only [hqx, payoff_eq p x] using hall x q hq
  have ha : a ∉ ({b} : Finset A) := by simpa using hab
  have hpair : p a + p b ≤ 1 := by
    calc
      p a + p b = ∑ x ∈ ({a, b} : Finset A), p x := by
        rw [Finset.sum_insert ha, Finset.sum_singleton]
      _ ≤ ∑ x, p x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hp.1 x)
      _ = 1 := hp.2
  linarith [hlower a, hlower b]
