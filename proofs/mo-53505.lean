import OMAStatements.S_mo_53505

open OMA.S_mo_53505

private theorem periodic_finSupp_eq_zero {f : ℕ → ZMod 2}
    (hf : f ∈ periodic) (hs : f ∈ finSupp) : f = 0 := by
  obtain ⟨m, hm, hperiod⟩ := hf
  obtain ⟨N, hzero⟩ := hs
  have hp : Function.Periodic f m := hperiod
  funext n
  have hle : N ≤ n + N * m :=
    (Nat.le_mul_of_pos_right N hm).trans (Nat.le_add_left _ _)
  exact (hp.nat_mul N n).symm.trans (hzero _ hle)

private theorem zero_periodic : (0 : ℕ → ZMod 2) ∈ periodic :=
  ⟨1, le_rfl, fun _ => rfl⟩

private theorem add_periodic {f g : ℕ → ZMod 2}
    (hf : f ∈ periodic) (hg : g ∈ periodic) : f + g ∈ periodic := by
  obtain ⟨m, hm, hfm⟩ := hf
  obtain ⟨n, hn, hgn⟩ := hg
  have hp : Function.Periodic f m := hfm
  have hq : Function.Periodic g n := hgn
  refine ⟨n * m, Nat.mul_pos hn hm, fun k => ?_⟩
  have hg' : Function.Periodic g (n * m) := by
    rw [Nat.mul_comm n m]
    exact hq.nat_mul m
  exact congrArg₂ (· + ·) (hp.nat_mul n k) (hg' k)

private theorem periodic_countable : periodic.Countable := by
  let extend (w : Σ m : ℕ, Fin m → ZMod 2) (n : ℕ) : ZMod 2 :=
    if hm : 0 < w.1 then w.2 ⟨n % w.1, Nat.mod_lt n hm⟩ else 0
  refine (Set.countable_range extend).mono ?_
  intro f hf
  obtain ⟨m, hm, hp⟩ := hf
  refine ⟨⟨m, fun i => f i⟩, ?_⟩
  funext n
  -- The residue identity is adapted from `sum_prod_per` in proofs/oeis-a361430.lean.
  have hr : f (n % m) = f n := Function.Periodic.map_mod_nat hp n
  simpa [extend, Nat.succ_le_iff.mp hm] using hr

private theorem finSupp_countable : finSupp.Countable := by
  let extend (w : Σ N : ℕ, Fin N → ZMod 2) (n : ℕ) : ZMod 2 :=
    if hn : n < w.1 then w.2 ⟨n, hn⟩ else 0
  refine (Set.countable_range extend).mono ?_
  intro f hf
  obtain ⟨N, hzero⟩ := hf
  refine ⟨⟨N, fun i => f i⟩, ?_⟩
  funext n
  by_cases hn : n < N
  · simp [extend, hn]
  · simp [extend, hn, hzero n (Nat.le_of_not_lt hn)]

private theorem not_countable_sequences : ¬ Countable (ℕ → ZMod 2) := by
  intro h
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → ZMod 2)
  obtain ⟨n, hn⟩ := he (fun k => e k k + 1)
  have hd : e n n + 0 = e n n + 1 := by
    simpa only [add_zero] using congrFun hn n
  exact zero_ne_one (add_left_cancel hd)

theorem OMA.solution : type_of% @OMA.S_mo_53505.main := by
  constructor
  · exact fun _ hf hs => periodic_finSupp_eq_zero hf hs
  · -- The sequences at finite distance from the periodic subgroup form a countable set.
    let eventuallyPeriodic := Set.image2 (· + ·) periodic finSupp
    have hc : eventuallyPeriodic.Countable :=
      periodic_countable.image2 finSupp_countable (· + ·)
    have hproper : eventuallyPeriodic ≠ Set.univ := by
      intro heq
      exact not_countable_sequences (Set.countable_univ_iff.mp (heq ▸ hc))
    obtain ⟨h, hh⟩ := (Set.ne_univ_iff_exists_notMem eventuallyPeriodic).mp hproper
    have hnot : h ∉ periodic := by
      intro hp
      exact hh ⟨h, hp, 0, ⟨0, fun _ _ => rfl⟩, add_zero h⟩
    -- Adjoining h gives the periodic subgroup together with its translate by h.
    let K : AddSubgroup (ℕ → ZMod 2) :=
      { carrier := {f | f ∈ periodic ∨ ∃ p ∈ periodic, f = p + h}
        zero_mem' := Or.inl zero_periodic
        neg_mem' := by
          intro f hf
          rw [CharTwo.neg_eq f]
          exact hf
        add_mem' := by
          rintro f g (hf | ⟨p, hp, rfl⟩) (hg | ⟨q, hq, rfl⟩)
          · exact Or.inl (add_periodic hf hg)
          · exact Or.inr ⟨f + q, add_periodic hf hq, (add_assoc _ _ _).symm⟩
          · exact Or.inr ⟨p + g, add_periodic hp hg, add_right_comm _ _ _⟩
          · refine Or.inl ?_
            have heq : (p + h) + (q + h) = p + q := calc
              (p + h) + (q + h) = (p + q) + (h + h) := by abel
              _ = p + q := by rw [CharTwo.add_self_eq_zero, add_zero]
            exact heq ▸ add_periodic hp hq }
    refine ⟨K, fun _ hf => Or.inl hf, ⟨h, ?_, hnot⟩, ?_⟩
    · exact Or.inr ⟨0, zero_periodic, (zero_add h).symm⟩
    · intro f hf hs
      change f ∈ periodic ∨ ∃ p ∈ periodic, f = p + h at hf
      rcases hf with hp | ⟨p, hp, rfl⟩
      · exact periodic_finSupp_eq_zero hp hs
      · exact (hh ⟨p, hp, p + h, hs, CharTwo.add_cancel_left p h⟩).elim
