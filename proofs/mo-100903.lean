import OMAStatements.S_mo_100903

open scoped BigOperators ENNReal
open OMA.S_mo_100903 (position)

/-- A horizontal coordinate that reaches the boundary by step `M` has a first crossing.
adapted from `MO16041.aux` in proofs/mo-16041.lean -/
private theorem firstCrossing (x : ℕ → ℤ) (M : ℕ) (hx : (M : ℤ) ≤ x M) :
    ∃ k ≤ M, (M : ℤ) ≤ x k ∧ ∀ j < k, x j < (M : ℤ) := by
  classical
  have h : ∃ k, (M : ℤ) ≤ x k := ⟨M, hx⟩
  exact ⟨Nat.find h, Nat.find_min' h hx, Nat.find_spec h,
    fun j hj => lt_of_not_ge (Nat.find_min h hj)⟩

theorem OMA.solution : type_of% @OMA.S_mo_100903.main := by
  intro M S μ hpos
  classical
  -- adapted from `mass_sum` in proofs/mo-105403.lean
  have mass_one : (∑ p : Fin M → S, ∏ i, μ (p i)) = 1 := by
    have step_mass : (∑ s : S, μ s) = 1 := by
      simpa only [tsum_fintype] using μ.tsum_coe
    rw [← Fintype.prod_sum (fun (_ : Fin M) s => μ s), step_mass]
    exact Finset.prod_const_one
  let walk : PMF (Fin M → S) := PMF.ofFintype _ mass_one
  have walk_apply (p : Fin M → S) : walk p = ∏ i, μ (p i) := rfl
  have reaches (p : Fin M → S) : (M : ℤ) ≤ position p Prod.fst M := by
    calc
      (M : ℤ) = ∑ _i : Fin M, (1 : ℤ) := by simp
      _ ≤ position p Prod.fst M := by
        unfold position
        apply Finset.sum_le_sum
        intro i _
        rw [if_pos i.isLt]
        have := hpos (p i)
        omega
  choose T hT using fun p => firstCrossing (position p Prod.fst) M (reaches p)
  refine ⟨walk, T, walk_apply, hT, ?_⟩
  intro y
  -- adapted from `coin_total` in proofs/mo-217457.lean
  rw [PMF.map_apply, tsum_fintype]
  apply Finset.sum_congr rfl
  intro p _
  obtain ⟨hbound, hhit, hbefore⟩ := hT p
  -- Only the first crossing can contribute to the inner sum.
  have hmem : T p ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hbound)
  rw [Finset.sum_eq_single_of_mem (T p) hmem]
  · by_cases hy : position p Prod.snd (T p) = y
    · rw [if_pos hy.symm, if_pos ⟨hhit, hbefore, hy⟩, walk_apply]
    · rw [if_neg (Ne.symm hy), if_neg (fun h => hy h.2.2)]
  · intro k _ hne
    apply if_neg
    rintro ⟨hk, hk_before, _⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (not_le_of_gt (hbefore k hlt)) hk
    · exact (not_le_of_gt (hk_before (T p) hgt)) hhit
