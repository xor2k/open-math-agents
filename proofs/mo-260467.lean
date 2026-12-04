import OMAStatements.S_mo_260467

open OMA.S_mo_260467
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_260467.main := by
  classical
  intro k _ n f _ m w c h
  let j := algebraMap (Polynomial k) (ParameterField k)
  have hc : ∀ t : Finset (Fin m), ∃ b : Polynomial k, b ≠ 0 ∧
      ∀ i ∈ t, ∃ a : Polynomial k, j a = j b * c i := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨1, one_ne_zero, by simp⟩
    | @insert i t hi ih =>
      obtain ⟨b, hb, hbt⟩ := ih
      let q := IsLocalization.sec (nonZeroDivisors (Polynomial k)) (c i)
      have hq : j q.1 = j (q.2 : Polynomial k) * c i := by
        simpa [j, q, mul_comm, eq_comm] using
          IsLocalization.sec_spec (nonZeroDivisors (Polynomial k)) (c i)
      have hn : (q.2 : Polynomial k) ≠ 0 :=
        nonZeroDivisors.ne_zero q.2.property
      refine ⟨b * (q.2 : Polynomial k), mul_ne_zero hb hn, ?_⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · refine ⟨b * q.1, ?_⟩
        rw [map_mul, map_mul, hq, mul_assoc]
      · obtain ⟨a, ha⟩ := hbt r hr
        refine ⟨(q.2 : Polynomial k) * a, ?_⟩
        rw [map_mul, map_mul, ha]
        ac_rfl
  obtain ⟨b, hb, hbt⟩ := hc Finset.univ
  have ha : ∀ i : Fin m, ∃ a : Polynomial k, j a = j b * c i :=
    fun i => hbt i (Finset.mem_univ i)
  choose a ha using ha
  refine ⟨b, hb, a, ?_⟩
  change (∑ i, coeffMap k n (j (a i)) * wordValue f (w i)) =
    coeffMap k n (j b)
  calc
    (∑ i, coeffMap k n (j (a i)) * wordValue f (w i)) =
        ∑ i, coeffMap k n (j b) * (coeffMap k n (c i) * wordValue f (w i)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [ha i, map_mul, mul_assoc]
    _ = coeffMap k n (j b) := by
      rw [← Finset.mul_sum, h, mul_one]
