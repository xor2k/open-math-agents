import OMAStatements.S_mo_370785

open OMA.S_mo_370785

theorem OMA.solution : type_of% @OMA.S_mo_370785.main := by
  intro X inst f a hf ha
  have hindex : ∀ n, bestIndex f a n ≤ n := by
    intro n
    induction n with
    | zero => simp [bestIndex]
    | succ n ih =>
        simp only [bestIndex]
        split
        · exact le_rfl
        · exact ih.trans (Nat.le_succ n)
  have hbest : ∀ n k, k ≤ n → f (a (bestIndex f a n)) ≤ f (a k) := by
    intro n
    induction n with
    | zero =>
        intro k hk
        have hk0 : k = 0 := by omega
        subst k
        simp [bestIndex]
    | succ n ih =>
        intro k hk
        have hstep :
            f (a (bestIndex f a (n + 1))) ≤ f (a (bestIndex f a n)) ∧
            f (a (bestIndex f a (n + 1))) ≤ f (a (n + 1)) := by
          simp only [bestIndex]
          split
          · rename_i h
            exact ⟨le_of_lt h, le_rfl⟩
          · rename_i h
            exact ⟨le_rfl, le_of_not_gt h⟩
        by_cases hkn : k ≤ n
        · exact hstep.1.trans (ih k hkn)
        · have hk' : k = n + 1 := by omega
          subst k
          exact hstep.2
  refine ⟨hindex, hbest, ?_⟩
  intro t ht
  obtain ⟨x, hx⟩ := ht
  have hxclosure : x ∈ closure (Set.range a) := ha x
  have hopen : IsOpen (f ⁻¹' Set.Iio t) := isOpen_Iio.preimage hf
  have hxopen : x ∈ f ⁻¹' Set.Iio t := hx
  obtain ⟨y, hyopen, hyrange⟩ := (mem_closure_iff.mp hxclosure) _ hopen hxopen
  obtain ⟨N, rfl⟩ := hyrange
  have hN : f (a N) < t := hyopen
  exact ⟨N, fun n hn => lt_of_le_of_lt (hbest n N hn) hN⟩
