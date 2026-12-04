import OMAStatements.S_mo_401998
open OMA.S_mo_401998

private lemma composition_length_le (k : ℕ) :
    ∀ rs ∈ compositions k, rs.length ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      intro rs hrs
      have h : rs = [] := by simpa [compositions] using hrs
      simp [h]
    | succ j =>
      intro rs hrs
      rw [compositions] at hrs
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hrs
      obtain ⟨tail, htail, rfl⟩ := Finset.mem_image.mp ht
      have hlt : t.val < j + 1 := Finset.mem_range.mp t.property
      have hlen := ih t.val hlt tail htail
      simp only [List.length_cons]
      omega

private lemma composition_sum (α : ℂ) (k : ℕ) :
    ∀ n : ℕ, (∑ rs ∈ compositions k, α ^ (k - rs.length) *
      (risingProduct n rs : ℂ)) = table α n k := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      intro n
      simp [compositions, table, risingProduct]
    | succ j =>
      intro n
      rw [compositions, table, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl ?_
        intro t ht
        rw [Finset.sum_image]
        · have hlt : t.val < j + 1 := Finset.mem_range.mp t.property
          rw [← ih t.val hlt (n + 3 * (j + 1 - t.val) - 1), Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro rs hrs
          simp only [List.length_cons, risingProduct, Nat.cast_mul]
          have hlen := composition_length_le t.val rs hrs
          have hexp : j + 1 - (rs.length + 1) =
              (j - t.val) + (t.val - rs.length) := by omega
          rw [hexp, pow_add]
          ac_rfl
        · intro rs hrs ss hss he
          exact (List.cons.inj he).2
      · intro s hs t ht hst
        refine Finset.disjoint_left.mpr ?_
        intro rs hrs hrt
        obtain ⟨xs, hxs, rfl⟩ := Finset.mem_image.mp hrs
        obtain ⟨ys, hys, he⟩ := Finset.mem_image.mp hrt
        have hhead := (List.cons.inj he).1
        have hls : s.val < j + 1 := Finset.mem_range.mp s.property
        have hlt : t.val < j + 1 := Finset.mem_range.mp t.property
        apply hst
        apply Subtype.ext
        omega

theorem OMA.solution : type_of% @OMA.S_mo_401998.main := by
  intro n k a ha
  exact composition_sum (-(a / (1 + a))) k n
