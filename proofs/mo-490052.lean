import OMAStatements.S_mo_490052
import Mathlib

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_490052.main := by
  intro k r N T hT
  have key : ∀ m, m ≤ N → ∃ (S : Fin k → ℕ → Set ℚ) (G : Set ℚ), G.Finite ∧ (1:ℚ) ∈ G ∧ (0:ℚ) ∉ G ∧
      (∀ l j, N - m ≤ j → j < N → S l j ⊆ T l ∧ OMA.S_mo_490052.AdditiveIP r (S l j)) ∧
      (∀ i j, N - m ≤ i → i ≤ j → j < N → ∀ l : ℕ → Fin k,
        (∏ t ∈ Finset.Icc i j, S (l t) t) ⊆ G ∧ (∏ t ∈ Finset.Icc i j, S (l t) t) ⊆ T (l i)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ _ => ∅, {1}, by simp, by simp, by simp, ?_, ?_⟩
      · intro l j h1 h2; omega
      · intro i j h1 h2 h3; omega
    | succ m ih =>
      intro hm
      obtain ⟨S, G, hGf, h1, h0, hS, hP⟩ := ih (by omega)
      obtain ⟨i, hi⟩ : ∃ i, N - m = i + 1 := ⟨N - (m+1), by omega⟩
      have hi' : N - (m+1) = i := by omega
      let F : Set ℚ := G * ((fun n : ℕ => (n:ℚ)) '' Set.Icc 1 r)
      have hF : F.Finite := hGf.mul ((Set.finite_Icc 1 r).image _)
      have hF0 : 0 ∉ F := by
        rintro ⟨g, hg, x, ⟨n, hn, rfl⟩, hgx⟩
        rcases mul_eq_zero.1 hgx with h | h
        · exact h0 (h ▸ hg)
        · have : (n:ℚ) ≠ 0 := by exact_mod_cast (by have := hn.1; omega : n ≠ 0)
          exact this h
      choose c hc0 hc using fun l : Fin k => (hT l).2 F hF hF0
      let Sn : Fin k → Set ℚ := fun l => (fun n : ℕ => (n:ℚ) * c l) '' Set.Icc 1 r
      let S' : Fin k → ℕ → Set ℚ := fun l j => if j = i then Sn l else S l j
      have hSn_T : ∀ l, Sn l ⊆ T l := by
        rintro l _ ⟨n, hn, rfl⟩
        have := hc l ((1:ℚ) * n) (Set.mul_mem_mul h1 (Set.mem_image_of_mem _ hn))
        simpa using this
      have hSn_IP : ∀ l, OMA.S_mo_490052.AdditiveIP r (Sn l) := by
        intro l
        refine ⟨fun _ => c l, fun J hJ => ⟨J.card, ⟨hJ.card_pos, ?_⟩, ?_⟩⟩
        · have := Finset.card_le_univ J
          simpa using this
        · simp [Finset.sum_const, nsmul_eq_mul]
      have htail : ∀ j, i ≤ j → j < N → ∀ l : ℕ → Fin k,
          (∏ t ∈ Finset.Icc (i+1) j, S' (l t) t) ⊆ G := by
        intro j hij hjN l
        rcases Nat.eq_or_lt_of_le hij with h | h
        · subst h
          rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]
          intro x hx
          rw [Set.mem_one] at hx
          rw [hx]; exact h1
        · have : ∏ t ∈ Finset.Icc (i+1) j, S' (l t) t = ∏ t ∈ Finset.Icc (i+1) j, S (l t) t :=
            Finset.prod_congr rfl (fun t ht => by
              have := (Finset.mem_Icc.1 ht).1
              simp [S', show t ≠ i by omega])
          rw [this]
          exact (hP (i+1) j (by omega) (by omega) hjN l).1
      have hmem : ∀ j, i ≤ j → j < N → ∀ l : ℕ → Fin k, ∀ x ∈ ∏ t ∈ Finset.Icc i j, S' (l t) t,
          ∃ a ∈ Sn (l i), ∃ b ∈ G, x = a * b := by
        intro j hij hjN l x hx
        have hI : Finset.Icc i j = insert i (Finset.Icc (i+1) j) := (Finset.insert_Icc_add_one_left_eq_Icc hij).symm
        rw [hI, Finset.prod_insert (by simp)] at hx
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        have ha' : a ∈ Sn (l i) := by simpa [S'] using ha
        exact ⟨a, ha', b, htail j hij hjN l hb, rfl⟩
      refine ⟨S', G ∪ (⋃ l, Sn l) * G, ?_, Or.inl h1, ?_, ?_, ?_⟩
      · exact hGf.union ((Set.finite_iUnion fun l => (Set.finite_Icc 1 r).image _).mul hGf)
      · rintro (h | ⟨a, ha, b, hb, hab⟩)
        · exact h0 h
        · obtain ⟨l, n, hn, rfl⟩ := Set.mem_iUnion.1 ha
          have hn0 : (n:ℚ) ≠ 0 := by exact_mod_cast (by have := hn.1; omega : n ≠ 0)
          have hb0 : b ≠ 0 := fun h => h0 (h ▸ hb)
          exact mul_ne_zero (mul_ne_zero hn0 (hc0 l)) hb0 hab
      · intro l j hj1 hj2
        by_cases hj : j = i
        · have : S' l j = Sn l := by simp [S', hj]
          rw [this]; exact ⟨hSn_T l, hSn_IP l⟩
        · have : S' l j = S l j := by simp [S', hj]
          rw [this]; exact hS l j (by omega) hj2
      · intro i' j hi1 hij hjN l
        by_cases hii : i' = i
        · subst hii
          constructor
          · intro x hx
            obtain ⟨a, ha, b, hb, rfl⟩ := hmem j hij hjN l x hx
            exact Or.inr (Set.mul_mem_mul (Set.mem_iUnion.2 ⟨l i', ha⟩) hb)
          · intro x hx
            obtain ⟨a, ha, b, hb, rfl⟩ := hmem j hij hjN l x hx
            obtain ⟨n, hn, rfl⟩ := ha
            have := hc (l i') (b * n) (Set.mul_mem_mul hb (Set.mem_image_of_mem _ hn))
            have e : (n:ℚ) * c (l i') * b = b * n * c (l i') := by ring
            show _ ∈ T (l i')
            simp only [] at *
            rw [e]; exact this
        · have hgt : i + 1 ≤ i' := by omega
          have : ∏ t ∈ Finset.Icc i' j, S' (l t) t = ∏ t ∈ Finset.Icc i' j, S (l t) t :=
            Finset.prod_congr rfl (fun t ht => by
              have := (Finset.mem_Icc.1 ht).1
              simp [S', show t ≠ i by omega])
          rw [this]
          have := hP i' j (by omega) hij hjN l
          exact ⟨this.1.trans Set.subset_union_left, this.2⟩
  obtain ⟨S, G, _, _, _, hS, hP⟩ := key N le_rfl
  exact ⟨S, fun l j hj => hS l j (by omega) hj, fun i j hij hj l => (hP i j (by omega) hij hj l).2⟩
