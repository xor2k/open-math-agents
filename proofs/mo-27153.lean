import OMAStatements.S_mo_27153

open OMA.S_mo_27153



theorem OMA.solution : type_of% @OMA.S_mo_27153.main := by
  intro K _ w c hw S
  have hs : ∀ (n : ℕ) (a : K), Finsupp.single n a = a • Finsupp.single n (1 : K) := by
    intro n a
    rw [Finsupp.smul_single_one]
  have hH : ∀ (v : ℕ →₀ K) (i : ℕ), hOp w v i = w i * v i := by
    intro v i
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hf, hg, mul_add]
    | single n a =>
      simp only [hOp, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
        Finsupp.single_apply]
      split_ifs with h
      · subst h
        ring
      · simp
  have mem : ∀ (k : ℕ) (T : Submodule K (ℕ →₀ K)),
      (∀ n, k ≤ n → Finsupp.single n 1 ∈ T) → Finsupp.supported K K (Set.Ici k) ≤ T := by
    intro k T h
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨n, hn, rfl⟩
    exact h n hn
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hS : S = ⊥
    · exact Or.inl hS
    right
    have extract : ∀ (m : ℕ) (v : ℕ →₀ K), v.support.card = m → v ∈ S →
        ∀ i ∈ v.support, Finsupp.single i (1 : K) ∈ S := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro v hm hv i hi
        by_cases hj : ∃ j ∈ v.support, j ≠ i
        · obtain ⟨j, hj, hji⟩ := hj
          have hu : hOp w v - w j • v ∈ S := S.sub_mem (h1 v hv) (S.smul_mem _ hv)
          have val : ∀ t, (hOp w v - w j • v) t = (w t - w j) * v t := by
            intro t
            rw [Finsupp.sub_apply, hH, Finsupp.smul_apply, smul_eq_mul, sub_mul]
          have sub : (hOp w v - w j • v).support ⊆ v.support.erase j := by
            intro t ht
            rw [Finsupp.mem_support_iff, val] at ht
            rw [Finset.mem_erase, Finsupp.mem_support_iff]
            refine ⟨?_, right_ne_zero_of_mul ht⟩
            rintro rfl
            simp at ht
          have lt : (hOp w v - w j • v).support.card < m :=
            hm ▸ (Finset.card_le_card sub).trans_lt (Finset.card_erase_lt_of_mem hj)
          refine ih _ lt _ rfl hu i ?_
          rw [Finsupp.mem_support_iff, val]
          exact mul_ne_zero (sub_ne_zero.2 fun e => hji (hw e).symm) (Finsupp.mem_support_iff.1 hi)
        · push Not at hj
          have e : v = Finsupp.single i (v i) := by
            ext t
            by_cases ht : t = i
            · subst ht
              simp
            · rw [Finsupp.single_eq_of_ne ht]
              by_contra h
              exact ht (hj t (Finsupp.mem_support_iff.2 h))
          have h0 : v i ≠ 0 := Finsupp.mem_support_iff.1 hi
          have := S.smul_mem (v i)⁻¹ hv
          rw [e, Finsupp.smul_single, smul_eq_mul, Finsupp.single_eq_same,
            inv_mul_cancel₀ h0] at this
          exact this
    have ex : ∃ n, Finsupp.single n (1 : K) ∈ S := by
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff S).1 hS
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hv0
      exact ⟨i, extract _ v rfl hv i hi⟩
    classical
    let k := Nat.find ex
    have hk : Finsupp.single k (1 : K) ∈ S := Nat.find_spec ex
    have up : ∀ n, k ≤ n → Finsupp.single n (1 : K) ∈ S := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hk
      | succ n _ ih => simpa [xOp] using h2 _ ih
    refine ⟨k, ?_, ?_⟩
    · by_cases hk0 : k = 0
      · exact Or.inl hk0
      right
      by_contra hc
      have := h3 _ hk
      simp only [yOp, Finsupp.linearCombination_single, one_smul, if_neg hk0] at this
      rw [hs] at this
      have := S.smul_mem (c k)⁻¹ this
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
      exact Nat.find_min ex (show k - 1 < k by omega) this
    · refine le_antisymm ?_ (mem k S up)
      intro v hv
      rw [Finsupp.mem_supported]
      intro i hi
      exact Nat.find_min' ex (extract _ v rfl hv i hi)
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · refine ⟨?_, ?_, ?_⟩ <;> intro v hv <;> rw [Submodule.mem_bot] at hv <;> simp [hv]
    have closed : ∀ f : (ℕ →₀ K) →ₗ[K] (ℕ →₀ K),
        (∀ n, k ≤ n → f (Finsupp.single n 1) ∈ Finsupp.supported K K (Set.Ici k)) →
        ∀ v ∈ Finsupp.supported K K (Set.Ici k), f v ∈ Finsupp.supported K K (Set.Ici k) :=
      fun f h v hv => mem k (Submodule.comap f (Finsupp.supported K K (Set.Ici k))) h hv
    have base : ∀ (n : ℕ) (a : K), k ≤ n →
        Finsupp.single n a ∈ Finsupp.supported K K (Set.Ici k) :=
      fun n a h => Finsupp.single_mem_supported K a h
    refine ⟨closed _ fun n hn => ?_, closed _ fun n hn => ?_, closed _ fun n hn => ?_⟩
    · simp only [hOp, Finsupp.linearCombination_single, one_smul]
      exact base _ _ hn
    · simp only [xOp, Finsupp.linearCombination_single, one_smul]
      exact base _ _ (by omega)
    · simp only [yOp, Finsupp.linearCombination_single, one_smul]
      split_ifs with h0
      · exact Submodule.zero_mem _
      rcases eq_or_lt_of_le hn with h | h
      · subst h
        rcases hk with hk | hk
        · exact absurd hk h0
        · rw [hk, Finsupp.single_zero]
          exact Submodule.zero_mem _
      · exact base _ _ (by omega)
