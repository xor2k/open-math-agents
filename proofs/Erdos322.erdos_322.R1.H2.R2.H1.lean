import OMAReductions.R_Erdos322_erdos_322_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos322_erdos_322_R1_H2_R2.H1 := by
  intro k hk X
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let M : ℕ := Nat.floor ((X : ℝ) ^ (1 / (k : ℝ)))
  have hMk : M ^ k ≤ X := by
    have hM : (M : ℝ) ≤ (X : ℝ) ^ (1 / (k : ℝ)) := Nat.floor_le (by positivity)
    have hp := pow_le_pow_left₀ (by positivity) hM k
    rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ X),
      div_mul_cancel₀ _ hk0.ne', Real.rpow_one] at hp
    exact_mod_cast hp
  let s : Finset (Fin k → Fin M) := Finset.univ
  let f : (Fin k → Fin M) → ℕ := fun b => ∑ i, ((b i : ℕ) + 1) ^ k
  calc
    ∑ n ∈ Finset.Icc 1 X, Erdos322.representationCount k n
      ≤ ∑ n ∈ Finset.Icc 1 X, (s.filter (fun b => f b = n)).card := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
        have hM1 : 1 ≤ M := Nat.le_floor <| by
          simpa using Real.one_le_rpow
            (show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast (by omega : 1 ≤ X))
            (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
        have hbound : ∀ (a : Fin k → Fin (n + 1)),
            (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ k = n →
            ∀ i, 0 < (a i : ℕ) ∧ (a i : ℕ) ≤ M := by
          intro a ha i
          refine ⟨ha.1 i, ?_⟩
          have hle : (a i : ℕ) ^ k ≤ X :=
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
              (ha.2.le.trans hnX)
          have hler : ((a i : ℕ) : ℝ) ^ k ≤ (X : ℝ) := by exact_mod_cast hle
          have hpow := Real.rpow_le_rpow (by positivity) hler (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hk0.ne', Real.rpow_one] at hpow
          exact Nat.le_floor hpow
        unfold Erdos322.representationCount
        refine Finset.card_le_card_of_injOn
          (fun a =>
            if h : ∀ i, 0 < (a i : ℕ) ∧ (a i : ℕ) ≤ M then
              fun i => ⟨(a i : ℕ) - 1, by have := h i; omega⟩
            else
              fun _ => ⟨0, hM1⟩)
          ?_ ?_
        · intro a ha
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          have h := hbound a ha
          simp only [dif_pos h, f, s, Finset.mem_univ, true_and]
          convert ha.2 using 2 with i
          rw [Nat.sub_add_cancel (h i).1]
        · intro a₁ ha₁ a₂ ha₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
          have h1 := hbound a₁ ha₁
          have h2 := hbound a₂ ha₂
          simp only [dif_pos h1, dif_pos h2] at heq
          funext i
          have hi := congrArg (fun g => (g i : ℕ)) heq
          simp only at hi
          ext
          have := (h1 i).1
          have := (h2 i).1
          omega
    _ = (s.filter (fun b => f b ∈ Finset.Icc 1 X)).card := by
        rw [Finset.sum_card_fiberwise_eq_card_filter]
    _ ≤ s.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = M ^ k := by simp [s]
    _ ≤ X := hMk
