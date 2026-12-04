import OMAStatements.S_mo_268216

open OMA.S_mo_268216

theorem OMA.solution : type_of% @OMA.S_mo_268216.main := by
  classical
  intro r s hr hs
  let G : SimpleGraph (Fin s × Fin r) :=
    { Adj := fun u v => u.1 ≠ v.1
      symm := ⟨fun _ _ h => Ne.symm h⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  let label : Fin s × Fin r ≃ Fin (r * s) :=
    (Equiv.prodComm (Fin s) (Fin r)).trans finProdFinEquiv
  have hlabel (u : Fin s × Fin r) : (label u).val % s = u.1.val := by
    simp [label, finProdFinEquiv, Nat.add_mod, Nat.mod_eq_of_lt u.1.isLt]
  refine ⟨G, label, ?_, ?_⟩
  · intro u v
    rw [hlabel, hlabel]
    change (u.1 ≠ v.1) ↔ (u.1.val ≠ v.1.val)
    exact not_congr Fin.val_inj.symm
  · constructor
    · let M : (Fin s × Fin r) → (Fin s × Fin r) → ℝ :=
        fun u v => if u.1 = v.1 then 1 else 0
      refine ⟨M, ?_, ?_, ?_⟩
      · intro u v
        simp only [M, eq_comm]
      · intro u v h
        change ¬ (u.1 ≠ v.1) at h
        simp [M, not_ne_iff.mp h]
      · intro x
        have hblock (u : Fin s × Fin r) :
            (∑ v, M u v * x v) = ∑ j : Fin r, x (u.1, j) := by
          rw [Fintype.sum_prod_type]
          calc
            _ = ∑ i : Fin s, if u.1 = i then (∑ j : Fin r, x (i, j)) else 0 := by
              apply Finset.sum_congr rfl
              intro i hi
              by_cases h : u.1 = i <;> simp [M, h]
            _ = _ := by simp
        have hrow (i : Fin s) :
            (∑ j : Fin r, x (i, j)) ^ 2 ≤ (r : ℝ) * ∑ j : Fin r, (x (i, j)) ^ 2 := by
          simpa using
            (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
              (fun _ => (1 : ℝ)) (fun j => x (i, j)))
        calc
          (∑ u, x u * ∑ v, M u v * x v) =
              ∑ i : Fin s, (∑ j : Fin r, x (i, j)) ^ 2 := by
            simp_rw [hblock]
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro i hi
            rw [pow_two, Finset.sum_mul]
          _ ≤ ∑ i : Fin s, (r : ℝ) * ∑ j : Fin r, (x (i, j)) ^ 2 :=
            Finset.sum_le_sum fun i _ => hrow i
          _ = _ := by rw [Fintype.sum_prod_type, Finset.mul_sum]
    · intro t ht
      rcases ht with ⟨A, _, hA, hquad⟩
      let i : Fin s := ⟨0, hs⟩
      let x : (Fin s × Fin r) → ℝ := fun u => if u.1 = i then 1 else 0
      have hsum (f : Fin s × Fin r → ℝ) (c : ℝ) (hf : ∀ j, f (i, j) = c) :
          (∑ u, x u * f u) = (r : ℝ) * c := by
        rw [Fintype.sum_prod_type]
        calc
          _ = ∑ k : Fin s, if k = i then (r : ℝ) * c else 0 := by
            apply Finset.sum_congr rfl
            intro k hk
            by_cases hki : k = i
            · subst k
              simp [x, hf, nsmul_eq_mul]
            · simp [x, hki]
          _ = _ := by simp
      have hnum : (∑ u, x u * ∑ v, A u v * x v) = (r : ℝ) * (r : ℝ) := by
        apply hsum
        intro j
        calc
          (∑ v, A (i, j) v * x v) = ∑ v, x v * A (i, j) v := by
            apply Finset.sum_congr rfl
            intro v hv
            exact mul_comm _ _
          _ = (r : ℝ) := by
            simpa using hsum (A (i, j)) 1 (fun k => hA (i, j) (i, k) (by change ¬ (i ≠ i); simp))
      have hn : (∑ u, (x u) ^ 2) = (r : ℝ) := by
        simpa only [pow_two, mul_one] using hsum x 1 (by intro j; simp [x])
      have hb := hquad x
      rw [hnum, hn] at hb
      exact le_of_mul_le_mul_right hb (by exact_mod_cast hr)
