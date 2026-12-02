import OMAStatements.S_mo_476756

open Polynomial
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_476756.main := by
  intro K _ n S hcard hcond
  let P : Fin (n + 1) → K[X] := fun j => OMA.S_mo_476756.polynomial (S j)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of (fun i j => (P j).coeff i)
  change M.det ≠ 0
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v, hv_ne, hv_mul⟩
  have hmul : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), (P j).coeff i * v j = 0 := fun i =>
    congr_fun hv_mul i
  have hmonic : ∀ j, (P j).Monic := fun j =>
    monic_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)
  have hdeg : ∀ j, (P j).natDegree = n := fun j => by
    dsimp [P, OMA.S_mo_476756.polynomial]
    rw [natDegree_prod _ _ (fun a _ => X_sub_C_ne_zero a)]
    simp [hcard j]
  have heval_sum : ∀ x : K, ∑ j : Fin (n + 1), v j * (P j).eval x = 0 := by
    intro x
    have h1 : ∀ j, (P j).eval x = ∑ i : Fin (n + 1), (P j).coeff i * x ^ (i : ℕ) := by
      intro j
      rw [eval_eq_sum_range' (lt_of_eq_of_lt (hdeg j) (Nat.lt_succ_self n))]
      rw [Fin.sum_univ_eq_sum_range (fun i => (P j).coeff i * x ^ i) (n + 1)]
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [show ∀ j (i : Fin (n + 1)), v j * ((P j).coeff i * x ^ (i : ℕ)) =
      x ^ (i : ℕ) * ((P j).coeff i * v j) from fun j i => by ring]
    simp_rw [← Finset.mul_sum, hmul, mul_zero, Finset.sum_const_zero]
  have hv_zero : ∀ m : ℕ, ∀ j : Fin (n + 1), n - j.val = m → v j = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro j hm
      by_cases hj0 : j = 0
      · subst hj0
        have hother : ∀ k : Fin (n + 1), k ≠ 0 → v k = 0 := by
          intro k hk
          apply ih (n - k.val)
          · rw [← hm]
            have hkpos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk (Fin.ext h))
            have hkn : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
            simp only [Fin.val_zero, Nat.sub_zero]
            omega
          · rfl
        have htop := hmul ⟨n, Nat.lt_succ_self n⟩
        have hsum : ∑ k : Fin (n + 1), (P k).coeff n * v k = (P 0).coeff n * v 0 := by
          rw [Finset.sum_eq_single 0]
          · intro k _ hk
            rw [hother k hk, mul_zero]
          · intro h0
            exact absurd (Finset.mem_univ 0) h0
        rw [hsum] at htop
        have hcoeff : (P 0).coeff n = 1 := by
          rw [congrArg (P 0).coeff (hdeg 0).symm]
          exact (hmonic 0).leadingCoeff
        rw [hcoeff, one_mul] at htop
        exact htop
      · obtain ⟨a, ha_not, ha_mem⟩ := hcond j hj0
        have hev := heval_sum a
        have hterm : ∀ k : Fin (n + 1), k ≠ j → v k * (P k).eval a = 0 := by
          intro k hkj
          rcases lt_or_gt_of_ne hkj with hlt | hgt
          · have hmem : a ∈ S k := ha_mem k hlt
            have hpeval : (P k).eval a = 0 := by
              dsimp [P, OMA.S_mo_476756.polynomial]
              rw [eval_prod]
              exact Finset.prod_eq_zero hmem (by simp)
            rw [hpeval, mul_zero]
          · have hvk : v k = 0 := by
              apply ih (n - k.val)
              · rw [← hm]
                have hklt : j.val < k.val := hgt
                have hkn : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
                omega
              · rfl
            rw [hvk, zero_mul]
        rw [Finset.sum_eq_single j (fun k _ hk => hterm k hk) (fun hj => absurd (Finset.mem_univ j) hj)] at hev
        have hne : (P j).eval a ≠ 0 := by
          dsimp [P, OMA.S_mo_476756.polynomial]
          rw [eval_prod, Finset.prod_eq_zero_iff]
          rintro ⟨b, hb, hba⟩
          simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hba
          subst hba
          exact ha_not hb
        exact (mul_eq_zero.mp hev).resolve_right hne
  apply hv_ne
  ext j
  exact hv_zero (n - j.val) j rfl
