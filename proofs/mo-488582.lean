import OMAStatements.S_mo_488582

namespace OMA.S_mo_488582

private lemma card_fiber_redG (p : ℕ) [Fact p.Prime] (n : ℕ) (a : Gn p n) :
    (Finset.univ.filter (fun x : Gn p (n + 1) => redG p n x = a)).card = p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpn : 0 < p ^ n := pow_pos hp n
  have hpn1 : 0 < p ^ (n + 1) := pow_pos hp (n + 1)
  have : NeZero (p ^ n) := ⟨hpn.ne'⟩
  have : NeZero (p ^ (n + 1)) := ⟨hpn1.ne'⟩
  refine Finset.card_eq_of_bijective
    (fun j (hj : j < p) => ((a.val + j * p ^ n : ℕ) : Gn p (n + 1))) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨x.val / p ^ n, Nat.div_lt_of_lt_mul ?_, ?_⟩
    · simpa [pow_succ] using x.val_lt
    · have hmod : x.val % p ^ n = a.val := by
        have h1 : ((x.val : ℕ) : Gn p n) = a := by
          rw [← ZMod.cast_natCast (pow_dvd_pow p (Nat.le_succ n)), ZMod.natCast_zmod_val]
          simpa [redG, ZMod.castHom_apply] using hx
        have h2 := congrArg ZMod.val h1
        rw [ZMod.val_natCast] at h2
        exact h2
      have hdiv : a.val + x.val / p ^ n * p ^ n = x.val := by
        rw [← hmod, Nat.mul_comm, Nat.mod_add_div]
      rw [hdiv, ZMod.natCast_zmod_val]
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [redG, ZMod.castHom_apply]
    have hcast : (((a.val + j * p ^ n : ℕ) : Gn p (n + 1)).cast : Gn p n) =
        ((a.val + j * p ^ n : ℕ) : Gn p n) := by
      rw [ZMod.cast_natCast (pow_dvd_pow p (Nat.le_succ n))]
    rw [hcast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self,
      mul_zero, add_zero]
  · intro j₁ j₂ hj₁ hj₂ h
    have h1 : a.val + j₁ * p ^ n < p ^ (n + 1) := by
      calc a.val + j₁ * p ^ n < p ^ n + j₁ * p ^ n := by gcongr; exact a.val_lt
        _ = (j₁ + 1) * p ^ n := by ring
        _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hj₁
        _ = p ^ (n + 1) := by rw [pow_succ']
    have h2 : a.val + j₂ * p ^ n < p ^ (n + 1) := by
      calc a.val + j₂ * p ^ n < p ^ n + j₂ * p ^ n := by gcongr; exact a.val_lt
        _ = (j₂ + 1) * p ^ n := by ring
        _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hj₂
        _ = p ^ (n + 1) := by rw [pow_succ']
    have hval := congrArg ZMod.val h
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
    have hmul : j₁ * p ^ n = j₂ * p ^ n := Nat.add_left_cancel hval
    exact Nat.eq_of_mul_eq_mul_right hpn hmul

private lemma main_single (p : ℕ) [Fact p.Prime] (n : ℕ) (a : An p n) :
    proj p (res p (n + 1)) (cor p (redA p n) (AddMonoidAlgebra.single a 1)) =
      (p : ℤ_[p]) • cor p (redG p n) (proj p (res p n) (AddMonoidAlgebra.single a 1)) := by
  rcases a with ⟨a₁, a₂⟩
  simp only [cor, proj, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [AddMonoidAlgebra.mapDomainLinearMap_single]
  simp only [res, AddMonoidHom.coe_fst]
  have h_eq1 : (AddMonoidAlgebra.coeffLinearEquiv ℤ_[p]) (AddMonoidAlgebra.single (a₁, a₂) (1 : ℤ_[p])) =
      Finsupp.single (a₁, a₂) 1 := by simp [AddMonoidAlgebra.coeffLinearEquiv]
  have h_eq2 : (AddMonoidAlgebra.coeffLinearEquiv ℤ_[p]) (AddMonoidAlgebra.single a₁ (1 : ℤ_[p])) =
      Finsupp.single a₁ 1 := by simp [AddMonoidAlgebra.coeffLinearEquiv]
  rw [h_eq1, h_eq2]
  simp only [Finsupp.linearCombination_single, one_smul, map_sum,
    AddMonoidAlgebra.mapDomainLinearMap_single]
  have hfilt : (Finset.univ.filter (fun x : An p (n + 1) => redA p n x = (a₁, a₂))) =
      (Finset.univ.filter (fun x₁ : Gn p (n + 1) => redG p n x₁ = a₁)) ×ˢ
      (Finset.univ.filter (fun x₂ : Gn p (n + 1) => redG p n x₂ = a₂)) := by
    ext ⟨x₁, x₂⟩
    simp [redA, Prod.ext_iff]
  rw [hfilt, Finset.sum_product]
  simp only [Finset.sum_const, card_fiber_redG]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  exact (Nat.cast_smul_eq_nsmul ℤ_[p] p (AddMonoidAlgebra.single x₁ 1)).symm

theorem main_proof : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : AddMonoidAlgebra ℤ_[p] (An p n)),
    proj p (res p (n + 1)) (cor p (redA p n) x) =
      (p : ℤ_[p]) • cor p (redG p n) (proj p (res p n) x) := by
  intro p _ n x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, smul_add, hf, hg]
  | single a r =>
    have hr : AddMonoidAlgebra.single a r = r • AddMonoidAlgebra.single a (1 : ℤ_[p]) := by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hr]
    simp only [map_smul]
    rw [main_single, smul_comm r (p : ℤ_[p])]

end OMA.S_mo_488582

theorem OMA.solution : type_of% @OMA.S_mo_488582.main :=
  OMA.S_mo_488582.main_proof
