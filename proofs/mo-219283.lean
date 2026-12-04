import OMAStatements.S_mo_219283
open OMA.S_mo_219283
open scoped BigOperators Polynomial

lemma om219_degree : (Polynomial.X ^ 3 + (Polynomial.X ^ 2 + 1) :
    (ZMod 2)[X]).natDegree = 3 := by
  have h : (Polynomial.X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 2 := by
    simpa only [Polynomial.C_1] using
      (Polynomial.natDegree_X_pow_add_C (R := ZMod 2) (n := 2) (r := 1))
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
  rw [h, Polynomial.natDegree_X_pow]
  decide

lemma om219_root : ∃ z : F, IsPrimitiveRoot z (e 3) ∧ normalRoot 3 z := by
  let p : (ZMod 2)[X] := Polynomial.X ^ 3 + (Polynomial.X ^ 2 + 1)
  have hp : p.natDegree = 3 := om219_degree
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero F p (by
    intro h
    have h' : p.natDegree = 0 := by
      exact Polynomial.natDegree_eq_of_degree_eq_some h
    omega)
  have he : z ^ 3 + (z ^ 2 + 1) = 0 := by
    simpa [p] using hz
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h3 : z ^ 3 = z ^ 2 + 1 := by
    linear_combination he - (z ^ 2 + 1) * h2
  have h4 : z ^ 4 = z ^ 2 + z + 1 := by
    linear_combination (z + 1) * h3
  have h5 : z ^ 5 = z + 1 := by
    linear_combination z * h4 + h3 + z ^ 2 * h2
  have h7 : z ^ 7 = 1 := by
    linear_combination z ^ 2 * h5 + h3 + z ^ 2 * h2
  have hn : z ≠ 1 := by
    intro h
    rw [h] at h3
    simp [show (1 : F) + 1 = 0 by linear_combination h2] at h3
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at h7
  have ho : orderOf z = 7 := by
    have hd := orderOf_dvd_of_pow_eq_one h7
    have hprime : Nat.Prime 7 := by decide
    rcases (Nat.dvd_prime hprime).mp hd with hh | hh
    · exact (hn (orderOf_eq_one_iff.mp hh)).elim
    · exact hh
  refine ⟨z, ?_, ?_⟩
  · have hh := IsPrimitiveRoot.orderOf z
    rwa [ho] at hh
  unfold normalRoot
  let v : Fin 3 → F := fun j => z ^ (2 ^ (j : ℕ) : ℕ)
  let L := IntermediateField.adjoin (ZMod 2) ({z} : Set F)
  change LinearIndependent (ZMod 2) v ∧
    Submodule.span (ZMod 2) (Set.range v) = L.toSubalgebra.toSubmodule
  have hv0 : v 0 = z := by simp [v]
  have hv1 : v 1 = z ^ 2 := by rfl
  have hv2 : v 2 = z ^ 4 := by rfl
  have hzp : z + 1 ≠ 0 := by
    intro h
    apply hn
    linear_combination h - h2
  have h02 : z + z ^ 4 ≠ 0 := by
    rw [h4]
    have h : z + (z ^ 2 + z + 1) = (z + 1) ^ 2 := by ring
    rw [h]
    exact pow_ne_zero _ hzp
  have h01 : z + z ^ 2 ≠ 0 := by
    rw [show z + z ^ 2 = z * (z + 1) by ring]
    exact mul_ne_zero hz0 hzp
  have h12 : z ^ 2 + z ^ 4 ≠ 0 := by
    rw [h4, show z ^ 2 + (z ^ 2 + z + 1) = z + 1 by
      linear_combination z ^ 2 * h2]
    exact hzp
  have h012 : z + z ^ 2 + z ^ 4 ≠ 0 := by
    rw [h4, show z + z ^ 2 + (z ^ 2 + z + 1) = 1 by
      linear_combination (z ^ 2 + z) * h2]
    exact one_ne_zero
  have hcases (x : ZMod 2) : x = 0 ∨ x = 1 := by decide +revert
  have hi : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    rw [Fin.sum_univ_three, hv0, hv1, hv2] at hg
    rcases hcases (g 0) with h0 | h0 <;>
      rcases hcases (g 1) with h1 | h1 <;>
      rcases hcases (g 2) with h2' | h2' <;>
      simp [h0, h1, h2', hz0, h01, h02, h12, h012] at hg
    fin_cases j <;> assumption
  have hInt : IsIntegral (ZMod 2) z := Algebra.IsIntegral.isIntegral z
  have : FiniteDimensional (ZMod 2) L.toSubalgebra.toSubmodule :=
    IntermediateField.adjoin.finiteDimensional hInt
  refine ⟨hi, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change z ^ (2 ^ (j : ℕ) : ℕ) ∈ L
    have hzL : z ∈ L := IntermediateField.subset_adjoin _ _ (Set.mem_singleton z)
    exact L.toSubalgebra.pow_mem hzL (2 ^ (j : ℕ))
  · rw [show Module.finrank (ZMod 2) L.toSubalgebra.toSubmodule =
        Module.finrank (ZMod 2) L from rfl, IntermediateField.adjoin.finrank hInt]
    have hmin : (minpoly (ZMod 2) z).natDegree ≤ p.natDegree :=
      Polynomial.natDegree_le_of_dvd (minpoly.dvd (ZMod 2) z hz) (by
        intro hh
        simp [hh] at hp)
    rw [hp] at hmin
    have hdim : Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range v)) = 3 := by
      simpa using Module.finrank_eq_card_basis (Module.Basis.span hi)
    omega

noncomputable def om219_star : R 3 3 →ₗ[F] R 3 3 :=
  MonoidAlgebra.mapDomainLinearMap F F (fun g : G 3 3 => g⁻¹)

lemma om219_star_single (g : G 3 3) (x : F) :
    om219_star (MonoidAlgebra.single g x) = MonoidAlgebra.single g⁻¹ x := by
  simp [om219_star, MonoidAlgebra.mapDomainLinearMap]

lemma om219_star_inv : Function.Involutive om219_star := by
  intro x
  induction x using MonoidAlgebra.induction_on with
  | of g => simp [MonoidAlgebra.of_apply, om219_star_single]
  | add x y hx hy => simp [map_add, hx, hy]
  | smul a x hx => simp [map_smul, hx]

lemma om219_star_mul (x y : R 3 3) :
    om219_star (x * y) = om219_star y * om219_star x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    induction y using MonoidAlgebra.induction_on with
    | of k =>
      simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, om219_star_single]
    | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, add_mul, h₁, h₂]
    | smul b y hy => simp only [mul_smul_comm, map_smul, smul_mul_assoc, hy]
  | add x₁ x₂ h₁ h₂ => simp [add_mul, mul_add, h₁, h₂]
  | smul a x hx => simp only [smul_mul_assoc, map_smul, mul_smul_comm, hx]

lemma om219_rel (r : FreeGroup Bool) (hr : r ∈ relations 3 3) :
    FreeGroup.lift (fun b : Bool => if b then 1 else
      Multiplicative.ofAdd (1 : ZMod 3)) r = 1 := by
  simp only [relations, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl <;> simp
  decide

noncomputable def om219_proj : G₀ 3 3 →* Multiplicative (ZMod 3) :=
  PresentedGroup.toGroup om219_rel

lemma om219_proj_tau : om219_proj (τ 3 3) = 1 := by
  rw [τ, om219_proj, PresentedGroup.toGroup.of]
  rfl

lemma om219_proj_sigma : om219_proj (σ 3 3) = Multiplicative.ofAdd (1 : ZMod 3) := by
  rw [σ, om219_proj, PresentedGroup.toGroup.of]
  rfl

noncomputable def om219_eval : MonoidAlgebra F (Multiplicative (ZMod 3)) →ₗ[F] F where
  toFun x := x.coeff (Multiplicative.ofAdd (1 : ZMod 3))
  map_add' x y := by simp
  map_smul' a x := by simp

noncomputable def om219_coeff : R 3 3 →ₗ[F] F :=
  om219_eval.comp (MonoidAlgebra.mapDomainLinearMap F F (fun g : G 3 3 => om219_proj g.2))

lemma om219_coeff_single (g : G 3 3) (x : F) :
    om219_coeff (MonoidAlgebra.single g x) =
      if om219_proj g.2 = Multiplicative.ofAdd (1 : ZMod 3) then x else 0 := by
  classical
  simp [om219_coeff, MonoidAlgebra.mapDomainLinearMap]
  change (MonoidAlgebra.single (om219_proj g.2) x).coeff _ = _
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219283.main) := by
  classical
  intro hm
  obtain ⟨z, hz, hn⟩ := om219_root
  have rule (r : ZMod 2) (g : G₀ 3 3) :
      om219_star (MonoidAlgebra.single (Multiplicative.ofAdd r, g) 1) =
        (1 : R 3 3) ^ r.val *
          MonoidAlgebra.single (Multiplicative.ofAdd r, g⁻¹) 1 := by
    rw [om219_star_single, one_pow, one_mul]
    have hr : (Multiplicative.ofAdd r)⁻¹ = Multiplicative.ofAdd r := by
      change Multiplicative.ofAdd (-r) = Multiplicative.ofAdd r
      congr 1
      revert r
      decide
    rw [Prod.inv_mk, hr]
  have hs := (hm 3 3 (by decide) (by decide) (by decide) z hz hn
    1 om219_star (by simp) om219_star_inv om219_star_mul rule ⟨0, by decide⟩ ⟨0, by decide⟩ 0).1
  have he := congrArg om219_coeff hs
  simp only [aMixed, map_sum, om219_star_single, om219_coeff_single, Prod.snd_inv,
    mul_inv_rev, map_mul, map_inv, map_pow, om219_proj_tau,
    om219_proj_sigma, one_pow, one_mul] at he
  have hunit : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 1 := by decide
  have hinv : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ ≠ Multiplicative.ofAdd 1 := by decide
  have hsqinv : ((Multiplicative.ofAdd (1 : ZMod 3)) ^ 2)⁻¹ =
      Multiplicative.ofAdd 1 := by decide
  have hsq : (Multiplicative.ofAdd (1 : ZMod 3)) ^ 2 ≠ Multiplicative.ofAdd 1 := by decide
  have hz0 : z ≠ 0 := hz.ne_zero (by decide)
  have hz7 : z ^ (7 : ℤ) = 1 := by
    simpa [e] using hz.pow_eq_one
  have hperiod (i : ℤ) : z ^ (2 * (1 - 7 * i)) = z ^ (2 : ℕ) := by
    rw [show 2 * (1 - 7 * i) = 2 + 7 * (-(2 * i)) by ring, zpow_add₀ hz0,
      zpow_mul, hz7, one_zpow, mul_one]
    exact zpow_natCast z 2
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hcast : ((e 3 : ℕ) : F) = 1 := by
    change (7 : F) = 1
    linear_combination 3 * h2
  have hE : ((e 3 : ℕ) : ℤ) = 7 := by decide
  simp [Fin.sum_univ_three, hE, hunit, hinv, hsqinv, hsq, hperiod, hcast] at he
  have hbad : (4 : ℕ) = 2 := hz.pow_inj (by decide) (by decide) he
  omega
