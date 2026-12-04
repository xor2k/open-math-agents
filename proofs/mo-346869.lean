import OMAStatements.S_mo_346869
open OMA.S_mo_346869
open MvPolynomial

private noncomputable def der (j : Fin 3) : Forms 3 3 →ₗ[ℂ] ℂ :=
  (MvPolynomial.aeval (Pi.single (0 : Fin 3) (1 : ℂ))).toLinearMap.comp
    ((MvPolynomial.pderiv j).toLinearMap.comp (homogeneousSubmodule (Fin 3) ℂ 3).subtype)

private noncomputable def constraints : Forms 3 3 →ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.pi ![der 1, der 2]

private noncomputable def mix (L : Fin 2 → Fin 3 → ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.pi (fun j => L 0 j.succ • LinearMap.proj 0 + L 1 j.succ • LinearMap.proj 1)

private lemma mix_apply (L : Fin 2 → Fin 3 → ℂ) (v : Fin 2 → ℂ) (j : Fin 2) :
    mix L v j = L 0 j.succ * v 0 + L 1 j.succ * v 1 := by
  rfl

private noncomputable def grad (z : Fin 2 → ℂ) (c : Fin 4 → ℂ) : Fin 2 → ℂ :=
  ![3 * c 0 * z 0 ^ 2 + 2 * c 1 * z 0 * z 1 + c 2 * z 1 ^ 2,
    c 1 * z 0 ^ 2 + 2 * c 2 * z 0 * z 1 + 3 * c 3 * z 1 ^ 2]

private noncomputable def point (L : Fin 2 → Fin 3 → ℂ) : Fin 2 → ℂ :=
  fun i => L i 0

private lemma euler (z : Fin 2 → ℂ) (c : Fin 4 → ℂ) :
    z 0 * grad z c 0 + z 1 * grad z c 1 = 3 * binaryValue c z := by
  simp [grad, binaryValue, Fin.sum_univ_succ]
  ring

private lemma der_subst (L : Fin 2 → Fin 3 → ℂ) (c : Fin 4 → ℂ) (j : Fin 3) :
    der j (substitute L c) = L 0 j * grad (point L) c 0 + L 1 j * grad (point L) c 1 := by
  fin_cases j <;>
    simp [der, substitute, substitutedTerm, linForm, grad, point, Fin.sum_univ_succ,
      Derivation.leibniz, pow_succ, smul_eq_mul, pderiv_X] <;> ring

private lemma constraints_subst (L : Fin 2 → Fin 3 → ℂ) (c : Fin 4 → ℂ) :
    constraints (substitute L c) = mix L (grad (point L) c) := by
  ext j
  fin_cases j <;> simpa [constraints, mix_apply] using der_subst L c _

private noncomputable def cube (j : Fin 3) : Forms 3 3 :=
  ⟨X j ^ 3, by
    rw [mem_homogeneousSubmodule]
    simpa using (isHomogeneous_X (R := ℂ) j).pow 3⟩

private lemma cube_mem (j : Fin 3) : cube j ∈ constraints.ker := by
  rw [LinearMap.mem_ker]
  ext i
  fin_cases i <;> fin_cases j <;>
    simp [constraints, cube, der, pow_succ, Derivation.leibniz, pderiv_X, smul_eq_mul]

private noncomputable def minor (L : Fin 2 → Fin 3 → ℂ) : ℂ :=
  L 0 1 * L 1 2 - L 0 2 * L 1 1

private noncomputable def testPoly : MvPolynomial (Fin 2 × Fin 3) ℂ :=
  X (0, 0) * (X (0, 1) * X (1, 2) - X (0, 2) * X (1, 1))

private lemma test_eval (L : Fin 2 → Fin 3 → ℂ) :
    eval (Function.uncurry L) testPoly = L 0 0 * minor L := by
  simp [testPoly, minor, Function.uncurry]

private lemma mix_surjective (L : Fin 2 → Fin 3 → ℂ) (h : minor L ≠ 0) :
    Function.Surjective (mix L) := by
  intro v
  refine ⟨![(v 0 * L 1 2 - v 1 * L 1 1) / minor L,
    (L 0 1 * v 1 - L 0 2 * v 0) / minor L], ?_⟩
  ext j
  fin_cases j <;> simp [mix_apply] <;> field_simp [h] <;> simp [minor] <;> ring

private lemma grad_surjective (z : Fin 2 → ℂ) (h : z 0 ≠ 0) :
    Function.Surjective (grad z) := by
  intro v
  let t := v 1 / z 0 ^ 2
  refine ⟨![(v 0 - 2 * t * z 0 * z 1) / (3 * z 0 ^ 2), t, 0, 0], ?_⟩
  ext j
  fin_cases j
  · simp [grad, t]
    field_simp [h]
    ring
  · simp [grad, t]
    field_simp [h]

private lemma open_surjective (L : Fin 2 → Fin 3 → ℂ)
    (h : eval (Function.uncurry L) testPoly ≠ 0) :
    Function.Surjective (constraints.comp (substitute L)) := by
  rw [test_eval] at h
  obtain ⟨ha, hm⟩ := mul_ne_zero_iff.mp h
  intro v
  obtain ⟨w, hw⟩ := mix_surjective L hm v
  obtain ⟨c, hc⟩ := grad_surjective (point L) ha w
  exact ⟨c, by rw [LinearMap.comp_apply, constraints_subst, hc, hw]⟩

private noncomputable def examplePair : Fin 2 → Fin 3 → ℂ :=
  ![![1, 1, 0], ![0, 0, 1]]

private lemma example_independent : LinearIndependent ℂ examplePair := by
  rw [linearIndependent_fin2]
  constructor
  · intro h
    have hh := congrFun h (2 : Fin 3)
    simp [examplePair] at hh
  · intro a h
    have hh := congrFun h (1 : Fin 3)
    simp [examplePair] at hh

private lemma example_open : eval (Function.uncurry examplePair) testPoly ≠ 0 := by
  rw [test_eval]
  change (1 : ℂ) * (1 * 1 - 0 * 0) ≠ 0
  norm_num

private lemma ker_two_iff (L : Fin 2 → Fin 3 → ℂ) :
    Module.finrank ℂ (constraints.ker.comap (substitute L)) = 2 ↔
      Function.Surjective (constraints.comp (substitute L)) := by
  rw [← LinearMap.ker_comp, ← LinearMap.range_eq_top]
  have h := (constraints.comp (substitute L)).finrank_range_add_finrank_ker
  have hd : Module.finrank ℂ (Fin 4 → ℂ) = 4 := by simp
  have he : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
  change _ + _ = Module.finrank ℂ (Fin 4 → ℂ) at h
  rw [hd] at h
  constructor
  · intro hk
    apply Submodule.eq_top_of_finrank_eq
    rw [he]
    omega
  · intro hr
    have ht : Module.finrank ℂ (⊤ : Submodule ℂ (Fin 2 → ℂ)) = 2 := by simp
    rw [hr, ht] at h
    omega

theorem OMA.solution : type_of% @OMA.S_mo_346869.main := by
  refine ⟨3, 3, by omega, by omega, constraints.ker, ?_, ?_, ?_, ?_⟩
  · have hs : Function.Surjective constraints := by
      intro v
      obtain ⟨c, hc⟩ := open_surjective examplePair example_open v
      exact ⟨substitute examplePair c, hc⟩
    rw [constraints.quotKerEquivRange.finrank_eq, LinearMap.range_eq_top.mpr hs]
    norm_num [Module.finrank_pi]
  · intro x hx
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    exact ⟨cube j, cube_mem j, by simpa [cube] using pow_ne_zero 3 hj⟩
  · refine ⟨testPoly, ⟨examplePair, example_independent, example_open⟩, ?_⟩
    intro L _ h
    exact (ker_two_iff L).mpr (open_surjective L h)
  · intro L _ h
    have hs := (ker_two_iff L).mp h
    have hm : Function.Injective (mix L) := by
      apply LinearMap.injective_iff_surjective.mpr
      intro v
      obtain ⟨c, hc⟩ := hs v
      exact ⟨grad (point L) c, by simpa only [LinearMap.comp_apply, constraints_subst] using hc⟩
    have hz : point L ≠ 0 := by
      intro hz
      obtain ⟨c, hc⟩ := hs (fun _ => 1)
      rw [LinearMap.comp_apply, constraints_subst, hz] at hc
      have hh := congrFun hc (0 : Fin 2)
      simp [grad, mix_apply] at hh
    refine ⟨point L, hz, ?_⟩
    intro c hc
    change constraints (substitute L c) = 0 at hc
    have hg : grad (point L) c = 0 := hm (by
      rw [map_zero, ← constraints_subst]
      exact hc)
    have hv : 3 * binaryValue c (point L) = 0 := by
      simpa [hg] using (euler (point L) c).symm
    exact (mul_eq_zero.mp hv).resolve_left (by norm_num)
