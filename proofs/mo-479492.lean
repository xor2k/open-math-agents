import OMAStatements.S_mo_479492

open Module

private theorem finite_free_pairing (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    [Free R M] [Module.Finite R M] (n : ℕ) :
    Function.Bijective (exteriorPower.pairingDual R M n) := by
  classical
  cases subsingleton_or_nontrivial R with
  | inl h =>
    let := Module.subsingleton R (⋀[R]^n (Dual R M))
    let := Module.subsingleton R (Dual R (⋀[R]^n M))
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
  | inr h =>
    let : LinearOrder (Free.ChooseBasisIndex R M) := linearOrderOfSTO WellOrderingRel
    let b := Free.chooseBasis R M
    let e := (b.dualBasis.exteriorPower n).equiv (b.exteriorPower n).dualBasis (Equiv.refl _)
    -- The exterior products of the coordinate forms are dual to the exterior basis.
    have he : exteriorPower.pairingDual R M n = e.toLinearMap := by
      apply (b.dualBasis.exteriorPower n).ext
      intro s
      rw [LinearEquiv.coe_coe, Basis.equiv_apply, Equiv.refl_apply,
        exteriorPower.basis_apply]
      have hs := congrFun (Basis.coe_dualBasis (b.exteriorPower n)) s
      rw [hs, exteriorPower.basis_coord]
      simp only [exteriorPower.ιMultiDual, Basis.coe_dualBasis]
    rw [he]
    exact e.bijective

private theorem pairing_rows_finite {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    (u v : ℕ → M) (x : ⋀[K]^2 (Dual K M)) :
    ∃ S : Submodule K (ℕ → K), S.FG ∧ ∀ i,
      (fun j => exteriorPower.pairingDual K M 2 x (exteriorPower.ιMulti K 2 ![u i, v j])) ∈ S := by
  classical
  have hx : x ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K 2)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨f, rfl⟩ := hy
    -- The rows of a decomposable pairing lie in the span of two restrictions.
    let a : ℕ → K := fun j => f 1 (v j)
    let b : ℕ → K := fun j => f 0 (v j)
    refine ⟨Submodule.span K {a, b}, Submodule.fg_span (by simp), fun i => ?_⟩
    have ha : a ∈ Submodule.span K ({a, b} : Set (ℕ → K)) := Submodule.subset_span (by simp)
    have hb : b ∈ Submodule.span K ({a, b} : Set (ℕ → K)) := Submodule.subset_span (by simp)
    let S := Submodule.span K ({a, b} : Set (ℕ → K))
    convert S.sub_mem (S.smul_mem (f 0 (u i)) ha) (S.smul_mem (f 1 (u i)) hb) using 1
    ext j
    simp [exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_fin_two, a, b]
  | zero =>
    refine ⟨⊥, Submodule.fg_bot, fun _ => ?_⟩
    simp only [map_zero, LinearMap.zero_apply]
    exact (⊥ : Submodule K (ℕ → K)).zero_mem
  | add y z _ _ hy hz =>
    obtain ⟨S, hS, hy⟩ := hy
    obtain ⟨T, hT, hz⟩ := hz
    refine ⟨S ⊔ T, hS.sup hT, fun i => ?_⟩
    simp only [map_add, LinearMap.add_apply]
    exact (S ⊔ T).add_mem (Submodule.mem_sup_left (hy i)) (Submodule.mem_sup_right (hz i))
  | smul c y _ hy =>
    obtain ⟨S, hS, hy⟩ := hy
    refine ⟨S, hS, fun i => ?_⟩
    simp only [map_smul, LinearMap.smul_apply]
    exact S.smul_mem c (hy i)

private noncomputable def alternating_difference {K M : Type} [Field K] [AddCommGroup M]
    [Module K M] (B : M →ₗ[K] Dual K M) : M [⋀^Fin 2]→ₗ[K] K where
  toMultilinearMap :=
    ((MultilinearMap.ofSubsingletonₗ K K M K (0 : Fin 1)).toLinearMap.comp (B - B.flip)).uncurryLeft
  map_eq_zero_of_eq' w i j hij hne := by
    have h : w 0 = w 1 := by
      fin_cases i <;> fin_cases j <;> simp_all
    change B (w 0) (w 1) - B (w 1) (w 0) = 0
    rw [h, sub_self]

private theorem infinite_pairing (K M : Type) [Field K] [AddCommGroup M] [Module K M]
    (hM : ¬ Module.Finite K M) : ¬ Function.Surjective (exteriorPower.pairingDual K M 2) := by
  classical
  intro hsurj
  let I := Free.ChooseBasisIndex K M
  let b := Free.chooseBasis K M
  let : Infinite I := not_finite_iff_infinite.mp (fun h => hM (Module.Finite.of_basis b))
  let e := Infinite.natEmbedding I
  let u : ℕ → M := fun i => b (e (2 * i))
  let v : ℕ → M := fun j => b (e (2 * j + 1))
  let C : I → I → K := fun s t => if ∃ k : ℕ, s = e (2 * k) ∧ t = e (2 * k + 1) then 1 else 0
  let B : M →ₗ[K] Dual K M := b.constr K (fun s => b.constr K (C s))
  have hB (i j : ℕ) : B (u i) (v j) = if i = j then 1 else 0 := by
    simp only [B, u, v, Basis.constr_basis, C, e.injective.eq_iff]
    congr 1
    apply propext
    constructor
    · rintro ⟨k, hk, hk'⟩
      omega
    · rintro rfl
      exact ⟨i, rfl, rfl⟩
  have hflip (i j : ℕ) : B (v j) (u i) = 0 := by
    simp only [B, u, v, Basis.constr_basis, C, e.injective.eq_iff]
    rw [if_neg]
    rintro ⟨k, hk, _⟩
    omega
  -- The alternating form has the identity matrix on the even and odd basis families.
  let F : Dual K (⋀[K]^2 M) := exteriorPower.alternatingMapLinearEquiv (alternating_difference B)
  have hF (i j : ℕ) :
      F (exteriorPower.ιMulti K 2 ![u i, v j]) = if i = j then 1 else 0 := by
    dsimp only [F]
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    change B (u i) (v j) - B (v j) (u i) = _
    rw [hB, hflip, sub_zero]
  obtain ⟨x, hx⟩ := hsurj F
  obtain ⟨S, hS, hrows⟩ := pairing_rows_finite u v x
  simp only [hx, hF] at hrows
  let r (i : ℕ) : S := ⟨_, hrows i⟩
  have hr (i j : ℕ) : (r i : ℕ → K) j = if i = j then 1 else 0 := rfl
  let eval (i : ℕ) : Dual K S := (LinearMap.proj i).comp S.subtype
  have hli : LinearIndependent K r := by
    apply LinearIndependent.of_pairwise_dual_eq_zero_one r eval
    · intro i j hij
      change (r j : ℕ → K) i = 0
      rw [hr, if_neg hij.symm]
    · intro i
      change (r i : ℕ → K) i = 1
      rw [hr, if_pos rfl]
  let := Module.Finite.of_fg hS
  exact (not_infinite_iff_finite.mpr hli.finite) inferInstance

theorem OMA.solution : type_of% @OMA.S_mo_479492.main :=
  ⟨finite_free_pairing, infinite_pairing⟩
