import OMAStatements.S_mo_433961

open OMA.S_mo_433961
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

private lemma oma_projective_finite_type (n : ℕ) :
    LocallyOfFiniteType (projectiveSpaceMap n) := by
  let : GradedRing (projectiveGrading n) := MvPolynomial.gradedAlgebra
  have ht : IsScalarTower ℂ (projectiveGrading n 0) (MvPolynomial (Fin (n + 1)) ℂ) :=
    IsScalarTower.of_algebraMap_eq (R := ℂ) (S := projectiveGrading n 0)
      (A := MvPolynomial (Fin (n + 1)) ℂ) (fun _ => rfl)
  let : Algebra.FiniteType (projectiveGrading n 0) (MvPolynomial (Fin (n + 1)) ℂ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  have hs : Function.Surjective (algebraMap ℂ (projectiveGrading n 0)) := by
    intro x
    have hx : (x : MvPolynomial (Fin (n + 1)) ℂ) ∈
        MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0 := x.property
    rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.one_eq_span] at hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨a, Subtype.ext (by simpa [Algebra.smul_def] using ha)⟩
  let : IsZariskiLocalAtSource (@LocallyOfFiniteType) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.FiniteType)
  apply IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType)
    (Proj.affineOpenCover (projectiveGrading n)).openCover
  intro i
  change ((d : ℕ+) × ↥(projectiveGrading n (d : ℕ))) at i
  change LocallyOfFiniteType (Proj.awayι (projectiveGrading n) i.2.val i.2.property i.1.pos ≫
    projectiveSpaceMap n)
  rw [projectiveSpaceMap, ← Category.assoc, Proj.awayι_toSpecZero,
    ← Spec.map_comp]
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
  exact RingHom.FiniteType.comp
    (RingHom.finiteType_algebraMap.mpr
      (HomogeneousLocalization.Away.finiteType i.2.val i.1 i.2.property))
    (RingHom.FiniteType.of_surjective _ hs)

private lemma oma_quasiProjective_finite_type {Y : Scheme} {f : Y ⟶ complexSpec}
    (hf : QuasiProjective f) : LocallyOfFiniteType f := by
  obtain ⟨n, i, hi, rfl⟩ := hf
  let := oma_projective_finite_type n
  infer_instance

private def oma_mul_tensor {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (I : Ideal A) : I ⊗[A] M →ₗ[A] M :=
  (TensorProduct.lid A M).toLinearMap.comp (LinearMap.rTensor M I.subtype)

@[local simp] private lemma oma_mul_tensor_tmul {A M : Type*}
    [CommRing A] [AddCommGroup M] [Module A M] (I : Ideal A) (a : I) (x : M) :
    oma_mul_tensor I (a ⊗ₜ[A] x) = (a : A) • x := by
  simp [oma_mul_tensor]

private lemma oma_range_mul_tensor {A P M : Type*} [CommRing A]
    [AddCommGroup P] [Module A P] [AddCommGroup M] [Module A M]
    (I : Ideal A) (g : P →ₗ[A] M) :
    ((oma_mul_tensor I).comp (LinearMap.lTensor I g)).range = I • g.range := by
  apply le_antisymm
  · rintro x ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using (I • g.range).zero_mem
    | tmul a p =>
      simpa only [LinearMap.comp_apply, LinearMap.lTensor_tmul, oma_mul_tensor_tmul] using
        (Submodule.smul_mem_smul a.property (LinearMap.mem_range_self g p) :
          (a : A) • g p ∈ I • g.range)
    | add x y hx hy =>
      simpa only [map_add] using (I • g.range).add_mem hx hy
  · rw [Submodule.smul_le]
    rintro a ha x ⟨p, rfl⟩
    exact ⟨(⟨a, ha⟩ : I) ⊗ₜ[A] p, by simp⟩

private lemma oma_mul_tensor_natural {A P M : Type*} [CommRing A]
    [AddCommGroup P] [Module A P] [AddCommGroup M] [Module A M]
    (I : Ideal A) (u : P →ₗ[A] M) (t : I ⊗[A] P) :
    oma_mul_tensor I (LinearMap.lTensor I u t) = u (oma_mul_tensor I t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp
  | add x y hx hy => simp [hx, hy]

private lemma oma_ker_le_smul {A B P M : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup P] [Module B P] [Module A P] [IsScalarTower A B P]
    [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]
    [Module.Flat A M] (I : Ideal A) (f : P →ₗ[B] M) (hf : Function.Surjective f)
    (hk : f.ker ≤ I.map (algebraMap A B) • ⊤) :
    f.ker ≤ I.map (algebraMap A B) • f.ker := by
  let g := f.restrictScalars A
  intro p hp
  have hin : p ∈ I • (⊤ : Submodule A P) := by
    have h : p ∈ (I.map (algebraMap A B) • (⊤ : Submodule B P)).restrictScalars A := hk hp
    rwa [Ideal.smul_restrictScalars, Submodule.restrictScalars_top] at h
  have hr := oma_range_mul_tensor I (LinearMap.id : P →ₗ[A] P)
  rw [LinearMap.range_id] at hr
  obtain ⟨t, ht⟩ := hr ▸ hin
  have ht' : oma_mul_tensor I t = p := by simpa using ht
  have hm : Function.Injective (oma_mul_tensor (M := M) I) :=
    (TensorProduct.lid A M).injective.comp
      (Module.Flat.rTensor_preserves_injective_linearMap I.subtype Subtype.val_injective)
  have he : LinearMap.lTensor I g t = 0 := by
    apply hm
    rw [map_zero]
    rw [oma_mul_tensor_natural, ht']
    exact hp
  have hex := lTensor_exact I (LinearMap.exact_subtype_ker_map g) hf
  obtain ⟨w, hw⟩ := (hex t).mp he
  have hmem : p ∈ I • g.ker := by
    rw [← Submodule.range_subtype (p := g.ker), ← oma_range_mul_tensor]
    exact ⟨w, by simpa only [LinearMap.comp_apply, hw] using ht'⟩
  have hout : p ∈ (I.map (algebraMap A B) • f.ker).restrictScalars A := by
    rw [Ideal.smul_restrictScalars, ← LinearMap.ker_restrictScalars]
    exact hmem
  exact hout

private lemma oma_free_of_fiber {A B M : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [AddCommGroup M] [Module B M] [Module.Finite B M]
    (hflat : letI : Module A M := Module.compHom M (algebraMap A B); Module.Flat A M)
    (hfree : Module.Free (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B))
      ((B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B)) ⊗[B] M)) :
    Module.Free B M := by
  classical
  let I := IsLocalRing.maximalIdeal A
  let J := I.map (algebraMap A B)
  let Q := B ⧸ J
  let T := Q ⊗[B] M
  have hj : J ≤ IsLocalRing.maximalIdeal B := IsLocalRing.map_maximalIdeal_le _
  have hproper : J ≠ ⊤ := ne_top_of_le_ne_top
    (Ideal.IsMaximal.ne_top (inferInstance : (IsLocalRing.maximalIdeal B).IsMaximal)) hj
  let : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hproper
  have hjac : J ≤ (⊥ : Ideal B).jacobson := by
    rwa [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
  let q : M →ₗ[B] T :=
    (TensorProduct.quotTensorEquivQuotSMul M J).symm.toLinearMap.comp (J • ⊤ : Submodule B M).mkQ
  have hq : Function.Surjective q :=
    (TensorProduct.quotTensorEquivQuotSMul M J).symm.surjective.comp (Submodule.mkQ_surjective _)
  have hq0 (x : M) : q x = 0 ↔ x ∈ J • (⊤ : Submodule B M) := by
    change (TensorProduct.quotTensorEquivQuotSMul M J).symm (Submodule.Quotient.mk x) = 0 ↔ _
    rw [← map_zero (TensorProduct.quotTensorEquivQuotSMul M J).symm,
      (TensorProduct.quotTensorEquivQuotSMul M J).symm.injective.eq_iff]
    exact Submodule.Quotient.mk_eq_zero _
  let : Module.Finite B T := Module.Finite.of_surjective q hq
  let : Module.Finite Q T := Module.Finite.of_restrictScalars_finite B Q T
  let : Module.Free Q T := hfree
  let ι := Module.Free.ChooseBasisIndex Q T
  let b : Module.Basis ι Q T := Module.Free.chooseBasis Q T
  let : Finite ι := Module.Finite.finite_basis b
  choose v hv using fun i : ι => hq (b i)
  let f : (ι →₀ B) →ₗ[B] M := Finsupp.linearCombination B v
  let e : (ι →₀ Q) ≃ₗ[B] T := b.repr.symm.restrictScalars B
  let p : (ι →₀ B) →ₗ[B] (ι →₀ Q) := Finsupp.mapRange.linearMap (Algebra.linearMap B Q)
  have hp : Function.Surjective p :=
    Finsupp.mapRange_surjective (Algebra.linearMap B Q) (map_zero _)
      (Ideal.Quotient.mk_surjective (I := J))
  have hd (x : ι →₀ B) : q (f x) = e (p x) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single i c =>
      change q ((Finsupp.linearCombination B v) (Finsupp.single i c)) =
        b.repr.symm ((Finsupp.mapRange.linearMap (Algebra.linearMap B Q)) (Finsupp.single i c))
      rw [Finsupp.linearCombination_single, map_smul, hv, Finsupp.mapRange.linearMap_apply,
        Finsupp.mapRange_single, Module.Basis.repr_symm_single]
      exact (IsScalarTower.algebraMap_smul Q c (b i)).symm
  have hfs : Function.Surjective f := by
    let N := f.range
    have hc : (⊤ : Submodule B (M ⧸ N)) ≤ J • ⊤ := by
      intro y _
      obtain ⟨x, rfl⟩ := N.mkQ_surjective y
      obtain ⟨u, hu⟩ := hp (e.symm (q x))
      have hz : q (x - f u) = 0 := by
        rw [map_sub, hd, hu, e.apply_symm_apply, sub_self]
      have hm : N.mkQ (x - f u) ∈ (J • (⊤ : Submodule B M)).map N.mkQ :=
        ⟨x - f u, (hq0 _).mp hz, rfl⟩
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr N.mkQ_surjective] at hm
      have hf0 : N.mkQ (f u) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr ⟨u, rfl⟩
      simpa only [map_sub, hf0, sub_zero] using hm
    have hc0 := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot J ⊤
      (Module.Finite.fg_top (R := B) (M := M ⧸ N)) hc hjac
    apply LinearMap.range_eq_top.mp
    apply top_unique
    intro x _
    have hx : N.mkQ x ∈ (⊤ : Submodule B (M ⧸ N)) := Submodule.mem_top
    rw [hc0] at hx
    exact (Submodule.Quotient.mk_eq_zero N).mp hx
  have hfk : f.ker ≤ J • ⊤ := by
    intro x hx
    have hf0 : f x = 0 := hx
    have hp0 : p x = 0 := by
      apply e.injective
      rw [map_zero, ← hd, hf0, map_zero]
    have hxi (i : ι) : x i ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact DFunLike.congr_fun hp0 i
    have hsingle (i : ι) : Finsupp.single i (x i) ∈ J • (⊤ : Submodule B (ι →₀ B)) := by
      rw [← mul_one (x i), ← smul_eq_mul, ← Finsupp.smul_single]
      exact Submodule.smul_mem_smul (hxi i) Submodule.mem_top
    have hsum : x.sum Finsupp.single ∈ J • (⊤ : Submodule B (ι →₀ B)) :=
      Submodule.sum_mem _ (fun i _ => hsingle i)
    rwa [Finsupp.sum_single] at hsum
  let : Module A M := Module.compHom M (algebraMap A B)
  let : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let : Module.Flat A M := hflat
  have hk : f.ker ≤ J • f.ker := oma_ker_le_smul I f hfs hfk
  have hfker : f.ker = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot J _ (IsNoetherian.noetherian _) hk hjac
  exact Module.Free.of_equiv (LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hfker, hfs⟩)

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_433961.main := by
  intro X S f g _ _ hf hg F hF hflat z _ _ hfree
  let π := pullback.snd f g
  let A := S.presheaf.stalk (π z)
  let B := (pullback f g : Scheme).presheaf.stalk z
  let M := Stalk F z
  let : Module B M := stalkModule F z
  let : Algebra A B := (π.stalkMap z).hom.toAlgebra
  have : IsLocalHom (algebraMap A B) := by
    change IsLocalHom (π.stalkMap z).hom
    infer_instance
  have : LocallyOfFiniteType f := oma_quasiProjective_finite_type hf
  have : LocallyOfFiniteType g := oma_quasiProjective_finite_type hg
  have : LocallyOfFiniteType π := by
    dsimp [π]
    infer_instance
  have : LocallyOfFiniteType (π ≫ g) := inferInstance
  have : IsLocallyNoetherian complexSpec := isLocallyNoetherian_Spec.mpr inferInstance
  have : IsLocallyNoetherian (pullback f g : Scheme) :=
    LocallyOfFiniteType.isLocallyNoetherian (π ≫ g)
  have : IsNoetherianRing B := by
    dsimp [B]
    infer_instance
  have : IsLocalRing A := by dsimp [A]; infer_instance
  have : IsLocalRing B := by dsimp [B]; infer_instance
  have : Module.Finite B M := by
    obtain ⟨U, hz, n, a, ha⟩ := hF.2 z
    apply Module.Finite.of_fg_top
    rw [← ha z hz]
    exact Submodule.fg_span (Set.finite_range _)
  exact oma_free_of_fiber (A := A) (B := B) (M := M) (hflat z) hfree
