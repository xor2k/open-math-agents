import OMAStatements.S_mo_165714

namespace OMA.DisproofHelper

open CategoryTheory CategoryTheory.Limits TensorProduct OMA.S_mo_165714

universe u

private abbrev R : Type u := ULift.{u} (ZMod 4)
private abbrev Mod2 : Type u := ULift.{u} (ZMod 2)

private def reduction : R.{u} →+* Mod2.{u} where
  toFun r := ⟨ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) r.down⟩
  map_one' := by simp [ULift.ext_iff]
  map_mul' x y := by simp [ULift.ext_iff]
  map_zero' := by simp [ULift.ext_iff]
  map_add' x y := by simp [ULift.ext_iff]

private instance : Module R.{u} Mod2.{u} := Module.compHom Mod2 reduction

private lemma four_mul (x : ZMod 4) : (4 : ℕ) • x = 0 := by
  revert x
  decide

private lemma exact_two (x : ZMod 4) (hx : (2 : ℕ) • x = 0) :
    ∃ y : ZMod 4, (2 : ℕ) • y = x := by
  revert x
  decide

private lemma two_mod2 (x : ZMod 2) : (2 : ℕ) • x = 0 := by
  revert x
  decide

private noncomputable def A : ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℤ where
  X _ := ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ
  d i j := if (ComplexShape.down ℤ).Rel i j then (2 : ℕ) • 𝟙 _ else 0
  shape i j hij := if_neg hij
  d_comp_d' i j k hij hjk := by
    simp only [hij, hjk, if_true, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      Category.id_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (2 : ℕ) • ((2 : ℕ) • x) = 0
    rw [← mul_nsmul]
    apply MulOpposite.unop_injective
    apply ULift.down_injective
    exact four_mul x.unop.down

private lemma A_diff (s : ℤ) : (A.{u}).d s (s - 1) = (2 : ℕ) • 𝟙 _ :=
  if_pos (by change s - 1 + 1 = s; omega)

private lemma A_acyclic (s : ℤ) : IsZero ((A.{u}).homology s) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  rw [A.exactAt_iff' (s + 1) s (s - 1) (ChainComplex.prev ℤ s) (ChainComplex.next ℤ s),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  change (A.d s (s - 1)) x = 0 at hx
  rw [A_diff] at hx
  have hx' : (2 : ℕ) • x.unop.down = 0 :=
    congrArg (fun z : Rᵐᵒᵖ => z.unop.down) hx
  obtain ⟨y, hy⟩ := exact_two x.unop.down hx'
  refine ⟨MulOpposite.op ⟨y⟩, ?_⟩
  change (A.d (s + 1) s) (MulOpposite.op ⟨y⟩) = x
  have hd : (A.{u}).d (s + 1) s = (2 : ℕ) • 𝟙 _ := if_pos rfl
  rw [hd]
  apply MulOpposite.unop_injective
  apply ULift.down_injective
  exact hy

section Evaluation

variable {S : Type u} [Ring S]

private abbrev reg (S : Type u) [Ring S] : ModuleCat.{u} Sᵐᵒᵖ :=
  ModuleCat.of Sᵐᵒᵖ Sᵐᵒᵖ

private def action (N : ModuleCat.{u} S) : reg S →ₗ[ℤ] N →ₗ[ℤ] N :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun m => AddMonoidHom.toIntLinearMap
        { toFun := fun n => m.unop • n
          map_zero' := smul_zero _
          map_add' := smul_add _ }
      map_zero' := by ext n; exact zero_smul S n
      map_add' := by intro a b; ext n; exact add_smul a.unop b.unop n }

private def eval (N : ModuleCat.{u} S) : balancedTensor (reg S) N →ₗ[ℤ] N :=
  (balancing (reg S) N).liftQ (TensorProduct.lift (action N)) (by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, m, n, rfl⟩
    change TensorProduct.lift (action N) _ = 0
    rw [map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    change (m.unop * a) • n - m.unop • (a • n) = 0
    rw [mul_smul, sub_self])

private lemma eval_tmul (N : ModuleCat.{u} S) (m : reg S) (n : N) :
    eval N ((balancing (reg S) N).mkQ (m ⊗ₜ[ℤ] n)) = m.unop • n := by
  change TensorProduct.lift (action N) (m ⊗ₜ[ℤ] n) = _
  rw [TensorProduct.lift.tmul]
  rfl

private lemma eval_injective (N : ModuleCat.{u} S) : Function.Injective (eval N) := by
  let inv : N →ₗ[ℤ] balancedTensor (reg S) N :=
    (balancing (reg S) N).mkQ.comp (TensorProduct.mk ℤ _ _ (1 : Sᵐᵒᵖ))
  have hinv : inv.comp (eval N) = LinearMap.id := by
    apply Submodule.linearMap_qext
    apply TensorProduct.ext'
    intro m n
    change inv (eval N ((balancing (reg S) N).mkQ (m ⊗ₜ[ℤ] n))) =
      (balancing (reg S) N).mkQ (m ⊗ₜ[ℤ] n)
    rw [eval_tmul]
    symm
    change (balancing (reg S) N).mkQ (m ⊗ₜ[ℤ] n) =
      (balancing (reg S) N).mkQ ((1 : Sᵐᵒᵖ) ⊗ₜ[ℤ] (m.unop • n))
    apply sub_eq_zero.mp
    rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    apply Submodule.subset_span
    exact ⟨m.unop, 1, n, by rw [smul_eq_mul, mul_one, MulOpposite.op_unop]⟩
  intro x y h
  have key (z : balancedTensor (reg S) N) : inv (eval N z) = z :=
    DFunLike.congr_fun hinv z
  rw [← key x, ← key y, h]

private lemma regular_flat : RightFlat (reg S) := by
  intro N N' g hg
  have hnat : (eval N').comp (((balancedTensorRight (reg S)).map g).hom) =
      (g.hom.restrictScalars ℤ).comp (eval N) := by
    apply Submodule.linearMap_qext
    apply TensorProduct.ext'
    intro m n
    change eval N' ((balancing (reg S) N').mkQ (m ⊗ₜ[ℤ] g n)) =
      g (eval N ((balancing (reg S) N).mkQ (m ⊗ₜ[ℤ] n)))
    rw [eval_tmul, eval_tmul, map_smul]
  intro x y h
  apply eval_injective N
  apply hg
  change ((g.hom.restrictScalars ℤ).comp (eval N)) x =
    ((g.hom.restrictScalars ℤ).comp (eval N)) y
  rw [← hnat]
  exact congrArg (eval N') h

end Evaluation

private lemma tor_zero_left {M : ModuleCat.{u} Rᵐᵒᵖ}
    (hM : IsZero M) (p : ℕ) (N : ModuleCat.{u} R) : IsZero (tor p M N) := by
  let P : ProjectiveResolution N := (HasProjectiveResolution.out (Z := N)).some
  refine IsZero.of_iso ?_ (P.isoLeftDerivedObj (balancedTensorRight M) p)
  apply ShortComplex.isZero_homology_of_isZero_X₂
  rw [IsZero.iff_id_eq_zero]
  have hm : 𝟙 M = 0 := hM.eq_of_src _ _
  have h := congrArg (fun f => ((balancedTensorFunctor (R := R)).map f).app (P.complex.X p)) hm
  change 𝟙 (((balancedTensorFunctor (R := R)).obj M).obj (P.complex.X p)) = 0
  simpa using h

private def C : ChainComplex (ModuleCat.{u} R) ℤ where
  X _ := ModuleCat.of R Mod2
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := comp_zero

private lemma diagonal_zero (p : ℕ) (q : ℤ) : IsZero (torDiagonal (A.{u}) C p q) := by
  unfold torDiagonal
  rw [IsZero.iff_id_eq_zero]
  apply Limits.Sigma.hom_ext
  intro st
  rw [Category.comp_id, comp_zero]
  exact (tor_zero_left (A_acyclic st.val.1) p _).eq_of_src _ _

private lemma sign_smul_zero {X Y : ModuleCat.{u} ℤ} (a : ℤˣ) :
    a • (0 : X ⟶ Y) = 0 := by
  change (a : ℤ) • (0 : X ⟶ Y) = 0
  exact smul_zero a.val

private lemma tensor_two (i : ℤ) (z : balancedTensor (reg R.{u}) (C.X i)) :
    (2 : ℕ) • z = 0 := by
  apply eval_injective (C.X i)
  rw [map_nsmul, map_zero]
  exact ULift.down_injective (two_mod2 (eval (C.X i) z).down)

private lemma tensor_diff (j j' : ℤ) : (tensorComplex (A.{u}) C).d j j' = 0 := by
  rw [HomologicalComplex.mapBifunctor.d_eq]
  have h₁ : HomologicalComplex.mapBifunctor.D₁ (A.{u}) C balancedTensorFunctor
      (ComplexShape.down ℤ) j j' = 0 := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i₁ i₂ h
    rw [HomologicalComplex.mapBifunctor.ι_D₁, comp_zero]
    have hr : (ComplexShape.down ℤ).Rel i₁ ((ComplexShape.down ℤ).next i₁) := by
      rw [ChainComplex.next]
      change i₁ - 1 + 1 = i₁
      omega
    rw [HomologicalComplex.mapBifunctor.d₁_eq' (A.{u}) (C.{u}) balancedTensorFunctor
      (ComplexShape.down ℤ) hr i₂ j', ChainComplex.next]
    let f : reg R.{u} ⟶ reg R.{u} := A.d i₁ (i₁ - 1)
    have hf : f = (2 : ℕ) • 𝟙 _ := A_diff i₁
    have hz : ((balancedTensorFunctor (R := R)).map f).app (C.X i₂) = 0 := by
      rw [hf, Functor.map_nsmul, CategoryTheory.Functor.map_id]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      exact tensor_two i₂ z
    erw [hz, zero_comp]
    exact sign_smul_zero _
  have h₂ : HomologicalComplex.mapBifunctor.D₂ (A.{u}) C balancedTensorFunctor
      (ComplexShape.down ℤ) j j' = 0 := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i₁ i₂ h
    rw [HomologicalComplex.mapBifunctor.ι_D₂, comp_zero]
    have hr : (ComplexShape.down ℤ).Rel i₂ ((ComplexShape.down ℤ).next i₂) := by
      rw [ChainComplex.next]
      change i₂ - 1 + 1 = i₂
      omega
    rw [HomologicalComplex.mapBifunctor.d₂_eq' (A.{u}) (C.{u}) balancedTensorFunctor
      (ComplexShape.down ℤ) i₁ hr j']
    simp [C]
    exact sign_smul_zero _
  rw [h₁, h₂, add_zero]

private lemma tensor_homology_nonzero : ¬ IsZero ((tensorComplex (A.{u}) C).homology 0) := by
  let T := tensorComplex (A.{u}) C
  have hf : (T.sc 0).f = 0 := tensor_diff _ _
  have hg : (T.sc 0).g = 0 := tensor_diff _ _
  have iso : T.homology 0 ≅ T.X 0 :=
    (ShortComplex.HomologyData.ofZeros (T.sc 0) hf hg).left.homologyIso
  intro hz
  have hX : IsZero (T.X 0) := IsZero.of_iso hz iso.symm
  let N := ModuleCat.of (R.{u}) Mod2
  let f : T.X 0 ⟶ ModuleCat.of ℤ N :=
    HomologicalComplex.mapBifunctorDesc (K₁ := A.{u}) (K₂ := C.{u})
      (F := balancedTensorFunctor) (c := ComplexShape.down ℤ)
      (fun _ _ _ => ModuleCat.ofHom (eval N))
  let ι := HomologicalComplex.ιMapBifunctor (A.{u}) C balancedTensorFunctor
    (ComplexShape.down ℤ) 0 0 0 rfl
  have h : ι ≫ f = 0 := by
    rw [hX.eq_of_src f 0, comp_zero]
  have he : ι ≫ f = ModuleCat.ofHom (eval N) := by
    apply HomologicalComplex.ι_mapBifunctorDesc
  rw [he] at h
  let z := (balancing (reg R) N).mkQ ((1 : Rᵐᵒᵖ) ⊗ₜ[ℤ] (⟨1⟩ : Mod2))
  have hz' : eval N z = 0 := congrArg
    (fun g : (balancedTensorRight (reg R)).obj N ⟶ ModuleCat.of ℤ N => g z) h
  change eval N ((balancing (reg R) N).mkQ ((1 : Rᵐᵒᵖ) ⊗ₜ[ℤ] (⟨1⟩ : Mod2))) = 0 at hz'
  rw [eval_tmul, MulOpposite.unop_one, one_smul] at hz'
  exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg ULift.down hz')

private lemma zero_of_convergence {E : HomologySpectralSequence.{u}}
    {H : ℤ → ModuleCat.{u} ℤ}
    (hpage : ∀ p q : ℤ, IsZero ((E.page 2).X (p, q)))
    (hconv : ConvergesTo E H) (n : ℤ) : IsZero (H n) := by
  obtain ⟨P, F, hmono, hbound, hiso⟩ := hconv
  have hstep (p : ℤ) : F n p = F n (p - 1) := by
    have hlim : IsZero (P.limit (p, n - p)) := by
      haveI : Subsingleton ((E.page 2).X (p, n - p)) :=
        ModuleCat.isZero_iff_subsingleton.mp (hpage p (n - p))
      apply ModuleCat.isZero_iff_subsingleton.mpr
      exact Quot.Subsingleton
    obtain ⟨iso⟩ := hiso p (n - p)
    have hp : p + (n - p) = n := by omega
    rw [hp] at iso
    have hs : Subsingleton (subquotient (F n p) (F n (p - 1))) :=
      ModuleCat.isZero_iff_subsingleton.mp (IsZero.of_iso hlim iso.symm)
    apply le_antisymm _ (hmono n (by omega))
    intro x hx
    let Z := F n p
    letI : Module ℤ Z := Z.module
    let B : Submodule ℤ Z := (F n (p - 1)).comap Z.subtype
    let y : Z := ⟨x, hx⟩
    have h₀ : (Submodule.Quotient.mk y : Z ⧸ B) = 0 := @Subsingleton.elim _ hs _ _
    have hy : y ∈ B := (Submodule.Quotient.mk_eq_zero B).mp h₀
    exact hy
  have hconst (p : ℤ) : F n p = F n 0 := by
    induction p using Int.induction_on with
    | zero => rfl
    | succ k ih => simpa only [add_sub_cancel_right, ih] using hstep (k + 1)
    | pred k ih => rw [← hstep (-k), ih]
  obtain ⟨lower, upper, hbot, htop⟩ := hbound n
  have hbt : (⊥ : Submodule ℤ (H n)) = ⊤ := by
    rw [← hbot, ← htop, hconst lower, hconst upper]
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have hzero (x : H n) : x = 0 := by
    rw [← Submodule.mem_bot (R := ℤ), hbt]
    exact Submodule.mem_top
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

end OMA.DisproofHelper

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165714.main) := by
  open OMA.DisproofHelper CategoryTheory CategoryTheory.Limits in
  intro hmain
  obtain ⟨E, hneg, hsecond, hconv⟩ := hmain R A C (fun _ => regular_flat)
  have hpage (p q : ℤ) : IsZero ((E.page 2).X (p, q)) := by
    by_cases hp : p < 0
    · exact hneg 2 le_rfl p q hp
    · obtain ⟨iso⟩ := hsecond p.toNat q
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ p)] at iso
      exact IsZero.of_iso (diagonal_zero p.toNat q) iso
  exact tensor_homology_nonzero (zero_of_convergence hpage hconv 0)
