import OMAStatements.S_mo_181084

open scoped BigOperators TensorProduct

namespace OMA.H181084

open OMA.S_mo_181084

noncomputable section

section P1
variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}

lemma weight_mul [CharZero k] : weight k n * (Fintype.card (Equiv.Perm (Fin n)) : k) = 1 :=
  inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

lemma average_of_mem [CharZero k] {x : Tensor k A n} (hx : x ∈ symmetric k A n) :
    average k A n x = x := by
  have h : ∀ σ, permute k A n σ x = x := hx
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply, h,
    Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul, weight_mul, one_smul]

lemma average_mul [CharZero k] {x : Tensor k A n} (hx : x ∈ symmetric k A n) (a : Tensor k A n) :
    average k A n (a * x) = average k A n a * x := by
  have h : ∀ σ, permute k A n σ x = x := hx
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
    map_mul, h, Finset.sum_mul, smul_mul_assoc]

theorem part1 [CharZero k] (I : Ideal (symmetric k A n)) (hI : I.IsMaximal) :
    ∃ J : Ideal (Tensor k A n), J.IsMaximal ∧
        J.comap (symmetric k A n).val.toRingHom = I := by
  let J0 : Ideal (Tensor k A n) :=
    Ideal.span ((fun x : symmetric k A n => (x : Tensor k A n)) '' I)
  have key : ∀ y ∈ J0, ∀ a, project k A n (a * y) ∈ I := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      intro a
      have : project k A n (a * x) = project k A n a * x := Subtype.ext (average_mul x.2 a)
      rw [this]; exact I.mul_mem_left _ hx
    | zero => intro a; simp [I.zero_mem]
    | add y z _ _ hy hz => intro a; rw [mul_add, map_add]; exact I.add_mem (hy a) (hz a)
    | smul b y _ hy => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hy _
  have hJ0 : J0 ≠ ⊤ := by
    intro h
    have h1 := key 1 (h ▸ Submodule.mem_top) 1
    rw [mul_one] at h1
    have : project k A n 1 = 1 := Subtype.ext (average_of_mem (symmetric k A n).one_mem)
    rw [this] at h1
    exact hI.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal J0 hJ0
  refine ⟨J, hJ, ?_⟩
  symm
  apply hI.eq_of_le
  · intro h
    apply hJ.ne_top
    have : (1 : symmetric k A n) ∈ J.comap (symmetric k A n).val.toRingHom :=
      h ▸ Submodule.mem_top
    exact (Ideal.eq_top_iff_one _).2 (by simpa using this)
  · intro x hx
    exact hle (Ideal.subset_span ⟨x, hx, rfl⟩)

end P1

def evalLoc (K : Type*) [Field K] [Algebra ℚ K] (c : K)
    (hc : ∀ g : Polynomial ℚ, Polynomial.aeval (0 : ℚ) g ≠ 0 → Polynomial.aeval c g ≠ 0) :
    LocalPolynomial →ₐ[ℚ] K :=
  IsLocalization.liftAlgHom (M := atZero.primeCompl) (f := Polynomial.aeval c)
    (fun y => by
      apply IsUnit.mk0
      apply hc
      have := y.2
      intro h
      exact this h)

lemma evalLoc_X (K : Type*) [Field K] [Algebra ℚ K] (c : K) hc :
    evalLoc K c hc (algebraMap (Polynomial ℚ) LocalPolynomial Polynomial.X) = c := by
  simp [evalLoc, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]

def tens (K : Type*) [Field K] [Algebra ℚ K] (φ : Fin 2 → (LocalPolynomial →ₐ[ℚ] K)) :
    Tensor ℚ LocalPolynomial 2 →ₐ[ℚ] K :=
  PiTensorProduct.liftAlgHom ((MultilinearMap.mkPiAlgebra ℚ (Fin 2) K).compLinearMap
    (fun i => (φ i).toLinearMap)) (by simp) (by intro x y; simp [Finset.prod_mul_distrib])

lemma tens_tprod (K : Type*) [Field K] [Algebra ℚ K] (φ : Fin 2 → (LocalPolynomial →ₐ[ℚ] K))
    (a : Fin 2 → LocalPolynomial) :
    tens K φ (PiTensorProduct.tprod ℚ a) = ∏ i, φ i (a i) := by
  simp [tens]

abbrev Xl : LocalPolynomial := algebraMap (Polynomial ℚ) LocalPolynomial Polynomial.X

abbrev sT : Tensor ℚ LocalPolynomial 2 :=
  PiTensorProduct.tprod ℚ ![Xl, 1] + PiTensorProduct.tprod ℚ ![1, Xl]

lemma sT_mem : sT ∈ symmetric ℚ LocalPolynomial 2 := by
  intro σ
  have : σ = 1 ∨ σ = Equiv.swap 0 1 := by revert σ; decide
  rcases this with rfl | rfl
  · simp [permute]
    rfl
  · simp [permute, PiTensorProduct.reindex_tprod]
    have h1 : (fun i => ![Xl, 1] ((Equiv.swap (0:Fin 2) 1) i)) = ![1, Xl] := by
      funext i; fin_cases i <;> rfl
    have h2 : (fun i => ![1, Xl] ((Equiv.swap (0:Fin 2) 1) i)) = ![Xl, 1] := by
      funext i; fin_cases i <;> rfl
    rw [h1, h2, add_comm]

lemma tens_sT (K : Type*) [Field K] [Algebra ℚ K] (φ : Fin 2 → (LocalPolynomial →ₐ[ℚ] K)) :
    tens K φ sT = φ 0 Xl + φ 1 Xl := by
  simp [tens_tprod]

lemma comp_one_sub (g : Polynomial ℚ) (h : g.comp (1 - Polynomial.X) = 0) : g = 0 := by
  have : (g.comp (1 - Polynomial.X)).comp (1 - Polynomial.X) = g := by
    rw [Polynomial.comp_assoc]; simp
  rw [← this, h, Polynomial.zero_comp]

abbrev KK := FractionRing (Polynomial ℚ)

lemma hα : ∀ g : Polynomial ℚ, Polynomial.aeval (0 : ℚ) g ≠ 0 →
    Polynomial.aeval (algebraMap (Polynomial ℚ) KK Polynomial.X) g ≠ 0 := by
  intro g hg h
  rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply] at h
  apply hg
  rw [(IsFractionRing.injective (Polynomial ℚ) KK).eq_iff' (map_zero _)] at h
  simp [h]

lemma hβ : ∀ g : Polynomial ℚ, Polynomial.aeval (0 : ℚ) g ≠ 0 →
    Polynomial.aeval (algebraMap (Polynomial ℚ) KK (1 - Polynomial.X)) g ≠ 0 := by
  intro g hg h
  rw [Polynomial.aeval_algebraMap_apply, ← Polynomial.comp_eq_aeval] at h
  apply hg
  rw [(IsFractionRing.injective (Polynomial ℚ) KK).eq_iff' (map_zero _)] at h
  simp [comp_one_sub g h]

lemma part3 : ∃ I J : Ideal (symmetric ℚ LocalPolynomial 2),
    I.IsMaximal ∧ J.IsMaximal ∧ I ≠ J := by
  let q := evalLoc ℚ 0 (fun g hg => hg)
  let φ0 := evalLoc KK _ hα
  let φ1 := evalLoc KK _ hβ
  let s : symmetric ℚ LocalPolynomial 2 := ⟨sT, sT_mem⟩
  have h1 : s ∈ nonunits _ := by
    intro hu
    have := hu.map ((tens ℚ (fun _ => q)).comp (symmetric ℚ LocalPolynomial 2).val)
    simp only [AlgHom.comp_apply, Subalgebra.coe_val, s, tens_sT, q, evalLoc_X] at this
    simp at this
  have h2 : (1 - s) ∈ nonunits _ := by
    intro hu
    have := hu.map ((tens KK ![φ0, φ1]).comp (symmetric ℚ LocalPolynomial 2).val)
    simp only [AlgHom.comp_apply, Subalgebra.coe_val, s, map_sub, map_one,
      Subalgebra.coe_sub, Subalgebra.coe_one, tens_sT, φ0, φ1, evalLoc_X,
      Matrix.cons_val_zero, Matrix.cons_val_one] at this
    simp at this
  obtain ⟨I, hI, hsI⟩ := exists_max_ideal_of_mem_nonunits h1
  obtain ⟨J, hJ, hsJ⟩ := exists_max_ideal_of_mem_nonunits h2
  refine ⟨I, J, hI, hJ, ?_⟩
  rintro rfl
  exact hI.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using I.add_mem hsI hsJ))

lemma simple_iff (q : LocalPolynomial →ₐ[ℚ] ℚ) (hq : Function.Surjective q)
    (V : Type*) [AddCommGroup V] [Module ℚ V] [Module LocalPolynomial V]
    [IsScalarTower ℚ LocalPolynomial V] :
    IsSimpleModule LocalPolynomial V ↔
      ∃ e : V ≃ₗ[ℚ] ℚ, ∀ (a : LocalPolynomial) (v : V), e (a • v) = q a * e v := by
  constructor
  · intro hV
    obtain ⟨I, hImax, ⟨f⟩⟩ := isSimpleModule_iff_quot_maximal.1 hV
    have hker : RingHom.ker q = I := by
      have h1 : (RingHom.ker q).IsMaximal := RingHom.ker_isMaximal_of_surjective q hq
      rw [IsLocalRing.eq_maximalIdeal h1, IsLocalRing.eq_maximalIdeal hImax]
    subst hker
    let Φ := Ideal.quotientKerAlgEquivOfSurjective hq
    refine ⟨(f.restrictScalars ℚ).trans Φ.toLinearEquiv, fun a v => ?_⟩
    simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, map_smul,
      AlgEquiv.toLinearEquiv_apply]
    rw [Algebra.smul_def, map_mul]
    congr 1
  · rintro ⟨e, he⟩
    have : Nontrivial V := ⟨⟨e.symm 1, 0, by simp⟩⟩
    refine { eq_bot_or_eq_top := fun N => ?_ }
    by_cases h : N = ⊥
    · exact Or.inl h
    right
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff N).1 h
    have hev : e v ≠ 0 := by simpa using hv0
    rw [eq_top_iff]
    intro w _
    have : w = (e w / e v) • v := by
      apply e.injective
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hev]
    rw [this]
    exact N.smul_of_tower_mem _ hv

lemma all_scalar (t : Tensor ℚ ℚ 2) : ∃ r : ℚ, t = algebraMap ℚ _ r := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    refine ⟨r * ∏ i, a i, ?_⟩
    have : PiTensorProduct.tprod ℚ a = PiTensorProduct.tprod ℚ (fun i => a i • (1 : ℚ)) := by
      simp
    rw [this, MultilinearMap.map_smul_univ, smul_smul, Algebra.algebraMap_eq_smul_one]
    rfl
  | add x y hx hy =>
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := hy
    exact ⟨r + s, by rw [map_add]⟩

def tensQ : Tensor ℚ ℚ 2 →ₐ[ℚ] ℚ :=
  PiTensorProduct.liftAlgHom (MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ)
    (by simp) (by intro x y; simp [Finset.prod_mul_distrib])

lemma part4 : ∃! I : Ideal (symmetric ℚ ℚ 2), I.IsMaximal := by
  have : Nontrivial (Tensor ℚ ℚ 2) := tensQ.toRingHom.domain_nontrivial
  have : Nontrivial (symmetric ℚ ℚ 2) := inferInstance
  have hbot : ∀ I : Ideal (symmetric ℚ ℚ 2), I.IsMaximal → I = ⊥ := by
    intro I hI
    rw [eq_bot_iff]
    intro x hx
    by_contra hne
    obtain ⟨r, hr⟩ := all_scalar (x : Tensor ℚ ℚ 2)
    have hx' : x = algebraMap ℚ _ r := Subtype.ext hr
    have hr0 : r ≠ 0 := by
      rintro rfl
      apply hne
      rw [hx', map_zero]; exact Submodule.zero_mem _
    have hu : IsUnit x := hx' ▸ (IsUnit.mk0 r hr0).map (algebraMap ℚ (symmetric ℚ ℚ 2))
    exact hI.ne_top (I.eq_top_of_isUnit_mem hx hu)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (symmetric ℚ ℚ 2)
  exact ⟨M, hM, fun J hJ => (hbot J hJ).trans (hbot M hM).symm⟩

end

end OMA.H181084

open OMA.H181084 in
theorem OMA.solution : type_of% @OMA.S_mo_181084.main := by
  intro k A _ _ _ n _
  have hq : Function.Surjective (evalLoc ℚ 0 (fun g hg => hg)) :=
    fun r => ⟨algebraMap ℚ _ r, AlgHom.commutes _ r⟩
  exact ⟨fun I hI => part1 I hI, evalLoc ℚ 0 (fun g hg => hg), hq,
    fun V _ _ _ _ => simple_iff _ hq V, part3, part4⟩
