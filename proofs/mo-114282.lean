import OMAStatements.S_mo_114282

namespace OMA.P114282

open CategoryTheory TensorProduct Pointwise

/-- projective dimension at most `n` -/
abbrev PD (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] (n : ℕ) : Prop :=
  HasProjectiveDimensionLE (ModuleCat.of R M) n

section general

variable {R : Type} [CommRing R]

lemma pd_zero {M : Type} [AddCommGroup M] [Module R M] : PD R M 0 ↔ Module.Projective R M := by
  unfold PD
  rw [← projective_iff_hasProjectiveDimensionLE_zero, ← IsProjective.iff_projective]

lemma pd_mono {M : Type} [AddCommGroup M] [Module R M] {m n : ℕ} (h : m ≤ n) (hM : PD R M m) :
    PD R M n := by
  have : HasProjectiveDimensionLT (ModuleCat.of R M) (m + 1) := hM
  exact hasProjectiveDimensionLT_of_ge _ (m + 1) (n + 1) (by omega)

lemma pd_ses {K F M : Type} [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F]
    [AddCommGroup M] [Module R M] (f : K →ₗ[R] F) (g : F →ₗ[R] M) (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) [hF : Module.Projective R F] (n : ℕ) :
    PD R M (n + 1) ↔ PD R K n := by
  let S : ShortComplex (ModuleCat.{0} R) := ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
    (by ext x; exact hfg.apply_apply_eq_zero x)
  have hS : S.ShortExact :=
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr hfg
      mono_f := (ModuleCat.mono_iff_injective _).mpr hf
      epi_g := (ModuleCat.epi_iff_surjective _).mpr hg }
  have : Projective S.X₂ := (IsProjective.iff_projective (R := R) F).mp hF
  exact hS.hasProjectiveDimensionLT_X₃_iff n this

lemma pd_retract {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (s : M →ₗ[R] N) (r : N →ₗ[R] M) (h : r ∘ₗ s = LinearMap.id) (n : ℕ) (hN : PD R N n) :
    PD R M n := by
  have e : Retract (ModuleCat.of R M) (ModuleCat.of R N) :=
    { i := ModuleCat.ofHom s
      r := ModuleCat.ofHom r
      retract := by rw [← ModuleCat.ofHom_comp, h]; rfl }
  have : HasProjectiveDimensionLT (ModuleCat.of R N) (n + 1) := hN
  exact e.hasProjectiveDimensionLT (n + 1)

lemma pd_quot (I : Ideal R) (n : ℕ) : PD R (R ⧸ I) (n + 1) ↔ PD R I n :=
  pd_ses I.subtype I.mkQ I.injective_subtype (LinearMap.exact_subtype_mkQ I) I.mkQ_surjective n

end general

/-! ### Depth zero -/

lemma mk_one_eq_zero {R : Type} [CommRing R] (J : Ideal R) {M : Type} [AddCommGroup M] [Module R M]
    (m : M) : (1 : R ⧸ J) ⊗ₜ[R] m = 0 ↔ m ∈ J • (⊤ : Submodule R M) := by
  have h : LinearMap.ker (TensorProduct.mk R (R ⧸ J) M 1) = J • (⊤ : Submodule R M) :=
    LinearMap.ker_tensorProductMk M
  rw [← h, LinearMap.mem_ker]
  rfl

lemma exists_one_tmul {R : Type} [CommRing R] (J : Ideal R) {M : Type} [AddCommGroup M] [Module R M]
    (z : (R ⧸ J) ⊗[R] M) : ∃ m : M, (1 : R ⧸ J) ⊗ₜ[R] m = z :=
  TensorProduct.mk_surjective R M (R ⧸ J) Ideal.Quotient.mk_surjective z

/-- Over a noetherian local ring of depth zero every finite module of finite projective dimension
is free. -/
lemma free_of_depth_zero {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (s : R)
    (hs : s ≠ 0) (hsm : ∀ a ∈ IsLocalRing.maximalIdeal R, s * a = 0) (n : ℕ) :
    ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M], PD R M n → Module.Free R M := by
  induction n with
  | zero =>
    intro M _ _ _ h
    have := pd_zero.mp h
    exact Module.free_of_flat_of_isLocalRing
  | succ n ih =>
    intro M _ _ _ h
    obtain ⟨F, _, _, _, _, g, hg⟩ := Module.exists_finite_presentation R M
    have hex : Function.Exact (LinearMap.ker g).subtype g := LinearMap.exact_subtype_ker_map g
    have hK := (pd_ses (K := LinearMap.ker g) (F := F) (M := M) (LinearMap.ker g).subtype g
      (Submodule.injective_subtype _) hex hg n).mp h
    have hKf : Module.Free R (LinearMap.ker g) := ih _ hK
    -- the inclusion of the kernel stays injective modulo the maximal ideal
    have hinj : Function.Injective
        ((LinearMap.ker g).subtype.lTensor (IsLocalRing.ResidueField R)) := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨v, rfl⟩ := exists_one_tmul (IsLocalRing.maximalIdeal R) z
      have hz' : (1 : R ⧸ IsLocalRing.maximalIdeal R) ⊗ₜ[R] (v : F) = 0 := hz
      rw [mk_one_eq_zero] at hz'
      have h1 : s • (v : F) = 0 := by
        have : ∀ y ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R F), s • y = 0 := by
          intro y hy
          refine Submodule.smul_induction_on hy (fun r hr m _ => ?_) (fun a b ha hb => ?_)
          · rw [smul_smul, hsm r hr, zero_smul]
          · rw [smul_add, ha, hb, add_zero]
        exact this _ hz'
      have h2 : s • v = 0 := Subtype.ext h1
      let b := Module.Free.chooseBasis R (LinearMap.ker g)
      have h3 : ∀ i, b.repr v i ∈ IsLocalRing.maximalIdeal R := by
        intro i
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        have h4 : s * b.repr v i = 0 := by
          have := congrArg (fun w => b.repr w i) h2
          simpa using this
        exact hs (hu.mul_left_eq_zero.mp h4)
      change (1 : R ⧸ IsLocalRing.maximalIdeal R) ⊗ₜ[R] v = 0
      rw [mk_one_eq_zero, ← b.linearCombination_repr v, Finsupp.linearCombination_apply]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (h3 i) trivial
    obtain ⟨l, hl⟩ := (IsLocalRing.split_injective_iff_lTensor_residueField_injective _).mpr hinj
    have hl' : ∀ v : LinearMap.ker g, l v = v := fun v => congrArg (fun m => m v) hl
    -- the quotient is a direct summand
    have hker : LinearMap.ker g ≤ LinearMap.ker (LinearMap.id - (LinearMap.ker g).subtype ∘ₗ l) := by
      intro v hv
      have := hl' ⟨v, hv⟩
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
      have h5 : l v = ⟨v, hv⟩ := this
      rw [h5]
      exact sub_self _
    let t : M →ₗ[R] F := ((LinearMap.ker g).liftQ _ hker) ∘ₗ (g.quotKerEquivOfSurjective hg).symm.toLinearMap
    have ht : g ∘ₗ t = LinearMap.id := by
      ext m
      obtain ⟨y, rfl⟩ := hg m
      have h6 : (g.quotKerEquivOfSurjective hg).symm (g y) = (LinearMap.ker g).mkQ y := by
        rw [LinearEquiv.symm_apply_eq]; rfl
      have h7 : t (g y) = y - (l y : F) := by
        change (LinearMap.ker g).liftQ _ hker ((g.quotKerEquivOfSurjective hg).symm (g y)) = _
        rw [h6]; rfl
      change g (t (g y)) = g y
      rw [h7, map_sub, LinearMap.mem_ker.mp (l y).2, sub_zero]
    have : Module.Projective R M := Module.Projective.of_split t g ht
    exact Module.free_of_flat_of_isLocalRing

/-! ### Reduction modulo a regular element -/

lemma reduce_ses {A : Type} [CommRing A] (x : A) {K F M : Type} [AddCommGroup K] [Module A K]
    [AddCommGroup F] [Module A F] [AddCommGroup M] [Module A M] (f : K →ₗ[A] F) (g : F →ₗ[A] M)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    [Module.Projective A F] (hM : IsSMulRegular M x) (n : ℕ) :
    PD (A ⧸ Ideal.span {x}) ((A ⧸ Ideal.span {x}) ⊗[A] M) (n + 1) ↔
      PD (A ⧸ Ideal.span {x}) ((A ⧸ Ideal.span {x}) ⊗[A] K) n := by
  refine pd_ses (f.baseChange (A ⧸ Ideal.span {x})) (g.baseChange (A ⧸ Ideal.span {x})) ?_ ?_ ?_ n
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨v, rfl⟩ := exists_one_tmul (Ideal.span {x}) z
    have hz' : (1 : A ⧸ Ideal.span {x}) ⊗ₜ[A] f v = 0 := hz
    rw [mk_one_eq_zero, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at hz'
    obtain ⟨y, -, hy⟩ := hz'
    have h2 : g y = 0 := by
      apply hM
      change x • g y = x • (0 : M)
      rw [← map_smul, hy, smul_zero]
      exact hfg.apply_apply_eq_zero v
    obtain ⟨y', rfl⟩ := (hfg y).mp h2
    rw [mk_one_eq_zero, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨y', trivial, hf (by rw [map_smul, hy])⟩
  · exact lTensor_exact (A ⧸ Ideal.span {x}) hfg hg
  · exact LinearMap.lTensor_surjective (A ⧸ Ideal.span {x}) hg

lemma pd_reduce {A : Type} [CommRing A] (x : A) (n : ℕ) :
    ∀ (M : Type) [AddCommGroup M] [Module A M], IsSMulRegular M x → IsSMulRegular A x → PD A M n →
      PD (A ⧸ Ideal.span {x}) ((A ⧸ Ideal.span {x}) ⊗[A] M) n := by
  induction n with
  | zero =>
    intro M _ _ _ _ h
    have := pd_zero.mp h
    exact pd_zero.mpr inferInstance
  | succ n ih =>
    intro M _ _ hM hA h
    obtain ⟨g, hg⟩ : ∃ g : (M →₀ A) →ₗ[A] M, Function.Surjective g :=
      ⟨Finsupp.linearCombination A id, Finsupp.linearCombination_id_surjective A M⟩
    have hex : Function.Exact (LinearMap.ker g).subtype g := LinearMap.exact_subtype_ker_map g
    have hK := (pd_ses (K := LinearMap.ker g) (F := M →₀ A) (M := M) (LinearMap.ker g).subtype g
      (Submodule.injective_subtype _) hex hg n).mp h
    have hF : IsSMulRegular (M →₀ A) x := by
      intro a b hab
      ext i
      exact hA (congrArg (fun w => w i) hab)
    have hKr : IsSMulRegular (LinearMap.ker g) x := by
      intro a b hab
      exact Subtype.ext (hF (congrArg Subtype.val hab))
    exact (reduce_ses (K := LinearMap.ker g) (F := M →₀ A) (M := M) x (LinearMap.ker g).subtype g
      (Submodule.injective_subtype _) hex hg hM n).mpr (ih (LinearMap.ker g) hKr hA hK)

/-! ### Ideals with free conormal module, in terms of generators -/

/-- `v` generates `I`, and is independent modulo `I`. -/
def Gen {A : Type} [CommRing A] (I : Ideal A) {r : ℕ} (v : Fin r → A) : Prop :=
  Ideal.span (Set.range v) = I ∧ ∀ c : Fin r → A, ∑ i, c i * v i ∈ I ^ 2 → ∀ i, c i ∈ I

lemma gen_mem {A : Type} [CommRing A] {I : Ideal A} {r : ℕ} {v : Fin r → A} (h : Gen I v) (i : Fin r) :
    v i ∈ I := by
  rw [← h.1]; exact Ideal.subset_span ⟨i, rfl⟩

lemma not_le_associated {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {r : ℕ}
    (v : Fin (r + 1) → A) (hv : Gen I v) (n : ℕ) (hpd : PD A (A ⧸ I) n) (p : Ideal A)
    (hp : p ∈ associatedPrimes A A) : ¬ I ≤ p := by
  intro hIp
  obtain ⟨hprime, a, ha⟩ := isAssociatedPrime_iff.mp (AssociatedPrimes.mem_iff.mp hp)
  have hmem : ∀ t : A, t ∈ p ↔ t * a = 0 := by
    intro t
    rw [ha, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
  let R := Localization.AtPrime p
  let L := (ModuleCat.of A (A ⧸ I)).localizedModule p.primeCompl
  let f : (A ⧸ I) →ₗ[A] L := (ModuleCat.of A (A ⧸ I)).localizedModuleMkLinearMap p.primeCompl
  have hf : IsLocalizedModule p.primeCompl f :=
    ModuleCat.localizedModule_isLocalizedModule (ModuleCat.of A (A ⧸ I)) p.primeCompl
  have : HasProjectiveDimensionLE (ModuleCat.of A (A ⧸ I)) n := hpd
  have h1 : PD R L n := ModuleCat.localizedModule_hasProjectiveDimensionLE n p.primeCompl _
  have hfin : Module.Finite R L := Module.Finite.of_isLocalizedModule p.primeCompl f
  have hfree : Module.Free R L := by
    refine free_of_depth_zero (algebraMap A R a) ?_ ?_ n L h1
    · intro h0
      obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl R a).mp h0
      exact t.2 ((hmem t).mpr ht)
    · intro z hz
      rw [← Localization.AtPrime.map_eq_maximalIdeal] at hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨q, hq, rfl⟩
        rw [← map_mul, mul_comm, (hmem q).mp hq, map_zero]
      · exact mul_zero _
      · intro b c _ _ hb hc
        rw [mul_add, hb, hc, add_zero]
      · intro b c _ hc
        rw [smul_eq_mul, mul_left_comm, hc, mul_zero]
  have hnt : Nontrivial L := by
    refine ⟨⟨f 1, 0, fun h0 => ?_⟩⟩
    obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl f).mp h0
    apply t.2
    apply hIp
    have h2 : (t : A) • (1 : A ⧸ I) = 0 := ht
    rw [Algebra.smul_def, mul_one] at h2
    exact Ideal.Quotient.eq_zero_iff_mem.mp h2
  have hv0 := gen_mem hv 0
  have hz : algebraMap A R (v 0) = 0 := by
    have : FaithfulSMul R L := inferInstance
    apply FaithfulSMul.eq_of_smul_eq_smul (α := L)
    intro l
    rw [zero_smul, algebraMap_smul]
    obtain ⟨⟨m, t⟩, hmt⟩ := IsLocalizedModule.surj p.primeCompl f l
    have h3 : (t : A) • l = f m := hmt
    have h4 : v 0 • m = 0 := by
      obtain ⟨m', rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [Algebra.smul_def]
      have : algebraMap A (A ⧸ I) (v 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hv0
      rw [this, zero_mul]
    apply (IsLocalizedModule.smul_injective f t)
    change (t : A) • (v 0 • l) = (t : A) • (0 : L)
    rw [smul_comm, h3, ← map_smul, h4, map_zero, smul_zero]
  obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl R (v 0)).mp hz
  apply t.2
  apply hIp
  have h5 := hv.2 (Pi.single 0 (t : A)) (by
    rw [Finset.sum_eq_single 0]
    · rw [Pi.single_eq_same, ht]; exact zero_mem _
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h) 0
  rwa [Pi.single_eq_same] at h5

/-- a regular element of `I` which is part of a minimal system of generators -/
lemma exists_regular {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (I : Ideal A)
    (hI : I ≠ ⊤) {r : ℕ} (v : Fin (r + 1) → A) (hv : Gen I v) (n : ℕ) (hpd : PD A (A ⧸ I) n) :
    ∃ x ∈ I, IsSMulRegular A x ∧ x ∉ IsLocalRing.maximalIdeal A * I := by
  classical
  by_contra! hcon
  have hfin : (associatedPrimes A A).Finite := associatedPrimes.finite A A
  let mI := IsLocalRing.maximalIdeal A * I
  have hcov : (I : Set A) ⊆ ⋃ i ∈ ((insert mI hfin.toFinset : Finset (Ideal A)) : Set (Ideal A)),
      ((id i : Ideal A) : Set A) := by
    intro x hx
    simp only [Set.mem_iUnion]
    by_cases hr : IsSMulRegular A x
    · exact ⟨mI, by simp, hcon x hx hr⟩
    · have h1 : x ∈ ⋃ p ∈ associatedPrimes A A, (p : Set A) := by
        rw [biUnion_associatedPrimes_eq_compl_regular]
        exact hr
      simp only [Set.mem_iUnion] at h1
      obtain ⟨p, hp, hxp⟩ := h1
      exact ⟨p, by simp [hp], hxp⟩
  obtain ⟨i, hi, hIi⟩ := (Ideal.subset_union_prime (f := (id : Ideal A → Ideal A)) mI mI (by
    intro i hi h1 _
    rcases Finset.mem_insert.mp hi with h | h
    · exact absurd h h1
    · exact (hfin.mem_toFinset.mp h).isPrime)).mp hcov
  rcases Finset.mem_insert.mp hi with h | h
  · have h2 : I ≤ IsLocalRing.maximalIdeal A * I := by rw [h] at hIi; exact hIi
    have h3 : I = ⊥ := by
      refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal A) I
        (IsNoetherian.noetherian I) h2 (IsLocalRing.maximalIdeal_le_jacobson _)
    have h4 := hv.2 (fun _ => 1) (by
      have : ∀ i, v i = 0 := fun i => by
        have := gen_mem hv i
        rw [h3] at this
        exact (Submodule.mem_bot _).mp this
      simp [this]) 0
    exact hI ((Ideal.eq_top_iff_one I).mpr h4)
  · exact not_le_associated I v hv n hpd i (hfin.mem_toFinset.mp h) hIi

/-- exchange one generator for `x` -/
lemma exchange {A : Type} [CommRing A] [IsLocalRing A] (I : Ideal A) {r : ℕ} (v : Fin (r + 1) → A)
    (hv : Gen I v) (x : A) (hx : x ∈ I) (hxm : x ∉ IsLocalRing.maximalIdeal A * I) :
    ∃ w : Fin r → A, Ideal.span (insert x (Set.range w)) = I ∧
      ∀ (d : A) (c : Fin r → A), d * x + ∑ i, c i * w i ∈ I ^ 2 → d ∈ I ∧ ∀ i, c i ∈ I := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (show x ∈ Ideal.span (Set.range v) by
    rw [hv.1]; exact hx)
  obtain ⟨j, hj⟩ : ∃ j, IsUnit (c j) := by
    by_contra! h
    apply hxm
    rw [← hc]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul
      ((IsLocalRing.mem_maximalIdeal _).mpr (h i)) (gen_mem hv i)
  obtain ⟨u, hu⟩ := hj
  refine ⟨v ∘ j.succAbove, ?_, ?_⟩
  · apply le_antisymm
    · rw [Ideal.span_le]
      rintro y (rfl | ⟨i, rfl⟩)
      · exact hx
      · exact gen_mem hv _
    · conv_lhs => rw [← hv.1]
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      have hw : ∀ i, v (j.succAbove i) ∈ Ideal.span (insert x (Set.range (v ∘ j.succAbove))) :=
        fun i => Ideal.subset_span (Or.inr ⟨i, rfl⟩)
      rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨i, rfl⟩
      · rw [Fin.sum_univ_succAbove _ k] at hc
        have h1 : v k = ↑u⁻¹ * (x - ∑ i, c (k.succAbove i) * v (k.succAbove i)) := by
          rw [← hc, ← hu, add_sub_cancel_right, Units.inv_mul_cancel_left]
        rw [SetLike.mem_coe, h1]
        exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.subset_span (Or.inl rfl))
          (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hw i)))
      · exact hw i
  · intro d e hde
    let g : Fin (r + 1) → A := j.insertNth (α := fun _ => A) 0 e
    have hg : ∑ k, g k * v k = ∑ i, e i * v (j.succAbove i) := by
      rw [Fin.sum_univ_succAbove _ j]
      simp [g]
    have h1 := hv.2 (fun k => d * c k + g k) (by
      have : ∑ k, (d * c k + g k) * v k = d * x + ∑ i, e i * v (j.succAbove i) := by
        rw [← hg, ← hc, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [this]; exact hde)
    have hd : d ∈ I := by
      have h2 := h1 j
      simp only [g, Fin.insertNth_apply_same, add_zero, ← hu] at h2
      have h3 := I.mul_mem_right (↑u⁻¹ : A) h2
      rwa [mul_assoc, Units.mul_inv, mul_one] at h3
    refine ⟨hd, fun i => ?_⟩
    have h2 := h1 (j.succAbove i)
    simp only [g, Fin.insertNth_apply_succAbove] at h2
    exact (Ideal.add_mem_iff_right I (I.mul_mem_right _ hd)).mp h2

section reduction

variable {A : Type} [CommRing A] (I : Ideal A) (x : A) (hx : x ∈ I) {r : ℕ} (w : Fin r → A)
  (hsp : Ideal.span (insert x (Set.range w)) = I)
  (hind : ∀ (d : A) (c : Fin r → A), d * x + ∑ i, c i * w i ∈ I ^ 2 → d ∈ I ∧ ∀ i, c i ∈ I)

include hsp in
lemma span_reduce : Ideal.span (Set.range fun i => Ideal.Quotient.mk (Ideal.span {x}) (w i)) =
    I.map (Ideal.Quotient.mk (Ideal.span {x})) := by
  conv_rhs => rw [← hsp]
  rw [Ideal.map_span, Set.image_insert_eq, Ideal.Quotient.mk_singleton_self, Ideal.span_insert_zero,
    ← Set.range_comp]
  rfl

include hsp hind in
lemma gen_reduce : Gen (I.map (Ideal.Quotient.mk (Ideal.span {x})))
    (fun i => Ideal.Quotient.mk (Ideal.span {x}) (w i)) := by
  refine ⟨span_reduce I x w hsp, fun c hc i => ?_⟩
  choose c' hc' using fun i => Ideal.Quotient.mk_surjective (I := Ideal.span {x}) (c i)
  have h1 : ∑ i, c i * Ideal.Quotient.mk (Ideal.span {x}) (w i) =
      Ideal.Quotient.mk (Ideal.span {x}) (∑ i, c' i * w i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hc']
  rw [h1, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hc
  obtain ⟨y, hy, hyc⟩ := hc
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hyc)
  have h2 := (hind a c' (by
    have : a * x + ∑ i, c' i * w i = y := by rw [ha]; ring
    rw [this]; exact hy)).2 i
  rw [← hc' i]
  exact Ideal.mem_map_of_mem _ h2

include hx hsp hind in
/-- the reduction of `I` is a direct summand of `I / x I` -/
lemma summand : ∃ (s : (I.map (Ideal.Quotient.mk (Ideal.span {x}))) →ₗ[A ⧸ Ideal.span {x}]
      (A ⧸ Ideal.span {x}) ⊗[A] I)
    (t : (A ⧸ Ideal.span {x}) ⊗[A] I →ₗ[A ⧸ Ideal.span {x}]
      (I.map (Ideal.Quotient.mk (Ideal.span {x})))), t ∘ₗ s = LinearMap.id := by
  let l : I →ₗ[A] (I.map (Ideal.Quotient.mk (Ideal.span {x}))) :=
    { toFun := fun i => ⟨Ideal.Quotient.mk _ (i : A), Ideal.mem_map_of_mem _ i.2⟩
      map_add' := fun a b => Subtype.ext (map_add _ _ _)
      map_smul' := fun a b => Subtype.ext (by
        change Ideal.Quotient.mk _ (a * (b : A)) = a • Ideal.Quotient.mk _ (b : A)
        rw [map_mul, Algebra.smul_def]; rfl) }
  let t := l.liftBaseChange (A ⧸ Ideal.span {x})
  have ht : ∀ i : I, t (1 ⊗ₜ i) = l i := fun i => by
    rw [LinearMap.liftBaseChange_tmul, one_smul]
  have hw : ∀ i, w i ∈ I := fun i => by rw [← hsp]; exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)
  let e : Fin r → (A ⧸ Ideal.span {x}) ⊗[A] I := fun i => 1 ⊗ₜ ⟨w i, hw i⟩
  let W := Submodule.span (A ⧸ Ideal.span {x}) (Set.range e)
  have hsum : ∀ c : Fin r → A, ∑ i, Ideal.Quotient.mk (Ideal.span {x}) (c i) • e i =
      1 ⊗ₜ (∑ i, c i • (⟨w i, hw i⟩ : I)) := by
    intro c
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_smul]
    exact algebraMap_smul (A ⧸ Ideal.span {x}) (c i) (e i)
  have hcoe : ∀ c : Fin r → A, ((∑ i, c i • (⟨w i, hw i⟩ : I) : I) : A) = ∑ i, c i * w i := by
    intro c
    rw [Submodule.coe_sum]
    rfl
  have hbij : Function.Bijective (t.domRestrict W) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨y, hy⟩ h0
      have h0' : t y = 0 := h0
      apply Subtype.ext
      change y = 0
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hy
      choose c' hc' using fun i => Ideal.Quotient.mk_surjective (I := Ideal.span {x}) (c i)
      have h1 : ∑ i, c i • e i = 1 ⊗ₜ (∑ i, c' i • (⟨w i, hw i⟩ : I)) := by
        rw [← hsum]
        exact Finset.sum_congr rfl fun i _ => by rw [hc']
      rw [h1, ht] at h0'
      have h2 : Ideal.Quotient.mk (Ideal.span {x}) ((∑ i, c' i • (⟨w i, hw i⟩ : I) : I) : A) = 0 :=
        congrArg Subtype.val h0'
      rw [Ideal.Quotient.eq_zero_iff_mem] at h2
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h2
      have h3 : -a ∈ I := (hind (-a) c' (by
        rw [← hcoe, ← ha, neg_mul, neg_add_cancel]; exact zero_mem _)).1
      have h4 : a ∈ I := by simpa using I.neg_mem h3
      rw [h1, mk_one_eq_zero, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨⟨a, h4⟩, trivial, Subtype.ext ?_⟩
      change x * a = _
      rw [← ha, mul_comm]
    · rintro ⟨y, hy⟩
      have hy' := hy
      rw [← span_reduce I x w hsp] at hy'
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hy'
      refine ⟨⟨∑ i, c i • e i, Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩, ?_⟩
      change t (∑ i, c i • e i) = _
      apply Subtype.ext
      refine Eq.trans ?_ hc
      rw [map_sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ht]
      rfl
  let E := LinearEquiv.ofBijective (t.domRestrict W) hbij
  refine ⟨W.subtype ∘ₗ E.symm.toLinearMap, t, ?_⟩
  apply LinearMap.ext
  intro y
  exact E.apply_symm_apply y

end reduction

lemma main_aux (r : ℕ) : ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (I : Ideal A)
    (_ : I ≠ ⊤) (v : Fin r → A) (_ : Gen I v) (n : ℕ) (_ : PD A (A ⧸ I) n),
    ∃ rs : List A, RingTheory.Sequence.IsWeaklyRegular A rs ∧ Ideal.ofList rs = I ∧ rs.length = r := by
  induction r with
  | zero =>
    intro A _ _ _ I hI v hv n hpd
    refine ⟨[], RingTheory.Sequence.IsWeaklyRegular.nil A A, ?_, rfl⟩
    rw [Ideal.ofList_nil, ← hv.1, Set.range_eq_empty, Ideal.span_empty]
  | succ r ih =>
    intro A _ _ _ I hI v hv n hpd
    obtain ⟨x, hx, hreg, hxm⟩ := exists_regular I hI v hv n hpd
    obtain ⟨w, hsp, hind⟩ := exchange I v hv x hx hxm
    have hxI : Ideal.span {x} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hx
    have hcomap : (I.map (Ideal.Quotient.mk (Ideal.span {x}))).comap (Ideal.Quotient.mk (Ideal.span {x})) = I := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker, sup_eq_left.mpr hxI]
    have hJ : I.map (Ideal.Quotient.mk (Ideal.span {x})) ≠ ⊤ := by
      intro h
      rw [h, Ideal.comap_top] at hcomap
      exact hI hcomap.symm
    have hnt : Nontrivial (A ⧸ Ideal.span {x}) :=
      Ideal.Quotient.nontrivial_iff.mpr fun h => hI (top_le_iff.mp (h ▸ hxI))
    have hloc : IsLocalRing (A ⧸ Ideal.span {x}) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective
    have h1 : PD A I n := (pd_quot I n).mp (pd_mono (Nat.le_succ n) hpd)
    have hregI : IsSMulRegular I x := by
      intro a b hab
      exact Subtype.ext (hreg (congrArg Subtype.val hab))
    have h2 := pd_reduce x n I hregI hreg h1
    obtain ⟨s, t, hst⟩ := summand I x hx w hsp hind
    have h3 := (pd_quot _ n).mpr (pd_retract s t hst n h2)
    obtain ⟨rs, hrs, hrsJ, hlen⟩ := ih (A ⧸ Ideal.span {x}) _ hJ _ (gen_reduce I x w hsp hind) _ h3
    obtain ⟨rs', rfl⟩ := List.map_surjective_iff.mpr
      (Ideal.Quotient.mk_surjective (I := Ideal.span {x})) rs
    refine ⟨x :: rs', ?_, ?_, by simpa using hlen⟩
    · rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
      refine ⟨hreg, ?_⟩
      have h4 : RingTheory.Sequence.IsWeaklyRegular (A ⧸ Ideal.span {x}) rs' :=
        (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (A ⧸ Ideal.span {x})
          (A ⧸ Ideal.span {x}) rs').mp hrs
      have h5 : (x • (⊤ : Submodule A A)) = Ideal.span {x} := by
        rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
      exact (LinearEquiv.isWeaklyRegular_congr (Submodule.quotEquivOfEq _ _ h5) rs').mpr h4
    · rw [Ideal.ofList_cons, ← hcomap, ← hrsJ, ← Ideal.map_ofList,
        Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker, sup_comm]

lemma gen_of_free {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (I : Ideal A)
    (hI : I ≠ ⊤) (hfree : Module.Free (A ⧸ I) I.Cotangent) :
    ∃ v : Fin (Module.finrank (A ⧸ I) I.Cotangent) → A, Gen I v := by
  have hnt : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have hfin : Module.Finite (A ⧸ I) I.Cotangent :=
    have : Module.Finite A I.Cotangent :=
      Module.Finite.of_surjective I.toCotangent I.toCotangent_surjective
    Module.Finite.of_restrictScalars_finite A (A ⧸ I) I.Cotangent
  let b := Module.finBasis (A ⧸ I) I.Cotangent
  choose v hv using fun i => I.toCotangent_surjective (b i)
  have hsmul : ∀ (c : A) (z : I.Cotangent), Ideal.Quotient.mk I c • z = c • z :=
    fun c z => algebraMap_smul (A ⧸ I) c z
  have hsum : ∀ c : Fin (Module.finrank (A ⧸ I) I.Cotangent) → A,
      I.toCotangent (∑ i, c i • v i) = ∑ i, Ideal.Quotient.mk I (c i) • b i := by
    intro c
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hv, hsmul]
  have hcoe : ∀ c : Fin (Module.finrank (A ⧸ I) I.Cotangent) → A,
      ((∑ i, c i • v i : I) : A) = ∑ i, c i * (v i : A) := by
    intro c
    rw [Submodule.coe_sum]
    rfl
  refine ⟨fun i => v i, ?_, ?_⟩
  · apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact (v i).2
    · refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := I) (IsNoetherian.noetherian I)
        ((IsLocalRing.le_maximalIdeal hI).trans (IsLocalRing.maximalIdeal_le_jacobson _)) ?_
      intro y hy
      choose c hc using fun i => Ideal.Quotient.mk_surjective (I := I) (b.repr (I.toCotangent ⟨y, hy⟩) i)
      have h1 : I.toCotangent ⟨y, hy⟩ = I.toCotangent (∑ i, c i • v i) := by
        rw [hsum]
        refine (b.sum_repr (I.toCotangent ⟨y, hy⟩)).symm.trans ?_
        exact Finset.sum_congr rfl fun i _ => by rw [hc]
      rw [Ideal.toCotangent_eq, hcoe] at h1
      have h2 : y = ∑ i, c i * (v i : A) + (y - ∑ i, c i * (v i : A)) := by ring
      rw [h2]
      refine Submodule.add_mem_sup ?_ ?_
      · exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      · rw [smul_eq_mul, ← pow_two]; exact h1
  · intro c hc i
    have h1 : I.toCotangent (∑ i, c i • v i) = 0 := by
      rw [Ideal.toCotangent_eq_zero, hcoe]; exact hc
    rw [hsum] at h1
    have h2 := Fintype.linearIndependent_iff.mp b.linearIndependent _ h1 i
    exact Ideal.Quotient.eq_zero_iff_mem.mp h2

end OMA.P114282

theorem OMA.solution : type_of% @OMA.S_mo_114282.main := by
  intro A _ _ _ I hI hpd hfree
  obtain ⟨v, hv⟩ := OMA.P114282.gen_of_free I hI hfree
  obtain ⟨n, hn⟩ := (CategoryTheory.projectiveDimension_ne_top_iff _).mp hpd
  obtain ⟨rs, h1, h2, h3⟩ := OMA.P114282.main_aux _ A I hI v hv n hn
  refine ⟨rs, ?_, h2, h3⟩
  refine RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal A (fun a ha => ?_) h1
  apply IsLocalRing.le_maximalIdeal hI
  rw [← h2]
  exact Ideal.subset_span ha
