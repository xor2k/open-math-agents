import OMAStatements.S_mo_490542

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace OMA.P490542

open OMA.S_mo_490542

section Projective

variable (K : Type) [CommRing K] (n : ℕ)

abbrev Gr := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K

lemma algebraMap_zero_surj : Function.Surjective (algebraMap K (Gr K n 0)) := by
  intro x
  have hx : (x : MvPolynomial (Fin (n + 1)) K).totalDegree = 0 :=
    Nat.le_zero.mp (MvPolynomial.IsHomogeneous.totalDegree_le x.2)
  refine ⟨MvPolynomial.coeff 0 (x : MvPolynomial (Fin (n + 1)) K), Subtype.ext ?_⟩
  exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hx).symm

instance projSpace_proper : IsProper (projSpaceStr K n) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap K (Gr K n 0)))) :=
    IsClosedImmersion.spec_of_surjective _ (algebraMap_zero_surj K n)
  have : IsScalarTower K (Gr K n 0) (MvPolynomial (Fin (n + 1)) K) :=
    ⟨fun a b c => smul_mul_assoc a (b : MvPolynomial (Fin (n + 1)) K) c⟩
  have : Algebra.FiniteType (Gr K n 0) (MvPolynomial (Fin (n + 1)) K) :=
    Algebra.FiniteType.of_restrictScalars_finiteType K _ _
  unfold projSpaceStr
  infer_instance

variable {K n}

lemma X_deg (i : Fin (n + 1)) : (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K) ∈ Gr K n 1 :=
  MvPolynomial.isHomogeneous_X K i

/-- the coordinate `X j / X i` on the chart `i` -/
noncomputable def ratio (i j : Fin (n + 1)) :
    HomogeneousLocalization.Away (Gr K n) (MvPolynomial.X i) :=
  HomogeneousLocalization.Away.mk (Gr K n) (X_deg i) 1 (MvPolynomial.X j)
    (by simpa using X_deg j)

/-- the inclusion of the chart `i` -/
noncomputable abbrev chart (i : Fin (n + 1)) :
    Spec (CommRingCat.of (HomogeneousLocalization.Away (Gr K n) (MvPolynomial.X i))) ⟶ projSpace K n :=
  Proj.awayι (Gr K n) (MvPolynomial.X i) (X_deg i) one_pos

/-- the ring map from the chart ring given by the values of the coordinates -/
noncomputable def chartHom {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1) :
    HomogeneousLocalization.Away (Gr K n) (MvPolynomial.X i) →+* B :=
  (IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K))
    (MvPolynomial.X i) (g := (MvPolynomial.aeval b : MvPolynomial (Fin (n + 1)) K →ₐ[K] B).toRingHom)
    (by simp [hb])).comp (algebraMap _ _)

lemma chartHom_apply {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1)
    (z : HomogeneousLocalization.Away (Gr K n) (MvPolynomial.X i)) :
    chartHom (K := K) i b hb z = IsLocalization.Away.lift
      (S := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K))
      (MvPolynomial.X i) (g := (MvPolynomial.aeval b : MvPolynomial (Fin (n + 1)) K →ₐ[K] B).toRingHom)
      (by simp [hb]) z.val := rfl

lemma chartHom_ratio {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1) (j : Fin (n + 1)) :
    chartHom (K := K) i b hb (ratio i j) = b j := by
  have h1 : (ratio i j).val * algebraMap (MvPolynomial (Fin (n + 1)) K)
      (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K)) (MvPolynomial.X i) =
      algebraMap (MvPolynomial (Fin (n + 1)) K) _ (MvPolynomial.X j) := by
    simp only [ratio, HomogeneousLocalization.Away.val_mk, pow_one]
    rw [Localization.mk_eq_mk'_apply]
    exact IsLocalization.mk'_spec _ _ ⟨MvPolynomial.X i, _⟩
  have h2 := congrArg (IsLocalization.Away.lift
    (S := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K))
    (MvPolynomial.X i) (g := (MvPolynomial.aeval b : MvPolynomial (Fin (n + 1)) K →ₐ[K] B).toRingHom)
    (by simp [hb])) h1
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h2
  simpa [chartHom_apply, hb] using h2

lemma chartHom_const {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1) (c : K) :
    chartHom (K := K) i b hb (HomogeneousLocalization.fromZeroRingHom (Gr K n) _
      (algebraMap K (Gr K n 0) c)) = algebraMap K B c := by
  have h1 : (HomogeneousLocalization.fromZeroRingHom (Gr K n)
      (Submonoid.powers (MvPolynomial.X i)) (algebraMap K (Gr K n 0) c)).val =
      algebraMap (MvPolynomial (Fin (n + 1)) K)
        (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K)) (MvPolynomial.C c) := by
    exact Localization.mk_one_eq_algebraMap
      (M := Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K)) _
  rw [chartHom_apply, h1, IsLocalization.Away.lift_eq]
  simp

/-- the morphism to projective space with homogeneous coordinates `b`, where `b i = 1` -/
noncomputable def toProj {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1) : Spec (CommRingCat.of B) ⟶ projSpace K n :=
  Spec.map (CommRingCat.ofHom (chartHom (K := K) i b hb)) ≫ chart i

lemma toProj_str {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1) :
    toProj (K := K) i b hb ≫ projSpaceStr K n = Spec.map (CommRingCat.ofHom (algebraMap K B)) := by
  simp only [toProj, chart, projSpaceStr, Category.assoc]
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext c
  exact chartHom_const i b hb c

lemma chartHom_surj {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1) (h : Algebra.adjoin K (Set.range b) = ⊤) :
    Function.Surjective (chartHom (K := K) i b hb) := by
  intro y
  have hy : y ∈ Algebra.adjoin K (Set.range b) := by rw [h]; trivial
  induction hy using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact ⟨_, chartHom_ratio i b hb j⟩
  | algebraMap c => exact ⟨_, chartHom_const i b hb c⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy; exact ⟨u + v, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy; exact ⟨u * v, map_mul _ _ _⟩

lemma toProj_immersion {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1) (h : Algebra.adjoin K (Set.range b) = ⊤) :
    IsImmersion (toProj (K := K) i b hb) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (chartHom (K := K) i b hb))) :=
    IsClosedImmersion.spec_of_surjective _ (chartHom_surj i b hb h)
  unfold toProj
  infer_instance

/-- An algebra with `n` generators embeds in projective space of dimension `n`. -/
lemma embed {B : Type} [CommRing B] [Algebra K B] (a : Fin n → B)
    (h : Algebra.adjoin K (Set.range a) = ⊤) :
    ∃ f : Spec (CommRingCat.of B) ⟶ projSpace K n, IsImmersion f ∧
      f ≫ projSpaceStr K n = Spec.map (CommRingCat.ofHom (algebraMap K B)) := by
  refine ⟨toProj (K := K) 0 (Fin.cons 1 a) rfl, toProj_immersion _ _ _ ?_, toProj_str _ _ _⟩
  rw [← top_le_iff, ← h]
  apply Algebra.adjoin_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i.succ, by simp⟩

lemma iSup_chart : ⨆ i : Fin (n + 1), (chart (K := K) i).opensRange = ⊤ := by
  have h := Proj.iSup_basicOpen_eq_top' (Gr K n) (fun i : Fin (n + 1) => MvPolynomial.X i)
    (fun i => ⟨1, X_deg i⟩) (by
      rw [← top_le_iff]
      intro p _
      have hp : p ∈ Algebra.adjoin K (Set.range (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K)) := by
        rw [MvPolynomial.adjoin_range_X]; trivial
      induction hp using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin hx
      | algebraMap c =>
        exact (Algebra.adjoin (Gr K n 0) _).algebraMap_mem (algebraMap K (Gr K n 0) c)
      | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
      | mul x y _ _ hx hy => exact mul_mem (hx trivial) (hy trivial))
  rw [← h]
  congr 1
  funext i
  exact Proj.opensRange_awayι (Gr K n) _ (X_deg i) one_pos

lemma exists_chart (x : projSpace K n) : ∃ i : Fin (n + 1), x ∈ (chart (K := K) i).opensRange := by
  have h : x ∈ (⨆ i : Fin (n + 1), (chart (K := K) i).opensRange) := by rw [iSup_chart]; trivial
  exact Opens.mem_iSup.mp h

/-- Coordinates of one point in two charts. -/
lemma ratio_rel {T : Type} [CommRing T] (i j l : Fin (n + 1))
    (f : HomogeneousLocalization.Away (Gr K n) (MvPolynomial.X i) →+* T)
    (g : HomogeneousLocalization.Away (Gr K n) (MvPolynomial.X j) →+* T)
    (h : Spec.map (CommRingCat.ofHom f) ≫ chart i = Spec.map (CommRingCat.ofHom g) ≫ chart j) :
    g (ratio j l) * f (ratio i j) = f (ratio i l) := by
  let e := Proj.pullbackAwayιIso (Gr K n) (X_deg i) one_pos (X_deg j) one_pos
    (x := MvPolynomial.X i * MvPolynomial.X j) rfl
  let t := pullback.lift _ _ h ≫ e.hom
  let r := (Spec.preimage t).hom
  have ht : Spec.map (CommRingCat.ofHom r) = t := by simp [r]
  have h1 : f = r.comp (HomogeneousLocalization.awayMap (Gr K n) (X_deg j) rfl) := by
    have : CommRingCat.ofHom f = CommRingCat.ofHom
        (HomogeneousLocalization.awayMap (Gr K n) (X_deg j) rfl) ≫ CommRingCat.ofHom r := by
      apply Spec.map_injective
      rw [Spec.map_comp, ht]
      have q := Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left (Gr K n) (X_deg i) one_pos (X_deg j) one_pos
        (x := MvPolynomial.X i * MvPolynomial.X j) rfl
      change _ = (pullback.lift _ _ h ≫ e.hom) ≫ _
      rw [Category.assoc, q]
      exact (pullback.lift_fst _ _ _).symm
    exact congrArg CommRingCat.Hom.hom this
  have h2 : g = r.comp (HomogeneousLocalization.awayMap (Gr K n) (X_deg i) (mul_comm _ _)) := by
    have : CommRingCat.ofHom g = CommRingCat.ofHom
        (HomogeneousLocalization.awayMap (Gr K n) (X_deg i) (mul_comm _ _)) ≫ CommRingCat.ofHom r := by
      apply Spec.map_injective
      rw [Spec.map_comp, ht]
      have q := Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right (Gr K n) (X_deg i) one_pos (X_deg j) one_pos
        (x := MvPolynomial.X i * MvPolynomial.X j) rfl
      change _ = (pullback.lift _ _ h ≫ e.hom) ≫ _
      rw [Category.assoc, q]
      exact (pullback.lift_snd _ _ _).symm
    exact congrArg CommRingCat.Hom.hom this
  rw [h1, h2]
  simp only [RingHom.comp_apply, ← map_mul]
  congr 1
  apply HomogeneousLocalization.val_injective
  simp only [ratio, HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.Away.val_mk, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, pow_one]
  ring

end Projective

/-! ### Chart rings are generated by the coordinates -/

lemma aeval_homog {K B : Type} [CommRing K] [CommRing B] (φ : K →+* B) {n d : ℕ}
    (p : MvPolynomial (Fin n) K) (hp : p.IsHomogeneous d) (c : B) (b : Fin n → B) :
    MvPolynomial.eval₂ φ (fun i => c * b i) p = c ^ d * MvPolynomial.eval₂ φ b p := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : ∑ i, m i = d := by
    have := hp (MvPolynomial.mem_support_iff.mp hm)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

lemma chart_gen {K : Type} [CommRing K] {n : ℕ} (i : Fin (n + 1))
    (z : HomogeneousLocalization.Away (Gr K n) (MvPolynomial.X i)) :
    ∃ p : MvPolynomial (Fin (n + 1)) K, z = MvPolynomial.eval₂
      ((HomogeneousLocalization.fromZeroRingHom (Gr K n) _).comp (algebraMap K (Gr K n 0)))
      (ratio i) p := by
  obtain ⟨d, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (Gr K n) (X_deg i) z
  refine ⟨a, HomogeneousLocalization.val_injective _ ?_⟩
  have ha' : a.IsHomogeneous d := by simpa using ha
  let L := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K)
  let v : HomogeneousLocalization.Away (Gr K n) (MvPolynomial.X i) →+* L := algebraMap _ _
  let x : L := algebraMap (MvPolynomial (Fin (n + 1)) K) L (MvPolynomial.X i)
  have hx : IsUnit x := IsLocalization.Away.algebraMap_isUnit _
  have h1 : ∀ j, x * v (ratio i j) = algebraMap (MvPolynomial (Fin (n + 1)) K) L (MvPolynomial.X j) := by
    intro j
    change _ * (ratio i j).val = _
    simp only [ratio, HomogeneousLocalization.Away.val_mk, pow_one]
    rw [Localization.mk_eq_mk'_apply, mul_comm]
    exact IsLocalization.mk'_spec _ _ ⟨MvPolynomial.X i, _⟩
  have h0 : ∀ c, v (HomogeneousLocalization.fromZeroRingHom (Gr K n) _ (algebraMap K (Gr K n 0) c)) =
      algebraMap (MvPolynomial (Fin (n + 1)) K) L (MvPolynomial.C c) := fun c =>
    Localization.mk_one_eq_algebraMap
      (M := Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K)) _
  apply (hx.pow d).mul_left_cancel
  have h2 : x ^ d * (HomogeneousLocalization.Away.mk (Gr K n) (X_deg i) d a ha).val =
      algebraMap (MvPolynomial (Fin (n + 1)) K) L a := by
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk'_apply, mul_comm]
    have := IsLocalization.mk'_spec (M := Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K)) L a
      ⟨(MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K) ^ d, ⟨d, rfl⟩⟩
    rw [map_pow] at this
    exact this
  rw [h2]
  change _ = x ^ d * v _
  rw [MvPolynomial.hom_eval₂, ← aeval_homog _ a ha']
  have h3 : (v.comp ((HomogeneousLocalization.fromZeroRingHom (Gr K n) _).comp
      (algebraMap K (Gr K n 0)))) = (algebraMap (MvPolynomial (Fin (n + 1)) K) L).comp MvPolynomial.C := by
    ext c; exact h0 c
  have h4 : (fun j => x * v (ratio i j)) =
      (algebraMap (MvPolynomial (Fin (n + 1)) K) L) ∘ MvPolynomial.X := by
    funext j; exact h1 j
  rw [h3, h4]
  have h5 := MvPolynomial.hom_eval₂ a MvPolynomial.C (algebraMap (MvPolynomial (Fin (n + 1)) K) L)
    MvPolynomial.X
  rw [MvPolynomial.eval₂_eta] at h5
  exact h5

/-! ### The ring of invariants -/

abbrev R3 := MvPolynomial (Fin 3) ℂ

/-- the weight -/
def w (m : Fin 3 →₀ ℕ) : ℕ := m 0 + 2 * m 1 + 3 * m 2

noncomputable def act (ζ : ℂ) : R3 →ₐ[ℂ] R3 :=
  MvPolynomial.aeval fun i : Fin 3 => (MvPolynomial.C (ζ ^ ((i : ℕ) + 1)) * MvPolynomial.X i : R3)

lemma coeff_act (ζ : ℂ) (p : R3) (m : Fin 3 →₀ ℕ) :
    MvPolynomial.coeff m (act ζ p) = ζ ^ w m * MvPolynomial.coeff m p := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    have h : act ζ (MvPolynomial.monomial u a) = MvPolynomial.monomial u (ζ ^ w u * a) := by
      rw [act, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq,
        Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
      simp only [Fin.prod_univ_three, mul_pow, ← map_pow, MvPolynomial.algebraMap_eq, w, map_mul]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ← pow_mul]
      have e : (MvPolynomial.C (ζ ^ (u 0 + 2 * u 1 + 3 * u 2)) : R3) = MvPolynomial.C (ζ ^ ((0 + 1) * u 0))
          * MvPolynomial.C (ζ ^ ((1 + 1) * u 1)) * MvPolynomial.C (ζ ^ ((2 + 1) * u 2)) := by
        rw [← map_mul, ← map_mul, ← pow_add, ← pow_add]
        congr 2
        ring
      rw [e]
      ring
    rw [h, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with hu
    · rw [hu]
    · simp
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, hp, hq, MvPolynomial.coeff_add, mul_add]

lemma mem_inv (p : R3) : p ∈ invariants ↔ ∀ m, MvPolynomial.coeff m p ≠ 0 → w m % 5 = 0 := by
  have h0 : p ∈ invariants ↔ ∀ ζ : ℂ, ζ ^ 5 = 1 → act ζ p = p := by
    simp only [invariants, Algebra.mem_iInf, AlgHom.mem_equalizer, AlgHom.id_apply, act]
  rw [h0]
  constructor
  · intro h m hm
    have hz : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ))) 5 :=
      Complex.isPrimitiveRoot_exp 5 (by norm_num)
    have h1 := congrArg (MvPolynomial.coeff m) (h _ hz.pow_eq_one)
    rw [coeff_act] at h1
    have h2 := mul_right_cancel₀ hm (h1.trans (one_mul _).symm)
    exact Nat.mod_eq_zero_of_dvd (hz.dvd_of_pow_eq_one _ h2)
  · intro h ζ hζ
    ext m
    rw [coeff_act]
    by_cases hm : MvPolynomial.coeff m p = 0
    · simp [hm]
    · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero (h m hm)
      rw [hc, pow_mul, hζ, one_pow, one_mul]

/-- exponents of the eight generators -/
def E : Fin 8 → Fin 3 → ℕ :=
  ![![5, 0, 0], ![0, 5, 0], ![0, 0, 5], ![0, 1, 1], ![3, 1, 0], ![1, 2, 0], ![2, 0, 1], ![1, 0, 3]]

noncomputable def e (i : Fin 8) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (E i)

lemma e_apply (i : Fin 8) (j : Fin 3) : e i j = E i j := rfl

lemma w_e (i : Fin 8) : w (e i) % 5 = 0 := by
  simp only [w, e_apply]
  fin_cases i <;> rfl

lemma e_ne (i : Fin 8) : e i ≠ 0 := by
  intro h
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  have h2 := DFunLike.congr_fun h 2
  simp only [e_apply, Finsupp.zero_apply] at h0 h1 h2
  fin_cases i <;> simp [E] at h0 h1 h2

lemma e_inj : Function.Injective e := by
  intro i j h
  have : E i = E j := by
    funext l; rw [← e_apply, ← e_apply, h]
  have key : ∀ i j, E i = E j → i = j := by decide
  exact key i j this

lemma w_add (u v : Fin 3 →₀ ℕ) : w (u + v) = w u + w v := by
  simp only [w, Finsupp.add_apply]; ring

lemma ext3 {u v : Fin 3 →₀ ℕ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext j; fin_cases j
  · exact h0
  · exact h1
  · exact h2

lemma indec_small : ∀ i : Fin 8, ∀ a b c : Fin 6, (a : ℕ) ≤ E i 0 → (b : ℕ) ≤ E i 1 →
    (c : ℕ) ≤ E i 2 → ((a : ℕ) + 2 * b + 3 * c) % 5 = 0 →
    ((a : ℕ) = 0 ∧ (b : ℕ) = 0 ∧ (c : ℕ) = 0) ∨
      ((a : ℕ) = E i 0 ∧ (b : ℕ) = E i 1 ∧ (c : ℕ) = E i 2) := by
  decide

lemma E_le : ∀ (i : Fin 8) (j : Fin 3), E i j ≤ 5 := by decide

/-- the eight exponents are indecomposable -/
lemma indec (i : Fin 8) (u v : Fin 3 →₀ ℕ) (h : u + v = e i) (hu : w u % 5 = 0) (hv : w v % 5 = 0) :
    u = 0 ∨ v = 0 := by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  have h2 := DFunLike.congr_fun h 2
  simp only [e_apply, Finsupp.add_apply] at h0 h1 h2
  simp only [w] at hu hv
  have key : (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) := by
    have b0 := E_le i 0
    have b1 := E_le i 1
    have b2 := E_le i 2
    have := indec_small i ⟨u 0, by omega⟩ ⟨u 1, by omega⟩ ⟨u 2, by omega⟩
      (by simp only; omega) (by simp only; omega) (by simp only; omega) hu
    simp only at this
    omega
  rcases key with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact Or.inl (ext3 a b c)
  · exact Or.inr (ext3 a b c)

lemma small : ∀ a b c : Fin 5, ((a : ℕ) + 2 * b + 3 * c) % 5 = 0 → (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
    ∃ i : Fin 8, E i 0 ≤ a ∧ E i 1 ≤ b ∧ E i 2 ≤ c := by
  decide

lemma exists_le (m : Fin 3 →₀ ℕ) (hm : w m % 5 = 0) (h0 : m ≠ 0) :
    ∃ i : Fin 8, E i 0 ≤ m 0 ∧ E i 1 ≤ m 1 ∧ E i 2 ≤ m 2 := by
  by_cases a : 5 ≤ m 0
  · exact ⟨0, by simpa [E] using a⟩
  by_cases b : 5 ≤ m 1
  · exact ⟨1, by simpa [E] using b⟩
  by_cases c : 5 ≤ m 2
  · exact ⟨2, by simpa [E] using c⟩
  refine small ⟨m 0, by omega⟩ ⟨m 1, by omega⟩ ⟨m 2, by omega⟩ hm ?_
  by_contra hc
  push Not at hc
  obtain ⟨x, y, z⟩ := hc
  exact h0 (ext3 (congrArg Fin.val x) (congrArg Fin.val y) (congrArg Fin.val z))

lemma mono_mem : ∀ (N : ℕ) (m : Fin 3 →₀ ℕ), m 0 + m 1 + m 2 = N → w m % 5 = 0 →
    (MvPolynomial.monomial m 1 : R3) ∈
      Algebra.adjoin ℂ (Set.range fun i => (MvPolynomial.monomial (e i) 1 : R3)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro m hN hm
    by_cases h0 : m = 0
    · subst h0
      exact one_mem _
    · obtain ⟨i, h1, h2, h3⟩ := exists_le m hm h0
      have hle : e i ≤ m := by
        intro j
        rw [e_apply]
        fin_cases j
        · exact h1
        · exact h2
        · exact h3
      have hsplit : e i + (m - e i) = m := add_tsub_cancel_of_le hle
      have hne := e_ne i
      have hpos : 0 < e i 0 + e i 1 + e i 2 := by
        by_contra hc
        exact hne (ext3 (by simp; omega) (by simp; omega) (by simp; omega))
      have a0 := DFunLike.congr_fun hsplit 0
      have a1 := DFunLike.congr_fun hsplit 1
      have a2 := DFunLike.congr_fun hsplit 2
      simp only [Finsupp.add_apply] at a0 a1 a2
      have hw : w (m - e i) % 5 = 0 := by
        have h4 := w_add (e i) (m - e i)
        rw [hsplit] at h4
        have := w_e i
        omega
      have h5 := ih _ (by omega) (m - e i) rfl hw
      have h6 : (MvPolynomial.monomial m 1 : R3) =
          MvPolynomial.monomial (e i) 1 * MvPolynomial.monomial (m - e i) 1 := by
        rw [MvPolynomial.monomial_mul, hsplit, one_mul]
      rw [h6]
      exact mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) h5

lemma mono_inv (i : Fin 8) : (MvPolynomial.monomial (e i) 1 : R3) ∈ invariants := by
  rw [mem_inv]
  intro m hm
  rw [MvPolynomial.coeff_monomial] at hm
  split_ifs at hm with h
  · rw [← h]; exact w_e i
  · exact absurd rfl hm

noncomputable def gen (i : Fin 8) : invariants := ⟨MvPolynomial.monomial (e i) 1, mono_inv i⟩

lemma adjoin_gen : Algebra.adjoin ℂ (Set.range gen) = ⊤ := by
  rw [← top_le_iff]
  intro x _
  have hx : (x : R3) ∈ Algebra.adjoin ℂ (Set.range fun i => (MvPolynomial.monomial (e i) 1 : R3)) := by
    rw [(x : R3).as_sum]
    refine sum_mem fun m hm => ?_
    have h1 := mono_mem _ m rfl ((mem_inv _).mp x.2 m (MvPolynomial.mem_support_iff.mp hm))
    have h2 : (MvPolynomial.monomial m (MvPolynomial.coeff m (x : R3)) : R3) =
        MvPolynomial.coeff m (x : R3) • MvPolynomial.monomial m 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [h2]
    exact Subalgebra.smul_mem _ h1 _
  have h3 : (Set.range fun i => (MvPolynomial.monomial (e i) 1 : R3)) = invariants.val '' Set.range gen := by
    rw [← Set.range_comp]; rfl
  rw [h3, ← AlgHom.map_adjoin] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  have : y = x := Subtype.ext hxy
  rwa [← this]

/-! ### The tangent space at the singular point -/

abbrev T := TrivSqZeroExt ℂ (Fin 8 → ℂ)

lemma coeff_zero_mul (p q : R3) : MvPolynomial.coeff 0 (p * q) =
    MvPolynomial.coeff 0 p * MvPolynomial.coeff 0 q := by
  simp [MvPolynomial.coeff_mul]

lemma coeff_e_mul (i : Fin 8) (p q : R3) (hp : p ∈ invariants) (hq : q ∈ invariants) :
    MvPolynomial.coeff (e i) (p * q) = MvPolynomial.coeff 0 p * MvPolynomial.coeff (e i) q +
      MvPolynomial.coeff (e i) p * MvPolynomial.coeff 0 q := by
  classical
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_add (0, e i) (e i, 0) ?_ ?_ ?_ ?_
  · intro h
    exact e_ne i (congrArg Prod.fst h).symm
  · rintro ⟨u, v⟩ huv ⟨h1, h2⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    simp only at huv
    by_contra hne
    have hu : MvPolynomial.coeff u p ≠ 0 := left_ne_zero_of_mul hne
    have hv : MvPolynomial.coeff v q ≠ 0 := right_ne_zero_of_mul hne
    rcases indec i u v huv ((mem_inv p).mp hp u hu) ((mem_inv q).mp hq v hv) with h | h
    · subst h; exact h1 (by rw [zero_add] at huv; rw [huv])
    · subst h; exact h2 (by rw [add_zero] at huv; rw [huv])
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _)) h
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero _)) h

noncomputable def psi : invariants →+* T where
  toFun p := TrivSqZeroExt.inl (MvPolynomial.coeff 0 (p : R3)) +
    TrivSqZeroExt.inr (fun i => MvPolynomial.coeff (e i) (p : R3))
  map_one' := by
    ext i
    · simp
    · simp [MvPolynomial.coeff_one, (e_ne i).symm]
  map_zero' := by ext i <;> simp
  map_add' p q := by ext i <;> simp
  map_mul' p q := by
    ext i
    · simp [coeff_zero_mul]
    · simp [coeff_e_mul i p q p.2 q.2, mul_comm]

lemma psi_alg (c : ℂ) : psi (algebraMap ℂ invariants c) = algebraMap ℂ T c := by
  ext i
  · change (psi _).fst = _
    simp [psi, TrivSqZeroExt.algebraMap_eq_inl]
  · change (psi _).snd i = _
    simp [psi, TrivSqZeroExt.algebraMap_eq_inl, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C,
      (e_ne i).symm]

lemma psi_surj : Function.Surjective psi := by
  classical
  intro t
  have hmem : (MvPolynomial.C t.fst + ∑ j, MvPolynomial.C (t.snd j) * MvPolynomial.monomial (e j) 1 : R3)
      ∈ invariants := by
    refine add_mem (invariants.algebraMap_mem _) (sum_mem fun j _ => ?_)
    exact mul_mem (invariants.algebraMap_mem _) (mono_inv j)
  refine ⟨⟨_, hmem⟩, ?_⟩
  ext i
  · simp [psi, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, e_ne]
  · simp [psi, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_C, (e_ne i).symm, e_inj.eq_iff]

lemma T_finite : Module.Finite ℂ T := by
  let f : (ℂ × (Fin 8 → ℂ)) →ₗ[ℂ] T :=
    { toFun := fun x => TrivSqZeroExt.inl x.1 + TrivSqZeroExt.inr x.2
      map_add' := by intro x y; ext i <;> simp
      map_smul' := by intro c x; ext i <;> simp }
  refine Module.Finite.of_surjective f fun t => ⟨(t.fst, t.snd), ?_⟩
  ext i <;> simp [f]

lemma T_point : Subsingleton (PrimeSpectrum T) := by
  have key : ∀ P : PrimeSpectrum T, ∀ t : T, t ∈ P.asIdeal ↔ t.fst = 0 := by
    intro P t
    have h1 : ∀ m : Fin 8 → ℂ, (TrivSqZeroExt.inr m : T) ∈ P.asIdeal := by
      intro m
      have h2 : (TrivSqZeroExt.inr m : T) * TrivSqZeroExt.inr m ∈ P.asIdeal := by
        rw [TrivSqZeroExt.inr_mul_inr]; exact zero_mem _
      exact (P.isPrime.mem_or_mem h2).elim id id
    have h3 : t ∈ P.asIdeal ↔ (TrivSqZeroExt.inl t.fst : T) ∈ P.asIdeal := by
      conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq t]
      exact Ideal.add_mem_iff_left _ (h1 _)
    rw [h3]
    constructor
    · intro h
      by_contra hc
      apply P.isPrime.ne_top
      rw [Ideal.eq_top_iff_one]
      have := P.asIdeal.mul_mem_left (TrivSqZeroExt.inl t.fst⁻¹) h
      rwa [← TrivSqZeroExt.inl_mul, inv_mul_cancel₀ hc] at this
    · intro h
      rw [h, TrivSqZeroExt.inl_zero]
      exact zero_mem _
  refine ⟨fun P Q => PrimeSpectrum.ext (Ideal.ext fun t => ?_)⟩
  rw [key P, key Q]

/-- `T` is not generated by fewer than eight elements. -/
lemma T_gen {n : ℕ} (t : Fin (n + 1) → T) (i : Fin (n + 1)) (hi : t i = 1)
    (h : ∀ x : T, ∃ p : MvPolynomial (Fin (n + 1)) ℂ, x = MvPolynomial.aeval t p) : 8 ≤ n := by
  let v : Fin n → (Fin 8 → ℂ) := fun j => (t (i.succAbove j)).snd
  have hv : ∀ j, (t j).snd ∈ Submodule.span ℂ (Set.range v) := by
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l, rfl⟩
    · rw [hi, TrivSqZeroExt.snd_one]; exact zero_mem _
    · exact Submodule.subset_span ⟨l, rfl⟩
  have h1 : ∀ p : MvPolynomial (Fin (n + 1)) ℂ,
      (MvPolynomial.aeval t p).snd ∈ Submodule.span ℂ (Set.range v) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl]
      exact zero_mem _
    | add p q hp hq => rw [map_add, TrivSqZeroExt.snd_add]; exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, MvPolynomial.aeval_X, TrivSqZeroExt.snd_mul]
      refine add_mem (Submodule.smul_mem _ _ (hv j)) ?_
      rw [op_smul_eq_smul]
      exact Submodule.smul_mem _ _ hp
  have h2 : Submodule.span ℂ (Set.range v) = ⊤ := by
    rw [← top_le_iff]
    intro x _
    obtain ⟨p, hp⟩ := h (TrivSqZeroExt.inr x)
    have := h1 p
    rwa [← hp, TrivSqZeroExt.snd_inr] at this
  have h3 := finrank_range_le_card (R := ℂ) v
  rw [Set.finrank, h2, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h3
  exact h3

lemma lower (n : ℕ) (f : moduliTwo ⟶ projSpace ℂ n) [IsImmersion f]
    (hf : f ≫ projSpaceStr ℂ n = moduliTwoStr) : 8 ≤ n := by
  let g : Spec (CommRingCat.of T) ⟶ moduliTwo := Spec.map (CommRingCat.ofHom psi)
  have hg : IsClosedImmersion g := IsClosedImmersion.spec_of_surjective _ psi_surj
  have hsub : Subsingleton (Spec (CommRingCat.of T)) := T_point
  have hne : Nonempty (Spec (CommRingCat.of T)) := inferInstanceAs (Nonempty (PrimeSpectrum T))
  obtain ⟨x⟩ := hne
  obtain ⟨i, hi⟩ := exists_chart ((g ≫ f) x)
  have hr : Set.range (g ≫ f) ⊆ Set.range (chart (K := ℂ) i) := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y x]
    exact hi
  let h : Spec (CommRingCat.of T) ⟶
      Spec (CommRingCat.of (HomogeneousLocalization.Away (Gr ℂ n) (MvPolynomial.X i))) :=
    IsOpenImmersion.lift (chart (K := ℂ) i) (g ≫ f) hr
  have hh : h ≫ chart i = g ≫ f := IsOpenImmersion.lift_fac _ _ _
  have him : IsImmersion (h ≫ chart i) := by rw [hh]; infer_instance
  have him' : IsImmersion h := IsImmersion.of_comp h (chart i)
  -- the structure morphism
  let c : ℂ →+* HomogeneousLocalization.Away (Gr ℂ n) (MvPolynomial.X i) :=
    (HomogeneousLocalization.fromZeroRingHom (Gr ℂ n) _).comp (algebraMap ℂ (Gr ℂ n 0))
  have hc : chart i ≫ projSpaceStr ℂ n = Spec.map (CommRingCat.ofHom c) := by
    rw [projSpaceStr, chart, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
    rfl
  have hstr : h ≫ Spec.map (CommRingCat.ofHom c) = Spec.map (CommRingCat.ofHom (algebraMap ℂ T)) := by
    rw [← hc, ← Category.assoc, hh, Category.assoc, hf]
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    congr 1
    change CommRingCat.ofHom (psi.comp (algebraMap ℂ invariants)) = _
    rw [show psi.comp (algebraMap ℂ invariants) = algebraMap ℂ T from RingHom.ext psi_alg]
  have hfin : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℂ T))) := by
    rw [IsFinite.SpecMap_iff]
    have := T_finite
    exact RingHom.finite_algebraMap.mpr this
  have hprop : IsProper (h ≫ Spec.map (CommRingCat.ofHom c)) := by rw [hstr]; infer_instance
  have hprop' : IsProper h := IsProper.of_comp h (Spec.map (CommRingCat.ofHom c))
  have hcl : IsClosedImmersion h := IsClosedImmersion.of_isPreimmersion h h.isClosedMap.isClosed_range
  let r : HomogeneousLocalization.Away (Gr ℂ n) (MvPolynomial.X i) →+* T := (Spec.preimage h).hom
  have hrh : Spec.map (CommRingCat.ofHom r) = h := Spec.map_preimage h
  have hsurj : Function.Surjective r := by
    have h1 := (IsClosedImmersion.isAffine_surjective_of_isAffine h).2
    rw [← hrh] at h1
    have h2 := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom r)
    have h3 : Function.Surjective ((Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom r).hom := by
      rw [← h2]
      exact (Scheme.ΓSpecIso (CommRingCat.of T)).commRingCatIsoToRingEquiv.surjective.comp h1
    intro y
    obtain ⟨z, hz⟩ := h3 y
    exact ⟨_, hz⟩
  have hrc : ∀ a, r (c a) = algebraMap ℂ T a := by
    intro a
    have h1 : CommRingCat.ofHom c ≫ CommRingCat.ofHom r = CommRingCat.ofHom (algebraMap ℂ T) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hrh, hstr]
    exact congrArg (fun F => F.hom a) h1
  refine T_gen (fun j => r (ratio i j)) i ?_ ?_
  · have : ratio (K := ℂ) i i = 1 := by
      apply HomogeneousLocalization.val_injective
      simp only [ratio, HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one, pow_one]
      exact Localization.mk_self
        (⟨MvPolynomial.X i, 1, pow_one _⟩ : Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ))
    rw [this, map_one]
  · intro x
    obtain ⟨z, rfl⟩ := hsurj x
    obtain ⟨p, hp⟩ := chart_gen i z
    refine ⟨p, ?_⟩
    conv_lhs => rw [hp]
    rw [MvPolynomial.hom_eval₂, MvPolynomial.aeval_def]
    congr 1
    ext a
    · exact congrArg TrivSqZeroExt.fst (hrc a)
    · exact congrArg (fun q : T => q.snd _) (hrc a)

end OMA.P490542

theorem OMA.solution : type_of% @OMA.S_mo_490542.main := by
  refine ⟨?_, ?_⟩
  · exact OMA.P490542.embed (K := ℂ) (n := 8) OMA.P490542.gen OMA.P490542.adjoin_gen
  · rintro n ⟨f, hf, h⟩
    exact OMA.P490542.lower n f h
