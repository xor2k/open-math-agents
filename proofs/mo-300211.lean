import OMAStatements.S_mo_300211

open scoped BigOperators
open MvPolynomial
open OMA.S_mo_300211

namespace OMA.CofactorProof

variable {K σ : Type*} [Field K] {t d : ℕ} {degrees : Fin t → ℕ}

private noncomputable def form (i : Fin t) :
    (TupleCoordinate σ degrees d →₀ K) →ₗ[K] MvPolynomial σ K :=
  Finsupp.linearCombination K (fun e =>
    if e.1 = i then monomial e.2.val 1 else 0)

private theorem form_eq (a : TupleCoordinate σ degrees d →₀ K) (i : Fin t) :
    form i a = tupleForm a i := by
  classical
  unfold form tupleForm
  rw [Finsupp.linearCombination_apply]
  apply Finsupp.sum_congr
  intro e he
  split_ifs with h
  · simp [smul_monomial]
  · simp

private theorem coeff_form (a : TupleCoordinate σ degrees d →₀ K)
    (e : TupleCoordinate σ degrees d) :
    coeff e.2.val (form e.1 a) = a e := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single f c =>
    rw [form_eq]
    unfold tupleForm
    rw [Finsupp.sum_single_index]
    · by_cases hi : f.1 = e.1
      · by_cases hm : f.2.val = e.2.val
        · have hf : f = e := by
            rcases f with ⟨i, m⟩
            rcases e with ⟨j, n⟩
            dsimp at hi hm
            subst j
            exact congrArg (Sigma.mk i) (Subtype.ext hm)
          subst f
          simp [coeff_monomial]
        · have hf : f ≠ e := fun h => hm (congrArg (fun z => z.2.val) h)
          simp [hi, hm, Ne.symm hf, coeff_monomial]
      · have hf : f ≠ e := fun h => hi (congrArg Sigma.fst h)
        simp [hi, Ne.symm hf]
    · split_ifs <;> simp

private theorem form_inj {a b : TupleCoordinate σ degrees d →₀ K}
    (h : ∀ i, form i a = form i b) : a = b := by
  ext e
  rw [← coeff_form a e, h, coeff_form]

private theorem form_hom (a : TupleCoordinate σ degrees d →₀ K) (i : Fin t) :
    (form i a).IsHomogeneous (degrees i - d) := by
  classical
  rw [form_eq]
  unfold tupleForm Finsupp.sum
  apply IsHomogeneous.sum
  intro e he
  dsimp only
  split_ifs with h
  · subst i
    exact isHomogeneous_monomial _ (by have := e.2.property; omega)
  · exact isHomogeneous_zero σ K _

private noncomputable instance coordFintype [Finite σ] :
    Fintype (TupleCoordinate σ degrees d) := by
  classical
  letI (i : Fin t) : Fintype {e : σ →₀ ℕ // e.degree + d = degrees i} :=
    ((Finsupp.finite_of_degree_le (σ := σ) (degrees i)).subset
      (fun e h => by change e.degree + d = degrees i at h
                     change e.degree ≤ degrees i
                     omega)).fintype
  infer_instance

private theorem form_of_hom [Finite σ] (B : Fin t → MvPolynomial σ K)
    (hB : ∀ i m, coeff m (B i) ≠ 0 → m.degree + d = degrees i) :
    ∃ b : TupleCoordinate σ degrees d →₀ K, ∀ i, form i b = B i := by
  classical
  let b := Finsupp.equivFunOnFinite.symm (fun e : TupleCoordinate σ degrees d =>
    coeff e.2.val (B e.1))
  refine ⟨b, fun i => MvPolynomial.ext _ _ fun m => ?_⟩
  by_cases hm : m.degree + d = degrees i
  · exact coeff_form b ⟨i, ⟨m, hm⟩⟩
  · rw [show coeff m (B i) = 0 from not_ne_iff.mp (fun h => hm (hB i m h))]
    rw [form_eq]
    unfold tupleForm Finsupp.sum
    rw [coeff_sum]
    apply Finset.sum_eq_zero
    intro e he
    dsimp only
    split_ifs with hi
    · have hne : e.2.val ≠ m := by
        intro heq
        exact hm (by rw [← heq, ← hi]; exact e.2.property)
      simp [coeff_monomial, hne]
    · simp

private theorem top_mul (p q : MvPolynomial σ K) :
    homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) =
      homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q := by
  classical
  ext m
  rw [coeff_homogeneousComponent]
  split_ifs with hm
  · rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro a ha
    simp only [coeff_homogeneousComponent]
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
    have hs' : a.1.degree + a.2.degree = p.totalDegree + q.totalDegree := by
      rw [← hm, ← hs]
      simp only [Finsupp.degree_eq_weight_one, map_add]
    by_cases h₁ : coeff a.1 p = 0
    · simp [h₁]
    by_cases h₂ : coeff a.2 q = 0
    · simp [h₂]
    have h₃ := le_totalDegree (mem_support_iff.mpr h₁)
    have h₄ := le_totalDegree (mem_support_iff.mpr h₂)
    change a.1.degree ≤ p.totalDegree at h₃
    change a.2.degree ≤ q.totalDegree at h₄
    have h₅ : a.1.degree = p.totalDegree := by omega
    have h₆ : a.2.degree = q.totalDegree := by omega
    simp [h₅, h₆]
  · symm
    by_contra hn
    apply hm
    rw [Finsupp.degree_eq_weight_one]
    exact (IsHomogeneous.mul (homogeneousComponent_isHomogeneous _ _)
      (homogeneousComponent_isHomogeneous _ _)) hn

private theorem gcd_unit_mul {A : Fin t → MvPolynomial σ K} {G V : MvPolynomial σ K}
    (h : IsGCDOfDegree A d G) (hu : IsUnit V) :
    IsGCDOfDegree A d (G * V) := by
  refine ⟨mul_ne_zero h.1 hu.ne_zero, ?_, ?_, ?_⟩
  · rw [totalDegree_mul_of_isDomain h.1 hu.ne_zero, h.2.1,
      (isUnit_iff_totalDegree_of_isReduced.mp hu).2, add_zero]
  · exact fun i => hu.mul_right_dvd.mpr (h.2.2.1 i)
  · exact fun D hD => hu.dvd_mul_right.mpr (h.2.2.2 D hD)

private theorem cofactors [Finite σ] (a : TupleCoordinate σ degrees 0 →₀ K) (ha : a ≠ 0)
    (G : MvPolynomial σ K) (hG : IsGCDOfDegree (tupleForm a) d G) :
    ∃ b : CoordinateSpace K (TupleCoordinate σ degrees d), ∃ H,
      IsGCDOfDegree (tupleForm a) d H ∧ ∀ i, tupleForm a i = tupleForm b.rep i * H := by
  classical
  choose B hB using hG.2.2.1
  -- The highest homogeneous parts still give the original products.
  let H := homogeneousComponent G.totalDegree G
  let D (i : Fin t) := homogeneousComponent (B i).totalDegree (B i)
  have he (i : Fin t) : tupleForm a i = D i * H := by
    by_cases h : B i = 0
    · simp [D, h, hB i]
    · have hA : tupleForm a i ≠ 0 := by rw [hB i]; exact mul_ne_zero hG.1 h
      have hh : (tupleForm a i).IsHomogeneous (degrees i) := by
        simpa [form_eq] using form_hom a i
      have hd : (B i).totalDegree + G.totalDegree = degrees i := by
        rw [← hh.totalDegree hA, hB i, totalDegree_mul_of_isDomain hG.1 h, add_comm]
      rw [← top_mul, hd, ← (hB i).trans (mul_comm G (B i))]
      ext m
      rw [coeff_homogeneousComponent]
      by_cases hm : coeff m (tupleForm a i) = 0
      · simp [hm]
      · have hh' : m.degree = degrees i := by
          rw [Finsupp.degree_eq_weight_one]
          exact hh hm
        simp [hh']
  have hH : H ≠ 0 := by
    intro hz
    apply ha
    apply form_inj
    intro i
    rw [map_zero, form_eq, he i, hz, mul_zero]
  have hHd : H.totalDegree = d :=
    (homogeneousComponent_isHomogeneous _ _).totalDegree hH |>.trans hG.2.1
  have hHG : H ∣ G := hG.2.2.2 H (fun i => ⟨D i, (he i).trans (mul_comm _ _)⟩)
  obtain ⟨V, hV⟩ := hHG
  have hnV : V ≠ 0 := by intro hz; exact hG.1 (by simp [hV, hz])
  have huV : IsUnit V := by
    have hv0 : V.totalDegree = 0 := by
      have hg := hG.2.1
      rw [hV, totalDegree_mul_of_isDomain hH hnV, hHd] at hg
      omega
    have hv := totalDegree_eq_zero_iff_eq_C.mp hv0
    have hc : coeff 0 V ≠ 0 := by
      intro hz
      exact hnV (by nth_rw 1 [hv]; rw [hz, map_zero])
    exact isUnit_iff_totalDegree_of_isReduced.mpr ⟨isUnit_iff_ne_zero.mpr hc, hv0⟩
  have hG' : IsGCDOfDegree (tupleForm a) d H := by
    refine ⟨hH, hHd, fun i => ⟨D i, (he i).trans (mul_comm _ _)⟩, ?_⟩
    intro P hP
    apply huV.dvd_mul_right.mp
    rw [← hV]
    exact hG.2.2.2 P hP
  obtain ⟨b, hb⟩ := form_of_hom (degrees := degrees) (d := d) D (fun i m hm => by
    have hd : m.degree = (B i).totalDegree := by
      rw [Finsupp.degree_eq_weight_one]
      exact (homogeneousComponent_isHomogeneous (B i).totalDegree (B i)) hm
    have hnD : D i ≠ 0 := fun h => hm (by rw [h, coeff_zero])
    have hnA : tupleForm a i ≠ 0 := by rw [he]; exact mul_ne_zero hnD hH
    have hh := form_hom a i
    rw [form_eq, Nat.sub_zero] at hh
    have hda := hh.totalDegree hnA
    rw [he, totalDegree_mul_of_isDomain hnD hH, hHd,
      (homogeneousComponent_isHomogeneous _ _).totalDegree hnD] at hda
    omega)
  have hnb : b ≠ 0 := by
    intro h
    apply ha
    apply form_inj
    intro i
    have hi := he i
    rw [← hb i, h, map_zero, zero_mul] at hi
    rw [map_zero, form_eq]
    exact hi
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K b hnb
  let P := C (↑(u⁻¹) : K) * H
  have hC : IsUnit (C (σ := σ) (↑(u⁻¹) : K)) :=
    (Units.isUnit (u⁻¹)).map (C : K →+* MvPolynomial σ K)
  refine ⟨Projectivization.mk K b hnb, P, ?_, ?_⟩
  · simpa [P, mul_comm] using gcd_unit_mul hG' hC
  · intro i
    rw [← form_eq (Projectivization.mk K b hnb).rep i, ← hu, Units.smul_def,
      map_smul, smul_eq_C_mul, hb, he]
    change D i * H = (C (↑u : K) * D i) * (C (↑(u⁻¹) : K) * H)
    calc
      D i * H = (C (↑u : K) * C (↑(u⁻¹) : K)) * (D i * H) := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul]
      _ = _ := by ring

private noncomputable def equations :
    (TupleCoordinate σ degrees 0 →₀ K) →ₗ[K]
    (TupleCoordinate σ degrees d →₀ K) →ₗ[K] (Fin t → Fin t → MvPolynomial σ K) :=
  LinearMap.mk₂ K
    (fun a b i j => form i a * form j b - form j a * form i b)
    (by intros; funext i j; simp [add_mul]; ring)
    (by intros; funext i j; simp [smul_eq_C_mul]; ring)
    (by intros; funext i j; simp [mul_add]; ring)
    (by intros; funext i j; simp [smul_eq_C_mul]; ring)

private theorem eqn_smul {a : TupleCoordinate σ degrees 0 →₀ K}
    {b c : TupleCoordinate σ degrees d →₀ K} (hb : b ≠ 0)
    {G : MvPolynomial σ K} (hG : IsGCDOfDegree (tupleForm a) d G)
    (h : ∀ i, tupleForm a i = tupleForm b i * G)
    (hc : equations a c = 0) : ∃ r : K, c = r • b := by
  classical
  let _ := UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial σ K)
  obtain ⟨i, hi⟩ : ∃ i, form i b ≠ 0 := by
    by_contra! hz
    exact hb (form_inj fun i => by simpa using hz i)
  have hc' (j : Fin t) : form i b * form j c = form i c * form j b := by
    have hz := congrFun (congrFun hc i) j
    change form i a * form j c - form j a * form i c = 0 at hz
    rw [form_eq a i, form_eq a j, h i, h j, ← form_eq, ← form_eq] at hz
    apply mul_right_cancel₀ hG.1
    calc
      (form i b * form j c) * G = (form i b * G) * form j c := by ring
      _ = (form j b * G) * form i c := sub_eq_zero.mp hz
      _ = (form i c * form j b) * G := by ring
  obtain ⟨p, q, hp, hq, hpq⟩ := extract_gcd (form i b) (form i c)
  let g := gcd (form i b) (form i c)
  have hg : g ≠ 0 := by
    intro hz
    exact hi (by simpa [g, hz, mul_comm] using hp)
  have hc'' (j : Fin t) : p * form j c = q * form j b := by
    apply mul_left_cancel₀ hg
    calc
      g * (p * form j c) = form i b * form j c := by rw [hp]; ring
      _ = form i c * form j b := hc' j
      _ = g * (q * form j b) := by rw [hq]; ring
  have hdiv (j : Fin t) : p ∣ form j b :=
    (gcd_isUnit_iff_isRelPrime.mp hpq).dvd_of_dvd_mul_left ⟨form j c, (hc'' j).symm⟩
  have hpu : IsUnit p := by
    have hpg : G * p ∣ G := hG.2.2.2 _ (fun j => by
      obtain ⟨r, hr⟩ := hdiv j
      refine ⟨r, ?_⟩
      rw [h, ← form_eq, hr]
      ring)
    obtain ⟨r, hr⟩ := hpg
    exact isUnit_iff_dvd_one.mpr ⟨r, mul_left_cancel₀ hG.1
      (show G * 1 = G * (p * r) by simpa [mul_assoc] using hr)⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial σ K, ∀ j, form j c = Q * form j b := by
    obtain ⟨u, rfl⟩ := hpu
    refine ⟨↑u⁻¹ * q, fun j => ?_⟩
    apply mul_left_cancel₀ (Units.ne_zero u)
    rw [hc'' j, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  have hQdeg : Q.totalDegree = 0 := by
    by_cases hz : Q = 0
    · simp [hz]
    · have hci : form i c ≠ 0 := hQ i ▸ mul_ne_zero hz hi
      have hh := (form_hom c i).totalDegree hci
      rw [hQ i, totalDegree_mul_of_isDomain hz hi, (form_hom b i).totalDegree hi] at hh
      omega
  refine ⟨coeff 0 Q, form_inj fun j => ?_⟩
  rw [hQ j, map_smul, smul_eq_C_mul, ← totalDegree_eq_zero_iff_eq_C.mp hQdeg]

section Charts

variable {ι κ W : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup W] [Module K W]

private noncomputable def linearPolynomial (l : (ι → K) →ₗ[K] K) : MvPolynomial ι K := by
  classical
  exact ∑ p, C (l (Pi.single p 1)) * X p

private theorem linearPolynomial_hom (l : (ι → K) →ₗ[K] K) :
    (linearPolynomial l).IsHomogeneous 1 := by
  classical
  unfold linearPolynomial
  apply IsHomogeneous.sum
  intro p hp
  exact (isHomogeneous_X K p).C_mul _

private theorem eval_linearPolynomial (l : (ι → K) →ₗ[K] K) (a : ι → K) :
    eval a (linearPolynomial l) = l a := by
  classical
  have ha : (∑ p : ι, a p • Pi.single p (1 : K)) = a := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = ∑ p : ι, l (a p • Pi.single p 1) := by simp [linearPolynomial, mul_comm]
    _ = _ := by rw [← map_sum, ha]

omit [Fintype ι] in
private theorem det_hom [DecidableEq κ] (M : Matrix κ κ (MvPolynomial ι K))
    (hM : ∀ i j, (M i j).IsHomogeneous 1) :
    M.det.IsHomogeneous (Fintype.card κ) := by
  classical
  rw [Matrix.det_apply]
  apply IsHomogeneous.sum
  intro s hs
  have hprod : (∏ j, M (s j) j).IsHomogeneous (Fintype.card κ) := by
    simpa using IsHomogeneous.prod Finset.univ (fun j => M (s j) j)
      (fun _ : κ => 1) (fun j _ => hM (s j) j)
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
  exact (homogeneousSubmodule ι K _).smul_mem _ hprod

private theorem local_charts {U : Set (CoordinateSpace K ι)}
    (f : U → CoordinateSpace K κ)
    (T : (ι → K) →ₗ[K] (κ → K) →ₗ[K] W)
    (hz : ∀ x : U, T (↑x.val.rep) (↑(f x).rep) = 0)
    (hk : ∀ (x : U) (v : κ → K), T (↑x.val.rep) v = 0 →
      ∃ c : K, v = c • (↑(f x).rep : κ → K)) :
    IsProjectiveMorphism f := by
  classical
  intro x
  let a₀ : ι → K := ↑x.val.rep
  let b₀ : κ → K := ↑(f x).rep
  obtain ⟨p, hp⟩ : ∃ p, a₀ p ≠ 0 := by
    by_contra! h
    exact x.val.rep_nonzero (Finsupp.ext h)
  obtain ⟨j, hj⟩ : ∃ j, b₀ j ≠ 0 := by
    by_contra! h
    exact (f x).rep_nonzero (Finsupp.ext h)
  -- The extra coordinate makes the equation map injective at the chart center.
  let S : (ι → K) →ₗ[K] (κ → K) →ₗ[K] (W × K) :=
    LinearMap.mk₂ K (fun a b => (T a b, a p * b j))
      (by intros; simp [add_mul])
      (by intros; simp [mul_assoc])
      (by intros; simp [mul_add])
      (by intros; simp [mul_left_comm])
  have hS (a : ι → K) (b : κ → K) : S a b = (T a b, a p * b j) := rfl
  have hker : LinearMap.ker (S a₀) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    rw [hS, Prod.mk_eq_zero] at hv
    obtain ⟨r, hr⟩ := hk x v hv.1
    have hh : r = 0 := by
      have hh := hv.2
      rw [hr] at hh
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hp)).resolve_right hj
    simp [hr, hh]
  obtain ⟨L, hL⟩ := (S a₀).exists_leftInverse_of_injective hker
  let N (a : ι → K) : Matrix κ κ K := (L.comp (S a)).toMatrix'
  let r (a : ι → K) : κ → K := a p • L (0, 1)
  have hN : N a₀ = 1 := by
    have hId : L.comp (S a₀) = LinearMap.id := hL
    dsimp only [N]
    rw [hId, LinearMap.toMatrix'_id]
  have hNr (y : U) : (N (↑y.val.rep)).mulVec (↑(f y).rep : κ → K) =
      (f y).rep j • r (↑y.val.rep) := by
    dsimp only [N]
    rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, hS, hz]
    have hh (c : K) : (0, c) = c • ((0, 1) : W × K) := by simp
    dsimp only [r]
    rw [hh, map_smul, smul_smul, mul_comm ((f y).rep j)]
  let M : Matrix κ κ (MvPolynomial ι K) := fun i k =>
    linearPolynomial ((LinearMap.proj i).comp (L.comp (S.flip (Pi.single k 1))))
  let R : κ → MvPolynomial ι K := fun i =>
    linearPolynomial ((L (0, 1) i) • (LinearMap.proj p))
  have hM (i k : κ) : (M i k).IsHomogeneous 1 := linearPolynomial_hom _
  have hR (i : κ) : (R i).IsHomogeneous 1 := linearPolynomial_hom _
  have evM (a : ι → K) : M.map (eval a) = N a := by
    ext i k
    change eval a (M i k) = N a i k
    simp [M, N, eval_linearPolynomial, LinearMap.toMatrix'_apply]
  have evR (a : ι → K) (i : κ) : eval a (R i) = r a i := by
    simp [R, r, eval_linearPolynomial, mul_comm]
  -- The extra determinant factor makes the chart open lie in the invertible locus.
  let F (k : κ) := M.det * (M.updateCol k R).det
  have evF (a : ι → K) (k : κ) :
      eval a (F k) = (N a).det * (N a).cramer (r a) k := by
    have hm : (eval a).mapMatrix M = N a := evM a
    have hu : (eval a).mapMatrix (M.updateCol k R) = (N a).updateCol k (r a) := by
      change (M.updateCol k R).map (eval a) = _
      rw [Matrix.map_updateCol, evM]
      congr 1
      exact funext (evR a)
    simp only [F, map_mul, RingHom.map_det, Matrix.cramer_apply, hm, hu]
  have hcr (y : U) :
      (f y).rep j • (N (↑y.val.rep)).cramer (r (↑y.val.rep)) =
        (N (↑y.val.rep)).det • ((f y).rep : κ → K) := by
    rw [← map_smul, ← hNr, Matrix.cramer_eq_adjugate_mulVec,
      Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcr' (y : U) (k : κ) :
      (f y).rep j * (N (↑y.val.rep)).cramer (r (↑y.val.rep)) k =
        (N (↑y.val.rep)).det * (f y).rep k := congrFun (hcr y) k
  refine ⟨Fintype.card κ + Fintype.card κ, F, j, ?_, ?_, ?_⟩
  · intro k
    refine (det_hom M hM).mul (det_hom _ fun i l => ?_)
    by_cases h : l = k
    · subst l
      simpa using hR i
    · simpa [Matrix.updateCol_ne h] using hM i l
  · change eval a₀ (F j) ≠ 0
    rw [evF, hN, Matrix.det_one, one_mul]
    have hh := hcr' x j
    change b₀ j * (N a₀).cramer (r a₀) j = (N a₀).det * b₀ j at hh
    rw [hN, Matrix.det_one] at hh
    intro h
    rw [h, mul_zero, one_mul] at hh
    exact hj hh.symm
  · intro y hy
    let a : ι → K := ↑y.val.rep
    let b : κ → K := ↑(f y).rep
    have hd : (N a).det ≠ 0 := by
      intro h
      rw [evF, show (↑y.val.rep : ι → K) = a from rfl, h, zero_mul] at hy
      exact hy rfl
    have hb : b j ≠ 0 := by
      intro h
      apply (f y).rep_nonzero
      ext k
      have hh := hcr' y k
      change b j * _ = (N a).det * b k at hh
      rw [h, zero_mul] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left hd
    refine ⟨Units.mk0 ((N a).det * (N a).det / b j) (div_ne_zero (mul_ne_zero hd hd) hb), ?_⟩
    intro k
    rw [evF]
    change (N a).det * (N a).cramer (r a) k =
      ((N a).det * (N a).det / b j) * b k
    have hh := hcr' y k
    change b j * (N a).cramer (r a) k = (N a).det * b k at hh
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hb).2
    calc
      _ = (N a).det * (b j * (N a).cramer (r a) k) := by ring
      _ = _ := by rw [hh]; ring

end Charts

end OMA.CofactorProof

open OMA.CofactorProof

theorem OMA.solution : type_of% @OMA.S_mo_300211.main := by
  classical
  intro K σ _ _ _ t degrees d
  dsimp only
  let U := GCDStratum K σ degrees d
  have hex (x : U) : ∃ b : CoordinateSpace K (TupleCoordinate σ degrees d), ∃ G,
      IsGCDOfDegree (tupleForm x.val.rep) d G ∧
        ∀ i, tupleForm x.val.rep i = tupleForm b.rep i * G := by
    obtain ⟨G, hG⟩ := x.property
    exact cofactors x.val.rep x.val.rep_nonzero G hG
  choose f G hG he using hex
  refine ⟨fun x => (x, f x), ?_, fun x => ⟨rfl, G x, hG x, he x⟩⟩
  let eA := Finsupp.linearEquivFunOnFinite K K (TupleCoordinate σ degrees 0)
  let eB := Finsupp.linearEquivFunOnFinite K K (TupleCoordinate σ degrees d)
  let T : (TupleCoordinate σ degrees 0 → K) →ₗ[K]
      (TupleCoordinate σ degrees d → K) →ₗ[K] (Fin t → Fin t → MvPolynomial σ K) :=
    LinearMap.mk₂ K (fun a b => equations (eA.symm a) (eB.symm b))
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  have hT (x : U) (v : TupleCoordinate σ degrees d → K) :
      T (↑x.val.rep) v = equations x.val.rep (eB.symm v) := by
    change equations (eA.symm (eA x.val.rep)) (eB.symm v) = _
    rw [LinearEquiv.symm_apply_apply]
  apply local_charts f T
  · intro x
    rw [hT]
    change equations x.val.rep (eB.symm (eB (f x).rep)) = 0
    rw [LinearEquiv.symm_apply_apply]
    funext i j
    change form i x.val.rep * form j (f x).rep - form j x.val.rep * form i (f x).rep = 0
    rw [form_eq, form_eq, form_eq, form_eq, he x i, he x j]
    ring
  · intro x v hv
    rw [hT] at hv
    obtain ⟨c, hc⟩ := eqn_smul (f x).rep_nonzero (hG x) (he x) hv
    refine ⟨c, ?_⟩
    change v = c • eB (f x).rep
    rw [← map_smul, ← hc, LinearEquiv.apply_symm_apply]
