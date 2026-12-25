import OMAStatements.S_mo_410598

open OMA.S_mo_410598 MvPolynomial PiTensorProduct
open scoped TensorProduct

namespace OMA.P410598

section scaling
variable {k : Type} [Field k] {n : ℕ}

/-- Restriction to the line through `v`. -/
noncomputable def line (v : Fin n → k) : MvPolynomial (Fin n) k →ₐ[k] Polynomial k :=
  aeval fun i => Polynomial.C (v i) * Polynomial.X

theorem line_eval (v : Fin n → k) (c : k) (f : MvPolynomial (Fin n) k) :
    Polynomial.eval c (line v f) = aeval (c • v) f := by
  have h : ((Polynomial.aeval c).comp (line v) : MvPolynomial (Fin n) k →ₐ[k] k) = aeval (c • v) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, line, aeval_X, aeval_X, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    exact mul_comm _ _
  have := DFunLike.congr_fun h f
  rw [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at this
  exact this

theorem line_coeff (v : Fin n → k) (d : ℕ) (f : MvPolynomial (Fin n) k) :
    (line v f).coeff d = aeval v (homogeneousComponent d f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial m a =>
    have h1 : line v (monomial m a) = Polynomial.C (aeval v (monomial m a)) * Polynomial.X ^ m.degree := by
      rw [line, aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
      have hd : m.degree = ∑ i ∈ m.support, m i := rfl
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
      simp only [map_mul, map_prod, map_pow, mul_assoc]
      rfl
    rw [h1, Polynomial.coeff_C_mul_X_pow, homogeneousComponent_of_mem (isHomogeneous_monomial a rfl)]
    split_ifs <;> simp
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add, map_add]

theorem cone_smul {I : Ideal (MvPolynomial (Fin n) k)} (hI : Homog I) {v : Fin n → k} (hv : v ∈ zeroLocus k I)
    (c : k) : c • v ∈ zeroLocus k I := by
  intro p hp
  have : line v p = 0 := by
    ext d
    rw [line_coeff, Polynomial.coeff_zero]
    exact hv _ (hI p hp d)
  rw [← line_eval, this, Polynomial.eval_zero]

theorem homog_vanishing [Infinite k] {S : Set (Fin n → k)} (hS : ∀ v ∈ S, ∀ c : k, c • v ∈ S) :
    Homog (vanishingIdeal k S) := by
  intro f hf d v hv
  have : line v f = 0 := Polynomial.funext fun c => by
    rw [line_eval, Polynomial.eval_zero]; exact hf _ (hS v hv c)
  rw [← line_coeff, this, Polynomial.coeff_zero]

theorem zero_mem_cone {I : Ideal (MvPolynomial (Fin n) k)} (hI : Homog I) (hT : I ≠ ⊤) :
    (0 : Fin n → k) ∈ zeroLocus k I := by
  intro p hp
  have h := hI p hp 0
  rw [homogeneousComponent_zero] at h
  by_contra hne
  have h0 : coeff 0 p ≠ 0 := by
    have : aeval (0 : Fin n → k) p = coeff 0 p := by
      rw [← constantCoeff_eq, ← eval_zero]
      rfl
    rwa [← this]
  exact hT (Ideal.eq_top_of_isUnit_mem _ h ((isUnit_iff_ne_zero.2 h0).map C))

end scaling

section contraction
variable {k : Type} [Field k] {n : ℕ} {I : Ideal (MvPolynomial (Fin n) k)}

/-- Contraction of the first factor by a functional. -/
noncomputable def contr (φ : Coord I →ₗ[k] k) (r : ℕ) : TPow I (r + 1) →ₗ[k] TPow I r :=
  lift (LinearMap.uncurryLeft (M := fun _ : Fin (r + 1) => Coord I)
    (φ.smulRight (PiTensorProduct.tprod k : MultilinearMap k (fun _ : Fin r => Coord I) (TPow I r))))

theorem contr_tprod (φ : Coord I →ₗ[k] k) (r : ℕ) (a : Fin (r + 1) → Coord I) :
    contr φ r (PiTensorProduct.tprod k a) = φ (a 0) • PiTensorProduct.tprod k (fun i => a i.succ) := by
  rw [contr, lift.tprod, LinearMap.uncurryLeft_apply]
  rfl

/-- Contraction of the last factors by a functional. -/
noncomputable def rest (r : ℕ) (ψ : TPow I r →ₗ[k] k) : TPow I (r + 1) →ₗ[k] Coord I :=
  lift (LinearMap.uncurryLeft (M := fun _ : Fin (r + 1) => Coord I)
    { toFun := fun x => (ψ.smulRight (x : Coord I)).compMultilinearMap
        (PiTensorProduct.tprod k : MultilinearMap k (fun _ : Fin r => Coord I) (TPow I r))
      map_add' := fun x y => MultilinearMap.ext fun a => smul_add (ψ (PiTensorProduct.tprod k a)) x y
      map_smul' := fun c x => MultilinearMap.ext fun a => smul_comm (ψ (PiTensorProduct.tprod k a)) c x })

theorem rest_tprod (r : ℕ) (ψ : TPow I r →ₗ[k] k) (a : Fin (r + 1) → Coord I) :
    rest r ψ (PiTensorProduct.tprod k a) = ψ (PiTensorProduct.tprod k (fun i => a i.succ)) • a 0 := by
  rw [rest, lift.tprod, LinearMap.uncurryLeft_apply]
  rfl

theorem rest_contr (r : ℕ) (ψ : TPow I r →ₗ[k] k) (φ : Coord I →ₗ[k] k) (t : TPow I (r + 1)) :
    ψ (contr φ r t) = φ (rest r ψ t) := by
  have : ψ ∘ₗ contr φ r = φ ∘ₗ rest r ψ := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply]
    rw [contr_tprod, rest_tprod, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  exact LinearMap.congr_fun this t

theorem sep (Φ : Set (Coord I →ₗ[k] k)) (hΦ : ∀ a, (∀ φ ∈ Φ, φ a = 0) → a = 0) (r : ℕ) (t : TPow I (r + 1))
    (h : ∀ φ ∈ Φ, contr φ r t = 0) : t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k (Coord I)
  let B := fun r : ℕ => Basis.piTensorProduct (fun _ : Fin r => b)
  have hz : ∀ ψ : TPow I r →ₗ[k] k, rest r ψ t = 0 := fun ψ => hΦ _ fun φ hφ => by
    rw [← rest_contr, h φ hφ, map_zero]
  refine (B (r + 1)).ext_elem fun q => ?_
  have key : (B (r + 1)).coord q = b.coord (q 0) ∘ₗ rest r ((B r).coord fun i => q i.succ) := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply]
    rw [rest_tprod, map_smul, Module.Basis.coord_apply, Module.Basis.coord_apply, Module.Basis.coord_apply]
    simp only [B, Basis.piTensorProduct_repr_tprod_apply]
    rw [Fin.prod_univ_succ, smul_eq_mul, mul_comm]
  have := LinearMap.congr_fun key t
  rw [LinearMap.comp_apply, hz, map_zero, Module.Basis.coord_apply] at this
  rw [this, map_zero]; rfl

theorem coface_tprod (r : ℕ) (i : Fin (r + 1)) (a : Fin r → Coord I) :
    coface I r i (PiTensorProduct.tprod k a) = PiTensorProduct.tprod k (i.insertNth (1 : Coord I) a : Fin (r + 1) → Coord I) := by
  rw [coface, lift.tprod]; rfl

theorem contr_coface_zero (φ : Coord I →ₗ[k] k) (h1 : φ 1 = 1) (r : ℕ) (t : TPow I r) :
    contr φ r (coface I r 0 t) = t := by
  have : contr φ r ∘ₗ coface I r 0 = LinearMap.id := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply]
    rw [coface_tprod, contr_tprod]
    simp [h1]
  exact LinearMap.congr_fun this t

theorem contr_coface_succ (φ : Coord I →ₗ[k] k) (r : ℕ) (i : Fin (r + 1)) (t : TPow I (r + 1)) :
    contr φ (r + 1) (coface I (r + 1) i.succ t) = coface I r i (contr φ r t) := by
  have : contr φ (r + 1) ∘ₗ coface I (r + 1) i.succ = coface I r i ∘ₗ contr φ r := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply]
    rw [coface_tprod, contr_tprod, contr_tprod, map_smul, coface_tprod]
    have e0 : (i.succ.insertNth (1 : Coord I) a : Fin (r + 2) → Coord I) 0 = a 0 := by
      have := Fin.insertNth_apply_succAbove (α := fun _ => Coord I) i.succ 1 a 0
      rwa [Fin.succ_succAbove_zero] at this
    have e1 : (fun j : Fin (r + 1) => (i.succ.insertNth (1 : Coord I) a : Fin (r + 2) → Coord I) j.succ) =
        (i.insertNth (1 : Coord I) (fun j : Fin r => a j.succ) : Fin (r + 1) → Coord I) := by
      funext j
      refine Fin.succAboveCases i ?_ (fun j => ?_) j
      · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
      · rw [Fin.insertNth_apply_succAbove, ← Fin.succ_succAbove_succ, Fin.insertNth_apply_succAbove]
    rw [e0, e1]
  exact LinearMap.congr_fun this t

theorem contr_cob_zero (φ : Coord I →ₗ[k] k) (h1 : φ 1 = 1) (t : TPow I 0) :
    contr φ 0 (coboundary I 0 t) = t := by
  simp [coboundary, contr_coface_zero φ h1]

theorem contr_cob (φ : Coord I →ₗ[k] k) (h1 : φ 1 = 1) (r : ℕ) (t : TPow I (r + 1)) :
    contr φ (r + 1) (coboundary I (r + 1) t) = t - coboundary I r (contr φ r t) := by
  rw [coboundary, Fin.sum_univ_succ, LinearMap.add_apply, map_add]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, contr_coface_succ, coboundary]
  rw [contr_coface_zero φ h1, sub_eq_add_neg, Fin.val_zero, pow_zero, one_smul]
  congr 1
  rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Fin.val_succ, pow_succ, mul_neg, mul_one, ← add_smul, neg_add_cancel, zero_smul]

theorem cob_cob (Φ : Set (Coord I →ₗ[k] k)) (hΦ : ∀ a, (∀ φ ∈ Φ, φ a = 0) → a = 0) (h1 : ∀ φ ∈ Φ, φ 1 = 1) :
    ∀ (r : ℕ) (t : TPow I r), coboundary I (r + 1) (coboundary I r t) = 0
  | 0, t => sep Φ hΦ _ _ fun φ hφ => by
    rw [contr_cob φ (h1 φ hφ), contr_cob_zero φ (h1 φ hφ), sub_self]
  | r + 1, t => sep Φ hΦ _ _ fun φ hφ => by
    rw [contr_cob φ (h1 φ hφ), contr_cob φ (h1 φ hφ), map_sub, cob_cob Φ hΦ h1 r]
    abel

/-- Evaluation at a point of the cone. -/
noncomputable def ev (v : zeroLocus k I) : Coord I →ₐ[k] k := Ideal.Quotient.liftₐ I (aeval v.1) v.2

theorem ev_mk (v : zeroLocus k I) (f : MvPolynomial (Fin n) k) : ev v (Ideal.Quotient.mk I f) = aeval v.1 f := rfl

/-- The multilinear map behind the evaluation at a tuple of points. -/
noncomputable def EvM {r : ℕ} (p : Fin r → zeroLocus k I) : MultilinearMap k (fun _ : Fin r => Coord I) k :=
  (MultilinearMap.mkPiAlgebra k (Fin r) k).compLinearMap fun j => (ev (p j)).toLinearMap

theorem EvM_apply {r : ℕ} (p : Fin r → zeroLocus k I) (a : Fin r → Coord I) : EvM p a = ∏ j, ev (p j) (a j) := by
  simp [EvM]

theorem EvM_one {r : ℕ} (p : Fin r → zeroLocus k I) : EvM p 1 = 1 := by
  rw [EvM_apply]; exact Finset.prod_eq_one fun j _ => map_one _

theorem EvM_mul {r : ℕ} (p : Fin r → zeroLocus k I) (x y : Fin r → Coord I) : EvM p (x * y) = EvM p x * EvM p y := by
  rw [EvM_apply, EvM_apply, EvM_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => map_mul _ _ _

/-- Evaluation at a tuple of points of the cone. -/
noncomputable def Ev {r : ℕ} (p : Fin r → zeroLocus k I) : TPow I r →ₐ[k] k :=
  liftAlgHom (EvM p)
    (EvM_one p) (EvM_mul p)

theorem Ev_tprod {r : ℕ} (p : Fin r → zeroLocus k I) (a : Fin r → Coord I) :
    Ev p (PiTensorProduct.tprod k a) = ∏ j, ev (p j) (a j) := by
  rw [← EvM_apply]
  exact lift.tprod a

theorem Ev_succ {r : ℕ} (p : Fin (r + 1) → zeroLocus k I) (t : TPow I (r + 1)) :
    Ev p t = Ev (fun j => p j.succ) (contr (ev (p 0)).toLinearMap r t) := by
  have : (Ev p).toLinearMap = (Ev fun j => p j.succ).toLinearMap ∘ₗ contr (ev (p 0)).toLinearMap r := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [contr_tprod, map_smul, Ev_tprod, Ev_tprod, Fin.prod_univ_succ]; rfl
  exact LinearMap.congr_fun this t

theorem ev_sep [IsAlgClosed k] (hI : I.IsRadical) (a : Coord I) (h : ∀ v : zeroLocus k I, ev v a = 0) : a = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have h2 : f ∈ vanishingIdeal k (zeroLocus k I) := fun v hv => h ⟨v, hv⟩
  rwa [vanishingIdeal_zeroLocus_eq_radical, hI.radical] at h2

theorem Ev_sep [IsAlgClosed k] (hI : I.IsRadical) : ∀ (r : ℕ) (t : TPow I r),
    (∀ p : Fin r → zeroLocus k I, Ev p t = 0) → t = 0
  | 0, t, h => by
    let i0 := isEmptyEquiv (R := k) (s := fun _ : Fin 0 => Coord I) (Fin 0)
    have key : (Ev (I := I) fun j : Fin 0 => j.elim0).toLinearMap = i0.toLinearMap := by
      refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
      simp only [LinearMap.compMultilinearMap_apply, AlgHom.toLinearMap_apply]
      rw [Ev_tprod]
      exact (isEmptyEquiv_apply_tprod (R := k) (s := fun _ : Fin 0 => Coord I) (Fin 0) a).symm ▸ Fin.prod_univ_zero _
    have h2 : i0 t = 0 := (LinearMap.congr_fun key t).symm.trans (h fun j => j.elim0)
    exact i0.map_eq_zero_iff.1 h2
  | r + 1, t, h => by
    refine sep (Set.range fun v : zeroLocus k I => (ev v).toLinearMap)
      (fun a ha => ev_sep hI a fun v => ha _ ⟨v, rfl⟩) r t ?_
    rintro _ ⟨v, rfl⟩
    refine Ev_sep hI r _ fun p => ?_
    have := h (Fin.cons v p)
    rw [Ev_succ] at this
    simpa using this

theorem Ev_coadd {r : ℕ} (p : Fin r → zeroLocus k I) (f : MvPolynomial (Fin n) k) :
    Ev p (coadd I r f) = aeval (∑ j, (p j).1) f := by
  have : (Ev p).comp (coadd I r) = aeval (∑ j, (p j).1) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, coadd, aeval_X, aeval_X, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : singleAlgHom (R := k) (A := fun _ : Fin r => Coord I) j (Ideal.Quotient.mk I (X i)) =
        PiTensorProduct.tprod k (Pi.mulSingle j (Ideal.Quotient.mk I (X i) : Coord I)) := rfl
    rw [hs, Ev_tprod, Finset.prod_eq_single j]
    · rw [Pi.mulSingle_eq_same, ev_mk, aeval_X]
    · intro l _ hl
      rw [Pi.mulSingle_eq_of_ne hl, map_one]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact DFunLike.congr_fun this f

theorem ker_eq [IsAlgClosed k] (hI : I.IsRadical) (r : ℕ) :
    RingHom.ker (coadd I r) = vanishingIdeal k (secantCone I r) := by
  ext f
  rw [RingHom.mem_ker]
  constructor
  · rintro h _ ⟨p, hp, rfl⟩
    have := Ev_coadd (fun j => ⟨p j, hp j⟩) f
    rw [h, map_zero] at this
    exact this.symm
  · intro h
    refine Ev_sep hI r _ fun p => ?_
    rw [Ev_coadd]
    exact h _ ⟨fun j => (p j).1, fun j => (p j).2, rfl⟩

end contraction

end OMA.P410598

open OMA.P410598 in
theorem OMA.solution : type_of% @OMA.S_mo_410598.main := by
  intro k _ _ n I hr hh hT
  have h0 := zero_mem_cone hh hT
  have hsub : ∀ r, secantCone I r ⊆ secantCone I (r + 1) := by
    rintro r _ ⟨p, hp, rfl⟩
    refine ⟨Fin.cons 0 p, fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact h0
      · exact hp j
    · rw [Fin.sum_univ_succ]; simp
  let Φ : Set (Coord I →ₗ[k] k) := Set.range fun v : zeroLocus k I => (ev v).toLinearMap
  have hΦ : ∀ a, (∀ φ ∈ Φ, φ a = 0) → a = 0 := fun a ha => ev_sep hr a fun v => ha _ ⟨v, rfl⟩
  have h1 : ∀ φ ∈ Φ, φ 1 = 1 := by rintro _ ⟨v, rfl⟩; exact map_one (ev v)
  let φ := (ev (⟨0, h0⟩ : zeroLocus k I)).toLinearMap
  have hφ : φ 1 = 1 := map_one (ev _)
  refine ⟨ker_eq hr, fun r => ?_, fun r => ⟨hsub r, ?_⟩, ?_, fun r t => ⟨fun ht => ?_, ?_⟩⟩
  · rw [ker_eq hr]
    haveI : Infinite k := IsAlgClosed.instInfinite
    refine homog_vanishing ?_
    rintro _ ⟨p, hp, rfl⟩ c
    exact ⟨fun j => c • p j, fun j => cone_smul hh (hp j) c, by rw [Finset.smul_sum]⟩
  · rw [ker_eq hr, ker_eq hr]
    exact fun f hf v hv => hf v (hsub r hv)
  · intro a b hab
    rw [← contr_cob_zero φ hφ a, hab, contr_cob_zero φ hφ]
  · have := contr_cob φ hφ r t
    rw [ht, map_zero] at this
    exact ⟨contr φ r t, (sub_eq_zero.1 this.symm).symm⟩
  · rintro ⟨s, rfl⟩
    exact cob_cob Φ hΦ h1 r s
