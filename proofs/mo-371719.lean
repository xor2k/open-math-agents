import OMAStatements.S_mo_371719
open OMA.S_mo_371719

open MvPolynomial
open scoped Cardinal

lemma mo371719_trdeg {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
    {n : ℕ} (hn : 1 ≤ n)
    (e : MvPolynomial (Fin n) ℚ ≃ₐ[ℚ] MvPolynomial (Fin (n - 1)) A) :
    Algebra.trdeg ℚ A ≤ 1 := by
  have h := trdeg_add_le (R := ℚ) (S := A)
    (A := MvPolynomial (Fin (n - 1)) A)
  rw [← e.trdeg_eq, MvPolynomial.trdeg_of_isDomain, MvPolynomial.trdeg_of_isDomain] at h
  simp only [Cardinal.lift_id, Cardinal.mk_fin] at h
  apply (Cardinal.add_nat_le_add_nat_iff (n - 1)).mp
  convert h using 1
  rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le hn]

lemma mo371719_alg {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
    (hd : Algebra.trdeg ℚ A ≤ 1) {x : A} (hx : Transcendental ℚ x) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ {x}) A := by
  let S := Algebra.adjoin ℚ ({x} : Set A)
  let f : Polynomial ℚ →ₐ[ℚ] S :=
    (Polynomial.aeval x).codRestrict S (by
      intro q
      change _ ∈ Algebra.adjoin ℚ {x}
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨q, rfl⟩)
  have he : Function.Bijective f := by
    constructor
    · intro a b hab
      exact (transcendental_iff_injective.mp hx) (congrArg Subtype.val hab)
    · intro a
      have ha := a.property
      change (a : A) ∈ Algebra.adjoin ℚ ({x} : Set A) at ha
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
      obtain ⟨q, hq⟩ := ha
      exact ⟨q, Subtype.ext hq⟩
  have hs : Algebra.trdeg ℚ S = 1 :=
    (AlgEquiv.ofBijective f he).trdeg_eq.symm.trans Polynomial.trdeg_of_isDomain
  have : FaithfulSMul ℚ S := (faithfulSMul_iff_algebraMap_injective ℚ S).2
    (RingHom.injective (algebraMap ℚ S))
  have : FaithfulSMul S A := (faithfulSMul_iff_algebraMap_injective S A).2
    Subtype.val_injective
  have h := (trdeg_add_le (R := ℚ) (S := S) (A := A)).trans hd
  rw [hs, add_comm] at h
  have hh : Algebra.trdeg S A + (↑(1 : ℕ) : Cardinal) ≤ 0 + (↑(1 : ℕ) : Cardinal) := by
    simpa using h
  exact trdeg_eq_zero_iff.mp
    (le_antisymm ((Cardinal.add_nat_le_add_nat_iff 1).mp hh) (zero_le))

lemma mo371719_factor {A σ : Type} [CommRing A] [IsDomain A]
    {a : A} (ha : a ≠ 0) {p : MvPolynomial σ A} (hp : p ∣ C a) :
    ∃ b : A, C b = p := by
  classical
  obtain ⟨q, hq⟩ := hp
  have hp0 : p ≠ 0 := by
    intro h
    exact ha (by simpa [h] using hq)
  have hq0 : q ≠ 0 := by
    intro h
    exact ha (by simpa [h] using hq)
  have hd (i : σ) : degreeOf i p = 0 := by
    have hh := congrArg (degreeOf i) hq
    rw [degreeOf_C, degreeOf_mul_eq hp0 hq0] at hh
    omega
  have hv : p.vars = ∅ := by
    ext i
    simp [mem_vars_iff_degreeOf_ne_zero, hd]
  refine ⟨p.coeff 0, (totalDegree_eq_zero_iff_eq_C.mp ?_).symm⟩
  change p.degrees.toFinset = ∅ at hv
  have hz : p.degrees = 0 := Multiset.toFinset_eq_empty.mp hv
  have hh := totalDegree_le_degrees_card p
  rw [hz, Multiset.card_zero] at hh
  exact Nat.eq_zero_of_le_zero hh

lemma mo371719_prime {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (f : R →+* ℚ) {a : R}
    (ha : a ≠ 0) (hf : f a = 0) : ∃ p, Prime p ∧ p ∣ a ∧ f p = 0 := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (ha rfl).elim
  | h₂ u hu => exact ((hu.map f).ne_zero hf).elim
  | h₃ a p ha hp ih =>
    rw [map_mul, mul_eq_zero] at hf
    rcases hf with h | h
    · exact ⟨p, hp, dvd_mul_right _ _, h⟩
    · obtain ⟨q, hq, hd, hz⟩ := ih (fun h' => ha (by simp [h'])) h
      exact ⟨q, hq, dvd_mul_of_dvd_right hd _, hz⟩

lemma mo371719_line {σ : Type} (v : σ → ℚ) (t : ℚ) (p : MvPolynomial σ ℚ) :
    Polynomial.aeval t (MvPolynomial.aeval (fun j => Polynomial.C (v j) * Polynomial.X) p)
      = MvPolynomial.aeval (fun j => v j * t) p := by
  have eq : (Polynomial.aeval t).comp
      (MvPolynomial.aeval (fun j => Polynomial.C (v j) * Polynomial.X)) =
      MvPolynomial.aeval (fun j => v j * t) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp
  exact DFunLike.congr_fun eq p

lemma mo371719_degree {g : Polynomial ℚ} (h0 : Polynomial.aeval (0 : ℚ) g = 0)
    (hg : g ≠ 0) : g.natDegree ≠ 0 := by
  intro hd
  obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd
  have hc : c = 0 := by simpa using h0
  exact hg (by simp [hc])

lemma mo371719_trans {A : Type} [CommRing A] [Algebra ℚ A]
    (f : A →ₐ[ℚ] Polynomial ℚ) {x : A}
    (h0 : Polynomial.aeval (0 : ℚ) (f x) = 0) (hx : f x ≠ 0) :
    Transcendental ℚ x := by
  have ht := Polynomial.transcendental (f x) (mo371719_degree h0 hx)
    (mem_nonZeroDivisors_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hx))
  apply transcendental_iff_injective.mpr
  intro q q' h
  apply transcendental_iff_injective.mp ht
  simpa only [Polynomial.aeval_algHom_apply] using congrArg f h

lemma mo371719_inj {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
    (hd : Algebra.trdeg ℚ A ≤ 1) (f : A →ₐ[ℚ] Polynomial ℚ)
    {p : A} (ht : Transcendental ℚ p) (ht' : Transcendental ℚ (f p)) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro a ha
  by_contra hn
  have halg := mo371719_alg hd ht
  obtain ⟨c, hc, b, hb⟩ := (halg.1 a).exists_nonzero_dvd
      (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
  have hc' : (c : A) ∈ (Polynomial.aeval (R := ℚ) p).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact c.property
  obtain ⟨q, hq⟩ := hc'
  change Polynomial.aeval p q = (c : A) at hq
  have hz : Polynomial.aeval (f p) q = 0 := by
    rw [Polynomial.aeval_algHom_apply, hq]
    change f ((algebraMap (Algebra.adjoin ℚ {p}) A) c) = 0
    rw [hb, map_mul, ha, zero_mul]
  have hq0 : q = 0 := (transcendental_iff_injective.mp ht') (by simpa using hz)
  apply hc
  apply Subtype.ext
  simpa [hq0] using hq.symm

lemma mo371719_dvd {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
    (hd : Algebra.trdeg ℚ A ≤ 1) (r : A →ₐ[ℚ] ℚ)
    {p x : A} (hp : Prime p) (hp0 : r p = 0) (hx0 : r x = 0)
    (ht : x ≠ 0 → Transcendental ℚ x) : p ∣ x := by
  by_cases hx : x = 0
  · simp [hx]
  have halg := mo371719_alg hd (ht hx)
  obtain ⟨c, hc, hdiv⟩ := (halg.1 p).exists_nonzero_dvd
      (mem_nonZeroDivisors_iff_ne_zero.mpr hp.ne_zero)
  have hc' : (c : A) ∈ (Polynomial.aeval (R := ℚ) x).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact c.property
  obtain ⟨q, hq⟩ := hc'
  have hqn : q ≠ 0 := by
    intro he
    apply hc
    apply Subtype.ext
    simpa [he] using hq.symm
  obtain ⟨g, hg, hgn⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hqn 0
  simp only [map_zero, sub_zero] at hg hgn
  change p ∣ (c : A) at hdiv
  change Polynomial.aeval x q = (c : A) at hq
  rw [← hq, hg, map_mul, map_pow, Polynomial.aeval_X] at hdiv
  rcases hp.dvd_or_dvd hdiv with h | h
  · exact hp.dvd_of_dvd_pow h
  · obtain ⟨y, hy⟩ := h
    apply False.elim
    apply hgn
    apply Polynomial.X_dvd_iff.mpr
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hz := congrArg r hy
    simpa [← Polynomial.aeval_algHom_apply, hx0, hp0] using hz

lemma mo371719_surj {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
    (f : A →ₐ[ℚ] Polynomial ℚ) (r : A →ₐ[ℚ] ℚ)
    (hf : Function.Injective f) (hr : ∀ a, Polynomial.aeval (0 : ℚ) (f a) = r a)
    {p : A} (hp : p ≠ 0) (hp0 : r p = 0)
    (hdvd : ∀ a, r a = 0 → p ∣ a) :
    Function.Surjective (Polynomial.aeval (R := ℚ) p) := by
  have hpn : f p ≠ 0 := fun h => hp (hf (by simp [h]))
  have hpd : 0 < (f p).natDegree := Nat.pos_of_ne_zero (mo371719_degree ((hr p).trans hp0) hpn)
  intro a
  generalize he : (f a).natDegree = n
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    let b := a - algebraMap ℚ A (r a)
    have hb : r b = 0 := by simp [b]
    by_cases hz : b = 0
    · exact ⟨Polynomial.C (r a), by simpa using (sub_eq_zero.mp hz).symm⟩
    obtain ⟨c, hc⟩ := hdvd b hb
    have hcn : f c ≠ 0 := by
      intro h
      have := hf (show f c = f 0 by simpa using h)
      exact hz (by simp [hc, this])
    have hbc : (f b).natDegree = (f p).natDegree + (f c).natDegree := by
      rw [hc, map_mul, Polynomial.natDegree_mul hpn hcn]
    have hba : (f b).natDegree ≤ n := by
      have h := Polynomial.natDegree_sub_le (f a) (Polynomial.C (r a))
      simpa [b, he] using h
    obtain ⟨q, hq⟩ := ih (f c).natDegree (by omega) c rfl
    refine ⟨Polynomial.X * q + Polynomial.C (r a), ?_⟩
    simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hq]
    rw [← hc]
    simp [b]

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_371719.main := by
  classical
  intro n A _ _ hn ⟨e⟩
  let B := MvPolynomial (Fin (n - 1)) A
  let P := MvPolynomial (Fin n) ℚ
  have : IsDomain B := Function.Injective.isDomain e.symm.toRingHom e.symm.injective
  have : IsDomain A := Function.Injective.isDomain (C : A →+* B) (C_injective _ _)
  have : UniqueFactorizationMonoid B :=
    e.toRingEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  let i : A →ₐ[ℚ] P := e.symm.toAlgHom.comp (IsScalarTower.toAlgHom ℚ A B)
  have hi : Function.Injective i := e.symm.injective.comp (C_injective _ _)
  let r : A →ₐ[ℚ] ℚ := (MvPolynomial.aeval (fun _ : Fin n => (0 : ℚ))).comp i
  have hninj : ¬ Function.Injective r := by
    intro hr
    let er : A ≃ₐ[ℚ] ℚ := AlgEquiv.ofBijective r ⟨hr, fun c =>
      ⟨algebraMap ℚ A c, by simpa using r.commutes c⟩⟩
    have hh := (e.trans (MvPolynomial.mapAlgEquiv (Fin (n - 1)) er)).trdeg_eq
    simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fin] at hh
    have hnat : n = n - 1 := by exact_mod_cast hh
    omega
  have hex : ∃ a : A, a ≠ 0 ∧ r a = 0 := by
    by_contra! h
    exact hninj ((injective_iff_map_eq_zero r).mpr (fun a ha => not_not.mp (fun hna => h a hna ha)))
  obtain ⟨a, ha, hra⟩ := hex
  let rb : B →+* ℚ := r.toRingHom.comp MvPolynomial.constantCoeff
  have hca : (C a : B) ≠ 0 := by simpa using ha
  have hrba : rb (C a) = 0 := by
    change r (MvPolynomial.constantCoeff (C a : B)) = 0
    rw [constantCoeff_C]
    exact hra
  obtain ⟨q, hq, hqa, hqr⟩ := mo371719_prime rb hca hrba
  obtain ⟨p, hpq⟩ := mo371719_factor ha hqa
  subst q
  have hp0 : r p = 0 := by
    change r (MvPolynomial.constantCoeff (C p : B)) = 0 at hqr
    rwa [constantCoeff_C] at hqr
  have hp : Prime p := by
    refine ⟨?_, ?_, ?_⟩
    · exact fun h => hq.ne_zero (by simp [h])
    · intro h
      exact hq.not_isUnit (h.map MvPolynomial.C)
    · intro b c h
      have hh : (C p : B) ∣ C b * C c := by
        rw [← C_mul]
        exact map_dvd MvPolynomial.C h
      have ht := hq.dvd_or_dvd hh
      rcases ht with ht | ht
      · left
        have hh := map_dvd (MvPolynomial.constantCoeff : B →+* A) ht
        rw [constantCoeff_C, constantCoeff_C] at hh
        exact hh
      · right
        have hh := map_dvd (MvPolynomial.constantCoeff : B →+* A) ht
        rw [constantCoeff_C, constantCoeff_C] at hh
        exact hh
  have hne : i p ≠ 0 := fun h => hp.ne_zero (hi (by simpa using h))
  have hv : ∃ v : Fin n → ℚ, MvPolynomial.aeval v (i p) ≠ 0 := by
    by_contra! h
    apply hne
    apply MvPolynomial.funext
    intro v
    simpa [MvPolynomial.aeval_eq_eval] using h v
  obtain ⟨v, hv⟩ := hv
  let f : A →ₐ[ℚ] Polynomial ℚ :=
    (MvPolynomial.aeval (fun j => Polynomial.C (v j) * Polynomial.X)).comp i
  have hf0 : ∀ a, Polynomial.aeval (0 : ℚ) (f a) = r a := by
    intro a
    change Polynomial.aeval (0 : ℚ) (MvPolynomial.aeval _ (i a)) =
      MvPolynomial.aeval (fun _ => (0 : ℚ)) (i a)
    simpa using mo371719_line v 0 (i a)
  have hfp : f p ≠ 0 := by
    intro h
    have ht := mo371719_line v 1 (i p)
    change Polynomial.aeval (1 : ℚ) (f p) = _ at ht
    apply hv
    simpa [h] using ht.symm
  have hd := mo371719_trdeg hn e
  have htp := mo371719_trans f ((hf0 p).trans hp0) hfp
  have htf := Polynomial.transcendental (f p) (mo371719_degree ((hf0 p).trans hp0) hfp)
    (mem_nonZeroDivisors_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hfp))
  have hf := mo371719_inj hd f htp htf
  have hdiv : ∀ a, r a = 0 → p ∣ a := by
    intro a ha
    apply mo371719_dvd hd r hp hp0 ha
    intro h
    exact mo371719_trans f ((hf0 a).trans ha) (fun hz => h (hf (by simpa using hz)))
  exact ⟨(AlgEquiv.ofBijective (Polynomial.aeval (R := ℚ) p)
    ⟨transcendental_iff_injective.mp htp, mo371719_surj f r hf hf0 hp.ne_zero hp0 hdiv⟩).symm⟩
