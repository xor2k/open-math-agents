import OMAStatements.S_mo_498219
import Mathlib

namespace P498219
open OMA.S_mo_498219 MvPolynomial Module

variable {K : Type*} [Field K] {n : ℕ}

instance fdHom (q : ℕ) : FiniteDimensional K (homogeneousSubmodule (Fin n) K q) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin n) K q)

lemma ker_mk (J : Ideal (PolynomialRing K n)) :
    LinearMap.ker (Ideal.Quotient.mkₐ K J).toLinearMap = J.restrictScalars K := by
  ext x
  simp [Ideal.Quotient.eq_zero_iff_mem]

lemma dimA (J : Ideal (PolynomialRing K n)) (q : ℕ) :
    finrank K (gradedPiece J q) +
      finrank K (homogeneousSubmodule (Fin n) K q ⊓ J.restrictScalars K : Submodule K _) =
      finrank K (homogeneousSubmodule (Fin n) K q) := by
  set φ := (Ideal.Quotient.mkₐ K J).toLinearMap
  have h := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict (homogeneousSubmodule (Fin n) K q))
  rw [LinearMap.range_domRestrict] at h
  have hk : finrank K (LinearMap.ker (φ.domRestrict (homogeneousSubmodule (Fin n) K q))) =
      finrank K (homogeneousSubmodule (Fin n) K q ⊓ J.restrictScalars K : Submodule K _) := by
    rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype,
      ker_mk]
  rw [hk] at h
  exact h

lemma comp_mul (f r : PolynomialRing K n) (e q : ℕ) (hf : f.IsHomogeneous e) :
    homogeneousComponent (q + e) (f * r) = f * homogeneousComponent q r := by
  conv_lhs => rw [← sum_homogeneousComponent r, Finset.mul_sum]
  rw [map_sum]
  by_cases hq : q ∈ Finset.range (r.totalDegree + 1)
  · rw [Finset.sum_eq_single q]
    · rw [homogeneousComponent_of_mem (n := e + q) (hf.mul (homogeneousComponent_isHomogeneous q r))]
      rw [if_pos (by omega)]
    · intro b _ hb
      rw [homogeneousComponent_of_mem (n := e + b) (hf.mul (homogeneousComponent_isHomogeneous b r))]
      rw [if_neg (by omega)]
    · intro h; exact absurd hq h
  · have h0 : homogeneousComponent q r = 0 := by
      apply homogeneousComponent_eq_zero
      simp only [Finset.mem_range, not_lt] at hq; omega
    rw [h0, mul_zero]
    apply Finset.sum_eq_zero
    intro b hb
    rw [homogeneousComponent_of_mem (n := e + b) (hf.mul (homogeneousComponent_isHomogeneous b r))]
    rw [if_neg]
    simp only [Finset.mem_range] at hb hq; omega

lemma comp_mul_lt (f r : PolynomialRing K n) (e q : ℕ) (hf : f.IsHomogeneous e) (hq : q < e) :
    homogeneousComponent q (f * r) = 0 := by
  conv_lhs => rw [← sum_homogeneousComponent r, Finset.mul_sum]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro b hb
  rw [homogeneousComponent_of_mem (n := e + b) (hf.mul (homogeneousComponent_isHomogeneous b r))]
  rw [if_neg (by omega)]

lemma mem_sup_span (J : Ideal (PolynomialRing K n)) (f x : PolynomialRing K n) :
    x ∈ J ⊔ Ideal.span {f} ↔ ∃ g ∈ J, ∃ r, x = g + f * r := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨g, hg, y, hy, rfl⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨g, hg, r, by ring⟩
  · rintro ⟨g, hg, r, rfl⟩
    exact ⟨g, hg, f * r, Ideal.mem_span_singleton'.mpr ⟨r, by ring⟩, rfl⟩

lemma homog_sup (J : Ideal (PolynomialRing K n)) (hJ : IsHomogeneousIdeal J)
    (f : PolynomialRing K n) (e : ℕ) (hf : f.IsHomogeneous e) :
    IsHomogeneousIdeal (J ⊔ Ideal.span {f}) := by
  intro x hx q
  obtain ⟨g, hg, r, rfl⟩ := (mem_sup_span J f x).mp hx
  rw [map_add, mem_sup_span]
  by_cases hq : e ≤ q
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + e := ⟨q - e, by omega⟩
    exact ⟨_, hJ g hg (p + e), homogeneousComponent p r, by rw [comp_mul f r e p hf]⟩
  · exact ⟨_, hJ g hg q, 0, by rw [comp_mul_lt f r e q hf (by omega)]; ring⟩

lemma dimB (J : Ideal (PolynomialRing K n)) (hJ : IsHomogeneousIdeal J)
    (f : PolynomialRing K n) (e : ℕ) (hf : f.IsHomogeneous e)
    (hreg : ∀ a, f * a ∈ J → a ∈ J) (p : ℕ) :
    finrank K (homogeneousSubmodule (Fin n) K (p + e) ⊓
        (J ⊔ Ideal.span {f}).restrictScalars K : Submodule K _) +
      finrank K (homogeneousSubmodule (Fin n) K p ⊓ J.restrictScalars K : Submodule K _) =
    finrank K (homogeneousSubmodule (Fin n) K (p + e) ⊓ J.restrictScalars K : Submodule K _) +
      finrank K (homogeneousSubmodule (Fin n) K p) := by
  by_cases hf0 : f = 0
  · have htop : J = ⊤ := by
      rw [Ideal.eq_top_iff_one]; apply hreg; rw [hf0, zero_mul]; exact J.zero_mem
    subst htop
    have ht : (⊤ : Ideal (PolynomialRing K n)).restrictScalars K = ⊤ := by
      ext x; simp only [Submodule.restrictScalars_mem, Submodule.mem_top]
    rw [top_sup_eq, ht]
    have h3 : ∀ q, finrank K ((homogeneousSubmodule (Fin n) K q ⊓ ⊤ :
        Submodule K (PolynomialRing K n))) = finrank K (homogeneousSubmodule (Fin n) K q) :=
      fun q => by rw [inf_top_eq]
    rw [h3, h3]
  set L : PolynomialRing K n →ₗ[K] PolynomialRing K n := LinearMap.mulLeft K f
  have hL : Function.Injective L := by
    intro a b hab
    exact mul_left_cancel₀ hf0 hab
  set U := (homogeneousSubmodule (Fin n) K p).map L
  set W := (homogeneousSubmodule (Fin n) K (p + e) ⊓ J.restrictScalars K : Submodule K _)
  have hUW : U ⊔ W = (homogeneousSubmodule (Fin n) K (p + e) ⊓
        (J ⊔ Ideal.span {f}).restrictScalars K : Submodule K _) := by
    apply le_antisymm
    · apply sup_le
      · rintro x ⟨r, hr, rfl⟩
        refine ⟨?_, ?_⟩
        · exact (mem_homogeneousSubmodule _ _).mpr (by rw [add_comm]; exact hf.mul hr)
        · show f * r ∈ J ⊔ Ideal.span {f}
          exact Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨r, mul_comm _ _⟩)
      · intro x hx
        exact ⟨hx.1, Ideal.mem_sup_left hx.2⟩
    · rintro x ⟨hx1, hx2⟩
      obtain ⟨g, hg, r, rfl⟩ := (mem_sup_span J f x).mp hx2
      have hx : g + f * r = homogeneousComponent (p + e) (g + f * r) :=
        (homogeneousComponent_of_mem (m := p + e) hx1).trans (if_pos rfl) |>.symm
      rw [hx, map_add, comp_mul f r e p hf, add_comm]
      apply Submodule.add_mem_sup
      · exact ⟨_, homogeneousComponent_isHomogeneous p r, rfl⟩
      · exact ⟨homogeneousComponent_isHomogeneous _ _, hJ g hg _⟩
  have hUiW : U ⊓ W = (homogeneousSubmodule (Fin n) K p ⊓ J.restrictScalars K :
      Submodule K _).map L := by
    apply le_antisymm
    · rintro x ⟨⟨r, hr, rfl⟩, hx2⟩
      exact ⟨r, ⟨hr, hreg r hx2.2⟩, rfl⟩
    · rintro x ⟨r, ⟨hr1, hr2⟩, rfl⟩
      refine ⟨⟨r, hr1, rfl⟩, (mem_homogeneousSubmodule _ _).mpr (by rw [add_comm]; exact hf.mul hr1), ?_⟩
      show f * r ∈ J
      exact J.mul_mem_left f hr2
  have key := Submodule.finrank_sup_add_finrank_inf_eq U W
  have e1 := (Submodule.equivMapOfInjective L hL (homogeneousSubmodule (Fin n) K p)).finrank_eq
  have e2 := (Submodule.equivMapOfInjective L hL
    (homogeneousSubmodule (Fin n) K p ⊓ J.restrictScalars K : Submodule K _)).finrank_eq
  rw [← hUW, e2, ← hUiW, e1, add_comm (finrank K W)]
  exact key

lemma gp_step (J : Ideal (PolynomialRing K n)) (hJ : IsHomogeneousIdeal J)
    (f : PolynomialRing K n) (e : ℕ) (hf : f.IsHomogeneous e)
    (hreg : ∀ a, f * a ∈ J → a ∈ J) (p : ℕ) :
    (finrank K (gradedPiece (J ⊔ Ideal.span {f}) (p + e)) : ℤ) =
      finrank K (gradedPiece J (p + e)) - finrank K (gradedPiece J p) := by
  have h1 := dimA (J ⊔ Ideal.span {f}) (p + e)
  have h2 := dimA J (p + e)
  have h3 := dimA J p
  have h4 := dimB J hJ f e hf hreg p
  omega

lemma gp_step_lt (J : Ideal (PolynomialRing K n)) (hJ : IsHomogeneousIdeal J)
    (f : PolynomialRing K n) (e : ℕ) (hf : f.IsHomogeneous e) (q : ℕ) (hq : q < e) :
    (finrank K (gradedPiece (J ⊔ Ideal.span {f}) q) : ℤ) = finrank K (gradedPiece J q) := by
  have h1 := dimA (J ⊔ Ideal.span {f}) q
  have h2 := dimA J q
  have : (homogeneousSubmodule (Fin n) K q ⊓ (J ⊔ Ideal.span {f}).restrictScalars K :
      Submodule K _) = homogeneousSubmodule (Fin n) K q ⊓ J.restrictScalars K := by
    apply le_antisymm
    · rintro x ⟨hx1, hx2⟩
      refine ⟨hx1, ?_⟩
      obtain ⟨g, hg, r, rfl⟩ := (mem_sup_span J f x).mp hx2
      have hx : g + f * r = homogeneousComponent q (g + f * r) :=
        (homogeneousComponent_of_mem (m := q) hx1).trans (if_pos rfl) |>.symm
      show g + f * r ∈ J
      rw [hx, map_add, comp_mul_lt f r e q hf hq, add_zero]
      exact hJ g hg q
    · rintro x ⟨hx1, hx2⟩
      exact ⟨hx1, Ideal.mem_sup_left hx2⟩
  rw [this] at h1
  omega

lemma prefix_zero {d : ℕ} (I : Ideal (PolynomialRing K n)) (f : Fin d → PolynomialRing K n) :
    prefixIdeal I f 0 = I := by
  unfold prefixIdeal
  have : {a | ∃ i : Fin d, i.val < 0 ∧ a = f i} = ∅ := by
    ext a; simp
  rw [this, Ideal.span_empty, sup_bot_eq]

lemma prefix_succ {d : ℕ} (I : Ideal (PolynomialRing K n)) (f : Fin d → PolynomialRing K n)
    (j : ℕ) (hj : j < d) :
    prefixIdeal I f (j + 1) = prefixIdeal I f j ⊔ Ideal.span {f ⟨j, hj⟩} := by
  unfold prefixIdeal
  rw [sup_assoc, ← Ideal.span_union]
  congr 2
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i.val < j
    · exact Or.inl ⟨i, h, rfl⟩
    · right; congr; ext; simp; omega
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨⟨j, hj⟩, by simp, rfl⟩

lemma prefix_homog {d : ℕ} (I : Ideal (PolynomialRing K n)) (hI : IsHomogeneousIdeal I)
    (f : Fin d → PolynomialRing K n) (hf : ∀ i, ∃ q : ℕ, 0 < q ∧ (f i).IsHomogeneous q) :
    ∀ j ≤ d, IsHomogeneousIdeal (prefixIdeal I f j) := by
  intro j
  induction j with
  | zero => intro _; rw [prefix_zero]; exact hI
  | succ j ih =>
    intro hj
    rw [prefix_succ I f j (by omega)]
    obtain ⟨q, -, hq⟩ := hf ⟨j, by omega⟩
    exact homog_sup _ (ih (by omega)) _ q hq

lemma dim_zero (I : Ideal (PolynomialRing K n)) (hI : I ≠ ⊤) :
    finrank K (gradedPiece I 0) = 1 := by
  have h := dimA I 0
  have h0 : (homogeneousSubmodule (Fin n) K 0 ⊓ I.restrictScalars K : Submodule K _) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    obtain ⟨hx1, hx2⟩ := hx
    rw [Submodule.mem_bot]
    rw [homogeneousSubmodule_zero, Submodule.mem_one] at hx1
    obtain ⟨y, rfl⟩ := hx1
    by_cases hy : y = 0
    · simp [hy]
    · exfalso; apply hI
      apply Ideal.eq_top_of_isUnit_mem _ hx2
      exact (isUnit_iff_ne_zero.mpr hy).map _
  have h1 : finrank K (homogeneousSubmodule (Fin n) K 0) = 1 := by
    rw [homogeneousSubmodule_zero, Submodule.one_eq_span]
    exact finrank_span_singleton one_ne_zero
  rw [h0, finrank_bot] at h
  omega

lemma coeff_omx_pow (d i : ℕ) :
    PowerSeries.coeff i ((1 - PowerSeries.X : PowerSeries ℤ) ^ d) =
      if i ≤ d then (-1 : ℤ) ^ i * (d.choose i : ℤ) else 0 := by
  induction d generalizing i with
  | zero =>
    rcases i with _ | i
    · simp
    · simp [PowerSeries.coeff_one]
  | succ d ih =>
    rw [pow_succ, mul_sub, mul_one, map_sub]
    rcases i with _ | i
    · simp [ih]
    · rw [PowerSeries.coeff_succ_mul_X, ih, ih]
      by_cases h1 : i + 1 ≤ d
      · rw [if_pos h1, if_pos (by omega), if_pos (by omega), Nat.choose_succ_succ]
        push_cast; ring
      · by_cases h2 : i ≤ d
        · have : i = d := by omega
          subst this
          rw [if_neg h1, if_pos h2, if_pos (by omega)]
          simp; ring
        · rw [if_neg h1, if_neg h2, if_neg (by omega)]; ring

lemma series_core (d : ℕ) (a : ℕ → ℕ → ℤ) (E : ℕ → ℕ) (hE : ∀ k < d, 0 < E k)
    (hstep : ∀ k < d, ∀ q, a (k + 1) q = a k q - (if E k ≤ q then a k (q - E k) else 0))
    (h : Polynomial ℤ)
    (hnum : ∀ q, h.coeff q = ∑ j ∈ Finset.Icc 0 (min d q),
      (-1 : ℤ) ^ j * (d.choose j : ℤ) * a 0 (q - j)) :
    ∀ q, a d q = ((∏ k ∈ Finset.range d,
      ∑ i ∈ Finset.range (E k), (Polynomial.X : Polynomial ℤ) ^ i) * h).coeff q := by
  let A : ℕ → PowerSeries ℤ := fun k => PowerSeries.mk (a k)
  have step : ∀ k < d, A (k + 1) = (1 - PowerSeries.X ^ (E k)) * A k := by
    intro k hk
    ext q
    simp only [A, PowerSeries.coeff_mk, sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
    rw [hstep k hk q]
  have hAd : ∀ j ≤ d, A j = (∏ k ∈ Finset.range j, (1 - PowerSeries.X ^ (E k))) * A 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [step j (by omega), ih (by omega), Finset.prod_range_succ]; ring
  have hnumPS : (h : PowerSeries ℤ) = (1 - PowerSeries.X) ^ d * A 0 := by
    ext q
    rw [Polynomial.coeff_coe, hnum q, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i ((1 - PowerSeries.X : PowerSeries ℤ) ^ d) *
          PowerSeries.coeff j (A 0))]
    simp only [coeff_omx_pow, A, PowerSeries.coeff_mk]
    have hsub : Finset.Icc 0 (min d q) ⊆ Finset.range (q + 1) := by
      intro x hx; simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega
    refine Eq.trans ?_ (Finset.sum_subset hsub ?_)
    · apply Finset.sum_congr rfl
      intro x hx
      simp only [Finset.mem_Icc] at hx
      rw [if_pos (by omega)]
    · intro x hx hx'
      simp only [Finset.mem_Icc, Finset.mem_range] at hx hx'
      rw [if_neg (by omega)]; ring
  let ψ := Polynomial.coeToPowerSeries.ringHom (R := ℤ)
  have hgeom : ∀ e, (1 - PowerSeries.X ^ e : PowerSeries ℤ) =
      (1 - PowerSeries.X) * ψ (∑ i ∈ Finset.range e, (Polynomial.X : Polynomial ℤ) ^ i) := by
    intro e
    have := geom_sum_mul (PowerSeries.X : PowerSeries ℤ) e
    have h2 : ψ (∑ i ∈ Finset.range e, (Polynomial.X : Polynomial ℤ) ^ i) =
        ∑ i ∈ Finset.range e, (PowerSeries.X : PowerSeries ℤ) ^ i := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_pow]
      congr 1
      exact Polynomial.coe_X
    rw [h2]
    linear_combination this
  have hne : ((1 - PowerSeries.X : PowerSeries ℤ)) ^ d ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have := congrArg (PowerSeries.constantCoeff) h0
    simp at this
  have key : A d = ψ ((∏ k ∈ Finset.range d,
      ∑ i ∈ Finset.range (E k), (Polynomial.X : Polynomial ℤ) ^ i) * h) := by
    apply mul_left_cancel₀ hne
    rw [hAd d le_rfl, map_mul, map_prod]
    simp_rw [hgeom]
    have hh : ψ h = (h : PowerSeries ℤ) := rfl
    rw [hh]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hnumPS]
    ring
  intro q
  have := congrArg (PowerSeries.coeff q) key
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe] at this
  simpa [A] using this

instance fdGp (J : Ideal (PolynomialRing K n)) (q : ℕ) :
    FiniteDimensional K (gradedPiece J q) := by
  unfold gradedPiece; infer_instance

theorem sol_aux : type_of% @OMA.S_mo_498219.main := by
  intro K _ n d I h f hI hIh hR hnum hsym hlev
  obtain ⟨s, hs1, hs2, hs3⟩ := hlev
  rw [hs3]
  obtain ⟨hdeg, hreg, -⟩ := hR
  choose E0 hE0pos hE0 using hdeg
  let E : ℕ → ℕ := fun k => if hk : k < d then E0 ⟨k, hk⟩ else 1
  let a : ℕ → ℕ → ℤ := fun j q => finrank K (gradedPiece (prefixIdeal I f j) q)
  have hstep : ∀ k < d, ∀ q, a (k + 1) q = a k q - (if E k ≤ q then a k (q - E k) else 0) := by
    intro k hk q
    have hEk : E k = E0 ⟨k, hk⟩ := dif_pos hk
    simp only [a]
    rw [prefix_succ I f k hk, hEk]
    have hJ := prefix_homog I hIh f (fun i => ⟨E0 i, hE0pos i, hE0 i⟩) k hk.le
    split_ifs with hq
    · obtain ⟨p, rfl⟩ : ∃ p, q = p + E0 ⟨k, hk⟩ := ⟨q - E0 ⟨k, hk⟩, by omega⟩
      rw [gp_step _ hJ _ _ (hE0 _) (hreg ⟨k, hk⟩) p, Nat.add_sub_cancel]
    · rw [gp_step_lt _ hJ _ _ (hE0 _) q (by omega), sub_zero]
  have hE : ∀ k < d, 0 < E k := fun k hk => by simp only [E, dif_pos hk]; exact hE0pos _
  have hp0 : ∀ q, (finrank K (gradedPiece (prefixIdeal I f 0) q) : ℤ) =
      finrank K (gradedPiece I q) := by
    intro q; rw [prefix_zero]
  have hnum' : ∀ q, h.coeff q = ∑ j ∈ Finset.Icc 0 (min d q),
      (-1 : ℤ) ^ j * (d.choose j : ℤ) * a 0 (q - j) := by
    intro q; simp only [a, hp0]; exact hnum q
  have core := series_core d a E hE hstep h hnum'
  have hmon : (∏ k ∈ Finset.range d,
      ∑ i ∈ Finset.range (E k), (Polynomial.X : Polynomial ℤ) ^ i).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun k hk =>
      Polynomial.monic_geom_sum_X (hE k (Finset.mem_range.mp hk)).ne')
  set P := (∏ k ∈ Finset.range d,
      ∑ i ∈ Finset.range (E k), (Polynomial.X : Polynomial ℤ) ^ i) * h with hP
  have hsne : a d s ≠ 0 := by
    simp only [a]
    intro h0
    apply hs1
    exact Submodule.finrank_eq_zero.mp (by exact_mod_cast h0)
  have hzero : ∀ j, s < j → a d j = 0 := by
    intro j hj; simp only [a]; rw [hs2 j hj, finrank_bot]; rfl
  have hdegP : P.natDegree = s := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [← core j]; exact hzero j (by exact_mod_cast hj)
    · rw [← core s]; exact hsne
  have hlc : P.leadingCoeff = h.leadingCoeff := Polynomial.leadingCoeff_monic_mul hmon
  have h0 : h.coeff 0 = 1 := by
    rw [hnum' 0]
    simp only [a, hp0]
    simp [dim_zero I hI]
  have hlch : h.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hsym h.natDegree le_rfl, Nat.sub_self, h0]
  have : a d s = 1 := by
    rw [core s, ← hdegP]
    exact hlc.trans hlch
  simp only [a] at this
  exact_mod_cast this

end P498219

theorem OMA.solution : type_of% @OMA.S_mo_498219.main := P498219.sol_aux
