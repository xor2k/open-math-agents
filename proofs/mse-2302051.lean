import OMAStatements.S_mse_2302051

namespace OMA.P_mse_2302051

open OMA.S_mse_2302051

/-- A local ring is a point: one member of a covering family is sent to a unit. -/
lemma factors_of_local {R : Type} [CommRing R] [IsLocalRing R] {A : Type} [CommRing A] {n : ℕ} (f : Fin n → A)
    (hf : IsZariskiCover f) (φ : A →+* R) : FactorsThroughCover f φ := by
  have hex : ∃ i, IsUnit (φ (f i)) := by
    by_contra hne
    rw [not_exists] at hne
    have hle : Ideal.span (Set.range f) ≤ (IsLocalRing.maximalIdeal R).comap φ := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      show φ (f i) ∈ IsLocalRing.maximalIdeal R
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact hne i
    have hf' : Ideal.span (Set.range f) = ⊤ := hf
    rw [hf'] at hle
    have h1 : (1 : A) ∈ (IsLocalRing.maximalIdeal R).comap φ := hle Submodule.mem_top
    rw [Ideal.mem_comap, map_one, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1
    exact h1 isUnit_one
  obtain ⟨i, hi⟩ := hex
  have hu : ∀ y : Submonoid.powers (f i), IsUnit (φ y) := by
    rintro ⟨_, k, rfl⟩
    show IsUnit (φ (f i ^ k))
    rw [map_pow]
    exact hi.pow k
  unfold FactorsThroughCover
  exact ⟨i, IsLocalization.lift hu, IsLocalization.lift_comp hu⟩

/-- The generator of the unit ideal of Z: Z / (1) is the zero ring. -/
noncomputable def gOne : Fin 1 → MvPolynomial (Fin 0) ℤ := fun _ => 1

/-- No relations: Z[x]. -/
noncomputable def gNone : Fin 0 → MvPolynomial (Fin 1) ℤ := fun i => i.elim0

/-- The ring map Z[x] -> R with x |-> a. -/
noncomputable def evalAt {R : Type} [CommRing R] (a : R) : FpRing 1 0 gNone →+* R :=
  Ideal.Quotient.lift (Ideal.span (Set.range gNone)) (MvPolynomial.eval₂Hom (Int.castRingHom R) (fun _ => a)) (by
    intro x hx
    have he : Set.range gNone = ∅ := Set.range_eq_empty gNone
    rw [he, Ideal.span_empty] at hx
    rw [Ideal.mem_bot.1 hx, map_zero])

/-- The class of x in Z[x]. -/
noncomputable def xCl : FpRing 1 0 gNone := Ideal.Quotient.mk (Ideal.span (Set.range gNone)) (MvPolynomial.X 0)

lemma evalAt_x {R : Type} [CommRing R] (a : R) : evalAt a xCl = a := by
  unfold evalAt xCl
  rw [Ideal.Quotient.lift_mk]
  simp

lemma local_of_point {R : Type} [CommRing R]
    (h : ∀ (m k : ℕ) (g : Fin k → MvPolynomial (Fin m) ℤ) (n : ℕ) (f : Fin n → FpRing m k g),
      IsZariskiCover f → ∀ φ : FpRing m k g →+* R, FactorsThroughCover f φ) : IsLocalRing R := by
  have hnt : Nontrivial R := by
    by_contra hR
    rw [not_nontrivial_iff_subsingleton] at hR
    have hI : Ideal.span (Set.range gOne) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self (0 : Fin 1))) isUnit_one
    have hsub : Subsingleton (FpRing 0 1 gOne) := Ideal.Quotient.subsingleton_iff.2 hI
    have hcov : IsZariskiCover (fun i : Fin 0 => (Fin.elim0 i : FpRing 0 1 gOne)) := by
      show Ideal.span _ = ⊤
      rw [Ideal.eq_top_iff_one]
      have h10 : (1 : FpRing 0 1 gOne) = 0 := Subsingleton.elim _ _
      rw [h10]
      exact Ideal.zero_mem _
    have φ : FpRing 0 1 gOne →+* R :=
      Ideal.Quotient.lift (Ideal.span (Set.range gOne)) (MvPolynomial.eval₂Hom (Int.castRingHom R) (fun _ => 0))
        (fun _ _ => Subsingleton.elim _ _)
    obtain ⟨i, -⟩ := h 0 1 gOne 0 _ hcov φ
    exact i.elim0
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  have hcov : IsZariskiCover ![xCl, 1 - xCl] := by
    show Ideal.span _ = ⊤
    rw [Ideal.eq_top_iff_one]
    have h1 : xCl ∈ Ideal.span (Set.range ![xCl, 1 - xCl]) := Ideal.subset_span ⟨0, rfl⟩
    have h2 : (1 - xCl) ∈ Ideal.span (Set.range ![xCl, 1 - xCl]) := Ideal.subset_span ⟨1, rfl⟩
    have h3 := Ideal.add_mem _ h1 h2
    have e : xCl + (1 - xCl) = 1 := by ring
    rwa [e] at h3
  obtain ⟨i, ψ, hψ⟩ := h 1 0 gNone 2 _ hcov (evalAt a)
  have hu : IsUnit (evalAt a (![xCl, 1 - xCl] i)) := by
    rw [← hψ, RingHom.comp_apply]
    exact (IsLocalization.Away.algebraMap_isUnit _).map ψ
  have key : ∀ j : Fin 2, IsUnit (evalAt a (![xCl, 1 - xCl] j)) → IsUnit a ∨ IsUnit (1 - a) := by
    rw [Fin.forall_fin_two]
    constructor
    · intro h0
      left
      have h0' : IsUnit (evalAt a xCl) := h0
      rwa [evalAt_x] at h0'
    · intro h1
      right
      have h1' : IsUnit (evalAt a (1 - xCl)) := h1
      rwa [map_sub, map_one, evalAt_x] at h1'
  exact key i hu

/-- The prime of a local factorization is the preimage of the maximal ideal. -/
lemma comap_of_local {A R : Type} [CommRing A] [CommRing R] [IsLocalRing R] (φ : A →+* R) (p : PrimeSpectrum A)
    (ψ : Localization.AtPrime p.asIdeal →+* R) (hψ : IsLocalHom ψ)
    (hc : ψ.comp (algebraMap A (Localization.AtPrime p.asIdeal)) = φ) :
    p.asIdeal = (IsLocalRing.maximalIdeal R).comap φ := by
  subst hc
  ext a
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, RingHom.comp_apply]
  have key : IsUnit (ψ (algebraMap A (Localization.AtPrime p.asIdeal) a)) ↔ a ∈ p.asIdeal.primeCompl := by
    rw [← IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p.asIdeal) p.asIdeal a]
    exact ⟨fun hx => hψ.map_nonunit _ hx, fun hx => hx.map ψ⟩
  rw [key]
  constructor
  · intro ha hc
    exact hc ha
  · intro ha
    by_contra hc
    exact ha hc

lemma exists_factor {A R : Type} [CommRing A] [CommRing R] [IsLocalRing R] (φ : A →+* R) :
    ∃ (p : PrimeSpectrum A) (ψ : Localization.AtPrime p.asIdeal →+* R),
      IsLocalHom ψ ∧ ψ.comp (algebraMap A (Localization.AtPrime p.asIdeal)) = φ := by
  obtain ⟨p, hp⟩ : ∃ p : PrimeSpectrum A, p.asIdeal = (IsLocalRing.maximalIdeal R).comap φ :=
    ⟨⟨(IsLocalRing.maximalIdeal R).comap φ, inferInstance⟩, rfl⟩
  have hmem : ∀ a : A, a ∈ p.asIdeal.primeCompl ↔ IsUnit (φ a) := by
    intro a
    show a ∉ p.asIdeal ↔ IsUnit (φ a)
    rw [hp, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  have hu : ∀ y : p.asIdeal.primeCompl, IsUnit (φ y) := fun y => (hmem y).1 y.2
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Localization.AtPrime p.asIdeal →+* R,
      ∀ a : A, ψ (algebraMap A (Localization.AtPrime p.asIdeal) a) = φ a :=
    ⟨IsLocalization.lift hu, fun a => IsLocalization.lift_eq hu a⟩
  refine ⟨p, ψ, ⟨fun x hx => ?_⟩, RingHom.ext fun a => hψ a⟩
  obtain ⟨⟨a, s⟩, hax⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl x
  have hspec : x * algebraMap A (Localization.AtPrime p.asIdeal) s =
      algebraMap A (Localization.AtPrime p.asIdeal) a := by
    rw [← hax]
    exact IsLocalization.mk'_spec (Localization.AtPrime p.asIdeal) a s
  have h1 : IsUnit (φ a) := by
    have h2 := congrArg ψ hspec
    rw [map_mul, hψ, hψ] at h2
    rw [← h2]
    exact hx.mul (hu s)
  have h3 : IsUnit (algebraMap A (Localization.AtPrime p.asIdeal) a) :=
    IsLocalization.map_units (Localization.AtPrime p.asIdeal) (⟨a, (hmem a).2 h1⟩ : p.asIdeal.primeCompl)
  rw [← hspec] at h3
  exact isUnit_of_mul_isUnit_left h3

theorem solution : type_of% @OMA.S_mse_2302051.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _
    constructor
    · intro hR m k g n f hf φ
      exact factors_of_local f hf φ
    · intro h
      exact local_of_point h
  · intro R _ hR A _ n f hf φ
    exact factors_of_local f hf φ
  · intro A R _ _ _ φ
    obtain ⟨p, ψ, hloc, hcomp⟩ := exists_factor φ
    refine ⟨p, ⟨ψ, ⟨hloc, hcomp⟩, fun ψ' h' => ?_⟩, ?_⟩
    · exact IsLocalization.ringHom_ext p.asIdeal.primeCompl (h'.2.trans hcomp.symm)
    · rintro q ⟨ψ', ⟨hloc', hcomp'⟩, -⟩
      exact PrimeSpectrum.ext ((comap_of_local φ q ψ' hloc' hcomp').trans (comap_of_local φ p ψ hloc hcomp).symm)
  · intro A R _ _ _ φ p ψ hloc hcomp
    exact comap_of_local φ p ψ hloc hcomp

end OMA.P_mse_2302051

theorem OMA.solution : type_of% @OMA.S_mse_2302051.main := OMA.P_mse_2302051.solution
