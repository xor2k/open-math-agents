import OMAStatements.S_mo_217540

open OMA.S_mo_217540

namespace ChainLoc

variable {R : Type} [CommRing R]

lemma step (A : CommAlgCat.{0} R) (p q : PrimeSpectrum R) (hpq : p ≤ q)
    [IsLocalization q.asIdeal.primeCompl A] :
    IsLocalization p.asIdeal.primeCompl (localizeStep A p) := by
  have hd : Disjoint (q.asIdeal.primeCompl : Set R) (p.asIdeal : Set R) :=
    Set.disjoint_left.mpr fun _ hx hy => hx (show _ ∈ q.asIdeal from hpq hy)
  let P := p.asIdeal.map (algebraMap R A)
  haveI hP : P.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint q.asIdeal.primeCompl A p.asIdeal
      p.isPrime hd
  have he : P.comap (algebraMap R A) = p.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint q.asIdeal.primeCompl A p.isPrime hd
  have hD : stepDenominators A p = P.primeCompl := by
    change Submonoid.closure (P.primeCompl : Set A) = _
    exact Submonoid.closure_eq _
  let D := stepDenominators A p
  letI : Algebra R (Localization D) :=
    ((algebraMap A (Localization D)).comp (algebraMap R A)).toAlgebra
  haveI : @IsScalarTower R A (Localization D) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization.AtPrime (Localization D) P := by
    change IsLocalization P.primeCompl (Localization D)
    rw [← hD]
    infer_instance
  change IsLocalization p.asIdeal.primeCompl (Localization D)
  have h := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    q.asIdeal.primeCompl (Localization D) P
  simp only [he] at h
  exact h

lemma chain (p : PrimeSpectrum R) (qs : List (PrimeSpectrum R))
    (h : (p :: qs).Pairwise (· ≤ ·)) :
    IsLocalization p.asIdeal.primeCompl (iteratedLocalization p qs) := by
  induction qs generalizing p with
  | nil =>
    rw [iteratedLocalization]
    change IsLocalization p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
    infer_instance
  | cons q qs ih =>
    obtain ⟨hl, ht⟩ := List.pairwise_cons.mp h
    haveI := ih q ht
    rw [iteratedLocalization]
    exact step _ p q (hl q (by simp))

end ChainLoc

theorem OMA.solution : type_of% @OMA.S_mo_217540.main := by
  intro R _ p qs h
  haveI := ChainLoc.chain p qs h
  exact ⟨IsLocalization.algEquiv p.asIdeal.primeCompl _ _⟩
