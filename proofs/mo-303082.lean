import OMAStatements.S_mo_303082

open MvPowerSeries OMA.S_mo_303082

namespace Disk

variable {R : Type*} [CommRing R] {n : ℕ}
variable {a : Fin n → R} (ha : ∀ i, IsNilpotent (a i))

include ha in
lemma valid : HasSubst (fun i => (X i + C (a i) : MvPowerSeries (Fin n) R)) :=
  hasSubst_of_constantCoeff_nilpotent (by simpa using ha)

noncomputable def shift (ha : ∀ i, IsNilpotent (a i)) :=
  substAlgHom (R := R) (valid ha)

lemma back (f : MvPowerSeries (Fin n) R) :
    shift (a := fun i => -a i) (fun i => (ha i).neg) (shift ha f) = f := by
  let hb : ∀ i, IsNilpotent (-a i) := fun i => (ha i).neg
  have e : (fun i => subst (fun j => (X j + C (-a j) : MvPowerSeries (Fin n) R))
      (X i + C (a i) : MvPowerSeries (Fin n) R)) = X := by
    funext i
    rw [subst_add (valid (a := fun i => -a i) hb), subst_X (valid (a := fun i => -a i) hb), subst_C]
    simp
  unfold shift
  rw [substAlgHom_apply, substAlgHom_apply, subst_comp_subst_apply (valid ha)
    (valid (a := fun i => -a i) hb), e, subst_self]
  rfl

lemma eqX (i : Fin n) : shift ha (X i - C (a i)) = X i := by
  unfold shift
  rw [substAlgHom_apply, subst_sub (valid ha), subst_X (valid ha), subst_C]
  simp

lemma reg (i : Fin n) : Function.Injective (fun f : MvPowerSeries (Fin n) R => X i * f) := by
  intro f g h
  ext d
  change monomial (Finsupp.single i 1) (1 : R) * f = monomial (Finsupp.single i 1) 1 * g at h
  have cancel (m : Fin n →₀ ℕ) (e : monomial m 1 * f = monomial m 1 * g) :
      coeff d f = coeff d g := by
    have t := congrArg (coeff (m + d)) e
    rw [coeff_add_monomial_mul, coeff_add_monomial_mul, one_mul, one_mul] at t
    exact t
  exact cancel _ h

lemma divX {f : MvPowerSeries (Fin 1) R} (h : constantCoeff f = 0) : X 0 ∣ f := by
  rw [X_dvd_iff]
  intro d hd
  have e : d = 0 := by
    apply Finsupp.ext
    intro i
    rw [Subsingleton.elim i 0]
    exact hd
  rw [e, coeff_zero_eq_constantCoeff, h]

lemma impossible [Nontrivial R] (i j : Fin n) (hne : j ≠ i)
    {f : MvPowerSeries (Fin n) R} (hf : constantCoeff f = 0)
    (hi : f ∣ X i) (hj : f ∣ X j) : False := by
  obtain ⟨g, hg⟩ := hi
  obtain ⟨k, hk⟩ := hj
  have e : X j * g = X i * k := by rw [hg, hk]; ring
  have eg := congrArg (fun p => constantCoeff (pderiv R j p)) e
  have h0 : constantCoeff g = 0 := by
    simpa [Derivation.leibniz, smul_eq_mul, pderiv_X_self, pderiv_X_of_ne hne.symm] using eg
  have h1 := congrArg (fun p => constantCoeff (pderiv R i p)) hg
  simpa [Derivation.leibniz, smul_eq_mul, pderiv_X_self, hf, h0] using h1

lemma mem (f : MvPowerSeries (Fin n) R) :
    f ∈ sectionIdeal a ha ↔ constantCoeff (shift ha f) = 0 := Iff.rfl

lemma oneDim (a : Fin 1 → R) (ha : ∀ i, IsNilpotent (a i)) :
    sectionIdeal a ha = Ideal.span {sectionEquation a} ∧
    Function.Injective (fun f => sectionEquation a * f) := by
  have he : shift ha (sectionEquation a) = X 0 := eqX ha 0
  constructor
  · ext f
    rw [mem, Ideal.mem_span_singleton]
    constructor
    · intro h
      obtain ⟨g, hg⟩ := divX h
      rw [← he] at hg
      let b := shift (a := fun i => -a i) (fun i => (ha i).neg)
      refine ⟨b g, ?_⟩
      have t := congrArg b hg
      rw [map_mul, show b (shift ha f) = f from back ha f,
        show b (shift ha (sectionEquation a)) = sectionEquation a from back ha _] at t
      exact t
    · rintro ⟨g, rfl⟩
      simp [he]
  · intro f g h
    change sectionEquation a * f = sectionEquation a * g at h
    have t := congrArg (shift ha) h
    rw [map_mul, map_mul, he] at t
    exact (Function.LeftInverse.injective (back ha)) (reg 0 t)

end Disk

open Disk

theorem OMA.solution : type_of% @OMA.S_mo_303082.main := by
  intro R inst
  refine ⟨oneDim, ?_, ?_⟩
  · intro ι s a ha
    classical
    induction s using Finset.induction_on with
    | empty => simp [Function.Injective]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, (oneDim _ (ha i)).1, ih.1,
        Ideal.span_singleton_mul_span_singleton]
      refine ⟨rfl, ?_⟩
      intro f g h
      simp only [mul_assoc] at h
      exact ih.2 ((oneDim _ (ha i)).2 h)
  · intro nt n hn a ha
    rintro ⟨f, hf⟩
    have h0 : constantCoeff (shift ha f) = 0 := by
      rw [← Disk.mem, hf]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hd (i : Fin n) : shift ha f ∣ X i := by
      have hm : X i - C (a i) ∈ sectionIdeal a ha := by
        rw [Disk.mem, eqX, constantCoeff_X]
      rw [hf, Ideal.mem_span_singleton] at hm
      exact (eqX ha i) ▸ map_dvd (shift ha) hm
    exact impossible ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) h0 (hd _) (hd _)
