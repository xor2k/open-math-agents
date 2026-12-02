import OMAStatements.S_mo_292725
import Mathlib

namespace OMA.S_mo_292725.Aux
open Polynomial

lemma rr {R : Type} [CommRing R] (p : R[X]) (h : p.coeff 0 ≠ 0) :
    p.reverse.reverse = p := by
  have hnt : p.natTrailingDegree = 0 := natTrailingDegree_eq_zero_of_constantCoeff_ne_zero h
  have hd : p.reverse.natDegree = p.natDegree := by
    rw [reverse_natDegree, hnt]; simpa using hu'.1
  unfold reverse at *
  rw [hd, reflect_reflect]

lemma rev_irred {R : Type} [CommRing R] [IsDomain R] (g : R[X]) (hg : Irreducible g)
    (h0 : g.coeff 0 ≠ 0) : Irreducible g.reverse := by
  have hg0 : g ≠ 0 := hg.ne_zero
  have hk0 : g.reverse.coeff 0 ≠ 0 := by
    rw [coeff_zero_reverse]; simpa using hg0
  refine irreducible_iff.mpr ⟨?_, ?_⟩
  · intro hu
    obtain ⟨u, hu'⟩ := Polynomial.isUnit_iff.mp hu
    apply hg.not_isUnit
    have : g = g.reverse.reverse := (rr g h0).symm
    rw [this, ← hu'.2]
    simpa using hu'.1
  · intro a b hab
    have ha0 : a.coeff 0 ≠ 0 := by
      intro h; apply hk0; rw [hab, mul_coeff_zero, h, zero_mul]
    have hb0 : b.coeff 0 ≠ 0 := by
      intro h; apply hk0; rw [hab, mul_coeff_zero, h, mul_zero]
    have : g = a.reverse * b.reverse := by
      rw [← reverse_mul_of_domain, ← hab, rr g h0]
    rcases hg.isUnit_or_isUnit this with h | h
    · left
      obtain ⟨u, hu'⟩ := Polynomial.isUnit_iff.mp h
      rw [← rr a ha0, ← hu'.2]; simpa using hu'.1
    · right
      obtain ⟨u, hu'⟩ := Polynomial.isUnit_iff.mp h
      rw [← rr b hb0, ← hu'.2]; simpa using hu'.1


lemma shift {S : Type} [CommRing S] (p : S[X]) (t : S) :
    Irreducible p ↔ Irreducible (p.comp (X + C t)) := by
  have := MulEquiv.irreducible_iff (algEquivAevalXAddC t).toMulEquiv (x := p)
  simpa [comp_eq_aeval] using this.symm

end OMA.S_mo_292725.Aux

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_292725.main := by
  intro R K _ _ _ _ _ _ f a hf hu
  set g : R[X] := f.comp (X + C a) with hgdef
  have hg : Irreducible g := (OMA.S_mo_292725.Aux.shift f a).mp hf
  have hg0 : g.coeff 0 = f.eval a := by
    rw [hgdef, coeff_zero_eq_eval_zero, eval_comp]; simp
  clear_value g
  have hc : IsUnit (g.coeff 0) := hg0 ▸ hu
  have hne : g.coeff 0 ≠ 0 := hc.ne_zero
  have hk : Irreducible g.reverse := OMA.S_mo_292725.Aux.rev_irred g hg hne
  have hlc : g.reverse.leadingCoeff = g.coeff 0 := by
    rw [reverse_leadingCoeff, trailingCoeff,
      natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hne]
  obtain ⟨u, hu'⟩ := hc
  have hmon : (C ((u⁻¹ : Rˣ) : R) * g.reverse).Monic := by
    rw [Monic, leadingCoeff_C_mul_of_isUnit (by simp), hlc, ← hu']; simp
  have hm : Irreducible (C ((u⁻¹ : Rˣ) : R) * g.reverse) :=
    (irreducible_isUnit_mul (isUnit_C.mpr (Units.isUnit _))).mpr hk
  have hmK := (hmon.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hm
  have hkK : Irreducible (g.reverse.map (algebraMap R K)) := by
    have : g.reverse.map (algebraMap R K) =
        C (algebraMap R K (u : R)) * (C ((u⁻¹ : Rˣ) : R) * g.reverse).map (algebraMap R K) := by
      rw [Polynomial.map_mul, map_C, ← mul_assoc, ← C_mul, ← map_mul]; simp
    rw [this]
    exact (irreducible_isUnit_mul (isUnit_C.mpr (Units.isUnit u |>.map _))).mpr hmK
  have hinj := IsFractionRing.injective R K
  have hk0 : (g.reverse.map (algebraMap R K)).coeff 0 ≠ 0 := by
    rw [coeff_map]
    intro h
    have := hinj (h.trans (map_zero _).symm)
    rw [coeff_zero_reverse] at this
    exact hg.ne_zero (by simpa using this)
  have hrev := OMA.S_mo_292725.Aux.rev_irred _ hkK hk0
  have heq : (g.reverse.map (algebraMap R K)).reverse = g.map (algebraMap R K) := by
    unfold reverse
    rw [natDegree_map_eq_of_injective hinj, reflect_map]
    have := OMA.S_mo_292725.Aux.rr g hne
    unfold reverse at this
    rw [this]
  rw [heq] at hrev
  have h2 := (OMA.S_mo_292725.Aux.shift (f.map (algebraMap R K)) (algebraMap R K a)).mpr
  have h3 : g.map (algebraMap R K) = (f.map (algebraMap R K)).comp (X + C (algebraMap R K a)) := by
    simp [hgdef, Polynomial.map_comp]
  rw [h3] at hrev
  exact (OMA.S_mo_292725.Aux.shift _ _).mpr hrev
