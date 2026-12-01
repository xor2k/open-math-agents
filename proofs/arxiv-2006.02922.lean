import OMAStatements.S_arxiv_2006_02922
import Mathlib.Algebra.CharP.Lemmas

namespace OMA.P_arxiv_2006_02922

open OMA.S_arxiv_2006_02922 Polynomial

private theorem orbit_fixed : orbit.comp shift = orbit := by
  simp only [orbit, sub_comp, X_pow_comp, mul_X_comp, C_comp, shift]
  rw [add_pow_char _ _ 3, map_pow C]
  ring

private theorem orbit_tail_degree : (C ((X : Coeff) ^ 2) * X).degree < ((3 : ℕ) : WithBot ℕ) :=
  (degree_C_mul_X_le _).trans_lt (by decide)

private theorem orbit_monic : orbit.Monic :=
  monic_X_pow_sub orbit_tail_degree

private theorem orbit_degree : orbit.degree = ((3 : ℕ) : WithBot ℕ) := by
  unfold orbit
  rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
  simpa only [degree_X_pow] using orbit_tail_degree

private theorem degree_comp_shift (p : Plane) : (p.comp shift).degree = p.degree := by
  have h : shift.degree = 1 := degree_X_add_C _
  rw [degree_comp (h ▸ (show (0 : WithBot ℕ) < 1 by decide)), h, mul_one]

private theorem fixed_small (p : Plane) (hp : p.comp shift = p) (hd : p.natDegree < 3) :
    p = C (p.coeff 0) := by
  have hexpand : p = C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X ^ 2 := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      mul_one] using p.as_sum_range_C_mul_X_pow' hd
  have hdiff :
      C (X : Coeff) * (C (p.coeff 1) + C (p.coeff 2) * C (X : Coeff) +
        (C (p.coeff 2) + C (p.coeff 2)) * X) = 0 := by
    rw [hexpand] at hp
    simp only [add_comp, mul_comp, C_comp, X_comp, X_pow_comp, shift] at hp
    linear_combination hp
  have hlinear := (mul_eq_zero.mp hdiff).resolve_left (C_ne_zero.mpr X_ne_zero)
  have hquad : p.coeff 2 = 0 := by
    have h := congrArg (fun r : Plane => r.coeff 1) hlinear
    simp only [coeff_add, ← C_mul, ← C_add, coeff_C_mul_X, coeff_C, coeff_zero,
      Nat.one_ne_zero, if_false, if_true, zero_add] at h
    have htwo : (2 : Coeff) ≠ 0 := by
      change (↑(2 : ℕ) : Coeff) ≠ 0
      exact (CharP.cast_eq_zero_iff Coeff 3 2).not.mpr (by decide)
    have hmul : (2 : Coeff) * p.coeff 2 = 0 := by simpa only [two_mul] using h
    exact (mul_eq_zero.mp hmul).resolve_left htwo
  have hlin : p.coeff 1 = 0 := by simpa [hquad] using hlinear
  simpa [hquad, hlin] using hexpand

private theorem fixed_is_comp (p : Plane) (hp : p.comp shift = p) :
    ∃ q : Plane, p = q.comp orbit := by
  suffices ∀ n : ℕ, ∀ f : Plane, f.natDegree = n → f.comp shift = f →
      ∃ q : Plane, f = q.comp orbit from this _ p rfl hp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hdeg hf
    by_cases hsmall : n < 3
    · exact ⟨C (f.coeff 0), (fixed_small f hf (hdeg.trans_lt hsmall)).trans C_comp.symm⟩
    let q := f /ₘ orbit
    let r := f %ₘ orbit
    have hsplit : r + orbit * q = f := modByMonic_add_div f orbit
    have hrdeg : r.degree < orbit.degree := degree_modByMonic_lt f orbit_monic
    -- The translated quotient and remainder satisfy the same division conditions.
    have hfixed : q = q.comp shift ∧ r = r.comp shift := by
      apply div_modByMonic_unique _ _ orbit_monic
      refine ⟨?_, (degree_comp_shift r).trans_lt hrdeg⟩
      simpa only [add_comp, mul_comp, orbit_fixed, hf] using
        congrArg (fun g : Plane => g.comp shift) hsplit
    have hqdeg : q.natDegree = n - 3 := by
      rw [natDegree_divByMonic f orbit_monic, hdeg, natDegree_eq_of_degree_eq_some orbit_degree]
    have hrsmall : r.natDegree < 3 := by
      rw [orbit_degree] at hrdeg
      by_cases hr : r = 0
      · simp [hr]
      · exact (natDegree_lt_iff_degree_lt hr).mpr hrdeg
    obtain ⟨s, hs⟩ := ih q.natDegree (by omega) q rfl hfixed.1.symm
    refine ⟨C (r.coeff 0) + X * s, ?_⟩
    rw [add_comp, mul_comp, C_comp, X_comp, ← hs,
      ← fixed_small r hfixed.2.symm hrsmall, hsplit]

private theorem fixed_iff (p : Plane) : p.comp shift = p ↔ ∃ q : Plane, p = q.comp orbit := by
  refine ⟨fixed_is_comp p, ?_⟩
  rintro ⟨q, rfl⟩
  rw [comp_assoc, orbit_fixed]

end OMA.P_arxiv_2006_02922

open OMA.S_arxiv_2006_02922 OMA.P_arxiv_2006_02922

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_02922.main := by
  refine ⟨fixed_iff, ?_⟩
  intro p
  constructor
  · intro hp
    obtain ⟨q, hq⟩ := (fixed_iff p.fst).mp (congrArg TrivSqZeroExt.fst hp)
    obtain ⟨r, hr⟩ := (fixed_iff p.snd).mp (congrArg TrivSqZeroExt.snd hp)
    exact ⟨q, r, TrivSqZeroExt.ext hq hr⟩
  · rintro ⟨q, r, rfl⟩
    apply TrivSqZeroExt.ext
    · exact (fixed_iff _).mpr ⟨q, rfl⟩
    · exact (fixed_iff _).mpr ⟨r, rfl⟩
