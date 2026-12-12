import OMAStatements.S_mo_288876
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum

namespace OMA.S_mo_288876_Helper

open OMA.S_mo_288876

private lemma mk_eq_mk_iff {R : Type*} [CommRing R] {n : ℕ} {p q : Polynomial R} :
    Ideal.Quotient.mk (truncIdeal R n) p = Ideal.Quotient.mk (truncIdeal R n) q ↔
      ∀ d < n + 1, p.coeff d = q.coeff d := by
  rw [Ideal.Quotient.eq, truncIdeal, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  simp only [Polynomial.coeff_sub, sub_eq_zero]

private lemma powerSeriesTrunc_eq_mk_iff {R : Type*} [CommRing R] {n : ℕ}
    {f : PowerSeries R} {p : Polynomial R} :
    powerSeriesTrunc R n f = Ideal.Quotient.mk (truncIdeal R n) p ↔
      ∀ d < n + 1, PowerSeries.coeff d f = p.coeff d := by
  rw [powerSeriesTrunc, mk_eq_mk_iff]
  refine forall₂_congr fun d hd => ?_
  rw [PowerSeries.coeff_trunc, if_pos hd]

private lemma powerSeriesTrunc_eq_iff {R : Type*} [CommRing R] {n : ℕ}
    {f g : PowerSeries R} :
    powerSeriesTrunc R n f = powerSeriesTrunc R n g ↔
      ∀ d < n + 1, PowerSeries.coeff d f = PowerSeries.coeff d g := by
  change powerSeriesTrunc R n f =
    Ideal.Quotient.mk (truncIdeal R n) (PowerSeries.trunc (n + 1) g) ↔ _
  rw [powerSeriesTrunc_eq_mk_iff]
  refine forall₂_congr fun d hd => ?_
  rw [PowerSeries.coeff_trunc, if_pos hd]

private lemma coeff_of_polynomial {R : Type*} [CommRing R] (p : Polynomial R) (d : ℕ) :
    PowerSeries.coeff d (Polynomial.coeToPowerSeries.ringHom p) = p.coeff d := by
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]

private lemma part1 (R : Type) [CommRing R] (n : ℕ) :
    Function.Surjective (truncMap R n) ∧
    Function.Surjective (powerSeriesTrunc R n) ∧
    powerSeriesTrunc R n 1 = 1 ∧
    (∀ f g : PowerSeries R,
      powerSeriesTrunc R n (f + g) = powerSeriesTrunc R n f + powerSeriesTrunc R n g) ∧
    (∀ f g : PowerSeries R,
      powerSeriesTrunc R n (f * g) = powerSeriesTrunc R n f * powerSeriesTrunc R n g) ∧
    (∀ f : PowerSeries R,
      truncMap R n (powerSeriesTrunc R (n + 1) f) = powerSeriesTrunc R n f) := by
  refine ⟨Ideal.Quotient.factor_surjective _, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨Polynomial.coeToPowerSeries.ringHom p, powerSeriesTrunc_eq_mk_iff.mpr ?_⟩
    exact fun d _ => coeff_of_polynomial p d
  · change powerSeriesTrunc R n 1 = Ideal.Quotient.mk (truncIdeal R n) 1
    rw [powerSeriesTrunc_eq_mk_iff]
    intro d _
    simp [PowerSeries.coeff_one, Polynomial.coeff_one]
  · intro f g
    rw [powerSeriesTrunc, powerSeriesTrunc, powerSeriesTrunc, ← map_add, mk_eq_mk_iff]
    intro d hd
    simp [PowerSeries.coeff_trunc, hd, map_add]
  · intro f g
    rw [powerSeriesTrunc, powerSeriesTrunc, powerSeriesTrunc, ← map_mul, mk_eq_mk_iff]
    intro d hd
    rw [PowerSeries.coeff_trunc, if_pos hd]
    simpa only [← Polynomial.coe_mul, Polynomial.coeff_coe] using
      PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g hd
  · intro f
    change truncMap R n (Ideal.Quotient.mk (truncIdeal R (n + 1)) (PowerSeries.trunc (n + 2) f)) =
      powerSeriesTrunc R n f
    rw [truncMap, Ideal.Quotient.factor_mk, eq_comm, powerSeriesTrunc_eq_mk_iff]
    intro d hd
    rw [PowerSeries.coeff_trunc, if_pos (Nat.lt_succ_of_lt hd)]

private lemma part2 (R : Type) [CommRing R] (c : ∀ n : ℕ, K0Proj R n)
    (hc : ∀ n : ℕ, truncMap R n (c (n + 1)) = c n) :
    ∃! f : PowerSeries R, ∀ n : ℕ, powerSeriesTrunc R n f = c n := by
  let p : ℕ → Polynomial R := fun n => Classical.choose (Ideal.Quotient.mk_surjective (c n))
  have hp (n : ℕ) : Ideal.Quotient.mk (truncIdeal R n) (p n) = c n :=
    Classical.choose_spec (Ideal.Quotient.mk_surjective (c n))
  have hstep (k : ℕ) : ∀ d < k + 1, (p (k + 1)).coeff d = (p k).coeff d := by
    rw [← mk_eq_mk_iff, hp k]
    have hk : truncMap R k (Ideal.Quotient.mk (truncIdeal R (k + 1)) (p (k + 1))) = c k := by
      rw [hp (k + 1), hc k]
    simpa [truncMap, Ideal.Quotient.factor_mk] using hk
  have hcompat (m n : ℕ) (hmn : m ≤ n) (d : ℕ) (hd : d < m + 1) :
      (p n).coeff d = (p m).coeff d := by
    induction n with
    | zero =>
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
      rfl
    | succ n ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hmle : m ≤ n := Nat.lt_succ_iff.mp hlt
        rw [hstep n d (lt_of_lt_of_le hd (Nat.add_le_add_right hmle 1)), ih hmle]
  let f : PowerSeries R := PowerSeries.mk (fun k => (p k).coeff k)
  have hf (n : ℕ) : powerSeriesTrunc R n f = c n := by
    rw [← hp n, powerSeriesTrunc_eq_mk_iff]
    intro d hd
    rw [PowerSeries.coeff_mk]
    exact (hcompat d n (Nat.lt_succ_iff.mp hd) d (Nat.lt_succ_self d)).symm
  refine ⟨f, hf, ?_⟩
  intro g hg
  ext n
  exact powerSeriesTrunc_eq_iff.mp ((hg n).trans (hf n).symm) n (Nat.lt_succ_self n)

private lemma part3 (R : Type) [CommRing R] :
    ((1 - PowerSeries.X) * geomSeries R = 1) ∧
    ∀ n : ℕ,
      let t : K0Proj R n := Ideal.Quotient.mk (truncIdeal R n) Polynomial.X
      (1 - t) * (∑ k ∈ Finset.range (n + 1), t ^ k) = 1 ∧
      powerSeriesTrunc R n (geomSeries R) = ∑ k ∈ Finset.range (n + 1), t ^ k := by
  refine ⟨?_, ?_⟩
  · ext n
    cases n with
    | zero =>
      simp [geomSeries, PowerSeries.coeff_one, sub_mul]
    | succ n =>
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
        if_neg (Nat.succ_ne_zero n)]
      simp [geomSeries]
  · intro n
    dsimp only
    set t : K0Proj R n := Ideal.Quotient.mk (truncIdeal R n) Polynomial.X
    have ht : t ^ (n + 1) = 0 := by
      change (Ideal.Quotient.mk (truncIdeal R n) Polynomial.X) ^ (n + 1) = 0
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, truncIdeal]
      exact Ideal.subset_span rfl
    refine ⟨?_, ?_⟩
    · rw [mul_neg_geom_sum, ht, sub_zero]
    · have hsum : (∑ k ∈ Finset.range (n + 1), t ^ k) =
          Ideal.Quotient.mk (truncIdeal R n) (∑ k ∈ Finset.range (n + 1), Polynomial.X ^ k) := by
        simp [t, map_sum, map_pow]
      rw [hsum, powerSeriesTrunc_eq_mk_iff]
      intro d hd
      simp [geomSeries, Polynomial.coeff_X_pow, hd]

private lemma part4 (R : Type) [CommRing R] [Nontrivial R] :
    Function.Injective (Polynomial.coeToPowerSeries.ringHom (R := R)) ∧
    geomSeries R ∉ Set.range (Polynomial.coeToPowerSeries.ringHom (R := R)) := by
  refine ⟨?_, ?_⟩
  · intro p q hpq
    ext n
    simpa only [coeff_of_polynomial] using congr_arg (PowerSeries.coeff n) hpq
  · rintro ⟨p, hp⟩
    have h := congr_arg (PowerSeries.coeff (p.natDegree + 1)) hp
    rw [coeff_of_polynomial,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self p.natDegree)] at h
    simp [geomSeries] at h

end OMA.S_mo_288876_Helper

theorem OMA.solution : type_of% @OMA.S_mo_288876.main :=
  ⟨OMA.S_mo_288876_Helper.part1,
   OMA.S_mo_288876_Helper.part2,
   OMA.S_mo_288876_Helper.part3,
   OMA.S_mo_288876_Helper.part4⟩
