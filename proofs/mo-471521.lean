import OMAStatements.S_mo_471521

namespace HypergeometricCongruence

open OMA.S_mo_471521
open scoped BigOperators

/-- The first `width` coefficients of a product, obtained by Cauchy convolution. -/
private def convolve (width : ℕ) (u v : List ℚ) : List ℚ :=
  List.ofFn fun n : Fin width =>
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n.val, u.getD ij.1 0 * v.getD ij.2 0

private theorem getD_ofFn {width n : ℕ} (f : Fin width → ℚ) (hn : n < width) :
    (List.ofFn f).getD n 0 = f ⟨n, hn⟩ := by
  rw [← List.getElem_eq_getD (h := by simpa using hn)]
  simp

private theorem coeff_convolve {width n : ℕ} {u v : List ℚ} {f g : PowerSeries ℚ}
    (hu : ∀ i < width, u.getD i 0 = PowerSeries.coeff i f)
    (hv : ∀ i < width, v.getD i 0 = PowerSeries.coeff i g) (hn : n < width) :
    (convolve width u v).getD n 0 = PowerSeries.coeff n (f * g) := by
  rw [convolve, getD_ofFn _ hn, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [hu ij.1 (by omega), hv ij.2 (by omega)]

/-- Four squarings and one product give the twenty-fourth power. -/
private def power24 (width : ℕ) (a : List ℚ) : List ℚ :=
  let a2 := convolve width a a
  let a4 := convolve width a2 a2
  let a8 := convolve width a4 a4
  let a16 := convolve width a8 a8
  convolve width a16 a8

private theorem coeff_power24 {width n : ℕ} {a : List ℚ} {f : PowerSeries ℚ}
    (ha : ∀ i < width, a.getD i 0 = PowerSeries.coeff i f) (hn : n < width) :
    (power24 width a).getD n 0 = PowerSeries.coeff n (f ^ 24) := by
  have h2 : ∀ i < width, (convolve width a a).getD i 0 = PowerSeries.coeff i (f ^ 2) :=
    fun _ hi => (coeff_convolve ha ha hi).trans (congrArg _ (pow_two f).symm)
  have h4 := fun (i : ℕ) (hi : i < width) => coeff_convolve h2 h2 hi
  have h8 := fun (i : ℕ) (hi : i < width) => coeff_convolve h4 h4 hi
  have h16 := fun (i : ℕ) (hi : i < width) => coeff_convolve h8 h8 hi
  simpa only [power24, ← pow_add] using (coeff_convolve h16 h8 hn)

private def truncF (width : ℕ) (a b : ℚ) : List ℚ :=
  List.ofFn fun i : Fin width => hypCoeff a b i.val

private theorem coeff_truncF (width : ℕ) (a b : ℚ) (i : ℕ) (hi : i < width) :
    (truncF width a b).getD i 0 = PowerSeries.coeff i (F a b) := by
  rw [truncF, getD_ofFn _ hi, F, PowerSeries.coeff_mk]

private def coefficientDifference (p : ℕ) : ℚ :=
  (power24 p (truncF p (1 / 12) (5 / 12))).getD (p - 1) 0 -
    (power24 p (truncF p (1 / 12) (7 / 12))).getD (p - 1) 0

private theorem coeff_difference (p : ℕ) (hp : 0 < p) :
    coefficientDifference p =
      PowerSeries.coeff (p - 1) (F (1 / 12) (5 / 12) ^ 24 - F (1 / 12) (7 / 12) ^ 24) := by
  have hn : p - 1 < p := by omega
  rw [coefficientDifference, coeff_power24 (coeff_truncF _ _ _) hn,
    coeff_power24 (coeff_truncF _ _ _) hn, map_sub]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem finite_congruence (p : ℕ) (hp : p.Prime) (hlow : 5 ≤ p) (hhigh : p < 50) :
    (p : ℤ) ∣ (coefficientDifference p).num := by
  interval_cases p <;> norm_num at hp
  all_goals decide +kernel

end HypergeometricCongruence

theorem OMA.solution : type_of% @OMA.S_mo_471521.main := by
  intro p hp hlow hhigh
  rw [← HypergeometricCongruence.coeff_difference p (by omega)]
  exact HypergeometricCongruence.finite_congruence p hp hlow hhigh
