import OMAStatements.S_mo_219827
import Mathlib

open OMA.S_mo_219827
open scoped Matrix BigOperators

namespace Mo219827

noncomputable def b (q : Fin 2 → ℝ) : ℝ := (Real.cos (q 1)) ^ 2

noncomputable def g (q : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + b q ^ 2, -b q; -b q, 1]

noncomputable def gi (q : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, b q; b q, 1 + b q ^ 2]

def a (_ : Fin 2 → ℝ) : Fin 2 → ℝ := ![1, 0]

lemma periodic_b (q : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
    b (fun i => q i + (k i : ℝ) * (2 * Real.pi)) = b q := by
  simp [b, Real.cos_add_int_mul_two_pi]

lemma metric : IsRiemannianMetricT2 g gi := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q k
    simp only [g, periodic_b]
  · intro q k
    simp only [gi, periodic_b]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [g, b] <;> fun_prop
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [gi, b] <;> fun_prop
  · intro q i j
    fin_cases i <;> fin_cases j <;> simp [g, gi]
  · intro q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g, gi, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro q v hv
    simp [g, Fin.sum_univ_two]
    have hn : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h
      apply hv
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    have he :
        (1 + b q ^ 2) * v 0 * v 0 + -b q * v 0 * v 1 +
            (-b q * v 1 * v 0 + 1 * v 1 * v 1) =
          v 0 ^ 2 + (b q * v 0 - v 1) ^ 2 := by ring
    rcases hn with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (b q * v 0 - v 1)]
    · by_cases h0 : v 0 = 0
      · simp [h0]
        exact h
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (b q * v 0 - v 1)]

lemma graph : IsGraphLagrangianTorusInUnitCotangent gi a := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q k
    rfl
  · intro i
    fin_cases i <;> simp [a] <;> fun_prop
  · intro q
    simp [partialDeriv, a]
  · intro q
    simp [Fin.sum_univ_two, gi, a]

noncomputable def orbit (y : ℝ → ℝ) (t : ℝ) : Fin 2 → ℝ := ![t, y t]

lemma orbit_ok (y : ℝ → ℝ)
    (hy : ∀ t : ℝ, HasDerivAt y ((Real.cos (y t)) ^ 2) t) :
    IsGeodesicFlowOrbitOnGraph gi a (orbit y) (fun t => a (orbit y t)) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro t i
    fin_cases i
    · simpa [Fin.sum_univ_two, gi, a, orbit] using (show HasDerivAt (fun s : ℝ => s) 1 t from hasDerivAt_id t)
    · simpa [Fin.sum_univ_two, gi, a, orbit, b] using hy t
  · intro t i
    simp [Fin.sum_univ_two, a, gi, partialDeriv]
    exact hasDerivAt_const t _

lemma arctan_flow (t : ℝ) :
    HasDerivAt Real.arctan ((Real.cos (Real.arctan t)) ^ 2) t := by
  convert Real.hasDerivAt_arctan t using 1
  rw [Real.cos_arctan, div_pow, Real.sq_sqrt (by positivity), one_pow]

end Mo219827

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219827.main) := by
  open Mo219827 in
  intro h
  have hpi : 0 < Real.pi := Real.pi_pos
  have hperiod : 0 < 2 * Real.pi := by positivity
  have hconst : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => Real.pi / 2)
      ((Real.cos (Real.pi / 2)) ^ 2) t := by
    intro t
    simpa using hasDerivAt_const t (Real.pi / 2)
  have hc : IsPeriodicOnT2 (orbit (fun _ => Real.pi / 2)) (2 * Real.pi) := by
    refine ⟨![1, 0], ?_⟩
    intro t i
    fin_cases i <;> simp [orbit]
  obtain ⟨k, hk⟩ := h g gi a (2 * Real.pi) metric graph hperiod
    ⟨_, _, orbit_ok _ hconst, hc⟩ _ _ (orbit_ok _ arctan_flow)
  have he : Real.arctan (2 * Real.pi) = (k 1 : ℝ) * (2 * Real.pi) := by
    simpa [orbit] using hk 0 1
  have hlo : 0 < Real.arctan (2 * Real.pi) := Real.arctan_pos.mpr hperiod
  have hup : Real.arctan (2 * Real.pi) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hkpos : 0 < (k 1 : ℝ) := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hperiod.le]
  have hkint : 0 < k 1 := by exact_mod_cast hkpos
  have hkone : (1 : ℝ) ≤ (k 1 : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ k 1 by omega)
  nlinarith [mul_nonneg (sub_nonneg.mpr hkone) hperiod.le]
