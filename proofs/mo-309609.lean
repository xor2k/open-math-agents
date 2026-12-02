import OMAStatements.S_mo_309609
import Mathlib

private noncomputable def sqrtCoeff {k : Type} [Field k] (w : ℕ → k) : ℕ → k
  | 0 => 1
  | n + 1 => (2 : k)⁻¹ * (w (n + 1) - ∑ i : Fin n, sqrtCoeff w (i.1 + 1) * sqrtCoeff w (n - i.1))

private lemma exists_sqrt_of_constantCoeff_eq_one {k : Type} [Field k] (h2 : (2 : k) ≠ 0)
    (w : PowerSeries k) (hw : PowerSeries.constantCoeff w = 1) :
    ∃ v : PowerSeries k, PowerSeries.constantCoeff v = 1 ∧ v ^ 2 = w := by
  let f := sqrtCoeff (fun n => PowerSeries.coeff n w)
  refine ⟨PowerSeries.mk f, ?_, ?_⟩
  · simp [PowerSeries.constantCoeff_mk, f, sqrtCoeff]
  · ext n
    rw [sq, PowerSeries.coeff_mul]
    cases n with
    | zero =>
      simp [f, sqrtCoeff, PowerSeries.coeff_zero_eq_constantCoeff, hw]
    | succ n =>
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (PowerSeries.mk f) * PowerSeries.coeff j (PowerSeries.mk f)) (n + 1)]
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [PowerSeries.coeff_mk, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Nat.sub_self]
      have hf0 : f 0 = 1 := by simp only [f]; rw [sqrtCoeff]
      have hfn : f (n + 1) = (2 : k)⁻¹ * (PowerSeries.coeff (n + 1) w - ∑ i ∈ Finset.range n, f (i + 1) * f (n - i)) := by
        simp only [f]
        rw [sqrtCoeff]
        congr 2
        exact Fin.sum_univ_eq_sum_range (fun x => f (x + 1) * f (n - x)) n
      rw [hf0, hfn]
      have h2' : (2 : k) ≠ 0 := h2
      field_simp
      ring

theorem OMA.solution : type_of% @OMA.S_mo_309609.main := by
  intro k _ h2 u hu
  set c := PowerSeries.constantCoeff u
  have hc : c ≠ 0 := hu
  let w := PowerSeries.C c⁻¹ * u
  have hw : PowerSeries.constantCoeff w = 1 := by
    simp [w, c, hc]
  obtain ⟨v, hv1, hv2⟩ := exists_sqrt_of_constantCoeff_eq_one h2 w hw
  refine ⟨v, hv1, ?_⟩
  rw [hv2]
  simp [w, c, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc]
