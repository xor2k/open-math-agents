import OMAStatements.S_mo_167768
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_167768

theorem OMA.solution : type_of% @OMA.S_mo_167768.main := by
  intro n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · intro p hp hsum
    unfold renyi2 shannon
    refine ⟨neg_nonneg.mpr (Real.log_nonpos (Finset.sum_nonneg fun i _ =>
      sq_nonneg (p i)) ?_), ?_, neg_le_neg ?_⟩
    · calc
        ∑ i, p i ^ 2 ≤ ∑ i, p i := by
          apply Finset.sum_le_sum
          intro i hi
          have h : p i ≤ 1 := by
            rw [← hsum]
            exact Finset.single_le_sum (f := p) (fun j _ => (hp j).le) hi
          simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left h (hp i).le
        _ = 1 := hsum
    · have h : (n : ℝ)⁻¹ ≤ ∑ i, p i ^ 2 := by
        apply (inv_le_iff_one_le_mul₀ hn').mpr
        simpa [hsum] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p (fun _ => (1 : ℝ))
      rw [neg_le, ← Real.log_inv]
      exact Real.log_le_log (inv_pos.mpr hn') h
    · simpa only [smul_eq_mul, ← sq] using
        strictConcaveOn_log_Ioi.concaveOn.le_map_sum (p := p)
          (fun i _ => (hp i).le) hsum (fun i _ => hp i)
  · unfold renyi2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h : (n : ℝ) * (1 / (n : ℝ)) ^ 2 = (n : ℝ)⁻¹ := by
      field_simp
    rw [h, Real.log_inv, neg_neg]
