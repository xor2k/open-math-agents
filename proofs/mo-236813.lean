import OMAStatements.S_mo_236813
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236813.main := by
  intro n ε hn hε
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hE_pos : (0 : ℝ) < (n : ℝ) * ε := mul_pos hn_pos hε
  have hf_deriv : ∀ E ∈ Set.Ioi (0 : ℝ),
      deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E) E =
        ((n : ℝ) - 1) * E⁻¹ - 1 := by
    intro E hE
    have hE_ne : E ≠ 0 := ne_of_gt hE
    have h1 : HasDerivAt (fun x : ℝ => ((n : ℝ) - 1) * Real.log x - x)
        (((n : ℝ) - 1) * E⁻¹ - 1) E := by
      exact ((Real.hasDerivAt_log hE_ne).const_mul ((n : ℝ) - 1)).sub (hasDerivAt_id E)
    exact h1.deriv
  have h_eqOn : Set.EqOn
      (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E))
      (fun E : ℝ => ((n : ℝ) - 1) * E⁻¹ - 1)
      (Set.Ioi (0 : ℝ)) := hf_deriv
  have h_nhds : Set.Ioi (0 : ℝ) ∈ nhds ((n : ℝ) * ε) :=
    isOpen_Ioi.mem_nhds hE_pos
  have h_deriv2_eq :
      deriv (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E)) ((n : ℝ) * ε) =
        deriv (fun E : ℝ => ((n : ℝ) - 1) * E⁻¹ - 1) ((n : ℝ) * ε) :=
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem h_nhds h_eqOn)
  have h_val :
      deriv (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E)) ((n : ℝ) * ε) =
        -((n : ℝ) - 1) / (((n : ℝ) * ε) ^ 2) := by
    have hE_ne : (n : ℝ) * ε ≠ 0 := ne_of_gt hE_pos
    have hsub := ((hasDerivAt_inv hE_ne).const_mul ((n : ℝ) - 1)).sub
      (hasDerivAt_const ((n : ℝ) * ε) (1 : ℝ))
    have hsub_deriv : deriv (fun E : ℝ => ((n : ℝ) - 1) * E⁻¹ - 1) ((n : ℝ) * ε) =
        ((n : ℝ) - 1) * (-(((n : ℝ) * ε) ^ 2)⁻¹) - 0 := hsub.deriv
    rw [h_deriv2_eq, hsub_deriv]
    ring
  refine ⟨h_val, ?_⟩
  rw [h_val]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hden_pos : (0 : ℝ) < ((n : ℝ) * ε) ^ 2 := sq_pos_of_pos hE_pos
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn1) hden_pos.le)]
  rw [neg_div, neg_neg]
  calc
    ((n : ℝ) - 1) / (((n : ℝ) * ε) ^ 2)
      ≤ (n : ℝ) / (((n : ℝ) * ε) ^ 2) := by
          gcongr
          linarith
    _ = 1 / ((n : ℝ) * ε ^ 2) := by
          have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
          field_simp
