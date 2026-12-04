import OMAStatements.S_mo_242958

open OMA.S_mo_242958
open Polynomial

lemma closed_second_mo242958 (a : Source) (h : d a = 0) : a.2 = 0 := by
  have ha : a.2 * (X : ℚ[X]) ^ 2 = 0 := congrArg Prod.fst h
  exact (mul_eq_zero.mp ha).resolve_right (pow_ne_zero _ X_ne_zero)

theorem OMA.solution : type_of% @OMA.S_mo_242958.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    simp [f, closed_second_mo242958 a ha]
  · rintro ⟨x, y, hx, hy, hdx, hdy, hx0, hx1, hy0, hy1⟩
    obtain ⟨hs, ht, hz, htz⟩ := hx
    have hder : y.z.derivative = 0 := by
      have hh := congrArg Path.dtz hdy
      simpa [diff, prod, hs (by decide), ht (by decide), hz (by decide)] using hh
    have hc : y.z = C (y.z.coeff 0) := eq_C_of_derivative_eq_zero hder
    have h0 : y.z.eval 0 = 0 := congrArg Prod.snd hy0
    have h1 : y.z.eval 1 = 1 := congrArg Prod.snd hy1
    rw [hc, eval_C] at h0 h1
    exact zero_ne_one (h0.symm.trans h1)
  · rintro ⟨p, q⟩ ha
    have hq : q = 0 := closed_second_mo242958 (p, q) ha
    subst q
    refine ⟨p.coeff 0, p.coeff 1, (0, p.divX.divX), ?_⟩
    apply Prod.ext
    · change p = C (p.coeff 0) + C (p.coeff 1) * X + p.divX.divX * X ^ 2
      have h₁ : p.divX.divX * X + C (p.coeff 1) = p.divX := by
        simpa [coeff_divX] using divX_mul_X_add p.divX
      calc
        p = p.divX * X + C (p.coeff 0) := (divX_mul_X_add p).symm
        _ = (p.divX.divX * X + C (p.coeff 1)) * X + C (p.coeff 0) :=
          congrArg (fun r : ℚ[X] => r * X + C (p.coeff 0)) h₁.symm
        _ = _ := by ring
    · change (0 : ℚ[X]) = 0 + 0
      simp
