import OMAStatements.S_mo_433784

/-!
Source: https://mathoverflow.net/questions/433784
Credit: @Kay0k1

For the reduced Weyl energy of a product of constant curvature surfaces, stationarity under relative scaling forces equal absolute curvatures. The energy formula and necessity of stationarity for Bach flatness are geometric inputs. No obstruction for arbitrary metrics.
-/

open OMA.S_mo_433784

theorem OMA.solution : type_of% @OMA.S_mo_433784.main := by
  intro a b t ht
  have h := ((((hasDerivAt_const t (a^2)).div (hasDerivAt_id' t) ht.ne').add_const
    (2*a*b)).add ((hasDerivAt_id' t).const_mul (b^2))).deriv
  change deriv (fun u : ℝ => a^2 / u + 2*a*b + b^2*u) t = (0*t-a^2*1)/t^2+b^2*1 at h
  rw [h, ← sq_eq_sq_iff_eq_or_eq_neg, div_pow]
  simp only [zero_mul, zero_sub, mul_one, neg_div]
  constructor <;> intro he <;> linarith
