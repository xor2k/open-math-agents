import OMAStatements.S_mo_105489

open OMA.S_mo_105489
open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_105489.main := by
  intro w h f g hw hwi ha
  have hp : ∀ z ∈ w.source,
      (deriv w.symm (w z)) ^ (h : ℂ) = (deriv w z) ^ (-(h : ℂ)) := by
    intro z hz
    have hc : HasDerivAt (fun x : ℂ => w.symm (w x))
        (deriv w.symm (w z) * deriv w z) z :=
      (hwi (w z) (w.map_source hz)).hasDerivAt.comp z (hw z hz).hasDerivAt
    have he : (fun x : ℂ => x) =ᶠ[𝓝 z] (fun x : ℂ => w.symm (w x)) := by
      filter_upwards [w.open_source.mem_nhds hz] with x hx
      exact (w.left_inv hx).symm
    have hm : deriv w.symm (w z) * deriv w z = 1 :=
      (hc.congr_of_eventuallyEq he).unique (hasDerivAt_id z)
    have hd : deriv w z ≠ 0 := by
      intro hz0
      rw [hz0, mul_zero] at hm
      exact zero_ne_one hm
    have hi : deriv w.symm (w z) = (deriv w z)⁻¹ := by
      calc
        deriv w.symm (w z) = (deriv w.symm (w z) * deriv w z) * (deriv w z)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hd, mul_one]
        _ = (deriv w z)⁻¹ := by rw [hm, one_mul]
    rw [hi, Complex.cpow_def_of_ne_zero (inv_ne_zero hd), Complex.cpow_def_of_ne_zero hd,
      Complex.log_inv (deriv w z) (ha z hz)]
    simp [neg_mul, mul_neg]
  constructor
  · intro hg u hu
    have hz := w.map_target hu
    have hh := hg (w.symm u) hz
    have hpu := hp (w.symm u) hz
    rw [w.right_inv hu] at hh hpu
    rw [hpu]
    exact hh
  · intro hg z hz
    rw [← hp z hz]
    simpa only [w.left_inv hz] using hg (w z) (w.map_source hz)
