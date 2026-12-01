import OMAStatements.S_mo_461362

open OMA.S_mo_461362

private theorem cubic_scale {K : Type*} [CommRing K] (c : Fin 10 → K) (s x y z : K) :
    cubic c (s * x) (s * y) (s * z) = s ^ 3 * cubic c x y z := by
  unfold cubic
  ring

theorem OMA.solution : type_of% @OMA.S_mo_461362.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ c u v w h
    rw [cubic_scale]
    change (h ^ 2) ^ 2 = h ^ 3 * h
    ring
  · intro K _ c u v t
    let h := cubic c u v 1
    change (t ^ 3 * h ^ 2) ^ 2 = cubic c (t ^ 2 * h * u) (t ^ 2 * h * v) (t ^ 2 * h)
    have hscale := cubic_scale c (t ^ 2 * h) u v 1
    rw [mul_one] at hscale
    rw [hscale]
    change (t ^ 3 * h ^ 2) ^ 2 = (t ^ 2 * h) ^ 3 * h
    ring
  · intro K _ c x y z w hz hw hwc
    let h := cubic c (x / z) (y / z) 1
    have hscale := cubic_scale c z (x / z) (y / z) 1
    rw [mul_comm z (x / z), div_mul_cancel₀ _ hz, mul_comm z (y / z),
      div_mul_cancel₀ _ hz, mul_one, ← hwc] at hscale
    have hnorm : h = w ^ 2 / z ^ 3 := (eq_div_iff (pow_ne_zero 3 hz)).2 (by
      rw [mul_comm]
      exact hscale.symm)
    have hlast : (z ^ 2 / w) ^ 2 * h = z := by
      rw [hnorm]
      field_simp [hz, hw]
    have hroot : (z ^ 2 / w) ^ 3 * h ^ 2 = w := by
      rw [hnorm]
      field_simp [hz, hw]
    change ((z ^ 2 / w) ^ 2 * h * (x / z), (z ^ 2 / w) ^ 2 * h * (y / z),
      (z ^ 2 / w) ^ 2 * h, (z ^ 2 / w) ^ 3 * h ^ 2) = (x, y, z, w)
    rw [hlast, hroot, mul_comm z (x / z), div_mul_cancel₀ _ hz, mul_comm z (y / z),
      div_mul_cancel₀ _ hz]
  · intro K _ c u v t ht hc
    let h := cubic c u v 1
    have hs : t ^ 2 * h ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht) hc
    change (t ^ 2 * h * u / (t ^ 2 * h), t ^ 2 * h * v / (t ^ 2 * h),
      (t ^ 2 * h) ^ 2 / (t ^ 3 * h ^ 2)) = (u, v, t)
    rw [mul_div_cancel_left₀ u hs, mul_div_cancel_left₀ v hs]
    refine congrArg (fun s => (u, v, s)) ?_
    field_simp [ht, show h ≠ 0 from hc]
