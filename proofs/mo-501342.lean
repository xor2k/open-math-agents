import OMAStatements.S_mo_501342
import Mathlib

open OMA.S_mo_501342

theorem OMA.solution : type_of% @OMA.S_mo_501342.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · funext i; fin_cases i <;> simp [p2Ray]
  · simp [det2, p2Ray]
  · simp [det2, p2Ray]
  · simp [det2, p2Ray]
  · intro k _ t x y hx hy
    unfold dWdx dWdy
    have hx2y : x ^ 2 * y ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx) hy
    have hxy2 : x * y ^ 2 ≠ 0 := mul_ne_zero hx (pow_ne_zero 2 hy)
    constructor
    · rintro ⟨h1, h2⟩
      have heq1 : x ^ 2 * y = t := by
        have h := sub_eq_zero.mp h1
        rw [eq_div_iff hx2y, one_mul] at h
        exact h
      have heq2 : x * y ^ 2 = t := by
        have h := sub_eq_zero.mp h2
        rw [eq_div_iff hxy2, one_mul] at h
        exact h
      have hxy_eq : x = y := by
        have hsub : x * y * (x - y) = 0 := by linear_combination heq1 - heq2
        have hxy_ne : x * y ≠ 0 := mul_ne_zero hx hy
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hxy_ne)
      refine ⟨hxy_eq, ?_⟩
      rw [← hxy_eq] at heq1
      linear_combination heq1
    · rintro ⟨rfl, ht⟩
      have hx3 : x ^ 2 * x = t := by linear_combination ht
      have hx3' : x * x ^ 2 = t := by linear_combination ht
      exact ⟨by rw [hx3, div_self (by rwa [← hx3] : t ≠ 0), sub_self],
        by rw [hx3', div_self (by rwa [← hx3'] : t ≠ 0), sub_self]⟩
  · intro k _ t s hs ht
    have hW : lgW t s s = 3 * s := by
      unfold lgW; rw [← ht]; field_simp [hs]; ring
    have hW3 : (lgW t s s) ^ 3 = 27 * t := by
      rw [hW, ← ht]; ring
    have hdet : (hessW t s s).det = 3 / s ^ 2 := by
      rw [Matrix.det_fin_two]
      change (2 * t / (s ^ 3 * s)) * (2 * t / (s * s ^ 3)) -
        (t / (s ^ 2 * s ^ 2)) * (t / (s ^ 2 * s ^ 2)) = 3 / s ^ 2
      rw [← ht]; field_simp [hs]; ring
    exact ⟨hW, hW3, hdet, fun h3 => by rw [hdet]; exact div_ne_zero h3 (pow_ne_zero 2 hs)⟩
  · intro k _ t c x y hx hy
    unfold lgW fiberHomog
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    constructor
    · intro h
      have := congrArg (fun z => z * (x * y)) h
      field_simp [hxy] at this
      linear_combination this
    · intro h
      field_simp [hxy]
      linear_combination h
  · intro k _ t c
    simp [fiberHomog]
