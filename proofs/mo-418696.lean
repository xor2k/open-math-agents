import OMAStatements.S_mo_418696
open OMA.S_mo_418696

lemma orthogonal_isometries_swap {R : Type*} [Ring R] [StarRing R]
    (a b : R) (ha : star a * a = 1) (hb : star b * b = 1)
    (hab : star a * b = 0) (hba : star b * a = 0) :
    ∃ Q : R, star Q = Q ∧ Q * Q = 1 ∧ a - Q * b = 0 := by
  let c := a - b
  have hc : star c * c = 1 + 1 := by
    dsimp [c]
    rw [star_sub, sub_mul, mul_sub, mul_sub, ha, hb, hab, hba]
    noncomm_ring
  have hcb : star c * b = -1 := by
    dsimp [c]
    rw [star_sub, sub_mul, hab, hb, zero_sub]
  refine ⟨1 - c * star c, ?_, ?_, ?_⟩
  · simp only [star_sub, star_one, star_mul, star_star]
  · calc
      (1 - c * star c) * (1 - c * star c) =
          1 - c * star c - c * star c + c * (star c * c) * star c := by
            noncomm_ring
      _ = 1 := by rw [hc]; noncomm_ring
  · apply sub_eq_zero.mpr
    calc
      a = b + c := by dsimp [c]; noncomm_ring
      _ = (1 - c * star c) * b := by
        rw [sub_mul, one_mul, mul_assoc, hcb, mul_neg, mul_one, sub_neg_eq_add]

theorem OMA.solution : type_of% @OMA.S_mo_418696.main := by
  intro R _ _ _ s t hs ht hst
  have hts : star t * s = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star hst
  constructor
  · apply orthogonal_isometries_swap (s * t) (t * s)
    · calc
        star (s * t) * (s * t) = star t * (star s * s) * t := by
          simp only [star_mul, mul_assoc]
        _ = 1 := by rw [hs, mul_one, ht]
    · calc
        star (t * s) * (t * s) = star s * (star t * t) * s := by
          simp only [star_mul, mul_assoc]
        _ = 1 := by rw [ht, mul_one, hs]
    · calc
        star (s * t) * (t * s) = star t * (star s * t) * s := by
          simp only [star_mul, mul_assoc]
        _ = 0 := by rw [hst, mul_zero, zero_mul]
    · calc
        star (t * s) * (s * t) = star s * (star t * s) * t := by
          simp only [star_mul, mul_assoc]
        _ = 0 := by rw [hts, mul_zero, zero_mul]
  · rintro ⟨q, hq, heq⟩
    have hz : t = 0 := calc
      t = star s * (s * t) := by rw [← mul_assoc, hs, one_mul]
      _ = star s * (q * (t * s)) := by rw [sub_eq_zero.mp heq]
      _ = (star s * q) * (t * s) := by rw [mul_assoc]
      _ = q * ((star s * t) * s) := by rw [← hq (star s)]; simp only [mul_assoc]
      _ = 0 := by rw [hst, zero_mul, mul_zero]
    exact one_ne_zero (ht.symm.trans (by rw [hz, mul_zero]))
