import OMAStatements.S_mo_331332
import Mathlib.Algebra.Ring.Equiv

open OMA.S_mo_331332

theorem OMA.solution : type_of% @OMA.S_mo_331332.main := by
  intro R inst p hp hcomm
  have he : (1 - p) * (1 - p) = 1 - p := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hp, sub_self, sub_zero]
  have hc : ∀ r : R, (1 - p) * r = r * (1 - p) := by
    intro r
    rw [sub_mul, mul_sub, one_mul, mul_one, hcomm r]
  refine ⟨he, hc, ?_⟩
  letI : Ring (Corner R (1 - p)) := cornerRing (1 - p) he hc
  let c := idealCon p hcomm
  let f : Corner R (1 - p) →ₙ+* c.Quotient :=
    { toFun := fun x => c.mk' x.val
      map_zero' := map_zero c.mk'
      map_add' := fun x y => map_add c.mk' x.val y.val
      map_mul' := fun x y => map_mul c.mk' x.val y.val }
  suffices h : Function.Bijective f from ⟨(RingEquiv.ofBijective f h).symm⟩
  constructor
  · intro x y h
    obtain ⟨r, hr⟩ := (c.eq (a := x.val) (b := y.val)).mp h
    apply Subtype.ext
    apply sub_eq_zero.mp
    calc
      x.val - y.val = (1 - p) * (x.val - y.val) := by rw [mul_sub, x.property, y.property]
      _ = 0 := by rw [hr, ← mul_assoc, sub_mul, one_mul, hp, sub_self, zero_mul]
  · intro q
    obtain ⟨r, rfl⟩ := c.mk'_surjective q
    refine ⟨⟨(1 - p) * r, by rw [← mul_assoc, he]⟩, ?_⟩
    apply Eq.symm
    apply (c.eq (a := r) (b := (1 - p) * r)).mpr
    exact ⟨r, by rw [sub_mul, one_mul, sub_sub_cancel]⟩
