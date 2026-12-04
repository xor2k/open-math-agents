import OMAStatements.S_mo_277371
open OMA.S_mo_277371

namespace OMA.Mo277371Proof

lemma re_sub_le_dist (z w : H) :
    z.val.re - w.val.re ≤ dist z w := by
  change z.val.re - w.val.re ≤ dist z.val w.val
  rw [dist_eq_norm]
  simpa only [Complex.sub_re] using
    (le_trans (le_abs_self (z.val - w.val).re) (Complex.abs_re_le_norm (z.val - w.val)))

lemma reflect (z x : H) (h : dist x z < z.val.re) :
    ∃ y : H, dist z y = dist x z ∧ dist x y = 2 * dist x z := by
  have hp := re_sub_le_dist x z
  let y : H := ⟨z.val - (x.val - z.val), by
    simp only [Complex.sub_re]
    linarith⟩
  refine ⟨y, ?_, ?_⟩
  · change dist z.val (z.val - (x.val - z.val)) = dist x.val z.val
    simp only [dist_eq_norm]
    congr 1
    ring
  · change dist x.val (z.val - (x.val - z.val)) = 2 * dist x.val z.val
    simp only [dist_eq_norm]
    have he : x.val - (z.val - (x.val - z.val)) = (2 : ℂ) * (x.val - z.val) := by ring
    rw [he, norm_mul]
    norm_num

lemma dist_sq (z w : H) :
    dist z w ^ 2 = (z.val.re - w.val.re) ^ 2 + (z.val.im - w.val.im) ^ 2 := by
  change dist z.val w.val ^ 2 = _
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

def right (z : H) : H := ⟨z.val + (z.val.re : ℂ), by
  simp only [Complex.add_re, Complex.ofReal_re]
  linarith [z.property]⟩

lemma dist_right (z : H) : dist (right z) z = z.val.re := by
  change dist (z.val + (z.val.re : ℂ)) z.val = _
  rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z.property]

lemma no_reflection (z y : H)
    (h₁ : dist z y = z.val.re)
    (h₂ : dist (right z) y = 2 * z.val.re) : False := by
  have hs₁ := dist_sq z y
  have hs₂ := dist_sq (right z) y
  rw [h₁] at hs₁
  rw [h₂] at hs₂
  simp only [right, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, add_zero] at hs₂
  have he : z.val.re * y.val.re = 0 := by
    nlinarith only [hs₁, hs₂]
  exact (mul_ne_zero (ne_of_gt z.property) (ne_of_gt y.property)) he

lemma re_le_of_iso (f : H ≃ᵢ H) (z : H) : (f z).val.re ≤ z.val.re := by
  by_contra! h
  have hd : dist (f (right z)) (f z) = z.val.re :=
    (f.isometry.dist_eq _ _).trans (dist_right z)
  have hh : dist (f (right z)) (f z) < (f z).val.re := by rwa [hd]
  obtain ⟨y, hy₁, hy₂⟩ := reflect (f z) (f (right z)) hh
  obtain ⟨v, rfl⟩ := f.surjective y
  simp only [f.isometry.dist_eq, dist_right] at hy₁ hy₂
  exact no_reflection z v hy₁ hy₂

lemma flow_dist (t : ℝ) : Isometry (flow t) := by
  refine isometry_iff_dist_eq.mpr ?_
  intro z w
  change dist (z.val + (t : ℂ) * Complex.I) (w.val + (t : ℂ) * Complex.I) =
    dist z.val w.val
  simp only [dist_eq_norm]
  congr 1
  ring

lemma flow_zero (z : H) : flow 0 z = z := by
  apply Subtype.ext
  simp [flow]

lemma flow_add (s t : ℝ) (z : H) : flow (s + t) z = flow s (flow t z) := by
  apply Subtype.ext
  change z.val + ((s + t : ℝ) : ℂ) * Complex.I =
    z.val + (t : ℂ) * Complex.I + (s : ℂ) * Complex.I
  push_cast
  ring

def flowIso (t : ℝ) : H ≃ᵢ H where
  toEquiv := {
    toFun := flow t
    invFun := flow (-t)
    left_inv := fun z => by
      rw [← flow_add, neg_add_cancel, flow_zero]
    right_inv := fun z => by
      rw [← flow_add, add_neg_cancel, flow_zero] }
  isometry_toFun := flow_dist t

lemma orbits (z w : H) : (∃ f : H ≃ᵢ H, f z = w) ↔ z.val.re = w.val.re := by
  constructor
  · rintro ⟨f, rfl⟩
    have h := re_le_of_iso f.symm (f z)
    rw [f.symm_apply_apply] at h
    exact le_antisymm h (re_le_of_iso f z)
  · intro h
    refine ⟨flowIso (w.val.im - z.val.im), ?_⟩
    apply Subtype.ext
    change z.val + ((w.val.im - z.val.im : ℝ) : ℂ) * Complex.I = w.val
    apply Complex.ext
    · simpa [Complex.add_re, Complex.mul_re] using h
    · simp [Complex.add_im, Complex.mul_im]

end OMA.Mo277371Proof

open OMA.Mo277371Proof

theorem OMA.solution : type_of% @OMA.S_mo_277371.main := by
  refine ⟨flow_dist, flow_zero, flow_add, orbits, ?_⟩
  intro z
  refine ⟨right z, ?_, ?_⟩
  · simp [right, Complex.add_im]
  · intro h
    have he := (orbits z (right z)).mp h
    simp only [right, Complex.add_re, Complex.ofReal_re] at he
    linarith [z.property]
