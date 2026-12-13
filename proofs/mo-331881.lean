import OMAStatements.S_mo_331881
import Mathlib.Tactic.Ring

open OMA.S_mo_331881

theorem OMA.solution : type_of% @OMA.S_mo_331881.main := by
  intro A L _ _ _ act b _ hsub hmul hscale hzero hskew hleib hcomm hjac ω f
  have skew (V W : L) : d1 act b ω V W = -d1 act b ω W V := by
    unfold d1
    rw [hskew V W, map_neg]
    ring
  have right (g : A) (V W : L) : d1 act b ω V (g • W) = g * d1 act b ω V W := by
    unfold d1
    rw [ω.map_smul, smul_eq_mul, hmul, hscale, hleib, map_add,
      ω.map_smul, ω.map_smul, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨?_, skew, right, ?_, ?_, ?_⟩
  · intro V
    simp [d1, hzero]
  · intro g V W
    rw [skew (g • V) W, right, skew W V, mul_neg, neg_neg]
  · intro V W
    rw [hcomm, sub_self]
  · intro U V W
    have hone : act V 1 = 0 := by
      have h := hmul V 1 1
      simp only [one_mul, mul_one] at h
      symm
      exact add_left_cancel (show act V 1 + 0 = act V 1 + act V 1 by rw [add_zero]; exact h)
    have hm : act V (-1) = 0 := by
      have hz := hsub V 1 1
      rw [sub_self, sub_self] at hz
      rw [← zero_sub (1 : A), hsub, hz, hone, sub_self]
    have hn : b V (b W U) = -b V (b U W) := by
      rw [hskew W U, ← neg_one_smul A (b U W), hleib, hm, zero_smul, add_zero,
        neg_one_smul]
    have h := hjac U V W
    rw [hn, hskew U (b V W), hskew V (b U W), hskew W (b U V)] at h
    have j := congrArg ω h
    simp only [map_add, map_neg, map_zero] at j
    unfold d2 d1
    simp only [hsub, hcomm]
    rw [← neg_zero, ← j]
    ring
