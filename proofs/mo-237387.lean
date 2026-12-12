import OMAStatements.S_mo_237387
import Mathlib.Analysis.Normed.Operator.Prod

namespace OMA.Mo237387

open OMA.S_mo_237387

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem weighted_lt (x y : X) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hy : ‖y‖ ≤ 1) (hxy : ‖x + y‖ < 2) : ‖a • x + b • y‖ < a + b := by
  have he : a • x + b • y = a • (x + y) + (b - a) • y := by
    rw [smul_add, add_assoc, ← add_smul]
    congr 2
    ring
  calc
    ‖a • x + b • y‖ = ‖a • (x + y) + (b - a) • y‖ := congrArg norm he
    _ ≤ a * ‖x + y‖ + (b - a) * ‖y‖ := by
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.le,
        abs_of_nonneg (sub_nonneg.mpr hab)] using
        norm_add_le (a • (x + y)) ((b - a) • y)
    _ < a + b := by
      have h₁ := mul_lt_mul_of_pos_left hxy ha
      have h₂ := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hab)
      linarith

private theorem unit_extreme (hs : IsStrictlyConvexBall X) (z : X) (hz : ‖z‖ = 1) :
    z ∈ Set.extremePoints ℝ (Metric.closedBall (0 : X) 1) := by
  refine mem_extremePoints_iff_left.mpr ⟨mem_closedBall_zero_iff.mpr hz.le, ?_⟩
  intro x hx y hy hseg
  by_cases he : x = y
  · subst y
    obtain ⟨a, b, _, _, hab, h⟩ := hseg
    rwa [← add_smul, hab, one_smul] at h
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    have hx' := mem_closedBall_zero_iff.mp hx
    have hy' := mem_closedBall_zero_iff.mp hy
    have hxy : ‖x + y‖ < 2 := by
      by_cases h₁ : ‖x‖ = 1
      · by_cases h₂ : ‖y‖ = 1
        · exact hs x y h₁ h₂ he
        · linarith [norm_add_le x y, lt_of_le_of_ne hy' h₂]
      · linarith [norm_add_le x y, lt_of_le_of_ne hx' h₁]
    have hlt : ‖a • x + b • y‖ < a + b := by
      rcases le_total a b with h | h
      · exact weighted_lt x y ha h hy' hxy
      · simpa only [add_comm] using weighted_lt y x hb h hx' (by rwa [add_comm y x])
    linarith

private theorem norm_ge_of_apply (f : X →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (x : X)
    (h : f x = 1) : 1 ≤ ‖x‖ := by
  have hb := f.le_opNorm x
  rw [h, norm_one] at hb
  exact hb.trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hf (norm_nonneg x))

private theorem unique_apply (hs : IsStrictlyConvexBall X)
    (f : X →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (x y : X)
    (hx : x ∈ Metric.closedBall (0 : X) 1) (hy : y ∈ Metric.closedBall (0 : X) 1)
    (hfx : f x = 1) (hfy : f y = 1) : x = y := by
  by_contra hne
  have hx' := le_antisymm (mem_closedBall_zero_iff.mp hx) (norm_ge_of_apply f hf x hfx)
  have hy' := le_antisymm (mem_closedBall_zero_iff.mp hy) (norm_ge_of_apply f hf y hfy)
  have hlt := hs x y hx' hy' hne
  have hge := norm_ge_of_apply f hf ((2 : ℝ)⁻¹ • (x + y)) (by
    norm_num [map_smul, hfx, hfy, smul_eq_mul])
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at hge
  linarith

private theorem lift_family (hs : IsStrictlyConvexBall X) (hm : IsSmoothUnitSphere X)
    (F : Set (X →L[ℝ] ℝ))
    (hF : F ⊆ Set.extremePoints ℝ (Metric.closedBall (0 : X →L[ℝ] ℝ) 1))
    (ha : ∀ f ∈ F, ∃ x ∈ Metric.closedBall (0 : X) 1, f x = 1) :
    (∃ φ : F → Set.extremePoints ℝ (Metric.closedBall (0 : X) 1), Function.Injective φ) ∧
    (¬ Countable F → ¬ Countable (Set.extremePoints ℝ (Metric.closedBall (0 : X) 1))) := by
  classical
  have hex (f : F) := ha f.val f.property
  choose x hx hfx using hex
  have hf (f : F) : ‖f.val‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (extremePoints_subset (hF f.property))
  have hu (f : F) : ‖x f‖ = 1 :=
    le_antisymm (mem_closedBall_zero_iff.mp (hx f)) (norm_ge_of_apply f.val (hf f) _ (hfx f))
  let φ : F → Set.extremePoints ℝ (Metric.closedBall (0 : X) 1) :=
    fun f => ⟨x f, unit_extreme hs _ (hu f)⟩
  have hinj : Function.Injective φ := by
    intro f g h
    have hxy : x f = x g := congrArg Subtype.val h
    apply Subtype.ext
    exact hm (x f) (hu f) f.val g.val (hf f) (hf g) (hfx f) (hxy.symm ▸ hfx g)
  exact ⟨⟨φ, hinj⟩, fun h hc => h (hinj.countable)⟩

private theorem inner_strict (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsStrictlyConvexBall H := by
  intro x y hx hy hne
  have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hs := norm_sub_sq_real x y
  have ha := norm_add_sq_real x y
  rw [hx, hy] at hs ha
  by_contra! h
  nlinarith [sq_pos_of_pos hd, mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ ‖x + y‖ + 2 by positivity)]

private theorem inner_unique {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (y : H) (hy : ‖y‖ = 1) (x : H) (hx : x ∈ Metric.closedBall (0 : H) 1) :
    inner ℝ y x = 1 ↔ x = y := by
  constructor
  · intro h
    have hs := norm_sub_sq_real y x
    rw [h, hy] at hs
    have hx' := mem_closedBall_zero_iff.mp hx
    have hle : ‖y - x‖ ^ 2 ≤ 0 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 1 + ‖x‖ by positivity)]
    have hz : ‖y - x‖ = 0 := by nlinarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm
  · rintro rfl
    simp [hy]

private theorem prod_not_extreme :
    ((1 : ℝ), (0 : ℝ)) ∉ Set.extremePoints ℝ (Metric.closedBall (0 : ℝ × ℝ) 1) := by
  intro h
  have hp : ((1 : ℝ), (1 : ℝ)) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
    norm_num [mem_closedBall_zero_iff, Prod.norm_def]
  have hm : ((1 : ℝ), (-1 : ℝ)) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
    norm_num [mem_closedBall_zero_iff, Prod.norm_def]
  have hseg : ((1 : ℝ), (0 : ℝ)) ∈ openSegment ℝ ((1 : ℝ), (1 : ℝ)) ((1 : ℝ), (-1 : ℝ)) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> norm_num [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have he := (mem_extremePoints_iff_left.mp h).2 _ hp _ hm hseg
  have := congrArg Prod.snd he
  norm_num at this

end OMA.Mo237387

open OMA.Mo237387 in
theorem OMA.solution : type_of% @OMA.S_mo_237387.main := by
  refine ⟨?_, ?_, ?_, ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ, ?_, rfl, prod_not_extreme⟩
  · intro X _ _ hs
    exact ⟨unit_extreme hs, unique_apply hs⟩
  · intro X _ _ hs hm F hF ha
    exact lift_family hs hm F hF ha
  · intro H _ _
    have hs := inner_strict H
    exact ⟨hs, fun y hy => ⟨unit_extreme hs y hy, inner_unique y hy⟩⟩
  · norm_num [mem_closedBall_zero_iff, Prod.norm_def]
