import OMAStatements.S_mo_417087
import Mathlib

namespace OMA.P_mo_417087

open Set Metric S_mo_417087
open scoped Pointwise

variable {X : Type*}

private theorem zero_outside_finite {f : X → ℝ} {K : Set X}
    (hf : ∀ x ∉ K, f x = 0) : (f '' Kᶜ).Finite :=
  (finite_singleton 0).subset (by rintro _ ⟨x, hx, rfl⟩; exact hf x hx)

variable [MetricSpace X]

/-- Every value on the closed exterior of a ball occurs on its boundary sphere. -/
private theorem image_exterior_subset_image_sphere (hgeo : IsGeodesic X)
    {o : X} {r : ℝ} (hr : 0 ≤ r) {f : X → ℝ}
    (hf : IsLocallyConstant (fun x : ((ball o r)ᶜ : Set X) => f x)) :
    f '' (ball o r)ᶜ ⊆ f '' sphere o r := by
  rintro _ ⟨x, hx, rfl⟩
  have hrx : r ≤ dist o x := by
    rw [dist_comm]
    exact le_of_not_gt hx
  obtain ⟨γ, hγ₀, hγx, hγ⟩ := hgeo o x
  let I := Icc r (dist o x)
  have hI : I ⊆ Icc 0 (dist o x) := Icc_subset_Icc_left hr
  have hdist (t : I) : dist (γ t) o = (t : ℝ) := by
    rw [← hγ₀, hγ t (hI t.property) 0 (left_mem_Icc.mpr dist_nonneg), sub_zero,
      abs_of_nonneg (hr.trans t.property.1)]
  let γext (t : I) : ((ball o r)ᶜ : Set X) :=
    ⟨γ t, show ¬ dist (γ t) o < r by rw [hdist]; exact not_lt_of_ge t.property.1⟩
  have hγext : Isometry γext := Isometry.of_dist_eq fun s t => by
    change dist (γ s) (γ t) = dist (s : ℝ) (t : ℝ)
    rw [Real.dist_eq]
    exact hγ s (hI s.property) t (hI t.property)
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let a : I := ⟨r, left_mem_Icc.mpr hrx⟩
  let b : I := ⟨dist o x, right_mem_Icc.mpr hrx⟩
  refine ⟨γ r, mem_sphere.mpr (hdist a), ?_⟩
  have heq : f (γ r) = f (γ (dist o x)) :=
    (hf.comp_continuous hγext.continuous).apply_eq_of_preconnectedSpace a b
  rwa [hγx] at heq

private theorem bf_subset_sum [ProperSpace X] (hgeo : IsGeodesic X) :
    Bf X ⊆ Cf X + Bc X := by
  intro f hf
  rcases isEmpty_or_nonempty X with hX | hX
  · have hf₀ : ∀ x ∉ (∅ : Set X), f x = 0 := fun x _ => hX.elim x
    exact ⟨0, ⟨continuous_const, ∅, isCompact_empty, zero_outside_finite (fun _ _ => rfl)⟩,
      f, ⟨∅, isCompact_empty, hf₀⟩, zero_add f⟩
  obtain ⟨o⟩ := hX
  obtain ⟨K, hK, hfK⟩ := hf
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_ball_lt 0 o
  let E := (ball o r)ᶜ
  have hE : E ⊆ Kᶜ := compl_subset_compl.mpr hKr
  have hfE : IsLocallyConstant (fun x : E => f x) :=
    hfK.comp_continuous (continuous_subtype_val.subtype_mk fun x => hE x.property)
  have hSphere : (f '' sphere o r).Finite := by
    rw [← range_domRestrict]
    exact (hfE.comp_continuous (continuous_subtype_val.subtype_mk fun x : sphere o r =>
      show ¬ dist (x : X) o < r by simp [mem_sphere.mp x.property])).range_finite
  have hFinite : (f '' E).Finite :=
    hSphere.subset (image_exterior_subset_image_sphere hgeo hr.le hfE)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq isOpen_ball.isClosed_compl
    (⟨fun x : E => f x, hfE.continuous⟩ : C(E, ℝ))
  have hagree : EqOn (g : X → ℝ) f E := fun x hx =>
    DFunLike.congr_fun hg (⟨x, hx⟩ : E)
  have hclosed : (closedBall o r)ᶜ ⊆ E := compl_subset_compl.mpr ball_subset_closedBall
  refine ⟨g, ⟨g.continuous, closedBall o r, isCompact_closedBall _ _, ?_⟩,
    f - g, ⟨closedBall o r, isCompact_closedBall _ _, ?_⟩, ?_⟩
  · exact hFinite.subset (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hclosed hx, (hagree (hclosed hx)).symm⟩)
  · intro x hx
    exact sub_eq_zero.mpr (hagree (hclosed hx)).symm
  · exact add_sub_cancel _ _

private theorem sum_subset_bf : Cf X + Bc X ⊆ Bf X := by
  rintro f ⟨g, ⟨hg, K, hK, hgK⟩, b, ⟨L, hL, hbL⟩, rfl⟩
  let V := (K ∪ L)ᶜ
  let gV (x : V) : g '' Kᶜ := ⟨g x, ⟨x, fun hx => x.property (Or.inl hx), rfl⟩⟩
  have hgV : Continuous gV := (hg.comp continuous_subtype_val).subtype_mk _
  let : Finite (g '' Kᶜ : Set ℝ) := hgK.to_subtype
  have hloc : IsLocallyConstant (fun x : V => g x) :=
    ((IsLocallyConstant.iff_continuous gV).mpr hgV).comp Subtype.val
  refine ⟨K ∪ L, hK.union hL, ?_⟩
  have heq : (fun x : V => (g + b) x) = fun x : V => g x := by
    funext x
    exact add_eq_left.mpr (hbL x fun hx => x.property (Or.inr hx))
  rw [heq]
  exact hloc

end OMA.P_mo_417087

open OMA.S_mo_417087 OMA.P_mo_417087

theorem OMA.solution : type_of% @OMA.S_mo_417087.main := by
  intro X _ _ hgeo
  refine ⟨Set.Subset.antisymm (bf_subset_sum hgeo) sum_subset_bf, ?_, ?_⟩
  · ext f
    constructor
    · rintro ⟨hf, K, hK, hzero⟩
      exact ⟨⟨K, hK, hzero⟩, hf, K, hK, zero_outside_finite hzero⟩
    · rintro ⟨hbc, hcf⟩
      exact ⟨hcf.1, hbc⟩
  · ext f
    exact and_comm
