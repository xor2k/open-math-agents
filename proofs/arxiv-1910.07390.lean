import OMAStatements.S_arxiv_1910_07390
import Mathlib

namespace OMA_Helpers
open scoped ComplexConjugate InnerProductSpace
open OMA.S_arxiv_1910_07390

theorem lm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (α : ℝ) (hα : 0 < α) (h : ∀ v, α * ‖v‖ ^ 2 ≤ ‖⟪v, A v⟫_ℂ‖) :
    ∃ R : E →L[ℂ] E, ∀ v, A (R v) = v := by
  have hb : ∀ v, ‖v‖ ≤ α⁻¹ * ‖A v‖ := by
    intro v
    have h1 := (h v).trans (norm_inner_le_norm v (A v))
    rcases (norm_nonneg v).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · rw [inv_mul_eq_div, le_div_iff₀ hα]
      nlinarith
  have hanti : AntilipschitzWith (Real.toNNReal α⁻¹) A := by
    apply AddMonoidHomClass.antilipschitz_of_bound
    intro v
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hb v
  have hcl : IsClosed (A.range : Set E) := by
    have h1 := hanti.isClosed_range A.uniformContinuous
    have h2 : (A.range : Set E) = Set.range A := by ext; simp
    rw [h2]
    exact h1
  haveI : CompleteSpace A.range := hcl.completeSpace_coe
  have hr : A.range = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro x hx
    have h1 : ⟪x, A x⟫_ℂ = 0 := Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ x) hx
    have h2 := h x
    rw [h1, norm_zero] at h2
    have h3 : ‖x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖x‖]
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg x])
  let e := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.2 hanti.injective) hr
  refine ⟨e.symm, fun v => ?_⟩
  exact ContinuousLinearEquiv.ofBijective_apply_symm_apply A _ _ v

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem lmK [CompleteSpace V] (K : Submodule ℂ V) (hK : IsClosed (K : Set V))
    (A : V →L[ℂ] V) (α : ℝ) (hα : 0 < α) (h : ∀ v, α * ‖v‖ ^ 2 ≤ ‖⟪v, A v⟫_ℂ‖) :
    ∃ R : V →L[ℂ] V, ∀ v, R v ∈ K ∧ ∀ w ∈ K, ⟪w, A (R v)⟫_ℂ = ⟪w, v⟫_ℂ := by
  haveI : CompleteSpace K := hK.completeSpace_coe
  have key : ∀ (k : K) (v : V), ⟪k, K.orthogonalProjection v⟫_ℂ = ⟪(k : V), v⟫_ℂ := by
    intro k v
    simp
  obtain ⟨R, hR⟩ := lm (K.orthogonalProjection ∘L A ∘L K.subtypeL) α hα (by
    intro v
    have := key v (A v)
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    rw [this]
    exact h v)
  refine ⟨K.subtypeL ∘L R ∘L K.orthogonalProjection, fun v => ⟨by simp, fun w hw => ?_⟩⟩
  have h1 := hR (K.orthogonalProjection v)
  have h2 := key ⟨w, hw⟩ (A (R (K.orthogonalProjection v)))
  have h3 := key ⟨w, hw⟩ v
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at h1 ⊢
  rw [h1] at h2
  exact h2.symm.trans h3

theorem riesz [CompleteSpace V] (f : V →L⋆[ℂ] ℂ) : ∃ y : V, ∀ v, ⟪v, y⟫_ℂ = f v := by
  let g : V →L[ℂ] ℂ := (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap.comp f
  refine ⟨(InnerProductSpace.toDual ℂ V).symm g, fun v => ?_⟩
  rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
  simp [g]

theorem zero_of {B : V →L⋆[ℂ] V →L[ℂ] ℂ} {α : ℝ} (hα : 0 < α)
    (h : ∀ v, α * ‖v‖ ^ 2 ≤ ‖B v v‖) {c : ℝ} (hc : 0 ≤ c) {e : V} (he : ‖B e e‖ ≤ c * ‖e‖) :
    ‖e‖ ≤ c / α := by
  rcases (norm_nonneg e).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [le_div_iff₀ hα]
    nlinarith [h e]

theorem eq_of {B : V →L⋆[ℂ] V →L[ℂ] ℂ} {α : ℝ} (hα : 0 < α)
    (h : ∀ v, α * ‖v‖ ^ 2 ≤ ‖B v v‖) {x y : V} (he : B (x - y) (x - y) = 0) : x = y := by
  have := zero_of hα h le_rfl (e := x - y) (by rw [he]; simp)
  rw [zero_div] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

theorem part1 [CompleteSpace V] (B : V →L⋆[ℂ] V →L[ℂ] ℂ) (α : ℝ) (P : V →L[ℂ] V) (hα : 0 < α)
    (h : ∀ v, α * ‖v‖ ^ 2 ≤ ‖B v v‖) (hP : ∀ v, P (P v) = P v) :
      (∀ f, ∃! u, IsSolution B f u) ∧ (∃! G, IsCorrector B P G) ∧ (∃! G, IsAdjointCorrector B P G) ∧
      ∀ (f : V →L⋆[ℂ] ℂ) (u : V) (G G' : V →L[ℂ] V) (r : ℝ), IsSolution B f u → IsCorrector B P G → IsAdjointCorrector B P G' →
        0 ≤ r → FineScaleBound P f r →
        (∃! x, IsDiscreteSolution B f (MultiscaleSpace P G) (MultiscaleSpace P G') x) ∧
        (∀ x, IsDiscreteSolution B f (MultiscaleSpace P G) (MultiscaleSpace P G') x → P x = P u ∧ ‖u - x‖ ≤ r / α) ∧
        ∀ (Gm : V →L[ℂ] V) (ε : ℝ), (∀ v, P (Gm v) = 0) → (∀ v, ‖Gm (P v) - G (P v)‖ ≤ ε * ‖P v‖) →
          (∃! x, IsDiscreteSolution B f (MultiscaleSpace P Gm) (MultiscaleSpace P Gm) x) ∧
          ∀ x, IsDiscreteSolution B f (MultiscaleSpace P Gm) (MultiscaleSpace P Gm) x →
            ‖u - x‖ ≤ ‖B‖ / α * (r / α + ε * ‖P u‖) := by
  let T : V →L[ℂ] V := InnerProductSpace.continuousLinearMapOfBilin B
  have hT : ∀ v w, ⟪T v, w⟫_ℂ = B v w := fun v w =>
    InnerProductSpace.continuousLinearMapOfBilin_apply B v w
  let S : V →L[ℂ] V := ContinuousLinearMap.adjoint T
  have hS : ∀ v w, ⟪w, S v⟫_ℂ = B w v := fun v w => by
    rw [ContinuousLinearMap.adjoint_inner_right, hT]
  have hSc : ∀ v, α * ‖v‖ ^ 2 ≤ ‖⟪v, S v⟫_ℂ‖ := fun v => by rw [hS]; exact h v
  have hTc : ∀ v, α * ‖v‖ ^ 2 ≤ ‖⟪v, T v⟫_ℂ‖ := fun v => by
    rw [norm_inner_symm, hT]; exact h v
  have hW : IsClosed ((P.ker : Submodule ℂ V) : Set V) := P.isClosed_ker
  have hB : ∀ a b c, B (a - b) c = B a c - B b c := fun a b c => by
    rw [map_sub, ContinuousLinearMap.sub_apply]
  refine ⟨fun f => ?_, ?_, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := riesz f
    obtain ⟨R, hR⟩ := lm S α hα hSc
    refine ⟨R y, fun v => by rw [← hS, hR, hy], fun z hz => ?_⟩
    apply eq_of hα h
    rw [map_sub, hz, ← hS, hR, hy, sub_self]
  · obtain ⟨R, hR⟩ := lmK P.ker hW S α hα hSc
    refine ⟨R ∘L S, fun v => ⟨(hR (S v)).1, fun w hw => ?_⟩, fun G hG => ?_⟩
    · have := (hR (S v)).2 w hw
      rwa [hS, hS] at this
    · ext v
      apply eq_of hα h
      have h1 : P (R (S v)) = 0 := (hR (S v)).1
      have hw : P (G v - R (S v)) = 0 := by rw [map_sub, (hG v).1, h1, sub_zero]
      have h2 := (hR (S v)).2 _ hw
      rw [hS, hS] at h2
      change B (G v - R (S v)) (G v - R (S v)) = 0
      rw [map_sub, h2, (hG v).2 _ hw, sub_self]
  · obtain ⟨R, hR⟩ := lmK P.ker hW T α hα hTc
    have key : ∀ v w, P w = 0 → B (R (T v)) w = B v w := by
      intro v w hw
      have := (hR (T v)).2 w hw
      rw [← hT, ← hT, ← inner_conj_symm, this, inner_conj_symm]
    refine ⟨R ∘L T, fun v => ⟨(hR (T v)).1, fun w hw => key v w hw⟩, fun G hG => ?_⟩
    ext v
    apply eq_of hα h
    have h1 : P (R (T v)) = 0 := (hR (T v)).1
    have hw : P (G v - R (T v)) = 0 := by rw [map_sub, (hG v).1, h1, sub_zero]
    change B (G v - R (T v)) (G v - R (T v)) = 0
    rw [hB, key v _ hw, (hG v).2 _ hw, sub_self]
  intro f u G G' r hu hG hG' hr hf
  -- the ideal approximation
  have hex : IsDiscreteSolution B f (MultiscaleSpace P G) (MultiscaleSpace P G') (P u - G (P u)) := by
    refine ⟨⟨u, rfl⟩, ?_⟩
    rintro v ⟨z, rfl⟩
    have hw : P (u - (P u - G (P u))) = 0 := by
      rw [map_sub, map_sub, hP, (hG _).1]; simp
    have h1 : B (P z - G' (P z)) (u - (P u - G (P u))) = 0 := by
      rw [hB, (hG' _).2 _ hw, sub_self]
    rw [map_sub, sub_eq_zero] at h1
    rw [← h1, hu]
  have herr : ‖u - (P u - G (P u))‖ ≤ r / α := by
    have hw : P (u - (P u - G (P u))) = 0 := by
      rw [map_sub, map_sub, hP, (hG _).1]; simp
    apply zero_of hα h hr
    have h1 : B (u - (P u - G (P u))) (P u - G (P u)) = 0 := by
      rw [map_sub, (hG _).2 _ hw, sub_self]
    have h2 : B (u - (P u - G (P u))) (u - (P u - G (P u))) = f (u - (P u - G (P u))) := by
      conv_lhs => rw [map_sub]
      rw [h1, sub_zero, hu]
    rw [h2]
    exact hf _ hw
  have huniq : ∀ x, IsDiscreteSolution B f (MultiscaleSpace P G) (MultiscaleSpace P G') x →
      x = P u - G (P u) := by
    rintro x ⟨⟨z, rfl⟩, hx⟩
    apply eq_of hα h
    set d := P z - G (P z) - (P u - G (P u)) with hd
    clear_value d
    have hdd : d = P d - G (P d) := by
      have : P d = P z - P u := by
        rw [hd, map_sub, map_sub, map_sub, hP, hP, (hG _).1, (hG _).1]; simp
      rw [this, hd, map_sub]; abel
    have hv : B (P d - G' (P d)) d = 0 := by
      have h1 : B (P d - G' (P d)) (P z - G (P z) - (P u - G (P u))) = 0 := by
        rw [map_sub, hx _ ⟨d, rfl⟩, hex.2 _ ⟨d, rfl⟩, sub_self]
      rwa [← hd] at h1
    have hw : P (d - (P d - G' (P d))) = 0 := by
      rw [map_sub, map_sub, hP, (hG' _).1]; simp
    have h1 : B (d - (P d - G' (P d))) (P d - G (P d)) = 0 := by
      rw [map_sub, (hG _).2 _ hw, sub_self]
    rw [← hdd, hB, hv, sub_zero] at h1
    exact h1
  refine ⟨⟨_, hex, huniq⟩, fun x hx => ?_, fun Gm ε hm hε => ?_⟩
  · rw [huniq x hx]
    exact ⟨by rw [map_sub, hP, (hG _).1, sub_zero], herr⟩
  -- practical method
  let D : V →L[ℂ] V := ContinuousLinearMap.id ℂ V - (P - Gm ∘L P)
  have hD : ∀ x, x ∈ D.ker ↔ x = P x - Gm (P x) := by
    intro x
    change x - (P x - Gm (P x)) = 0 ↔ _
    exact sub_eq_zero
  have hM : ∀ x, x ∈ MultiscaleSpace P Gm ↔ x ∈ D.ker := by
    intro x
    rw [hD]
    refine ⟨?_, fun hx => ⟨x, hx⟩⟩
    rintro ⟨v, rfl⟩
    have : P (P v - Gm (P v)) = P v := by rw [map_sub, hP, hm, sub_zero]
    rw [this]
  constructor
  · obtain ⟨y, hy⟩ := riesz f
    obtain ⟨R, hR⟩ := lmK D.ker D.isClosed_ker S α hα hSc
    have hs : ∀ v ∈ MultiscaleSpace P Gm, B v (R y) = f v := fun v hv => by
      rw [← hS, (hR y).2 v ((hM v).1 hv), hy]
    refine ⟨R y, ⟨(hM _).2 (hR y).1, hs⟩, fun z hz => ?_⟩
    apply eq_of hα h
    have hmem : z - R y ∈ MultiscaleSpace P Gm :=
      (hM _).2 (Submodule.sub_mem _ ((hM _).1 hz.1) (hR y).1)
    rw [map_sub, hz.2 _ hmem, hs _ hmem, sub_self]
  · intro x hx
    set y := P u - Gm (P u) with hy
    have hmem : y - x ∈ MultiscaleSpace P Gm :=
      (hM _).2 (Submodule.sub_mem _ ((hM _).1 ⟨u, rfl⟩) ((hM _).1 hx.1))
    have h0 : B (y - x) (u - x) = 0 := by
      rw [map_sub, hx.2 _ hmem, hu, sub_self]
    have h1 : B (u - x) (u - x) = B (u - y) (u - x) := by
      have : u - y = (u - x) - (y - x) := by abel
      rw [this, hB (u - x) (y - x), h0, sub_zero]
    have h2 : ‖u - x‖ ≤ (‖B‖ * ‖u - y‖) / α := by
      apply zero_of hα h (by positivity)
      rw [h1]
      exact B.le_opNorm₂ _ _
    have h3 : ‖u - y‖ ≤ r / α + ε * ‖P u‖ := by
      have : u - y = (u - (P u - G (P u))) + (Gm (P u) - G (P u)) := by rw [hy]; abel
      rw [this]
      exact (norm_add_le _ _).trans (add_le_add herr (hε u))
    calc ‖u - x‖ ≤ ‖B‖ / α * ‖u - y‖ := by rw [div_mul_eq_mul_div]; exact h2
      _ ≤ _ := by gcongr

end OMA_Helpers

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_07390.main := by
  refine ⟨?_, ?_⟩
  · intro V _ _ _ B α P hα h hP
    exact OMA_Helpers.part1 B α P hα h hP
  · intro V L Q T _ _ _ _ _ _ _ _ P f ι F dF nF C H hC hH hf hd w hw
    obtain ⟨z, g, θ, t, h1, h2, h3, h4, h5⟩ := hd w hw
    rw [hf, h1, inner_add_left, h2]
    have a1 := (norm_inner_le_norm (𝕜 := ℂ) z F).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg F))
    have a2 := (norm_inner_le_norm (𝕜 := ℂ) θ dF).trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg dF))
    have a3 := (norm_inner_le_norm (𝕜 := ℂ) t nF).trans (mul_le_mul_of_nonneg_right h5 (norm_nonneg nF))
    have b1 := norm_add_le (⟪z, F⟫_ℂ) (-⟪θ, dF⟫_ℂ + ⟪t, nF⟫_ℂ)
    have b2 := norm_add_le (-⟪θ, dF⟫_ℂ) (⟪t, nF⟫_ℂ)
    rw [norm_neg] at b2
    linarith
