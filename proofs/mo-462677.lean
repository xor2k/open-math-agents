import OMAStatements.S_mo_462677
import Mathlib

namespace H462677
open scoped ComplexOrder InnerProductSpace
open OMA.S_mo_462677

theorem rev {G H : Type} [Group G] [StarMul G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace H] [CompleteSpace K] (φ : G → H →L[ℂ] H) (V : G → H →L[ℂ] K)
    (hV : ∀ s t, φ (star s * t) = (V s).adjoint ∘L V t) : PositiveDefinite φ := by
  intro f
  have : (f.sum fun s u => f.sum fun t v => ⟪φ (star s * t) v, u⟫_ℂ)
      = ⟪f.sum fun t v => V t v, f.sum fun s u => V s u⟫_ℂ := by
    simp only [hV, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      Finsupp.sum_inner, Finsupp.inner_sum]
  rw [this, inner_self_eq_norm_sq_to_K]
  positivity

variable {G H : Type} [Group G] [StarMul G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (φ : G → H →L[ℂ] H)

noncomputable def B (f g : G →₀ H) : ℂ := f.sum fun s u => g.sum fun t v => ⟪φ (star s * t) v, u⟫_ℂ

theorem B_add_left (f f' g : G →₀ H) : B φ (f + f') g = B φ f g + B φ f' g := by
  unfold B
  rw [Finsupp.sum_add_index']
  · intro i; simp
  · intro i a b; rw [← Finsupp.sum_add]; simp [inner_add_right]

theorem B_add_right (f g g' : G →₀ H) : B φ f (g + g') = B φ f g + B φ f g' := by
  unfold B
  rw [← Finsupp.sum_add]
  congr 1; ext s u
  rw [Finsupp.sum_add_index']
  · intro i; simp
  · intro i a b; simp [inner_add_left]

theorem B_smul_right (f g : G →₀ H) (c : ℂ) : B φ f (c • g) = starRingEnd ℂ c * B φ f g := by
  unfold B
  conv_rhs => rw [Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only
  rw [Finsupp.sum_smul_index']
  · simp only [Finsupp.sum, Finset.mul_sum, Finsupp.smul_apply, ContinuousLinearMap.map_smul,
      inner_smul_left]
  · intro i; simp

theorem B_smul_left (f g : G →₀ H) (c : ℂ) : B φ (c • f) g = c * B φ f g := by
  unfold B
  rw [Finsupp.sum_smul_index']
  · simp [Finsupp.sum, Finset.mul_sum, inner_smul_right]
  · intro i; simp

theorem B_single (s t : G) (u v : H) : B φ (Finsupp.single s u) (Finsupp.single t v)
    = ⟪φ (star s * t) v, u⟫_ℂ := by
  unfold B
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp

theorem herm (h : PositiveDefinite φ) (f g : G →₀ H) : B φ g f = starRingEnd ℂ (B φ f g) := by
  have h1 := (h (f + g)).2
  have h2 := (h (f + Complex.I • g)).2
  have h3 := (h f).2
  have h4 := (h g).2
  change (0:ℂ).im = (B φ _ _).im at h1 h2 h3 h4
  simp only [B_add_left, B_add_right, B_smul_right, B_smul_left] at h1 h2
  apply Complex.ext <;> simp at h1 h2 h3 h4 ⊢ <;> linarith

theorem fwd [CompleteSpace H] (h : PositiveDefinite φ) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (V : G → H →L[ℂ] K),
        ∀ s t, φ (star s * t) = (V s).adjoint ∘L V t := by
  let M : Matrix G G (H →L[ℂ] H) := Matrix.of fun s t => φ (star s * t)
  have hM : M.PosSemidef := by
    have key := (RKHS.posSemidef_tfae (𝕜 := ℂ) (K := M)).out 2 0
    refine key.mp ⟨?_, fun vv => ?_⟩
    · ext s t v
      refine ext_inner_right ℂ fun w => ?_
      have := herm φ h (Finsupp.single t v) (Finsupp.single s w)
      simp only [B_single] at this
      simp [M, Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left, this]
    · have := (h vv).1
      rw [Finsupp.sum_comm]
      simpa [M] using this
  have : Fact M.PosSemidef := ⟨hM⟩
  refine ⟨RKHS.OfKernel M, inferInstance, inferInstance, inferInstance,
    fun s => RKHS.kerFun (RKHS.OfKernel M) s, fun s t => ?_⟩
  have := congrFun (congrFun (RKHS.OfKernel.kernel_ofKernel (K := M)) s) t
  rw [RKHS.kernel_apply] at this
  rw [this]
  rfl

end H462677

theorem OMA.solution : type_of% @OMA.S_mo_462677.main := by
  intro G H _ _ _ _ _ φ
  exact ⟨H462677.fwd φ, fun ⟨K, _, _, _, V, hV⟩ => H462677.rev K φ V hV⟩
