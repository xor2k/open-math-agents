import OMAStatements.S_mo_309440
import Mathlib

namespace OMA_Helpers

theorem even_finrank (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (T : W →ₛₗ[starRingEnd ℂ] W) (hT : ∀ v, T (T v) = -v) :
    Even (Module.finrank ℂ W) := by
  let b := Module.finBasis ℂ W
  let A : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ :=
    fun i j => b.repr (T (b j)) i
  have hA : A * A.map (starRingEnd ℂ) = -1 := by
    ext i j
    have h1 : T (T (b j)) = ∑ k, (starRingEnd ℂ) (A k j) • T (b k) := by
      conv_lhs => rw [← b.sum_repr (T (b j))]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => T.map_smulₛₗ _ _
    have h2 := congrArg (fun v => b.repr v i) h1
    simp only [hT, map_neg, map_sum, map_smul, Finsupp.coe_neg, Pi.neg_apply,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, Module.Basis.repr_self] at h2
    rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
    rw [Finsupp.single_apply] at h2
    simp only [eq_comm (a := i) (b := j), Matrix.map_apply]
    rw [h2]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hd := congrArg Matrix.det hA
  have hm : (A.map (starRingEnd ℂ)).det = (starRingEnd ℂ) A.det :=
    ((starRingEnd ℂ).map_det A).symm
  rw [Matrix.det_mul, hm, Complex.mul_conj, Matrix.det_neg, Matrix.det_one, mul_one,
    Fintype.card_fin] at hd
  by_contra hn
  rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow] at hd
  have h3 : Complex.normSq A.det = -1 := by exact_mod_cast hd
  linarith [Complex.normSq_nonneg A.det]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_309440.main := by
  intro V _ _ _ D T hT hD μ
  have hmem : ∀ v ∈ Module.End.eigenspace D (μ : ℂ),
      T v ∈ Module.End.eigenspace D (μ : ℂ) := by
    intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [← hD, hv, T.map_smulₛₗ, Complex.conj_ofReal]
  exact OMA_Helpers.even_finrank (Module.End.eigenspace D (μ : ℂ))
    { toFun := fun v => ⟨T v, hmem v v.2⟩
      map_add' := fun x y => Subtype.ext (T.map_add x y)
      map_smul' := fun c x => Subtype.ext (T.map_smulₛₗ c x) }
    (fun v => Subtype.ext (hT v))
