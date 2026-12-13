import OMAStatements.S_mo_454805
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Star.BigOperators

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_454805.main := by
  intro G V _ _ _ _ ρ
  classical
  unfold OMA.S_mo_454805.averagedForm
  refine ⟨?_, ?_, ?_⟩
  · intro h u v
    simp only [← Module.End.mul_apply, ← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight h) (fun g => inner ℂ (ρ g u) (ρ g v))
  · intro u v
    rw [star_sum]
    exact Finset.sum_congr rfl fun g _ => inner_conj_symm (𝕜 := ℂ) (ρ g v) (ρ g u)
  · intro u
    rw [Complex.re_sum, Complex.im_sum]
    have hn (g : G) : 0 ≤ (inner ℂ (ρ g u) (ρ g u)).re :=
      inner_self_nonneg (𝕜 := ℂ)
    refine ⟨Finset.sum_nonneg (fun g _ => hn g), ?_, ?_⟩
    · calc
        _ = ∑ _g : G, (0 : ℝ) :=
          Finset.sum_congr rfl fun g _ => inner_self_im (𝕜 := ℂ) (ρ g u)
        _ = 0 := Finset.sum_const_zero
    · constructor
      · intro hz
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => hn g)).mp
          hz 1 (Finset.mem_univ _)
        rw [map_one, Module.End.one_apply] at h1
        change RCLike.re (inner ℂ u u) = 0 at h1
        rw [inner_self_eq_norm_sq] at h1
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
      · rintro rfl
        simp
