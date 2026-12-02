import OMAStatements.S_arxiv_2410_00235
import Mathlib

private lemma pow_selfAdjoint {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (x : Module.End ℂ V)
    (hx : ∀ v w : V, B (x v) w = B v (x w)) (j : ℕ) :
    ∀ v w : V, B ((x ^ j) v) w = B v ((x ^ j) w) := by
  induction j with
  | zero =>
    intro v w
    simp
  | succ j ih =>
    intro v w
    calc B ((x ^ (j + 1)) v) w
        = B (x ((x ^ j) v)) w := by rw [pow_succ', Module.End.mul_apply]
      _ = B ((x ^ j) v) (x w) := hx _ _
      _ = B v ((x ^ j) (x w)) := ih _ _
      _ = B v ((x ^ (j + 1)) w) := by rw [pow_succ, Module.End.mul_apply]

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_00235.main := by
  intro n V _ _ _ hV B hB halt x hx j
  have hpow : ∀ v w : V, B ((x ^ j) v) w = B v ((x ^ j) w) := pow_selfAdjoint B x hx j
  have hle : LinearMap.range (x ^ j) ≤ B.orthogonal (LinearMap.ker (x ^ j)) := by
    rintro _ ⟨v, rfl⟩ w hw
    rw [LinearMap.mem_ker] at hw
    rw [← hpow w v, hw, map_zero, LinearMap.zero_apply]
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [LinearMap.BilinForm.finrank_orthogonal hB]
  have hrk := LinearMap.finrank_range_add_finrank_ker (x ^ j)
  omega
