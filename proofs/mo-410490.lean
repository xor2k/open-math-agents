import OMAStatements.S_mo_410490
import Mathlib

namespace OMA.P_mo_410490

open OMA.S_mo_410490

/-- The denominators are nonzero: `T ^ k ≠ T` for `k ≥ 2`. -/
lemma X_pow_ne (k : ℕ) (hk : 2 ≤ k) :
    (RatFunc.X : RatFunc (ZMod 2)) ^ k - RatFunc.X ≠ 0 := by
  intro h
  rw [sub_eq_zero, ← RatFunc.algebraMap_X, ← map_pow] at h
  have h' := RatFunc.algebraMap_injective (ZMod 2) h
  have := congrArg Polynomial.natDegree h'
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at this
  omega

/-- The coefficients of the exponential of `ρ_T = T + τ ^ 2` over `F_2(T)`. -/
noncomputable def cc : ℕ → RatFunc (ZMod 2)
  | 0 => 1
  | 1 => 0
  | (n + 2) => cc n ^ 4 / (RatFunc.X ^ (2 ^ (n + 2)) - RatFunc.X)

noncomputable def gg (i : ℕ) : RatFunc (ZMod 2) := if i = 2 then 1 else 0

lemma cc_odd (m : ℕ) : cc (2 * m + 1) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring]
    simp only [cc, ih]
    simp

lemma isExp : IsExpCoeffs (ZMod 2) 2 gg cc := by
  refine ⟨rfl, ?_⟩
  intro n
  rw [ZMod.card]
  match n with
  | 0 => simp [cc]
  | 1 => simp [cc, gg]
  | (n + 2) =>
    rw [show min 2 (n + 2) = 2 by omega]
    have hD := X_pow_ne (2 ^ (n + 2)) (by
      have : 4 ≤ 2 ^ (n + 2) := by
        rw [pow_succ, pow_succ]; have := Nat.one_le_two_pow (n := n); omega
      omega)
    have hs : ∑ i ∈ Finset.Icc 1 2, gg i * cc (n + 2 - i) ^ (2 ^ i) = cc n ^ 4 := by
      rw [show Finset.Icc 1 2 = {1, 2} by rfl]
      simp [gg]
    rw [hs]
    show cc n ^ 4 / (RatFunc.X ^ (2 ^ (n + 2)) - RatFunc.X) * RatFunc.X ^ (2 ^ (n + 2)) =
      RatFunc.X * (cc n ^ 4 / (RatFunc.X ^ (2 ^ (n + 2)) - RatFunc.X)) + cc n ^ 4
    field_simp
    ring

end OMA.P_mo_410490

theorem OMA.solution : type_of% @OMA.S_mo_410490.main := by
  refine ⟨ZMod 2, inferInstance, inferInstance, 2, OMA.P_mo_410490.gg, OMA.P_mo_410490.cc,
    by norm_num, by simp [OMA.P_mo_410490.gg], OMA.P_mo_410490.isExp, ?_⟩
  apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => 2 * m + 1)
  · intro a b h; simp at h; omega
  · intro m; exact OMA.P_mo_410490.cc_odd m
