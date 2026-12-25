import OMAStatements.S_mo_510414
import Mathlib

open OMA.S_mo_510414

theorem OMA.solution : type_of% @OMA.S_mo_510414.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Conjugacy equivariance of Fix(f)
    intro G X _ _ f g
    ext x
    constructor
    · intro hx
      refine ⟨g⁻¹ • x, ?_, by simp⟩
      have := congr_arg (fun y => g⁻¹ • y) hx
      simpa [mul_smul] using this
    · rintro ⟨y, hy, rfl⟩
      change f • y = y at hy
      simp [mul_smul, hy]
  · -- (2) Stabilizer subgroup closure
    intro G X _ _ x
    refine ⟨one_smul G x, fun a b ha hb => ⟨by rw [mul_smul, hb, ha], ?_⟩⟩
    have := congr_arg (fun y => a⁻¹ • y) ha
    simpa using this.symm
  · -- (3) Orientation homomorphism kernel is normal, contains all squares, index | 2
    intro G _ sgn
    refine ⟨MonoidHom.normal_ker sgn, fun f => ?_, ?_⟩
    · change sgn (f ^ 2) = 1
      rw [map_pow]
      rcases Int.units_eq_one_or (sgn f) with h | h <;> simp [h]
    · have hcard : Fintype.card ℤˣ = 2 := by decide
      rw [Subgroup.index_ker]
      have hdvd := Subgroup.card_subgroup_dvd_card sgn.range
      have h1 : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card, hcard]
      rwa [h1] at hdvd
  · -- (4) Positive translation length implies Fix(f^m) = empty for all m >= 1
    intro X _ f x₀ c hiso hc hlb m hm x hfix
    have hiter_iso : ∀ n : ℕ, ∀ a b : X, dist (f^[n] a) (f^[n] b) = dist a b := by
      intro n a b
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hiso, ih]
    have hfix_mul : ∀ k : ℕ, f^[k * m] x = x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show (k + 1) * m = m + k * m by ring, Function.iterate_add_apply, ih, hfix]
    have hbd : ∀ k : ℕ, 1 ≤ k → c * ((k * m : ℕ) : ℝ) ≤ 2 * dist x₀ x := fun k hk => by
      have hkm : 1 ≤ k * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc c * ((k * m : ℕ) : ℝ)
          ≤ dist x₀ (f^[k * m] x₀) := hlb (k * m) hkm
        _ ≤ dist x₀ x + dist x (f^[k * m] x₀) := dist_triangle _ _ _
        _ = dist x₀ x + dist (f^[k * m] x) (f^[k * m] x₀) := by rw [hfix_mul k]
        _ = dist x₀ x + dist x x₀ := by rw [hiter_iso]
        _ = 2 * dist x₀ x := by rw [dist_comm x x₀]; ring
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * dist x₀ x / c + 1)
    have hk1 : 1 ≤ k := by
      have : (0 : ℝ) ≤ 2 * dist x₀ x / c := div_nonneg (by linarith [dist_nonneg (x := x₀) (y := x)]) hc.le
      exact_mod_cast (by linarith : (1 : ℝ) ≤ (k : ℝ))
    have hmul_le : (k : ℝ) ≤ ((k * m : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right k (by omega)
    have h1 := hbd k hk1
    have h2 : 2 * dist x₀ x < c * (k : ℝ) := by
      have := (div_lt_iff₀ hc).mp (by linarith : 2 * dist x₀ x / c < (k : ℝ))
      linarith
    nlinarith
