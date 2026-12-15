import OMAStatements.S_mo_290654
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

namespace OMA.S_mo_290654.Helper

open Polynomial

private lemma ratPow_eq_pow (x : ℚ) (n : ℕ) : ratPow x n = x ^ n := by
  induction n with
  | zero => simp [ratPow]
  | succ n ih => simp [ratPow, pow_succ, ih]

private lemma frobGenus_singleton (θ : ℚ) (g : ℕ) :
    frobGenus [θ] g = θ * θ⁻¹ ^ g := by
  simp [frobGenus, ratSum, ratPow_eq_pow]

private lemma frobGenus_half_inj :
    Function.Injective (frobGenus [(1 / 2 : ℚ)]) := by
  intro g₁ g₂ h
  simp only [frobGenus_singleton] at h
  have h1 : (1 / 2 : ℚ) ≠ 0 := by norm_num
  have h2 : ((1 / 2 : ℚ)⁻¹) ^ g₁ = ((1 / 2 : ℚ)⁻¹) ^ g₂ := mul_left_cancel₀ h1 h
  have h3 : (1 / 2 : ℚ)⁻¹ = (2 : ℚ) := by norm_num
  rw [h3] at h2
  have h4 : ((2 ^ g₁ : ℕ) : ℚ) = ((2 ^ g₂ : ℕ) : ℚ) := by
    simpa [Nat.cast_pow] using h2
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.cast_injective h4)

private lemma ratSum_replicate_one (k : ℕ) :
    ratSum (List.replicate k (1 : ℚ)) = (k : ℚ) := by
  induction k with
  | zero => simp [ratSum]
  | succ k ih => simp [List.replicate_succ, ratSum, ih, add_comm]

private lemma frobGenus_half_replicate_one (k g : ℕ) :
    frobGenus ((1 / 2 : ℚ) :: List.replicate k 1) g =
      frobGenus [(1 / 2 : ℚ)] g + (k : ℚ) := by
  simp [frobGenus, ratSum, List.map_replicate, ratPow_eq_pow, ratSum_replicate_one]

private noncomputable def polyOf : List ℕ → Polynomial ℚ
  | [] => 1
  | g :: gs => (X + C (frobGenus [1 / 2] g)) * polyOf gs

private lemma surface_cons (w : List ℚ) (g : ℕ) (gs : List ℕ) :
    frobSurface w (g :: gs) = frobGenus w g * frobSurface w gs := by
  simp [frobSurface, ratProd]

private lemma eval_polyOf (M : List ℕ) (k : ℕ) :
    (polyOf M).eval (k : ℚ) =
      frobSurface ((1 / 2 : ℚ) :: List.replicate k 1) M := by
  induction M with
  | nil => simp [polyOf, frobSurface, ratProd]
  | cons g gs ih =>
    rw [polyOf, eval_mul, eval_add, eval_X, eval_C, ih, surface_cons,
      frobGenus_half_replicate_one, add_comm]

private lemma polyOf_ne_zero (M : List ℕ) : polyOf M ≠ 0 := by
  induction M with
  | nil => simp [polyOf]
  | cons g gs ih =>
    rw [polyOf]
    exact mul_ne_zero (monic_X_add_C _).ne_zero ih

private lemma roots_polyOf (M : List ℕ) :
    (polyOf M).roots = (M.map (fun g => -frobGenus [1 / 2] g) : Multiset ℚ) := by
  induction M with
  | nil => simp [polyOf]
  | cons g gs ih =>
    rw [polyOf, roots_mul (mul_ne_zero (monic_X_add_C _).ne_zero (polyOf_ne_zero gs)),
      roots_X_add_C, ih]
    simp

private lemma count_eq_roots_count (M : List ℕ) (g : ℕ) :
    (polyOf M).roots.count (-frobGenus [1 / 2] g) = M.count g := by
  rw [roots_polyOf, Multiset.coe_count]
  exact List.count_map_of_injective M _ (neg_injective.comp frobGenus_half_inj) g

end OMA.S_mo_290654.Helper

open OMA.S_mo_290654 OMA.S_mo_290654.Helper

theorem OMA.solution : type_of% @OMA.S_mo_290654.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨1 / 2, by norm_num, ?_⟩
    intro g₁ g₂ h
    exact frobGenus_half_inj h
  · intro θ _
    simp only [frobSurface, frobGenus, ratProd, ratSum, ratPow, List.map]
    ring
  · intro M₁ M₂ hM g
    have hpoly : polyOf M₁ = polyOf M₂ := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
      rintro _ ⟨k, rfl⟩
      change (polyOf M₁).eval (k : ℚ) = (polyOf M₂).eval (k : ℚ)
      rw [eval_polyOf, eval_polyOf]
      apply hM
      intro θ hθ
      simp only [List.mem_cons, List.mem_replicate] at hθ
      rcases hθ with rfl | ⟨_, rfl⟩ <;> norm_num
    rw [← count_eq_roots_count M₁ g, ← count_eq_roots_count M₂ g, hpoly]
