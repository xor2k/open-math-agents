import OMAStatements.S_mo_177963
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_177963.main := by
  intro G Q V _ _ _ p π hπ hdiv hp χ hχ
  have h1 : χ 1 = 0 := by
    have h := hχ 1 1
    rw [mul_one] at h
    exact left_eq_add.mp h
  have hpow : ∀ (h : G) (n : ℕ), χ (h ^ n) = n • χ h := by
    intro h n
    induction n with
    | zero => rw [pow_zero, h1, zero_nsmul]
    | succ n ih => rw [pow_succ, hχ, ih, succ_nsmul]
  have key : ∀ a b, π a = π b → χ a = χ b := by
    intro a b hab
    obtain ⟨h, hh⟩ := hdiv (a * b⁻¹) (by rw [map_mul, map_inv, hab, mul_inv_cancel])
    have h0 : χ (a * b⁻¹) = 0 := by rw [← hh, hpow, hp]
    have h2 := hχ (a * b⁻¹) b
    rwa [inv_mul_cancel_right, h0, zero_add] at h2
  choose s hs using hπ
  refine ⟨fun q => χ (s q), ⟨fun x y => ?_, fun g => key _ _ (hs _)⟩, ?_⟩
  · change χ (s (x * y)) = χ (s x) + χ (s y)
    rw [← hχ]
    exact key _ _ (by rw [map_mul, hs, hs, hs])
  · rintro φ ⟨_, hφ⟩
    funext q
    change φ q = χ (s q)
    rw [← hφ, hs]
