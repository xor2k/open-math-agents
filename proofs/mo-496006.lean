import OMAStatements.S_mo_496006
import Mathlib

open OMA.S_mo_496006

lemma det_zero_dim (m : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hm : m = 0) : S.det = 1 := by
  subst hm
  simp

lemma det_one_dim (m : ℕ) (C : Matrix (Fin m) (Fin m) ℝ) (hm : m = 1)
    (hC : ∀ i j : Fin m, i.val = 0 → j.val = 0 → C i j = 1) : C.det = 1 := by
  subst hm
  rw [Matrix.det_fin_one]
  exact hC 0 0 rfl rfl

lemma g_one_half : g 1 (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) := by
  unfold g
  have hc : (cosineMatrix 1 (1 / 2 : ℝ)).det = 1 := by
    apply det_one_dim ((1 + 1) / 2) (cosineMatrix 1 (1 / 2 : ℝ)) rfl
    intro i j hi hj
    simp [cosineMatrix, hi, hj]
  have hs : (sineMatrix 1 (1 / 2 : ℝ)).det = 1 :=
    det_zero_dim ((1 - 1) / 2) (sineMatrix 1 (1 / 2 : ℝ)) rfl
  rw [hc, hs]
  norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496006.main) := by
  intro h
  have h1 : 0 < (1 : ℕ) := Nat.zero_lt_one
  have hodd : Odd (1 : ℕ) := odd_one
  have hiff := (h 1 h1 hodd).2.2 (1 / 2 : ℝ) 1 (Or.inl rfl)
  rcases hiff.mp g_one_half with ⟨k, hk, _⟩
  have hk2 : (2 : ℝ) * (k : ℝ) = 1 := by linarith
  have hk3 : (2 * k : ℤ) = 1 := by exact_mod_cast hk2
  omega
