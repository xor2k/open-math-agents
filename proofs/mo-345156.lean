import OMAStatements.S_mo_345156
import Mathlib

open OMA.S_mo_345156

lemma hasDerivAt_congr_eq {g₁ g₂ : ℝ → ℝ} {d₁ d₂ x : ℝ}
    (h : HasDerivAt g₁ d₁ x) (hg : g₁ = g₂) (hd : d₁ = d₂) :
    HasDerivAt g₂ d₂ x := by
  rw [← hg, ← hd]
  exact h

lemma hasDerivAt_fx (x y : ℝ) :
    HasDerivAt (fun t => f (t, y)) (4 * x * (x ^ 2 + y ^ 2)) x := by
  have ht : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have htt : HasDerivAt (fun t : ℝ => t * t) _ x := ht.mul ht
  have hy : HasDerivAt (fun _ : ℝ => y ^ 2) 0 x := hasDerivAt_const _ _
  have hsum : HasDerivAt (fun t : ℝ => t * t + y ^ 2) _ x := htt.add hy
  have hprod : HasDerivAt (fun t : ℝ => (t * t + y ^ 2) * (t * t + y ^ 2)) _ x := hsum.mul hsum
  exact hasDerivAt_congr_eq hprod (by ext t; dsimp [f]; ring) (by ring)

lemma hasDerivAt_fy (x y : ℝ) :
    HasDerivAt (fun t => f (x, t)) (4 * y * (x ^ 2 + y ^ 2)) y := by
  have ht : HasDerivAt (fun t : ℝ => t) 1 y := hasDerivAt_id y
  have htt : HasDerivAt (fun t : ℝ => t * t) _ y := ht.mul ht
  have hx : HasDerivAt (fun _ : ℝ => x ^ 2) 0 y := hasDerivAt_const _ _
  have hsum : HasDerivAt (fun t : ℝ => x ^ 2 + t * t) _ y := hx.add htt
  have hprod : HasDerivAt (fun t : ℝ => (x ^ 2 + t * t) * (x ^ 2 + t * t)) _ y := hsum.mul hsum
  exact hasDerivAt_congr_eq hprod (by ext t; dsimp [f]; ring) (by ring)

lemma f_eq_zero_iff (x y : ℝ) : f (x, y) = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    dsimp [f] at h
    have h1 : (x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2) = 0 := by
      have hsq : (x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2) = (x ^ 2 + y ^ 2) ^ 2 := by ring
      rw [hsq, h]
    have h2 : x ^ 2 + y ^ 2 = 0 := by
      rcases mul_eq_zero.mp h1 with h2 | h2 <;> exact h2
    have hx2 : x * x = 0 := by
      have := sq_nonneg x
      have := sq_nonneg y
      have : x * x = x ^ 2 := by ring
      linarith
    have hy2 : y * y = 0 := by
      have := sq_nonneg x
      have := sq_nonneg y
      have : y * y = y ^ 2 := by ring
      linarith
    refine ⟨?_, ?_⟩
    · rcases mul_eq_zero.mp hx2 with hx | hx <;> exact hx
    · rcases mul_eq_zero.mp hy2 with hy | hy <;> exact hy
  · rintro ⟨rfl, rfl⟩
    dsimp [f]
    ring

lemma hasDerivAt_four_cube_zero :
    HasDerivAt (fun x : ℝ => 4 * x * (x * x)) 0 0 := by
  have ht : HasDerivAt (fun x : ℝ => x) 1 0 := hasDerivAt_id 0
  have h4 : HasDerivAt (fun _ : ℝ => (4 : ℝ)) 0 0 := hasDerivAt_const _ _
  have h4x : HasDerivAt (fun x : ℝ => 4 * x) _ 0 := h4.mul ht
  have hxx : HasDerivAt (fun x : ℝ => x * x) _ 0 := ht.mul ht
  have hcub : HasDerivAt (fun x : ℝ => 4 * x * (x * x)) _ 0 := h4x.mul hxx
  exact hasDerivAt_congr_eq hcub rfl (by ring)

theorem OMA.solution : type_of% @OMA.S_mo_345156.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show f = fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) ^ 2 from rfl]
    exact ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).pow 2
  · intro x y
    exact ⟨hasDerivAt_fx x y, hasDerivAt_fy x y⟩
  · intro x y
    refine ⟨?_, f_eq_zero_iff x y, ?_, ?_⟩
    · dsimp [f]
      exact sq_nonneg (x ^ 2 + y ^ 2)
    · intro hle
      dsimp [f]
      have hu0 : 0 ≤ x ^ 2 + y ^ 2 := by
        have := sq_nonneg x
        have := sq_nonneg y
        linarith
      have hprod : 0 ≤ (1 - (x ^ 2 + y ^ 2)) * (1 + (x ^ 2 + y ^ 2)) :=
        mul_nonneg (by linarith) (by linarith)
      have hid : (1 - (x ^ 2 + y ^ 2)) * (1 + (x ^ 2 + y ^ 2)) = 1 - (x ^ 2 + y ^ 2) ^ 2 := by
        ring
      linarith
    · intro heq
      dsimp [f]
      rw [heq]
      ring
  · intro x y
    constructor
    · rintro ⟨hx0, hy0⟩
      have hf4 : 4 * f (x, y) = 0 := by
        dsimp [f]
        have hid : 4 * (x ^ 2 + y ^ 2) ^ 2 =
            x * (4 * x * (x ^ 2 + y ^ 2)) + y * (4 * y * (x ^ 2 + y ^ 2)) := by ring
        rw [hid, hx0, hy0]
        ring
      have hf0 : f (x, y) = 0 := by linarith
      exact (f_eq_zero_iff x y).mp hf0
    · rintro ⟨rfl, rfl⟩
      constructor <;> ring
  · have h5 : (fun x => deriv (fun t => f (t, 0)) x) = fun x : ℝ => 4 * x * (x * x) := by
      ext x
      rw [(hasDerivAt_fx x 0).deriv]
      ring
    rw [h5]
    exact hasDerivAt_four_cube_zero.deriv
  · have h6 : (fun y => deriv (fun t => f (0, t)) y) = fun y : ℝ => 4 * y * (y * y) := by
      ext y
      rw [(hasDerivAt_fy 0 y).deriv]
      ring
    rw [h6]
    exact hasDerivAt_four_cube_zero.deriv
