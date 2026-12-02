import OMAStatements.S_arxiv_2109_14504
import Mathlib

open scoped NNReal ENNReal

namespace OMA.S_arxiv_2109_14504

theorem sol : ∀ (m n : ℕ) (K : Set (V m)) (N : V m →ₗ[ℝ] V n)
    (q : V m → ℝ≥0) (CK CX : ℝ≥0),
    2 ≤ CK → 0 < CX →
    (∀ x ∈ K, -x ∈ K) →
    (∀ x ∈ K, ∀ y ∈ K, ∃ z ∈ K, x + y = (CK : ℝ) • z) →
    (∀ x, q x = 0 ↔ x = 0) →
    (∀ (a : ℝ) x, q (a • x) = ‖a‖₊ * q x) →
    (∀ x y, q (x + y) ≤ CX * (q x + q y)) →
    (CX : ℝ≥0∞)⁻¹ * sectionRadius K N q ≤ recoveryError K N q ∧
      recoveryError K N q ≤ (CK : ℝ≥0∞) * sectionRadius K N q := by
  intro m n K N q CK CX hCK hCX hsym hadd hq0 hhom hqt
  have hneg : ∀ x, q (-x) = q x := by
    intro x
    have := hhom (-1) x
    simpa using this
  constructor
  · unfold recoveryError
    refine le_iInf fun φ => ?_
    set E := ⨆ (x : V m) (_ : x ∈ K), (q (x - φ (N x)) : ℝ≥0∞) with hE
    have hCX0 : (CX : ℝ≥0∞) ≠ 0 := by exact_mod_cast hCX.ne'
    have h1 : sectionRadius K N q ≤ CX * E := by
      unfold sectionRadius
      refine iSup₂_le fun x hx => ?_
      obtain ⟨hxK, hxk⟩ := hx
      have hxk' : N x = 0 := hxk
      have hnk : -x ∈ K := hsym x hxK
      have e1 : (q (x - φ (N x)) : ℝ≥0∞) ≤ E := le_iSup₂ (f := fun x (_ : x ∈ K) => (q (x - φ (N x)) : ℝ≥0∞)) x hxK
      have e2 : (q (-x - φ (N (-x))) : ℝ≥0∞) ≤ E := le_iSup₂ (f := fun x (_ : x ∈ K) => (q (x - φ (N x)) : ℝ≥0∞)) (-x) hnk
      have hN2 : N (-x) = 0 := by simp [hxk']
      rw [hN2] at e2
      rw [hxk'] at e1
      set p := φ 0
      have key : q ((2:ℝ) • x) ≤ CX * (q (x - p) + q (p + x)) := by
        have := hqt (x - p) (p + x)
        have h : x - p + (p + x) = (2:ℝ) • x := by rw [two_smul]; abel
        rwa [h] at this
      have hpx : q (p + x) = q (-x - p) := by
        rw [← hneg]; congr 1; abel
      rw [hpx] at key
      have h2 : q ((2:ℝ) • x) = 2 * q x := by
        rw [hhom]; simp
      rw [h2] at key
      have key' : (2:ℝ≥0∞) * q x ≤ 2 * (CX * E) := by
        calc (2:ℝ≥0∞) * q x = ((2 * q x : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
          _ ≤ ((CX * (q (x - p) + q (-x - p)) : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast key
          _ = CX * ((q (x - p) : ℝ≥0∞) + q (-x - p)) := by push_cast; rfl
          _ ≤ CX * (E + E) := by gcongr
          _ = 2 * (CX * E) := by rw [← two_mul]; ring
      have := (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).1 key'
      exact this
    calc (CX : ℝ≥0∞)⁻¹ * sectionRadius K N q ≤ (CX : ℝ≥0∞)⁻¹ * (CX * E) := by gcongr
      _ = E := ENNReal.inv_mul_cancel_left hCX0 ENNReal.coe_ne_top
  · unfold recoveryError
    classical
    let φ : V n → V m := fun y => if h : ∃ x ∈ K, N x = y then h.choose else 0
    refine iInf_le_of_le φ ?_
    refine iSup₂_le fun x hx => ?_
    have hex : ∃ x' ∈ K, N x' = N x := ⟨x, hx, rfl⟩
    have hφ : φ (N x) = hex.choose := by simp only [φ]; rw [dif_pos hex]
    obtain ⟨hx'K, hx'N⟩ := hex.choose_spec
    rw [hφ]
    set x' := hex.choose
    obtain ⟨z, hzK, hz⟩ := hadd x hx (-x') (hsym _ hx'K)
    have hCK0 : (CK : ℝ) ≠ 0 := by
      have : (2:ℝ) ≤ CK := by exact_mod_cast hCK
      linarith
    have hzk : z ∈ (N.ker : Set (V m)) := by
      have : N ((CK:ℝ) • z) = 0 := by
        rw [← hz]; simp [hx'N]
      rw [map_smul] at this
      rcases smul_eq_zero.1 this with h | h
      · exact absurd h hCK0
      · exact h
    have : x - x' = (CK:ℝ) • z := by rw [← hz]; abel
    rw [this, hhom]
    have hle : (q z : ℝ≥0∞) ≤ sectionRadius K N q :=
      le_iSup₂ (f := fun x (_ : x ∈ K ∩ (N.ker : Set (V m))) => (q x : ℝ≥0∞)) z ⟨hzK, hzk⟩
    have : ((‖(CK:ℝ)‖₊ * q z : ℝ≥0) : ℝ≥0∞) = CK * q z := by
      simp
    rw [this]
    gcongr

end OMA.S_arxiv_2109_14504

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_14504.main := OMA.S_arxiv_2109_14504.sol
