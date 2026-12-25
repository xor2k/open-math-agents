import OMAStatements.S_mo_229860
import Mathlib

open OMA.S_mo_229860

theorem OMA.solution : type_of% @OMA.S_mo_229860.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Algebraic Dolbeault-Dirac identities
    intro A _ db dbs hdb hdbs
    dsimp only
    have hD2 : (db + dbs) * (db + dbs) = db * dbs + dbs * db := by
      calc (db + dbs) * (db + dbs) = db * db + db * dbs + dbs * db + dbs * dbs := by noncomm_ring
        _ = db * dbs + dbs * db := by rw [hdb, hdbs]; abel
    refine ⟨hD2, ?_, ?_⟩
    · rw [hD2]
      calc (db * dbs + dbs * db) * db = db * (dbs * db) + dbs * (db * db) := by noncomm_ring
        _ = db * (dbs * db) := by rw [hdb]; noncomm_ring
        _ = (db * db) * dbs + db * (dbs * db) := by rw [hdb]; noncomm_ring
        _ = db * (db * dbs + dbs * db) := by noncomm_ring
    · rw [hD2]
      calc (db * dbs + dbs * db) * dbs = db * (dbs * dbs) + dbs * (db * dbs) := by noncomm_ring
        _ = dbs * (db * dbs) := by rw [hdbs]; noncomm_ring
        _ = dbs * (db * dbs) + (dbs * dbs) * db := by rw [hdbs]; noncomm_ring
        _ = dbs * (db * dbs + dbs * db) := by noncomm_ring
  · -- (2) Hodge-Laplacian positivity on complex inner-product space
    intro E _ _ db dbs hadj u
    have h1 : inner ℂ (db (dbs u)) u = ((‖dbs u‖ ^ 2 : ℝ) : ℂ) := by
      rw [hadj (dbs u) u, inner_self_eq_norm_sq_to_K]; simp [sq]
    have h2 : inner ℂ (dbs (db u)) u = ((‖db u‖ ^ 2 : ℝ) : ℂ) := by
      have : inner ℂ u (dbs (db u)) = inner ℂ (db u) (db u) := (hadj u (db u)).symm
      rw [← inner_conj_symm (dbs (db u)) u, this, inner_self_eq_norm_sq_to_K]; simp [sq]
    have hre : (inner ℂ (db (dbs u) + dbs (db u)) u).re = ‖dbs u‖ ^ 2 + ‖db u‖ ^ 2 := by
      rw [inner_add_left, h1, h2, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
    refine ⟨hre, ?_⟩
    rw [hre]
    constructor
    · intro h0
      have h10 : ‖dbs u‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖dbs u‖, sq_nonneg ‖db u‖]
      have h20 : ‖db u‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖dbs u‖, sq_nonneg ‖db u‖]
      exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h20), norm_eq_zero.mp (sq_eq_zero_iff.mp h10)⟩
    · rintro ⟨hdb0, hdbs0⟩; simp [hdb0, hdbs0]
  · -- (3) Finite-dimensional Fredholm index = dim V_0 - dim V_1
    intro K _ V₀ V₁ _ _ _ _ _ _ D Ds hcok
    have hrn := LinearMap.finrank_range_add_finrank_ker D
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range D)
    omega
  · -- (4) Concrete index-0 kernel-jump witness
    intro ε
    dsimp only
    by_cases hε : ε = 0
    · subst hε
      have hker : LinearMap.ker ((0 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) = ⊤ := by
        ext z; simp
      refine ⟨by rw [map_zero, sub_self], fun _ => ?_, fun h => absurd rfl h⟩
      · rw [hker, finrank_top, Module.finrank_self]
    · have hker : LinearMap.ker (ε • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) = ⊥ := by
        ext z; simp [hε]
      have hkers : LinearMap.ker (starRingEnd ℂ ε • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) = ⊥ := by
        ext z; simp [hε]
      refine ⟨by rw [hker, hkers]; simp, fun h => absurd h hε, fun _ => by rw [hker]; simp⟩
