import OMAStatements.S_mo_244110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_244110.main := by
  refine ⟨by decide, ?_, ?_⟩
  · intro R X _ _ _ σ h2 hσ x
    obtain ⟨u, hu⟩ := h2
    have h2u : (u : R) = 2 := hu
    have hinv : (↑u⁻¹ : R) * 2 = 1 := by rw [← h2u]; exact Units.inv_mul u
    have hσx : σ (σ x) = x := congrArg (fun f : X →ₗ[R] X ↦ f x) hσ
    let xp : X := (↑u⁻¹ : R) • (x + σ x)
    let xm : X := (↑u⁻¹ : R) • (x - σ x)
    refine ⟨(xp, xm), ⟨?_, ?_, ?_⟩, ?_⟩
    · dsimp only [xp, xm]
      rw [← smul_add, show x + σ x + (x - σ x) = (2 : R) • x by rw [two_smul]; abel,
        smul_smul, hinv, one_smul]
    · dsimp only [xp]
      rw [map_smul, map_add, hσx, add_comm]
    · dsimp only [xm]
      rw [map_smul, map_sub, hσx, ← smul_neg, neg_sub]
    · rintro ⟨w1, w2⟩ ⟨hadd, hw1, hw2⟩
      have hsx : σ x = w1 - w2 := by
        rw [hadd, map_add, hw1, hw2, sub_eq_add_neg]
      have h1 : x + σ x = (2 : R) • w1 := by
        rw [hsx, hadd, two_smul]; dsimp only; abel
      have h2' : x - σ x = (2 : R) • w2 := by
        rw [hsx, hadd, two_smul]; dsimp only; abel
      exact Prod.ext
        (by dsimp only [xp]; rw [h1, smul_smul, hinv, one_smul])
        (by dsimp only [xm]; rw [h2', smul_smul, hinv, one_smul])
  · intro F X _ _ _ _ σ h2 hσ
    let P := LinearMap.ker (σ - LinearMap.id)
    let M := LinearMap.ker (σ + LinearMap.id)
    have hcompl : IsCompl P M := by
      constructor
      · rw [disjoint_iff]
        ext x
        simp only [Submodule.mem_inf, P, M, LinearMap.mem_ker, LinearMap.sub_apply,
          LinearMap.add_apply, LinearMap.id_apply, sub_eq_zero, add_eq_zero_iff_eq_neg,
          Submodule.mem_bot]
        constructor
        · rintro ⟨hp, hm⟩
          have h2x : (2 : F) • x = 0 := by
            rw [two_smul]
            calc x + x = σ x + x := by rw [hp]
              _ = -x + x := by rw [hm]
              _ = 0 := neg_add_cancel x
          exact (smul_eq_zero.mp h2x).resolve_left h2
        · intro hx; subst hx; simp
      · rw [codisjoint_iff]
        ext x
        simp only [Submodule.mem_sup, Submodule.mem_top, iff_true]
        have hσx : σ (σ x) = x := congrArg (fun f : X →ₗ[F] X ↦ f x) hσ
        have hP : (2 : F)⁻¹ • (x + σ x) ∈ P := by
          simp only [P, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
            map_smul, map_add, hσx, ← smul_sub]
          exact smul_eq_zero_of_right _ (by abel)
        have hM : (2 : F)⁻¹ • (x - σ x) ∈ M := by
          simp only [M, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
            map_smul, map_sub, hσx, ← smul_add]
          exact smul_eq_zero_of_right _ (by abel)
        have hsum : (2 : F)⁻¹ • (x + σ x) + (2 : F)⁻¹ • (x - σ x) = x := by
          rw [← smul_add, show x + σ x + (x - σ x) = (2 : F) • x by rw [two_smul]; abel,
            smul_smul, inv_mul_cancel₀ h2, one_smul]
        exact ⟨(2 : F)⁻¹ • (x + σ x), hP, (2 : F)⁻¹ • (x - σ x), hM, hsum⟩
    exact Submodule.finrank_add_eq_of_isCompl hcompl
