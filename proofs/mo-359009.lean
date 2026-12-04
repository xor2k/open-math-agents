import OMAStatements.S_mo_359009
open OMA.S_mo_359009

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_359009.main := by
  intro H K X _ _ _ _ _ _ p fiber psi h₁ h₂
  have heval : Function.Injective (Module.Dual.eval ℝ H) := by
    first
    | exact Module.Dual.eval_injective
    | exact Module.Dual.eval_injective ℝ H
    | exact?
  have hdual : Function.Surjective p.dualMap ↔ Function.Injective p := by
    first
    | exact LinearMap.dualMap_surjective_iff
    | exact LinearMap.dualMap_surjective_iff p
    | exact?
  have hfiber : fiber = 0 ↔ Function.Surjective p.dualMap := by
    constructor
    · rintro rfl d
      apply (h₁ d).mp
      simp
    · intro hs
      apply heval
      ext d
      rw [map_zero, LinearMap.zero_apply]
      exact (h₁ d).mpr (hs d)
  have heuler : Function.Surjective p.dualMap ↔ psi 1 ≠ 0 := by
    constructor
    · intro hs hpsi
      obtain ⟨d, hd⟩ := (h₂ 1).mp hpsi
      exact one_ne_zero (hd.symm.trans ((h₁ d).mpr (hs d)))
    · intro hpsi d
      apply (h₁ d).mp
      let r := (Module.Dual.eval ℝ H) fiber d
      have hz : psi r = 0 := (h₂ r).mpr ⟨d, rfl⟩
      have hm : psi r = r • psi 1 := calc
        psi r = psi (r • (1 : ℝ)) := by simp
        _ = r • psi 1 := psi.map_smul r 1
      exact (smul_eq_zero.mp (hm.symm.trans hz)).resolve_right hpsi
  exact ⟨hfiber, heuler, hfiber.trans hdual⟩
