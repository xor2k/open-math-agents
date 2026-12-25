import OMAStatements.S_mo_129778
import Mathlib

open OMA.S_mo_129778

theorem OMA.solution : type_of% @OMA.S_mo_129778.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ W₁ Q _ _ _ _ hPW hPQ p hsurj
    obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hsurj
    have hps : ∀ q : Q, p (s q) = q := fun q => LinearMap.congr_fun hs q
    let e : W₁ ≃ₗ[R] (LinearMap.ker p × Q) :=
      { toFun := fun w =>
          (⟨w - s (p w), by rw [LinearMap.mem_ker, map_sub, hps, sub_self]⟩, p w)
        invFun := fun q => q.1.1 + s q.2
        map_add' := fun u v => by ext <;> simp [map_add] <;> abel
        map_smul' := fun c w => by ext <;> simp [map_smul, smul_sub]
        left_inv := fun w => by simp
        right_inv := fun ⟨⟨a, ha⟩, b⟩ => by
          rw [LinearMap.mem_ker] at ha
          ext
          · simp [map_add, ha, hps]
          · simp [map_add, ha, hps] }
    have hPker : Module.Projective R (LinearMap.ker p) :=
      Module.Projective.of_split
        (e.symm.toLinearMap.comp (LinearMap.inl R (LinearMap.ker p) Q))
        ((LinearMap.fst R (LinearMap.ker p) Q).comp e.toLinearMap)
        (LinearMap.ext fun x => by simp)
    exact ⟨⟨s, hs⟩, ⟨e⟩, hPker⟩
  · intro k _ W₁ Q _ _ _ _ _ p hsurj
    have hrn := LinearMap.finrank_range_add_finrank_ker p
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
    omega
  · intro g n hst
    unfold IsStableCurve at hst
    unfold logCanDeg
    refine ⟨?_, ?_⟩
    · by_cases hg : g = 0
      · subst hg; omega
      · by_cases hg1 : g = 1
        · subst hg1; omega
        · omega
    · by_cases hg : g = 0
      · subst hg; omega
      · by_cases hg1 : g = 1
        · subst hg1; omega
        · omega
  · unfold IsStableCurve logCanDeg; omega
