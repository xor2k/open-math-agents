import OMAStatements.S_mo_396623
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_396623.main := by
  intro E _ _ _ f g φ D x t hφ0 hD hinv hx hint
  let F : ℝ → E := fun s => φ (x s, t - s)
  let F' : ℝ → E := fun s => D (x s, t - s) (g (x s), 0)
  have hF : ∀ s ∈ Set.uIcc 0 t, HasDerivAt F (F' s) s := by
    intro s hs
    have hxs : HasDerivAt x (f (x s) + g (x s)) s := hx s hs
    have hts : HasDerivAt (fun s => t - s) (-1 : ℝ) s :=
      (hasDerivAt_id s).const_sub t
    have hpair : HasDerivAt (fun s => (x s, t - s)) (f (x s) + g (x s), (-1 : ℝ)) s :=
      hxs.prodMk hts
    have hcomp : HasDerivAt F (D (x s, t - s) (f (x s) + g (x s), (-1 : ℝ))) s :=
      (hD (x s, t - s)).comp_hasDerivAt s hpair
    have heq : D (x s, t - s) (f (x s) + g (x s), (-1 : ℝ)) = F' s := by
      have hdecomp : (f (x s) + g (x s), (-1 : ℝ)) =
          (f (x s), (0 : ℝ)) + (g (x s), (0 : ℝ)) - (0, (1 : ℝ)) := by
        ext <;> simp
      rw [hdecomp, map_sub, map_add, hinv (x s) (t - s)]
      abel
    rwa [heq] at hcomp
  have hint_eq : (∫ s in (0 : ℝ)..t, F' s) = F t - F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s hs
      exact hF s hs
    · exact hint
  have hFt : F t = x t := by
    simp [F, hφ0]
  have hF0 : F 0 = φ (x 0, t) := by
    simp [F]
  rw [hFt, hF0] at hint_eq
  rw [hint_eq]
  abel
