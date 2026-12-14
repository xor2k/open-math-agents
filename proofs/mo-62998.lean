import OMAStatements.S_mo_62998

open scoped Manifold ContDiff
open OMA.S_mo_62998

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62998.main) := by
  intro h
  let E := Fin 0 → ℝ
  letI : Group E := inferInstanceAs (Group (Multiplicative E))
  have hm (f : E × E → E) : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ f := by
    rw [Subsingleton.elim f (fun _ => (0 : E))]
    exact contMDiff_const
  have hi (f : E → E) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f := by
    rw [Subsingleton.elim f (fun _ => (0 : E))]
    exact contMDiff_const
  letI : LieGroup 𝓘(ℝ, E) ∞ E := {
    contMDiff_mul := hm _
    contMDiff_inv := hi _ }
  obtain ⟨α, _, hc, hu⟩ := h E E 0 (by intros; rfl)
    (by intro u hn; exact (hn (show u = 0 from @Subsingleton.elim E _ _ _)).elim)
    (by intros; simp)
  have he (γ : Form E E 3) : Exact γ := by
    refine ⟨0, ?_, ?_⟩
    · intro p
      rw [show inChart (0 : Form E E 2) p = fun _ => inChart (0 : Form E E 2) p 0 by
        funext y
        rw [Subsingleton.elim y (0 : E)]]
      exact contDiffOn_const
    · intro p y _
      have hz (f : E [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin 3 → E) : f v = 0 :=
        f.map_eq_zero_of_eq v (i := 0) (j := 1) (Subsingleton.elim _ _) (by decide)
      ext v
      exact (hz _ v).trans (hz _ v).symm
  exact zero_ne_one ((hu α hc).unique (he (α - (0 : ℝ) • α)) (he (α - (1 : ℝ) • α)))
