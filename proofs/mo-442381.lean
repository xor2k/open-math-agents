import OMAStatements.S_mo_442381
import Mathlib

namespace OMA.S_mo_442381

private def chartRep (v : Fin 3 → ℝ) : {x : Fin 4 → ℝ // x ≠ 0} :=
  ⟨Fin.snoc v 1, by
    intro h
    have hlast := congrFun h (Fin.last 3)
    change (Fin.snoc v 1 : Fin 4 → ℝ) (Fin.last 3) = 0 at hlast
    rw [Fin.snoc_last] at hlast
    exact one_ne_zero hlast⟩

private def chart (v : Fin 3 → ℝ) : RP3 :=
  Quotient.mk projSetoid (chartRep v)

private theorem chart_continuous : Continuous chart := by
  refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using
      (continuous_const : Continuous (fun _ : Fin 3 → ℝ => (1 : ℝ)))
  · simpa only [Fin.snoc_castSucc] using
      (continuous_apply j : Continuous (fun v : Fin 3 → ℝ => v j))

private theorem chart_range : Set.range chart = RP2Subᶜ := by
  apply Set.Subset.antisymm
  · rintro p ⟨v, rfl⟩ ⟨x, hx, heq⟩
    have h : projSetoid.r (chartRep v) x := Quotient.exact heq
    obtain ⟨c, _, h⟩ := h
    have hlast := congrFun h (Fin.last 3)
    have hz : x.val (Fin.last 3) = 0 := hx
    change (Fin.snoc v 1 : Fin 4 → ℝ) (Fin.last 3) = c * x.val (Fin.last 3) at hlast
    rw [Fin.snoc_last, hz, mul_zero] at hlast
    exact one_ne_zero hlast
  · intro p
    refine Quotient.inductionOn p ?_
    intro x hx
    have hn : x.val (Fin.last 3) ≠ 0 := by
      intro hz
      exact hx ⟨x, hz, rfl⟩
    refine ⟨fun i => (x.val (Fin.last 3))⁻¹ * x.val i.castSucc, ?_⟩
    apply Quotient.sound
    refine ⟨(x.val (Fin.last 3))⁻¹, inv_ne_zero hn, ?_⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [chartRep, Fin.snoc_last, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hn]
    · simp [chartRep, Pi.smul_apply]

end OMA.S_mo_442381

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442381.main) := by
  intro h
  apply h
  rw [← OMA.S_mo_442381.chart_range, ← Set.image_univ]
  exact isConnected_univ.image _ OMA.S_mo_442381.chart_continuous.continuousOn
