import OMAStatements.S_mo_203055
import Mathlib

namespace OMA_Helpers

open Filter Topology

lemma key {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {X : Type} [TopologicalSpace X]
    (A : X → H →L[ℂ] H) (hA : ∀ x w, ‖A x w‖ = ‖w‖) (hA' : ∀ w, Continuous fun x => A x w)
    (c : X → H) (hc : Continuous c) : Continuous fun x => A x (c x) := by
  rw [continuous_iff_continuousAt]; intro x0
  unfold ContinuousAt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun x => ‖c x - c x0‖) (𝓝 x0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (hc.tendsto x0)
  have h2 : Tendsto (fun x => ‖A x (c x0) - A x0 (c x0)‖) (𝓝 x0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 ((hA' (c x0)).tendsto x0)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_)
    (by simpa using h1.add h2 : Tendsto (fun x => ‖c x - c x0‖ + ‖A x (c x0) - A x0 (c x0)‖) (𝓝 x0) (𝓝 0))
  calc ‖A x (c x) - A x0 (c x0)‖
      = ‖A x (c x - c x0) + (A x (c x0) - A x0 (c x0))‖ := by
        congr 1; rw [map_sub]; abel
    _ ≤ ‖A x (c x - c x0)‖ + ‖A x (c x0) - A x0 (c x0)‖ := norm_add_le _ _
    _ = ‖c x - c x0‖ + ‖A x (c x0) - A x0 (c x0)‖ := by rw [hA]

end OMA_Helpers

open OMA_Helpers Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_203055.main := by
  intro H _ _ _ G _ _ ρ hρ
  let _ : TopologicalSpace (unitary (H →L[ℂ] H)) := OMA.S_mo_203055.strongTop H
  have hev : ∀ v : H, Continuous fun u : unitary (H →L[ℂ] H) => (u : H →L[ℂ] H) v :=
    fun v => (continuous_apply v).comp continuous_induced_dom
  have hn : ∀ (u : unitary (H →L[ℂ] H)) (w : H), ‖(u : H →L[ℂ] H) w‖ = ‖w‖ :=
    fun u w => ContinuousLinearMap.norm_map_of_mem_unitary u.2 w
  refine ⟨?_, ?_, ?_⟩
  · refine continuous_induced_rng.2 (continuous_pi fun v => ?_)
    show Continuous fun q : G × unitary (H →L[ℂ] H) =>
      (ρ q.1 : H →L[ℂ] H) ((q.2 : H →L[ℂ] H) v)
    exact key (fun q : G × unitary (H →L[ℂ] H) => (ρ q.1 : H →L[ℂ] H))
      (fun q w => hn _ w) (fun w => (hρ w).comp continuous_fst)
      (fun q => (q.2 : H →L[ℂ] H) v) ((hev v).comp continuous_snd)
  · refine continuous_induced_rng.2 (continuous_pi fun v => ?_)
    show Continuous fun q : unitary (H →L[ℂ] H) × unitary (H →L[ℂ] H) =>
      (q.1 : H →L[ℂ] H) ((q.2 : H →L[ℂ] H) v)
    exact key (fun q : unitary (H →L[ℂ] H) × unitary (H →L[ℂ] H) => (q.1 : H →L[ℂ] H))
      (fun q w => hn _ w) (fun w => (hev w).comp continuous_fst)
      (fun q => (q.2 : H →L[ℂ] H) v) ((hev v).comp continuous_snd)
  · refine continuous_induced_rng.2 (continuous_pi fun v => ?_)
    show Continuous fun u : unitary (H →L[ℂ] H) => ((star u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) v
    rw [continuous_iff_continuousAt]; intro u0
    unfold ContinuousAt
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hU1 : ∀ (u : unitary (H →L[ℂ] H)) (x : H),
        (u : H →L[ℂ] H) (((star u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) x) = x := by
      intro u x
      show ((u : H →L[ℂ] H) * star (u : H →L[ℂ] H)) x = x
      rw [Unitary.mul_star_self_of_mem u.2]
      rfl
    set w := ((star u0 : unitary (H →L[ℂ] H)) : H →L[ℂ] H) v with hw
    have h0 : (u0 : H →L[ℂ] H) w = v := hU1 u0 v
    have h : Tendsto (fun u : unitary (H →L[ℂ] H) => ‖(u : H →L[ℂ] H) w - (u0 : H →L[ℂ] H) w‖)
        (𝓝 u0) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 ((hev w).tendsto u0)
    refine h.congr (fun u => ?_)
    have e2 : ‖((star u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) v - w‖
        = ‖(u0 : H →L[ℂ] H) w - (u : H →L[ℂ] H) w‖ := by
      rw [← hn u (((star u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) v - w), map_sub, hU1, h0]
    show ‖(u : H →L[ℂ] H) w - (u0 : H →L[ℂ] H) w‖ = ‖((star u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) v - w‖
    rw [e2, norm_sub_rev]
