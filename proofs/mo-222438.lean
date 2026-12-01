import OMAStatements.S_mo_222438
import Mathlib

open OMA.S_mo_222438

private def locallyConstantDif : Dif ℝ where
  plot p := IsLocallyConstant p
  const n x := IsLocallyConstant.const x
  comp hp hg := hp.comp_continuous hg.continuous
  local' {n} {p} h := by
    refine (IsLocallyConstant.iff_eventually_eq p).2 fun x => ?_
    obtain ⟨q, hq, hpq⟩ := h x
    filter_upwards [hpq, hq.eventually_eq x] with y hy hyq
    exact hy.trans (hyq.trans hpq.eq_of_nhds.symm)

private def allPlotsDif : Dif ℝ where
  plot _ := True
  const _ _ := trivial
  comp _ _ := trivial
  local' _ := trivial

theorem OMA.solution : type_of% @OMA.S_mo_222438.main := by
  rintro ⟨Ω, O, t, h⟩
  obtain ⟨c, _, hc⟩ := h ℝ ℝ locallyConstantDif allPlotsDif id
    (fun _ _ => trivial) Function.injective_id
  have htrue : ∀ x : ℝ, c x = t :=
    (hc ℝ locallyConstantDif id (fun _ _ => trivial)).1 ⟨id, fun _ hp => hp, rfl⟩
  obtain ⟨g, hg, hgid⟩ := (hc ℝ allPlotsDif id (fun _ _ => trivial)).2 htrue
  change g = id at hgid
  subst g
  let p : E 1 → ℝ := fun x => x 0
  have hp : IsLocallyConstant p := hg p trivial
  have heq := hp.apply_eq_of_preconnectedSpace 0 (WithLp.toLp 2 (fun _ => 1))
  change (0 : ℝ) = 1 at heq
  exact zero_ne_one heq
