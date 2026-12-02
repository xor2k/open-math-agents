import OMAStatements.S_mo_208008
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

namespace OMA.Mo208008

open S_mo_208008 Metric Set Filter
open scoped Topology

private theorem radial_pair {c v : Plane} {r : ℝ} (hv : ‖v‖ = r) :
    IsTangentPair c r (c + v) (c - v) := by
  refine ⟨closedBall_subset_closedBall' ?_, closedBall_subset_closedBall' ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, hv]
    linarith
  · rw [dist_eq_norm, show c - v - c = -v by abel, norm_neg, hv]
    linarith
  · rw [dist_eq_norm, show c + v - (c - v) = (2 : ℝ) • v by module,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hv]

/-- Every intermediate norm between the two radial points occurs on the circle. -/
private theorem norm_image_sphere {c : Plane} (hc : c ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    Icc |‖c‖ - r| (‖c‖ + r) ⊆ (fun x : Plane => ‖x‖) '' sphere c r := by
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let u := ‖c‖⁻¹ • c
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hcu : ‖c‖ • u = c := by simp [u, smul_smul, hn.ne']
  have hrad (s : ℝ) : dist (s • u) c = |s - ‖c‖| := by
    calc
      dist (s • u) c = ‖(s - ‖c‖) • u‖ := by rw [dist_eq_norm, sub_smul, hcu]
      _ = |s - ‖c‖| := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
  have h₁ : (‖c‖ - r) • u ∈ sphere c r := by
    rw [mem_sphere, hrad, sub_sub_cancel_left, abs_neg, abs_of_nonneg hr]
  have h₂ : (‖c‖ + r) • u ∈ sphere c r := by
    rw [mem_sphere, hrad, add_sub_cancel_left, abs_of_nonneg hr]
  have hconn : IsPreconnected (sphere c r) :=
    isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) c r
  simpa only [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hn.le hr)]
    using hconn.intermediate_value h₁ h₂ continuous_norm.continuousOn

private theorem even_annulus {S : Finset Plane} {r : ℝ} (hr : 0 < r)
    (h : ∀ c d : Plane, IsTangentPair 0 (2 * r) c d →
      ∀ q z : Plane, IsTangentPair c r q z → Even (countInDisk S q r))
    {q : Plane} (hq₁ : r ≤ ‖q‖) (hq₂ : ‖q‖ ≤ 3 * r) :
    Even (countInDisk S q r) := by
  have hq : q ≠ 0 := norm_pos_iff.mp (hr.trans_le hq₁)
  obtain ⟨c, hc, hcn⟩ := norm_image_sphere hq hr.le (show 2 * r ∈ _ from
    ⟨by rw [abs_of_nonneg (sub_nonneg.mpr hq₁)]; linarith, by linarith⟩)
  have hcq : ‖q - c‖ = r := by
    rw [← dist_eq_norm, dist_comm]
    exact mem_sphere.mp hc
  have hmedium : IsTangentPair 0 (2 * r) c (-c) := by
    simpa using radial_pair (c := (0 : Plane)) hcn
  have hsmall : IsTangentPair c r q (c - (q - c)) := by
    simpa only [add_sub_cancel] using radial_pair (c := c) hcq
  exact h c (-c) hmedium q _ hsmall

private theorem finite_circle_inter {p y : Plane} (hne : p ≠ y) (r : ℝ) :
    (sphere p r ∩ sphere y r).Finite := by
  let A := sphere p r ∩ sphere y r
  by_cases h : ∃ a ∈ A, ∃ b ∈ A, a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := h
    refine ((finite_singleton b).insert a).subset ?_
    intro z hz
    exact mem_insert_iff.mpr <| (EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      finrank_euclideanSpace_fin hne hab ha.1 hb.1 hz.1 ha.2 hb.2 hz.2).imp_right
        (fun hzb => mem_singleton_iff.mpr hzb)
  · push Not at h
    exact Set.Subsingleton.finite (fun a ha b hb => h a ha b hb)

private theorem exists_isolated_center {S : Finset Plane} {p : Plane} {r : ℝ}
    (hr : 0 < r) (hp : p ≠ 0) (hp₄ : ‖p‖ < 4 * r) :
    ∃ q ∈ sphere p r, r < ‖q‖ ∧ ‖q‖ < 3 * r ∧
      ∀ y ∈ S, y ≠ p → q ∉ sphere y r := by
  classical
  let A := {q ∈ sphere p r | r < ‖q‖ ∧ ‖q‖ < 3 * r}
  let l := max r |‖p‖ - r|
  let u := min (3 * r) (‖p‖ + r)
  have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hlu : l < u := by
    refine max_lt_iff.mpr ⟨lt_min (by linarith) (by linarith), lt_min ?_ ?_⟩
    · exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsubset : Ioo l u ⊆ (fun q : Plane => ‖q‖) '' A := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := norm_image_sphere hp hr.le
      (show t ∈ Icc |‖p‖ - r| (‖p‖ + r) from
        ⟨(le_max_right _ _).trans ht.1.le, ht.2.le.trans (min_le_right _ _)⟩)
    exact ⟨q, ⟨hq, (le_max_left _ _).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩, rfl⟩
  have hA : A.Infinite := fun hA => (Ioo_infinite hlu) ((hA.image _).subset hsubset)
  let B := ⋃ y ∈ (S.erase p : Set Plane), sphere p r ∩ sphere y r
  have hB : B.Finite := (S.erase p).finite_toSet.biUnion fun y hy =>
    finite_circle_inter (Finset.mem_erase.mp hy).1.symm r
  obtain ⟨q, hq, hqB⟩ := (hA.sdiff hB).nonempty
  refine ⟨q, hq.1, hq.2.1, hq.2.2, fun y hy hne hqy => hqB ?_⟩
  exact mem_iUnion₂.mpr ⟨y, Finset.mem_erase.mpr ⟨hne, hy⟩, hq.1, hqy⟩

/-- Moving the center away from an isolated boundary point removes exactly that point. -/
private theorem not_mem_of_even_annulus {S : Finset Plane} {p : Plane} {r : ℝ} (hr : 0 < r)
    (he : ∀ q : Plane, r ≤ ‖q‖ → ‖q‖ ≤ 3 * r → Even (countInDisk S q r))
    (hp : p ≠ 0) (hp₄ : ‖p‖ < 4 * r) : p ∉ S := by
  classical
  intro hpS
  obtain ⟨q, hqp, hq₁, hq₂, hiso⟩ := exists_isolated_center (S := S) hr hp hp₄
  have hqp' := mem_sphere.mp hqp
  have hstable : ∀ᶠ z in 𝓝 q, ∀ y ∈ S.erase p, (dist y q ≤ r ↔ dist y z ≤ r) := by
    refine (eventually_all_finset _).2 fun y hy => ?_
    have hne : dist y q ≠ r := by
      rw [dist_comm]
      exact fun heq => hiso y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1
        (mem_sphere.mpr heq)
    have hc : ContinuousAt (fun z : Plane => dist y z) q :=
      (continuous_const.dist continuous_id).continuousAt
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [hc.eventually_lt continuousAt_const hlt] with z hz
      exact iff_of_true hlt.le hz.le
    · filter_upwards [continuousAt_const.eventually_lt hc hgt] with z hz
      exact iff_of_false hgt.not_ge hz.not_ge
  have hnear : ∀ᶠ z in 𝓝 q, (r < ‖z‖ ∧ ‖z‖ < 3 * r) ∧
      ∀ y ∈ S.erase p, (dist y q ≤ r ↔ dist y z ≤ r) :=
    ((continuousAt_const.eventually_lt continuous_norm.continuousAt hq₁).and
      (continuous_norm.continuousAt.eventually_lt continuousAt_const hq₂)).and hstable
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let t := ε / (2 * r)
  have ht : 0 < t := by dsimp [t]; positivity
  let z := q + t • (q - p)
  have hdq : dist z q = t * r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
      ← dist_eq_norm, hqp']
  have hdp : r < dist p z := by
    rw [dist_comm, dist_eq_norm, show z - p = (1 + t) • (q - p) by dsimp [z]; module,
      norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, hqp']
    nlinarith
  have hz : z ∈ ball q ε := by
    rw [mem_ball, hdq]
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * r)]
    nlinarith [mul_pos hε hr]
  obtain ⟨⟨hz₁, hz₂⟩, hzstable⟩ := hball hz
  have herase : (S.filter (· ∈ closedBall q r)).erase p = S.filter (· ∈ closedBall z r) := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_filter, mem_closedBall]
    by_cases hyp : y = p
    · subst y
      simp [hdp.not_ge]
    · by_cases hyS : y ∈ S
      · simp [hyp, hyS, hzstable y (Finset.mem_erase.mpr ⟨hyp, hyS⟩)]
      · simp [hyS]
  have hmem : p ∈ S.filter (· ∈ closedBall q r) :=
    Finset.mem_filter.mpr ⟨hpS, mem_closedBall.mpr (by rw [dist_comm, hqp'])⟩
  have hcard := Finset.card_erase_add_one hmem
  rw [herase] at hcard
  change countInDisk S z r + 1 = countInDisk S q r at hcard
  obtain ⟨a, ha⟩ := he q hq₁.le hq₂.le
  obtain ⟨b, hb⟩ := he z hz₁.le hz₂.le
  omega

private theorem eq_of_outer_mem {r : ℝ} (hr : 0 < r) {q x y : Plane}
    (hq : ‖q‖ = 3 * r) (hx : ‖x‖ = 4 * r) (hy : ‖y‖ = 4 * r)
    (hxq : dist x q ≤ r) (hyq : dist y q ≤ r) : x = y := by
  have hradial (p : Plane) (hp : ‖p‖ = 4 * r) (hpq : dist p q ≤ r) :
      (3 * r) • p = (4 * r) • q := by
    rw [dist_eq_norm] at hpq
    have htri := norm_add_le (p - q) q
    rw [sub_add_cancel, hp, hq] at htri
    have hd : ‖p - q‖ = r := by linarith
    have hadd : ‖(p - q) + q‖ = ‖p - q‖ + ‖q‖ := by
      rw [sub_add_cancel, hp, hd, hq]
      linarith
    have hcol := norm_add_eq_iff_real.mp hadd
    rw [hq, hd] at hcol
    calc
      (3 * r) • p = (3 * r) • (p - q) + (3 * r) • q := by module
      _ = (4 * r) • q := by rw [hcol]; module
  exact smul_right_injective Plane (by positivity : 3 * r ≠ 0)
    ((hradial x hx hxq).trans (hradial y hy hyq).symm)

private theorem not_even_of_unique {S : Finset Plane} {p q : Plane} {r : ℝ}
    (hp : p ∈ S) (hpq : dist p q ≤ r) (hu : ∀ y ∈ S, dist y q ≤ r → y = p) :
    ¬ Even (countInDisk S q r) := by
  classical
  have hfilter : S.filter (· ∈ closedBall q r) = {p} := by
    ext y
    simp only [Finset.mem_filter, mem_closedBall, Finset.mem_singleton]
    exact ⟨fun h => hu y h.1 h.2, fun h => h ▸ ⟨hp, hpq⟩⟩
  rw [countInDisk, hfilter, Finset.card_singleton]
  simp

private theorem empty_of_even_annulus {S : Finset Plane} {r : ℝ} (hr : 0 < r)
    (hS : ∀ p ∈ S, ‖p‖ ≤ 4 * r)
    (he : ∀ q : Plane, r ≤ ‖q‖ → ‖q‖ ≤ 3 * r → Even (countInDisk S q r)) :
    S = ∅ := by
  classical
  have hsupport (p : Plane) (hp : p ∈ S) : p = 0 ∨ ‖p‖ = 4 * r := by
    by_cases hp₀ : p = 0
    · exact Or.inl hp₀
    · exact Or.inr (le_antisymm (hS p hp)
        (le_of_not_gt fun hlt => not_mem_of_even_annulus hr he hp₀ hlt hp))
  have hunit : ‖(PiLp.single 2 (0 : Fin 2) (1 : ℝ) : Plane)‖ = 1 := by
    simp [PiLp.norm_single]
  -- A disk centered on the inner annulus boundary can meet the support only at the origin.
  have hzero : (0 : Plane) ∉ S := by
    intro hp
    let q : Plane := r • PiLp.single 2 (0 : Fin 2) (1 : ℝ)
    have hq : ‖q‖ = r := by simp [q, norm_smul, hunit, Real.norm_of_nonneg hr.le]
    have hqd : dist 0 q = r := by simpa using hq
    apply not_even_of_unique hp hqd.le ?_ (he q (by rw [hq]) (by rw [hq]; linarith))
    intro y hy hyq
    rcases hsupport y hy with h | h
    · exact h
    · have htri := dist_triangle y q 0
      rw [dist_zero_right, dist_zero_right, h, hq] at htri
      linarith
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hp₄ := (hsupport p hp).resolve_left fun h => hzero (h ▸ hp)
  -- The disk internally tangent at p meets the outer circle only at p.
  let q := (3 / 4 : ℝ) • p
  have hq : ‖q‖ = 3 * r := by
    dsimp [q]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4), hp₄]
    ring
  have hpq : dist p q ≤ r := by
    rw [dist_eq_norm, show p - q = (1 / 4 : ℝ) • p by dsimp [q]; module,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), hp₄]
    linarith
  apply not_even_of_unique hp hpq ?_ (he q (by rw [hq]; linarith) hq.le)
  intro y hy hyq
  have hy₄ := (hsupport y hy).resolve_left fun h => hzero (h ▸ hy)
  exact eq_of_outer_mem hr hq hy₄ hp₄ hyq hpq

end OMA.Mo208008

open OMA.S_mo_208008 OMA.Mo208008 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208008.main) := by
  rintro ⟨n, -, hn, S, -, hS, h⟩
  have hr : 0 < (n : ℝ) := by exact_mod_cast hn
  have he (q : Plane) (hq₁ : (n : ℝ) ≤ ‖q‖) (hq₂ : ‖q‖ ≤ 3 * (n : ℝ)) :
      Even (countInDisk S q (n : ℝ)) :=
    even_annulus hr (fun c d hc a b hab => ((h c d hc).2.2.1 a b hab).1) hq₁ hq₂
  have hSe : S = ∅ := empty_of_even_annulus hr
    (fun p hp => by simpa [Metric.mem_closedBall] using hS p hp) he
  let c : Plane := (2 * (n : ℝ)) • PiLp.single 2 (0 : Fin 2) (1 : ℝ)
  have hc : ‖c‖ = 2 * (n : ℝ) := by
    simp [c, norm_smul, PiLp.norm_single]
  have hp : IsTangentPair 0 (2 * (n : ℝ)) c (-c) := by
    simpa using radial_pair (c := (0 : Plane)) hc
  have hodd := (h c (-c) hp).1
  simp [hSe, countInDisk] at hodd
