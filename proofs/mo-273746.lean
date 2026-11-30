import OMAStatements.S_mo_273746
import Mathlib

open Filter Set OMA.S_mo_273746

namespace OMA
namespace Mo273746

private abbrev Strip := ℝ × Icc (0 : ℝ) 1

private def lower : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
private def upper : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩

private theorem vertical_dist_le (u v : Icc (0 : ℝ) 1) : dist u v ≤ 1 := by
  change dist (u : ℝ) (v : ℝ) ≤ 1
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [u.2.1, v.2.2], by linarith [u.2.2, v.2.1]⟩

private theorem horizontal_le (x y : Strip) : dist x.1 y.1 ≤ dist x y :=
  le_max_left _ _

private theorem dist_le_horizontal_add_one (x y : Strip) : dist x y ≤ dist x.1 y.1 + 1 := by
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨by linarith, (vertical_dist_le x.2 y.2).trans ?_⟩
  linarith [dist_nonneg (x := x.1) (y := y.1)]

private theorem real_four_point (a b c d : ℝ) :
    dist a c + dist b d ≤ max (dist a b + dist c d) (dist a d + dist b c) := by
  simp only [Real.dist_eq]
  by_cases hac : a ≤ c <;> by_cases hbd : b ≤ d
  · rw [abs_of_nonpos (sub_nonpos.mpr hac), abs_of_nonpos (sub_nonpos.mpr hbd)]
    apply le_max_of_le_right
    linarith [neg_le_abs (a - d), neg_le_abs (b - c)]
  · rw [abs_of_nonpos (sub_nonpos.mpr hac), abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hbd))]
    apply le_max_of_le_left
    linarith [neg_le_abs (a - b), le_abs_self (c - d)]
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hac)), abs_of_nonpos (sub_nonpos.mpr hbd)]
    apply le_max_of_le_left
    linarith [le_abs_self (a - b), neg_le_abs (c - d)]
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hac)),
        abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hbd))]
    apply le_max_of_le_right
    linarith [le_abs_self (a - d), le_abs_self (b - c)]

/-- The strip metric differs from the first-coordinate distance by at most one. -/
private theorem strip_four_point : FourPoint (X := Strip) 1 := by
  refine ⟨by norm_num, fun a b c d => ?_⟩
  have h := (real_four_point a.1 b.1 c.1 d.1).trans
    (max_le_max (add_le_add (horizontal_le a b) (horizontal_le c d))
      (add_le_add (horizontal_le a d) (horizontal_le b c)))
  linarith [dist_le_horizontal_add_one a c, dist_le_horizontal_add_one b d]

private def busemann (x : Strip) : ℝ := -x.1

private theorem strip_busemann : IsBusemann busemann := by
  refine ⟨fun t => (t, lower), fun s t _ _ => ?_, fun x => ?_⟩
  · rw [dist_prod_same_right, Real.dist_eq]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (x.1 + 1)] with t ht
    have hdist : dist x (t, lower) = t - x.1 := by
      rw [Prod.dist_eq]
      change max (dist x.1 t) (dist x.2 lower) = t - x.1
      rw [Real.dist_eq, abs_of_nonpos (by linarith : x.1 - t ≤ 0), neg_sub,
        max_eq_left ((vertical_dist_le x.2 lower).trans (by linarith))]
    rw [hdist]
    dsimp [busemann]
    ring

private def pathPoint : Strip := (-1, lower)

/-- Every point of the zero horosphere is exactly one unit from the path point. -/
private theorem dist_to_horosphere (z : Strip) (hz : busemann z = 0) :
    dist pathPoint z = 1 := by
  have hz' : z.1 = 0 := neg_eq_zero.mp hz
  rw [Prod.dist_eq]
  change max (dist (-1 : ℝ) z.1) (dist lower z.2) = 1
  have h : dist (-1 : ℝ) z.1 = 1 := by
    rw [hz']
    norm_num [Real.dist_eq]
  rw [h, max_eq_left (vertical_dist_le _ _)]

end Mo273746
end OMA

open OMA.Mo273746 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273746.main) := by
  intro h
  obtain ⟨α, _, hEndpoint⟩ :=
    h.2.1 Strip 1 strip_four_point busemann strip_busemann 0 0 le_rfl
  let p : Strip := (0, lower)
  let q : Strip := (0, upper)
  have hp : busemann p = 0 := neg_zero
  have hq : busemann q = 0 := neg_zero
  have hnear (z : Strip) (hz : busemann z = 0) : Nearby busemann 0 0 pathPoint z := by
    refine ⟨hz, fun w hw => ?_⟩
    rw [dist_to_horosphere z hz, dist_to_horosphere w hw, add_zero]
  have hout : Outside busemann 0 1 (fun _ => pathPoint) := by
    refine fun _ _ => ⟨?_, fun z hz => (dist_to_horosphere z hz).ge⟩
    norm_num [busemann, pathPoint]
  have hpq : dist p q = 1 := by
    change dist ((0 : ℝ), lower) (0, upper) = 1
    rw [dist_prod_same_left]
    change dist (0 : ℝ) 1 = 1
    norm_num [Real.dist_eq]
  have hbound := hEndpoint 1 zero_lt_one (fun _ => pathPoint)
    continuousOn_const hout p q (hnear p hp) (hnear q hq) dist_nonneg
  have hcontr : Real.exp α ≤ 0 := by
    simpa [hpq] using hbound
  exact (Real.exp_pos α).not_ge hcontr
