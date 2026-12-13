import OMAStatements.S_mo_256551
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring

open OMA.S_mo_256551 Set

namespace WaveReflection

private lemma joinZero {u v : ℝ → ℝ} {d : ℝ}
    (hu : HasDerivAt u d 0) (hv : HasDerivAt v d 0) (he : u 0 = v 0) :
    HasDerivAt (fun y => if 0 ≤ y then u y else v y) d 0 := by
  rw [← hasDerivWithinAt_univ, ← Iio_union_Ici (a := (0 : ℝ))]
  apply HasDerivWithinAt.union
  · apply hv.hasDerivWithinAt.congr
    · intro y hy
      exact if_neg (not_le.mpr hy)
    · simpa using he
  · apply hu.hasDerivWithinAt.congr
    · intro y hy
      exact if_pos hy
    · simp

private lemma reflect {u : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt u d (-x)) :
    HasDerivAt (fun y => u (-y)) (-d) x := by
  simpa [Function.comp_def] using h.comp x (hasDerivAt_id' x).neg

private lemma timeOdd {u v : ℝ → ℝ → ℝ}
    (h : ∀ t z, 0 ≤ z → HasDerivAt (fun s => u s z) (v t z) t) (t z : ℝ) :
    HasDerivAt (fun s => oddExt u s z) (oddExt v t z) t := by
  by_cases hz : 0 ≤ z
  · simpa only [oddExt, if_pos hz] using h t z hz
  · simp only [oddExt, if_neg hz]
    exact (h t (-z) (neg_nonneg.mpr (le_of_not_ge hz))).neg

end WaveReflection

open WaveReflection

theorem OMA.solution : type_of% @OMA.S_mo_256551.main := by
  intro c σ σt σtt σz σzz τ τt τtt τz τzz f hc
    hst hstt hsz hszz htt httt htz htzz wave initS initT bd
  intro w wt wtt wz wzz g
  have dt : ∀ t z, 0 ≤ z → HasDerivAt (fun s => w s z) (wt t z) t :=
    fun t z h => (hst t z h).sub (htt t z h)
  have dtt : ∀ t z, 0 ≤ z → HasDerivAt (fun s => wt s z) (wtt t z) t :=
    fun t z h => (hstt t z h).sub (httt t z h)
  have dz : ∀ t z, 0 ≤ z → HasDerivAt (w t) (wz t z) z :=
    fun t z h => (hsz t z h).sub (htz t z h)
  have dzz : ∀ t z, 0 ≤ z → HasDerivAt (wz t) (wzz t z) z :=
    fun t z h => (hszz t z h).sub (htzz t z h)
  have boundary (t : ℝ) : w t 0 = 0 := by
    simp [w, (bd t).1, (bd t).2]
  have eqn (t z : ℝ) (hz : 0 ≤ z) :
      wtt t z = c ^ 2 * wzz t z + g t z := by
    dsimp [wtt, wzz, g]
    rw [wave t z hz]
    ring
  refine ⟨fun t z hz => if_pos hz, fun t => ?_, ?_, ?_, ?_⟩
  · simp [oddExt, boundary]
  · intro z
    have initial (y : ℝ) (hy : 0 ≤ y) : w 0 y = 0 ∧ wt 0 y = 0 := by
      simp [w, wt, (initS y hy).1, (initS y hy).2, (initT y hy).1, (initT y hy).2]
    have hi : oddExt w 0 z = 0 ∧ oddExt wt 0 z = 0 := by
      by_cases hz : 0 ≤ z
      · simpa [oddExt, hz] using initial z hz
      · simpa [oddExt, hz] using initial (-z) (neg_nonneg.mpr (le_of_not_ge hz))
    have hd := timeOdd dt 0 z
    rw [hi.2] at hd
    exact ⟨hi.1, hd⟩
  · intro t z hz
    refine ⟨timeOdd dt t z, timeOdd dtt t z, ?_⟩
    rcases lt_or_gt_of_ne hz with hn | hp
    · have hy := neg_nonneg.mpr hn.le
      simp only [evenExt, oddExt, if_neg hn.not_ge]
      refine ⟨?_, ?_, ?_⟩
      · have hd := (reflect (dz t (-z) hy)).neg
        rw [neg_neg] at hd
        apply hd.congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds hn] with y h
        exact if_neg (not_le.mpr h)
      · apply (reflect (dzz t (-z) hy)).congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds hn] with y h
        exact if_neg (not_le.mpr h)
      · rw [eqn t (-z) hy]
        ring
    · simp only [evenExt, oddExt, if_pos hp.le]
      refine ⟨?_, ?_, eqn t z hp.le⟩
      · apply (dz t z hp.le).congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds hp] with y h
        exact if_pos (le_of_lt h)
      · apply (dzz t z hp.le).congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds hp] with y h
        exact if_pos (le_of_lt h)
  · intro t hg
    have bt (s : ℝ) : wt s 0 = 0 := by
      have h := dt s 0 le_rfl
      simp only [boundary] at h
      exact h.unique (hasDerivAt_const s 0)
    have btt : wtt t 0 = 0 := by
      have h := dtt t 0 le_rfl
      simp only [bt] at h
      exact h.unique (hasDerivAt_const t 0)
    have bzz : wzz t 0 = 0 := by
      have h := eqn t 0 le_rfl
      rw [btt, hg, add_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 2 hc)
    simp only [oddExt, evenExt, if_pos le_rfl]
    refine ⟨?_, ?_, by rw [btt, hg, mul_zero, add_zero]⟩
    · have h := dz t 0 le_rfl
      have hr := (reflect (x := 0) (u := w t) (d := wz t 0) (by simpa using h)).neg
      rw [neg_neg] at hr
      exact joinZero h hr (by simp [boundary])
    · have h := dzz t 0 le_rfl
      rw [bzz] at h
      have hr := reflect (x := 0) (u := wz t) (d := 0) (by simpa using h)
      rw [neg_zero] at hr
      exact joinZero h hr (by simp)
