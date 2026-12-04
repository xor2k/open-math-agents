import OMAStatements.S_mo_232546

open OMA.S_mo_232546
open Set Metric

lemma mo232546_subset_hull {M : Type*} [MetricSpace M] (S : Set M) :
    S ⊆ geodesicHull S := by
  intro x hx
  exact Set.mem_sInter.mpr (fun K hK => hK.1 hx)

lemma mo232546_hull_min {M : Type*} [MetricSpace M] {S K : Set M}
    (hSK : S ⊆ K) (hK : GeodesicallyConvex K) :
    geodesicHull S ⊆ K := by
  intro x hx
  exact (Set.mem_sInter.mp hx) K ⟨hSK, hK⟩

lemma mo232546_ball_convex {M : Type*} [MetricSpace M] (h : CATZero (M := M))
    (c : M) (r : ℝ) : GeodesicallyConvex (Metric.closedBall c r) := by
  intro x y z hx hy hz
  change dist x c ≤ r at hx
  change dist y c ≤ r at hy
  change dist z c ≤ r
  by_cases hxy : x = y
  · subst y
    have hxz : dist x z = 0 := by
      rw [dist_self] at hz
      linarith [dist_nonneg (x := z) (y := x), dist_nonneg (x := x) (y := z)]
    rwa [← dist_eq_zero.mp hxz]
  · have hd : 0 < dist x y := dist_pos.mpr hxy
    let t := dist x z / dist x y
    have ht₀ : 0 ≤ t := div_nonneg dist_nonneg hd.le
    have ht₁ : t ≤ 1 := (div_le_iff₀ hd).mpr (by
      linarith [dist_nonneg (x := z) (y := y)])
    have hxt : dist x z = t * dist x y := (div_mul_cancel₀ _ hd.ne').symm
    have hty : dist z y = (1 - t) * dist x y := by
      rw [sub_mul, one_mul, ← hxt]
      linarith
    have hr : 0 ≤ r := dist_nonneg.trans hx
    have hx₂ : dist x c ^ 2 ≤ r ^ 2 := (sq_le_sq₀ dist_nonneg hr).mpr hx
    have hy₂ : dist y c ^ 2 ≤ r ^ 2 := (sq_le_sq₀ dist_nonneg hr).mpr hy
    have hcomp := h.2 x y z c t ht₀ ht₁ hxt hty
    have hu : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
    apply (sq_le_sq₀ dist_nonneg hr).mp
    calc
      dist z c ^ 2 ≤ (1 - t) * dist x c ^ 2 + t * dist y c ^ 2 -
          t * (1 - t) * dist x y ^ 2 := hcomp
      _ ≤ (1 - t) * r ^ 2 + t * r ^ 2 := by
        exact (sub_le_self _ (mul_nonneg (mul_nonneg ht₀ hu) (sq_nonneg _))).trans
          (add_le_add (mul_le_mul_of_nonneg_left hx₂ hu) (mul_le_mul_of_nonneg_left hy₂ ht₀))
      _ = r ^ 2 := by ring

theorem OMA.solution : type_of% @OMA.S_mo_232546.main := by
  intro M _ _ h S
  apply le_antisymm _ (Metric.ediam_mono (mo232546_subset_hull S))
  by_cases hfin : ediam S = ⊤
  · rw [hfin]
    exact le_top
  · let r := (ediam S).toReal
    have hSS (x y : M) (hx : x ∈ S) (hy : y ∈ S) : dist x y ≤ r := by
      have hh := ENNReal.toReal_mono hfin (Metric.edist_le_ediam_of_mem hx hy)
      simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hh
    have hHS (x y : M) (hx : x ∈ geodesicHull S) (hy : y ∈ S) : dist x y ≤ r :=
      mo232546_hull_min (fun z hz => hSS z y hz hy) (mo232546_ball_convex h y r) hx
    apply Metric.ediam_le_iff.mpr
    intro x hx y hy
    have hSball : S ⊆ Metric.closedBall x r := by
      intro z hz
      change dist z x ≤ r
      rw [dist_comm]
      exact hHS x z hx hz
    have hyball := mo232546_hull_min hSball (mo232546_ball_convex h x r) hy
    have hxy : dist x y ≤ r := by
      rw [dist_comm]
      exact hyball
    rw [edist_dist, ← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hxy
