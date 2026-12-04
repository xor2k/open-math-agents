import OMAStatements.S_mo_467738

open OMA.S_mo_467738
open Set

lemma mo467738_secant (f d : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (d t) t) :
    ∃ c ∈ Icc a b, |f b - f a| = |d c| * (b - a) := by
  have hc : ContinuousOn f (Icc a b) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have hdf : DifferentiableOn ℝ f (Ioo a b) := fun t ht =>
    (hd t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
  obtain ⟨c, hci, heq⟩ := exists_deriv_eq_slope f hab hc hdf
  have hcc : c ∈ Icc a b := ⟨hci.1.le, hci.2.le⟩
  rw [(hd c hcc).deriv] at heq
  have he := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp heq
  exact ⟨c, hcc, by rw [← he, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab.le)]⟩

lemma mo467738_lower (f d : ℝ → ℝ) (a b m : ℝ)
    (hd : ∀ t ∈ uIcc a b, HasDerivAt f (d t) t)
    (hm : ∀ t ∈ uIcc a b, m ≤ |d t|) :
    m * |b - a| ≤ |f b - f a| := by
  rcases lt_trichotomy a b with hab | hab | hab
  · rw [uIcc_of_le hab.le] at hd hm
    obtain ⟨c, hc, heq⟩ := mo467738_secant f d hab hd
    rw [heq, abs_of_nonneg (sub_nonneg.mpr hab.le)]
    exact mul_le_mul_of_nonneg_right (hm c hc) (sub_nonneg.mpr hab.le)
  · subst b
    simp
  · rw [uIcc_of_ge hab.le] at hd hm
    obtain ⟨c, hc, heq⟩ := mo467738_secant f d hab hd
    rw [abs_sub_comm b a, abs_sub_comm (f b) (f a), heq,
      abs_of_nonneg (sub_nonneg.mpr hab.le)]
    exact mul_le_mul_of_nonneg_right (hm c hc) (sub_nonneg.mpr hab.le)

theorem OMA.solution : type_of% @OMA.S_mo_467738.main := by
  intro F D hF x v y w T ε m hT hε hm hx hy hzero hdef hslope
  let r : ℝ → ℝ := fun t => F (y t, t) - F (x t, t)
  have hr : ∀ t ∈ Icc 0 T, HasDerivAt r (residualDefect D y w t) t := by
    intro t ht
    have hyt : HasDerivAt (fun s : ℝ => (y s, s)) (w t, 1) t :=
      (hy t ht).prodMk (hasDerivAt_id t)
    have hxt : HasDerivAt (fun s : ℝ => (x s, s)) (v t, 1) t :=
      (hx t ht).prodMk (hasDerivAt_id t)
    have hdy : HasDerivAt (fun s => F (y s, s)) (residualDefect D y w t) t :=
      (hF (y t, t)).comp_hasDerivAt t (f := fun s : ℝ => (y s, s)) hyt
    have hdx : HasDerivAt (fun s => F (x s, s)) (residualDefect D x v t) t :=
      (hF (x t, t)).comp_hasDerivAt t (f := fun s : ℝ => (x s, s)) hxt
    change HasDerivAt ((fun s => F (y s, s)) - fun s => F (x s, s)) _ t
    simpa only [hzero t ht, sub_zero] using hdy.sub hdx
  have hchange : |r T - r 0| ≤ ε * T := by
    rcases hT.eq_or_lt with h | h
    · simp [← h]
    · obtain ⟨c, hc, heq⟩ := mo467738_secant r (residualDefect D y w) h hr
      rw [heq, sub_zero]
      exact mul_le_mul_of_nonneg_right (hdef c hc) hT
  have hhorizontal : ∀ z ∈ uIcc (x T) (y T),
      HasDerivAt (fun s => F (s, T)) (horizontalSlope D z T) z := by
    intro z hz
    have hz' : HasDerivAt (fun s : ℝ => (s, T)) (1, 0) z :=
      (hasDerivAt_id z).prodMk (hasDerivAt_const z T)
    exact (hF (z, T)).comp_hasDerivAt z hz'
  calc
    m * |y T - x T| ≤ |r T| :=
      mo467738_lower (fun s => F (s, T)) (fun z => horizontalSlope D z T)
        (x T) (y T) m hhorizontal hslope
    _ = |r 0 + (r T - r 0)| := by rw [add_sub_cancel]
    _ ≤ |r 0| + |r T - r 0| := abs_add_le _ _
    _ ≤ |F (y 0, 0) - F (x 0, 0)| + ε * T := add_le_add_right hchange _
