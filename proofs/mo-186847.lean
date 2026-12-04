import OMAStatements.S_mo_186847

open OMA.S_mo_186847

namespace Mo186847Proof

lemma local_bound {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (F : X → Set Y) (p : X) (q : Y) (hne : (localConstants F p q).Nonempty)
    (k : ℝ) (hk : sInf (localConstants F p q) < k) :
    k ∈ localConstants F p q := by
  have hex : ∃ c ∈ localConstants F p q, c < k := by
    by_contra! h
    exact (not_le_of_gt hk) (le_csInf hne h)
  obtain ⟨c, hc, hck⟩ := hex
  obtain ⟨hcpos, r, hr, h⟩ := hc
  refine ⟨hcpos.trans hck, r, hr, ?_⟩
  intro x y hx hy
  refine (h x y hx hy).trans ?_
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hck.le) (by positivity)

lemma linear_ratio (a x y : ℝ) (ha : a ≠ 0) :
    |x - y / a| = (1 / |a|) * |y - a * x| := by
  have h : x - y / a = -(y - a * x) / a := by
    field_simp [ha]
    ring
  rw [h, abs_div, abs_neg, div_eq_mul_inv, one_div, mul_comm]

lemma linear_constants (a : ℝ) (ha : a ≠ 0) :
    bijectiveConstants (fun x => a * x) (fun y => y / a) = Set.Ici (1 / |a|) := by
  ext k
  change (k ∈ bijectiveConstants (fun x => a * x) (fun y => y / a)) ↔ 1 / |a| ≤ k
  constructor
  · rintro ⟨_, r, hr, h⟩
    have hy : 0 < r / 2 := by linarith
    have hyr : |r / 2| < r := by rw [abs_of_pos hy]; linarith
    have hineq := h 0 (r / 2) (by simpa using hr) hyr
    change |0 - (r / 2) / a| ≤ k * |r / 2 - a * 0| at hineq
    rw [linear_ratio a 0 (r / 2) ha] at hineq
    have hres : 0 < |r / 2 - a * 0| := by simpa [abs_of_pos hy] using hy
    exact le_of_mul_le_mul_right hineq hres
  · intro hk
    refine ⟨(one_div_pos.mpr (abs_pos.mpr ha)).trans_le hk, 1, zero_lt_one, ?_⟩
    intro x y _ _
    change |x - y / a| ≤ k * |y - a * x|
    rw [linear_ratio a x y ha]
    exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)

def scaleTail (d t z : ℝ) : ℝ :=
  min z d + t * max (z - d) 0

lemma scaleTail_of_le (d t z : ℝ) (h : z ≤ d) : scaleTail d t z = z := by
  simp [scaleTail, min_eq_left h, max_eq_right (sub_nonpos.mpr h)]

lemma scaleTail_of_lt (d t z : ℝ) (h : d < z) :
    scaleTail d t z = d + t * (z - d) := by
  simp [scaleTail, min_eq_right h.le, max_eq_left (sub_nonneg.mpr h.le)]

lemma continuous_scaleTail (d t : ℝ) : Continuous (scaleTail d t) := by
  unfold scaleTail
  exact (continuous_id.min continuous_const).add
    (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const))

lemma scaleTail_comp (d s t z : ℝ) (hs : 0 < s) (hst : t * s = 1) :
    scaleTail d t (scaleTail d s z) = z := by
  by_cases hz : z ≤ d
  · rw [scaleTail_of_le d s z hz, scaleTail_of_le d t z hz]
  · have hz' : d < z := lt_of_not_ge hz
    rw [scaleTail_of_lt d s z hz']
    have hh : d < d + s * (z - d) := lt_add_of_pos_right d (mul_pos hs (sub_pos.mpr hz'))
    rw [scaleTail_of_lt d t _ hh]
    calc
      _ = d + (t * s) * (z - d) := by ring
      _ = z := by rw [hst]; ring

lemma scaleTail_constants (d s t : ℝ) (hd : 0 < d) :
    bijectiveConstants (scaleTail d s) (scaleTail d t) = Set.Ici 1 := by
  ext k
  change (k ∈ bijectiveConstants (scaleTail d s) (scaleTail d t)) ↔ 1 ≤ k
  constructor
  · rintro ⟨_, r, hr, h⟩
    let y := min r d / 2
    have hy : 0 < y := div_pos (lt_min hr hd) (by norm_num)
    have hyr : |y| < r := by
      rw [abs_of_pos hy]
      exact (half_lt_self (lt_min hr hd)).trans_le (min_le_left r d)
    have hyd : y ≤ d :=
      ((half_lt_self (lt_min hr hd)).trans_le (min_le_right r d)).le
    have hineq := h 0 y (by simpa using hr) hyr
    rw [scaleTail_of_le d s 0 hd.le, scaleTail_of_le d t y hyd,
      zero_sub, abs_neg, sub_zero] at hineq
    have hmul : 1 * |y| ≤ k * |y| := by simpa only [one_mul] using hineq
    exact le_of_mul_le_mul_right hmul (abs_pos.mpr hy.ne')
  · intro hk
    refine ⟨zero_lt_one.trans_le hk, d, hd, ?_⟩
    intro x y hx hy
    rw [scaleTail_of_le d s x (abs_lt.mp hx).2.le,
      scaleTail_of_le d t y (abs_lt.mp hy).2.le, abs_sub_comm x y]
    simpa using mul_le_mul_of_nonneg_right hk (abs_nonneg (y - x))

lemma example_of_radius (r k : ℝ) (hr : 0 < r) (hk : 1 ≤ k) :
    ∃ f g : ℝ → ℝ,
      Continuous f ∧ Continuous g ∧ Function.LeftInverse f g ∧ Function.RightInverse f g ∧
      f 0 = 0 ∧ sInf (bijectiveConstants f g) = 1 ∧
      ∃ x y : ℝ, |x| < r ∧ |y| < r ∧ k * |y - f x| < |x - g y| := by
  let d := r / 4
  let c := k + 1
  have hd : 0 < d := by dsimp [d]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  refine ⟨scaleTail d c⁻¹, scaleTail d c, continuous_scaleTail _ _, continuous_scaleTail _ _,
    ?_, ?_, scaleTail_of_le d _ 0 hd.le, ?_, ?_⟩
  · intro z
    exact scaleTail_comp d c c⁻¹ z hc (inv_mul_cancel₀ hc.ne')
  · intro z
    exact scaleTail_comp d c⁻¹ c z (inv_pos.mpr hc) (mul_inv_cancel₀ hc.ne')
  · rw [scaleTail_constants d _ _ hd, csInf_Ici]
  · let y := r / 2
    have hdy : d < y := by dsimp [d, y]; linarith
    have hpos : 0 < y - d := sub_pos.mpr hdy
    refine ⟨d, y, ?_, ?_, ?_⟩
    · rw [abs_of_pos hd]
      dsimp [d]
      linarith
    · rw [abs_of_pos (hd.trans hdy)]
      dsimp [y]
      linarith
    · rw [scaleTail_of_le d _ d le_rfl, scaleTail_of_lt d c y hdy, abs_of_pos hpos]
      have h : d - (d + c * (y - d)) = -(c * (y - d)) := by ring
      rw [h, abs_neg, abs_of_pos (mul_pos hc hpos)]
      exact mul_lt_mul_of_pos_right (by dsimp [c]; linarith) hpos

end Mo186847Proof

theorem OMA.solution : type_of% @OMA.S_mo_186847.main := by
  refine ⟨?_, ?_, Mo186847Proof.example_of_radius⟩
  · intro X Y _ _ F p q h k hk
    exact Mo186847Proof.local_bound F p q h k hk
  · intro a ha
    rw [Mo186847Proof.linear_constants a ha, csInf_Ici]
