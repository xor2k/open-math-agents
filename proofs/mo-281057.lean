import OMAStatements.S_mo_281057

open OMA.S_mo_281057

private lemma cone_k_self {Z : Type*} [MetricSpace Z] (p : Cone Z) : K p p = 1 := by
  have hp : (p.2 : ℝ) ≠ 0 := p.2.property.ne'
  unfold K
  rw [dist_self]
  field_simp [hp]
  ring

private lemma cone_k_comm {Z : Type*} [MetricSpace Z] (p q : Cone Z) : K p q = K q p := by
  unfold K
  rw [dist_comm p.1 q.1]
  congr 1 <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_281057.main := by
  intro Z _ comparison p q a b ha hb hab n
  let u : ℝ := p.2
  let v : ℝ := q.2
  let d := dist p.1 q.1
  have hu : 0 < u := p.2.property
  have hv : 0 < v := q.2.property
  have hK : 1 ≤ K p q := by
    change 1 ≤ (d ^ 2 + u ^ 2 + v ^ 2) / (2 * u * v)
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [sq_nonneg d, sq_nonneg (u - v)]
  have hrad : 0 < a ^ 2 + 2 * a * b * K p q + b ^ 2 := by
    nlinarith [sq_pos_of_pos hab, mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hK)]
  have hn : 0 < n := Real.sqrt_pos.2 hrad
  have hn_sq : n ^ 2 = a ^ 2 + 2 * a * b * K p q + b ^ 2 := Real.sq_sqrt hrad.le

  let S := a / u + b / v
  have hS : 0 < S := by
    rcases lt_or_eq_of_le ha with ha_pos | ha_zero
    · exact add_pos_of_pos_of_nonneg (div_pos ha_pos hu) (div_nonneg hb hv.le)
    · have hb_pos : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (div_nonneg ha hu.le) (div_pos hb_pos hv)
  let t := (b / v) / S
  have ht_nonneg : 0 ≤ t := div_nonneg (div_nonneg hb hv.le) hS.le
  have ht_le : t ≤ 1 := by
    apply (div_le_iff₀ hS).2
    rw [one_mul]
    exact le_add_of_nonneg_left (div_nonneg ha hu.le)
  obtain ⟨x, hpx, hqx, hx⟩ := comparison p.1 q.1 t ht_nonneg ht_le
  change dist p.1 x = t * d at hpx
  change dist q.1 x = (1 - t) * d at hqx

  let h := n / S
  have hh : 0 < h := div_pos hn hS
  let m : Cone Z := (x, ⟨h, hh⟩)
  have htS : t * S = b / v := div_mul_cancel₀ _ hS.ne'
  have hleft : (1 - t) * S * u = a := by
    rw [sub_mul, one_mul, htS]
    have hdiff : S - b / v = a / u := add_sub_cancel_right _ _
    rw [hdiff, div_mul_cancel₀ _ hu.ne']
  have hright : t * S * v = b := by rw [htS, div_mul_cancel₀ _ hv.ne']
  have hscale : h * S = n := div_mul_cancel₀ _ hS.ne'
  have hh_sq : h ^ 2 = (1 - t) * u ^ 2 + t * v ^ 2 + t * (1 - t) * d ^ 2 := by
    have hK_formula : K p q = (d ^ 2 + u ^ 2 + v ^ 2) / (2 * u * v) := rfl
    simp only [h, div_pow, hn_sq, hK_formula, t]
    field_simp [hu.ne', hv.ne', hS.ne']
    dsimp only [S]
    field_simp [hu.ne', hv.ne']
    ring

  -- The difference of the cone comparisons is the scaled difference of the base comparisons.
  have hgap (r : Cone Z) :
      K r m - (a * K r p + b * K r q) / n =
        (dist r.1 x ^ 2 - ((1 - t) * dist r.1 p.1 ^ 2 + t * dist r.1 q.1 ^ 2 -
          t * (1 - t) * d ^ 2)) / (2 * (r.2 : ℝ) * h) := by
    let w : ℝ := r.2
    have hw : 0 < w := r.2.property
    have hweighted : (a * K r p + b * K r q) / n =
        ((1 - t) * (dist r.1 p.1 ^ 2 + w ^ 2 + u ^ 2) +
          t * (dist r.1 q.1 ^ 2 + w ^ 2 + v ^ 2)) / (2 * w * h) := by
      change (a * ((dist r.1 p.1 ^ 2 + w ^ 2 + u ^ 2) / (2 * w * u)) +
        b * ((dist r.1 q.1 ^ 2 + w ^ 2 + v ^ 2) / (2 * w * v))) / n = _
      rw [← hleft, ← hright, ← hscale]
      field_simp [hu.ne', hv.ne', hw.ne', hh.ne', hS.ne']
    rw [hweighted]
    change (dist r.1 x ^ 2 + w ^ 2 + h ^ 2) / (2 * w * h) - _ = _
    rw [hh_sq, ← sub_div]
    congr 1
    ring
  refine ⟨m, ?_, ?_, ?_⟩
  · have hbase : dist p.1 x ^ 2 =
        (1 - t) * dist p.1 p.1 ^ 2 + t * d ^ 2 - t * (1 - t) * d ^ 2 := by
      rw [hpx, dist_self]
      ring
    have he := hgap p
    rw [hbase, sub_self, zero_div, sub_eq_zero] at he
    simpa [cone_k_self] using he
  · have hbase : dist q.1 x ^ 2 =
        (1 - t) * d ^ 2 + t * dist q.1 q.1 ^ 2 - t * (1 - t) * d ^ 2 := by
      rw [hqx, dist_self]
      ring
    have he := hgap q
    rw [dist_comm q.1 p.1, hbase, sub_self, zero_div, sub_eq_zero] at he
    simpa [cone_k_self, cone_k_comm q p] using he
  · intro r
    have hr : 0 < (r.2 : ℝ) := r.2.property
    exact sub_nonpos.mp ((hgap r).trans_le (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hx r.1)) (by positivity)))
