import OMAStatements.S_mo_316576

open OMA.S_mo_316576

namespace OMA.S_mo_316576

lemma rx_zero_aux : Rx 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rx]

lemma ry_zero_aux : Ry 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Ry]

lemma rx_orth_aux (t : ℝ) : (Rx t).transpose * Rx t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rx, Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

lemma ry_orth_aux (t : ℝ) : (Ry t).transpose * Ry t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ry, Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

lemma rx_det_aux (t : ℝ) : (Rx t).det = 1 := by
  simp [Rx, Matrix.det_fin_three]
  nlinarith [Real.sin_sq_add_cos_sq t]

lemma ry_det_aux (t : ℝ) : (Ry t).det = 1 := by
  simp [Ry, Matrix.det_fin_three]
  nlinarith [Real.sin_sq_add_cos_sq t]

lemma rot_pair_aux {c s a b : ℝ} (hs : 0 < s)
    (ha : c * a - s * b = a) (hb : s * a + c * b = b) :
    a = 0 ∧ b = 0 := by
  have hp : 0 < (c - 1)^2 + s^2 := by positivity
  have hpa : ((c - 1)^2 + s^2) * a = 0 := by
    linear_combination (c - 1) * ha + s * hb
  have hpb : ((c - 1)^2 + s^2) * b = 0 := by
    linear_combination (c - 1) * hb - s * ha
  exact ⟨(mul_eq_zero.mp hpa).resolve_left hp.ne', (mul_eq_zero.mp hpb).resolve_left hp.ne'⟩

lemma rx_axis_aux (t : ℝ) (hs : 0 < Real.sin t) (v : Fin 3 → ℝ) :
    (Rx t).mulVec v = v ↔ v 1 = 0 ∧ v 2 = 0 := by
  constructor
  · intro h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [Rx, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1 h2
    exact rot_pair_aux hs (by linear_combination h1) h2
  · rintro ⟨h1, h2⟩
    funext j
    fin_cases j <;> simp [Rx, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h1, h2]

lemma ry_axis_aux (t : ℝ) (hs : 0 < Real.sin t) (v : Fin 3 → ℝ) :
    (Ry t).mulVec v = v ↔ v 0 = 0 ∧ v 2 = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp [Ry, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h2
    have hp : v 2 = 0 ∧ v 0 = 0 :=
      rot_pair_aux (c := Real.cos t) hs (by linear_combination h2) (by linear_combination h0)
    exact ⟨hp.2, hp.1⟩
  · rintro ⟨h0, h2⟩
    funext j
    fin_cases j <;> simp [Ry, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h2]

lemma rx_cont_aux (i j : Fin 3) : Continuous (fun t => Rx t i j) := by
  fin_cases i <;> fin_cases j <;> simp [Rx] <;> fun_prop

lemma ry_cont_aux (i j : Fin 3) : Continuous (fun t => Ry t i j) := by
  fin_cases i <;> fin_cases j <;> simp [Ry] <;> fun_prop

lemma rot_move_cont_aux (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hR : ∀ i j, Continuous (fun t => R t i j)) (v : Fin 3 → ℝ) :
    Continuous (fun t => ∑ j, ((R t).mulVec v j - v j)^2) := by
  have h (j : Fin 3) : Continuous (fun t => ((R t).mulVec v j - v j)^2) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact (((((hR j 0).mul continuous_const).add
      ((hR j 1).mul continuous_const)).add ((hR j 2).mul continuous_const)).sub
        continuous_const).pow 2
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

lemma rot_near_lt_aux {f : ℝ → ℝ} {a : ℝ} (hc : Continuous f) (h : f 0 < a) :
    ∀ᶠ t in nhds (0 : ℝ), f t < a := by
  exact hc.continuousAt (Iio_mem_nhds h)

lemma rot_near_all_aux {ι : Type*} [Fintype ι] {P : ι → ℝ → Prop}
    (h : ∀ i, ∀ᶠ t in nhds (0 : ℝ), P i t) :
    ∀ᶠ t in nhds (0 : ℝ), ∀ i, P i t := by
  classical
  have aux (s : Finset ι) : ∀ᶠ t in nhds (0 : ℝ), ∀ i ∈ s, P i t := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      filter_upwards [ih, h a] with t ht ha
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ha
      · exact ht i hi
  filter_upwards [aux Finset.univ] with t ht
  exact fun i => ht i (Finset.mem_univ i)

end OMA.S_mo_316576

theorem OMA.solution : type_of% @OMA.S_mo_316576.main := by
  intro n p ε hε estimate hunit
  have hentries : ∀ᶠ t in nhds (0 : ℝ), ∀ i j : Fin 3, |Rx t i j - Ry t i j| < ε := by
    apply rot_near_all_aux
    intro i
    apply rot_near_all_aux
    intro j
    apply rot_near_lt_aux (((rx_cont_aux i j).sub (ry_cont_aux i j)).abs)
    simpa [rx_zero_aux, ry_zero_aux] using hε
  have hx : ∀ᶠ t in nhds (0 : ℝ), ∀ i : Fin n,
      (∑ j, ((Rx t).mulVec (p i) j - p i j)^2) < ε^2 := by
    apply rot_near_all_aux
    intro i
    apply rot_near_lt_aux (rot_move_cont_aux Rx rx_cont_aux (p i))
    simp [rx_zero_aux, sq_pos_of_pos hε]
  have hy : ∀ᶠ t in nhds (0 : ℝ), ∀ i : Fin n,
      (∑ j, ((Ry t).mulVec (p i) j - p i j)^2) < ε^2 := by
    apply rot_near_all_aux
    intro i
    apply rot_near_lt_aux (rot_move_cont_aux Ry ry_cont_aux (p i))
    simp [ry_zero_aux, sq_pos_of_pos hε]
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp (hentries.and (hx.and hy))
  let t := min δ Real.pi / 2
  have ht : 0 < t := div_pos (lt_min hδ Real.pi_pos) (by norm_num)
  have htδ : t < δ := by
    have hm := min_le_left δ Real.pi
    dsimp [t]
    linarith
  have htπ : t < Real.pi := by
    have hm := min_le_right δ Real.pi
    dsimp [t]
    linarith [Real.pi_pos]
  have hdist : dist t 0 < δ := by simpa [Real.dist_eq, abs_of_pos ht] using htδ
  obtain ⟨he, hxp, hyp⟩ := hnear hdist
  have hs := Real.sin_pos_of_pos_of_lt_pi ht htπ
  refine ⟨t, ht, htπ, rx_orth_aux t, rx_det_aux t, ry_orth_aux t, ry_det_aux t,
    rx_axis_aux t hs, ry_axis_aux t hs, he, fun i => ⟨hxp i, hyp i⟩, ?_⟩
  let u := estimate (fun i => (p i, p i)) t
  change (u 0)^2 ≤ 1/2 ∨ (u 1)^2 ≤ 1/2
  have hu : (u 0)^2 + (u 1)^2 + (u 2)^2 = 1 := by
    simpa [u, Fin.sum_univ_three] using hunit (fun i => (p i, p i)) t
  by_contra! h
  linarith [sq_nonneg (u 2), h.1, h.2]
