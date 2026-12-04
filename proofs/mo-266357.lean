import OMAStatements.S_mo_266357

open OMA.S_mo_266357

lemma mo266357_entries {a b x y z w : ℝ} (hb : 0 ≤ b) (hab : b < a)
    (hdet : x * w = y * z)
    (herr : (a - x)^2 + (0 - y)^2 + (0 - z)^2 + (b - w)^2 ≤ b^2) :
    x = a ∧ w = 0 := by
  have hcalc :
      a * ((a - x)^2 + (0 - y)^2 + (0 - z)^2 + (b - w)^2 - b^2) =
        (a - b) * ((a - x)^2 + y^2 + z^2 + w^2) +
          b * ((a - x - w)^2 + (y - z)^2) := by
    calc
      _ = (a - b) * ((a - x)^2 + y^2 + z^2 + w^2) +
          b * ((a - x - w)^2 + (y - z)^2) - 2 * b * (x * w - y * z) := by ring
      _ = _ := by rw [hdet, sub_self, mul_zero, sub_zero]
  have ha : 0 ≤ a := le_trans hb hab.le
  have hle := mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr herr)
  rw [hcalc] at hle
  have hnon := mul_nonneg hb (add_nonneg (sq_nonneg (a - x - w)) (sq_nonneg (y - z)))
  have hs : (a - x)^2 + y^2 + z^2 + w^2 ≤ 0 := by
    have hm : (a - b) * ((a - x)^2 + y^2 + z^2 + w^2) ≤ 0 := by linarith
    rcases mul_nonpos_iff.mp hm with h | h
    · exact h.2
    · exact False.elim ((not_le.mpr (sub_pos.mpr hab)) h.1)
  constructor <;> nlinarith [sq_nonneg (a - x), sq_nonneg y, sq_nonneg z, sq_nonneg w]

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_266357.main := by
  intro F hF hd
  let P : ℝ → Mat := fun t => (1 : Mat) + t • (!![1, 0; 0, 0] : Mat)
  let Q : ℝ → Mat := fun t => (1 : Mat) + t • (!![0, 0; 0, 1] : Mat)
  have hP (t : ℝ) : P t = !![1 + t, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.one_apply]
  have hQ (t : ℝ) : Q t = !![1, 0; 0, 1 + t] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.one_apply]
  have hp (t : ℝ) (ht : 0 < t) : F (P t) 0 0 = 1 + t := by
    let X : Mat := !![1 + t, 0; 0, 0]
    have hx : X.det = 0 := by norm_num [X, Matrix.det_fin_two]
    have h := (hF (P t)).2 X hx
    rw [hP t] at h
    simp [errorSq, X] at h
    have hd' := (hF (P t)).1
    rw [Matrix.det_fin_two, sub_eq_zero] at hd'
    have h' : (1 + t - F (P t) 0 0)^2 + (0 - F (P t) 0 1)^2 +
        (0 - F (P t) 1 0)^2 + (1 - F (P t) 1 1)^2 ≤ 1^2 := by
      rw [hP t]
      nlinarith only [h]
    exact (mo266357_entries (by norm_num : (0 : ℝ) ≤ 1) (by linarith) hd' h').1
  have hq (t : ℝ) (ht : 0 < t) : F (Q t) 0 0 = 0 := by
    let X : Mat := !![0, 0; 0, 1 + t]
    have hx : X.det = 0 := by norm_num [X, Matrix.det_fin_two]
    have h := (hF (Q t)).2 X hx
    rw [hQ t] at h
    simp [errorSq, X] at h
    have hd' := (hF (Q t)).1
    rw [Matrix.det_fin_two, sub_eq_zero, mul_comm (F (Q t) 0 0)] at hd'
    have h' : (1 + t - F (Q t) 1 1)^2 + (0 - F (Q t) 0 1)^2 +
        (0 - F (Q t) 1 0)^2 + (1 - F (Q t) 0 0)^2 ≤ 1^2 := by
      rw [hQ t]
      nlinarith only [h]
    exact (mo266357_entries (by norm_num : (0 : ℝ) ≤ 1) (by linarith) hd' h').2
  have hPc : Continuous P := by dsimp [P]; fun_prop
  have hQc : Continuous Q := by dsimp [Q]; fun_prop
  have hP0 : P 0 = 1 := by simp only [P, zero_smul, add_zero]
  have hQ0 : Q 0 = 1 := by simp only [Q, zero_smul, add_zero]
  have hentry : Continuous (fun M : Mat => M 0 0) := by
    exact (continuous_apply (0 : Fin 2)).comp (continuous_apply (0 : Fin 2))
  have hF0 : ContinuousAt (fun M : Mat => F M 0 0) 1 :=
    hentry.continuousAt.comp hd.continuousAt
  have hp0 : ContinuousAt (fun t => F (P t) 0 0) 0 :=
    (show ContinuousAt (fun M : Mat => F M 0 0) (P 0) by rw [hP0]; exact hF0).comp hPc.continuousAt
  have hq0 : ContinuousAt (fun t => F (Q t) 0 0) 0 :=
    (show ContinuousAt (fun M : Mat => F M 0 0) (Q 0) by rw [hQ0]; exact hF0).comp hQc.continuousAt
  let L := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have : Filter.NeBot L := by dsimp [L]; infer_instance
  have htend : Filter.Tendsto (fun t : ℝ => 1 + t) L (nhds 1) := by
    have hc : ContinuousAt (fun t : ℝ => 1 + t) 0 := by fun_prop
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hpos : ∀ᶠ t in L, 0 < t := self_mem_nhdsWithin
  have htendP : Filter.Tendsto (fun t => F (P t) 0 0) L (nhds 1) :=
    htend.congr' (hpos.mono fun t ht => (hp t ht).symm)
  have htendQ : Filter.Tendsto (fun t => F (Q t) 0 0) L (nhds 0) :=
    tendsto_const_nhds.congr' (hpos.mono fun t ht => (hq t ht).symm)
  have h1 := tendsto_nhds_unique (hp0.tendsto.mono_left nhdsWithin_le_nhds) htendP
  have h0 := tendsto_nhds_unique (hq0.tendsto.mono_left nhdsWithin_le_nhds) htendQ
  rw [hP0] at h1
  rw [hQ0] at h0
  linarith
