import OMAStatements.S_arxiv_2304_10344

open OMA.S_arxiv_2304_10344

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_10344.main := by
  intro σ α hσ hα b hb_pos hb_mono hb_right
  have he : 0 < σ ^ 2 / (2 * α) :=
    div_pos (pow_pos hσ _) (mul_pos (by norm_num) hα)
  have hden (p : ℝ) (hp : p ∈ probabilities) : 0 < 1 - p :=
    sub_pos.mpr hp.2
  have hodds (p : ℝ) (hp : p ∈ probabilities) : 0 < p / (1 - p) :=
    div_pos hp.1 (hden p hp)
  constructor
  · intro p hp q hq hpq
    have hr : p / (1 - p) < q / (1 - q) := by
      apply (div_lt_div_iff₀ (hden p hp) (hden q hq)).2
      linarith
    have hpow := Real.rpow_lt_rpow (le_of_lt (hodds p hp)) hr he
    have hpp := Real.rpow_pos_of_pos (hodds p hp) (σ ^ 2 / (2 * α))
    have hratio :
        (p / (1 - p)) ^ (σ ^ 2 / (2 * α)) / b p <
          (q / (1 - q)) ^ (σ ^ 2 / (2 * α)) / b q :=
      (div_lt_div_of_pos_right hpow (hb_pos p hp)).trans_le
        (div_le_div_of_nonneg_left
          (Real.rpow_nonneg (le_of_lt (hodds q hq)) _) (hb_pos q hq) (hb_mono hp hq hpq.le))
    exact Real.strictMonoOn_log (div_pos hpp (hb_pos p hp))
      ((div_pos hpp (hb_pos p hp)).trans hratio) hratio
  · intro p hp
    have hbase : ContinuousAt (fun x : ℝ => x / (1 - x)) p :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (ne_of_gt (hden p hp))
    have hpow : ContinuousAt (fun x : ℝ => (x / (1 - x)) ^ (σ ^ 2 / (2 * α))) p :=
      hbase.rpow continuousAt_const (Or.inl (ne_of_gt (hodds p hp)))
    have hratio : ContinuousWithinAt
        (fun x : ℝ => (x / (1 - x)) ^ (σ ^ 2 / (2 * α)) / b x)
        (probabilities ∩ Set.Ici p) p :=
      hpow.continuousWithinAt.div (hb_right p hp) (ne_of_gt (hb_pos p hp))
    exact hratio.log (ne_of_gt (div_pos (Real.rpow_pos_of_pos (hodds p hp) _) (hb_pos p hp)))
