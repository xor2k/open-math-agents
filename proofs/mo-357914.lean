import OMAStatements.S_mo_357914
import Mathlib

open OMA.S_mo_357914

theorem OMA.solution : type_of% @OMA.S_mo_357914.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Collar width positivity and exact hyperbolic identities
    intro l hl
    have hsh_pos : 0 < Real.sinh (l / 2) := Real.sinh_pos_iff.mpr (by linarith)
    have harg_pos : 0 < 1 / Real.sinh (l / 2) := div_pos one_pos hsh_pos
    have hpos : 0 < collarW l := by
      unfold collarW
      exact (Real.arsinh_pos_iff.mpr harg_pos)
    have hsinh : Real.sinh (collarW l) * Real.sinh (l / 2) = 1 := by
      unfold collarW
      rw [Real.sinh_arsinh, one_div_mul_cancel hsh_pos.ne']
    have hcosh : Real.cosh (collarW l) = Real.cosh (l / 2) / Real.sinh (l / 2) := by
      unfold collarW
      rw [Real.cosh_arsinh]
      have hsq : 1 + (1 / Real.sinh (l / 2)) ^ 2 = (Real.cosh (l / 2) / Real.sinh (l / 2)) ^ 2 := by
        field_simp [hsh_pos.ne']
        nlinarith [Real.cosh_sq_sub_sinh_sq (l / 2)]
      rw [hsq, Real.sqrt_sq (div_nonneg (Real.cosh_pos _).le hsh_pos.le)]
    exact ⟨hpos, hsinh, hcosh⟩
  · -- (2) Strict antitonicity and pinching/expanding asymptotics
    have hanti : StrictAntiOn collarW (Set.Ioi 0) := fun a ha b hb hab => by
      have ha' : 0 < a := ha
      have hsh_a : 0 < Real.sinh (a / 2) := Real.sinh_pos_iff.mpr (by linarith)
      have hsh_lt : Real.sinh (a / 2) < Real.sinh (b / 2) := Real.sinh_strictMono (by linarith)
      have hdiv_lt : 1 / Real.sinh (b / 2) < 1 / Real.sinh (a / 2) :=
        one_div_lt_one_div_of_lt hsh_a hsh_lt
      unfold collarW
      exact Real.arsinh_strictMono hdiv_lt
    have hsh_lim0 : Filter.Tendsto (fun l : ℝ => Real.sinh (l / 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun l : ℝ => Real.sinh (l / 2)) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with l hl
        exact Real.sinh_pos_iff.mpr (by linarith [show 0 < l from hl])
    have hpinch : Filter.Tendsto collarW (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      unfold collarW
      have hinv : Filter.Tendsto (fun l : ℝ => 1 / Real.sinh (l / 2))
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
        (tendsto_inv_nhdsGT_zero.comp hsh_lim0).congr fun l => by simp [one_div]
      have hlog : Filter.Tendsto (fun x : ℝ => Real.log x) Filter.atTop Filter.atTop :=
        Real.tendsto_log_atTop
      have hle : ∀ x : ℝ, 0 < x → Real.log x ≤ Real.arsinh x := fun x hx => by
        have hs : Real.sinh (Real.log x) ≤ x := by
          rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hx]
          linarith [inv_pos.mpr hx]
        calc Real.log x = Real.arsinh (Real.sinh (Real.log x)) := (Real.arsinh_sinh _).symm
          _ ≤ Real.arsinh x := Real.arsinh_strictMono.monotone hs
      have hcomp := hlog.comp hinv
      exact Filter.tendsto_atTop_mono' _
        ((hinv.eventually (Filter.eventually_gt_atTop (0 : ℝ))).mono fun l hl => hle _ hl) hcomp
    have hexp : Filter.Tendsto collarW Filter.atTop (nhds 0) := by
      unfold collarW
      have hsh_top : Filter.Tendsto (fun l : ℝ => Real.sinh (l / 2)) Filter.atTop Filter.atTop := by
        have h1 : Filter.Tendsto (fun x : ℝ => (Real.exp x - Real.exp (-x)) / 2) Filter.atTop Filter.atTop := by
          have he : Filter.Tendsto (fun x : ℝ => Real.exp x) Filter.atTop Filter.atTop := Real.tendsto_exp_atTop
          have hm : Filter.Tendsto (fun x : ℝ => -Real.exp (-x)) Filter.atTop (nhds 0) := by
            simpa using (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).neg
          have ha := he.atTop_add hm
          have hd := Filter.Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2) ha
          exact hd.congr fun x => by ring
        have h2 := h1.comp (Filter.Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2) Filter.tendsto_id)
        exact h2.congr fun l => by
          dsimp only [Function.comp_def, id_eq]
          rw [Real.sinh_eq]; ring
      have hinv : Filter.Tendsto (fun l : ℝ => 1 / Real.sinh (l / 2)) Filter.atTop (nhds 0) :=
        (tendsto_inv_atTop_zero.comp hsh_top).congr fun l => by simp [one_div]
      have hc : Continuous Real.arsinh := Real.continuous_arsinh
      simpa [Real.arsinh_zero, Function.comp_def] using
        (hc.continuousAt (x := 0)).tendsto.comp hinv
    exact ⟨hanti, hpinch, hexp⟩
  · -- (3) Cusp-to-cylinder gradient scaling
    intro r df C hr0 hr1
    dsimp only
    have hl_ne : Real.log r ≠ 0 := (Real.log_neg hr0 hr1).ne
    have hnl_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
    have hρ_pos : 0 < (-Real.log r)⁻¹ := inv_pos.mpr hnl_pos
    have hrel : (r * (-Real.log r))⁻¹ = r⁻¹ * (-Real.log r)⁻¹ := by
      field_simp [hr0.ne', hl_ne]
    have hbd1 : |df| / r⁻¹ ≤ C → |df| / (r * (-Real.log r))⁻¹ ≤ C / (-Real.log r)⁻¹ := fun h => by
      have heq : |df| / (r * (-Real.log r))⁻¹ = (|df| / r⁻¹) / (-Real.log r)⁻¹ := by
        field_simp [hr0.ne', hl_ne]
      rw [heq]; exact div_le_div_of_nonneg_right h hρ_pos.le
    have hbd2 : ∀ M : ℝ, |df| * r⁻¹ ≤ M → |df| * (r * (-Real.log r))⁻¹ ≤ M * (-Real.log r)⁻¹ :=
      fun M h => by
        have heq : |df| * (r * (-Real.log r))⁻¹ = (|df| * r⁻¹) * (-Real.log r)⁻¹ := by
          field_simp [hr0.ne', hl_ne]
        rw [heq]; exact mul_le_mul_of_nonneg_right h hρ_pos.le
    exact ⟨hρ_pos, hrel, hbd1, hbd2⟩
  · -- (4) Cusp ratio (-log r)^(-1) -> 0 as r -> 0+
    have hneg : Filter.Tendsto (fun r : ℝ => -Real.log r) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    exact tendsto_inv_atTop_zero.comp hneg
