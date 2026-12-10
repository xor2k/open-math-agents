import OMAStatements.S_arxiv_2101_08249
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08249.main := by
  intro f hc hd ht
  have tang : ∀ x z, f x + deriv f x * (z - x) ≤ f z := by
    intro x z
    rcases lt_trichotomy x z with h | h | h
    · have := hc.deriv_le_slope (Set.mem_univ x) (Set.mem_univ z) h (hd x)
      rw [slope_def_field] at this
      have hp : 0 < z - x := sub_pos.2 h
      rw [le_div_iff₀ hp] at this
      linarith
    · subst h; simp
    · have := hc.slope_le_deriv (Set.mem_univ z) (Set.mem_univ x) h (hd x)
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
      nlinarith
  have leg : ∀ x, OMA.S_arxiv_2101_08249.legendre f (deriv f x) = ((x * deriv f x - f x : ℝ) : EReal) := by
    intro x
    apply le_antisymm
    · unfold OMA.S_arxiv_2101_08249.legendre
      apply iSup_le
      intro z
      exact EReal.coe_le_coe_iff.2 (by have := tang x z; nlinarith)
    · exact le_iSup (fun z : ℝ => ((z * deriv f x - f z : ℝ) : EReal)) x
  have h2 : Tendsto (fun x : ℝ => f (2*x) / (2*x)^2) atTop (𝓝 0) :=
    ht.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hinv : Tendsto (fun x : ℝ => deriv f 0 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have lo : Tendsto (fun x : ℝ => deriv f 0 / x - f x / x^2) atTop (𝓝 0) := by
    simpa using hinv.sub ht
  have hi : Tendsto (fun x : ℝ => 4 * (f (2*x) / (2*x)^2) - 2 * (f x / x^2)) atTop (𝓝 0) := by
    simpa using (h2.const_mul 4).sub (ht.const_mul 2)
  have key : Tendsto (fun x : ℝ => (x * deriv f x - f x)/x^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have h0 := hc.deriv_le_slope (Set.mem_univ 0) (Set.mem_univ x) hx (hd 0)
      have h1 := hc.slope_le_deriv (Set.mem_univ 0) (Set.mem_univ x) hx (hd x)
      have h3 : deriv f 0 ≤ deriv f x := h0.trans h1
      have : (x * deriv f x - f x)/x^2 = deriv f x / x - f x / x^2 := by
        field_simp
      rw [this]
      have : deriv f 0 / x ≤ deriv f x / x := by gcongr
      linarith
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have h4 := tang x (2*x)
      have e : 4 * (f (2*x) / (2*x)^2) - 2 * (f x / x^2) = (f (2*x) - 2 * f x) / x^2 := by
        field_simp
        ring
      rw [e]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
  have hfun : (fun x : ℝ => OMA.S_arxiv_2101_08249.legendre f (deriv f x) / ((x ^ 2 : ℝ) : EReal))
      = fun x => (((x * deriv f x - f x)/x^2 : ℝ) : EReal) := by
    funext x
    rw [leg, EReal.coe_div]
  rw [hfun]
  have := EReal.tendsto_coe.2 key
  simpa using this
