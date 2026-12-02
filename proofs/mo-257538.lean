import OMAStatements.S_mo_257538
import Mathlib

namespace OMAH257538
open Set Filter Topology
open scoped ContDiff
open OMA.S_mo_257538 OMA.S_mo_257538.PowerCurve OMA.S_mo_257538.PowerSeriesEdge

theorem lsc (f : ℕ → (Icc (0:ℝ) 1) → ℝ) (hc : ∀ k, Continuous (f k))
    (hn : ∀ k x, 0 ≤ f k x) (hs : ∀ x, Summable fun k => f k x) :
    LowerSemicontinuous (fun x => ∑' k, f k x) := by
  intro x y hy
  have ht := (hs x).hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (ht.eventually (lt_mem_nhds hy)).exists
  have hcont : Continuous (fun x' => ∑ k ∈ Finset.range N, f k x') :=
    continuous_finsetSum _ (fun k _ => hc k)
  filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hN)] with x' hx'
  exact lt_of_lt_of_le hx' ((hs x').sum_le_tsum _ (fun k _ => hn k x'))

theorem eta_zero {t : ℝ} (h : t ≤ 1/4) : eta t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem eta_one {t : ℝ} (h : 1/2 ≤ t) : eta t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem eta_nn (t : ℝ) : 0 ≤ eta t := Real.smoothTransition.nonneg _
theorem eta_le (t : ℝ) : eta t ≤ 1 := Real.smoothTransition.le_one _

theorem summ (x y : ℝ) (hy : |y| < 1) : Summable (fun k => |term x y k|) := by
  have : (fun k => |term x y k|) = fun k => (|x| * |y|) * |y| ^ k := by
    funext k; simp [term, abs_mul, abs_pow, pow_succ]; ring
  rw [this]
  exact (summable_geometric_of_lt_one (abs_nonneg _) hy).mul_left _

theorem val (x y : ℝ) (h0 : 0 ≤ y) (hy : y < 1) : value x y = x * y / (1 - y) := by
  have : (fun k => term x y k) = fun k => (x * y) * y ^ k := by
    funext k; simp [term, pow_succ]; ring
  unfold value; rw [this, tsum_mul_left, tsum_geometric_of_lt_one h0 hy]
  field_simp

theorem etacd : ContDiff ℝ ∞ eta :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem gcont : ContDiff ℝ ∞ gamma := by
  unfold gamma
  apply ContDiff.prodMk
  · exact contDiff_const.sub contDiff_id
  · exact contDiff_id.mul etacd

theorem gderiv (t : ℝ) : deriv gamma t ≠ 0 := by
  have h2 : DifferentiableAt ℝ (fun t => t * eta t) t :=
    ((contDiff_id.mul etacd).differentiable (by simp)).differentiableAt
  have hd : HasDerivAt gamma (-1, deriv (fun t => t * eta t) t) t := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    exact h1.prodMk h2.hasDerivAt
  rw [hd.deriv]
  intro h
  have := congrArg Prod.fst h
  simp at this

theorem gemb : Topology.IsEmbedding gamma := by
  apply Function.LeftInverse.isEmbedding (f := fun z : ℝ × ℝ => 1 - z.1)
  · intro t; simp [gamma]
  · fun_prop
  · exact (gcont).continuous


theorem y_bounds {t : ℝ} (h0 : 0 ≤ t) : 0 ≤ t * eta t ∧ t * eta t ≤ t := by
  refine ⟨mul_nonneg h0 (eta_nn t), ?_⟩
  have := eta_le t
  nlinarith [eta_nn t]

theorem ginter {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : gamma t ∈ interior absDomain := by
  have hS : IsOpen {z : ℝ × ℝ | |z.2| < 1} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  apply interior_maximal (fun z hz => summ z.1 z.2 hz) hS
  obtain ⟨a, b⟩ := y_bounds h0
  show |t * eta t| < 1
  rw [abs_lt]; constructor <;> linarith

theorem gnot : gamma 1 ∉ interior absDomain := by
  have hg : gamma 1 = (0, 1) := by simp [gamma, eta_one (le_of_lt (by norm_num : (1/2:ℝ) < 1))]
  rw [hg, mem_interior_iff_mem_nhds]
  intro h
  have hT : Tendsto (fun s : ℝ => ((s, 1) : ℝ × ℝ)) (𝓝[≠] 0) (𝓝 (0, 1)) :=
    ((continuous_id.prodMk continuous_const).tendsto' 0 (0, 1) rfl).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := ((hT.eventually h).and self_mem_nhdsWithin).exists
  have : Summable (fun _ : ℕ => |s|) := by
    have := hs
    simp only [term, one_pow, mul_one] at this
    exact this
  rw [summable_const_iff] at this
  exact hs0 (abs_eq_zero.mp this)

theorem along_lt (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    along t = (1 - t) * (t * eta t) / (1 - t * eta t) := by
  obtain ⟨a, b⟩ := y_bounds h0
  unfold along; simp only [gamma]
  exact val _ _ a (by linarith)

theorem along_one : along 1 = 0 := by
  simp [along, gamma, value, term]

end OMAH257538

open Set Filter Topology OMA.S_mo_257538 OMA.S_mo_257538.PowerCurve
  OMA.S_mo_257538.PowerSeriesEdge OMAH257538 in
theorem OMA.solution : type_of% @OMA.S_mo_257538.main := by
  have hhalf : ∀ t : ℝ, t ∈ Ico (1/2:ℝ) 1 → along t = t := by
    intro t ⟨a, b⟩
    rw [along_lt t (by linarith) b, eta_one a, mul_one]
    have : (1 - t) ≠ 0 := by linarith
    field_simp
  refine ⟨lsc, gcont, gemb, gderiv, ?_, ?_, ?_, ?_, ?_, gnot, ?_, hhalf, along_one, ?_, ?_⟩
  · simp [gamma]
  · simp [gamma, eta_one (le_of_lt (by norm_num : (1/2:ℝ) < 1))]
  · intro t ⟨a, b⟩
    obtain ⟨c, d⟩ := y_bounds a.le
    exact ⟨⟨by simp [gamma]; linarith, by simp [gamma]; linarith⟩,
      ⟨by simpa [gamma] using c, by simp [gamma]; linarith⟩⟩
  · intro t ⟨a, b⟩
    rcases b.lt_or_eq with b | b
    · obtain ⟨c, d⟩ := y_bounds a
      refine ⟨interior_subset (ginter a b), ?_, ?_⟩
      · rw [along_lt t a b]
        apply div_nonneg (mul_nonneg (by linarith) c) (by linarith)
      · rw [along_lt t a b, div_lt_one (by linarith)]
        nlinarith
    · subst b
      refine ⟨?_, by rw [along_one], by rw [along_one]; norm_num⟩
      simp [absDomain, gamma, term]
  · intro t ⟨a, b⟩; exact ginter a b
  · intro t ⟨a, b⟩
    rw [along_lt t a (by linarith), eta_zero b]; simp
  · have hev : along =ᶠ[𝓝[<] 1] id := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1/2:ℝ) < 1)] with t ht
      exact hhalf t ⟨ht.1.le, ht.2⟩
    exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' hev.symm
  · intro hc
    have hev : along =ᶠ[𝓝[<] 1] id := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1/2:ℝ) < 1)] with t ht
      exact hhalf t ⟨ht.1.le, ht.2⟩
    have h1 : Tendsto along (𝓝[<] 1) (𝓝 1) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' hev.symm
    have hle : 𝓝[<] (1:ℝ) ≤ 𝓝[Icc 0 1] 1 := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (0:ℝ) < 1)]
      exact nhdsWithin_mono _ Ioo_subset_Icc_self
    have h2 : Tendsto along (𝓝[<] 1) (𝓝 0) := by
      have := hc.tendsto.mono_left hle
      rwa [along_one] at this
    have := tendsto_nhds_unique h1 h2
    norm_num at this
