import OMAStatements.S_mo_134240
import Mathlib

namespace OMA_Helpers
open MeasureTheory Filter Topology

noncomputable def bet (δ : ℝ) (s : ℝ) : ℝ := s / (1 + δ * s)

lemma bet_hasDerivAt (δ s : ℝ) (h : 1 + δ * s ≠ 0) :
    HasDerivAt (bet δ) (1 / (1 + δ * s) ^ 2) s := by
  have h1 := (hasDerivAt_id' s).div (((hasDerivAt_id' s).const_mul δ).const_add 1) h
  have e : 1 / (1 + δ * s) ^ 2 = (1 * (1 + δ * s) - s * (δ * 1)) / (1 + δ * s) ^ 2 := by ring
  rw [e]
  exact h1

lemma bet_deriv (δ s : ℝ) (hδ : 0 ≤ δ) (hs : 0 ≤ s) :
    deriv (bet δ) s = 1 / (1 + δ * s) ^ 2 :=
  (bet_hasDerivAt δ s (by positivity)).deriv

lemma bet_renorm (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    OMA.S_mo_134240.IsRenormalizer (bet δ) := by
  refine ⟨by simp [bet], fun s hs => (bet_hasDerivAt δ s (by positivity)).differentiableAt,
    ?_, ⟨1/δ, fun s hs => ?_⟩⟩
  · have : ContinuousOn (fun s : ℝ => 1 / (1 + δ * s) ^ 2) (Set.Ici 0) := by
      apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro x hx
      have : (0:ℝ) ≤ x := hx
      positivity
    exact this.congr (fun x hx => bet_deriv δ x hδ.le hx)
  · rw [bet_deriv δ s hδ.le hs]
    have h1 : 0 < 1 + δ * s := by positivity
    rw [abs_of_pos (by positivity), div_mul_eq_mul_div, one_mul,
      div_le_div_iff₀ (by positivity) hδ]
    nlinarith [mul_nonneg hδ.le hs, mul_nonneg (mul_nonneg hδ.le hs) (mul_nonneg hδ.le hs)]

lemma bet_nonneg (δ s : ℝ) (hδ : 0 ≤ δ) (hs : 0 ≤ s) : 0 ≤ bet δ s := by
  unfold bet; positivity

lemma bet_le (δ s : ℝ) (hδ : 0 ≤ δ) (hs : 0 ≤ s) : bet δ s ≤ s := by
  unfold bet
  exact div_le_self hs (le_add_of_nonneg_right (by positivity))

lemma inv_sq_le (δ s : ℝ) (hδ : 0 ≤ δ) (hs : 0 ≤ s) : 1 / (1 + δ * s) ^ 2 ≤ 1 := by
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))

end OMA_Helpers

open MeasureTheory Filter Topology OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_134240.main := by
  intro N B f f₀ hB hf hf0 hf₀ hf₀0 hfl hf₀l hae hgain hloss hren ψ hψ
  set S : Set (OMA.S_mo_134240.Phase N) := Set.Ioi (0:ℝ) ×ˢ Set.univ with hS
  set C : Set (OMA.S_mo_134240.Phase N) := Set.Ici (0:ℝ) ×ˢ Set.univ with hC
  have hSC : S ⊆ C := Set.prod_mono Set.Ioi_subset_Ici_self le_rfl
  have hCc : IsClosed C := isClosed_Ici.prod isClosed_univ
  have hμ : volume.restrict S ≤ volume.restrict C := Measure.restrict_mono hSC le_rfl
  set T := OMA.S_mo_134240.transport ψ with hT
  set q := OMA.S_mo_134240.Q B f with hq
  set δ : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1) with hδ
  have hδpos : ∀ n, 0 < δ n := fun n => by simp only [hδ]; positivity
  have hδle : ∀ n, δ n ≤ 1 := fun n => by
    simp only [hδ]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- regularity of T
  have hTc : Continuous T := by
    have := hψ.1.continuous_fderiv (by simp)
    show Continuous fun z => fderiv ℝ ψ z (1, z.2.2, 0)
    fun_prop
  have hTs : HasCompactSupport T := by
    apply (hψ.2.fderiv (𝕜 := ℝ)).mono
    intro z hz
    simp only [Function.mem_support] at hz ⊢
    intro h
    apply hz
    simp [hT, OMA.S_mo_134240.transport, h]
  have hψc : Continuous ψ := hψ.1.continuous
  -- integrability
  have hfC : LocallyIntegrable f (volume.restrict C) :=
    (locallyIntegrableOn_iff_locallyIntegrable_restrict hCc).1 hfl
  have hqC' : LocallyIntegrableOn q C volume := hgain.sub hloss
  have hqC : LocallyIntegrable q (volume.restrict C) :=
    (locallyIntegrableOn_iff_locallyIntegrable_restrict hCc).1 hqC'
  have hqm : AEStronglyMeasurable q (volume.restrict S) :=
    hqC'.aestronglyMeasurable.mono_measure hμ
  have hb1 : Integrable (fun z => f z * |T z|) (volume.restrict S) := by
    have := (hfC.integrable_smul_left_of_hasCompactSupport hTc hTs).norm.mono_measure hμ
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp [abs_of_nonneg (hf0 z), mul_comm]
  have hb2 : Integrable (fun z => |q z| * |ψ z|) (volume.restrict S) := by
    have := (hqC.integrable_smul_left_of_hasCompactSupport hψc hψ.2).norm.mono_measure hμ
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp [mul_comm]
  -- first limit
  have h1 : Tendsto (fun n => ∫ z in S, bet (δ n) (f z) * T z
      + deriv (bet (δ n)) (f z) * q z * ψ z) atTop
      (𝓝 (∫ z in S, f z * T z + q z * ψ z)) := by
    have e : ∀ n, (fun z => bet (δ n) (f z) * T z + deriv (bet (δ n)) (f z) * q z * ψ z)
        = fun z => bet (δ n) (f z) * T z + 1 / (1 + δ n * f z) ^ 2 * q z * ψ z := by
      intro n; funext z; rw [bet_deriv _ _ (hδpos n).le (hf0 z)]
    simp_rw [e]
    refine tendsto_integral_of_dominated_convergence (fun z => f z * |T z| + |q z| * |ψ z|)
      (fun n => ?_) (hb1.add hb2) (fun n => Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => ?_)
    · have hm : Measurable fun z => bet (δ n) (f z) := by unfold bet; fun_prop
      have hm2 : Measurable fun z => 1 / (1 + δ n * f z) ^ 2 := by fun_prop
      exact (hm.aestronglyMeasurable.mul hTc.aestronglyMeasurable).add
        ((hm2.aestronglyMeasurable.mul hqm).mul hψc.aestronglyMeasurable)
    · have a1 := bet_nonneg (δ n) (f z) (hδpos n).le (hf0 z)
      have a2 := bet_le (δ n) (f z) (hδpos n).le (hf0 z)
      have a3 := inv_sq_le (δ n) (f z) (hδpos n).le (hf0 z)
      have a4 : 0 ≤ 1 / (1 + δ n * f z) ^ 2 := by
        have := (hδpos n).le; have := hf0 z; positivity
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg a1]
        exact mul_le_mul_of_nonneg_right a2 (abs_nonneg _)
      · rw [abs_mul, abs_mul, abs_of_nonneg a4]
        have := abs_nonneg (q z); have := abs_nonneg (ψ z)
        nlinarith [mul_nonneg (abs_nonneg (q z)) (abs_nonneg (ψ z))]
    · have k : Tendsto (fun n => f z / (1 + δ n * f z) * T z
          + 1 / (1 + δ n * f z) ^ 2 * q z * ψ z) atTop
          (𝓝 (f z / (1 + 0 * f z) * T z + 1 / (1 + 0 * f z) ^ 2 * q z * ψ z)) := by
        have hd : Tendsto (fun n => 1 + δ n * f z) atTop (𝓝 (1 + 0 * f z)) :=
          tendsto_const_nhds.add (hδlim.mul tendsto_const_nhds)
        refine ((tendsto_const_nhds.div hd (by simp)).mul tendsto_const_nhds).add
          (((tendsto_const_nhds.div (hd.pow 2) (by simp)).mul tendsto_const_nhds).mul
            tendsto_const_nhds)
      simpa [bet] using k
  -- second limit
  set g : OMA.S_mo_134240.Vec N × OMA.S_mo_134240.Vec N → ℝ := fun y => ψ (0, y) with hg
  have hgc : Continuous g := by simp only [hg]; fun_prop
  have hgs : HasCompactSupport g := by
    apply HasCompactSupport.intro (hψ.2.image continuous_snd)
    intro y hy
    show ψ (0, y) = 0
    exact image_eq_zero_of_notMem_tsupport (fun h => hy ⟨(0, y), h, rfl⟩)
  have hb3 : Integrable (fun y => f₀ y * |g y|) volume := by
    have := (hf₀l.integrable_smul_left_of_hasCompactSupport hgc hgs).norm
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp [abs_of_nonneg (hf₀0 z), mul_comm]
  have h2 : Tendsto (fun n => ∫ y, bet (δ n) (f₀ y) * g y) atTop
      (𝓝 (∫ y, f₀ y * g y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => f₀ y * |g y|)
      (fun n => ?_) hb3 (fun n => Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => ?_)
    · have hm : Measurable fun z => bet (δ n) (f₀ z) := by unfold bet; fun_prop
      exact hm.aestronglyMeasurable.mul hgc.aestronglyMeasurable
    · have a1 := bet_nonneg (δ n) (f₀ z) (hδpos n).le (hf₀0 z)
      have a2 := bet_le (δ n) (f₀ z) (hδpos n).le (hf₀0 z)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg a1]
      exact mul_le_mul_of_nonneg_right a2 (abs_nonneg _)
    · have hd : Tendsto (fun n => 1 + δ n * f₀ z) atTop (𝓝 (1 + 0 * f₀ z)) :=
        tendsto_const_nhds.add (hδlim.mul tendsto_const_nhds)
      have k := (tendsto_const_nhds (x := f₀ z)).div hd (by simp)
      simpa [bet] using k.mul (tendsto_const_nhds (x := g z))
  have hlim := h1.add h2
  have e0 : (fun n => (∫ z in S, bet (δ n) (f z) * T z
      + deriv (bet (δ n)) (f z) * q z * ψ z) + ∫ y, bet (δ n) (f₀ y) * g y) = fun _ => 0 := by
    funext n
    exact hren (bet (δ n)) (bet_renorm _ (hδpos n) (hδle n)) ψ hψ
  rw [e0] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds
