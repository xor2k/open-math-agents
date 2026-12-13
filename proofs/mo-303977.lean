import OMAStatements.S_mo_303977
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

open MeasureTheory OMA.S_mo_303977

namespace WassersteinProof

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

noncomputable def cost (p : X × X) := ENNReal.ofReal (dist p.1 p.2 ^ 2)

lemma meas_cost : Measurable (cost (X := X)) :=
  ((continuous_fst.dist continuous_snd).pow 2).measurable.ennreal_ofReal

def costs (μ ν : Measure X) : Set ENNReal :=
  {c | ∃ π : Measure (X × X), π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧
    c = ∫⁻ p, cost p ∂π}

lemma swap_subset (μ ν : Measure X) : costs μ ν ⊆ costs ν μ := by
  rintro c ⟨π, h₁, h₂, rfl⟩
  refine ⟨π.map Prod.swap, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst measurable_swap]
    exact h₂
  · rw [Measure.map_map measurable_snd measurable_swap]
    exact h₁
  · rw [lintegral_map meas_cost measurable_swap]
    apply lintegral_congr
    intro p
    simp [cost, dist_comm]

lemma unique_coupling (x y : X) (π : Measure (X × X))
    (h₁ : π.map Prod.fst = Measure.dirac x)
    (h₂ : π.map Prod.snd = Measure.dirac y) : π = Measure.dirac (x, y) := by
  have hy : ∀ᵐ b ∂π.map Prod.snd, b = y := by
    rw [h₂, ae_dirac_eq]
    exact Filter.eventually_pure.mpr rfl
  have hm : Measurable (fun a : X => (a, y)) := measurable_id.prodMk measurable_const
  have he : (id : X × X → X × X) =ᵐ[π] (fun a : X => (a, y)) ∘ Prod.fst := by
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hy] with p hp
    exact Prod.ext rfl hp
  have h := Measure.map_congr (mβ := inferInstance) he
  rw [Measure.map_id, ← Measure.map_map hm measurable_fst, h₁, Measure.map_dirac' hm] at h
  exact h

end WassersteinProof

open WassersteinProof

theorem OMA.solution : type_of% @OMA.S_mo_303977.main := by
  intro X _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro μ ν
    change sInf (costs μ ν) ^ ((1 : ℝ) / 2) = sInf (costs ν μ) ^ ((1 : ℝ) / 2)
    rw [Set.Subset.antisymm (swap_subset μ ν) (swap_subset ν μ)]
  · intro μ
    have hd : Measurable (fun a : X => (a, a)) := measurable_id.prodMk measurable_id
    have hz : (0 : ENNReal) ∈ costs μ μ := by
      refine ⟨μ.map (fun a => (a, a)), ?_, ?_, ?_⟩
      · rw [Measure.map_map measurable_fst hd]
        exact Measure.map_id
      · rw [Measure.map_map measurable_snd hd]
        exact Measure.map_id
      · rw [lintegral_map meas_cost hd]
        simp [cost]
    change sInf (costs μ μ) ^ ((1 : ℝ) / 2) = 0
    rw [show sInf (costs μ μ) = 0 from le_antisymm (sInf_le hz) bot_le,
      ENNReal.zero_rpow_of_pos (by positivity)]
  · intro x y
    have hs : costs (Measure.dirac x) (Measure.dirac y) = {cost (x, y)} := by
      ext c
      constructor
      · rintro ⟨π, h₁, h₂, rfl⟩
        rw [unique_coupling x y π h₁ h₂, lintegral_dirac]
        exact Set.mem_singleton _
      · intro hc
        obtain rfl := Set.mem_singleton_iff.mp hc
        exact ⟨Measure.dirac (x, y), Measure.map_dirac' measurable_fst _,
          Measure.map_dirac' measurable_snd _, (lintegral_dirac _ cost).symm⟩
    change sInf (costs (Measure.dirac x) (Measure.dirac y)) ^ ((1 : ℝ) / 2) = _
    rw [hs, csInf_singleton, cost, ENNReal.ofReal_pow dist_nonneg, one_div]
    simpa using ENNReal.pow_rpow_inv_natCast (n := 2) (by decide)
      (ENNReal.ofReal (dist x y))
