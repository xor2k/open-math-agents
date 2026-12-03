import OMAStatements.S_arxiv_2602_11999
import Mathlib

open MeasureTheory

private lemma integral_swap_antisymm {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (f : X × Y → ℝ) (g : Y × X → ℝ)
    (hfg : ∀ z, f z = -g z.swap)
    (hg : Integrable g (ν.prod μ)) :
    (∫ z, f z ∂μ.prod ν) = - (∫ z, g z ∂ν.prod μ) := by
  have h1 : (fun z => f z) = (fun z => -g z.swap) := funext hfg
  rw [h1, integral_neg]
  congr 1
  have hswap : (μ.prod ν).map Prod.swap = ν.prod μ := Measure.prod_swap
  rw [← hswap] at hg ⊢
  exact (integral_map measurable_swap.aemeasurable hg.aestronglyMeasurable).symm

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_11999.main := by
  intro I _ X _ μ μ' _ _ k hk hint
  have hdiff : ∀ i j,
      OMA.S_arxiv_2602_11999.differencePairing (μ i) (μ' i) (μ j) (μ' j) (k i j) =
        - OMA.S_arxiv_2602_11999.differencePairing (μ j) (μ' j) (μ i) (μ' i) (k j i) := by
    intro i j
    unfold OMA.S_arxiv_2602_11999.differencePairing
    have h1 := integral_swap_antisymm (μ i) (μ j) (k i j) (k j i) (hk i j) (hint j i).1
    have h2 := integral_swap_antisymm (μ i) (μ' j) (k i j) (k j i) (hk i j) (hint j i).2.2.1
    have h3 := integral_swap_antisymm (μ' i) (μ j) (k i j) (k j i) (hk i j) (hint j i).2.1
    have h4 := integral_swap_antisymm (μ' i) (μ' j) (k i j) (k j i) (hk i j) (hint j i).2.2.2
    linarith
  have hsum : (∑ i, ∑ j, OMA.S_arxiv_2602_11999.differencePairing (μ i) (μ' i) (μ j) (μ' j) (k i j)) +
      (∑ i, ∑ j, OMA.S_arxiv_2602_11999.differencePairing (μ i) (μ' i) (μ j) (μ' j) (k i j)) = 0 := by
    conv_lhs =>
      rhs
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    rw [hdiff i j]
    ring
  linarith
