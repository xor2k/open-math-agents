import OMAStatements.S_arxiv_2509_25105

open scoped ContDiff
open MeasureTheory
open OMA.S_arxiv_2509_25105

private lemma continuous_coordDeriv (i : Fin 3) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) : Continuous (coordDeriv i f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma integral_periodic_divergence (f : Fin 3 → Space → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hp : ∀ i, UnitPeriodic (f i)) :
    (∫ x in Set.Icc (0 : Space) 1, ∑ i, coordDeriv i (f i) x) = 0 := by
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' (0 : Space) (1 : Space)
    (by intro i; exact zero_le_one) f (fun i => fderiv ℝ (f i)) ∅ Set.countable_empty
    (fun i => (hf i).continuous.continuousOn)
    (fun x _ i => ((hf i).differentiable (by simp) x).hasFDerivAt)
    ((continuous_finsetSum _ fun i _ => continuous_coordDeriv i (hf i)).integrableOn_Icc)
  change (∫ x in Set.Icc (0 : Space) 1, ∑ i, fderiv ℝ (f i) x (Pi.single i 1)) = 0
  rw [hdiv]
  apply Finset.sum_eq_zero
  intro i _
  have hface : (fun x : Fin 2 → ℝ => f i (i.insertNth 1 x)) =
      fun x => f i (i.insertNth 0 x) := by
    funext x
    simpa only [Fin.insertNth_apply_same, zero_add, Fin.update_insertNth] using
      hp i i (i.insertNth 0 x)
  change (∫ x in _, f i (i.insertNth 1 x)) - (∫ x in _, f i (i.insertNth 0 x)) = 0
  rw [hface, sub_self]

private lemma coordDeriv_mul (i : Fin 3) {f g : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordDeriv i (fun y => f y * g y) x =
      f x * coordDeriv i g x + g x * coordDeriv i f x := by
  simp only [coordDeriv, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25105.main := by
  intro u v w hu hv hw hpu hpv hpw hdiv
  let p : Space → ℝ := fun x => ∑ j, v j x * w j x
  let flux (i : Fin 3) (x : Space) := u i x * p x
  have hp : ContDiff ℝ ∞ p := ContDiff.sum fun j _ => (hv j).mul (hw j)
  have hflux : ∀ i, ContDiff ℝ ∞ (flux i) := fun i => (hu i).mul hp
  have hperiodic : ∀ i, UnitPeriodic (flux i) := by
    intro i k x
    simp only [flux, p, hpu i k x, hpv _ k x, hpw _ k x]
  have hzero := integral_periodic_divergence flux hflux hperiodic
  let integrand (a b : Fin 3 → Space → ℝ) (x : Space) :=
    ∑ i, u i x * ∑ j, a j x * coordDeriv i (b j) x
  have hint (a b : Fin 3 → Space → ℝ) (ha : ∀ j, ContDiff ℝ ∞ (a j))
      (hb : ∀ j, ContDiff ℝ ∞ (b j)) :
      IntegrableOn (integrand a b) (Set.Icc (0 : Space) 1) :=
    (continuous_finsetSum _ fun i _ => (hu i).continuous.mul
      (continuous_finsetSum _ fun j _ =>
        (ha j).continuous.mul (continuous_coordDeriv i (hb j)))).integrableOn_Icc
  have hpDeriv (i : Fin 3) (x : Space) :
      coordDeriv i p x = (∑ j, v j x * coordDeriv i (w j) x) +
        ∑ j, w j x * coordDeriv i (v j) x := by
    have hdv (j : Fin 3) := (hv j).differentiable (by simp) x
    have hdw (j : Fin 3) := (hw j).differentiable (by simp) x
    calc
      coordDeriv i p x = ∑ j, coordDeriv i (fun y => v j y * w j y) x := by
        simp only [p, coordDeriv,
          fderiv_fun_sum (u := Finset.univ) (A := fun j y => v j y * w j y)
            (fun j _ => (hdv j).mul (hdw j)), sum_apply]
      _ = _ := by
        simp only [coordDeriv_mul i (hdv _) (hdw _), Finset.sum_add_distrib]
  have hpoint (x : Space) :
      (∑ i, coordDeriv i (flux i) x) = integrand v w x + integrand w v x := by
    calc
      _ = ∑ i, (u i x * ((∑ j, v j x * coordDeriv i (w j) x) +
          ∑ j, w j x * coordDeriv i (v j) x) + p x * coordDeriv i (u i) x) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show coordDeriv i (flux i) x =
          u i x * coordDeriv i p x + p x * coordDeriv i (u i) x from
            coordDeriv_mul i ((hu i).differentiable (by simp) x)
              (hp.differentiable (by simp) x), hpDeriv]
      _ = integrand v w x + integrand w v x + p x * (∑ i, coordDeriv i (u i) x) := by
        simp only [integrand, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      _ = _ := by rw [hdiv x, mul_zero, add_zero]
  simp only [hpoint] at hzero
  rw [integral_add (hint v w hv hw) (hint w v hw hv)] at hzero
  change -(∫ x in Set.Icc (0 : Space) 1, integrand v w x) =
    -(-(∫ x in Set.Icc (0 : Space) 1, integrand w v x))
  rw [neg_neg]
  linarith
