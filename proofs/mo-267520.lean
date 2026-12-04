import OMAStatements.S_mo_267520

open OMA.S_mo_267520

theorem OMA.solution : type_of% @OMA.S_mo_267520.main := by
  have ha : ContDiff ℝ (⊤ : ℕ∞) a :=
    Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have haDiff : Differentiable ℝ a := ha.differentiable (by simp)
  refine ⟨ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    change deriv a t = 0
    rcases ht with ht | ht
    · apply IsLocalMin.deriv_eq_zero
      have hzero : a t = 0 := Real.smoothTransition.zero_of_nonpos ht.le
      exact Filter.Eventually.of_forall fun s => by
        change a t ≤ a s
        rw [hzero]
        exact Real.smoothTransition.nonneg s
    · apply IsLocalMax.deriv_eq_zero
      have hone : a t = 1 := Real.smoothTransition.one_of_one_le ht.le
      exact Filter.Eventually.of_forall fun s => by
        change a s ≤ a t
        rw [hone]
        exact Real.smoothTransition.le_one s
  · intro x t
    constructor
    · change HasDerivAt (fun s : ℝ => x.1 + s * x.2 + a s)
        (deriv (fun p : ℝ => p ^ 2 / 2 + b t * p) x.2) t
      have hquad : HasDerivAt (fun p : ℝ => p ^ 2 / 2) x.2 x.2 :=
        ((hasDerivAt_pow 2 x.2).div_const 2).congr_deriv (by norm_num <;> ring)
      have hmul : HasDerivAt (fun p : ℝ => b t * p) (b t) x.2 :=
        hasDerivAt_const_mul (b t)
      have hH : HasDerivAt (fun p : ℝ => p ^ 2 / 2 + b t * p) (x.2 + b t) x.2 :=
        hquad.add hmul
      rw [hH.deriv]
      have hlinear : HasDerivAt (fun s : ℝ => s * x.2) x.2 t :=
        hasDerivAt_mul_const x.2
      have hb : HasDerivAt a (b t) t := (haDiff t).hasDerivAt
      exact (hlinear.const_add x.1).add hb
    · change HasDerivAt (fun _ : ℝ => x.2)
        (-deriv (fun _ : ℝ => x.2 ^ 2 / 2 + b t * x.2) (trajectory x t).1) t
      rw [deriv_const, neg_zero]
      exact hasDerivAt_const t x.2
  · intro x t ht
    have hzero : a t = 0 := Real.smoothTransition.zero_of_nonpos ht
    change (x.1 + t * x.2 + a t, x.2) = (x.1 + t * x.2, x.2)
    rw [hzero, add_zero]
  · intro x t ht
    have hone : a t = 1 := Real.smoothTransition.one_of_one_le ht
    change (x.1 + t * x.2 + a t, x.2) = (x.1 + 1 + t * x.2, x.2)
    rw [hone, add_right_comm x.1 (t * x.2) 1]
  · have hinv : Function.LeftInverse C C := by
      intro x
      exact neg_neg x
    let L := -(ContinuousLinearMap.id ℝ Phase)
    have hL (y : Phase) : L y = -y := by
      simp [L]
    have hC : (L : Phase → Phase) = C := by
      funext y
      exact hL y
    have hc : ContDiff ℝ (⊤ : ℕ∞) C := by
      rw [← hC]
      exact L.contDiff
    refine ⟨hinv, hinv, hc, hc, ?_⟩
    intro x u v
    have hD : HasFDerivAt C L x := by
      rw [← hC]
      exact L.hasFDerivAt
    rw [hD.fderiv, hL u, hL v]
    change (-u.1) * (-v.2) - (-u.2) * (-v.1) = u.1 * v.2 - u.2 * v.1
    simp only [neg_mul_neg]
  · intro heq
    have h := congrArg (fun f : Phase → Phase => (f (0, 0)).1) heq
    change -(-(0 : ℝ) + 1) = (0 : ℝ) + 1 at h
    norm_num at h
