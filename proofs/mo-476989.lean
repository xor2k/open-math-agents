import OMAStatements.S_mo_476989

open Filter Matrix OMA.S_mo_476989
open scoped Topology

private theorem strongLimit_of_dense {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} (hD : Dense D) {P : ℕ → E →L[ℂ] E} {A : E →L[ℂ] E}
    (hP : ∀ n, ‖P n‖ ≤ 1) (hA : ‖A‖ ≤ 1)
    (hEq : ∀ y ∈ D, ∀ᶠ n in atTop, P n y = A y) : StrongLimit P A := by
  have contract (T : E →L[ℂ] E) (hT : ‖T‖ ≤ 1) (u v : E) :
      dist (T u) (T v) ≤ dist u v := by
    rw [dist_eq_norm, dist_eq_norm, ← T.map_sub]
    simpa only [one_mul] using T.le_of_opNorm_le hT (u - v)
  intro x
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨y, hyBall, hyD⟩ := Metric.dense_iff.mp hD x (ε / 2) (half_pos hε)
  have hy : dist y x < ε / 2 := Metric.mem_ball.mp hyBall
  filter_upwards [hEq y hyD] with n hn
  calc
    dist (P n x) (A x) ≤ dist (P n x) (P n y) + dist (P n y) (A x) := dist_triangle _ _ _
    _ ≤ dist x y + dist y x := by
      simpa only [hn] using add_le_add (contract (P n) (hP n) x y) (contract A hA y x)
    _ < ε := by rw [dist_comm x y]; linarith

theorem OMA.solution : type_of% @OMA.S_mo_476989.main := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j)
      | (funext i; fin_cases i)
    all_goals
      norm_num [bellPlus, bellMinus, leftZ, rightZ, bellVector, Matrix.conjTranspose_apply,
        Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.mulVec_apply, dotProduct,
        Fin.sum_univ_succ]
  · intro E _ _ D P Q hD hnorm hAction
    have hP : StrongLimit P (ContinuousLinearMap.id ℂ E) :=
      strongLimit_of_dense hD (fun n => (hnorm n).1) ContinuousLinearMap.norm_id_le
        (fun y hy => (hAction y hy).mono fun _ hn => hn.1)
    have hQ : StrongLimit Q 0 :=
      strongLimit_of_dense hD (fun n => (hnorm n).2) (by simp)
        (fun y hy => (hAction y hy).mono fun _ hn => hn.2)
    refine ⟨hP, hQ, ?_, ?_, ?_⟩
    · intro x
      have hdiv : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
        refine tendsto_atTop_atTop.2 fun k => ⟨2 * k, ?_⟩
        intro n hn
        omega
      refine (((hP x).comp hdiv).if' (p := fun n => n % 2 = 0) tendsto_const_nhds).congr ?_
      intro n
      by_cases hn : n % 2 = 0 <;> simp [interleave, hn]
    · intro U hU
      apply ContinuousLinearMap.ext
      intro x
      have hUP : Tendsto (fun n => U (P n x)) atTop (𝓝 (U x)) :=
        (U.continuous.tendsto x).comp (hP x)
      exact tendsto_nhds_unique (hUP.congr fun n => hU n x) (hQ (U x))
    · intro x ℓ hℓ z hz
      have evenTendsto : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
        refine tendsto_atTop_atTop.2 fun k => ⟨k, ?_⟩
        intro n hn
        omega
      have oddTendsto : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := by
        refine tendsto_atTop_atTop.2 fun k => ⟨k, ?_⟩
        intro n hn
        omega
      have evenApply (n : ℕ) : interleave Q (ContinuousLinearMap.id ℂ E) (2 * n) = Q n := by
        have hmod : 2 * n % 2 = 0 := by omega
        have hdiv : 2 * n / 2 = n := by omega
        simp only [interleave, hmod, if_true, hdiv]
      have oddApply (n : ℕ) :
          interleave Q (ContinuousLinearMap.id ℂ E) (2 * n + 1) = ContinuousLinearMap.id ℂ E := by
        have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
        simp only [interleave, hmod, if_false]
      have hzEven : Tendsto (fun n => ℓ (Q n x)) atTop (𝓝 z) := by
        simpa only [Function.comp_def, evenApply] using hz.comp evenTendsto
      have hzOdd : Tendsto (fun _ : ℕ => ℓ x) atTop (𝓝 z) := by
        simpa only [Function.comp_def, oddApply, ContinuousLinearMap.id_apply] using
          hz.comp oddTendsto
      have hzero : Tendsto (fun n => ℓ (Q n x)) atTop (𝓝 0) := by
        have hQx : Tendsto (fun n => Q n x) atTop (𝓝 0) := hQ x
        simpa only [Function.comp_def, map_zero] using (ℓ.continuous.tendsto 0).comp hQx
      exact hℓ ((tendsto_nhds_unique hzOdd tendsto_const_nhds).symm.trans
        (tendsto_nhds_unique hzEven hzero))
