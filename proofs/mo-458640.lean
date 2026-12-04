import OMAStatements.S_mo_458640
open OMA.S_mo_458640
open Set
open scoped BigOperators

lemma mo458640_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : ι → κ → ℝ) (u : κ → ℝ) :
    (∑ i, p i * (∑ k, q i k * u k)) =
      ∑ k, (∑ i, p i * q i k) * u k := by
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem OMA.solution : type_of% @OMA.S_mo_458640.main := by
  classical
  intro n m r Ω A B hΩ hcompact _ hcoeff f hf x hx
  rcases hf with ⟨hcontinuous, hdifferentiable, hboundary, heqn⟩
  by_contra hfx
  let E (y : Fin n → ℝ) : ℝ := ∑ k, f y k * f y k
  have hE : ContinuousOn E (closure Ω) := by
    unfold E
    apply continuousOn_finsetSum
    intro k _
    have h := (continuous_apply k).comp_continuousOn hcontinuous
    exact h.mul h
  have hEx : 0 < E x := by
    have hcoord : ∃ k, f x k ≠ 0 := by
      by_contra! h
      apply hfx
      funext k
      exact h k
    obtain ⟨k, hk⟩ := hcoord
    exact (mul_self_pos.mpr hk).trans_le
      (Finset.single_le_sum (f := fun l => f x l * f x l)
        (fun l _ => mul_self_nonneg (f x l)) (Finset.mem_univ k))
  obtain ⟨z, hzc, hmax⟩ := hcompact.exists_isMaxOn ⟨x, hx⟩ hE
  have hEz : 0 < E z := hEx.trans_le (hmax hx)
  have hfz : f z ≠ 0 := by
    intro h
    simp [E, h] at hEz
  have hz : z ∈ Ω := by
    by_contra h
    have hzfront : z ∈ frontier Ω := by
      change z ∈ closure Ω \ interior Ω
      rw [hΩ.interior_eq]
      exact ⟨hzc, h⟩
    exact hfz (hboundary z hzfront)
  have hlocal : IsLocalMax E z := by
    filter_upwards [hΩ.mem_nhds hz] with y hy
    exact hmax (subset_closure hy)
  have hcoord (k : Fin m) : DifferentiableAt ℝ (fun y => f y k) z :=
    differentiableAt_pi.mp ((hdifferentiable z hz).differentiableAt (hΩ.mem_nhds hz)) k
  let D (k : Fin m) := fderiv ℝ (fun y => f y k) z
  let d (j : Fin n) (k : Fin m) := D k (Pi.single j 1)
  have hsq (k : Fin m) : HasFDerivAt (fun y => f y k * f y k)
      (f z k • D k + f z k • D k) z :=
    (hcoord k).hasFDerivAt.mul (hcoord k).hasFDerivAt
  have hDE : HasFDerivAt E (∑ k, (f z k • D k + f z k • D k)) z := by
    have hEq : E = ∑ k : Fin m, fun y => f y k * f y k := by
      funext y
      simp [E, Finset.sum_apply]
    rw [hEq]
    exact HasFDerivAt.sum (fun k _ => hsq k)
  have hcrit (j : Fin n) : (∑ k, f z k * d j k) = 0 := by
    have h := congrArg (fun T : (Fin n → ℝ) →L[ℝ] ℝ => T (Pi.single j 1))
      (hDE.fderiv.symm.trans hlocal.fderiv_eq_zero)
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.zero_apply] at h
    change (∑ k, (f z k * d j k + f z k * d j k)) = 0 at h
    rw [Finset.sum_add_distrib] at h
    linarith
  obtain ⟨L, a, hprincipal, hpositive⟩ := hcoeff z hz
  have hrow (l : Fin m) :
      (∑ j, a j * d j l) + (∑ k, (∑ i, L l i * B z i k) * f z k) = 0 := by
    have hA : (∑ i, L l i * (∑ j, ∑ k, A z i j k * d j k)) =
        ∑ j, a j * d j l := by
      calc
        _ = ∑ j, ∑ i, L l i * (∑ k, A z i j k * d j k) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          rw [mo458640_sum]
          simp [hprincipal l j, ite_mul]
    have h : (∑ i, L l i *
        ((∑ j, ∑ k, A z i j k * d j k) + (∑ k, B z i k * f z k))) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hi := heqn z hz i
      change (∑ j, ∑ k, A z i j k * d j k) + (∑ k, B z i k * f z k) = 0 at hi
      rw [hi, mul_zero]
    simpa only [mul_add, Finset.sum_add_distrib, hA, mo458640_sum] using h
  have htransport : (∑ l, f z l * (∑ j, a j * d j l)) = 0 := by
    calc
      _ = ∑ j, a j * (∑ l, f z l * d j l) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = 0 := by simp [hcrit]
  have hs : (∑ l, f z l *
      ((∑ j, a j * d j l) + (∑ k, (∑ i, L l i * B z i k) * f z k))) = 0 := by
    simp [hrow]
  simp_rw [mul_add, Finset.sum_add_distrib] at hs
  rw [htransport, zero_add] at hs
  apply (ne_of_gt (hpositive (f z) hfz))
  calc
    (∑ l, ∑ k, f z l * (∑ i, L l i * B z i k) * f z k) =
        ∑ l, f z l * (∑ k, (∑ i, L l i * B z i k) * f z k) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      exact mul_assoc _ _ _
    _ = 0 := hs
