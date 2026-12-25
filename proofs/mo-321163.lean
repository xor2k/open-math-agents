import OMAStatements.S_mo_321163

open OMA.S_mo_321163
open scoped BigOperators RealInnerProductSpace

namespace OMA.P_mo_321163

lemma tangent {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {df : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ConvexOn ℝ Set.univ f) (hd : HasFDerivAt f df y)
    (x : EuclideanSpace ℝ (Fin n)) : df (x - y) ≤ f x - f y := by
  let p : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) := AffineMap.lineMap y x
  have hc : ConvexOn ℝ Set.univ (f ∘ p) := by
    simpa using hf.comp_affineMap p
  have hp : HasDerivAt p (x - y) (0 : ℝ) := AffineMap.hasDerivAt_lineMap
  have hh := hd.comp_hasDerivAt_of_eq (0 : ℝ) hp (by simp [p])
  have hs := hc.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    zero_lt_one hh
  simpa [slope_def_field, p, Function.comp_def] using hs

lemma sum_weight_nonpos {ι : Type*} [Fintype ι] {w r : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, r i ≤ 0) : ∑ i, w i * r i ≤ 0 :=
  Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) (hr i)

lemma lag_le_obj {n m k : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    {g : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {lam : Fin m → ℝ} {mu : Fin k → ℝ} (hx : IsFeasible a b g x)
    (hl : ∀ i, 0 ≤ lam i) (hm : ∀ j, 0 ≤ mu j) :
    lagrangian f a b g x lam mu ≤ f x := by
  have h₁ := sum_weight_nonpos hl (fun i => sub_nonpos.mpr (hx.1 i))
  have h₂ := sum_weight_nonpos hm hx.2
  unfold lagrangian
  linarith

lemma inv_bound {d z : ℝ} (hd : 0 < d) (hz : z ≤ d) : d⁻¹ * z ≤ 1 := by
  calc
    d⁻¹ * z ≤ d⁻¹ * d := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hd.le)
    _ = 1 := inv_mul_cancel₀ hd.ne'

end OMA.P_mo_321163

open OMA.P_mo_321163

theorem OMA.solution : type_of% @OMA.S_mo_321163.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro n m k f a b g y lam mu hl hm hmax hmin
    have hzero : f y ≤ lagrangian f a b g y lam mu := by
      simpa [lagrangian] using hmax (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl)
    have hy : IsFeasible a b g y := by
      constructor
      · intro i
        have h := hmax (fun j => lam j + if j = i then 1 else 0) mu
          (fun j => add_nonneg (hl j) (by split <;> norm_num)) hm
        simp only [lagrangian, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
        linarith
      · intro j
        have h := hmax lam (fun i => mu i + if i = j then 1 else 0) hl
          (fun i => add_nonneg (hm i) (by split <;> norm_num))
        simp only [lagrangian, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
        linarith
    have hn₁ : ∀ i, lam i * (⟪a i, y⟫ - b i) ≤ 0 :=
      fun i => mul_nonpos_of_nonneg_of_nonpos (hl i) (sub_nonpos.mpr (hy.1 i))
    have hn₂ : ∀ j, mu j * g j y ≤ 0 :=
      fun j => mul_nonpos_of_nonneg_of_nonpos (hm j) (hy.2 j)
    have hs₁ := Finset.sum_nonpos (s := Finset.univ) fun i _ => hn₁ i
    have hs₂ := Finset.sum_nonpos (s := Finset.univ) fun j _ => hn₂ j
    have hz₁ : (∑ i, lam i * (⟪a i, y⟫ - b i)) = 0 := by
      unfold lagrangian at hzero
      linarith
    have hz₂ : (∑ j, mu j * g j y) = 0 := by
      unfold lagrangian at hzero
      linarith
    exact ⟨hy,
      fun i => (Finset.sum_eq_zero_iff_of_nonpos fun i _ => hn₁ i).mp hz₁ i (Finset.mem_univ _),
      fun j => (Finset.sum_eq_zero_iff_of_nonpos fun j _ => hn₂ j).mp hz₂ j (Finset.mem_univ _),
      fun x hx => hzero.trans ((hmin x).trans (lag_le_obj hx hl hm))⟩
  · intro n m k f a b g y df dg lam mu hf hg hd he hy hl hm hc hk hstat
    have hzero : lagrangian f a b g y lam mu = f y := by simp [lagrangian, hc, hk]
    have hmin (x) : lagrangian f a b g y lam mu ≤ lagrangian f a b g x lam mu := by
      have h₁ : (∑ i, lam i * ⟪a i, x - y⟫) =
          (∑ i, lam i * (⟪a i, x⟫ - b i)) - ∑ i, lam i * (⟪a i, y⟫ - b i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [inner_sub_right]; ring
      have h₂ : (∑ j, mu j * dg j (x - y)) ≤
          (∑ j, mu j * g j x) - ∑ j, mu j * g j y := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (tangent (hg j) (he j) x) (hm j)
      have hs := hstat (x - y)
      have ht := tangent hf hd x
      unfold lagrangian
      linarith
    exact ⟨fun x hx => hzero.ge.trans ((hmin x).trans (lag_le_obj hx hl hm)), hmin, hzero⟩
  · intro n m k f a b g y df dg t ht hf hg hd he hy hstat x hx
    have h₁ : (∑ i, (b i - ⟪a i, y⟫)⁻¹ * ⟪a i, x - y⟫) ≤ (m : ℝ) := by
      calc
        _ ≤ ∑ _i : Fin m, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          rw [inner_sub_right]
          exact inv_bound (sub_pos.mpr (hy.1 i)) (sub_le_sub_right (hx.1 i) _)
        _ = _ := by simp
    have h₂ : (∑ j, (-g j y)⁻¹ * dg j (x - y)) ≤ (k : ℝ) := by
      calc
        _ ≤ ∑ _j : Fin k, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          apply inv_bound (neg_pos.mpr (hy.2 j))
          have h := tangent (hg j) (he j) x
          linarith [hx.2 j]
        _ = _ := by simp
    have h₃ := mul_le_mul_of_nonneg_left (tangent hf hd x) ht.le
    have hs := hstat (x - y)
    apply (le_div_iff₀ ht).2
    rw [mul_comm]
    linarith
