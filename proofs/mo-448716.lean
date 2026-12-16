import OMAStatements.S_mo_448716

open MvPolynomial

namespace OMA.S_mo_448716

lemma chain_aux {n : ℕ} (F : Fin n → MvPolynomial (Fin n) ℝ) (γ : ℝ → Fin n → ℝ) (t : ℝ)
    (h : HasDerivAt γ (fieldValue F (γ t)) t) (P : MvPolynomial (Fin n) ℝ) :
    HasDerivAt (fun s => eval (γ s) P) (eval (γ t) (mkDerivation ℝ F P)) t := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C, MvPolynomial.derivation_C, map_zero]
    exact hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X, Derivation.leibniz, mkDerivation_X, smul_eq_mul, map_add]
    have hi : HasDerivAt (fun s => γ s i) (fieldValue F (γ t) i) t := hasDerivAt_pi.1 h i
    refine (hp.mul hi).congr_deriv ?_
    simp only [fieldValue]
    ring

lemma poly_contDiff_aux {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ 1 (fun y : Fin n → ℝ => eval y P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (contDiff_apply ℝ ℝ i)

end OMA.S_mo_448716

open OMA.S_mo_448716 in
theorem OMA.solution : type_of% @OMA.S_mo_448716.main := by
  intro n F x
  constructor
  · rintro ⟨γ, ε, G, hε, hG, h0, hγ⟩
    let I : Ideal (MvPolynomial (Fin n) ℝ) := ⨅ t : Set.Ioo (-ε) ε, RingHom.ker (eval (γ t))
    have memI : ∀ P, P ∈ I ↔ ∀ t ∈ Set.Ioo (-ε) ε, eval (γ t) P = 0 := by
      intro P
      simp only [I, Submodule.mem_iInf, RingHom.mem_ker, Subtype.forall]
    have hfg : I.FG := IsNoetherian.noetherian I
    obtain ⟨m, Q, hQ⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hfg
    have hQI : ∀ i, Q i ∈ I := fun i => hQ ▸ Submodule.subset_span ⟨i, rfl⟩
    have spanI : ∀ P, P ∈ I → ∃ c : Fin m → MvPolynomial (Fin n) ℝ, ∑ j, c j * Q j = P := by
      intro P hP
      have : P ∈ Ideal.span (Set.range Q) := by
        show P ∈ Submodule.span _ _
        rw [hQ]; exact hP
      exact (Ideal.mem_span_range_iff_exists_fun).1 this
    have hDI : ∀ i, mkDerivation ℝ F (Q i) ∈ I := by
      intro i
      rw [memI]
      intro t ht
      have hd := chain_aux F γ t (hγ t ht).1 (Q i)
      have hz : (fun s => eval (γ s) (Q i)) =ᶠ[nhds t] fun _ => (0:ℝ) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact (memI _).1 (hQI i) s hs
      exact hd.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hz)
    choose A hA using fun i => spanI _ (hDI i)
    refine ⟨m, Q, A, ?_, ?_, fun i => (hA i).symm⟩
    · by_contra hcon
      push_neg at hcon
      obtain ⟨c, hc⟩ := spanI G ((memI G).2 (fun t ht => (hγ t ht).2))
      apply hG
      rw [← hc]
      simp [hcon]
    · intro i
      rw [← h0]
      exact (memI _).1 (hQI i) 0 ⟨by linarith, hε⟩
  · rintro ⟨m, Q, A, ⟨i0, hi0⟩, hx, hD⟩
    have hcd : ContDiff ℝ 1 (fieldValue F) := by
      rw [contDiff_pi]
      intro i
      exact poly_contDiff_aux (F i)
    obtain ⟨r, hr, ε, hε, hex⟩ :=
      hcd.contDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt (x₀ := x) 0
    obtain ⟨α, hα0, hα⟩ := hex x (Metric.mem_closedBall_self hr.le)
    simp only [zero_sub, zero_add] at hα
    have hch := fun t ht P => chain_aux F α t (hα t ht) P
    have hsub : ∀ t ∈ Set.Icc (-(ε/2)) (ε/2), t ∈ Set.Ioo (-ε) ε := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -(ε/2)) (b := ε/2)).exists_bound_of_continuousOn
      (f := fun s => ∑ i, ∑ j, |eval (α s) (A i j)|) (by
        intro t ht
        have hcP : ∀ i j, ContinuousAt (fun s => eval (α s) (A i j)) t :=
          fun i j => (hch t (hsub t ht) (A i j)).continuousAt
        apply ContinuousAt.continuousWithinAt
        fun_prop)
    have hBt : ∀ t ∈ Set.Icc (-(ε/2)) (ε/2), ∑ i, ∑ j, |eval (α t) (A i j)| ≤ B := by
      intro t ht
      have := hB t ht
      rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
    have hB0 : 0 ≤ B := le_trans (by positivity) (hBt 0 ⟨by linarith, by linarith⟩)
    let v : ℝ → (Fin m → ℝ) → (Fin m → ℝ) := fun t y i => ∑ j, eval (α t) (A i j) * y j
    have hlip : ∀ t ∈ Set.Ioo (-(ε/2)) (ε/2), LipschitzOnWith (Real.toNNReal B) (v t) Set.univ := by
      intro t ht
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro y z
      have hBt' := hBt t ⟨ht.1.le, ht.2.le⟩
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal B hB0]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i => ?_)
      simp only [v, Pi.sub_apply, ← Finset.sum_sub_distrib, ← mul_sub]
      rw [Real.norm_eq_abs]
      calc |∑ j, eval (α t) (A i j) * (y j - z j)|
          ≤ ∑ j, |eval (α t) (A i j) * (y j - z j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |eval (α t) (A i j)| * ‖y - z‖ := by
          apply Finset.sum_le_sum; intro j _
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have := norm_le_pi_norm (y - z) j
          simpa [Real.norm_eq_abs] using this
        _ = (∑ j, |eval (α t) (A i j)|) * ‖y - z‖ := by rw [Finset.sum_mul]
        _ ≤ B * ‖y - z‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          calc (∑ j, |eval (α t) (A i j)|) ≤ ∑ i', ∑ j, |eval (α t) (A i' j)| :=
                Finset.single_le_sum (f := fun i' => ∑ j, |eval (α t) (A i' j)|)
                  (fun i' _ => by positivity) (Finset.mem_univ i)
            _ ≤ B := hBt'
    let q : ℝ → Fin m → ℝ := fun s j => eval (α s) (Q j)
    have hq : ∀ t ∈ Set.Ioo (-(ε/2)) (ε/2),
        HasDerivAt q (v t (q t)) t ∧ q t ∈ (Set.univ : Set (Fin m → ℝ)) := by
      intro t ht
      have ht' : t ∈ Set.Ioo (-ε) ε := hsub t ⟨ht.1.le, ht.2.le⟩
      refine ⟨hasDerivAt_pi.2 (fun j => ?_), Set.mem_univ _⟩
      have := hch t ht' (Q j)
      rw [hD j, map_sum] at this
      simpa [v, q] using this
    have hz : ∀ t ∈ Set.Ioo (-(ε/2)) (ε/2),
        HasDerivAt (fun _ => (0 : Fin m → ℝ)) (v t ((fun _ => (0 : Fin m → ℝ)) t)) t ∧
          (fun _ => (0 : Fin m → ℝ)) t ∈ (Set.univ : Set (Fin m → ℝ)) := by
      intro t ht
      refine ⟨?_, Set.mem_univ _⟩
      have : v t 0 = 0 := by ext i; simp [v]
      simp only [this]
      exact hasDerivAt_const t 0
    have heq := ODE_solution_unique_of_mem_Ioo hlip (t₀ := 0) ⟨by linarith, by linarith⟩ hq hz
      (by ext j; simp [q, hα0, hx])
    refine ⟨α, ε/2, Q i0, by linarith, hi0, hα0, fun t ht => ⟨hα t (hsub t ⟨ht.1.le, ht.2.le⟩), ?_⟩⟩
    have := congrFun (heq ht) i0
    simpa [q] using this
