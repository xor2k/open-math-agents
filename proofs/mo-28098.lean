import OMAStatements.S_mo_28098

open scoped BigOperators Topology
open Filter OMA.S_mo_28098

namespace OMA.S_mo_28098

open Polynomial

private noncomputable def exponentialStep (p : ℝ × ℝ) : ℂ :=
  (p.2 : ℂ) * dslope Complex.exp 0 (Complex.I * (p.1 : ℂ) * (p.2 : ℂ))

-- adapted from `peel_one` in proofs/Erdos375.erdos_375.variants.log.R1.H2.lean
private lemma continuous_exponentialStep : Continuous exponentialStep := by
  have hs : Continuous (dslope Complex.exp (0 : ℂ)) := by
    apply Differentiable.continuous (𝕜 := ℂ)
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope univ_mem).2
      Complex.differentiable_exp.differentiableOn
  exact (by fun_prop : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ))).mul
    (hs.comp (by fun_prop))

private lemma exponentialStep_zero (t : ℝ) : exponentialStep (0, t) = (t : ℂ) := by
  simp [exponentialStep, dslope_same, Complex.deriv_exp]

-- adapted from `lowWaveFamily_identity` in proofs/wpc-local-smoothing-conjecture.R1.H1.R1.H1.lean
private lemma exponentialStep_eq {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    exponentialStep (h, t) = (Complex.I * (h : ℂ))⁻¹ * (planeWave h t - 1) := by
  have hf := sub_smul_dslope Complex.exp (0 : ℂ) (Complex.I * (h : ℂ) * (t : ℂ))
  simp only [sub_zero, smul_eq_mul, Complex.exp_zero] at hf
  have hne : Complex.I * (h : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hh)
  rw [planeWave, ← hf, mul_assoc, ← mul_assoc ((Complex.I * (h : ℂ))⁻¹),
    inv_mul_cancel₀ hne, one_mul]
  rfl

private lemma planeWave_add_nat_mul (a h t : ℝ) (j : ℕ) :
    planeWave (a + (j : ℝ) * h) t = planeWave h t ^ j * planeWave a t := by
  have he : Complex.I * ((a + (j : ℝ) * h : ℝ) : ℂ) * (t : ℂ) =
      (j : ℂ) * (Complex.I * (h : ℂ) * (t : ℂ)) + Complex.I * (a : ℂ) * (t : ℂ) := by
    push_cast
    ring
  simp only [planeWave, he, Complex.exp_add, Complex.exp_nat_mul]

/-- The affine change of variable preserves the degree bound of the amplitude polynomial. -/
private lemma exponentialStep_expand (q : Polynomial ℂ) (a : ℝ) {h : ℝ} (hh : h ≠ 0)
    (t : ℝ) :
    q.eval (exponentialStep (h, t)) * planeWave a t =
      ∑ j : Fin (q.natDegree + 1),
        (q.comp (C ((Complex.I * (h : ℂ))⁻¹) * (X - 1))).coeff j *
          planeWave (a + (j.val : ℝ) * h) t := by
  let p : Polynomial ℂ := C ((Complex.I * (h : ℂ))⁻¹) * (X - 1)
  have hp : p.natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (by simpa using (natDegree_sub_le (X : Polynomial ℂ) 1))
  have hdeg : (q.comp p).natDegree < q.natDegree + 1 := by
    have hle := natDegree_comp_le (p := q) (q := p)
    exact lt_of_le_of_lt (hle.trans (by simpa using Nat.mul_le_mul_left q.natDegree hp))
      (Nat.lt_succ_self _)
  have heval : p.eval (planeWave h t) = exponentialStep (h, t) := by
    simp [p, exponentialStep_eq hh t]
  rw [← heval, ← eval_comp, eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
  simp only [p, planeWave_add_nat_mul, mul_assoc]

private lemma approximate {m : ℕ} (q : Fin m → Polynomial ℂ) (a : Fin m → ℝ) (l u : ℝ) :
    ∃ c : ℕ → (k : Fin m) → Fin ((q k).natDegree + 1) → ℂ,
      TendstoUniformlyOn
        (fun n t => ∑ k, ∑ j : Fin ((q k).natDegree + 1),
          c n k j * planeWave (a k + (j.val : ℝ) / ((n : ℝ) + 1)) t)
        (amplitude q a) atTop (Set.Icc l u) := by
  let h (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let G : C(ℝ × ℝ, ℂ) :=
    ⟨fun p => ∑ k, (q k).eval (exponentialStep p) * planeWave (a k) p.2, by
      apply continuous_finsetSum _
      intro k _
      exact ((q k).continuous.comp continuous_exponentialStep).mul (by unfold planeWave; fun_prop)⟩
  have hlim : Tendsto (fun n => G.curry (h n)) atTop (𝓝 (G.curry 0)) :=
    G.curry.continuous.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hunif := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hlim)
    (Set.Icc l u) isCompact_Icc
  refine ⟨fun n k j => ((q k).comp (C ((Complex.I * (h n : ℂ))⁻¹) * (X - 1))).coeff j, ?_⟩
  have hne (n : ℕ) : h n ≠ 0 := by dsimp [h]; positivity
  have hsum (n : ℕ) (t : ℝ) : G.curry (h n) t =
      ∑ k, ∑ j : Fin ((q k).natDegree + 1),
        ((q k).comp (C ((Complex.I * (h n : ℂ))⁻¹) * (X - 1))).coeff j *
          planeWave (a k + (j.val : ℝ) / ((n : ℝ) + 1)) t := by
    change (∑ k, (q k).eval (exponentialStep (h n, t)) * planeWave (a k) t) = _
    apply Finset.sum_congr rfl
    intro k _
    simpa only [h, div_eq_mul_inv, one_mul] using exponentialStep_expand (q k) (a k) (hne n) t
  have hzero : (G.curry 0 : ℝ → ℂ) = amplitude q a := by
    funext t
    change (∑ k, (q k).eval (exponentialStep (0, t)) * planeWave (a k) t) = _
    simp only [exponentialStep_zero, amplitude]
  simpa only [hsum, hzero] using hunif

end OMA.S_mo_28098

theorem OMA.solution : type_of% @OMA.S_mo_28098.main := by
  intro m q a l u
  obtain ⟨c, hc⟩ := approximate q a l u
  refine ⟨⟨c, hc⟩, ?_⟩
  intro E hE A hA D hbound B hB hsmall t ht
  let f (n : ℕ) (x : ℝ) : ℂ :=
    ∑ i : ((k : Fin m) × Fin ((q k).natDegree + 1)),
      c n i.1 i.2 * planeWave (a i.1 + (i.2.val : ℝ) / ((n : ℝ) + 1)) x
  have hconv : TendstoUniformlyOn f (amplitude q a) atTop (Set.Icc l u) := by
    simpa only [f, Fintype.sum_sigma] using hc
  let K : ℝ := A ^ D
  have hK : 0 ≤ K := pow_nonneg hA _
  change ‖amplitude q a t‖ ≤ K * B
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (K + 1)
  have hKpos : 0 < K + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hKpos
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hconv δ hδ).exists
  have hsmallf (x : ℝ) (hx : x ∈ E) : ‖f n x‖ ≤ B + δ := by
    have he := hn x (hE hx)
    rw [dist_comm, dist_eq_norm] at he
    linarith only [he, norm_sub_norm_le (f n x) (amplitude q a x), hsmall x hx]
  have hlargef : ‖f n t‖ ≤ K * (B + δ) :=
    hbound (fun i => c n i.1 i.2) (fun i => a i.1 + (i.2.val : ℝ) / ((n : ℝ) + 1))
      (B + δ) (add_nonneg hB hδ.le) hsmallf t ht
  have he := hn t ht
  rw [dist_eq_norm] at he
  have hscale : (K + 1) * δ = ε := by
    dsimp [δ]
    field_simp [ne_of_gt hKpos]
  calc
    ‖amplitude q a t‖ ≤ ‖f n t‖ + δ := by
      linarith only [he, norm_sub_norm_le (amplitude q a t) (f n t)]
    _ ≤ K * (B + δ) + δ := add_le_add_left hlargef δ
    _ = K * B + ε := by rw [← hscale]; ring
