import OMAStatements.S_mo_280158

open OMA.S_mo_280158

namespace OMA.P280158

variable {L1 L2 L3 : Type} [NormedAddCommGroup L1] [NormedSpace ℝ L1]
  [NormedAddCommGroup L2] [NormedSpace ℝ L2] [NormedAddCommGroup L3] [NormedSpace ℝ L3]

lemma bound2 {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (b : L1 →L[ℝ] E →L[ℝ] F) (Q : F →L[ℝ] G) (x : L1) (y : E) :
    ‖Q (b x y)‖ ≤ (‖Q‖ * ‖b‖ + 1) * ‖x‖ * ‖y‖ := by
  have h1 := Q.le_opNorm (b x y)
  have h2 := b.le_opNorm₂ x y
  have hQ := norm_nonneg Q
  have hb := norm_nonneg b
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have h3 : ‖Q‖ * ‖b x y‖ ≤ ‖Q‖ * (‖b‖ * ‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left h2 hQ
  nlinarith [mul_nonneg hx hy]

lemma sq_diff (b : L1 →L[ℝ] L1 →L[ℝ] L2) (x y : L1) :
    b x x - b y y = b (x - y) x + b y (x - y) := by
  simp only [map_sub, ContinuousLinearMap.sub_apply]
  abel

end OMA.P280158

open OMA.P280158 in
theorem OMA.solution : type_of% @OMA.S_mo_280158.main := by
  intro L1 L2 L3 _ _ _ _ _ _ _ d1 d2 b b' H Q Q' hK
  obtain ⟨_, _, hder, hjac, hhodge, hHd⟩ := hK
  set C := ‖Q‖ * ‖b‖ + 1 with hC
  set C' := ‖Q'‖ * ‖b'‖ + 1 with hC'
  have hCpos : 0 < C := by positivity
  have hC'pos : 0 < C' := by positivity
  refine ⟨min (1 / (4 * C)) (1 / (4 * C')), lt_min (by positivity) (by positivity), ?_⟩
  intro t ht htε
  have ht1 : ‖t‖ < 1 / (4 * C) := lt_of_lt_of_le htε (min_le_left _ _)
  have ht2 : ‖t‖ < 1 / (4 * C') := lt_of_lt_of_le htε (min_le_right _ _)
  have hCt : C * ‖t‖ ≤ 1 / 4 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * C)).1 ht1
    nlinarith
  have hC't : C' * ‖t‖ ≤ 1 / 4 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * C')).1 ht2
    nlinarith
  have htn := norm_nonneg t
  set f : L1 → L1 := fun x => t - (1 / 2 : ℝ) • Q (b x x) with hf
  -- contraction estimate on the ball of radius 2 norm(t)
  have hcontr : ∀ x y : L1, ‖x‖ ≤ 2 * ‖t‖ → ‖y‖ ≤ 2 * ‖t‖ →
      ‖f x - f y‖ ≤ (1 / 2) * ‖x - y‖ := by
    intro x y hx hy
    have e : f x - f y = -((1 / 2 : ℝ) • (Q (b (x - y) x) + Q (b y (x - y)))) := by
      simp only [hf]
      rw [← map_add, ← sq_diff, map_sub, smul_sub]
      abel
    rw [e, norm_neg, norm_smul]
    have b1 := bound2 b Q (x - y) x
    have b2 := bound2 b Q y (x - y)
    have hn := norm_add_le (Q (b (x - y) x)) (Q (b y (x - y)))
    have hxy := norm_nonneg (x - y)
    have hxn := norm_nonneg x
    have hyn := norm_nonneg y
    have k1 : C * ‖x - y‖ * ‖x‖ ≤ C * ‖x - y‖ * (2 * ‖t‖) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    have k2 : C * ‖y‖ * ‖x - y‖ ≤ C * (2 * ‖t‖) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hCpos.le) hxy
    have k3 : C * (2 * ‖t‖) * ‖x - y‖ ≤ 1 / 2 * ‖x - y‖ := by nlinarith
    simp only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith
  have hmaps : ∀ x : L1, ‖x‖ ≤ 2 * ‖t‖ → ‖f x‖ ≤ 2 * ‖t‖ := by
    intro x hx
    have b1 := bound2 b Q x x
    have hxn := norm_nonneg x
    have h1 : ‖f x‖ ≤ ‖t‖ + (1 / 2) * ‖Q (b x x)‖ := by
      simp only [hf]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 : C * ‖x‖ * ‖x‖ ≤ C * (2 * ‖t‖) * (2 * ‖t‖) := by
      have := mul_le_mul hx hx hxn (by positivity)
      nlinarith
    nlinarith
  refine ⟨?_, ?_⟩
  · -- existence and uniqueness
    set r := 2 * ‖t‖ with hr
    have hr0 : 0 ≤ r := by positivity
    haveI : CompleteSpace (Metric.closedBall (0 : L1) r) :=
      (Metric.isClosed_closedBall).completeSpace_coe
    haveI : Nonempty (Metric.closedBall (0 : L1) r) :=
      ⟨⟨0, Metric.mem_closedBall_self hr0⟩⟩
    let F : Metric.closedBall (0 : L1) r → Metric.closedBall (0 : L1) r := fun x =>
      ⟨f x, by
        have h := x.2
        rw [mem_closedBall_zero_iff] at h ⊢
        exact hmaps x h⟩
    let K : NNReal := ⟨1 / 2, by norm_num⟩
    have hK1 : K < 1 := by
      rw [← NNReal.coe_lt_coe]
      show (1 / 2 : ℝ) < ((1 : NNReal) : ℝ)
      rw [NNReal.coe_one]
      norm_num
    have hF : ContractingWith K F := by
      refine ⟨hK1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      have hx := x.2
      have hy := y.2
      rw [mem_closedBall_zero_iff] at hx hy
      exact hcontr x y hx hy
    set p := ContractingWith.fixedPoint F hF with hp
    have hfix : F p = p := ContractingWith.fixedPoint_isFixedPt hF
    have hpv : f p = p := congrArg Subtype.val hfix
    have hpn : ‖(p : L1)‖ ≤ r := by
      have := p.2
      rwa [mem_closedBall_zero_iff] at this
    refine ⟨p, ⟨hpn, hpv.symm⟩, ?_⟩
    rintro y ⟨hy, hyeq⟩
    have hyf : f y = y := hyeq.symm
    have h := hcontr y p hy hpn
    rw [hyf, hpv] at h
    have hn := norm_nonneg (y - (p : L1))
    have : ‖y - (p : L1)‖ = 0 := by linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  · -- Maurer-Cartan iff obstruction
    intro φ hφ hφeq
    set x := b φ φ with hxdef
    constructor
    · intro hMC
      have := congrArg H hMC
      rw [map_add, hHd, zero_add, map_smul, map_zero] at this
      have h2 : (1 / 2 : ℝ) ≠ 0 := by norm_num
      exact (smul_eq_zero.1 this).resolve_left h2
    · intro hHx
      set ψ := d1 φ + (1 / 2 : ℝ) • x with hψ
      have hd1 : d1 φ = -((1 / 2 : ℝ) • d1 (Q x)) := by
        conv_lhs => rw [hφeq]
        rw [map_sub, ht, map_smul]
        abel
      have hx : x = d1 (Q x) + Q' (d2 x) := by
        have := hhodge x
        rw [hHx, zero_add] at this
        exact this
      have hx' : (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • d1 (Q x) + (1 / 2 : ℝ) • Q' (d2 x) := by
        rw [← smul_add, ← hx]
      have hb : b' φ (d1 φ) = b' φ ψ := by
        rw [hψ, map_add, map_smul, hxdef, hjac, smul_zero, add_zero]
      have hψeq : ψ = Q' (b' φ ψ) := by
        calc ψ = d1 φ + (1 / 2 : ℝ) • x := rfl
          _ = (1 / 2 : ℝ) • Q' (d2 x) := by rw [hd1, hx']; abel
          _ = Q' (b' φ ψ) := by
            rw [hxdef, hder, hb, map_smul, smul_smul]
            norm_num
      have hest := bound2 b' Q' φ ψ
      rw [← hψeq] at hest
      have hψn := norm_nonneg ψ
      have hφn := norm_nonneg φ
      have k1 : C' * ‖φ‖ * ‖ψ‖ ≤ C' * (2 * ‖t‖) * ‖ψ‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ hC'pos.le) hψn
      have k2 : C' * (2 * ‖t‖) * ‖ψ‖ ≤ 1 / 2 * ‖ψ‖ := by nlinarith
      have : ‖ψ‖ = 0 := by linarith
      exact norm_eq_zero.1 this
