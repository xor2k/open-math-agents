import OMAStatements.S_mo_263791
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2

open Matrix MeasureTheory Finset OMA.S_mo_263791
open scoped BigOperators

private theorem scalarTail (n : ℕ) (hn : 0 < n) (b : ℝ) (hb : 0 ≤ b) (hb' : b < 1) :
    ∃ p lo hi : ℝ, 0 < p ∧ p < 1 ∧ 0 < lo ∧ lo < hi ∧
      (1 - p) * lo + p * hi = 1 ∧ b < lowerTail n p lo hi := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let p : ℝ := (1 - b) / (2 * n)
  have hp : 0 < p := div_pos (sub_pos.mpr hb') (by positivity)
  have hp' : p < 1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
  let hi : ℝ := 1 / 4 + 3 / (4 * p)
  have hhi : (1 / 4 : ℝ) < hi := lt_add_of_pos_right _ (by positivity)
  have hmean : (1 - p) * (1 / 4) + p * hi = 1 := by
    dsimp [hi]
    field_simp
    ring
  refine ⟨p, 1 / 4, hi, hp, hp', by norm_num, hhi, hmean, ?_⟩
  have hnp : (n : ℝ) * p = (1 - b) / 2 := by
    dsimp [p]
    field_simp
  have hBernoulli : 1 - (n : ℝ) * p ≤ (1 - p) ^ n := by
    simpa [sub_eq_add_neg] using
      one_add_mul_le_pow (a := -p) (by linarith : (-2 : ℝ) ≤ -p) n
  -- The empty set of high draws contributes the all-low probability.
  have hallLow : (1 - p) ^ n ≤ lowerTail n p (1 / 4) hi := by
    unfold lowerTail
    have hbelow : (n : ℝ) * (1 / 4) < (n : ℝ) / 2 := by linarith
    refine le_trans ?_ (single_le_sum (fun s _ => by split <;> positivity)
      (mem_univ (∅ : Finset (Fin n))))
    simp only [card_empty, Nat.cast_zero, zero_mul, zero_add, Nat.sub_zero, if_pos hbelow,
      pow_zero, one_mul, le_refl]
  exact (by linarith : b < 1 - (n : ℝ) * p).trans_le (hBernoulli.trans hallLow)

private theorem entryMean_posDef {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Matrix ι ι ℝ)
    (hInt : ∀ i j, Integrable (fun ω => X ω i j) μ)
    (hX : ∀ᵐ ω ∂μ, (X ω).PosDef) : (entryMean μ X).PosDef := by
  classical
  refine posDef_iff_dotProduct_mulVec.mpr ⟨IsHermitian.ext ?_, ?_⟩
  · intro i j
    simp only [star_trivial, entryMean]
    apply integral_congr_ae
    filter_upwards [hX] with ω hω
    simpa only [star_trivial] using hω.isHermitian.apply i j
  · intro x hx
    let f : Ω → ℝ := fun ω => ∑ i, ∑ j, x i * (X ω i j * x j)
    have hTerms (i j : ι) : Integrable (fun ω => x i * (X ω i j * x j)) μ :=
      ((hInt i j).mul_const (x j)).const_mul (x i)
    have hRows (i : ι) : Integrable (fun ω => ∑ j, x i * (X ω i j * x j)) μ :=
      integrable_finsetSum univ (fun j _ => hTerms i j)
    have hf : Integrable f μ := integrable_finsetSum univ (fun i _ => hRows i)
    have hpos : ∀ᵐ ω ∂μ, 0 < f ω := by
      filter_upwards [hX] with ω hω
      simpa only [f, star_trivial, dotProduct, mulVec, mul_sum] using
        hω.dotProduct_mulVec_pos hx
    have hnneg : 0 ≤ᵐ[μ] f := hpos.mono fun _ h => h.le
    have hIntegral : 0 < ∫ ω, f ω ∂μ := by
      refine (integral_nonneg_of_ae hnneg).lt_of_ne' ?_
      intro hzero
      have hvanish := (integral_eq_zero_iff_of_nonneg_ae hnneg hf).mp hzero
      have hfalse : ∀ᵐ ω ∂μ, False := by
        filter_upwards [hpos, hvanish] with ω hp hz
        exact hp.ne' hz
      exact (NeZero.ne μ) (by simpa using hfalse)
    have heq : ∫ ω, f ω ∂μ = star x ⬝ᵥ (entryMean μ X *ᵥ x) := by
      unfold f
      rw [integral_finsetSum univ (fun i _ => hRows i)]
      simp only [star_trivial, dotProduct, mulVec, mul_sum, entryMean]
      apply sum_congr rfl
      intro i _
      rw [integral_finsetSum univ (fun j _ => hTerms i j)]
      simp only [integral_const_mul, integral_mul_const]
    exact heq ▸ hIntegral

private theorem posDef_lowerBound {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ (M - c • 1).PosSemidef := by
  let q : EuclideanSpace ℝ ι → ℝ := fun v => v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)
  have hcont : Continuous q := by
    simp only [q, dotProduct, mulVec]
    exact continuous_finsetSum _ fun i _ =>
      (PiLp.continuous_apply 2 _ i).mul <|
        continuous_finsetSum _ fun j _ => continuous_const.mul (PiLp.continuous_apply 2 _ j)
  obtain ⟨v, hv, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont.continuousOn
  have hvne : v.ofLp ≠ 0 := by
    intro hz
    have hvn := mem_sphere_zero_iff_norm.mp hv
    have : v = 0 := WithLp.ofLp_injective 2 hz
    simp [this] at hvn
  have hpos : 0 < q v := by simpa only [q, star_trivial] using hM.dotProduct_mulVec_pos hvne
  refine ⟨q v, hpos, posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩⟩
  · exact hM.isHermitian.sub ((isHermitian_one : IsHermitian (1 : Matrix ι ι ℝ)).smul
      (IsSelfAdjoint.of_nonneg hpos.le))
  · intro x
    by_cases hx : x = 0
    · simp [hx]
    let y : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hy : y ≠ 0 := fun hy => hx (congrArg (WithLp.ofLp (p := 2)) hy)
    have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let z : EuclideanSpace ℝ ι := (‖y‖⁻¹ : ℝ) • y
    have hz : z ∈ Metric.sphere 0 1 :=
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hy)
    have hscaled : ‖y‖ • z = y := by
      dsimp [z]
      rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
    have hscale : q y = ‖y‖ ^ 2 * q z := by
      calc
        q y = q (‖y‖ • z) := congrArg q hscaled.symm
        _ = _ := by
          simp only [q, WithLp.ofLp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, pow_two, mul_assoc]
    have hsq : x ⬝ᵥ x = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [dotProduct, y, pow_two]
    have hle : q v ≤ q z := hmin hz
    have hquad := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖y‖)
    rw [← hscale] at hquad
    simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hsq, sub_nonneg, mul_comm (q v)] using hquad

private def atomCount {n m : ℕ} (s : Fin n → Fin m) (a : Fin m) : ℕ :=
  (univ.filter fun j => s j = a).card

private theorem word_posDef {d n m : ℕ} (hn : 0 < n) (p : Fin m → ℝ)
    (hmass : ∑ a, p a = 1) (A : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ a, (A a).PosDef) (s : Fin n → Fin m)
    (hCount : ∀ a, (n : ℝ) * p a / 2 ≤ atomCount s a) :
    ((1 / (n : ℝ)) • (∑ j, A (s j)) - (1 / 2 : ℝ) • (∑ a, p a • A a)).PosDef := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let c (a : Fin m) : ℝ := (atomCount s a : ℝ) / n - p a / 2
  have hc (a : Fin m) : 0 ≤ c a := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hnR).mpr
    calc
      p a / 2 * (n : ℝ) = (n : ℝ) * p a / 2 := by ring
      _ ≤ _ := hCount a
  have htotal : ∑ a : Fin m, atomCount s a = n := by
    simpa [atomCount] using
      (sum_card_fiberwise_eq_card_filter (univ : Finset (Fin n)) (univ : Finset (Fin m)) s)
  have htotalR : ∑ a : Fin m, (atomCount s a : ℝ) = n := by exact_mod_cast htotal
  have hsum : ∑ a, c a = 1 / 2 := by
    simp only [c, sum_sub_distrib, ← sum_div, htotalR, hmass, div_self hnR.ne']
    norm_num
  -- The positive total supplies a strictly positive coefficient.
  have hex : ∃ a, 0 < c a := by
    by_contra! h
    have hnonpos : ∑ a, c a ≤ 0 := sum_nonpos (fun a _ => h a)
    linarith
  obtain ⟨a, ha⟩ := hex
  have hrest : (∑ b ∈ univ.erase a, c b • A b).PosSemidef :=
    posSemidef_sum _ fun b _ => (hA b).posSemidef.smul (hc b)
  have hco : (∑ b, c b • A b).PosDef := by
    rw [← add_sum_erase univ (fun b => c b • A b) (mem_univ a)]
    exact ((hA a).smul ha).add_posSemidef hrest
  have hgroup : ∑ a, (atomCount s a : ℝ) • A a = ∑ j, A (s j) := by
    calc
      ∑ a, (atomCount s a : ℝ) • A a =
          ∑ a : Fin m, ∑ _j ∈ univ.filter (fun j => s j = a), A a := by
        apply sum_congr rfl
        intro a _
        rw [sum_const, Nat.cast_smul_eq_nsmul]
        rfl
      _ = _ := sum_fiberwise' univ s A
  have heq : (1 / (n : ℝ)) • (∑ j, A (s j)) -
      (1 / 2 : ℝ) • (∑ a, p a • A a) = ∑ a, c a • A a := by
    rw [← hgroup, smul_sum, smul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    simp only [c, sub_smul, smul_smul]
    rw [show (1 / (n : ℝ)) * atomCount s a = (atomCount s a : ℝ) / n by ring,
      show (1 / 2 : ℝ) * p a = p a / 2 by ring]
  rwa [heq]

/-- An exponential moment bound for the count of one atom. -/
private theorem atomTail {m : ℕ} (n : ℕ) (p : Fin m → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hmass : ∑ a, p a = 1) (a : Fin m) :
    (∑ s : Fin n → Fin m, if (atomCount s a : ℝ) < (n : ℝ) * p a / 2
      then ∏ j, p (s j) else 0) ≤ Real.exp (-(n : ℝ) * p a / 8) := by
  classical
  let w (s : Fin n → Fin m) : ℝ := ∏ j, p (s j)
  let t (i : Fin m) : ℝ := -(if i = a then 1 else 0 : ℝ) / 2
  let c : ℝ := (n : ℝ) * p a / 4
  have hw (s : Fin n → Fin m) : 0 ≤ w s := prod_nonneg fun j _ => hp (s j)
  have hpoint (s : Fin n → Fin m) :
      (if (atomCount s a : ℝ) < (n : ℝ) * p a / 2 then w s else 0) ≤
        Real.exp c * ∏ j, (p (s j) * Real.exp (t (s j))) := by
    by_cases hs : (atomCount s a : ℝ) < (n : ℝ) * p a / 2
    · have hcount : (atomCount s a : ℝ) = ∑ j, if s j = a then 1 else 0 := by
        rw [← sum_filter]
        simp [atomCount]
      have hsum : ∑ j, t (s j) = -(atomCount s a : ℝ) / 2 := by
        simp only [t, ← sum_div, sum_neg_distrib, ← hcount]
      have he : 1 ≤ Real.exp (c + ∑ j, t (s j)) := by
        apply Real.one_le_exp
        rw [hsum]
        dsimp [c]
        linarith
      rw [if_pos hs, prod_mul_distrib, ← Real.exp_sum, mul_left_comm, ← Real.exp_add]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he (hw s)
    · rw [if_neg hs]
      exact mul_nonneg (Real.exp_nonneg _) (prod_nonneg fun j _ =>
        mul_nonneg (hp _) (Real.exp_nonneg _))
  have hExp : Real.exp (-(1 / 2 : ℝ)) ≤ 5 / 8 := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  let D : ℝ := ∑ i : Fin m, p i * Real.exp (t i)
  have hD₀ : 0 ≤ D := sum_nonneg fun i _ => mul_nonneg (hp i) (Real.exp_nonneg _)
  have hD : D ≤ Real.exp (-(3 / 8) * p a) := by
    have hsplit (i : Fin m) : p i * Real.exp (t i) =
        p i + if i = a then p a * (Real.exp (-(1 / 2 : ℝ)) - 1) else 0 := by
      by_cases hi : i = a
      · subst i
        simp [t, neg_div]
        ring
      · simp [t, hi]
    calc
      D = 1 + p a * (Real.exp (-(1 / 2 : ℝ)) - 1) := by
        simp [D, hsplit, sum_add_distrib, hmass]
      _ ≤ 1 - (3 / 8) * p a := by linarith [mul_le_mul_of_nonneg_left hExp (hp a)]
      _ ≤ _ := by simpa only [neg_mul] using Real.one_sub_le_exp_neg ((3 / 8) * p a)
  calc
    (∑ s : Fin n → Fin m, if (atomCount s a : ℝ) < (n : ℝ) * p a / 2 then w s else 0)
        ≤ ∑ s : Fin n → Fin m, Real.exp c * ∏ j, (p (s j) * Real.exp (t (s j))) :=
      sum_le_sum fun s _ => hpoint s
    _ = Real.exp c * D ^ n := by
      rw [← mul_sum, ← Fintype.prod_sum (fun (_ : Fin n) i => p i * Real.exp (t i))]
      simp [D]
    _ ≤ Real.exp c * (Real.exp (-(3 / 8) * p a)) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD₀ hD _) (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      dsimp [c]
      ring

private theorem finiteTail (d n m : ℕ) (hn : 0 < n) (_hm : 0 < m)
    (p : Fin m → ℝ) (hp : ∀ a, 0 ≤ p a) (hmass : ∑ a, p a = 1)
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ a, (A a).PosDef) :
    finiteFailure n p A ≤ ∑ a, Real.exp (-(n : ℝ) * p a / 8) := by
  classical
  let w (s : Fin n → Fin m) : ℝ := ∏ j, p (s j)
  let f (s : Fin n → Fin m) (a : Fin m) : ℝ :=
    if (atomCount s a : ℝ) < (n : ℝ) * p a / 2 then w s else 0
  have hf (s : Fin n → Fin m) (a : Fin m) : 0 ≤ f s a := by
    unfold f
    split
    · exact prod_nonneg fun j _ => hp (s j)
    · exact le_rfl
  rw [finiteFailure, sum_filter]
  calc
    _ ≤ ∑ s : Fin n → Fin m, ∑ a : Fin m, f s a := by
      apply sum_le_sum
      intro s _
      by_cases hs : ((1 / (n : ℝ)) • (∑ j, A (s j)) -
          (1 / 2 : ℝ) • (∑ a, p a • A a)).PosDef
      · rw [if_neg (not_not_intro hs)]
        exact sum_nonneg fun a _ => hf s a
      · rw [if_pos hs]
        have hbad : ∃ a : Fin m, (atomCount s a : ℝ) < (n : ℝ) * p a / 2 := by
          by_contra! hgood
          exact hs (word_posDef hn p hmass A hA s hgood)
        obtain ⟨a, ha⟩ := hbad
        simpa only [f, if_pos ha, w] using single_le_sum (fun b _ => hf s b) (mem_univ a)
    _ = ∑ a : Fin m, ∑ s : Fin n → Fin m, f s a := sum_comm
    _ ≤ _ := sum_le_sum fun a _ => atomTail n p hp hmass a

theorem OMA.solution : type_of% @OMA.S_mo_263791.main := by
  refine ⟨scalarTail, ?_, finiteTail⟩
  intro Ω _ μ _ d _ X hInt hX
  exact posDef_lowerBound (entryMean_posDef μ X hInt hX)
