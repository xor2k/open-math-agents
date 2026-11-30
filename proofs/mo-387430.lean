import OMAStatements.S_mo_387430

open Filter MeasureTheory
open scoped Topology ENNReal ComplexConjugate

namespace OMA.S_mo_387430.Aux

open Complex

noncomputable def D (b : Bool) (z : ℂ) : ℂ := if b then 1 + (-I * z) / 2 else 1 + z / 2

lemma nsD_pos (z : ℂ) (h : normSq z < 1) : 0 < normSq (1 + z / 2) := by
  rw [normSq_apply] at h ⊢
  simp
  nlinarith [sq_nonneg (z.im), sq_nonneg (z.re + 1)]

lemma normSq_negI (z : ℂ) : normSq (-I * z) = normSq z := by
  simp [normSq_mul]

lemma D_pos (b : Bool) (z : ℂ) (h : normSq z < 1) : 0 < normSq (D b z) := by
  cases b
  · simpa [D] using nsD_pos z h
  · simpa [D] using nsD_pos (-I * z) (by rwa [normSq_negI])

lemma T1 (z : ℂ) (h : normSq z < 1) :
    1 - normSq (translation z) = (3/4) * (1 - normSq z) / normSq (1 + z / 2) := by
  have hp := nsD_pos z h
  rw [translation, normSq_div, one_sub_div hp.ne']
  congr 1
  simp [normSq_apply]
  ring

lemma T2 (z w : ℂ) (hz : normSq z < 1) (hw : normSq w < 1) :
    translation z - translation w = (3/4) * (z - w) / ((1 + z / 2) * (1 + w / 2)) := by
  have hz' : (1 + z / 2) ≠ 0 := by
    intro h0; have := nsD_pos z hz; rw [h0] at this; simp at this
  have hw' : (1 + w / 2) ≠ 0 := by
    intro h0; have := nsD_pos w hw; rw [h0] at this; simp at this
  rw [translation, translation, div_sub_div _ _ hz' hw']
  congr 1
  ring

lemma T3 (z : ℂ) :
    (translation z).re = ((z.re + 1/2) * (1 + z.re/2) + z.im * (z.im/2)) / normSq (1 + z / 2) := by
  rw [translation, div_re]
  simp
  ring

lemma T4 (z : ℂ) :
    (translation z).im = (3/4) * z.im / normSq (1 + z / 2) := by
  rw [translation, div_im]
  simp
  ring

lemma S1 (b : Bool) (z : ℂ) (h : normSq z < 1) :
    1 - normSq (step b z) = (3/4) * (1 - normSq z) / normSq (D b z) := by
  cases b
  · simp only [step, D]; exact T1 z h
  · simp only [step, D, if_true, normSq_mul, normSq_I, one_mul]
    rw [T1 _ (by rwa [normSq_negI]), normSq_negI]

lemma S2 (b : Bool) (z w : ℂ) (hz : normSq z < 1) (hw : normSq w < 1) :
    normSq (step b z - step b w) =
      (9/16) * normSq (z - w) / (normSq (D b z) * normSq (D b w)) := by
  cases b
  · simp only [step, D, Bool.false_eq_true, if_false]
    rw [T2 z w hz hw, normSq_div, normSq_mul, normSq_mul]
    norm_num [normSq_apply]
  · simp only [step, D, if_true, ← mul_sub, normSq_mul, normSq_I, one_mul]
    rw [T2 _ _ (by rwa [normSq_negI]) (by rwa [normSq_negI]), normSq_div, normSq_mul, normSq_mul,
      ← mul_sub, normSq_negI]
    norm_num [normSq_apply]


lemma rho_sq (z w : ℂ) : ‖(z - w) / (1 - conj w * z)‖ ^ 2 =
    normSq (z - w) / (normSq (z - w) + (1 - normSq z) * (1 - normSq w)) := by
  rw [Complex.sq_norm, normSq_div]
  congr 1
  simp [normSq_apply]
  ring

lemma ratio_eq (A B1 B2 dz dw : ℝ) (hA : 0 ≤ A) (h1 : 0 < B1) (h2 : 0 < B2) (hz : 0 < dz)
    (hw : 0 < dw) : (9/16*A/(dz*dw)) / (9/16*A/(dz*dw) + (3/4*B1/dz)*(3/4*B2/dw)) =
      A/(A + B1*B2) := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  ring

lemma step_lt (b : Bool) (z : ℂ) (h : normSq z < 1) : normSq (step b z) < 1 := by
  have := S1 b z h
  have : 0 < (3/4) * (1 - normSq z) / normSq (D b z) := div_pos (by linarith) (D_pos b z h)
  linarith

lemma dist_inv (b : Bool) (z w : ℂ) (hz : normSq z < 1) (hw : normSq w < 1) :
    distance (step b z) (step b w) = distance z w := by
  have key : ‖(step b z - step b w) / (1 - conj (step b w) * step b z)‖ =
      ‖(z - w) / (1 - conj w * z)‖ := by
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, rho_sq, rho_sq,
      S2 b z w hz hw, S1 b z hz, S1 b w hw]
    exact ratio_eq _ _ _ _ _ (normSq_nonneg _) (by linarith) (by linarith) (D_pos b z hz)
      (D_pos b w hw)
  simp only [distance]
  rw [key]

lemma nlt (z : ℂ) : ‖z‖ < 1 ↔ normSq z < 1 := by
  rw [← Complex.sq_norm]
  exact (sq_lt_one_iff₀ (norm_nonneg z)).symm

lemma stepQ (b : Bool) (z : ℂ) (hx : 0 ≤ z.re) (hy : 0 ≤ z.im) (h : normSq z < 1) :
    0 ≤ (step b z).re ∧ 0 ≤ (step b z).im ∧ normSq (step b z) < 1 ∧
      1 - normSq (step b z) ≤ (3/4) * (1 - normSq z) := by
  refine ⟨?_, ?_, step_lt b z h, ?_⟩
  · cases b
    · simp only [step, Bool.false_eq_true, if_false]
      rw [T3]
      apply div_nonneg _ (normSq_nonneg _)
      positivity
    · simp only [step, if_true]
      rw [mul_re, T4]
      simp
      rw [neg_div]
      have := div_nonneg (by linarith : 0 ≤ 3/4*z.re) (normSq_nonneg (1 + -(I*z)/2))
      linarith
  · cases b
    · simp only [step, Bool.false_eq_true, if_false]
      rw [T4]
      apply div_nonneg _ (normSq_nonneg _)
      linarith
    · simp only [step, if_true]
      rw [mul_im, T3]
      simp
      apply div_nonneg _ (normSq_nonneg _)
      nlinarith
  · rw [S1 b z h]
    apply div_le_self (by linarith)
    cases b
    · simp [D, normSq_apply]; nlinarith
    · simp [D, normSq_apply]; nlinarith

lemma left_inv (w : ℕ → Bool) (n : ℕ) : 0 ≤ (leftWalk w n).re ∧ 0 ≤ (leftWalk w n).im ∧
    normSq (leftWalk w n) < 1 ∧ 1 - normSq (leftWalk w n) ≤ (3/4 : ℝ)^n := by
  induction n with
  | zero => simp [leftWalk]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨g1, g2, g3, g4⟩ := stepQ (w n) _ h1 h2 h3
    refine ⟨g1, g2, g3, ?_⟩
    simp only [leftWalk]
    rw [pow_succ]
    nlinarith

lemma claim3 (w : ℕ → Bool) : Tendsto (fun n => distance 0 (leftWalk w n)) atTop atTop := by
  have e : ∀ z : ℂ, distance 0 z = Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
    intro z; simp [distance]
  simp only [e]
  apply Real.tendsto_log_atTop.comp
  apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4/3))
  intro n
  obtain ⟨-, -, h3, h4⟩ := left_inv w n
  rw [← Complex.sq_norm] at h3 h4
  have r0 := norm_nonneg (leftWalk w n)
  set r := ‖leftWalk w n‖
  have hr : r < 1 := by nlinarith
  rw [le_div_iff₀ (by linarith)]
  have hp : (4/3:ℝ)^n * (3/4)^n = 1 := by rw [← mul_pow]; norm_num
  have hq : (0:ℝ) ≤ (4/3)^n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h4 hq, mul_nonneg (mul_nonneg hq (by linarith : (0:ℝ) ≤ 1 - r)) r0]


def extSeq (N : ℕ) (c : Bool) (b : Fin N → Bool) : ℕ → Bool :=
  fun k => if h : k < N then b ⟨k, h⟩ else c

lemma null_single (μ : Measure (ℕ → Bool)) (hF : Fair μ) (f : ℕ → Bool) : μ {f} = 0 := by
  by_contra h
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt h
  have : μ {f} ≤ ((2:ℝ≥0∞)^n)⁻¹ := by
    rw [← hF n (fun i => f i)]
    apply measure_mono
    rintro g (rfl : g = f)
    exact fun i => rfl
  rw [← ENNReal.inv_pow] at hn
  exact absurd (lt_of_le_of_lt this hn) (lt_irrefl _)

lemma D_ne (z : ℂ) (h : normSq z < 1) : 1 + z / 2 ≠ 0 := by
  intro h0; have := nsD_pos z h; rw [h0] at this; simp at this

lemma poly_false (w : ℕ → Bool) (n : ℕ) (h : w n = false) :
    leftWalk w (n+1) * (1 + leftWalk w n / 2) = leftWalk w n + 1/2 := by
  have hne := D_ne _ (left_inv w n).2.2.1
  simp only [leftWalk, h, step, Bool.false_eq_true, if_false, translation]
  exact div_mul_cancel₀ _ hne

lemma poly_true (w : ℕ → Bool) (n : ℕ) (h : w n = true) :
    leftWalk w (n+1) * (1 + (-I * leftWalk w n) / 2) = I * (-I * leftWalk w n + 1/2) := by
  have hne := D_ne (-I * leftWalk w n) (by rw [normSq_negI]; exact (left_inv w n).2.2.1)
  simp only [leftWalk, h, step, if_true, translation]
  rw [mul_assoc, div_mul_cancel₀ _ hne]

lemma claim4 (μ : Measure (ℕ → Bool)) (hF : Fair μ) :
    ∀ᵐ w ∂μ, ¬ ∃ a : ℂ, Tendsto (leftWalk w) atTop (𝓝 a) := by
  rw [ae_iff]
  apply measure_mono_null (t := ⋃ N : ℕ, ⋃ c : Bool, ⋃ b : Fin N → Bool, {extSeq N c b})
  · intro w hw
    simp only [not_not, Set.mem_setOf_eq] at hw
    obtain ⟨a, ha⟩ := hw
    have hev : ∃ N c, ∀ k ≥ N, w k = c := by
      by_contra hne
      push_neg at hne
      have hf : ∃ᶠ k in atTop, w k = false := frequently_atTop.2 (fun N => by
        obtain ⟨k, hk, hk'⟩ := hne N true; exact ⟨k, hk, by simpa using hk'⟩)
      have ht : ∃ᶠ k in atTop, w k = true := frequently_atTop.2 (fun N => by
        obtain ⟨k, hk, hk'⟩ := hne N false; exact ⟨k, hk, by simpa using hk'⟩)
      have hs := ha.comp (tendsto_add_atTop_nat 1)
      have ha1 : Tendsto (fun k => leftWalk w (k+1) * (1 + leftWalk w k / 2) - (leftWalk w k + 1/2))
          atTop (𝓝 (a * (1 + a/2) - (a + 1/2))) :=
        (hs.mul (tendsto_const_nhds.add (ha.div_const 2))).sub (ha.add tendsto_const_nhds)
      have ha2 : Tendsto (fun k => leftWalk w (k+1) * (1 + (-I * leftWalk w k) / 2) -
          I * (-I * leftWalk w k + 1/2))
          atTop (𝓝 (a * (1 + (-I * a)/2) - I * (-I * a + 1/2))) :=
        (hs.mul (tendsto_const_nhds.add ((ha.const_mul (-I)).div_const 2))).sub
          (((ha.const_mul (-I)).add tendsto_const_nhds).const_mul I)
      have e1 : a * (1 + a/2) - (a + 1/2) = 0 := by
        have := isClosed_singleton.mem_of_frequently_of_tendsto
          (hf.mono (fun k hk => by
            show _ ∈ ({0} : Set ℂ)
            rw [Set.mem_singleton_iff, poly_false w k hk, sub_self])) ha1
        exact Set.mem_singleton_iff.1 this
      have e2 : a * (1 + (-I * a)/2) - I * (-I * a + 1/2) = 0 := by
        have := isClosed_singleton.mem_of_frequently_of_tendsto
          (ht.mono (fun k hk => by
            show _ ∈ ({0} : Set ℂ)
            rw [Set.mem_singleton_iff, poly_true w k hk, sub_self])) ha2
        exact Set.mem_singleton_iff.1 this
      have : (1:ℂ) = 0 := by
        linear_combination I * e2 - e1 + (a^2/2 + 1/2 - I*a) * Complex.I_sq
      norm_num at this
    obtain ⟨N, c, hN⟩ := hev
    simp only [Set.mem_iUnion, Set.mem_singleton_iff]
    refine ⟨N, c, fun i => w i, ?_⟩
    funext k
    simp only [extSeq]
    split_ifs with hk
    · rfl
    · exact hN k (not_lt.1 hk)
  · exact measure_iUnion_null fun N => measure_iUnion_null fun c =>
      measure_iUnion_null fun b => null_single μ hF _

lemma right_Q (w : ℕ → Bool) (n : ℕ) : ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im → normSq z < 1 →
    0 ≤ (rightWalk w n z).re ∧ 0 ≤ (rightWalk w n z).im ∧ normSq (rightWalk w n z) < 1 ∧
      1 - normSq (rightWalk w n z) ≤ (3/4 : ℝ)^n * (1 - normSq z) := by
  induction n with
  | zero => intro z hx hy h; simp [rightWalk, hx, hy, h]
  | succ n ih =>
    intro z hx hy h
    obtain ⟨g1, g2, g3, g4⟩ := stepQ (w n) z hx hy h
    obtain ⟨h1, h2, h3, h4⟩ := ih _ g1 g2 g3
    simp only [rightWalk]
    refine ⟨h1, h2, h3, ?_⟩
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left g4 (by positivity : (0:ℝ) ≤ (3/4)^n)
    nlinarith

lemma right_disc (w : ℕ → Bool) (n : ℕ) : ∀ z : ℂ, normSq z < 1 → normSq (rightWalk w n z) < 1 := by
  induction n with
  | zero => intro z h; simpa [rightWalk] using h
  | succ n ih => intro z h; exact ih _ (step_lt _ _ h)

noncomputable def K (z w : ℂ) : ℝ := normSq (z - w) / ((1 - normSq z) * (1 - normSq w))

lemma K_step (b : Bool) (z w : ℂ) (hz : normSq z < 1) (hw : normSq w < 1) :
    K (step b z) (step b w) = K z w := by
  unfold K
  rw [S2 b z w hz hw, S1 b z hz, S1 b w hw]
  have := (D_pos b z hz).ne'
  have := (D_pos b w hw).ne'
  have : 1 - normSq z ≠ 0 := by linarith
  have : 1 - normSq w ≠ 0 := by linarith
  field_simp
  ring

lemma K_right (w : ℕ → Bool) (n : ℕ) : ∀ z u : ℂ, normSq z < 1 → normSq u < 1 →
    K (rightWalk w n z) (rightWalk w n u) = K z u := by
  induction n with
  | zero => intro z u _ _; rfl
  | succ n ih =>
    intro z u hz hu
    simp only [rightWalk]
    rw [ih _ _ (step_lt _ _ hz) (step_lt _ _ hu), K_step _ _ _ hz hu]

lemma step0 (b : Bool) : 0 ≤ (step b 0).re ∧ 0 ≤ (step b 0).im ∧ normSq (step b 0) = 1/4 := by
  cases b <;> simp [step, translation, normSq_apply] <;> norm_num

lemma claim5 (w : ℕ → Bool) : ∃ a : ℂ, ‖a‖ = 1 ∧
    Tendsto (fun n => rightWalk w n 0) atTop (𝓝 a) := by
  have hd : ∀ n, dist (rightWalk w n 0) (rightWalk w (n+1) 0) ≤ 1 * (3/4 : ℝ)^n := by
    intro n
    obtain ⟨s1, s2, s3⟩ := step0 (w n)
    have hs : normSq (step (w n) 0) < 1 := by rw [s3]; norm_num
    have hK := K_right w n (step (w n) 0) 0 hs (by simp)
    have e : rightWalk w (n+1) 0 = rightWalk w n (step (w n) 0) := rfl
    obtain ⟨-, -, a3, a4⟩ := right_Q w n (step (w n) 0) s1 s2 hs
    obtain ⟨-, -, b3, b4⟩ := right_Q w n 0 (by simp) (by simp) (by simp)
    rw [s3] at a4
    simp only [map_zero, sub_zero] at b4
    unfold K at hK
    rw [sub_zero, s3, normSq_zero, sub_zero, mul_one] at hK
    set p := rightWalk w n (step (w n) 0)
    set q := rightWalk w n 0
    have hpos : 0 < (1 - normSq p) * (1 - normSq q) := mul_pos (by linarith) (by linarith)
    rw [div_eq_iff hpos.ne'] at hK
    rw [e, dist_comm, Complex.dist_eq]
    have hn : ‖p - q‖ ^ 2 = normSq (p - q) := Complex.sq_norm _
    have hr : (0:ℝ) ≤ (3/4)^n := by positivity
    have h0 := norm_nonneg (p - q)
    have : normSq (p - q) ≤ ((3/4:ℝ)^n)^2 := by
      rw [hK]
      have : 1 / 4 / (1 - 1 / 4) * ((1 - normSq p) * (1 - normSq q)) ≤
          1 / 3 * ((3/4)^n * (3/4)^n) := by
        have := mul_le_mul (by nlinarith : 1 - normSq p ≤ (3/4:ℝ)^n) b4 (by linarith) hr
        norm_num
        linarith
      nlinarith
    nlinarith
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (3/4 : ℝ) 1 (by norm_num) hd)
  refine ⟨a, ?_, ha⟩
  have hz : ∀ n, 1 - (3/4:ℝ)^n ≤ ‖rightWalk w n 0‖^2 ∧ ‖rightWalk w n 0‖^2 ≤ 1 := by
    intro n
    obtain ⟨-, -, b3, b4⟩ := right_Q w n 0 (by simp) (by simp) (by simp)
    rw [Complex.sq_norm]
    simp at b4
    constructor <;> linarith
  have h1 := (ha.norm).pow 2
  have h2 : Tendsto (fun n => ‖rightWalk w n 0‖^2) atTop (𝓝 1) := by
    have hl : Tendsto (fun n : ℕ => 1 - (3/4:ℝ)^n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun n => (hz n).1) (fun n => (hz n).2)
  have := tendsto_nhds_unique h1 h2
  exact (pow_left_inj₀ (norm_nonneg a) zero_le_one two_ne_zero).1 (by rw [this, one_pow])

end OMA.S_mo_387430.Aux

open OMA.S_mo_387430.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_387430.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b z w hz hw
    rw [nlt] at hz hw
    exact ⟨(nlt _).2 (step_lt b z hz), (nlt _).2 (step_lt b w hw), dist_inv b z w hz hw⟩
  · intro w n
    rw [Complex.sq_norm]
    exact (left_inv w n).2.2.2
  · exact claim3
  · intro μ _ hF
    exact claim4 μ hF
  · exact claim5
