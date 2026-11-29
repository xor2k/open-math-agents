import OMAStatements.S_mo_264952
import Mathlib

/-!
Disproof. Counterexample: `F` is the field of hypercomplex numbers (germs of complex sequences
along a non-principal ultrafilter on `ℕ`), `E` the hyperreals inside it. For a nonzero `z` let
`dir z` be the standard part of `z / |z|` (a point of the unit circle), and let `q z` be the value
at the argument of `dir z` of a (wild) additive map from the circle group to the rationals.
The absolute value is `|z|' = |z| * exp (q z * eps)` with `eps = (1/(n+1))` infinitesimal.
It is multiplicative, fixes the nonnegative hyperreals, and satisfies the triangle inequality
because for two germs with different directions the usual inequality is strict by a standard
amount while the correcting factors are infinitely close to one. But `|c|' ≠ 1` for a suitable
standard `c` on the unit circle, so `|z|'^2 = a^2 + b^2` fails.
-/

namespace OMA.P264952

open Filter Topology

noncomputable section

abbrev U : Filter ℕ := (hyperfilter ℕ : Filter ℕ)

abbrev F : Type := Germ U ℂ

abbrev R : Type := Germ U ℝ

lemma ev_ne_zero {g : ℕ → ℂ} (hg : (g : F) ≠ 0) : ∀ᶠ n in U, g n ≠ 0 := by
  rcases (hyperfilter ℕ).em (fun n => g n = 0) with h | h
  · exact absurd (Germ.coe_eq.2 h) hg
  · exact h

/-- The embedding of the hyperreals. -/
def embR (r : R) : F := Germ.map (fun x : ℝ => (x : ℂ)) r

/-- The real part. -/
def reG (z : F) : R := Germ.map Complex.re z

lemma embR_coe (g : ℕ → ℝ) : embR (g : R) = ((fun n => (g n : ℂ)) : ℕ → ℂ) := rfl

lemma reG_coe (g : ℕ → ℂ) : reG (g : F) = ((fun n => (g n).re) : ℕ → ℝ) := rfl

lemma reG_embR (r : R) : reG (embR r) = r := by
  refine Germ.inductionOn r fun g => ?_
  rw [embR_coe, reG_coe]
  rfl

lemma embR_add (r s : R) : embR (r + s) = embR r + embR s := by
  refine Germ.inductionOn₂ r s fun g h => ?_
  rw [← Germ.coe_add, embR_coe, embR_coe, embR_coe, ← Germ.coe_add]
  exact Germ.coe_eq.2 (Eventually.of_forall fun n => by simp)

lemma embR_mul (r s : R) : embR (r * s) = embR r * embR s := by
  refine Germ.inductionOn₂ r s fun g h => ?_
  rw [← Germ.coe_mul, embR_coe, embR_coe, embR_coe, ← Germ.coe_mul]
  exact Germ.coe_eq.2 (Eventually.of_forall fun n => by simp)

lemma embR_neg (r : R) : embR (-r) = -embR r := by
  refine Germ.inductionOn r fun g => ?_
  rw [← Germ.coe_neg, embR_coe, embR_coe, ← Germ.coe_neg]
  exact Germ.coe_eq.2 (Eventually.of_forall fun n => by simp)

lemma embR_zero : embR 0 = 0 :=
  Germ.coe_eq.2 (Eventually.of_forall fun n => by simp)

lemma embR_one : embR 1 = 1 :=
  Germ.coe_eq.2 (Eventually.of_forall fun n => by simp)

lemma reG_add (y z : F) : reG (y + z) = reG y + reG z := by
  refine Germ.inductionOn₂ y z fun g h => ?_
  rw [← Germ.coe_add, reG_coe, reG_coe, reG_coe, ← Germ.coe_add]
  exact Germ.coe_eq.2 (Eventually.of_forall fun n => by simp)

/-- The hyperreals as a subring of the hypercomplex numbers. -/
def E : Subring F where
  carrier := Set.range embR
  mul_mem' := by
    rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r * s, embR_mul r s⟩
  one_mem' := ⟨1, embR_one⟩
  add_mem' := by
    rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r + s, embR_add r s⟩
  zero_mem' := ⟨0, embR_zero⟩
  neg_mem' := by
    rintro _ ⟨r, rfl⟩
    exact ⟨-r, embR_neg r⟩

/-- The identification of `E` with the hyperreals. -/
def rE (x : E) : R := reG x.1

lemma embR_rE (x : E) : embR (rE x) = x.1 := by
  obtain ⟨r, hr⟩ := x.2
  rw [rE, ← hr, reG_embR]

lemma rE_inj : Function.Injective rE := by
  intro x y h
  apply Subtype.ext
  rw [← embR_rE x, ← embR_rE y, h]

lemma rE_mk (r : R) (h : embR r ∈ E) : rE ⟨embR r, h⟩ = r := reG_embR r

lemma rE_zero : rE 0 = 0 := by
  have : rE 0 = reG (embR 0) := by rw [embR_zero]; rfl
  rw [this, reG_embR]

lemma rE_one : rE 1 = 1 := by
  have : rE 1 = reG (embR 1) := by rw [embR_one]; rfl
  rw [this, reG_embR]

lemma rE_add (x y : E) : rE (x + y) = rE x + rE y := reG_add x.1 y.1

lemma rE_mul (x y : E) : rE (x * y) = rE x * rE y := by
  have : rE (x * y) = reG (embR (rE x) * embR (rE y)) := by
    rw [embR_rE, embR_rE]; rfl
  rw [this, ← embR_mul, reG_embR]

noncomputable instance instLinearOrderE : LinearOrder E := LinearOrder.lift' rE rE_inj

lemma le_iff (x y : E) : x ≤ y ↔ rE x ≤ rE y := Iff.rfl

instance instIsOrderedRingE : IsOrderedRing E :=
  Function.Injective.isOrderedRing rE rE_zero rE_one rE_add rE_mul Iff.rfl

/-- The sequence of directions. -/
noncomputable def dseq (g : ℕ → ℂ) : ℕ → ℂ := fun n => g n / (‖g n‖ : ℂ)

lemma exists_dir (g : ℕ → ℂ) : ∃ c : ℂ, Tendsto (dseq g) U (𝓝 c) := by
  have hc : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  obtain ⟨x, -, hx⟩ := hc.ultrafilter_le_nhds ((hyperfilter ℕ).map (dseq g)) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    refine Eventually.of_forall fun (n : ℕ) => ?_
    simp only [dseq, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_div,
      Complex.norm_real, norm_norm]
    exact div_self_le_one (‖g n‖ : ℝ))
  exact ⟨x, hx⟩

/-- The standard direction of a germ. -/
noncomputable def dir (z : F) : ℂ := limUnder U (dseq (Quotient.out z))

lemma out_ev (g : ℕ → ℂ) : Quotient.out (g : F) =ᶠ[U] g :=
  Germ.coe_eq.1 (Quotient.out_eq (g : F))

lemma dir_eq {g : ℕ → ℂ} {c : ℂ} (h : Tendsto (dseq g) U (𝓝 c)) : dir (g : F) = c := by
  apply Tendsto.limUnder_eq
  refine h.congr' ?_
  filter_upwards [out_ev g] with n hn
  simp only [dseq, hn]

lemma dir_tendsto (g : ℕ → ℂ) : Tendsto (dseq g) U (𝓝 (dir (g : F))) := by
  obtain ⟨c, hc⟩ := exists_dir g
  rw [dir_eq hc]
  exact hc

lemma norm_dir {g : ℕ → ℂ} (hg : (g : F) ≠ 0) : ‖dir (g : F)‖ = 1 := by
  have h1 : Tendsto (fun n => ‖dseq g n‖) U (𝓝 ‖dir (g : F)‖) := (dir_tendsto g).norm
  have h2 : Tendsto (fun n => ‖dseq g n‖) U (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ev_ne_zero hg] with n hn
    simp only [dseq, norm_div, Complex.norm_real, norm_norm]
    exact (div_self (norm_ne_zero_iff.2 hn)).symm
  exact tendsto_nhds_unique h1 h2

lemma dir_ne_zero {g : ℕ → ℂ} (hg : (g : F) ≠ 0) : dir (g : F) ≠ 0 := by
  intro h
  have := norm_dir hg
  rw [h, norm_zero] at this
  norm_num at this

lemma dir_mul (g h : ℕ → ℂ) :
    dir ((fun n => g n * h n : ℕ → ℂ) : F) = dir (g : F) * dir (h : F) := by
  apply dir_eq
  have := (dir_tendsto g).mul (dir_tendsto h)
  refine this.congr' (Eventually.of_forall fun n => ?_)
  simp only [dseq, norm_mul, Complex.ofReal_mul]
  rw [mul_div_mul_comm]

lemma exists_wild : ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 ≠ 0 ∧ f (2 * Real.pi) = 0 := by
  have h1 : (1 : ℝ) ∉ Submodule.span ℚ {2 * Real.pi} := by
    intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    have hirr := irrational_pi
    apply hirr
    have ha0 : (a : ℝ) ≠ 0 := by
      intro h0
      rw [Rat.smul_def, h0, zero_mul] at ha
      exact zero_ne_one ha
    refine ⟨1 / (2 * a), ?_⟩
    rw [Rat.smul_def] at ha
    push_cast
    field_simp
    linarith
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h1 inferInstance
  refine ⟨f, hf, ?_⟩
  exact (Submodule.eq_bot_iff _).1 hf' _
    (Submodule.mem_map_of_mem (Submodule.subset_span rfl))

/-- A rational linear functional on the reals that kills `2 π` but not `1`. -/
noncomputable def wf : ℝ →ₗ[ℚ] ℚ := Classical.choose exists_wild

lemma wf_one : wf 1 ≠ 0 := (Classical.choose_spec exists_wild).1

lemma wf_two_pi : wf (2 * Real.pi) = 0 := (Classical.choose_spec exists_wild).2

/-- The induced additive map on angles. -/
noncomputable def A : Real.Angle →+ ℚ :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (2 * Real.pi)) wf.toAddMonoidHom (by
    intro x hx
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
    rw [AddMonoidHom.mem_ker]
    show wf (k • (2 * Real.pi)) = 0
    rw [map_zsmul, wf_two_pi, smul_zero])

lemma A_coe (x : ℝ) : A (x : Real.Angle) = wf x := rfl

/-- The wild exponent of a germ. -/
noncomputable def q (z : F) : ℝ := ((A ((dir z).arg : Real.Angle) : ℚ) : ℝ)

lemma q_mul {g h : ℕ → ℂ} (hg : (g : F) ≠ 0) (hh : (h : F) ≠ 0) :
    q ((fun n => g n * h n : ℕ → ℂ) : F) = q (g : F) + q (h : F) := by
  unfold q
  rw [dir_mul, Complex.arg_mul_coe_angle (dir_ne_zero hg) (dir_ne_zero hh), map_add]
  push_cast
  rfl

/-- The infinitesimal. -/
noncomputable def eps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

lemma eps_tendsto : Tendsto eps U (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop

/-- The real sequence of the new absolute value. -/
noncomputable def aseq (z : F) (g : ℕ → ℂ) : ℕ → ℝ := fun n => ‖g n‖ * Real.exp (q z * eps n)

/-- The new absolute value, as a hyperreal. -/
noncomputable def absR (z : F) : R := ((aseq z (Quotient.out z) : ℕ → ℝ) : R)

lemma absR_coe (g : ℕ → ℂ) : absR (g : F) = ((aseq (g : F) g : ℕ → ℝ) : R) := by
  apply Germ.coe_eq.2
  filter_upwards [out_ev g] with n hn
  simp only [aseq, hn]

/-- The new absolute value. -/
noncomputable def abs' (z : F) : E := ⟨embR (absR z), ⟨_, rfl⟩⟩

lemma rE_abs' (z : F) : rE (abs' z) = absR z := by
  show reG (embR (absR z)) = absR z
  exact reG_embR _

lemma abs_nonneg' (z : F) : 0 ≤ abs' z := by
  rw [le_iff, rE_zero, rE_abs']
  refine Germ.inductionOn z fun g => ?_
  rw [absR_coe]
  refine Germ.coe_le.2 (Eventually.of_forall fun n => ?_)
  simp only [aseq]
  positivity

lemma abs_mul' (y z : F) : abs' (y * z) = abs' y * abs' z := by
  apply rE_inj
  rw [rE_mul, rE_abs', rE_abs', rE_abs']
  refine Germ.inductionOn₂ y z fun g h => ?_
  have hgh : ((g : F) * (h : F)) = ((fun n => g n * h n : ℕ → ℂ) : F) := rfl
  rw [hgh, absR_coe, absR_coe, absR_coe, ← Germ.coe_mul]
  apply Germ.coe_eq.2
  rcases (hyperfilter ℕ).em (fun n => g n = 0) with hg | hg
  · filter_upwards [hg] with n hn
    simp [aseq, hn]
  rcases (hyperfilter ℕ).em (fun n => h n = 0) with hh | hh
  · filter_upwards [hh] with n hn
    simp [aseq, hn]
  have hg' : (g : F) ≠ 0 := fun h0 => by
    have := Germ.coe_eq.1 h0
    obtain ⟨n, h1, h2⟩ := (this.and hg).exists
    exact h2 h1
  have hh' : (h : F) ≠ 0 := fun h0 => by
    have := Germ.coe_eq.1 h0
    obtain ⟨n, h1, h2⟩ := (this.and hh).exists
    exact h2 h1
  refine Eventually.of_forall fun n => ?_
  simp only [aseq, Pi.mul_apply]
  rw [q_mul hg' hh', norm_mul, add_mul, Real.exp_add]
  ring

lemma abs_fix' (x : E) (hx : 0 ≤ x) : abs' (x : F) = x := by
  apply rE_inj
  rw [rE_abs']
  rw [le_iff, rE_zero] at hx
  rw [← embR_rE x]
  generalize rE x = r at hx
  revert hx
  refine Germ.inductionOn r fun g hx => ?_
  have hx' : ∀ᶠ n in U, 0 ≤ g n := Germ.coe_le.1 hx
  rw [embR_coe, absR_coe]
  apply Germ.coe_eq.2
  rcases (hyperfilter ℕ).em (fun n => g n = 0) with hg | hg
  · filter_upwards [hg] with n hn
    simp [aseq, hn]
  · have hpos : ∀ᶠ n in U, 0 < g n := by
      filter_upwards [hx', hg] with n h1 h2
      exact lt_of_le_of_ne h1 (Ne.symm h2)
    have hd : dir (((fun n => (g n : ℂ)) : ℕ → ℂ) : F) = 1 := by
      apply dir_eq
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hpos] with n hn
      simp only [dseq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
      exact (div_self (by exact_mod_cast hn.ne')).symm
    have hq : q (((fun n => (g n : ℂ)) : ℕ → ℂ) : F) = 0 := by
      unfold q
      rw [hd, Complex.arg_one]
      simp
    filter_upwards [hpos] with n hn
    simp only [aseq, hq, zero_mul, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hn]

lemma re_dseq (g s : ℕ → ℂ) (n : ℕ) :
    (dseq g n * (starRingEnd ℂ) (dseq s n)).re
      = (g n * (starRingEnd ℂ) (s n)).re / (‖g n‖ * ‖s n‖) := by
  have : dseq g n * (starRingEnd ℂ) (dseq s n)
      = (g n * (starRingEnd ℂ) (s n)) / ((‖g n‖ * ‖s n‖ : ℝ) : ℂ) := by
    simp only [dseq, map_div₀, Complex.conj_ofReal, Complex.ofReal_mul]
    rw [div_mul_div_comm]
  rw [this, Complex.div_ofReal_re]

lemma key (g s : ℕ → ℂ) :
    ∀ᶠ n in U, (g n * (starRingEnd ℂ) (s n)).re * Real.exp (q (s : F) * eps n)
      ≤ ‖g n‖ * ‖s n‖ * Real.exp (q (g : F) * eps n) := by
  rcases (hyperfilter ℕ).em (fun n => g n = 0) with hg | hg
  · filter_upwards [hg] with n hn
    simp [hn]
  rcases (hyperfilter ℕ).em (fun n => s n = 0) with hs | hs
  · filter_upwards [hs] with n hn
    simp [hn]
  have hg' : (g : F) ≠ 0 := fun h0 => by
    have := Germ.coe_eq.1 h0
    obtain ⟨n, h1, h2⟩ := (this.and hg).exists
    exact h2 h1
  have hs' : (s : F) ≠ 0 := fun h0 => by
    have := Germ.coe_eq.1 h0
    obtain ⟨n, h1, h2⟩ := (this.and hs).exists
    exact h2 h1
  by_cases hq : q (s : F) = q (g : F)
  · refine Eventually.of_forall fun n => ?_
    rw [hq]
    have h1 : (g n * (starRingEnd ℂ) (s n)).re ≤ ‖g n‖ * ‖s n‖ := by
      calc (g n * (starRingEnd ℂ) (s n)).re ≤ ‖g n * (starRingEnd ℂ) (s n)‖ := Complex.re_le_norm _
        _ = ‖g n‖ * ‖s n‖ := by rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  · have hab : dir (g : F) ≠ dir (s : F) := by
      intro h
      apply hq
      unfold q
      rw [h]
    have hlt : (dir (g : F) * (starRingEnd ℂ) (dir (s : F))).re < 1 := by
      by_contra hge
      push_neg at hge
      apply hab
      have h1 := Complex.normSq_sub (dir (g : F)) (dir (s : F))
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        norm_dir hg', norm_dir hs'] at h1
      have h2 : ‖dir (g : F) - dir (s : F)‖ ^ 2 ≤ 0 := by rw [h1]; linarith
      have h3 : ‖dir (g : F) - dir (s : F)‖ = 0 := by
        have := sq_nonneg ‖dir (g : F) - dir (s : F)‖
        exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h2 this)
      exact sub_eq_zero.1 (norm_eq_zero.1 h3)
    have ht : Tendsto (fun n => (dseq g n * (starRingEnd ℂ) (dseq s n)).re
        * Real.exp ((q (s : F) - q (g : F)) * eps n)) U
        (𝓝 ((dir (g : F) * (starRingEnd ℂ) (dir (s : F))).re * 1)) := by
      refine Tendsto.mul ?_ ?_
      · exact (Complex.continuous_re.tendsto _).comp
          ((dir_tendsto g).mul ((Complex.continuous_conj.tendsto _).comp (dir_tendsto s)))
      · have h0 : Tendsto (fun n => (q (s : F) - q (g : F)) * eps n) U (𝓝 0) := by
          simpa using eps_tendsto.const_mul (q (s : F) - q (g : F))
        have h1 := (Real.continuous_exp.tendsto 0).comp h0
        rw [Real.exp_zero] at h1
        exact h1
    rw [mul_one] at ht
    filter_upwards [ht.eventually_lt_const hlt, hg, hs] with n hn hgn hsn
    rw [re_dseq] at hn
    have hpos : 0 < ‖g n‖ * ‖s n‖ := mul_pos (norm_pos_iff.2 hgn) (norm_pos_iff.2 hsn)
    have hE : Real.exp (q (s : F) * eps n)
        = Real.exp ((q (s : F) - q (g : F)) * eps n) * Real.exp (q (g : F) * eps n) := by
      rw [← Real.exp_add]; ring_nf
    rw [hE]
    have hn' : (g n * (starRingEnd ℂ) (s n)).re * Real.exp ((q (s : F) - q (g : F)) * eps n)
        ≤ ‖g n‖ * ‖s n‖ := by
      have := mul_le_mul_of_nonneg_left hn.le hpos.le
      rw [mul_one] at this
      refine le_trans (le_of_eq ?_) this
      field_simp
    calc (g n * (starRingEnd ℂ) (s n)).re
          * (Real.exp ((q (s : F) - q (g : F)) * eps n) * Real.exp (q (g : F) * eps n))
        = ((g n * (starRingEnd ℂ) (s n)).re * Real.exp ((q (s : F) - q (g : F)) * eps n))
          * Real.exp (q (g : F) * eps n) := by ring
      _ ≤ ‖g n‖ * ‖s n‖ * Real.exp (q (g : F) * eps n) :=
        mul_le_mul_of_nonneg_right hn' (Real.exp_pos _).le

lemma abs_add' (y z : F) : abs' (y + z) ≤ abs' y + abs' z := by
  rw [le_iff, rE_add, rE_abs', rE_abs', rE_abs']
  refine Germ.inductionOn₂ y z fun g h => ?_
  have hgh : ((g : F) + (h : F)) = ((fun n => g n + h n : ℕ → ℂ) : F) := rfl
  rw [hgh, absR_coe, absR_coe, absR_coe, ← Germ.coe_add]
  apply Germ.coe_le.2
  rcases (hyperfilter ℕ).em (fun n => g n + h n = 0) with hs | hs
  · filter_upwards [hs] with n hn
    simp only [aseq, hn, norm_zero, zero_mul, Pi.add_apply]
    positivity
  filter_upwards [key g (fun n => g n + h n), key h (fun n => g n + h n), hs] with n h1 h2 h3
  simp only [aseq, Pi.add_apply]
  have hpos : 0 < ‖g n + h n‖ := norm_pos_iff.2 h3
  have hre : (g n * (starRingEnd ℂ) (g n + h n)).re + (h n * (starRingEnd ℂ) (g n + h n)).re
      = ‖g n + h n‖ * ‖g n + h n‖ := by
    rw [← Complex.add_re, ← add_mul, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
    ring
  refine le_of_mul_le_mul_left ?_ hpos
  have : ‖g n + h n‖ * (‖g n + h n‖ * Real.exp (q ((fun n => g n + h n : ℕ → ℂ) : F) * eps n))
      = (g n * (starRingEnd ℂ) (g n + h n)).re
          * Real.exp (q ((fun n => g n + h n : ℕ → ℂ) : F) * eps n)
        + (h n * (starRingEnd ℂ) (g n + h n)).re
          * Real.exp (q ((fun n => g n + h n : ℕ → ℂ) : F) * eps n) := by
    rw [← add_mul, hre]; ring
  rw [this]
  linarith

lemma E_ne_top : E ≠ ⊤ := by
  intro h
  have hI : (((fun _ => Complex.I : ℕ → ℂ)) : F) ∈ E := by rw [h]; trivial
  obtain ⟨r, hr⟩ := hI
  revert hr
  refine Germ.inductionOn r fun g hr => ?_
  rw [embR_coe] at hr
  obtain ⟨n, hn⟩ := (Germ.coe_eq.1 hr).exists
  have := congrArg Complex.im hn
  simp at this

/-- The test point on the unit circle, of argument one. -/
noncomputable def c0 : ℂ := Complex.cos (1 : ℝ) + Complex.sin (1 : ℝ) * Complex.I

lemma norm_c0 : ‖c0‖ = 1 := Complex.norm_cos_add_sin_mul_I 1

lemma q_c0 : q (((fun _ => c0 : ℕ → ℂ)) : F) ≠ 0 := by
  have hd : dir (((fun _ => c0 : ℕ → ℂ)) : F) = c0 := by
    apply dir_eq
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    simp [dseq, norm_c0]
  have harg : c0.arg = 1 := by
    apply Complex.arg_cos_add_sin_mul_I
    constructor
    · linarith [Real.pi_gt_three]
    · linarith [Real.pi_gt_three]
  unfold q
  rw [hd, harg, A_coe]
  exact_mod_cast wf_one

end

end OMA.P264952

open OMA.P264952 Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264952.main) := by
  intro H
  obtain ⟨i, hi, hz⟩ := H F E abs' E_ne_top abs_fix' abs_nonneg' abs_mul' abs_add'
  obtain ⟨a, b, hab, hN⟩ := hz (((fun _ => c0 : ℕ → ℂ)) : F)
  rw [← embR_rE a, ← embR_rE b] at hab hN
  have hN' : embR (absR (((fun _ => c0 : ℕ → ℂ)) : F)) ^ 2
      = embR (rE a) ^ 2 + embR (rE b) ^ 2 := hN
  rw [absR_coe] at hN'
  generalize rE a = ra at hab hN'
  generalize rE b = rb at hab hN'
  revert hi hab hN'
  refine Germ.inductionOn i fun j => ?_
  refine Germ.inductionOn₂ ra rb fun α β => ?_
  intro hi hab hN'
  rw [embR_coe, embR_coe] at hab
  rw [embR_coe, embR_coe, embR_coe] at hN'
  have e1 : ∀ᶠ n in U, j n ^ 2 = -1 := Germ.coe_eq.1 hi
  have e2 : ∀ᶠ n in U, c0 = (α n : ℂ) + (β n : ℂ) * j n := Germ.coe_eq.1 hab
  have e3 : ∀ᶠ n in U,
      ((aseq (((fun _ => c0 : ℕ → ℂ)) : F) (fun _ => c0) n : ℝ) : ℂ) ^ 2
        = (α n : ℂ) ^ 2 + (β n : ℂ) ^ 2 := Germ.coe_eq.1 hN'
  obtain ⟨n, h1, h2, h3⟩ := (e1.and (e2.and e3)).exists
  simp only [aseq, norm_c0, one_mul] at h3
  have hsq : (α n) ^ 2 + (β n) ^ 2 = 1 := by
    have hj : j n = Complex.I ∨ j n = -Complex.I := by
      have : (j n - Complex.I) * (j n + Complex.I) = 0 := by
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination h1 - hI
      rcases mul_eq_zero.1 this with h | h
      · left; exact sub_eq_zero.1 h
      · right; exact eq_neg_of_add_eq_zero_left h
    have hn := norm_c0
    have hns : Complex.normSq c0 = 1 := by rw [Complex.normSq_eq_norm_sq, hn]; norm_num
    rw [Complex.normSq_apply] at hns
    rcases hj with hj | hj
    · rw [hj] at h2
      have hr := congrArg Complex.re h2
      have him := congrArg Complex.im h2
      simp at hr him
      rw [hr, him] at hns
      linarith
    · rw [hj] at h2
      have hr := congrArg Complex.re h2
      have him := congrArg Complex.im h2
      simp at hr him
      rw [hr, him] at hns
      linarith
  have h4 : Real.exp (q (((fun _ => c0 : ℕ → ℂ)) : F) * eps n) ^ 2 = 1 := by
    rw [← hsq]
    exact_mod_cast h3
  have h5 : Real.exp (q (((fun _ => c0 : ℕ → ℂ)) : F) * eps n) = 1 := by
    have hp := Real.exp_pos (q (((fun _ => c0 : ℕ → ℂ)) : F) * eps n)
    nlinarith
  have h6 : q (((fun _ => c0 : ℕ → ℂ)) : F) * eps n = 0 := by
    rwa [Real.exp_eq_one_iff] at h5
  rcases mul_eq_zero.1 h6 with h | h
  · exact q_c0 h
  · exact (eps_pos n).ne' h
