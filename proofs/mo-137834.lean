import OMAStatements.S_mo_137834

open MeasureTheory OMA.S_mo_137834
open scoped FourierTransform RealInnerProductSpace
noncomputable section
namespace Packet
variable {n : ℕ}

lemma en (s : ℝ) : ‖expTwoPiI s‖ = 1 := by
  simp [expTwoPiI, Complex.norm_exp]

lemma ea (s t : ℝ) : expTwoPiI (s+t) = expTwoPiI s * expTwoPiI t := by
  simp [expTwoPiI, mul_add, Complex.exp_add]

lemma lc : Continuous (lift (n := n)) := by unfold lift; fun_prop

lemma ec : Continuous expTwoPiI := by unfold expTwoPiI; fun_prop

def dec (x : E n) : ℝ := (1 + ‖x‖) ^ (-((n+1 : ℕ) : ℝ))

def B (n : ℕ) (K : ℕ → ℝ) : ℝ := |K (n+1)| * (∫ x : E n, dec x)

lemma scale {R : ℝ} (hR : 0 < R) (n : ℕ) :
    (R ^ (1/2 : ℝ)) ^ n = R ^ ((n : ℝ)/4) * R ^ ((n : ℝ)/4) := by
  rw [← Real.rpow_add hR, ← Real.rpow_mul_natCast hR.le]
  congr 1
  ring

set_option maxHeartbeats 600000 in
lemma amp {R c : ℝ} {K : ℕ → ℝ} {v a : E n} {f : E n → ℂ}
    (hR : 0 < R) (h : IsWavePacket R c K v a f) (y : E n) :
    ‖f y‖ ≤ B n K * R ^ ((n : ℝ)/4) := by
  let F := fun z => f z * expTwoPiI (R * (lift z).1)
  have hc : Continuous F := h.1.continuous.mul (ec.comp (continuous_const.mul lc.fst))
  have hi : Integrable F := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall v _) (by
      intro z hz
      apply h.2.1
      intro he
      exact hz (by simp [F, he])))
  have he (x : E n) : 𝓕 F x = wave f R (-x) := by
    rw [Real.fourier_eq, wave]
    apply integral_congr_ae
    filter_upwards with z
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, ea, inner_neg_left,
      real_inner_comm x z]
    simp only [F, expTwoPiI, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring_nf
  let L := R ^ (1/2 : ℝ)
  let d := a + R • v
  have hl : 0 < L := by unfold L; positivity
  let H := fun x : E n => |K (n+1)| * R ^ (-(n : ℝ)/4) * dec (L⁻¹ • (x + d))
  have idc : Integrable (dec (n := n)) :=
    integrable_one_add_norm (by simp [E])
  have ih : Integrable H :=
    ((idc.comp_smul (inv_ne_zero hl.ne')).comp_add_right d).const_mul _
  have hb (x : E n) : ‖𝓕 F x‖ ≤ H x := by
    rw [he]
    apply (h.2.2 (n+1) R ⟨by linarith, le_rfl⟩ (-x)).trans
    have e : -x - d = -(x+d) := by abel
    change K _ * _ / (1 + ‖-x - d‖ / L) ^ (n+1) ≤ _
    rw [e, norm_neg]
    unfold H dec
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl), inv_mul_eq_div,
      Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv]
    gcongr
    exact le_abs_self _
  have cf : Continuous (𝓕 F) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (L := innerₗ (E n)) continuous_inner hi
  have it := ih.mono' cf.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  calc
    ‖f y‖ = ‖𝓕⁻ (𝓕 F) y‖ := by
      rw [hi.fourierInv_fourier_eq it hc.continuousAt]
      simp [F, en]
    _ ≤ ∫ x, ‖𝓕 F x‖ := by
      rw [Real.fourierInv_eq_fourier_neg]
      exact VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ (E n)) (𝓕 F) (-y)
    _ ≤ ∫ x, H x := integral_mono it.norm ih hb
    _ = _ := by
      unfold H B
      rw [integral_const_mul, integral_add_right_eq_self (fun x => dec (L⁻¹ • x)) d,
        Measure.integral_comp_inv_smul_of_nonneg volume dec hl.le, smul_eq_mul,
        show Module.finrank ℝ (E n) = n by simp [E], show L ^ n = _ from scale hR n,
        neg_div, Real.rpow_neg hR.le]
      have hp : 0 < R ^ ((n : ℝ)/4) := by positivity
      field_simp

def Q (a b s : ℝ) := a - (s+b)^2

def pull (a b : ℝ) (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t ≤ a - 1/4 then (2 * Real.sqrt (a-t))⁻¹ • F (Real.sqrt (a-t) - b) else 0

lemma subQ (a b : ℝ) (F J : ℝ → ℂ) (h : ∀ s, F s ≠ 0 → 1/2 ≤ s+b) :
    (∫ t, pull a b F t * J t) = ∫ s, F s * J (Q a b s) := by
  let S := Set.Ici (1/2-b)
  have he (s : ℝ) (hs : s ∈ S) : 1/2 ≤ s+b := by
    change 1/2-b ≤ s at hs
    linarith
  have der (s : ℝ) (_ : s ∈ S) :
      HasDerivWithinAt (Q a b) (-(2*(s+b))) S s := by
    apply HasDerivAt.hasDerivWithinAt
    unfold Q
    simpa using ((((hasDerivAt_id' s).add_const b).pow 2).const_sub a)
  have hin : Set.InjOn (Q a b) S := by
    intro x hx y hy e
    unfold Q at e
    nlinarith [he x hx, he y hy]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q a b '' S) (by
        intro t ht
        have hn : ¬ t ≤ a-1/4 := by
          intro hle
          have sq := Real.sq_sqrt (show 0 ≤ a-t by linarith)
          apply ht
          refine ⟨Real.sqrt (a-t)-b, ?_, ?_⟩
          · change 1/2-b ≤ _
            nlinarith [Real.sqrt_nonneg (a-t)]
          · unfold Q
            rw [sub_add_cancel, sq]
            ring
        simp only [pull, if_neg hn, zero_mul]),
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ici der hin,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
        (f := fun s => F s * J (Q a b s)) (by
          intro s hs
          have hz : F s = 0 := by
            by_contra hn
            exact hs (show 1/2-b ≤ s by linarith [h s hn])
          rw [hz, zero_mul])]
  apply setIntegral_congr_fun measurableSet_Ici
  intro s hs
  have h1 := he s hs
  have hp : 0 < 2*(s+b) := by linarith
  have hl : Q a b s ≤ a - 1/4 := by unfold Q; nlinarith
  simp only [pull, if_pos hl, show a - Q a b s = (s+b)^2 by unfold Q; ring,
    Real.sqrt_sq (show 0 ≤ s+b by linarith), add_sub_cancel_right,
    abs_neg, abs_of_pos hp, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]


structure Caps (e : E n) (r M : ℝ) (f g : E n → ℂ) : Prop where
  unit : ‖e‖ = 1
  pos : 0 < r
  small : r ≤ 1/2
  cf : Continuous f
  cg : Continuous g
  sf : ∀ x, f x ≠ 0 → ‖x-e‖ ≤ r
  sg : ∀ y, g y ≠ 0 → ‖y- -e‖ ≤ r
  bf : ∀ x, ‖f x‖ ≤ M
  bg : ∀ y, ‖g y‖ ≤ M

variable {e : E n} {r M : ℝ} {f g : E n → ℂ}

def beta (e z u : E n) := (⟪z,e⟫ - ⟪u-z,e⟫)/2

def alpha (e z u : E n) := (lift z).1 + (lift (u-z)).1 + (beta e z u)^2

def line (e : E n) (r : ℝ) (f g : E n → ℂ) (z u : E n) (s : ℝ) : ℂ :=
  if |s| ≤ r then f (z+s • e) * g (u-(z+s • e)) else 0

def ker (e : E n) (r : ℝ) (f g : E n → ℂ) (z : E n) (w : ℝ × E n) :=
  pull (alpha e z w.2) (beta e z w.2) (line e r f g z w.2) w.1

lemma qad (he : ‖e‖ = 1) (z u : E n) (s : ℝ) :
    (Q (alpha e z u) (beta e z u) s, u) =
    lift (z+s • e) + lift (u-(z+s • e)) := by
  apply Prod.ext
  · simp only [Prod.fst_add, Q, alpha, beta, lift, ← sub_sub,
      norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      he, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  · simp [lift]

lemma near {x v : E n} (hv : ‖v‖ = 1) (hr : r ≤ 1/2) (hx : ‖x-v‖ ≤ r) :
    |(lift x).1 - (lift v).1| ≤ 2*r := by
  have ha := (abs_norm_sub_norm_le x v).trans hx
  rw [hv, abs_le] at ha
  simp only [lift, hv, abs_le]
  constructor <;> nlinarith [norm_nonneg x]

lemma Caps.geom (h : Caps e r M f g) (x y : E n) (hx : f x ≠ 0) (hy : g y ≠ 0) :
    |(lift x + lift y).1 - (lift e + lift (-e)).1| ≤ 4*r ∧ ‖x+y‖ ≤ 2*r := by
  have a := near h.unit h.small (h.sf x hx)
  have b := near (show ‖-e‖ = 1 by rw [norm_neg, h.unit]) h.small (h.sg y hy)
  constructor
  · rw [abs_le] at a b ⊢
    simp only [Prod.fst_add]
    constructor <;> linarith
  · rw [show x+y = (x-e)+(y- -e) by abel]
    exact (norm_add_le _ _).trans (by linarith [h.sf x hx, h.sg y hy])

lemma Caps.onLine (h : Caps e r M f g) (z u : E n) (s : ℝ)
    (hs : line e r f g z u s ≠ 0) :
    |s| ≤ r ∧ f (z+s • e) ≠ 0 ∧ g (u-(z+s • e)) ≠ 0 ∧
    ‖z-e‖ ≤ 2*r ∧ 1/2 ≤ s + beta e z u := by
  unfold line at hs
  split at hs
  case isFalse => contradiction
  rename_i ha
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hs
  refine ⟨ha,hx,hy,?_,?_⟩
  · rw [show z-e = (z+s • e-e) - s • e by abel]
    apply (norm_sub_le _ _).trans
    rw [norm_smul, h.unit, mul_one, Real.norm_eq_abs]
    linarith [h.sf _ hx]
  · have a := abs_real_inner_le_norm (z+s • e-e) e
    have b := abs_real_inner_le_norm (u-(z+s • e)- -e) e
    rw [h.unit, mul_one] at a b
    have c := (abs_le.mp (a.trans (h.sf _ hx))).1
    have d := (abs_le.mp (b.trans (h.sg _ hy))).2
    unfold beta
    simp only [inner_sub_left, inner_add_left, inner_neg_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, h.unit] at c d ⊢
    linarith [h.small]


def ctr (e : E n) := (lift e + lift (-e)).1

lemma Caps.ks (h : Caps e r M f g) (z : E n) (w : ℝ × E n)
    (hk : ker e r f g z w ≠ 0) :
    ‖ker e r f g z w‖ ≤ M^2 ∧ ‖z-e‖ ≤ 2*r ∧ |w.1 - ctr e| ≤ 4*r ∧ ‖w.2‖ ≤ 2*r := by
  rcases w with ⟨t,u⟩
  let a := alpha e z u
  let b := beta e z u
  let s := Real.sqrt (a-t) - b
  change pull a b (line e r f g z u) t ≠ 0 at hk
  unfold pull at hk
  split at hk
  case isFalse => contradiction
  rename_i ha
  have hn : line e r f g z u s ≠ 0 := by
    intro he
    exact hk (by rw [show line e r f g z u (Real.sqrt (a-t) - b) = 0 from he, smul_zero])
  obtain ⟨h0,h1,h2,h3,_⟩ := h.onLine _ _ _ hn
  have sqr := Real.sq_sqrt (show 0 ≤ a-t by linarith)
  refine ⟨?_,h3,?_⟩
  · change ‖pull a b (line e r f g z u) t‖ ≤ _
    rw [pull, if_pos ha, norm_smul, Real.norm_eq_abs]
    have hd : 1 ≤ 2 * Real.sqrt (a-t) := by nlinarith [Real.sqrt_nonneg (a-t)]
    rw [abs_of_pos (by positivity : 0 < (2 * Real.sqrt (a-t))⁻¹)]
    apply (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hd)).trans
    change ‖line e r f g z u s‖ ≤ _
    rw [line, if_pos h0, norm_mul, sq]
    exact mul_le_mul (h.bf _) (h.bg _) (norm_nonneg _) ((norm_nonneg _).trans (h.bf (z+s • e)))
  · have hg := h.geom _ _ h1 h2
    rw [← qad h.unit, add_sub_cancel] at hg
    have heq : Q a b s = t := by unfold Q s; rw [sub_add_cancel, sqr]; ring
    change |Q a b s - ctr e| ≤ _ ∧ ‖u‖ ≤ _ at hg
    rw [heq] at hg
    exact hg

lemma Caps.km (h : Caps e r M f g) :
    Measurable (fun p : E n × (ℝ × E n) => ker e r f g p.1 p.2) := by
  have mf := h.cf.measurable
  have mg := h.cg.measurable
  unfold ker pull
  apply Measurable.ite
  · apply measurableSet_le <;> (try simp only [alpha, beta, lift]) <;> fun_prop
  · refine Measurable.smul (f := fun x : E n × (ℝ × E n) =>
      (2 * Real.sqrt (alpha e x.1 x.2.2 - x.2.1))⁻¹) ?_ (g := fun x =>
        line e r f g x.1 x.2.2 (Real.sqrt (alpha e x.1 x.2.2 - x.2.1) - beta e x.1 x.2.2)) ?_
    · unfold alpha beta lift
      fun_prop
    · unfold line
      apply Measurable.ite
      · apply measurableSet_le <;> (try simp only [alpha, beta, lift]) <;> fun_prop
      · unfold alpha beta lift
        fun_prop
      · exact measurable_const
  · exact measurable_const

lemma bounded {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {F : X → ℂ}
    (hm : Measurable F) {S : Set X} (hs : IsCompact S) (A : ℝ)
    (hb : ∀ x, F x ≠ 0 → x ∈ S ∧ ‖F x‖ ≤ A) : Integrable F μ := by
  have hi : Integrable (S.indicator (fun _ => |A|)) μ :=
    (integrable_indicator_iff hs.measurableSet).mpr (integrableOn_const hs.measure_lt_top.ne)
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with x
  by_cases hx : F x = 0
  · simp only [hx, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  rw [Set.indicator_of_mem (hb x hx).1]
  exact (hb x hx).2.trans (le_abs_self _)


lemma Caps.ki (h : Caps e r M f g) :
    Integrable (fun p : E n × (ℝ × E n) => ker e r f g p.1 p.2) := by
  apply bounded h.km ((isCompact_closedBall e (2*r)).prod
    ((isCompact_closedBall (ctr e) (4*r)).prod (isCompact_closedBall (0 : E n) (2*r)))) (M^2)
  intro p hp
  obtain ⟨hb,hz,ht,hu⟩ := h.ks _ _ hp
  exact ⟨⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hz,
    by simpa [Metric.mem_closedBall, Real.dist_eq] using ht,
    by simpa [Metric.mem_closedBall] using hu⟩,hb⟩

lemma Caps.kiu (h : Caps e r M f g) (u : E n) :
    Integrable (fun p : E n × ℝ => ker e r f g p.1 (p.2,u)) := by
  have hm : Measurable (fun p : E n × ℝ => ker e r f g p.1 (p.2,u)) :=
    by
      have H := h.km.comp (show Measurable (fun p : E n × ℝ => (p.1,p.2,u)) by fun_prop)
      simp only [Function.comp_def] at H
      exact H
  apply bounded hm ((isCompact_closedBall e (2*r)).prod
    (isCompact_closedBall (ctr e) (4*r))) (M^2)
  intro p hp
  obtain ⟨hb,hz,ht,_⟩ := h.ks _ _ hp
  exact ⟨⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hz,
    by simpa [Metric.mem_closedBall, Real.dist_eq] using ht⟩,hb⟩

lemma Caps.mb (h : Caps e r M f g) (x y : E n) : ‖f x * g y‖ ≤ M^2 := by
  rw [norm_mul, sq]
  exact mul_le_mul (h.bf _) (h.bg _) (norm_nonneg _) ((norm_nonneg _).trans (h.bf x))

lemma Caps.li (h : Caps e r M f g) (u : E n) :
    Integrable (fun p : E n × ℝ => line e r f g p.1 u p.2) := by
  have hm : Measurable (fun p : E n × ℝ => line e r f g p.1 u p.2) := by
    have a := h.cf
    have b := h.cg
    unfold line
    apply Measurable.ite
    · apply measurableSet_le <;> fun_prop
    · apply Continuous.measurable
      fun_prop
    · exact measurable_const
  apply bounded hm ((isCompact_closedBall e (2*r)).prod
    (isCompact_closedBall (0 : ℝ) r)) (M^2)
  intro p hp
  obtain ⟨ha,_,_,hz,_⟩ := h.onLine _ _ _ hp
  refine ⟨⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hz,
    by simpa [Metric.mem_closedBall] using ha⟩,?_⟩
  simp only [line, if_pos ha]
  exact h.mb _ _

lemma Caps.xi (h : Caps e r M f g) :
    Integrable (fun p : E n × E n => f p.1 * g (p.2-p.1)) := by
  apply bounded ((h.cf.comp continuous_fst).mul (h.cg.comp (continuous_snd.sub continuous_fst))).measurable ((isCompact_closedBall e r).prod
    (isCompact_closedBall (0 : E n) (2*r))) (M^2)
  intro p hp
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hp
  have hu := (h.geom _ _ hx hy).2
  change ‖p.1 + (p.2-p.1)‖ ≤ 2*r at hu
  rw [add_sub_cancel] at hu
  exact ⟨⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using h.sf _ hx,
    by simpa [Metric.mem_closedBall] using hu⟩,h.mb _ _⟩

lemma Caps.pi (h : Caps e r M f g) :
    Integrable (fun p : E n × E n => f p.1 * g p.2) := by
  apply bounded ((h.cf.comp continuous_fst).mul (h.cg.comp continuous_snd)).measurable
    ((isCompact_closedBall e r).prod (isCompact_closedBall (-e) r)) (M^2)
  intro p hp
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hp
  exact ⟨⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using h.sf _ hx,
    by simpa [Metric.mem_closedBall, dist_eq_norm] using h.sg _ hy⟩,h.mb _ _⟩


def density (e : E n) (r : ℝ) (f g : E n → ℂ) (w : ℝ × E n) : ℂ :=
  (2*r)⁻¹ • ∫ z, ker e r f g z w

lemma Caps.di (h : Caps e r M f g) : Integrable (density e r f g) :=
  h.ki.integral_prod_right.smul ((2*r)⁻¹)

lemma Caps.slice (h : Caps e r M f g) (u : E n) (J : ℝ → ℂ)
    (hj : Measurable J) (bj : ∀ t, ‖J t‖ ≤ 1) :
    (∫ t, density e r f g (t,u) * J t) =
    ∫ x, f x * g (u-x) * J ((lift x + lift (u-x)).1) := by
  let L := fun x => f x * g (u-x) * J ((lift x + lift (u-x)).1)
  have ik : Integrable (fun p : E n × ℝ => ker e r f g p.1 (p.2,u) * J p.2) :=
    (h.kiu u).mul_bdd (hj.comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => bj p.2)
  have il : Integrable (fun p : E n × ℝ => line e r f g p.1 u p.2 *
      J (Q (alpha e p.1 u) (beta e p.1 u) p.2)) := by
    refine (h.li u).mul_bdd ?_ (Filter.Eventually.of_forall fun p => bj _)
    apply Measurable.aestronglyMeasurable
    apply hj.comp
    unfold Q alpha beta lift
    fun_prop
  have ee (s : ℝ) : (∫ z, line e r f g z u s * J (Q (alpha e z u) (beta e z u) s)) =
      (Set.Icc (-r) r).indicator (fun _ => ∫ x, L x) s := by
    by_cases hs : |s| ≤ r
    · rw [Set.indicator_of_mem (s := Set.Icc (-r) r) (abs_le.mp hs),
        ← integral_add_right_eq_self L (s • e)]
      apply integral_congr_ae
      filter_upwards with z
      have hh := congrArg Prod.fst (qad h.unit z u s)
      dsimp only at hh
      simp only [line, if_pos hs, hh, L]
    · rw [Set.indicator_of_notMem (show s ∉ Set.Icc (-r) r from fun hs' => hs (abs_le.mpr hs'))]
      simp only [line, if_neg hs, zero_mul, integral_zero]
  unfold density
  simp_rw [smul_mul_assoc, ← integral_mul_const]
  rw [integral_smul]
  have ek := integral_integral_swap (μ := volume) (ν := volume)
    (f := fun z t => ker e r f g z (t,u) * J t) ik
  have el := integral_integral_swap (μ := volume) (ν := volume)
    (f := fun z s => line e r f g z u s * J (Q (alpha e z u) (beta e z u) s)) il
  rw [← ek]
  have es (z : E n) : (∫ t, ker e r f g z (t,u) * J t) =
      ∫ s, line e r f g z u s * J (Q (alpha e z u) (beta e z u) s) :=
    subQ (alpha e z u) (beta e z u) (line e r f g z u) J (fun s hs => (h.onLine _ _ _ hs).2.2.2.2)
  simp_rw [es]
  rw [el]
  simp_rw [ee]
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
    show r - -r = 2*r by ring, max_eq_left (by linarith [h.pos] : 0 ≤ 2*r),
    inv_smul_smul₀ (by linarith [h.pos] : 2*r ≠ 0)]


lemma Caps.test (h : Caps e r M f g) (J : ℝ × E n → ℂ)
    (hj : Measurable J) (bj : ∀ w, ‖J w‖ ≤ 1) :
    (∫ p : E n × E n, f p.1 * g p.2 * J (lift p.1 + lift p.2)) =
    ∫ w, density e r f g w * J w := by
  let T := fun (x y : E n) => f x * g y * J (lift x + lift y)
  have ip : Integrable (fun p : E n × E n => T p.1 p.2) :=
    h.pi.mul_bdd (hj.comp ((lc.comp continuous_fst).add
      (lc.comp continuous_snd)).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => bj _)
  have ix : Integrable (fun p : E n × E n => T p.1 (p.2-p.1)) :=
    h.xi.mul_bdd (hj.comp ((lc.comp continuous_fst).add
      (lc.comp (continuous_snd.sub continuous_fst))).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => bj _)
  have idn := h.di.mul_bdd hj.aestronglyMeasurable (Filter.Eventually.of_forall bj)
  refine (integral_prod (μ := volume) (ν := volume) _ ip).trans
    (Eq.trans ?_ (integral_prod_symm (μ := volume) (ν := volume) _ idn).symm)
  have es (u : E n) : (∫ t, density e r f g (t,u) * J (t,u)) =
      ∫ x, T x (u-x) := by
    rw [h.slice u (fun t => J (t,u)) (hj.comp (measurable_id.prodMk measurable_const))
      (fun t => bj _)]
    simp only [T, lift, add_sub_cancel, Prod.mk_add_mk]
  simp_rw [es]
  rw [← integral_integral_swap (μ := volume) (ν := volume)
    (f := fun x u => T x (u-x)) ix]
  apply integral_congr_ae
  filter_upwards with x
  exact (integral_add_right_eq_self (T x) (-x)).symm

lemma Caps.set_eq (h : Caps e r M f g) (A : Set (ℝ × E n)) (ha : MeasurableSet A) :
    (∫ p in {p : E n × E n | lift p.1 + lift p.2 ∈ A}, f p.1 * g p.2) =
      ∫ w in A, density e r f g w := by
  have hm : MeasurableSet {p : E n × E n | lift p.1 + lift p.2 ∈ A} :=
    ((lc.comp continuous_fst).add (lc.comp continuous_snd)).measurable ha
  have eq := h.test (A.indicator (fun _ => 1)) (measurable_const.indicator ha)
    (by intro w; by_cases hw : w ∈ A <;> simp [hw])
  rw [← integral_indicator hm, ← integral_indicator ha]
  refine Eq.trans (integral_congr_ae ?_) (eq.trans (integral_congr_ae ?_))
  · filter_upwards with p
    by_cases hp : lift p.1 + lift p.2 ∈ A <;> simp [Set.indicator, hp]
  · filter_upwards with w
    by_cases hw : w ∈ A <;> simp [hw]


lemma Caps.ft (h : Caps e r M f g) (t : ℝ) (x : E n) :
    stFourier (density e r f g) t x = wave f t x * wave g t x := by
  let J := fun w : ℝ × E n => expTwoPiI (t*w.1 + ⟪x,w.2⟫)
  have hc : Continuous J := by
    unfold J
    apply ec.comp
    fun_prop
  refine (h.test J hc.measurable (fun w => (en _).le)).symm.trans ?_
  unfold wave
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with p
  unfold J
  rw [Prod.fst_add, Prod.snd_add, inner_add_right, mul_add, add_add_add_comm, ea]
  simp only [lift]
  ring

lemma Caps.supp (h : Caps e r M f g) :
    Function.support (density e r f g) ⊆ stBall (lift e + lift (-e)) (5*r) := by
  intro w hw
  have hex : ∃ z, ker e r f g z w ≠ 0 := by
    by_contra! h0
    exact hw (by simp [density, h0])
  obtain ⟨z,hz⟩ := hex
  obtain ⟨_,_,ht,hu⟩ := h.ks _ _ hz
  change Real.sqrt ((w.1 - ctr e)^2 + ‖w.2-(lift e + lift (-e)).2‖^2) < 5*r
  rw [show (lift e + lift (-e)).2 = 0 by simp [lift], sub_zero]
  have hr := h.pos
  apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
  have a := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at a
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hu 2]

def V (n : ℕ) := volume.real (Metric.ball (0 : E n) 1)

lemma Caps.bound (h : Caps e r M f g) (w : ℝ × E n) :
    ‖density e r f g w‖ ≤ (2*r)⁻¹ * (M^2 * ((2*r)^n * V n)) := by
  have hr := h.pos
  rw [density, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : (∫ z in Metric.closedBall e (2*r), ker e r f g z w) =
      ∫ z, ker e r f g z w := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    by_contra hn
    exact hz (by simpa [Metric.mem_closedBall, dist_eq_norm] using (h.ks z w hn).2.1)
  rw [← he]
  have hb : ∀ z ∈ Metric.closedBall e (2*r), ‖ker e r f g z w‖ ≤ M^2 := by
    intro z _
    by_cases hz : ker e r f g z w = 0
    · rw [hz, norm_zero]; positivity
    exact (h.ks z w hz).1
  have hn := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (isCompact_closedBall e (2*r)).measure_lt_top hb
  rw [Measure.addHaar_real_closedBall volume e (by positivity : 0 ≤ 2*r),
    show Module.finrank ℝ (E n) = n by simp [E]] at hn
  exact hn

lemma unit_e (hn : 0 < n) : ‖e₁ n‖ = 1 := by
  have he : e₁ n = EuclideanSpace.single (⟨0,hn⟩ : Fin n) (1 : ℝ) := by
    ext i
    simp [e₁, Fin.ext_iff]
  rw [he, PiLp.norm_single, norm_one]


def coeff (n : ℕ) (c b : ℝ) := (2*c)⁻¹ * (b^2 * ((2*c)^n * V n))

lemma estimate {c R ε : ℝ} (hc : 0 < c) (hR : 1 ≤ R) (he : 0 < ε) (b : ℝ) (n : ℕ) :
    (2*(c * R ^ (-(1/2 : ℝ))))⁻¹ *
      ((b * R ^ ((n : ℝ)/4))^2 * ((2*(c * R ^ (-(1/2 : ℝ))))^n * V n)) ≤
      (|coeff n c b|+1) * R ^ ε * R ^ (1/2 : ℝ) := by
  have hp : 0 < R := by linarith
  calc
    _ = coeff n c b * R ^ (1/2 : ℝ) := by
      unfold coeff
      rw [Real.rpow_neg hp.le, ← mul_assoc 2 c, mul_pow (2*c), inv_pow, scale hp n]
      have h1 : 0 < R ^ ((n : ℝ)/4) := by positivity
      have h2 : 0 < R ^ (1/2 : ℝ) := by positivity
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (le_abs_self _).trans ((le_add_of_nonneg_right zero_le_one).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hR he.le)))

lemma radius {c R : ℝ} (hc : 0 < c) (hR : max 1 ((2*c)^2) ≤ R) :
    c * R ^ (-(1/2 : ℝ)) ≤ 1/2 := by
  have hp : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _ |>.trans hR)
  rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    div_le_iff₀ (Real.sqrt_pos.mpr hp)]
  have hs := (le_max_right _ _).trans hR
  nlinarith [Real.sq_sqrt hp.le, Real.sqrt_nonneg R]

end Packet

open Packet


theorem OMA.solution : type_of% @OMA.S_mo_137834.main := by
  intro n hn c hc
  refine ⟨5*c, by positivity, max 1 ((2*c)^2), le_max_left _ _, ?_⟩
  intro K ε he
  refine ⟨|coeff n c (B n K)|+1, by positivity, ?_⟩
  intro R hR x y f g hf hg
  have hr : 1 ≤ R := (le_max_left _ _).trans hR
  have hp : 0 < R := by linarith
  let r := c * R ^ (-(1/2 : ℝ))
  have h : Caps (e₁ n) r (B n K * R ^ ((n : ℝ)/4)) f g := by
    refine ⟨unit_e hn, by unfold r; positivity, radius hc hR, hf.1.continuous,
      hg.1.continuous, ?_, ?_, amp hp hf, amp hp hg⟩
    · intro z hz
      exact (dist_eq_norm z (e₁ n)) ▸ Metric.mem_closedBall.mp (hf.2.1 hz)
    · intro z hz
      exact (dist_eq_norm z (-e₁ n)) ▸ Metric.mem_closedBall.mp (hg.2.1 hz)
  refine ⟨density (e₁ n) r f g, h.di, h.set_eq, h.ft, ?_, ?_⟩
  · rw [mul_assoc]
    exact h.supp
  · intro w
    exact (h.bound w).trans (estimate hc hr he (B n K) n)
