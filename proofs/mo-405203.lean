import OMAStatements.S_mo_405203
import Mathlib.Analysis.ODE.ExistUnique

open OMA.S_mo_405203
open Set Filter Metric
open scoped Topology NNReal

lemma mo405_var (J : Set ℝ) (hJ : IsOpen J)
    (f u v u' v' a b : ℝ → ℝ) (W : ℝ) (hW : W ≠ 0)
    (huv : ∀ x ∈ J, HasDerivAt u (u' x) x ∧ HasDerivAt v (v' x) x ∧
        HasDerivAt u' (-f x*u x) x ∧ HasDerivAt v' (-f x*v x) x ∧
        u x*v' x-u' x*v x = W)
    (hab : ∀ x ∈ J, (a x*u x+b x*v x) ≠ 0 ∧
        HasDerivAt a (-v x/(W*(a x*u x+b x*v x))) x ∧
        HasDerivAt b (u x/(W*(a x*u x+b x*v x))) x) :
    ∀ x ∈ J, -(1/(a x*u x+b x*v x))*
      deriv (deriv (fun t ↦ a t*u t+b t*v t)) x+
        (1/(a x*u x+b x*v x))^2 = f x := by
  let P := fun t ↦ a t*u t+b t*v t
  let Q := fun t ↦ a t*u' t+b t*v' t
  have hd : ∀ x ∈ J, HasDerivAt P (Q x) x := by
    intro x hx
    obtain ⟨hu,hv,_,_,_⟩ := huv x hx
    obtain ⟨hp,ha,hb⟩ := hab x hx
    have H := (ha.mul hu).add (hb.mul hv)
    apply H.congr_deriv
    dsimp [Q, P] at *
    ring
  intro x hx
  obtain ⟨_,_,hu,hv,hw⟩ := huv x hx
  obtain ⟨hp,ha,hb⟩ := hab x hx
  change P x ≠ 0 at hp
  have H := (ha.mul hu).add (hb.mul hv)
  have he : deriv P =ᶠ[nhds x] Q :=
    (show ∀ᶠ t in nhds x, t ∈ J from hJ.mem_nhds hx).mono fun t ht ↦ (hd t ht).deriv
  have hq : HasDerivAt Q (1/P x-f x*P x) x := by
    apply H.congr_deriv
    change -v x/(W*P x)*u' x+a x*(-f x*u x)+(u x/(W*P x)*v' x+b x*(-f x*v x)) =
      1/P x-f x*P x
    symm
    calc
      _ = (u x*v' x-u' x*v x)/(W*P x)-f x*P x := by
        rw [hw]
        field_simp
      _ = _ := by dsimp [P]; ring
  change -(1/P x)*deriv (deriv P) x+(1/P x)^2 = f x
  rw [(hq.congr_of_eventuallyEq he).deriv]
  field_simp
  <;> ring

lemma mo405_h0 (x : ℝ) : HasDerivAt h₀ (x*Real.cos x) x := by
  convert (Real.hasDerivAt_cos x).add ((hasDerivAt_id x).mul (Real.hasDerivAt_sin x)) using 1
  all_goals first | rfl | (dsimp [id, h₀, h₁]; ring)

lemma mo405_h1 (x : ℝ) : HasDerivAt h₁ (x*Real.sin x) x := by
  convert (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x)) using 1
  all_goals first | rfl | (dsimp [id, h₀, h₁]; ring)

lemma mo405_w (x : ℝ) : h₀ x*Real.sin x-h₁ x*Real.cos x = x := by
  calc
    _ = x*(Real.sin x^2+Real.cos x^2) := by unfold h₀ h₁; ring
    _ = x := by rw [Real.sin_sq_add_cos_sq, mul_one]
lemma mo405_den_deriv {ε x : ℝ} {z : ℝ → ℝ × ℝ}
    (hz : HasDerivAt z (reg ε x (z x)) x) :
    HasDerivAt (fun t ↦ den t (z t))
      (x*(Real.cos x*(z x).1+Real.sin x*(z x).2)) x := by
  have H := ((mo405_h0 x).mul hz.fst).add ((mo405_h1 x).mul hz.snd)
  apply H.congr_deriv
  unfold reg
  dsimp
  ring

lemma mo405_fund (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t ↦ h₀ t/t) (Real.cos x-h₀ x/x^2) x ∧
    HasDerivAt (fun t ↦ h₁ t/t) (Real.sin x-h₁ x/x^2) x ∧
    HasDerivAt (fun t ↦ Real.cos t-h₀ t/t^2) (-(1-2/x^2)*(h₀ x/x)) x ∧
    HasDerivAt (fun t ↦ Real.sin t-h₁ t/t^2) (-(1-2/x^2)*(h₁ x/x)) x ∧
    (h₀ x/x)*(Real.sin x-h₁ x/x^2)-(Real.cos x-h₀ x/x^2)*(h₁ x/x)=1 := by
  have hi := hasDerivAt_id x
  have hs : HasDerivAt (fun t : ℝ ↦ t^2) (2*x) x := by
    convert hi.pow 2 using 1 <;> try rfl
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply ((mo405_h0 x).div hi hx).congr_deriv
    dsimp [id]
    field_simp
  · apply ((mo405_h1 x).div hi hx).congr_deriv
    dsimp [id]
    field_simp
  · apply ((Real.hasDerivAt_cos x).sub ((mo405_h0 x).div hs (pow_ne_zero _ hx))).congr_deriv
    unfold h₀
    field_simp
    <;> ring
  · apply ((Real.hasDerivAt_sin x).sub ((mo405_h1 x).div hs (pow_ne_zero _ hx))).congr_deriv
    unfold h₁
    field_simp
    <;> ring
  · field_simp
    linear_combination x^2 * mo405_w x

lemma mo405_solves {ε k R : ℝ} (he : 0 < ε) (hr : 0 < R)
    {z : ℝ → ℝ × ℝ} (hz : z 0 = (1,k))
    (hd : ∀ x, |x| < R → HasDerivAt z (reg ε x (z x)) x)
    (hp : ∀ x, |x| < R → 0 < den x (z x)) : Solves ε R (branch ε z) := by
  have h0 : den 0 (z 0) = 1 := by simp [hz, den, h₀, h₁]
  have hzero : |(0 : ℝ)| < R := by simpa
  refine ⟨by simp [branch], ?_, ?_⟩
  · have hn := (hasDerivAt_id (0 : ℝ)).const_mul ε
    have H := hn.div (mo405_den_deriv (hd 0 hzero)) (by simp [h0])
    convert H using 1 <;> try rfl
    simp [h0]
  let J := Ioo (-R) R ∩ {0}ᶜ
  have hJ : IsOpen J := isOpen_Ioo.inter isClosed_singleton.isOpen_compl
  let u := fun t ↦ h₀ t/t
  let v := fun t ↦ h₁ t/t
  let a := fun t ↦ (z t).1/ε
  let b := fun t ↦ (z t).2/ε
  let P := fun t ↦ a t*u t+b t*v t
  have hP (t : ℝ) (ht : t ≠ 0) : P t = den t (z t)/(ε*t) := by
    dsimp [P, a, b, u, v, den]
    field_simp
    <;> ring
  have heq : EqOn (fun t ↦ 1/branch ε z t) P J := by
    intro t ht
    have ht0 : t ≠ 0 := ht.2
    rw [hP t ht0]
    simp [branch, one_div_div]
  have hv := mo405_var J hJ (fun t ↦ 1-2/t^2) u v
    (fun t ↦ Real.cos t-h₀ t/t^2) (fun t ↦ Real.sin t-h₁ t/t^2) a b 1 one_ne_zero
    (fun t ht ↦ mo405_fund t ht.2)
  have hc : ∀ t ∈ J, P t ≠ 0 ∧ HasDerivAt a (-v t/(1*P t)) t ∧
      HasDerivAt b (u t/(1*P t)) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.2
    have htR : |t| < R := abs_lt.mpr ht.1
    have hn := (hp t htR).ne'
    have ha : HasDerivAt (fun s ↦ (z s).1) (reg ε t (z t)).1 t := (hd t htR).fst
    have hb : HasDerivAt (fun s ↦ (z s).2) (reg ε t (z t)).2 t := (hd t htR).snd
    rw [hP t ht0]
    refine ⟨div_ne_zero hn (mul_ne_zero he.ne' ht0), ?_, ?_⟩
    · apply (ha.div_const ε).congr_deriv
      dsimp [v, reg]
      field_simp
    · apply (hb.div_const ε).congr_deriv
      dsimp [u, reg]
      field_simp
  intro x hx hx0
  have hxJ : x ∈ J := ⟨abs_lt.mp hx, hx0⟩
  have hn := (hp x hx).ne'
  refine ⟨div_ne_zero (mul_ne_zero he.ne' hx0) hn, ?_⟩
  have hh : ∀ t ∈ J, (fun t ↦ 1/branch ε z t) =ᶠ[nhds t] P :=
    fun t ht ↦ (show ∀ᶠ s in nhds t, s ∈ J from hJ.mem_nhds ht).mono heq
  have hdd : deriv (fun t ↦ 1/branch ε z t) =ᶠ[nhds x] deriv P :=
    (show ∀ᶠ t in nhds x, t ∈ J from hJ.mem_nhds hxJ).mono
      (fun t ht ↦ (hh t ht).deriv_eq)
  have hvx := hv hc x hxJ
  change -(1/P x)*deriv (deriv P) x+(1/P x)^2 = _ at hvx
  rw [hdd.deriv_eq]
  have hb : 1/P x = branch ε z x := by rw [← heq hxJ]; simp
  rwa [hb] at hvx

lemma mo405_hbounds {x R : ℝ} (hx : |x| ≤ R) :
    |h₀ x| ≤ 1+R ∧ |h₁ x| ≤ 1+R := by
  unfold h₀ h₁
  constructor
  · calc
      _ ≤ |Real.cos x| +|x*Real.sin x| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul]; nlinarith [Real.abs_cos_le_one x,
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one x) (abs_nonneg x)]
  · calc
      _ ≤ |Real.sin x| +|x*Real.cos x| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (Real.sin x) (-(x * Real.cos x))
      _ ≤ _ := by rw [abs_mul]; nlinarith [Real.abs_sin_le_one x,
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (abs_nonneg x)]

lemma mo405_prod (p q : ℝ × ℝ) :
    ‖p-q‖ = max |p.1-q.1| |p.2-q.2| := by
  rw [Prod.norm_def]
  rfl

lemma mo405_den_bound {x R : ℝ} (hx : |x| ≤ R) (p q : ℝ × ℝ) :
    |den x p-den x q| ≤ 2*(1+R)*‖p-q‖ := by
  obtain ⟨h0,h1⟩ := mo405_hbounds hx
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  have hp : |p.1-q.1| ≤ ‖p-q‖ := by rw [mo405_prod]; exact le_max_left _ _
  have hq : |p.2-q.2| ≤ ‖p-q‖ := by rw [mo405_prod]; exact le_max_right _ _
  calc
    _ = |h₀ x*(p.1-q.1)+h₁ x*(p.2-q.2)| := by congr 1; unfold den; ring
    _ ≤ |h₀ x| *|p.1-q.1| +|h₁ x| *|p.2-q.2| := by
      rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ (1+R)*‖p-q‖+(1+R)*‖p-q‖ := by gcongr
    _ = _ := by ring

lemma mo405_divdiff (c a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    |c/a-c/b| = |c| *|a-b|/(a*b) := by
  have h : c/a-c/b = c*(b-a)/(a*b) := by field_simp
  rw [h, abs_div, abs_mul, abs_of_pos (mul_pos ha hb), abs_sub_comm b a]

lemma mo405_ivp (ε k R m : ℝ) (he : 0 < ε) (hr : 0 < R) (hm : 0 < m)
    (hbase : ∀ x, |x| ≤ R → m ≤ den x (1,k))
    (hsmall : 8*ε^2*(1+R)^2*R ≤ m^2) :
    ∃ z : ℝ → ℝ×ℝ, z 0 = (1,k) ∧
        (∀ x, |x| < R → HasDerivAt z (reg ε x (z x)) x) ∧
        Solves ε R (branch ε z) ∧
        (∀ x, |x| ≤ R → m/2 ≤ den x (z x) ∧
          |branch ε z x - approx ε k x| ≤
            8*ε^3*(1+R)^2*|x|^2/m^3) := by
  let a : ℝ≥0 := ⟨m/(4*(1+R)), by positivity⟩
  let L : ℝ≥0 := ⟨2*ε^2*(1+R)/m, by positivity⟩
  let K : ℝ≥0 := ⟨ε^2*(1+R)*(2*(1+R))/(m/2*(m/2)), by positivity⟩
  let p : ℝ × ℝ := (1,k)
  let t₀ : Icc (-R) R := ⟨0, by constructor <;> linarith⟩
  have hp (x : ℝ) (hx : |x| ≤ R) (q : ℝ × ℝ) (hq : q ∈ closedBall p a) :
      m/2 ≤ den x q := by
    have hn := mem_closedBall_iff_norm.mp hq
    have H := mo405_den_bound hx q p
    have H' := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*(1+R) by positivity)
    have ha : 2*(1+R)*(a : ℝ) = m/2 := by
      change 2*(1+R)*(m/(4*(1+R))) = m/2
      field_simp
      <;> ring
    rw [ha] at H'
    linarith [le_abs_self (den x p-den x q), abs_sub_comm (den x p) (den x q), hbase x hx]
  have hpos (x : ℝ) (hx : |x| ≤ R) (q : ℝ × ℝ) (hq : q ∈ closedBall p a) :
      0 < den x q := by linarith [hp x hx q hq]
  have hnumer (x : ℝ) (hx : |x| ≤ R) :
      |(-ε^2*h₁ x)| ≤ ε^2*(1+R) ∧ |ε^2*h₀ x| ≤ ε^2*(1+R) := by
    obtain ⟨h0,h1⟩ := mo405_hbounds hx
    constructor
    · rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ε)]
      gcongr
    · rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
      gcongr
  have H : IsPicardLindelof (reg ε) t₀ p a 0 L K := by
    constructor
    · intro x hx
      have hx' := abs_le.mpr hx
      have hh := hnumer x hx'
      refine LipschitzOnWith.of_dist_le_mul fun q hq r hrr ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, mo405_prod]
      rw [max_le_iff]
      have hb (c : ℝ) (hc : |c| ≤ ε^2*(1+R)) :
          |c/den x q-c/den x r| ≤ (K : ℝ)*‖q-r‖ := by
        rw [mo405_divdiff c _ _ (hpos x hx' q hq) (hpos x hx' r hrr)]
        calc
          _ ≤ ε^2*(1+R)*(2*(1+R)*‖q-r‖)/(den x q*den x r) := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul hc (mo405_den_bound hx' q r) (abs_nonneg _) (by positivity))
              (mul_nonneg (hpos x hx' q hq).le (hpos x hx' r hrr).le)
          _ ≤ ε^2*(1+R)*(2*(1+R)*‖q-r‖)/(m/2*(m/2)) := by
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul (hp x hx' q hq) (hp x hx' r hrr) (by positivity) (hpos x hx' q hq).le)
          _ = _ := by
            change _ = (ε^2*(1+R)*(2*(1+R))/(m/2*(m/2)))*‖q-r‖
            ring
      exact ⟨hb _ hh.1, hb _ hh.2⟩
    · intro q hq x hx
      have h : Continuous (fun t ↦ den t q) := by unfold den h₀ h₁; fun_prop
      have hn := (hpos x (abs_le.mpr hx) q hq).ne'
      have h0 : Continuous (fun t ↦ ε^2*h₀ t) := by unfold h₀; fun_prop
      have h1 : Continuous (fun t ↦ -ε^2*h₁ t) := by unfold h₁; fun_prop
      exact ((h1.continuousAt.div h.continuousAt hn).prodMk
        (h0.continuousAt.div h.continuousAt hn)).continuousWithinAt
    · intro x hx q hq
      have hx' := abs_le.mpr hx
      rw [Prod.norm_def, max_le_iff]
      have hb (c : ℝ) (hc : |c| ≤ ε^2*(1+R)) : |c/den x q| ≤ (L : ℝ) := by
        rw [abs_div, abs_of_pos (hpos x hx' q hq)]
        calc
          _ ≤ ε^2*(1+R)/(m/2) := by gcongr; exact hp x hx' q hq
          _ = _ := by
            change _ = 2*ε^2*(1+R)/m
            ring
      exact ⟨hb _ (hnumer x hx').1, hb _ (hnumer x hx').2⟩
    · change (2*ε^2*(1+R)/m)*max (R-0) (0-(-R)) ≤ m/(4*(1+R))-0
      simp only [sub_zero, zero_sub, neg_neg, max_self]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hm (by positivity)]
      nlinarith only [hsmall]
  have hp0 : p ∈ closedBall p (↑(0 : ℝ≥0)) := mem_closedBall_self le_rfl
  obtain ⟨α,hα⟩ := ODE.FunSpace.exists_isFixedPt_next H hp0
  let z := α.compProj
  have hz : z 0 = p := by
    change α.compProj (t₀ : ℝ) = _
    rw [ODE.FunSpace.compProj_val]
    exact α.apply_of_zero
  have hmem (x : ℝ) (hx : |x| ≤ R) : z x ∈ closedBall p a :=
    α.compProj_mem_closedBall H.mul_max_le
  have hd (x : ℝ) (hx : |x| < R) : HasDerivAt z (reg ε x (z x)) x := by
    obtain ⟨hl,hu⟩ := abs_lt.mp hx
    have hx' : x ∈ Icc (-R) R := ⟨hl.le,hu.le⟩
    apply HasDerivWithinAt.hasDerivAt _ (Icc_mem_nhds hl hu)
    apply (ODE.hasDerivWithinAt_picard_Icc t₀.property H.continuousOn_uncurry
      α.continuous_compProj.continuousOn
      (fun t ht ↦ hmem t (abs_le.mpr ht)) p hx').congr_of_mem _ hx'
    intro t ht
    exact (ODE.FunSpace.compProj_of_mem ht).trans
      ((ODE.FunSpace.isFixedPt_next_iff H hp0).mp hα ⟨t,ht⟩)
  have hh (x : ℝ) (hx : |x| ≤ R) : m/2 ≤ den x (z x) := hp x hx _ (hmem x hx)
  refine ⟨z,hz,hd,mo405_solves he hr hz hd (fun x hx ↦ by linarith [hh x hx.le]),
    fun x hx ↦ ⟨hh x hx,?_⟩⟩
  have hdist : ‖z x-p‖ ≤ (L : ℝ)*|x| := by
    have ht : x ∈ Icc (-R) R := abs_le.mp hx
    have H' := α.lipschitzWith.dist_le_mul ⟨x,ht⟩ t₀
    rw [Subtype.dist_eq, Real.dist_eq, dist_eq_norm, α.apply_of_zero] at H'
    change ‖α.compProj x-p‖ ≤ _
    rw [ODE.FunSpace.compProj_of_mem ht]
    simpa [t₀] using H'
  have hn : 0 < den x (z x) := hpos x hx _ (hmem x hx)
  have hn' : 0 < den x p := hm.trans_le (hbase x hx)
  change |ε*x/den x (z x)-ε*x/den x p| ≤ _
  rw [mo405_divdiff _ _ _ hn hn', abs_mul, abs_of_pos he]
  calc
    _ ≤ ε*|x| *(2*(1+R)*((L : ℝ)*|x|))/(m/2*m) := by
      gcongr
      · exact (mo405_den_bound hx _ _).trans (by gcongr)
      · exact hh x hx
      · exact hbase x hx
    _ = _ := by
      change ε*|x| *(2*(1+R)*((2*ε^2*(1+R)/m)*|x|))/(m/2*m) = _
      field_simp
      <;> ring

lemma mo405_distinct {ε R k j : ℝ} (he : 0 < ε) (hr : 0 < R)
    {z w : ℝ → ℝ × ℝ} (hz : z 0 = (1,k)) (hw : w 0 = (1,j))
    (hdz : ∀ x, |x| < R → HasDerivAt z (reg ε x (z x)) x)
    (hdw : ∀ x, |x| < R → HasDerivAt w (reg ε x (w x)) x)
    (hpz : ∀ x, |x| < R → 0 < den x (z x))
    (hpw : ∀ x, |x| < R → 0 < den x (w x))
    (heq : branch ε z =ᶠ[nhds 0] branch ε w) : k = j := by
  have hR : ∀ᶠ x : ℝ in nhds 0, |x| < R := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with x hx
    simpa [Metric.mem_ball, Real.dist_eq] using hx
  have heD : (fun x ↦ den x (z x)) =ᶠ[nhds 0] (fun x ↦ den x (w x)) := by
    filter_upwards [heq,hR] with x hx hxR
    by_cases h : x = 0
    · simp [h, hz, hw, den, h₀, h₁]
    · change ε*x/den x (z x) = ε*x/den x (w x) at hx
      have hh := (div_eq_div_iff (hpz x hxR).ne' (hpw x hxR).ne').mp hx
      exact (mul_left_cancel₀ (mul_ne_zero he.ne' h) hh).symm
  have heD' : deriv (fun x ↦ den x (z x)) =ᶠ[nhds 0]
      deriv (fun x ↦ den x (w x)) := by
    obtain ⟨s,hs,ho,h0⟩ := _root_.eventually_nhds_iff.mp heD
    exact (show ∀ᶠ x in nhds (0 : ℝ), x ∈ s from ho.mem_nhds h0).mono
      (fun x hx ↦ (show (fun t ↦ den t (z t)) =ᶠ[nhds x] (fun t ↦ den t (w t)) from
        (show ∀ᶠ t in nhds x, t ∈ s from ho.mem_nhds hx).mono hs).deriv_eq)
  have hn : ∀ᶠ x : ℝ in nhdsWithin 0 {0}ᶜ, x ≠ 0 := self_mem_nhdsWithin
  have H : (fun x ↦ (z x).2) =ᶠ[nhdsWithin 0 {0}ᶜ] (fun x ↦ (w x).2) := by
    filter_upwards [heD.filter_mono nhdsWithin_le_nhds, heD'.filter_mono nhdsWithin_le_nhds,
      hR.filter_mono nhdsWithin_le_nhds, hn] with x h₀x h₁x hx hx0
    rw [(mo405_den_deriv (hdz x hx)).deriv, (mo405_den_deriv (hdw x hx)).deriv] at h₁x
    have hc := mul_left_cancel₀ hx0 h₁x
    change den x (z x) = den x (w x) at h₀x
    unfold den at h₀x
    apply mul_left_cancel₀ hx0
    have hwx := mo405_w x
    linear_combination h₀ x * hc - Real.cos x * h₀x + ((w x).2-(z x).2) * hwx
  have hzero : |(0 : ℝ)| < R := by simpa
  have hz' := ((hdz 0 hzero).continuousAt.snd.tendsto).mono_left
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hw' := ((hdw 0 hzero).continuousAt.snd.tendsto).mono_left
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have h := tendsto_nhds_unique hz' (hw'.congr' H.symm)
  simpa [hz,hw] using h

lemma mo405_family (ε : ℝ) (he : 0 < ε) :
    ∃ (R : ℝ) (Y : ℝ → ℝ → ℝ), 0 < R ∧
      (∀ k ∈ Icc (0:ℝ) 1, Solves ε R (Y k)) ∧
      (∀ k ∈ Icc (0:ℝ) 1, ∀ j ∈ Icc (0:ℝ) 1,
        (∀ᶠ x in nhds 0, Y k x = Y j x) → k=j) := by
  classical
  have e0 : h₀ 0 = 1 := by simp [h₀]
  have e1 : h₁ 0 = 0 := by simp [h₁]
  have c0 := (mo405_h0 0).continuousAt
  have c1 := (mo405_h1 0).continuousAt
  have h : ∀ᶠ x in nhds (0 : ℝ), |h₀ x-1| < 1/4 ∧ |h₁ x| < 1/4 := by
    have hh0 : ∀ᶠ x in nhds (0 : ℝ), h₀ x ∈ Metric.ball (h₀ 0) (1/4) :=
      c0 (Metric.ball_mem_nhds _ (by norm_num))
    have hh1 : ∀ᶠ x in nhds (0 : ℝ), h₁ x ∈ Metric.ball (h₁ 0) (1/4) :=
      c1 (Metric.ball_mem_nhds _ (by norm_num))
    filter_upwards [hh0,hh1] with x hx hy
    simpa [Metric.mem_ball, Real.dist_eq, e0, e1] using And.intro hx hy
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp h
  let R := min (δ/2) (min 1 (1/(128*ε^2)))
  have hr : 0 < R := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  have hr1 : R ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrδ : R < δ := (min_le_left _ _).trans_lt (by linarith)
  have hrs : R ≤ 1/(128*ε^2) := (min_le_right _ _).trans (min_le_right _ _)
  have hs : 8*ε^2*(1+R)^2*R ≤ (1/2 : ℝ)^2 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 128*ε^2)).mp hrs
    calc
      _ ≤ 8*ε^2*(1+1)^2*R := by gcongr
      _ ≤ _ := by nlinarith only [hmul]
  have hb (k : ℝ) (hk : k ∈ Icc (0:ℝ) 1) (x : ℝ) (hx : |x| ≤ R) :
      1/2 ≤ den x (1,k) := by
    have hx' : x ∈ Metric.ball 0 δ := by simpa [Metric.mem_ball, Real.dist_eq] using hx.trans_lt hrδ
    obtain ⟨h0,h1⟩ := hsub hx'
    have h0' := (abs_lt.mp h0).1
    have h1' := (abs_lt.mp h1).1
    change 0 ≤ k ∧ k ≤ 1 at hk
    have h1k := mul_le_mul_of_nonneg_right h1'.le hk.1
    dsimp [den]
    nlinarith
  choose z hz hd hsol herr using
    (fun k (hk : k ∈ Icc (0:ℝ) 1) ↦
      mo405_ivp ε k R (1/2) he hr (by norm_num) (hb k hk) hs)
  let Y := fun k ↦ if hk : k ∈ Icc (0:ℝ) 1 then branch ε (z k hk) else fun _ ↦ 0
  refine ⟨R,Y,hr,fun k hk ↦ ?_,fun k hk j hj heq ↦ ?_⟩
  · dsimp only [Y]
    rw [dif_pos hk]
    exact hsol k hk
  · simp only [Y,dif_pos hk,dif_pos hj] at heq
    exact mo405_distinct he hr (hz k hk) (hz j hj) (hd k hk) (hd j hj)
      (fun x hx ↦ by linarith [(herr k hk x hx.le).1])
      (fun x hx ↦ by linarith [(herr j hj x hx.le).1]) heq

theorem OMA.solution : type_of% @OMA.S_mo_405203.main := by
  exact ⟨mo405_var, mo405_ivp, mo405_family⟩
