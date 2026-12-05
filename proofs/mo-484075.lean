import OMAStatements.S_mo_484075

open OMA.S_mo_484075
open MeasureTheory Set Filter
open scoped BigOperators Topology Interval

noncomputable def ki (p q : ℕ) (z : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, x^p * (1-x)^q * Real.exp (z*x)

lemma ki_cont (p q : ℕ) (z : ℝ) :
    Continuous (fun x : ℝ => x^p * (1-x)^q * Real.exp (z*x)) := by fun_prop

lemma ki_nonneg (p q : ℕ) (z : ℝ) : 0 ≤ ki p q z := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x hx
  exact mul_nonneg (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _))
    (Real.exp_pos _).le

lemma ki_split (p q : ℕ) (z : ℝ) : ki p q z = ki (p+1) q z + ki p (q+1) z := by
  unfold ki
  rw [← intervalIntegral.integral_add ((ki_cont _ _ _).intervalIntegrable _ _)
    ((ki_cont _ _ _).intervalIntegrable _ _)]
  congr 1
  funext x
  simp only [pow_succ]
  ring

lemma ki_beta (p q : ℕ) :
    ki p q 0 = (p.factorial:ℝ)*q.factorial / ((p+q+1).factorial:ℝ) := by
  induction q generalizing p with
  | zero =>
    simp [ki, integral_pow, Nat.factorial_succ]
    field_simp
  | succ q ih =>
    rw [eq_sub_of_add_eq' (ki_split p q 0).symm, ih, ih]
    rw [show p + (q+1) + 1 = (p+q+1)+1 by omega,
      show p+1+q+1 = (p+q+1)+1 by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    <;> ring

lemma ki_rec (p q : ℕ) (z : ℝ) :
    ((p+q:ℕ)+2:ℝ) * ki (p+1) q z =
      ((p:ℝ)+1) * ki p q z + z * ki (p+1) (q+1) z := by
  let f := fun x : ℝ => x^(p+1) * (1-x)^(q+1) * Real.exp (z*x)
  let g := fun x : ℝ =>
    ((p:ℝ)+1) * (x^p * (1-x)^q * Real.exp (z*x)) -
    ((p+q:ℕ)+2:ℝ) * (x^(p+1) * (1-x)^q * Real.exp (z*x)) +
    z * (x^(p+1) * (1-x)^(q+1) * Real.exp (z*x))
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    have hh := ((((hasDerivAt_id x).pow (p+1)).mul
      (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).pow (q+1))).mul
      (((hasDerivAt_id x).const_mul z).exp))
    convert hh using 1 <;> try rfl
    simp [g, pow_succ, Nat.cast_add] <;> ring
  have hc : Continuous g := by dsimp [g]; fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable (0:ℝ) 1)
  change (∫ x in (0:ℝ)..1, g x) = f 1 - f 0 at he
  dsimp [g] at he
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at he
  · have hzero : f 1 - f 0 = 0 := by simp [f]
    rw [hzero] at he
    change ((p:ℝ)+1) * ki p q z - ((p+q:ℕ)+2:ℝ) * ki (p+1) q z +
      z * ki (p+1) (q+1) z = 0 at he
    linarith
  all_goals apply Continuous.intervalIntegrable <;> fun_prop

lemma elementary_ki (z : ℝ) (p : ℕ) : elementaryMoment z p = ki p 0 z := by
  by_cases hz : z = 0
  · subst z
    cases p <;> simp [elementaryMoment, ki, integral_pow, Nat.cast_add] <;> ring
  induction p with
  | zero =>
    have hd (x : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (z*x))
        (z * Real.exp (z*x)) x := by
      convert (((hasDerivAt_id x).const_mul z).exp) using 1 <;> simp [mul_comm]
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (show IntervalIntegrable (fun x : ℝ => z * Real.exp (z*x)) volume 0 1 from
        Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_const_mul] at he
    simp only [elementaryMoment, if_neg hz, ki, pow_zero, one_mul]
    apply (div_eq_iff hz).2
    simpa [mul_comm] using he.symm
  | succ p ih =>
    let f := fun x : ℝ => x^(p+1) * Real.exp (z*x)
    let g := fun x : ℝ => ((p:ℝ)+1) * (x^p * Real.exp (z*x)) +
      z * (x^(p+1) * Real.exp (z*x))
    have hd (x : ℝ) : HasDerivAt f (g x) x := by
      convert (((hasDerivAt_id x).pow (p+1)).mul
        (((hasDerivAt_id x).const_mul z).exp)) using 1 <;> try rfl
      simp [g] <;> ring
    have hc : Continuous g := by dsimp [g]; fun_prop
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable (0:ℝ) 1)
    change (∫ x in (0:ℝ)..1, g x) = f 1 - f 0 at he
    dsimp [g] at he
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at he
    · simp [f] at he
      simp [elementaryMoment, hz, ih, ki]
      apply (div_eq_iff hz).2
      linarith
    all_goals apply Continuous.intervalIntegrable <;> fun_prop

lemma ki_elementary (p q : ℕ) (z : ℝ) :
    ki p q z = ∑ j ∈ Finset.range (q+1),
      (q.choose j:ℝ)*(-1:ℝ)^j*elementaryMoment z (p+j) := by
  simp only [elementary_ki, ki, pow_zero, mul_one]
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum]
  · congr 1
    funext x
    rw [sub_eq_neg_add, add_pow, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show -x = (-1:ℝ)*x by ring, mul_pow, pow_add]
    simp only [one_pow, mul_one]
    ring
  · intro j hj
    apply Continuous.intervalIntegrable
    fun_prop

lemma ki_pos (p q : ℕ) (z : ℝ) : 0 < ki p q z := by
  apply intervalIntegral.integral_pos (by norm_num) (ki_cont _ _ _).continuousOn
  · intro x hx
    exact mul_nonneg (mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg (sub_nonneg.mpr hx.2) _))
      (Real.exp_pos _).le
  · refine ⟨1/2, by norm_num, ?_⟩
    positivity

noncomputable def km (p q : ℕ) := ki (p+1) q 1 / ki p q 1
noncomputable def ks (p q : ℕ) := ki (p+2) q 1 / ki p q 1
noncomputable def ka (p q : ℕ) := ((p:ℝ)+1)/((p:ℝ)+q+2)
noncomputable def kb (p q : ℕ) := ((p:ℝ)+2)/((p:ℝ)+q+3)

lemma ki_mom (p q : ℕ) :
    0 ≤ km p q - ka p q ∧
    km p q - ka p q ≤ 1/((p:ℝ)+q+2) ∧
    0 ≤ ks p q - ka p q * kb p q ∧
    ks p q - ka p q * kb p q ≤ 2/((p:ℝ)+q+2) ∧
    km p q - ka p q = (km p q - ks p q)/((p:ℝ)+q+2) := by
  have hp := ki_pos p q 1
  have hs := ki_split (p+1) q 1
  have ht := ki_split (p+2) q 1
  have hu := ki_split p q 1
  have h0 := ki_nonneg p (q+1) 1
  have h' := ki_nonneg (p+1) (q+1) 1
  have h'' := ki_nonneg (p+2) (q+1) 1
  have hv : ki (p+1) (q+1) 1 ≤ ki p q 1 := by
    have := ki_nonneg (p+2) q 1
    linarith
  have hw : ki (p+2) (q+1) 1 ≤ ki p q 1 := by
    have := ki_nonneg (p+2+1) q 1
    linarith
  have hd : 0 < (p:ℝ)+q+2 := by positivity
  have he : 0 < (p:ℝ)+q+3 := by positivity
  have hrec := ki_rec p q 1
  have hrec' := ki_rec (p+1) q 1
  push_cast at hrec hrec'
  simp only [one_mul] at hrec hrec'
  change _ * ki (p+2) q 1 = _ + ki (p+2) (q+1) 1 at hrec'
  have hm : km p q - ka p q = (ki (p+1) (q+1) 1 / ki p q 1)/((p:ℝ)+q+2) := by
    unfold km ka
    field_simp
    linarith
  have hn : ks p q - km p q * kb p q =
      (ki (p+2) (q+1) 1 / ki p q 1)/((p:ℝ)+q+3) := by
    unfold ks km kb
    field_simp
    linear_combination hrec'
  have hm0 : 0 ≤ km p q - ka p q := by rw [hm]; positivity
  have hm1 : km p q - ka p q ≤ 1/((p:ℝ)+q+2) := by
    rw [hm]
    exact div_le_div_of_nonneg_right ((div_le_one hp).2 hv) hd.le
  have hn0 : 0 ≤ ks p q - km p q * kb p q := by rw [hn]; positivity
  have hn1 : ks p q - km p q * kb p q ≤ 1/((p:ℝ)+q+2) := by
    rw [hn]
    exact (div_le_div_of_nonneg_right ((div_le_one hp).2 hw) he.le).trans
      (div_le_div_of_nonneg_left (by norm_num) hd (by linarith))
  have hb : 0 ≤ kb p q := by unfold kb; positivity
  have hb1 : kb p q ≤ 1 := by
    unfold kb
    apply (div_le_one he).2
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have hprod0 := mul_nonneg hm0 hb
  have hprod1 : (km p q - ka p q) * kb p q ≤ 1/((p:ℝ)+q+2) := by
    exact (mul_le_of_le_one_right hm0 hb1).trans hm1
  refine ⟨hm0, hm1, by linarith, by
    have hh : 1/((p:ℝ)+q+2) + 1/((p:ℝ)+q+2) = 2/((p:ℝ)+q+2) := by ring
    linarith only [hn1,hprod1,hh], ?_⟩
  rw [hm]
  congr 1
  unfold km ks
  rw [← sub_div]
  congr 1
  linarith

lemma ki_taylor (p q : ℕ) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    |ki p q (1-d) / ki p q 1 - (1-d*km p q+d^2/2*ks p q)| ≤ d^3/4 := by
  let w := fun x : ℝ => x^p * (1-x)^q * Real.exp x
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hh (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      |Real.exp (-d*x) - (1-d*x+d^2/2*x^2)| ≤ d^3/4 := by
    have hnx : -d*x ≤ 0 := by nlinarith [mul_nonneg hd hx.1]
    have hdx : d*x ≤ d := mul_le_of_le_one_right hd hx.2
    have hab : |-d*x| ≤ 1 := by rw [abs_of_nonpos hnx]; linarith
    have h := Real.exp_bound hab (n := 3) (by decide)
    rw [abs_of_nonpos hnx] at h
    norm_num [Finset.sum_range_succ, Nat.factorial_succ] at h
    have hpw : (d*x)^3 ≤ d^3 := by
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    have he : Real.exp (-d*x) - (1-d*x+d^2/2*x^2) =
        Real.exp (-(d*x)) - (1 + -(d*x) + (d*x)^2/2) := by
      rw [neg_mul]
      ring
    rw [he]
    exact h.trans (by nlinarith [pow_nonneg hd 3])
  let f := fun x : ℝ => w x * (Real.exp (-d*x) - (1-d*x+d^2/2*x^2))
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hmono : (∫ x in (0:ℝ)..1, |f x|) ≤ ∫ x in (0:ℝ)..1, (d^3/4)*w x := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hf.abs.intervalIntegrable _ _)
      ((continuous_const.mul hw).intervalIntegrable _ _)
    intro x hx
    have hwp : 0 ≤ w x := by
      dsimp [w]
      exact
        mul_nonneg (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _))
          (Real.exp_pos _).le
    change |w x * _| ≤ (d^3/4)*w x
    rw [abs_mul, abs_of_nonneg hwp, mul_comm (d^3/4)]
    exact mul_le_mul_of_nonneg_left (hh x hx) hwp
  have hi := (intervalIntegral.abs_integral_le_integral_abs (f := f) (by norm_num : (0:ℝ) ≤ 1)).trans hmono
  rw [intervalIntegral.integral_const_mul] at hi
  rw [show (∫ x in (0:ℝ)..1, w x) = ki p q 1 by simp [w,ki] ] at hi
  have hfun : f = fun x : ℝ => x^p*(1-x)^q*Real.exp ((1-d)*x) -
      (w x - d*(x^(p+1)*(1-x)^q*Real.exp x) +
        (d^2/2)*(x^(p+2)*(1-x)^q*Real.exp x)) := by
    ext x
    rw [show (1-d)*x = x + (-d*x) by ring, Real.exp_add]
    simp only [f, w, pow_succ]
    ring
  rw [hfun, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hi
  · have hh' (a : ℕ) : (∫ x in (0:ℝ)..1, x^a*(1-x)^q*Real.exp x) = ki a q 1 := by
      simp [ki]
    rw [show (∫ x in (0:ℝ)..1, w x) = ki p q 1 by simp [w,ki], hh', hh'] at hi
    change |ki p q (1-d) - (ki p q 1-d*ki (p+1) q 1+d^2/2*ki (p+2) q 1)| ≤ _ at hi
    have hp := ki_pos p q 1
    unfold km ks
    rw [show ki p q (1-d)/ki p q 1 - (1 - d*(ki (p+1) q 1/ki p q 1) +
        d^2/2*(ki (p+2) q 1/ki p q 1)) =
        (ki p q (1-d) - (ki p q 1-d*ki (p+1) q 1+d^2/2*ki (p+2) q 1))/ki p q 1 by
      (field_simp <;> ring), abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact hi
  all_goals apply Continuous.intervalIntegrable <;> fun_prop

lemma ki_series (p q : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    kummer p q z = normalizer p q * ki p q z := by
  let F := fun (k : ℕ) (x : ℝ) => x^p * (1-x)^q * ((z*x)^k/(k.factorial:ℝ))
  have hs : HasSum (fun k => ∫ x in Set.Ioc (0:ℝ) 1, F k x)
      (∫ x in Set.Ioc (0:ℝ) 1, x^p * (1-x)^q * Real.exp (z*x)) := by
    apply hasSum_integral_of_dominated_convergence (fun k _ => 1/(k.factorial:ℝ))
    · intro k
      exact (show Continuous (F k) by dsimp [F]; fun_prop).aestronglyMeasurable
    · intro k
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [] with x hx
      have hx0 := hx.1.le
      have hx1 := hx.2
      have hk : 0 ≤ z*x := mul_nonneg hz hx0
      have hk1 : z*x ≤ 1 := by nlinarith [mul_le_of_le_one_right hz hx1]
      have hA := pow_le_one₀ (n := p) hx0 hx1
      have hB := pow_le_one₀ (n := q) (show 0 ≤ 1-x by linarith) (show 1-x ≤ 1 by linarith)
      have hC := pow_le_one₀ (n := k) hk hk1
      have hD : 0 ≤ x^p*(1-x)^q := by positivity
      have hE : x^p*(1-x)^q ≤ 1 :=
        (mul_le_of_le_one_right (pow_nonneg hx0 _) hB).trans hA
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F k x by dsimp [F]; positivity)]
      dsimp [F]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right hD hC).trans hE) (by positivity)
    · exact Filter.Eventually.of_forall (fun _ => by simpa using Real.summable_pow_div_factorial 1)
    · have hfin : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
        ⟨by simp⟩
      exact integrable_const _
    · apply Filter.Eventually.of_forall
      intro x
      have h := (Real.summable_pow_div_factorial (z*x)).hasSum
      rw [show (∑' n : ℕ, (z*x)^n/(n.factorial:ℝ)) = Real.exp (z*x) by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] ] at h
      exact h.mul_left _
  have hh := (hs.mul_left (normalizer p q)).tsum_eq
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] at hh
  change _ = normalizer p q * ki p q z at hh
  rw [← hh]
  unfold kummer
  congr 1
  funext k
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have he : F k = fun x : ℝ => (z^k/(k.factorial:ℝ)) *
      (x^(p+k)*(1-x)^q*Real.exp (0*x)) := by
    funext x
    simp [F, mul_pow, pow_add]
    ring
  rw [he, intervalIntegral.integral_const_mul]
  change _ = normalizer p q * (z^k/(k.factorial:ℝ) * ki (p+k) q 0)
  rw [ki_beta]
  unfold momentFactor normalizer
  rw [show p+k+q+1 = p+q+k+1 by omega]
  field_simp
  <;> ring

lemma ki_ratio (p q : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    kummer p q z / kummer p q 1 = ki p q z / ki p q 1 := by
  rw [ki_series p q z hz hz1, ki_series p q 1 zero_le_one le_rfl]
  exact mul_div_mul_left _ _ (by unfold normalizer; positivity)

lemma ki_ratio_bound (p q : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ kummer p q z / kummer p q 1 ∧ kummer p q z / kummer p q 1 ≤ 1 := by
  rw [ki_ratio p q z hz hz1]
  refine ⟨div_nonneg (ki_nonneg _ _ _) (ki_pos _ _ _).le, (div_le_one (ki_pos _ _ _)).2 ?_⟩
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((ki_cont _ _ _).intervalIntegrable _ _) ((ki_cont _ _ _).intervalIntegrable _ _)
  intro x hx
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hz1 hx.1]))
    (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _))

lemma geom_sums (r : ℝ) (hr : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℕ => r^n) (1/(1-r)) ∧
    HasSum (fun n : ℕ => ((n:ℝ)+1)*r^n) (1/(1-r)^2) ∧
    HasSum (fun n : ℕ => ((n:ℝ)+1)^2*r^n) ((1+r)/(1-r)^3) := by
  have hn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr]
  have h0 := hasSum_geometric_of_norm_lt_one hn
  have hs1 : Summable (fun n : ℕ => ((n:ℝ)+1)*r^n) := by
    simpa [add_mul] using ((by simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn :
      Summable (fun n : ℕ => (n:ℝ)*r^n)).add h0.summable)
  have hs2 : Summable (fun n : ℕ => ((n:ℝ)+1)^2*r^n) := by
    have hh := ((summable_pow_mul_geometric_of_norm_lt_one 2 hn).add
      (((by simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn :
        Summable (fun n : ℕ => (n:ℝ)*r^n))).mul_left 2)).add h0.summable
    refine hh.congr ?_
    intro n
    ring
  have he1 := hs1.tsum_eq_zero_add
  have he2 := hs2.tsum_eq_zero_add
  have hs1' :
      (fun n : ℕ => ((↑(n+1):ℝ)+1)*r^(n+1)) =
      fun n : ℕ => r * (((n:ℝ)+1)*r^n + r^n) := by ext n; push_cast; rw [pow_succ]; ring
  have hs2' :
      (fun n : ℕ => ((↑(n+1):ℝ)+1)^2*r^(n+1)) =
      fun n : ℕ => r * (((n:ℝ)+1)^2*r^n + (2*(((n:ℝ)+1)*r^n) + r^n)) := by
    ext n; push_cast; rw [pow_succ]; ring
  rw [hs1', tsum_mul_left, hs1.tsum_add h0.summable, h0.tsum_eq] at he1
  have hd : 1-r ≠ 0 := by linarith
  have hh1 : (∑' n : ℕ, ((n:ℝ)+1)*r^n) = 1/(1-r)^2 := by
    apply (eq_div_iff (pow_ne_zero _ hd)).2
    norm_num at he1
    field_simp [hd] at he1
    linear_combination he1
  rw [hs2', tsum_mul_left, hs2.tsum_add ((hs1.mul_left 2).add h0.summable),
    (hs1.mul_left 2).tsum_add h0.summable, tsum_mul_left, hh1, h0.tsum_eq] at he2
  have hh2 : (∑' n : ℕ, ((n:ℝ)+1)^2*r^n) = (1+r)/(1-r)^3 := by
    apply (eq_div_iff (pow_ne_zero _ hd)).2
    norm_num at he2
    field_simp [hd] at he2
    linear_combination he2
  exact ⟨by simpa [one_div] using h0, hh1 ▸ hs1.hasSum, hh2 ▸ hs2.hasSum⟩

noncomputable def kiEquiv : (ℕ × ℕ) ≃ (Σ n : ℕ, Fin (n+1)) where
  toFun pq := ⟨pq.1+pq.2, ⟨pq.1, by omega⟩⟩
  invFun v := (v.2, v.1-v.2)
  left_inv := by rintro ⟨p,q⟩; simp
  right_inv := by
    rintro ⟨n, ⟨p,hp⟩⟩
    have h : p+(n-p) = n := by omega
    apply Sigma.ext h
    have hh (a b : ℕ) (i : Fin a) (j : Fin b) (e : a = b) (he : i.val = j.val) : HEq i j := by
      subst b
      exact heq_of_eq (Fin.ext he)
    exact hh _ _ _ _ (congrArg (· + 1) h) rfl

lemma ksum (m : ℕ) :
    (∑ p ∈ Finset.range m, ((p:ℝ)+1)) = (m:ℝ)*(m+1)/2 ∧
    (∑ p ∈ Finset.range m, ((p:ℝ)+1)*((p:ℝ)+2)) = (m:ℝ)*(m+1)*(m+2)/3 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih.1, ih.2]
    push_cast
    constructor <;> ring

lemma kblock_mom (n : ℕ) :
    |(∑ p ∈ Finset.range (n+1), km p (n-p)) - (((n:ℝ)+1)/2+1/6)| ≤ 4/((n:ℝ)+2) ∧
    |(∑ p ∈ Finset.range (n+1), ks p (n-p)) - ((n:ℝ)+1)/3| ≤ 2 := by
  let A := fun p => ka p (n-p)
  let B := fun p => ka p (n-p) * kb p (n-p)
  let M := fun p => km p (n-p)
  let S := fun p => ks p (n-p)
  let D := (n:ℝ)+2
  let R := Finset.range (n+1)
  have hc (p : ℕ) (hp : p ∈ R) : (p:ℝ) + (↑(n-p):ℝ) = n := by
    exact_mod_cast (show p+(n-p) = n by
      have := Finset.mem_range.mp hp
      omega)
  have hA : (∑ p ∈ R, A p) = ((n:ℝ)+1)/2 := by
    calc
      _ = ∑ p ∈ R, ((p:ℝ)+1)/D := Finset.sum_congr rfl fun p hp => by simp [A, ka, D, hc p hp]
      _ = _ := by
        rw [← Finset.sum_div, ksum (n+1) |>.1]
        push_cast
        dsimp [D]
        field_simp
        <;> ring
  have hB : (∑ p ∈ R, B p) = ((n:ℝ)+1)/3 := by
    calc
      _ = ∑ p ∈ R, (((p:ℝ)+1)*((p:ℝ)+2))/(D*(D+1)) :=
        Finset.sum_congr rfl fun p hp => by
          simp [B, ka, kb, D, hc p hp, div_mul_div_comm]
          ring
      _ = _ := by
        rw [← Finset.sum_div, ksum (n+1) |>.2]
        push_cast
        dsimp [D]
        field_simp
        <;> ring
  have hh (p : ℕ) (hp : p ∈ R) :
      0 ≤ M p - A p ∧ M p - A p ≤ 1/D ∧
      0 ≤ S p - B p ∧ S p - B p ≤ 2/D ∧
      M p - A p = (M p - S p)/D := by
    simpa [M, A, S, B, D, hc p hp] using ki_mom p (n-p)
  have hcard : (R.card:ℝ) = (n:ℝ)+1 := by simp [R]
  have hD : 0 < D := by dsimp [D]; positivity
  have hcD : (R.card:ℝ) ≤ D := by rw [hcard]; dsimp [D]; linarith
  have hδ : |∑ p ∈ R, ((M p-A p)-(S p-B p))| ≤ 3 := by
    calc
      _ ≤ ∑ p ∈ R, |(M p-A p)-(S p-B p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ R, (3/D) := Finset.sum_le_sum fun p hp => by
        obtain ⟨h0,h1,h2,h3,_⟩ := hh p hp
        rw [abs_le]
        have ht : 3/D = 1/D + 2/D := by ring
        have ha : 0 ≤ 1/D := by positivity
        have hb : 0 ≤ 2/D := by positivity
        constructor <;> linarith only [h0,h1,h2,h3,ht,ha,hb]
      _ ≤ 3 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hD]
        linarith
  have hS : |(∑ p ∈ R, S p) - ((n:ℝ)+1)/3| ≤ 2 := by
    rw [← hB, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ p ∈ R, |S p-B p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ R, (2/D) := Finset.sum_le_sum fun p hp => by
        rw [abs_of_nonneg (hh p hp).2.2.1]
        exact (hh p hp).2.2.2.1
      _ ≤ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hD]
        linarith
  refine ⟨?_, hS⟩
  have hM : (∑ p ∈ R, M p) - (∑ p ∈ R, A p) =
      ((∑ p ∈ R, M p) - (∑ p ∈ R, S p))/D := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun p hp => (hh p hp).2.2.2.2
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hA, hB] at hδ
  rw [hA] at hM
  change |(∑ p ∈ R, M p) - _| ≤ _
  rw [show (∑ p ∈ R, M p) - (((n:ℝ)+1)/2+1/6) =
      (((∑ p ∈ R, M p) - ((n:ℝ)+1)/2) -
       ((∑ p ∈ R, S p) - ((n:ℝ)+1)/3) - 1/6)/D by
        apply (eq_div_iff hD.ne').2
        rw [eq_div_iff hD.ne'] at hM
        dsimp [D] at *
        linear_combination hM]
  rw [abs_div, abs_of_pos hD]
  apply div_le_div_of_nonneg_right _ hD.le
  rw [abs_le] at hδ ⊢
  constructor <;> linarith

noncomputable def kpoly (r : ℝ) (n : ℕ) :=
  let d := 1-r^2
  ((n:ℝ)+1)^2*r^n*(1-d/2+d^2/6) - d/6*(((n:ℝ)+1)*r^n)

noncomputable def kerr (r : ℝ) (n : ℕ) :=
  let d := 1-r^2
  (4*d)*r^n + d^2*(((n:ℝ)+1)*r^n) + (d^3/4)*(((n:ℝ)+1)^2*r^n)

lemma klayer_err (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    |layer n r - kpoly r n| ≤ kerr r n := by
  let d := 1-r^2
  have hz : r^2 ≤ 1 := pow_le_one₀ hr hr1.le
  have hd : 0 ≤ d := sub_nonneg.mpr hz
  have hd1 : d ≤ 1 := by dsimp [d]; nlinarith
  let R := Finset.range (n+1)
  let M := ∑ p ∈ R, km p (n-p)
  let S := ∑ p ∈ R, ks p (n-p)
  have ht : |block n r - (((n:ℝ)+1)-d*M+d^2/2*S)| ≤ ((n:ℝ)+1)*(d^3/4) := by
    have hs (p : ℕ) : |kummer p (n-p) (r^2) / kummer p (n-p) 1 -
        (1 - d*km p (n-p) + d^2/2*ks p (n-p))| ≤ d^3/4 := by
      rw [ki_ratio _ _ _ (sq_nonneg _) hz]
      simpa only [show 1-d = r^2 by dsimp [d]; ring] using ki_taylor p (n-p) d hd hd1
    have h := Finset.abs_sum_le_sum_abs
      (fun p => kummer p (n-p) (r^2) / kummer p (n-p) 1 -
        (1 - d*km p (n-p) + d^2/2*ks p (n-p))) R
    have hh := h.trans (Finset.sum_le_sum fun p _ => hs p)
    simpa [block, R, M, S, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, nsmul_eq_mul] using hh
  have hm := (kblock_mom n).1
  have hs := (kblock_mom n).2
  change |M - _| ≤ _ at hm
  change |S - _| ≤ _ at hs
  let w := ((n:ℝ)+1)*r^n
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hg : |layer n r - kpoly r n| =
      w * |(block n r - (((n:ℝ)+1)-d*M+d^2/2*S)) -
        d*(M-(((n:ℝ)+1)/2+1/6)) + (d^2/2)*(S-((n:ℝ)+1)/3)| := by
    rw [← abs_of_nonneg hw, ← abs_mul]
    congr 1
    simp [layer, geomWeight, kpoly, w, d]
    ring
  have hlocal :
      |(block n r - (((n:ℝ)+1)-d*M+d^2/2*S)) -
        d*(M-(((n:ℝ)+1)/2+1/6)) + (d^2/2)*(S-((n:ℝ)+1)/3)| ≤
        ((n:ℝ)+1)*(d^3/4) + d*(4/((n:ℝ)+2)) + (d^2/2)*2 := by
    calc
      _ ≤ |block n r - (((n:ℝ)+1)-d*M+d^2/2*S)| +
        |d*(M-(((n:ℝ)+1)/2+1/6))| + |(d^2/2)*(S-((n:ℝ)+1)/3)| :=
        (abs_add_le ..).trans (add_le_add_left (by simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le _ (0:ℝ) _) _)
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hd, abs_of_nonneg (by positivity : 0 ≤ d^2/2)]
        exact add_le_add (add_le_add ht (mul_le_mul_of_nonneg_left hm hd))
          (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [hg]
  apply (mul_le_mul_of_nonneg_left hlocal hw).trans
  have hfrac : ((n:ℝ)+1)*(4/((n:ℝ)+2)) ≤ 4 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac hd) (pow_nonneg hr n)
  dsimp [w, kerr]
  change ((n:ℝ)+1)*r^n * _ ≤ (4*d)*r^n + d^2*(((n:ℝ)+1)*r^n) + (d^3/4)*(((n:ℝ)+1)^2*r^n)
  linarith only [hb]

lemma klayer_bounds (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    0 ≤ layer n r ∧ layer n r ≤ ((n:ℝ)+1)^2*r^n := by
  have hh (p : ℕ) := ki_ratio_bound p (n-p) (r^2) (sq_nonneg r) (pow_le_one₀ hr hr1.le)
  have hw : 0 ≤ geomWeight n r := by unfold geomWeight; positivity
  have hb : block n r ≤ (n:ℝ)+1 := by
    unfold block
    calc
      _ ≤ ∑ _p ∈ Finset.range (n+1), (1:ℝ) := Finset.sum_le_sum fun p _ => (hh p).2
      _ = _ := by simp
  refine ⟨mul_nonneg hw (Finset.sum_nonneg fun p _ => (hh p).1), ?_⟩
  have h := mul_le_mul_of_nonneg_left hb hw
  unfold layer geomWeight at *
  simpa only [pow_two, mul_assoc, mul_comm, mul_left_comm] using h

lemma kOriginal (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (hs : Summable (fun n : ℕ => layer n r)) :
    Summable (fun pq : ℕ × ℕ => originalTerm r pq.1 pq.2) ∧ originalValue r = value r := by
  let f := fun pq : ℕ × ℕ => originalTerm r pq.1 pq.2
  let g := f ∘ kiEquiv.symm
  have hg (n : ℕ) : (∑' p : Fin (n+1), g ⟨n,p⟩) = layer n r := by
    rw [tsum_fintype]
    change (∑ p : Fin (n+1), originalTerm r p (n-(p:ℕ))) = _
    rw [Fin.sum_univ_eq_sum_range (fun p => originalTerm r p (n-p))]
    unfold layer block
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have he : p+(n-p) = n := by have := Finset.mem_range.mp hp; omega
    simp [g, f, kiEquiv, originalTerm, he]
  have hgs : Summable g := by
    apply (summable_sigma_of_nonneg ?_).2
    · exact ⟨fun _ => (hasSum_fintype _).summable, by simpa only [hg] using hs⟩
    · rintro ⟨n,p⟩
      change 0 ≤ originalTerm r p (n-p)
      unfold originalTerm
      exact mul_nonneg (by unfold geomWeight; positivity)
        (ki_ratio_bound _ _ _ (sq_nonneg _) (pow_le_one₀ hr hr1.le)).1
  have hfs := kiEquiv.symm.summable_iff.mp hgs
  refine ⟨hfs, ?_⟩
  unfold originalValue value
  rw [← hfs.tsum_prod, ← kiEquiv.symm.tsum_eq f]
  change (∑' v, g v) = _
  rw [hgs.tsum_sigma]
  simp only [hg]

lemma ktail (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (hs : Summable (fun n : ℕ => layer n r)) (N : ℕ) :
    0 ≤ value r - truncation r N ∧ value r - truncation r N ≤ tailBound r N := by
  have ht := hs.sum_add_tsum_nat_add N
  have he : value r - truncation r N = ∑' n : ℕ, layer (n+N) r := by
    unfold value truncation
    linarith
  rw [he]
  obtain ⟨h0,h1,h2⟩ := geom_sums r hr hr1
  have hm := (((h2.add (h1.mul_left (2*(N:ℝ)))).add (h0.mul_left ((N:ℝ)^2))).mul_left (r^N))
  have hM : HasSum (fun n : ℕ => ((↑(n+N):ℝ)+1)^2*r^(n+N)) (tailBound r N) := by
    convert hm using 1 <;> try rfl
    · funext n
      simp only [Nat.cast_add, pow_add]
      ring
    · unfold tailBound
      ring
  exact ⟨tsum_nonneg (fun n => (klayer_bounds r hr hr1 (n+N)).1),
    hM.tsum_eq ▸ ((summable_nat_add_iff N).2 hs).tsum_le_tsum
      (fun n => (klayer_bounds r hr hr1 (n+N)).2) hM.summable⟩

lemma kasymp (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (hs : Summable (fun n : ℕ => layer n r)) : |value r - singularPart r| ≤ 24 := by
  let d := 1-r^2
  obtain ⟨h0,h1,h2⟩ := geom_sums r hr hr1
  have hp : HasSum (kpoly r) (polynomialApprox r - (1+r)/6) := by
    have hh := (h2.mul_left (1-d/2+d^2/6)).sub (h1.mul_left (d/6))
    convert hh using 1 <;> try rfl
    · funext n
      unfold kpoly
      dsimp [d]
      ring
    · unfold polynomialApprox
      dsimp [d]
      field_simp [show 1-r ≠ 0 by linarith]
      <;> ring
  let E := 4*(1+r)+(1+r)^2+(1+r)^4/4
  have he : HasSum (kerr r) E := by
    have hh := ((h0.mul_left (4*d)).add (h1.mul_left (d^2))).add (h2.mul_left (d^3/4))
    convert hh using 1 <;> try rfl
    dsimp only [E, d]
    field_simp [show 1-r ≠ 0 by linarith]
    <;> ring
  have hE : E ≤ 16 := by
    dsimp [E]
    have h2' : (1+r)^2 ≤ 2^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
    have h4' : (1+r)^4 ≤ 2^4 := pow_le_pow_left₀ (by linarith) (by linarith) _
    linarith
  have hx := hs.hasSum.sub hp
  have hpos := hx.summable.tsum_le_tsum
    (fun n => (abs_le.mp (klayer_err r hr hr1 n)).2) he.summable
  have hneg := hx.neg.summable.tsum_le_tsum
    (fun n => (neg_le.mp (abs_le.mp (klayer_err r hr hr1 n)).1)) he.summable
  rw [hx.tsum_eq, he.tsum_eq] at hpos
  rw [hx.neg.tsum_eq, he.tsum_eq] at hneg
  have ha : |value r - polynomialApprox r| ≤ 17 := by
    rw [abs_le]
    unfold value
    constructor <;> linarith
  have hb : |polynomialApprox r - singularPart r| ≤ 2 := by
    rw [show polynomialApprox r - singularPart r =
        -2 + 5*(1-r)/6 - (1-r)^2/6 by
      unfold polynomialApprox singularPart
      dsimp
      field_simp [show 1-r ≠ 0 by linarith]
      <;> ring, abs_le]
    have h : (1-r)^2 ≤ 1-r := by nlinarith [mul_nonneg (show 0 ≤ 1-r by linarith) hr]
    constructor <;> nlinarith [sq_nonneg (1-r)]
  calc
    _ ≤ |value r - polynomialApprox r| + |polynomialApprox r - singularPart r| := by
      rw [← show value r - polynomialApprox r + (polynomialApprox r - singularPart r) =
        value r - singularPart r by ring]
      exact abs_add_le ..
    _ ≤ 24 := by linarith

theorem OMA.solution : type_of% @OMA.S_mo_484075.main := by
  intro r hr hr1
  have hs : Summable (fun n : ℕ => layer n r) :=
    (geom_sums r hr hr1).2.2.summable.of_nonneg_of_le
      (fun n => (klayer_bounds r hr hr1 n).1) (fun n => (klayer_bounds r hr hr1 n).2)
  obtain ⟨ha,hb⟩ := kOriginal r hr hr1 hs
  refine ⟨ha,hb,?_,?_,?_⟩
  · rw [hb]
    exact kasymp r hr hr1 hs
  · intro N
    rw [hb]
    exact ktail r hr hr1 hs N
  · intro p q z hz hz1
    rw [ki_series p q z hz hz1, ki_elementary]
    rfl
