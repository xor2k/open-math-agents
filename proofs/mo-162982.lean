import OMAStatements.S_mo_162982
open OMA.S_mo_162982
open MeasureTheory Set Filter
open scoped Topology BigOperators
private noncomputable def moSlope (f : ℝ → ℝ) (a b : ℝ) : ℝ := (f b - f a) / (b - a)

private noncomputable def moStep (f : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, a, b, _ => moSlope f a b
  | n+1, a, b, x =>
    if x ≤ (a+b)/2 then moStep f n a ((a+b)/2) x
    else moStep f n ((a+b)/2) b x

private lemma moInt (f : ℝ → ℝ) (n : ℕ) {a b : ℝ} (hab : a ≤ b) (P : ℝ → ℝ) :
    IntervalIntegrable (fun x => P (moStep f n a b x)) volume a b := by
  induction n generalizing a b with
  | zero => exact intervalIntegrable_const (μ := volume) (c := P (moSlope f a b))
  | succ n ih =>
    let m := (a+b)/2
    have ham : a ≤ m := by dsimp [m]; linarith
    have hmb : m ≤ b := by dsimp [m]; linarith
    have l := ih ham
    have r := ih hmb
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ham] at l
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hmb] at r
    apply IntervalIntegrable.trans (b := m)
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ham]
      exact l.congr_fun (fun x hx => by simp [moStep, show x ≤ (a+b)/2 from hx.2, m]) measurableSet_Ioc
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hmb]
      exact r.congr_fun (fun x hx => by simp [moStep, show ¬ x ≤ (a+b)/2 from not_le.mpr hx.1, m]) measurableSet_Ioc

private lemma moSplit (f : ℝ → ℝ) (n : ℕ) {a b u : ℝ} (hau : a ≤ u) (hub : u ≤ b)
    (P : ℝ → ℝ) :
    (∫ x in a..u, P (moStep f (n+1) a b x)) =
      (∫ x in a..min u ((a+b)/2), P (moStep f n a ((a+b)/2) x)) +
      (∫ x in (a+b)/2..max u ((a+b)/2), P (moStep f n ((a+b)/2) b x)) := by
  let m := (a+b)/2
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [m]; linarith
  change _ = (∫ x in a..min u m, _) + ∫ x in m..max u m, _
  by_cases hu : u ≤ m
  · rw [min_eq_left hu, max_eq_right hu, intervalIntegral.integral_same, add_zero]
    rw [intervalIntegral.integral_of_le hau, intervalIntegral.integral_of_le hau]
    apply setIntegral_congr_fun (μ := volume) measurableSet_Ioc
    intro x hx
    simp [moStep, show x ≤ (a+b)/2 from hx.2.trans hu]
  · have hmu := le_of_lt (lt_of_not_ge hu)
    rw [min_eq_right hmu, max_eq_left hmu]
    have hi := moInt f (n+1) (hau.trans hub) P
    have hl := hi.mono_set (by rw [uIcc_of_le ham, uIcc_of_le (hau.trans hub)]; exact Icc_subset_Icc_right hmb)
    have hr := hi.mono_set (by rw [uIcc_of_le hmu, uIcc_of_le (hau.trans hub)]; exact Icc_subset_Icc ham hub)
    rw [← intervalIntegral.integral_add_adjacent_intervals hl hr]
    congr 1
    · rw [intervalIntegral.integral_of_le ham, intervalIntegral.integral_of_le ham]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      simp [moStep, show x ≤ (a+b)/2 from hx.2]
    · rw [intervalIntegral.integral_of_le hmu, intervalIntegral.integral_of_le hmu]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      simp [moStep, show ¬ x ≤ (a+b)/2 from not_le.mpr hx.1]

private lemma moEnds (f : ℝ → ℝ) (n : ℕ) {a b : ℝ} (hab : a < b) :
    (∫ x in a..b, moStep f n a b x) = f b - f a := by
  induction n generalizing a b with
  | zero =>
    simp [moStep, intervalIntegral.integral_const, smul_eq_mul, moSlope]
    field_simp [ne_of_gt (sub_pos.mpr hab)]
  | succ n ih =>
    have hl : a < (a+b)/2 := by linarith
    have hr : (a+b)/2 < b := by linarith
    rw [show (∫ y in a..b, moStep f (n+1) a b y) = (∫ y in a..b, id (moStep f (n+1) a b y)) from rfl, moSplit f n hab.le le_rfl id, min_eq_right hr.le, max_eq_left hr.le]
    change (∫ x in a..(a+b)/2, moStep f n a ((a+b)/2) x) +
      (∫ x in (a+b)/2..b, moStep f n ((a+b)/2) b x) = _
    rw [ih hl, ih hr]
    ring

private lemma moApprox (f : ℝ → ℝ) (hf : Continuous f) (n : ℕ) {a b x : ℝ}
    (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) (B : ℝ)
    (hB : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
       |f u + f v - 2*f ((u+v)/2)| ≤ B*(v-u)) :
    |(∫ y in a..x, moStep f n a b y) - (f x-f a)| ≤ B*(b-a)*(1/2:ℝ)^n := by
  induction n generalizing a b x with
  | zero =>
    let g : ℝ → ℝ := fun y => f y - f a - (y-a)*moSlope f a b
    have hg : Continuous g := (hf.sub continuous_const).sub (by fun_prop)
    have ga : g a = 0 := by simp [g]
    have gb : g b = 0 := by
      dsimp [g, moSlope]
      field_simp [ne_of_gt (sub_pos.mpr hab)] <;> ring
    obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hab.le) hg.abs.continuousOn
    have hM : |g z| ≤ B*(b-a) := by
      let u := max a (2*z-b)
      let v := min b (2*z-a)
      have hu : a ≤ u := le_max_left .. 
      have hv : v ≤ b := min_le_left .. 
      have hmid : (u+v)/2 = z := by
        dsimp [u,v]
        by_cases h : 2*z ≤ a+b
        · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring
        · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
      have hzero : g u = 0 ∨ g v = 0 := by
        dsimp [u,v]
        by_cases h : 2*z ≤ a+b
        · exact Or.inl (by rw [max_eq_left (by linarith), ga])
        · exact Or.inr (by rw [min_eq_left (by linarith), gb])
      have hB0 : 0 ≤ B := nonneg_of_mul_nonneg_left
        ((abs_nonneg _).trans (hB a b le_rfl hab le_rfl)) (sub_pos.mpr hab)
      by_cases hz' : z = a ∨ z = b
      · rcases hz' with rfl | rfl <;> simp [ga, gb, mul_nonneg hB0 (sub_nonneg.mpr hab.le)]
      have huv : u < v := by
        have hza := lt_of_le_of_ne hz.1 (Ne.symm (not_or.mp hz').1)
        have hzb := lt_of_le_of_ne hz.2 (not_or.mp hz').2
        dsimp [u,v]
        exact max_lt (lt_min hab (by linarith)) (lt_min (by linarith) (by linarith))
      have he : |g u + g v - 2*g z| ≤ B*(b-a) := by
        have he' : g u + g v - 2*g z = f u + f v - 2*f ((u+v)/2) := by
          rw [hmid]
          dsimp [g]
          linear_combination (-2 * moSlope f a b) * hmid
        rw [he']
        exact (hB u v hu huv hv).trans (mul_le_mul_of_nonneg_left (by linarith) hB0)
      have hsum : |g u + g v| ≤ |g z| := by
        rcases hzero with h | h
        · rw [h, zero_add]; exact hmax ⟨hu.trans huv.le, hv⟩
        · rw [h, add_zero]; exact hmax ⟨hu, huv.le.trans hv⟩
      have ht : |(g u + g v) - (g u + g v - 2*g z)| ≤ |g u+g v| + |g u+g v-2*g z| := abs_sub ..
      have heq : g u + g v - (g u + g v - 2*g z) = 2*g z := by ring
      rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at ht
      linarith
    simp only [moStep, intervalIntegral.integral_const, smul_eq_mul, pow_zero, mul_one]
    rw [← abs_neg]
    have h := (hmax ⟨hax,hxb⟩).trans hM
    change |f x - f a - (x-a)*moSlope f a b| ≤ _ at h
    convert h using 2 <;> ring
  | succ n ih =>
    let m := (a+b)/2
    have ham : a < m := by dsimp [m]; linarith
    have hmb : m < b := by dsimp [m]; linarith
    rw [show (∫ y in a..x, moStep f (n+1) a b y) = (∫ y in a..x, id (moStep f (n+1) a b y)) from rfl, moSplit f n hax hxb id]
    change |(∫ y in a..min x m, _) + (∫ y in m..max x m, _) - (f x-f a)| ≤ _
    rw [pow_succ]
    by_cases hxm : x ≤ m
    · rw [min_eq_left hxm, max_eq_right hxm, intervalIntegral.integral_same, add_zero]
      have h := ih ham hax hxm (fun u v hu huv hv => hB u v hu huv (hv.trans hmb.le))
      convert h using 1
      dsimp [m]
      ring
    · have hmx := le_of_lt (lt_of_not_ge hxm)
      rw [min_eq_right hmx, max_eq_left hmx]
      change |(∫ y in a..m, moStep f n a m y) +
        (∫ y in m..x, moStep f n m b y) - (f x-f a)| ≤ _
      rw [moEnds f n ham]
      have h := ih hmb hmx hxb (fun u v hu huv hv => hB u v (ham.le.trans hu) huv hv)
      have he : f m-f a + (∫ y in m..x, moStep f n m b y) - (f x-f a) = (∫ y in m..x, moStep f n m b y) - (f x-f m) := by ring
      rw [he]
      convert h using 1
      dsimp [m]
      ring
private lemma moEnergy (f : ℝ → ℝ) (D : ℕ → ℝ)
    (hD : ∀ k u v, u < v → v-u ≤ (1/2:ℝ)^k →
      |f u + f v - 2*f ((u+v)/2)| ≤ D k * (v-u))
    (n k : ℕ) {a b : ℝ} (hab : a < b) (hlen : b-a ≤ (1/2:ℝ)^k) :
    (∫ y in a..b, (moStep f n a b y)^2) ≤
      (b-a) * ((moSlope f a b)^2 + ∑ j ∈ Finset.range n, (D (k+j))^2) := by
  induction n generalizing k a b with
  | zero => simp [moStep, intervalIntegral.integral_const, smul_eq_mul]
  | succ n ih =>
    let m := (a+b)/2
    have ham : a < m := by dsimp [m]; linarith
    have hmb : m < b := by dsimp [m]; linarith
    have hm₁ : m-a = (b-a)/2 := by dsimp [m]; ring
    have hm₂ : b-m = (b-a)/2 := by dsimp [m]; ring
    have hm₃ : (b-a)/2 ≤ (1/2:ℝ)^(k+1) := by rw [pow_succ]; linarith
    have hl := ih (k+1) ham (hm₁ ▸ hm₃)
    have hr := ih (k+1) hmb (hm₂ ▸ hm₃)
    have hD' : |(f a + f b - 2*f m)/(b-a)| ≤ D k := by
      rw [abs_div, abs_of_pos (sub_pos.mpr hab), div_le_iff₀ (sub_pos.mpr hab)]
      exact hD k a b hab hlen
    have hsq : ((f a + f b - 2*f m)/(b-a))^2 ≤ (D k)^2 := by
      nlinarith [abs_nonneg ((f a+f b-2*f m)/(b-a)), sq_abs ((f a+f b-2*f m)/(b-a)),
        mul_nonneg (sub_nonneg.mpr hD') (add_nonneg ((abs_nonneg _).trans hD') (abs_nonneg ((f a+f b-2*f m)/(b-a))))]
    have he : (moSlope f a m)^2 + (moSlope f m b)^2 =
        2*((moSlope f a b)^2 + ((f a + f b - 2*f m)/(b-a))^2) := by
      unfold moSlope
      rw [hm₁, hm₂]
      field_simp [ne_of_gt (sub_pos.mpr hab)]
      <;> ring
    rw [moSplit f n hab.le le_rfl (fun t => t^2), min_eq_right hmb.le, max_eq_left hmb.le]
    change (∫ y in a..m, (moStep f n a m y)^2) +
      (∫ y in m..b, (moStep f n m b y)^2) ≤ _
    refine (add_le_add hl hr).trans ?_
    rw [hm₁, hm₂, Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    have h := mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hab.le)
    linarith only [h, congrArg (fun t => (b-a)/2*t) he]

private lemma moLog (α K : ℝ) (ha : 0 < α) (hK : 0 ≤ K) (f : ℝ → ℝ)
    (h : ∀ x δ : ℝ, 0 < |δ| → |δ| < 1 →
      |f (x+δ)+f (x-δ)-2*f x| ≤ K*|δ|/Real.log (1/|δ|)^α)
    {u v R : ℝ} (huv : u < v) (hR : 0 < R) (hR' : R < 1) (hlen : (v-u)/2 ≤ R) :
    |f u + f v - 2*f ((u+v)/2)| ≤ (K / Real.log (1/R)^α) * (v-u) := by
  have ht : 0 < (v-u)/2 := by linarith
  have hh := h ((u+v)/2) ((v-u)/2) (by rwa [abs_of_pos ht])
    (by rw [abs_of_pos ht]; exact hlen.trans_lt hR')
  rw [show (u+v)/2+(v-u)/2=v by ring, show (u+v)/2-(v-u)/2=u by ring,
    abs_of_pos ht, add_comm (f v) (f u)] at hh
  have hlog : 0 < Real.log (1/R) := Real.log_pos ((one_lt_div hR).2 hR')
  have hp := Real.rpow_le_rpow hlog.le
    (Real.log_le_log (by positivity) (one_div_le_one_div_of_le ht hlen)) ha.le
  have hp' : 0 < Real.log (1/R)^α := Real.rpow_pos_of_pos hlog _
  refine hh.trans ((div_le_div_of_nonneg_left (mul_nonneg hK ht.le) hp' hp).trans ?_)
  rw [show K * ((v-u)/2) / Real.log (1/R)^α = (K / Real.log (1/R)^α) * ((v-u)/2) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hK hp'.le)

private lemma moSummable {α K : ℝ} (ha : 1/2 < α) :
    Summable (fun k : ℕ => (K / (Real.log 2 * ((k:ℝ)+1))^α)^2) := by
  have h : Summable (fun k : ℕ => ((k:ℝ)+1)^(-2*α)) := by
    simpa [Nat.cast_add] using (summable_nat_add_iff (G := ℝ) (f := fun k => (k:ℝ)^(-2*α)) 1).2
      (Real.summable_nat_rpow.mpr (by linarith))
  have hh := h.mul_left ((K / Real.log 2 ^ α)^2)
  apply hh.congr
  intro k
  symm
  have hk : 0 < (k:ℝ)+1 := by positivity
  have hl : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  rw [Real.mul_rpow hl hk.le]
  rw [show -2*α = -(α*2) by ring, Real.rpow_neg hk.le, show (k+1:ℝ)^(α*2) = ((k+1:ℝ)^α)^2 from by simpa using Real.rpow_mul_natCast hk.le α 2]
  ring
private lemma moAC (f : ℝ → ℝ) (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (B E : ℝ) (hB : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
       |f u + f v - 2*f ((u+v)/2)| ≤ B*(v-u))
    (hE : ∀ n, (∫ y in a..b, (moStep f n a b y)^2) ≤ E) :
    AbsolutelyContinuousOnInterval f a b := by
  have hE0 : 0 ≤ E := (intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)).trans (hE 0)
  have htend (x : ℝ) (hx : x ∈ Icc a b) :
      Tendsto (fun n => ∫ y in a..x, moStep f n a b y) atTop (𝓝 (f x-f a)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul (B*(b-a)))
    rw [Real.dist_eq]
    simpa using moApprox f hf n hab hx.1 hx.2 B hB
  unfold AbsolutelyContinuousOnInterval
  rw [Metric.tendsto_nhds]
  intro ε hε
  let t := ε/(2*(E+1))
  have ht : 0 < t := by dsimp [t]; positivity
  have htE : t*E ≤ ε/2 := by
    dsimp [t]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [Filter.eventually_inf_principal]
  filter_upwards [show ∀ᶠ (F : ℕ × (ℕ → ℝ × ℝ)) in AbsolutelyContinuousOnInterval.totalLengthFilter,
      (∑ i ∈ Finset.range F.1, dist (F.2 i).1 (F.2 i).2) < ε*t from by
    unfold AbsolutelyContinuousOnInterval.totalLengthFilter
    exact preimage_mem_comap (Iio_mem_nhds (mul_pos hε ht))] with F hF hdis
  rcases hdis with ⟨hinside, hpair⟩
  let J := Finset.range F.1
  let u := fun i => min (F.2 i).1 (F.2 i).2
  let v := fun i => max (F.2 i).1 (F.2 i).2
  have huv (i : ℕ) : u i ≤ v i := min_le_max
  have hu i (hi : i ∈ J) : u i ∈ Icc a b := by
    have h := hinside i hi
    rw [uIcc_of_le hab.le] at h
    exact ⟨le_min h.1.1 h.2.1, (min_le_left ..).trans h.1.2⟩
  have hv i (hi : i ∈ J) : v i ∈ Icc a b := by
    have h := hinside i hi
    rw [uIcc_of_le hab.le] at h
    exact ⟨h.1.1.trans (le_max_left ..), max_le h.1.2 h.2.2⟩
  have hlen : (∑ i ∈ J, (v i-u i)) < ε*t := by
    convert hF using 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp [u,v]
    rw [Real.dist_eq]
    rcases le_total (F.2 i).1 (F.2 i).2 with h | h
    · rw [min_eq_left h,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
  have hlim (i : ℕ) (hi : i ∈ J) :
      Tendsto (fun n => |∫ y in u i..v i, moStep f n a b y|) atTop
        (𝓝 (dist (f (F.2 i).1) (f (F.2 i).2))) := by
    have h := ((htend (v i) (hv i hi)).sub (htend (u i) (hu i hi))).abs
    have eq (n : ℕ) :
        (∫ y in a..v i, moStep f n a b y) - (∫ y in a..u i, moStep f n a b y) =
         ∫ y in u i..v i, moStep f n a b y := by
      have hh := moInt f n hab.le id
      have h₁ := hh.mono_set (c := a) (d := u i) (by
        rw [uIcc_of_le (hu i hi).1,uIcc_of_le hab.le]; exact Icc_subset_Icc_right (hu i hi).2)
      have h₂ := hh.mono_set (c := u i) (d := v i) (by
        rw [uIcc_of_le (huv i),uIcc_of_le hab.le]; exact Icc_subset_Icc (hu i hi).1 (hv i hi).2)
      have e := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
      change (∫ y in a..u i, moStep f n a b y) + (∫ y in u i..v i, moStep f n a b y) = _ at e
      simp only [id_eq] at e
      linarith
    simp only [eq] at h
    convert h using 2
    rw [Real.dist_eq]
    dsimp [u,v]
    rcases le_total (F.2 i).1 (F.2 i).2 with h | h
    · rw [min_eq_left h,max_eq_right h,abs_sub_comm (f (F.2 i).1)]
      congr 1 <;> ring
    · rw [min_eq_right h,max_eq_left h]
      congr 1 <;> ring
  have hsum : ∀ n, (∑ i ∈ J, |∫ y in u i..v i, moStep f n a b y|) ≤
      t*E + (∑ i ∈ J, (v i-u i))/(4*t) := by
    intro n
    let g := moStep f n a b
    have hg := moInt f n hab.le (fun z => z^2)
    have hsub i (hi : i ∈ J) : uIcc (u i) (v i) ⊆ uIcc a b := by
      rw [uIcc_of_le (huv i),uIcc_of_le hab.le]
      exact Icc_subset_Icc (hu i hi).1 (hv i hi).2
    have hbound i (hi : i ∈ J) :
        |∫ y in u i..v i, g y| ≤ t*(∫ y in u i..v i, (g y)^2) + (v i-u i)/(4*t) := by
      have hm := (moInt f n hab.le abs).mono_set (hsub i hi)
      have hm' := (hg.mono_set (hsub i hi)).const_mul t
      have hh := intervalIntegral.integral_mono_on (huv i) hm
        (hm'.add (intervalIntegrable_const (c := 1/(4*t)))) (fun y _ => by
          change |g y| ≤ t*(g y)^2+1/(4*t)
          apply sub_nonneg.mp
          apply nonneg_of_mul_nonneg_right _ (show 0 < 4*t by positivity)
          rw [show (4*t)*(t*(g y)^2+1/(4*t)-|g y|) = (2*t*|g y|-1)^2 by
            field_simp [ht.ne']; nlinarith [sq_abs (g y)]]
          exact sq_nonneg _)
      simp only [intervalIntegral.integral_add hm' intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hh
      have hnorm := intervalIntegral.norm_integral_le_integral_norm (f := g) (μ := volume) (huv i)
      simp only [Real.norm_eq_abs] at hnorm
      simpa [div_eq_mul_inv] using hnorm.trans hh
    have he : (∑ i ∈ J, ∫ y in u i..v i, (g y)^2) ≤ E := by
      simp only [intervalIntegral.integral_of_le (huv _)]
      have hh := integral_biUnion_finset (μ := volume) (f := fun y => (g y)^2) (s := fun i => Ioc (u i) (v i)) J
        (fun _ _ => measurableSet_Ioc) (by exact hpair)
        (fun i hi => (intervalIntegrable_iff_integrableOn_Ioc_of_le (huv i)).1 (hg.mono_set (hsub i hi)))
      rw [← hh]
      have hgi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hg
      refine (setIntegral_mono_set hgi (ae_of_all _ (fun y => sq_nonneg (g y))) (ae_of_all volume (show ∀ y, y ∈ (⋃ i ∈ J, Ioc (u i) (v i)) → y ∈ Ioc a b from ?_))).trans ?_
      · intro y hy
        simp only [mem_iUnion] at hy
        obtain ⟨i,hi,hy⟩ := hy
        exact ⟨(hu i hi).1.trans_lt hy.1, hy.2.trans (hv i hi).2⟩
      · rw [← intervalIntegral.integral_of_le hab.le]
        exact hE n
    refine (Finset.sum_le_sum hbound).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    exact add_le_add_left (mul_le_mul_of_nonneg_left he ht.le) _
  have h := le_of_tendsto (tendsto_finsetSum J hlim) (Eventually.of_forall hsum)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => dist_nonneg))]
  exact h.trans_lt (by
    have hh : (∑ i ∈ J, (v i-u i))/(4*t) < ε/4 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    linarith)
private lemma moBarrier (g : ℝ → ℝ) (hg : Continuous g) {a b B : ℝ} (hab : a < b)
    (hB : 0 ≤ B) (hga : g a = 0) (hgb : g b = 0)
    (hh : ∀ u v, a ≤ u → u < v → v ≤ b → |g u+g v-2*g ((u+v)/2)| ≤ B*(v-u))
    (hmax : ∀ z ∈ Icc a b, |g z| ≤ B*(b-a)) {x : ℝ} (hx : x ∈ Icc a b) :
    |g x| ≤ 4*B*Real.sqrt (b-a)*Real.sqrt (x-a) := by
  let p := fun z : ℝ => 4*B*Real.sqrt (b-a)*Real.sqrt (z-a)
  have hp : Continuous p := by dsimp [p]; fun_prop
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
    ((hg.abs.sub hp).continuousOn)
  change |g x| ≤ p x
  by_contra! h
  have hmpos : 0 < |g z|-p z := lt_of_lt_of_le (sub_pos.mpr h) (hm hx)
  have hz' : a < z := by
    refine lt_of_le_of_ne hz.1 ?_
    intro e
    subst z
    simp [p,hga] at hmpos
  have hs : Real.sqrt (z-a) ≤ Real.sqrt (b-a) := Real.sqrt_le_sqrt (by linarith [hz.2])
  have hl := Real.sq_sqrt (sub_nonneg.mpr hab.le)
  have hzsq := Real.sq_sqrt (sub_nonneg.mpr hz.1)
  have hpz : 4*B*(z-a) ≤ p z := by
    dsimp [p]
    nlinarith [mul_nonneg (mul_nonneg hB (Real.sqrt_nonneg (z-a))) (sub_nonneg.mpr hs),
      congrArg (fun t => B*t) hzsq]
  by_cases hb : 2*z-a ≤ b
  · have hzz : 2*z-a ∈ Icc a b := ⟨by linarith,hb⟩
    have he := hh a (2*z-a) le_rfl (by linarith) hb
    rw [show (a+(2*z-a))/2=z by ring, hga, zero_add] at he
    have ht := abs_sub (g (2*z-a)) (g (2*z-a)-2*g z)
    rw [show g (2*z-a)-(g (2*z-a)-2*g z)=2*g z by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
    have hs' : Real.sqrt (2*z-a-a) ≤ (3/2)*Real.sqrt (z-a) := by
      have he' := Real.sq_sqrt (show 0 ≤ 2*z-a-a by linarith)
      by_contra! hbad
      have hpos : 0 < Real.sqrt (2*z-a-a) + (3/2)*Real.sqrt (z-a) := by
        have h₀ := Real.sqrt_nonneg (z-a)
        linarith [Real.sqrt_nonneg (2*z-a-a)]
      nlinarith [mul_pos (sub_pos.mpr hbad) hpos]
    have hp' : p (2*z-a) ≤ (3/2)*p z := by
      dsimp [p]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left hs' (show 0 ≤ 4*B*Real.sqrt (b-a) by positivity)
    have hm' : |g (2*z-a)| - p (2*z-a) ≤ |g z|-p z := hm hzz
    nlinarith only [hp', hm', ht, he, hpz, hmpos]
  · have hh' := hmax z hz
    nlinarith only [hpz, hmpos, hh', mul_nonneg hB (show 0 ≤ 4*(z-a)-(b-a) by linarith)]

private lemma moParts {g : ℝ → ℝ} (hg : Continuous g) {a b s t : ℝ}
    (hac : AbsolutelyContinuousOnInterval g a b) :
    (∫ y in a..b, deriv g y * (s*y+t)) =
      g b*(s*b+t)-g a*(s*a+t) - ∫ y in a..b, g y*s := by
  let w := fun y : ℝ => s*y+t
  have hd (y : ℝ) : HasDerivAt w s y := by
    have h := ((hasDerivAt_id y).const_mul s).add_const t
    change HasDerivAt (fun x : ℝ => s*x+t) (s*1) y at h
    rw [mul_one] at h
    exact h
  have hw : AbsolutelyContinuousOnInterval w a b := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨|s|, abs_nonneg s⟩)
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    simp only [Real.dist_eq]
    change |s*x+t-(s*y+t)| ≤ |s| * |x-y|
    rw [show s*x+t-(s*y+t)=s*(x-y) by ring,abs_mul]
  have hi := hac.intervalIntegrable_deriv.mul_continuousOn (g := w) (by dsimp [w]; fun_prop)
  have hj : IntervalIntegrable (fun y => g y*s) volume a b := (hg.mul continuous_const).intervalIntegrable ..
  have he : (∫ y in a..b, deriv (g*w) y) = ∫ y in a..b, deriv g y*w y+g y*s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hac.ae_differentiableAt] with y hy hy'
    exact ((hy (uIoc_subset_uIcc hy')).hasDerivAt.mul (hd y)).deriv
  rw [intervalIntegral.integral_add hi hj] at he
  have h := (hac.mul hw).integral_deriv_eq_sub
  rw [he] at h
  change _ = g b*w b-g a*w a at h
  linarith
private lemma moAffineInt (s t u v : ℝ) :
    (∫ y in u..v, s*y+t) = (v-u)*(s*(u+v)/2+t) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => s*y^2/2+t*y)]
  · ring
  · intro y _
    have h := ((((hasDerivAt_id y).pow 2).const_mul s).div_const 2).add ((hasDerivAt_id y).const_mul t)
    convert h using 1
    · funext z
      change s*z^2/2+t*z = s*(id z)^2/2+t*id z
      rfl
    · simp
      ring
  · exact (show Continuous (fun y : ℝ => s*y+t) by fun_prop).intervalIntegrable ..

private lemma moBound {f : ℝ → ℝ} (hf : Continuous f) {a b B : ℝ} (hab : a < b)
    (hac : AbsolutelyContinuousOnInterval f a b)
    (hB : 0 ≤ B)
    (hh : ∀ u v, a ≤ u → u < v → v ≤ b → |f u+f v-2*f ((u+v)/2)| ≤ B*(v-u)) :
    (∫ x in a..b, |(∫ y in a..x, deriv f y * (y-a))/(x-a)^2 -
          (∫ y in x..b, deriv f y * (b-y))/(b-x)^2|) ≤ 32*B*(b-a) := by
  let s := moSlope f a b
  let t := f a-s*a
  let g := fun y : ℝ => f y-(s*y+t)
  have hg : Continuous g := hf.sub (by fun_prop)
  have ga : g a = 0 := by dsimp [g,t]; ring
  have gb : g b = 0 := by
    dsimp [g,t,s,moSlope]
    field_simp [ne_of_gt (sub_pos.mpr hab)] <;> ring
  have hmid u v (hu : a ≤ u) (huv : u < v) (hv : v ≤ b) :
      |g u+g v-2*g ((u+v)/2)| ≤ B*(v-u) := by
    convert hh u v hu huv hv using 2 <;> (dsimp [g]; ring)
  have hmax z (hz : z ∈ Icc a b) : |g z| ≤ B*(b-a) := by
    have h := moApprox f hf 0 hab hz.1 hz.2 B hh
    simp only [moStep, intervalIntegral.integral_const, smul_eq_mul, pow_zero, mul_one] at h
    rw [← abs_neg] at h
    convert h using 2 <;> (dsimp [g,t,s]; ring)
  let M := 4*B*Real.sqrt (b-a)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hleft y (hy : y ∈ Icc a b) : |g y| ≤ M*Real.sqrt (y-a) :=
    moBarrier g hg hab hB ga gb hmid hmax hy
  have hright y (hy : y ∈ Icc a b) : |g y| ≤ M*Real.sqrt (b-y) := by
    let r := fun z : ℝ => g (a+b-z)
    have hR z (hz : z ∈ Icc a b) : a+b-z ∈ Icc a b := ⟨by linarith [hz.2],by linarith [hz.1]⟩
    have h := moBarrier r (hg.comp (by fun_prop)) hab hB
      (by dsimp [r]; rw [show a+b-a=b by ring,gb])
      (by dsimp [r]; rw [show a+b-b=a by ring,ga])
      (fun u v hu huv hv => by
        dsimp [r]
        have e := hmid (a+b-v) (a+b-u) (by linarith) (by linarith) (by linarith)
        rw [show (a+b-v+(a+b-u))/2=a+b-(u+v)/2 by ring, add_comm, show a+b-u-(a+b-v)=v-u by ring] at e
        exact e)
      (fun z hz => hmax _ (hR z hz)) (hR y hy)
    dsimp [r] at h
    rwa [show a+b-(a+b-y)=y by ring, show a+b-y-a=b-y by ring] at h
  have hgint (u v : ℝ) :
      (∫ y in u..v, f y) = (∫ y in u..v, g y)+(v-u)*(s*(u+v)/2+t) := by
    rw [← moAffineInt, ← intervalIntegral.integral_add (hg.intervalIntegrable ..)
      ((show Continuous (fun y : ℝ => s*y+t) by fun_prop).intervalIntegrable ..)]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp [g]; ring
  have hlint u v (huv : u ≤ v) (W : ℝ) (hW : ∀ y ∈ Icc u v, |g y| ≤ W) :
      |∫ y in u..v, g y| ≤ (v-u)*W := by
    have h := intervalIntegral.norm_integral_le_integral_norm (f := g) (μ := volume) huv
    simp only [Real.norm_eq_abs] at h
    apply h.trans
    have hh := intervalIntegral.integral_mono_on huv (hg.abs.intervalIntegrable u v)
      (intervalIntegrable_const (c := W) (μ := volume)) hW
    simpa [intervalIntegral.integral_const,smul_eq_mul] using hh
  let F := fun x : ℝ => |(∫ y in a..x, deriv f y * (y-a))/(x-a)^2 -
          (∫ y in x..b, deriv f y * (b-y))/(b-x)^2|
  let P := fun x : ℝ => (x-a)^(-1/2:ℝ)
  let Q := fun x : ℝ => (b-x)^(-1/2:ℝ)
  have hF x (hx : x ∈ Ioo a b) : F x ≤ 2*M*P x+2*M*Q x := by
    have ha := hx.1
    have hb := hx.2
    have hax : 0 < x-a := sub_pos.mpr ha
    have hxb : 0 < b-x := sub_pos.mpr hb
    have h₁ := moParts hf (s := 1) (t := -a) (hac.mono (by
      rw [uIcc_of_le ha.le,uIcc_of_le hab.le]; exact Icc_subset_Icc_right hb.le))
    have h₂ := moParts hf (s := -1) (t := b) (hac.mono (by
      rw [uIcc_of_le hb.le,uIcc_of_le hab.le]; exact Icc_subset_Icc_left ha.le))
    have e₁ : (∫ y in a..x, deriv f y*(y-a))/(x-a)^2 =
        s/2+(g x*(x-a)-(∫ y in a..x,g y))/(x-a)^2 := by
      simp only [one_mul, mul_one, ← sub_eq_add_neg, sub_self, mul_zero, sub_zero] at h₁
      rw [h₁, hgint]
      change _ = _
      dsimp [g] at *
      field_simp [hax.ne']
      ring
    have e₂ : (∫ y in x..b, deriv f y*(b-y))/(b-x)^2 =
        s/2+((∫ y in x..b,g y)-g x*(b-x))/(b-x)^2 := by
      simp only [neg_one_mul, ← sub_eq_neg_add, sub_self, mul_zero, zero_sub, mul_neg_one,
        intervalIntegral.integral_neg, sub_neg_eq_add] at h₂
      rw [h₂,hgint]
      dsimp [g] at *
      field_simp [hxb.ne']
      ring
    have key (d A I : ℝ) (hd : 0 < d) (hA : |A| ≤ M*Real.sqrt d)
        (hI : |I| ≤ d*(M*Real.sqrt d)) :
        |(A*d-I)/d^2| ≤ 2*M*d^(-1/2:ℝ) := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hd)]
      rw [div_le_iff₀ (sq_pos_of_pos hd)]
      calc
        |A*d-I| ≤ |A*d|+|I| := abs_sub ..
        _ ≤ 2*M*Real.sqrt d*d := by
          rw [abs_mul, abs_of_pos hd]
          nlinarith [mul_le_mul_of_nonneg_right hA hd.le]
        _ = 2*M*d^(-1/2:ℝ)*d^2 := by
          rw [Real.sqrt_eq_rpow]
          have he : d^(1/2:ℝ)*d = d^(-1/2:ℝ)*d^2 := by
            calc
              _ = d^(1/2:ℝ)*d^(1:ℝ) := by rw [Real.rpow_one]
              _ = d^((1/2:ℝ)+1) := (Real.rpow_add hd _ _).symm
              _ = d^((-1/2:ℝ)+2) := by norm_num
              _ = _ := by rw [Real.rpow_add hd, show (2:ℝ)=(2:ℕ) by norm_num, Real.rpow_natCast]
          linear_combination (2*M)*he
    have hL := key (x-a) (g x) (∫ y in a..x,g y) hax (hleft x ⟨ha.le,hb.le⟩)
      (hlint a x ha.le _ (fun y hy => (hleft y ⟨hy.1,hy.2.trans hb.le⟩).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hy.2])) hM)))
    have hR := key (b-x) (g x) (∫ y in x..b,g y) hxb (hright x ⟨ha.le,hb.le⟩)
      (hlint x b hb.le _ (fun y hy => (hright y ⟨ha.le.trans hy.1,hy.2⟩).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hy.1])) hM)))
    dsimp [F,P,Q]
    rw [e₁,e₂]
    rw [show s/2+(g x*(x-a)-(∫ y in a..x,g y))/(x-a)^2 -
      (s/2+((∫ y in x..b,g y)-g x*(b-x))/(b-x)^2) =
      (g x*(x-a)-(∫ y in a..x,g y))/(x-a)^2 +
      (g x*(b-x)-(∫ y in x..b,g y))/(b-x)^2 by ring]
    exact (abs_add_le ..).trans (add_le_add hL hR)
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b-a) (r := -1/2) (by norm_num)
  have hP : IntervalIntegrable P volume a b := by simpa [P] using hi.comp_sub_right a
  have hQ : IntervalIntegrable Q volume a b := by simpa [Q] using (hi.comp_sub_left b).symm
  have hI : (∫ x in (0:ℝ)..b-a, x^(-1/2:ℝ)) = 2*Real.sqrt (b-a) := by
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num [Real.sqrt_eq_rpow, Real.zero_rpow]
    ring
  have hIP : (∫ x in a..b,P x) = 2*Real.sqrt (b-a) := by
    simpa [P, hI] using (intervalIntegral.integral_comp_sub_right (a := a) (b := b) (fun u : ℝ => u^(-1/2:ℝ)) a)
  have hIQ : (∫ x in a..b,Q x) = 2*Real.sqrt (b-a) := by
    simpa [Q, hI] using (intervalIntegral.integral_comp_sub_left (a := a) (b := b) (fun u : ℝ => u^(-1/2:ℝ)) b)
  have hmono : (∫ x in a..b,F x) ≤ ∫ x in a..b, 2*M*P x+2*M*Q x := by
    rw [intervalIntegral.integral_of_le hab.le,intervalIntegral.integral_of_le hab.le]
    apply integral_mono_of_nonneg (ae_of_all _ (fun x => abs_nonneg _))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 ((hP.const_mul _).add (hQ.const_mul _)))
    change ∀ᵐ x ∂volume.restrict (Ioc a b), F x ≤ 2*M*P x+2*M*Q x
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hn : ∀ᵐ x ∂volume, x ≠ b := by
      rw [ae_iff]
      simpa using (measure_singleton (μ := volume) b)
    filter_upwards [hn] with x hxb hx
    exact hF x ⟨hx.1,lt_of_le_of_ne hx.2 hxb⟩
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_add (hP.const_mul _) (hQ.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hIP,hIQ]
  dsimp [M]
  nlinarith [congrArg (fun z => B*z) (Real.sq_sqrt (sub_nonneg.mpr hab.le))]
theorem OMA.solution : type_of% @OMA.S_mo_162982.main := by
  intro α hα f hf hh
  obtain ⟨K,hK⟩ := hh
  have ha : 0 < α := by linarith
  have hK0 : 0 ≤ K := by
    have h := hK 0 (1/2) (by norm_num) (by norm_num)
    have hlog : 0 < Real.log 2 ^ α := Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _
    norm_num at h
    have hh := (abs_nonneg _).trans h
    have h' : 0 ≤ K*(1/2) := by simpa using (le_div_iff₀ hlog).1 hh
    linarith
  let D := fun k : ℕ => K / (Real.log 2 * ((k:ℝ)+1))^α
  have hd : ∀ k u v, u < v → v-u ≤ (1/2:ℝ)^k →
      |f u+f v-2*f ((u+v)/2)| ≤ D k*(v-u) := by
    intro k u v huv hl
    have hr : 0 < (1/2:ℝ)^(k+1) := by positivity
    have hr' : (1/2:ℝ)^(k+1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have e := moLog α K ha hK0 f hK huv hr hr' (by rw [pow_succ]; linarith)
    have he : Real.log (1/(1/2:ℝ)^(k+1)) = Real.log 2*((k:ℝ)+1) := by
      rw [← one_div_pow]
      norm_num [Real.log_pow, Nat.cast_add]
      ring
    rw [he] at e
    exact e
  have hs : Summable (fun k => (D k)^2) := moSummable hα
  refine ⟨32*K, ?_⟩
  intro a b hab hl
  let B := K / Real.log (1/(b-a))^α
  have hB : 0 ≤ B := div_nonneg hK0 (Real.rpow_nonneg (Real.log_pos ((one_lt_div (sub_pos.mpr hab)).2 hl)).le _)
  have he u v (hu : a ≤ u) (huv : u < v) (hv : v ≤ b) :
       |f u+f v-2*f ((u+v)/2)| ≤ B*(v-u) :=
    moLog α K ha hK0 f hK huv (sub_pos.mpr hab) hl (by linarith)
  have hac := moAC f hf hab B ((b-a)*((moSlope f a b)^2+∑' j, (D j)^2)) he (fun n => by
    have hn := moEnergy f D hd n 0 hab (by simpa using hl.le)
    simp only [Nat.zero_add] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (hs.sum_le_tsum (Finset.range n) (fun _ _ => sq_nonneg _)) _) (sub_nonneg.mpr hab.le)))
  convert moBound hf hab hac hB he using 1
  dsimp [B]
  ring
