import OMAStatements.S_mo_380483
open OMA.S_mo_380483
open scoped ENNReal

private lemma circle_lift {p : ℝ} (z : AddCircle p) :
    ∃ t : ℝ, (t : AddCircle p) = z ∧ |t| = ‖z‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  let n : ℤ := round (p⁻¹ * x)
  refine ⟨x - (n : ℝ) * p, ?_, ?_⟩
  · have hz : (((n : ℝ) * p : ℝ) : AddCircle p) = 0 :=
      (AddCircle.coe_eq_zero_iff p).2 ⟨n, by rw [zsmul_eq_mul]⟩
    rw [AddCircle.coe_sub, hz, sub_zero]
  · exact (AddCircle.norm_eq p).symm

private lemma circle_norm_small {p t : ℝ} (hp : 0 < p) (ht : |t| ≤ p / 2) :
    ‖(t : AddCircle p)‖ = |t| := by
  have ht' := abs_le.mp ht
  have hdiv : p⁻¹ * t = t / p := by ring
  rw [AddCircle.norm_eq, hdiv]
  by_cases h : t < p / 2
  · have hr : round (t / p) = 0 := round_eq_zero_iff.mpr
      ⟨(le_div_iff₀ hp).2 (by linarith), (div_lt_iff₀ hp).2 (by linarith)⟩
    simp [hr]
  · have he : t = p / 2 := le_antisymm ht'.2 (le_of_not_gt h)
    subst t
    have hh : p / 2 / p = 1 / 2 := by field_simp
    have hr : round ((1 : ℝ) / 2) = 1 := round_eq_iff.mpr (by norm_num [Set.mem_Ico])
    rw [hh, hr]
    norm_num
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by positivity)]
    ring

private lemma circle_norm_le {p : ℝ} (hp : 0 ≤ p) (t : ℝ) :
    ‖(t : AddCircle p)‖ ≤ |t| := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [AddCircle.norm_eq]
  by_cases h : |t| ≤ p / 2
  · exact (circle_norm_small hp h).le
  · have h' : ‖(t : AddCircle p)‖ ≤ p / 2 := by
      simpa [abs_of_pos hp] using (AddCircle.norm_le_half_period p (x := (t : AddCircle p)) hp.ne')
    exact h'.trans (le_of_not_ge h)

private lemma circle_lift_dist {p : ℝ} (hp : 0 ≤ p) {m x y : AddCircle p} {a b : ℝ}
    (ha : (a : AddCircle p) = x - m) (hb : (b : AddCircle p) = y - m) :
    dist x y ≤ |a - b| := by
  have h := circle_norm_le hp (a - b)
  rw [AddCircle.coe_sub, ha, hb, sub_sub_sub_cancel_right] at h
  simpa [dist_eq_norm] using h

private lemma circle_has_mid {p : ℝ} (hp : 0 ≤ p) (x y : AddCircle p) :
    ∃ m : AddCircle p, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 := by
  obtain ⟨t, ht, hn⟩ := circle_lift (y - x)
  let m := x + ((t / 2 : ℝ) : AddCircle p)
  have he : ((t / 2 : ℝ) : AddCircle p) + ((t / 2 : ℝ) : AddCircle p) = y - x := by
    rw [← AddCircle.coe_add, show t / 2 + t / 2 = t by ring, ht]
  have hmx : m - x = ((t / 2 : ℝ) : AddCircle p) := by dsimp [m]; abel
  have hym : y - m = ((t / 2 : ℝ) : AddCircle p) := by
    dsimp [m]
    rw [sub_add_eq_sub_sub, ← he, add_sub_cancel_left]
  have h := circle_norm_le hp (t / 2)
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hn, ← dist_eq_norm, dist_comm y x] at h
  have h₁ : dist x m ≤ dist x y / 2 := by rw [dist_comm, dist_eq_norm m x, hmx]; exact h
  have h₂ : dist m y ≤ dist x y / 2 := by rw [dist_comm m y, dist_eq_norm y m, hym]; exact h
  have h₃ := dist_triangle x m y
  exact ⟨m, by linarith, by linarith⟩

private lemma circle_comparison {p : ℝ} (hp : 0 ≤ p) (q x y m : AddCircle p)
    (hx : dist x m = dist x y / 2) (hy : dist m y = dist x y / 2) :
    dist x q ^ 2 + dist y q ^ 2 ≤ 2 * dist m q ^ 2 + dist x y ^ 2 / 2 := by
  obtain ⟨a, ha, ha'⟩ := circle_lift (x - m)
  obtain ⟨b, hb, hb'⟩ := circle_lift (y - m)
  obtain ⟨d, hd, hd'⟩ := circle_lift (q - m)
  rw [← dist_eq_norm, hx] at ha'
  rw [← dist_eq_norm, dist_comm y m, hy] at hb'
  rw [← dist_eq_norm, dist_comm q m] at hd'
  have h₁ := circle_lift_dist hp ha hb
  have h₂ := circle_lift_dist hp ha hd
  have h₃ := circle_lift_dist hp hb hd
  have h₄ : dist x y ^ 2 ≤ (a - b) ^ 2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ dist_nonneg h₁ 2)
  have h₅ : dist x q ^ 2 ≤ (a - d) ^ 2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ dist_nonneg h₂ 2)
  have h₆ : dist y q ^ 2 ≤ (b - d) ^ 2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ dist_nonneg h₃ 2)
  have h₇ := congrArg (fun t : ℝ => t ^ 2) ha'
  have h₈ := congrArg (fun t : ℝ => t ^ 2) hb'
  have h₉ := congrArg (fun t : ℝ => t ^ 2) hd'
  simp only [sq_abs] at h₇ h₈ h₉
  have hz : a + b = 0 := by
    have ht : (a + b) ^ 2 ≤ 0 := by nlinarith
    by_contra hn
    exact (not_lt_of_ge ht) (sq_pos_of_ne_zero hn)
  rw [show b = -a by linarith] at h₆
  nlinarith

private abbrev CircleProduct (p : ℕ → ℝ) := ↥(lp (fun i => AddCircle (p i)) 2)

private lemma product_sq_dist {p : ℕ → ℝ} (x y : CircleProduct p) :
    dist x y ^ 2 = ∑' i, dist (x i) (y i) ^ 2 := by
  simpa only [dist_eq_norm, ENNReal.toReal_ofNat, Real.rpow_two,
    lp.coeFn_sub, Pi.sub_apply] using
    (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (x - y))

private lemma product_summable {p : ℕ → ℝ} (x y : CircleProduct p) :
    Summable fun i => dist (x i) (y i) ^ 2 := by
  simpa only [dist_eq_norm, ENNReal.toReal_ofNat, Real.rpow_two,
    lp.coeFn_sub, Pi.sub_apply] using ((lp.memℓp (x - y)).summable (by norm_num))

private lemma product_has_mid {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (x y : CircleProduct p) :
    ∃ m : CircleProduct p, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 := by
  classical
  choose v hv₁ hv₂ using fun i => circle_has_mid (hp i) (x i) (y i)
  have hnorm (i : ℕ) : ‖v i‖ ≤ ‖x i‖ + ‖(x - y) i‖ := by
    have h := dist_triangle (v i) (x i) (0 : AddCircle (p i))
    rw [dist_zero_right, dist_zero_right, dist_comm (v i) (x i), hv₁] at h
    rw [lp.coeFn_sub, Pi.sub_apply, ← dist_eq_norm]
    linarith [dist_nonneg (x := x i) (y := y i)]
  have hs : Memℓp v 2 := by
    apply Memℓp.mono ((lp.memℓp x).norm.add (lp.memℓp (x - y)).norm)
    exact hnorm
  let m : CircleProduct p := ⟨v, hs⟩
  have hm₁ : dist x m ^ 2 = dist x y ^ 2 / 4 := by
    rw [product_sq_dist x m, product_sq_dist x y]
    simp only [show ∀ i, m i = v i from fun _ => rfl, hv₁, div_pow]
    rw [tsum_div_const]
    norm_num
  have hm₂ : dist m y ^ 2 = dist x y ^ 2 / 4 := by
    rw [product_sq_dist m y, product_sq_dist x y]
    simp only [show ∀ i, m i = v i from fun _ => rfl, hv₂, div_pow]
    rw [tsum_div_const]
    norm_num
  refine ⟨m, ?_, ?_⟩ <;>
    first
    | nlinarith [dist_nonneg (x := x) (y := m), dist_nonneg (x := x) (y := y)]
    | nlinarith [dist_nonneg (x := m) (y := y), dist_nonneg (x := x) (y := y)]

private lemma product_mid_coordinate {p : ℕ → ℝ} {x y m : CircleProduct p}
    (hx : dist x m = dist x y / 2) (hy : dist m y = dist x y / 2) (i : ℕ) :
    dist (x i) (m i) = dist (x i) (y i) / 2 ∧
    dist (m i) (y i) = dist (x i) (y i) / 2 := by
  let a := fun j => dist (x j) (m j)
  let b := fun j => dist (m j) (y j)
  let c := fun j => dist (x j) (y j)
  let f := fun j => 2 * (a j ^ 2 + b j ^ 2) - c j ^ 2
  have hsq (j : ℕ) : c j ^ 2 ≤ (a j + b j) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (dist_triangle (x j) (m j) (y j)) 2
  have hle (j : ℕ) : (a j - b j) ^ 2 ≤ f j := by
    dsimp [f]
    nlinarith only [hsq j]
  have hnon (j : ℕ) : 0 ≤ f j := (sq_nonneg _).trans (hle j)
  have ha : Summable fun j => a j ^ 2 := product_summable x m
  have hb : Summable fun j => b j ^ 2 := product_summable m y
  have hc : Summable fun j => c j ^ 2 := product_summable x y
  have hf : Summable f := ((ha.add hb).mul_left 2).sub hc
  have hsum : ∑' j, f j = 0 := by
    dsimp [f, a, b, c]
    rw [((ha.add hb).mul_left 2).tsum_sub hc, (ha.add hb).tsum_mul_left,
      ha.tsum_add hb, ← product_sq_dist, ← product_sq_dist, ← product_sq_dist, hx, hy]
    ring
  have hz : f i = 0 := le_antisymm (hsum ▸ hf.le_tsum i (fun j _ => hnon j)) (hnon i)
  have hab : a i = b i := by
    by_contra hn
    have hpos := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    linarith only [hpos, hle i, hz]
  have hc' : c i = 2 * a i := by
    have he : c i ^ 2 = (2 * a i) ^ 2 := by
      dsimp [f] at hz
      rw [← hab] at hz
      nlinarith only [hz]
    exact (sq_eq_sq₀ dist_nonneg (by dsimp [a]; positivity)).mp he
  constructor <;> change _ = c i / 2
  · change a i = c i / 2
    linarith only [hc']
  · change b i = c i / 2
    linarith only [hc', hab]

private lemma product_alex {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) :
    AlexandrovAtLeast 0 (CircleProduct p) := by
  refine ⟨inferInstance, product_has_mid hp, ?_⟩
  intro q x y m hx hy
  simp only [MidpointComparison, lt_self_iff_false, if_false]
  have hs (i : ℕ) := product_mid_coordinate hx hy i
  have hi (i : ℕ) := circle_comparison (hp i) (q i) (x i) (y i) (m i) (hs i).1 (hs i).2
  have ha := product_summable x q
  have hb := product_summable y q
  have hc := product_summable x y
  have hd := product_summable m q
  have h := (ha.add hb).tsum_le_tsum hi ((hd.mul_left 2).add (hc.div_const 2))
  rw [ha.tsum_add hb, (hd.mul_left 2).tsum_add (hc.div_const 2), hd.tsum_mul_left,
    tsum_div_const, ← product_sq_dist, ← product_sq_dist, ← product_sq_dist,
    ← product_sq_dist] at h
  linarith

private lemma circle_coordinates {p t : ℝ} (ht : 0 < t) (hp : p = 8 * t) :
    ‖((3 * t : ℝ) : AddCircle p)‖ = 3 * t ∧
    ‖((5 * t : ℝ) : AddCircle p)‖ = 3 * t ∧
    dist ((3 * t : ℝ) : AddCircle p) ((5 * t : ℝ) : AddCircle p) = 2 * t := by
  subst p
  have hh : 0 < 8 * t := by positivity
  have hnorm (a : ℝ) (ha : |a| ≤ 8 * t / 2) := circle_norm_small hh ha
  have he : ((5 * t : ℝ) : AddCircle (8 * t)) = ((-(3 * t) : ℝ) : AddCircle (8 * t)) := by
    rw [show 5 * t = -(3 * t) + 8 * t by ring, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hnorm, abs_of_nonneg (by positivity)]
    rw [abs_of_nonneg (by positivity)]
    linarith
  · rw [he, AddCircle.coe_neg, norm_neg, hnorm, abs_of_nonneg (by positivity)]
    rw [abs_of_nonneg (by positivity)]
    linarith
  · rw [dist_eq_norm, ← AddCircle.coe_sub, show 3 * t - 5 * t = -(2 * t) by ring,
      AddCircle.coe_neg, norm_neg, hnorm, abs_of_nonneg (by positivity)]
    rw [abs_of_nonneg (by positivity)]
    linarith

private lemma circle_bad_mid {p t : ℝ} (ht : 0 < t) (hp : p = 8 * t) (m : AddCircle p)
    (hx : dist ((3 * t : ℝ) : AddCircle p) m = t)
    (hy : dist m ((5 * t : ℝ) : AddCircle p) = t) :
    ‖m‖ = 4 * t := by
  subst p
  have hh : 0 < 8 * t := by positivity
  let x : AddCircle (8 * t) := ↑(3 * t)
  obtain ⟨a, ha, habs⟩ := circle_lift (m - x)
  have he : (a : AddCircle (8 * t)) + x = m := by rw [ha, sub_add_cancel]
  rw [← dist_eq_norm, dist_comm m x, show x = ((3 * t : ℝ) : AddCircle (8 * t)) by rfl, hx] at habs
  rcases (abs_eq_abs.mp (habs.trans (abs_of_pos ht).symm)) with h | h
  · rw [← he, h, show x = ((3 * t : ℝ) : AddCircle (8 * t)) by rfl, ← AddCircle.coe_add,
      show t + 3 * t = 4 * t by ring, circle_norm_small hh, abs_of_nonneg (by positivity)]
    rw [abs_of_nonneg (by positivity)]
    linarith
  · have hm : m = ((2 * t : ℝ) : AddCircle (8 * t)) := by
      rw [← he, h, show x = ((3 * t : ℝ) : AddCircle (8 * t)) by rfl, ← AddCircle.coe_add]
      congr 1
      ring
    rw [hm, dist_eq_norm, ← AddCircle.coe_sub, show 2 * t - 5 * t = -(3 * t) by ring,
      AddCircle.coe_neg, norm_neg, (circle_coordinates ht rfl).1] at hy
    linarith

private lemma product_two_left {p : ℕ → ℝ} {n : ℕ} (hn : n ≠ 0)
    (a : AddCircle (p 0)) (b : AddCircle (p n)) :
    ((lp.single 2 0 a + lp.single 2 n b : CircleProduct p) 0) = a := by
  rw [lp.coeFn_add, lp.coeFn_single, lp.coeFn_single]
  change Pi.single (M := fun i => AddCircle (p i)) 0 a 0 +
    Pi.single (M := fun i => AddCircle (p i)) n b 0 = a
  simp [Pi.single_eq_of_ne (Ne.symm hn)]

private lemma product_two_right {p : ℕ → ℝ} {n : ℕ} (hn : n ≠ 0)
    (a : AddCircle (p 0)) (b : AddCircle (p n)) :
    ((lp.single 2 0 a + lp.single 2 n b : CircleProduct p) n) = b := by
  rw [lp.coeFn_add, lp.coeFn_single, lp.coeFn_single]
  change Pi.single (M := fun i => AddCircle (p i)) 0 a n +
    Pi.single (M := fun i => AddCircle (p i)) n b n = b
  simp [Pi.single_eq_of_ne hn]

private lemma product_two_dist {p : ℕ → ℝ} {n : ℕ} (hn : n ≠ 0)
    (a : AddCircle (p 0)) (b : AddCircle (p n)) :
    dist (lp.single 2 0 a + lp.single 2 n b : CircleProduct p) 0 ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [product_sq_dist, tsum_eq_sum (s := {0, n})]
  · rw [Finset.sum_pair (Ne.symm hn), product_two_left hn, product_two_right hn]
    simp
  · intro j hj
    have h₀ : j ≠ 0 := by intro h; exact hj (by simp [h])
    have hₙ : j ≠ n := by intro h; exact hj (by simp [h])
    rw [lp.coeFn_add, lp.coeFn_single, lp.coeFn_single]
    change dist (Pi.single (M := fun i => AddCircle (p i)) 0 a j +
      Pi.single (M := fun i => AddCircle (p i)) n b j) 0 ^ 2 = 0
    simp [Pi.single_eq_of_ne h₀, Pi.single_eq_of_ne hₙ]

private lemma product_two_bound {p : ℕ → ℝ} {n : ℕ} (hn : n ≠ 0) (m : CircleProduct p) :
    ‖m 0‖ ^ 2 + ‖m n‖ ^ 2 ≤ dist m 0 ^ 2 := by
  have h := (product_summable m 0).sum_le_tsum ({0, n} : Finset ℕ) (fun _ _ => sq_nonneg _)
  rw [Finset.sum_pair (Ne.symm hn), ← product_sq_dist] at h
  simpa [lp.coeFn_zero] using h

private lemma convex_midpoint {X : Type*} [MetricSpace X] {s : Set X}
    (hs : GeodesicallyConvex s) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    ∃ m ∈ s, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 := by
  obtain ⟨γ, h₀, h₁, hd, hmem⟩ := hs x hx y hy
  let u : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  refine ⟨γ u, hmem u, ?_, ?_⟩
  · rw [← h₀, hd]
    have he : dist (⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1) u = 1 / 2 := by
      change dist (0 : ℝ) (1 / 2) = 1 / 2
      norm_num [Real.dist_eq]
    rw [he]
    rw [h₀]
    ring
  · rw [← h₁, hd]
    have he : dist u (⟨1, by simp⟩ : Set.Icc (0 : ℝ) 1) = 1 / 2 := by
      change dist ((1 : ℝ) / 2) 1 = 1 / 2
      norm_num [Real.dist_eq]
    rw [he]
    rw [h₁]
    ring

private noncomputable instance liftedMetric {p : ℕ → ℝ} :
    MetricSpace (ULift (CircleProduct p)) :=
  MetricSpace.induced ULift.down ULift.down_injective inferInstance

private lemma lifted_alex {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) :
    AlexandrovAtLeast 0 (ULift (CircleProduct p)) := by
  let e : ULift (CircleProduct p) ≃ᵢ CircleProduct p :=
    ⟨Equiv.ulift, Isometry.of_dist_eq (fun _ _ => rfl)⟩
  refine ⟨e.completeSpace, ?_, ?_⟩
  · intro x y
    obtain ⟨m, hm₁, hm₂⟩ := product_has_mid hp x.down y.down
    exact ⟨⟨m⟩, hm₁, hm₂⟩
  · intro q x y m hx hy
    exact (product_alex hp).lowerComparison q.down x.down y.down m.down hx hy

private noncomputable def shrinkingPeriod (n : ℕ) : ℝ :=
  if n = 0 then 0 else (n : ℝ)⁻¹

private lemma shrinkingPeriod_nonneg (n : ℕ) : 0 ≤ shrinkingPeriod n := by
  unfold shrinkingPeriod
  split <;> positivity

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380483.main) := by
  intro h
  obtain ⟨r, hr, hc⟩ :=
    h 0 (ULift (CircleProduct shrinkingPeriod)) (lifted_alex shrinkingPeriod_nonneg) ⟨0⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
  have hnpos : 0 < (n : ℝ) := (by positivity : 0 < 1 / r).trans hn
  have hn₀ : n ≠ 0 := by
    intro he
    simp [he] at hnpos
  have hpn : 0 < shrinkingPeriod n := by
    simpa [shrinkingPeriod, hn₀] using inv_pos.mpr hnpos
  have hpr : shrinkingPeriod n < r := by
    rw [shrinkingPeriod, if_neg hn₀, inv_eq_one_div, div_lt_iff₀ hnpos]
    have hh := (div_lt_iff₀ hr).mp hn
    linarith
  let t := shrinkingPeriod n / 8
  have ht : 0 < t := by dsimp [t]; positivity
  have hp : shrinkingPeriod n = 8 * t := by dsimp [t]; ring
  have htr : 4 * t < r := by linarith
  have hrad : 0 ≤ r ^ 2 - (4 * t) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ r - 4 * t by linarith)
      (show 0 ≤ r + 4 * t by positivity)]
  let d := Real.sqrt (r ^ 2 - (4 * t) ^ 2)
  have hd : d ^ 2 = r ^ 2 - (4 * t) ^ 2 := Real.sq_sqrt hrad
  let a : AddCircle (shrinkingPeriod 0) := (d : AddCircle (shrinkingPeriod 0))
  have ha : ‖a‖ = d := by
    change ‖(d : AddCircle (shrinkingPeriod 0))‖ = d
    rw [AddCircle.norm_eq, show shrinkingPeriod 0 = 0 by simp [shrinkingPeriod]]
    simp [abs_of_nonneg (show 0 ≤ d from Real.sqrt_nonneg _)]
  let b : AddCircle (shrinkingPeriod n) := ↑(3 * t)
  let c : AddCircle (shrinkingPeriod n) := ↑(5 * t)
  obtain ⟨hb, hc', hbc⟩ := circle_coordinates ht hp
  let x : CircleProduct shrinkingPeriod :=
    lp.single (E := fun i => AddCircle (shrinkingPeriod i)) 2 0 a +
    lp.single (E := fun i => AddCircle (shrinkingPeriod i)) 2 n b
  let y : CircleProduct shrinkingPeriod :=
    lp.single (E := fun i => AddCircle (shrinkingPeriod i)) 2 0 a +
    lp.single (E := fun i => AddCircle (shrinkingPeriod i)) 2 n c
  have hx₀ : x 0 = a := product_two_left hn₀ a b
  have hy₀ : y 0 = a := product_two_left hn₀ a c
  have hxₙ : x n = b := product_two_right hn₀ a b
  have hyₙ : y n = c := product_two_right hn₀ a c
  have hx : x ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball]
    have hh : dist x 0 ^ 2 = d ^ 2 + (3 * t) ^ 2 := by
      have hb' : ‖b‖ = 3 * t := hb
      rw [← hb', product_two_dist hn₀, ha]
    by_contra! hxr
    nlinarith [mul_nonneg (sub_nonneg.mpr hxr)
      (add_nonneg (dist_nonneg (x := x) (y := 0)) hr.le), sq_pos_of_ne_zero ht.ne']
  have hy : y ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball]
    have hh : dist y 0 ^ 2 = d ^ 2 + (3 * t) ^ 2 := by
      have hc'' : ‖c‖ = 3 * t := hc'
      rw [← hc'', product_two_dist hn₀, ha]
    by_contra! hyr
    nlinarith [mul_nonneg (sub_nonneg.mpr hyr)
      (add_nonneg (dist_nonneg (x := y) (y := 0)) hr.le), sq_pos_of_ne_zero ht.ne']
  have hx' : ULift.up x ∈ Metric.ball (ULift.up 0) r := hx
  have hy' : ULift.up y ∈ Metric.ball (ULift.up 0) r := hy
  obtain ⟨m', hm', hxm', hmy'⟩ := convex_midpoint hc hx' hy'
  let m := m'.down
  have hm : m ∈ Metric.ball 0 r := hm'
  have hxm : dist x m = dist x y / 2 := hxm'
  have hmy : dist m y = dist x y / 2 := hmy'
  have hm₀ := (product_mid_coordinate hxm hmy 0).1
  rw [hx₀, hy₀, dist_self, zero_div, dist_eq_zero] at hm₀
  obtain ⟨hm₁, hm₂⟩ := product_mid_coordinate hxm hmy n
  rw [hxₙ, hyₙ] at hm₁ hm₂
  have he : dist b c = 2 * t := hbc
  rw [he, show 2 * t / 2 = t by ring] at hm₁ hm₂
  have hmn := circle_bad_mid ht hp (m n) hm₁ hm₂
  have hbound := product_two_bound hn₀ m
  rw [← hm₀, ha, hmn] at hbound
  have hf : r ^ 2 ≤ dist m 0 ^ 2 := by linarith
  have hmr := Metric.mem_ball.mp hm
  have hsq := pow_lt_pow_left₀ hmr dist_nonneg (by decide : (2 : ℕ) ≠ 0)
  exact (not_lt_of_ge hf) hsq
