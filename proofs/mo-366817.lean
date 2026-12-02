import OMAStatements.S_mo_366817

open Finset Filter OMA.S_mo_366817
open scoped Topology NNReal

noncomputable section

private def minRatio {n m : ℕ} [NeZero m] (V : Fin n → Vec m) (p : Vec m)
    (i : Fin n) : ℝ :=
  univ.inf' univ_nonempty fun j => p j / V i j

private lemma minRatio_le {n m : ℕ} [NeZero m] (V : Fin n → Vec m) (p : Vec m)
    (i : Fin n) (j : Fin m) : minRatio V p i ≤ p j / V i j :=
  inf'_le _ (mem_univ j)

private lemma minRatio_attained {n m : ℕ} [NeZero m] (V : Fin n → Vec m)
    (p : Vec m) (i : Fin n) : ∃ j, minRatio V p i = p j / V i j := by
  obtain ⟨j, -, hj⟩ := exists_mem_eq_inf' univ_nonempty (fun j => p j / V i j)
  exact ⟨j, hj⟩

private lemma minRatio_pos {n m : ℕ} [NeZero m] {V : Fin n → Vec m}
    (hV : ∀ i j, 0 < V i j) {p : Vec m} (hp : Pos p) (i : Fin n) :
    0 < minRatio V p i := by
  obtain ⟨j, hj⟩ := minRatio_attained V p i
  rw [hj]
  exact div_pos (hp j) (hV i j)

private lemma minRatio_scale {n m : ℕ} [NeZero m] (V : Fin n → Vec m)
    (p : Vec m) {a : ℝ} (ha : 0 ≤ a) (i : Fin n) :
    minRatio V (fun j => a * p j) i = a * minRatio V p i := by
  obtain ⟨j, hj⟩ := minRatio_attained V p i
  apply le_antisymm
  · simpa only [hj, mul_div_assoc] using minRatio_le V (fun k => a * p k) i j
  · apply le_inf'
    intro k _
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (minRatio_le V p i k) ha

private def weightedLog {n m : ℕ} [NeZero m] (V : Fin n → Vec m) (b : Vec n)
    (p : Vec m) : ℝ :=
  ∑ i, b i * Real.log (minRatio V p i)

private lemma objective_scale {n m : ℕ} [NeZero m] {V : Fin n → Vec m}
    (hV : ∀ i j, 0 < V i j) {b : Vec n} (hb : ∑ i, b i = 1)
    {p : Vec m} (hp : Pos p) (hs : ∑ j, p j = 1) {a : ℝ} (ha : 0 < a) :
    objective V b (fun j => a * p j) = a - Real.log a - weightedLog V b p := by
  change (∑ j, a * p j) - weightedLog V b (fun j => a * p j) = _
  rw [← mul_sum, hs, mul_one]
  unfold weightedLog
  simp_rw [minRatio_scale V p ha.le, Real.log_mul ha.ne' (minRatio_pos hV hp _).ne',
    mul_add, sum_add_distrib, ← sum_mul, hb, one_mul]
  ring

private lemma normalize_price {m : ℕ} [NeZero m] {p : Vec m} (hp : Pos p) :
    ∃ (a : ℝ) (q : Vec m), 0 < a ∧ Pos q ∧ (∑ j, q j = 1) ∧ p = (fun j => a * q j) := by
  let a := ∑ j, p j
  have ha : 0 < a := sum_pos (fun j _ => hp j) univ_nonempty
  refine ⟨a, fun j => a⁻¹ * p j, ha, fun j => mul_pos (inv_pos.mpr ha) (hp j), ?_, ?_⟩
  · rw [← mul_sum]
    exact inv_mul_cancel₀ ha.ne'
  · funext j
    rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

private lemma opt_sum {n m : ℕ} [NeZero m] {V : Fin n → Vec m} (hV : ∀ i j, 0 < V i j)
    {b : Vec n} (hb : ∑ i, b i = 1) {p : Vec m} (hp : Opt V b p) :
    ∑ j, p j = 1 := by
  obtain ⟨a, q, ha, hq, hqs, hpq⟩ := normalize_price hp.1
  have h := hp.2 q hq
  rw [hpq, objective_scale hV hb hq hqs ha] at h
  change a - Real.log a - weightedLog V b q ≤ (∑ j, q j) - weightedLog V b q at h
  rw [hqs] at h
  have ha1 : a = 1 := by
    by_contra hne
    have hex := Real.add_one_lt_exp (Real.log_ne_zero_of_pos_of_ne_one ha hne)
    rw [Real.exp_log ha] at hex
    linarith
  simpa [hpq, ha1] using hqs

/-- The product extends continuously to the closed simplex and vanishes on its boundary. -/
private lemma opt_exists {n m : ℕ} [NeZero n] [NeZero m] {V : Fin n → Vec m}
    (hV : ∀ i j, 0 < V i j) {b : Vec n} (hb : Pos b) (hbs : ∑ i, b i = 1) :
    ∃ p, Opt V b p := by
  let P (p : Vec m) := ∏ i, minRatio V p i ^ b i
  have hP : Continuous P := by
    unfold P
    apply continuous_finsetProd
    intro i _
    exact (Real.continuous_rpow_const (hb i).le).comp
      (Continuous.finset_inf'_apply univ_nonempty fun j _ =>
        (show Continuous (fun p : Vec m => p j) from continuous_apply j).div_const (V i j))
  let q : Vec m := fun _ => (m : ℝ)⁻¹
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hq : Pos q := fun _ => inv_pos.mpr hm
  have hqs : q ∈ stdSimplex ℝ (Fin m) := by
    refine ⟨fun j => (hq j).le, ?_⟩
    simp [q, hm.ne']
  obtain ⟨p, hp, hmax⟩ :=
    (isCompact_stdSimplex ℝ (Fin m)).exists_isMaxOn ⟨q, hqs⟩ hP.continuousOn
  have hPpos : ∀ {y : Vec m}, Pos y → 0 < P y :=
    fun hy => prod_pos fun i _ => Real.rpow_pos_of_pos (minRatio_pos hV hy i) _
  have hp0 : Pos p := by
    intro j
    by_contra! h
    have hj : p j = 0 := le_antisymm h (hp.1 j)
    let i : Fin n := 0
    have hr : minRatio V p i = 0 := by
      obtain ⟨k, hk⟩ := minRatio_attained V p i
      have hh := minRatio_le V p i j
      rw [hj, zero_div] at hh
      exact le_antisymm hh (hk ▸ div_nonneg (hp.1 k) (hV i k).le)
    have hzero : P p = 0 :=
      prod_eq_zero (mem_univ i) (by rw [hr, Real.zero_rpow (hb i).ne'])
    have hpos := (hPpos hq).trans_le (hmax hqs)
    linarith
  have hlog {y : Vec m} (hy : Pos y) : Real.log (P y) = weightedLog V b y := by
    change Real.log (∏ i, minRatio V y i ^ b i) = _
    rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (minRatio_pos hV hy i) _).ne')]
    exact sum_congr rfl fun i _ => Real.log_rpow (minRatio_pos hV hy i) (b i)
  refine ⟨p, hp0, fun y hy => ?_⟩
  obtain ⟨a, z, ha, hz, hzs, rfl⟩ := normalize_price hy
  have hle := Real.log_le_log (hPpos hz) (hmax (show z ∈ stdSimplex ℝ (Fin m) from
    ⟨fun j => (hz j).le, hzs⟩))
  rw [hlog hz, hlog hp0] at hle
  have ha' := Real.log_le_sub_one_of_pos ha
  rw [objective_scale hV hbs hz hzs ha]
  change (∑ j, p j) - weightedLog V b p ≤ _
  rw [hp.2]
  linarith

private noncomputable def activeBuyers {n m : ℕ} [NeZero m] (V : Fin n → Vec m)
    (p : Vec m) (S : Finset (Fin m)) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => ∃ j ∈ S, minRatio V p i = p j / V i j

private lemma mem_activeBuyers {n m : ℕ} [NeZero m] {V : Fin n → Vec m} {p : Vec m}
    {S : Finset (Fin m)} {i : Fin n} :
    i ∈ activeBuyers V p S ↔ ∃ j ∈ S, minRatio V p i = p j / V i j := by
  classical
  simp [activeBuyers]

/-- Reducing the prices on a set of goods bounds their total price by the budgets of the
buyers who attain their minimum price-to-value ratio on that set. -/
private lemma price_sum_le_budgets {n m : ℕ} [NeZero m] {V : Fin n → Vec m}
    (hV : ∀ i j, 0 < V i j) {b : Vec n} {p : Vec m} (hp : Opt V b p)
    (S : Finset (Fin m)) : ∑ j ∈ S, p j ≤ ∑ i ∈ activeBuyers V p S, b i := by
  classical
  let A := activeBuyers V p S
  let scaled (t : ℝ) : Vec m := fun j => if j ∈ S then t * p j else p j
  have he : ∀ᶠ t : ℝ in 𝓝[Set.Iic (1 : ℝ)] (1 : ℝ),
      ∀ i j, i ∉ A → j ∈ S → minRatio V p i ≤ t * (p j / V i j) := by
    simp only [Filter.eventually_all]
    intro i j hi hj
    have hlt : minRatio V p i < p j / V i j :=
      lt_of_le_of_ne (minRatio_le V p i j) fun hjmin =>
        hi (mem_activeBuyers.mpr ⟨j, hj, hjmin⟩)
    have ht : ∀ᶠ t : ℝ in 𝓝 (1 : ℝ), minRatio V p i < t * (p j / V i j) :=
      continuousAt_const.eventually_lt (continuousAt_id.mul continuousAt_const)
        (by simpa using hlt)
    exact (ht.filter_mono nhdsWithin_le_nhds).mono fun _ ht => ht.le
  have hpos : ∀ᶠ t : ℝ in 𝓝[Set.Iic (1 : ℝ)] (1 : ℝ), 0 < t :=
    (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hle : ∀ᶠ t : ℝ in 𝓝[Set.Iic (1 : ℝ)] (1 : ℝ), t ≤ 1 := self_mem_nhdsWithin
  let g (t : ℝ) := (t - 1) * (∑ j ∈ S, p j) - Real.log t * (∑ i ∈ A, b i)
  have hg : IsLocalMinOn g (Set.Iic 1) 1 := by
    have hg1 : g 1 = 0 := by simp [g]
    change ∀ᶠ t : ℝ in 𝓝[Set.Iic (1 : ℝ)] (1 : ℝ), g 1 ≤ g t
    rw [hg1]
    filter_upwards [he, hpos, hle] with t ht ht0 ht1
    have hmin (i : Fin n) : minRatio V (scaled t) i =
        if i ∈ A then t * minRatio V p i else minRatio V p i := by
      by_cases hi : i ∈ A
      · rw [if_pos hi]
        obtain ⟨j, hj, hjmin⟩ := mem_activeBuyers.mp hi
        apply le_antisymm
        · simpa only [scaled, if_pos hj, mul_div_assoc, hjmin] using
            minRatio_le V (scaled t) i j
        · apply le_inf'
          intro k _
          by_cases hk : k ∈ S
          · simp only [scaled, if_pos hk, mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (minRatio_le V p i k) ht0.le
          · simp only [scaled, if_neg hk]
            calc
              t * minRatio V p i ≤ 1 * minRatio V p i :=
                mul_le_mul_of_nonneg_right ht1 (minRatio_pos hV hp.1 i).le
              _ ≤ p k / V i k := by simpa using minRatio_le V p i k
      · rw [if_neg hi]
        obtain ⟨j, hjmin⟩ := minRatio_attained V p i
        have hj : j ∉ S := fun hj => hi (mem_activeBuyers.mpr ⟨j, hj, hjmin⟩)
        apply le_antisymm
        · simpa only [scaled, if_neg hj, hjmin] using minRatio_le V (scaled t) i j
        · apply le_inf'
          intro k _
          by_cases hk : k ∈ S
          · simpa only [scaled, if_pos hk, mul_div_assoc] using ht i k hi hk
          · simpa only [scaled, if_neg hk] using minRatio_le V p i k
    have hs : Pos (scaled t) := by
      intro j
      by_cases hj : j ∈ S
      · simpa only [scaled, if_pos hj] using mul_pos ht0 (hp.1 j)
      · simpa only [scaled, if_neg hj] using hp.1 j
    have hsum : (∑ j, scaled t j) - ∑ j, p j = (t - 1) * ∑ j ∈ S, p j := by
      rw [← sum_sub_distrib, mul_sum]
      calc
        _ = ∑ j ∈ S, (scaled t j - p j) :=
          (sum_subset (subset_univ S) fun j _ hj => by simp [scaled, hj]).symm
        _ = _ := sum_congr rfl fun j hj => by simp [scaled, hj, sub_mul]
    have hlogs : weightedLog V b (scaled t) - weightedLog V b p =
        Real.log t * ∑ i ∈ A, b i := by
      unfold weightedLog
      rw [← sum_sub_distrib, mul_sum]
      calc
        _ = ∑ i ∈ A, (b i * Real.log (minRatio V (scaled t) i) -
            b i * Real.log (minRatio V p i)) :=
          (sum_subset (subset_univ A) fun i _ hi => by rw [hmin i, if_neg hi, sub_self]).symm
        _ = _ := sum_congr rfl fun i hi => by
          rw [hmin i, if_pos hi, Real.log_mul ht0.ne' (minRatio_pos hV hp.1 i).ne']
          ring
    have hopt := hp.2 (scaled t) hs
    change (∑ j, p j) - weightedLog V b p ≤
      (∑ j, scaled t j) - weightedLog V b (scaled t) at hopt
    dsimp [g]
    linarith
  have hderiv : HasDerivAt g ((∑ j ∈ S, p j) - ∑ i ∈ A, b i) 1 := by
    simpa [g, Pi.sub_def] using (((hasDerivAt_id (1 : ℝ)).sub_const 1).mul_const (∑ j ∈ S, p j)).sub
      ((Real.hasDerivAt_log one_ne_zero).mul_const (∑ i ∈ A, b i))
  have hcone : (-1 : ℝ) ∈ posTangentConeAt (Set.Iic 1) 1 := by
    have hsegment : segment ℝ (1 : ℝ) 0 ⊆ Set.Iic 1 := by
      rw [segment_symm, segment_eq_Icc zero_le_one]
      exact Set.Icc_subset_Iic_self
    simpa using sub_mem_posTangentConeAt_of_segment_subset hsegment
  have h := hg.hasFDerivWithinAt_nonneg hderiv.hasFDerivAt.hasFDerivWithinAt hcone
  simpa [A, sub_nonneg] using h

private lemma dist₁_eq_twice_positive_part {n : ℕ} {x y : Vec n}
    (hxy : ∑ i, x i = ∑ i, y i) :
    dist₁ x y = 2 * ∑ i, max (x i - y i) 0 := by
  have hsum : ∑ i, (x i - y i) = 0 := by rw [sum_sub_distrib, hxy, sub_self]
  calc
    dist₁ x y = ∑ i, (2 * max (x i - y i) 0 - (x i - y i)) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : 0 ≤ x i - y i
      · rw [abs_of_nonneg hi, max_eq_left hi]
        ring
      · have hi' := le_of_lt (lt_of_not_ge hi)
        rw [abs_of_nonpos hi', max_eq_right hi']
        ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, hsum, sub_zero]

/-- A buyer with a minimizing good among the price decreases cannot have a minimizing
good outside that set at the new prices. -/
private lemma opt_dist_le {n m : ℕ} [NeZero m] {V : Fin n → Vec m}
    (hV : ∀ i j, 0 < V i j) {b c : Vec n} (hb : ∑ i, b i = 1) (hc : ∑ i, c i = 1)
    (hc0 : ∀ i, 0 ≤ c i) {p r : Vec m} (hp : Opt V b p) (hr : Opt V c r) :
    dist₁ p r ≤ dist₁ b c := by
  classical
  let S := univ.filter (fun j => r j < p j)
  let A := activeBuyers V p S
  let B := activeBuyers V r Sᶜ
  have hdis : B ⊆ Aᶜ := by
    intro i hi
    rw [mem_compl]
    intro hiA
    obtain ⟨j, hj, hjmin⟩ := mem_activeBuyers.mp hiA
    obtain ⟨k, hk, hkmin⟩ := mem_activeBuyers.mp hi
    have hj' : r j < p j := (mem_filter.mp hj).2
    have hk' : p k ≤ r k := by
      have hh : k ∉ S := mem_compl.mp hk
      simpa [S, not_lt] using hh
    have hlt : r j / V i j < minRatio V r i := calc
      r j / V i j < p j / V i j := div_lt_div_of_pos_right hj' (hV i j)
      _ = minRatio V p i := hjmin.symm
      _ ≤ p k / V i k := minRatio_le V p i k
      _ ≤ r k / V i k := div_le_div_of_nonneg_right hk' (hV i k).le
      _ = minRatio V r i := hkmin.symm
    exact (not_lt_of_ge (minRatio_le V r i j)) hlt
  have hpS : ∑ j ∈ S, p j ≤ ∑ i ∈ A, b i := price_sum_le_budgets hV hp S
  have hrSc : ∑ j ∈ Sᶜ, r j ≤ ∑ i ∈ B, c i := price_sum_le_budgets hV hr Sᶜ
  have hBc : ∑ i ∈ B, c i ≤ ∑ i ∈ Aᶜ, c i :=
    sum_le_sum_of_subset_of_nonneg hdis fun i _ _ => hc0 i
  have hp1 := opt_sum hV hb hp
  have hr1 := opt_sum hV hc hr
  have hrS : ∑ i ∈ A, c i ≤ ∑ j ∈ S, r j := by
    have h₁ := sum_add_sum_compl S r
    have h₂ := sum_add_sum_compl A c
    rw [hr1] at h₁
    rw [hc] at h₂
    linarith
  have hsub : ∑ j ∈ S, (p j - r j) ≤ ∑ i ∈ A, (b i - c i) := by
    simp only [sum_sub_distrib]
    exact sub_le_sub hpS hrS
  have heq : ∑ j ∈ S, (p j - r j) = ∑ j, max (p j - r j) 0 := by
    simp only [S, sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : r j < p j
    · simp [hj, max_eq_left (sub_nonneg.mpr hj.le)]
    · simp [hj, max_eq_right (sub_nonpos.mpr (le_of_not_gt hj))]
  rw [dist₁_eq_twice_positive_part (hp1.trans hr1.symm),
    dist₁_eq_twice_positive_part (hb.trans hc.symm), ← heq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact hsub.trans ((sum_le_sum fun i _ => le_max_left (b i - c i) 0).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ => le_max_right (b i - c i) 0))

private lemma lp_dist_eq {m : ℕ} (p r : PiLp 1 (fun _ : Fin m => ℝ)) :
    dist p r = dist₁ p.ofLp r.ofLp := by
  rw [PiLp.dist_eq_sum (by simp)]
  simp [Real.dist_eq, dist₁]

private lemma opt_unique {n m : ℕ} [NeZero m] {V : Fin n → Vec m}
    (hV : ∀ i j, 0 < V i j) {b : Vec n} (hb : ∑ i, b i = 1)
    (hb0 : ∀ i, 0 ≤ b i) {p r : Vec m} (hp : Opt V b p) (hr : Opt V b r) : p = r := by
  have h := opt_dist_le hV hb hb hb0 hp hr
  have hd : dist (WithLp.toLp 1 p) (WithLp.toLp 1 r) ≤ 0 := by
    rw [lp_dist_eq]
    simpa [dist₁] using h
  exact congrArg WithLp.ofLp (dist_le_zero.mp hd)

private lemma spend_sum {n m : ℕ} {E : Fin n → Vec m} (hE : ∀ j, ∑ i, E i j = 1)
    {q : Vec m} (hq : Simplex q) : ∑ i, spend E q i = 1 := by
  unfold spend
  rw [sum_comm]
  simp_rw [← sum_mul, hE, one_mul, hq.2]

private lemma spend_pos {n m : ℕ} {E : Fin n → Vec m} (hE : ∀ i j, 0 < E i j)
    {q : Vec m} (hq : Simplex q) : Pos (spend E q) := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < q j := by
    by_contra! h
    have hzero := sum_nonpos (s := (univ : Finset (Fin m))) (fun j _ => h j)
    rw [hq.2] at hzero
    norm_num at hzero
  intro i
  exact (mul_pos (hE i j) hj).trans_le
    (single_le_sum (f := fun k => E i k * q k)
      (fun k _ => mul_nonneg (hE i k).le (hq.1 k)) (mem_univ j))

/-- Subtracting a row constant leaves budget differences unchanged on the simplex. -/
private lemma spend_dist_le {n m : ℕ} {E : Fin n → Vec m} (hE : ∀ j, ∑ i, E i j = 1)
    {h : Vec n} (hh : ∀ i j, h i ≤ E i j) {q s : Vec m} (hq : Simplex q) (hs : Simplex s) :
    dist₁ (spend E q) (spend E s) ≤ (1 - ∑ i, h i) * dist₁ q s := by
  have hsub (i : Fin n) : spend E q i - spend E s i =
      ∑ j, (E i j - h i) * (q j - s j) := by
    have he : spend E q i - spend E s i = ∑ j, E i j * (q j - s j) := by
      simp only [spend, mul_sub, sum_sub_distrib]
    rw [he]
    simp_rw [sub_mul]
    rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, hq.2, hs.2, sub_self, mul_zero, sub_zero]
  have hcol (j : Fin m) : ∑ i, (E i j - h i) = 1 - ∑ i, h i := by
    rw [sum_sub_distrib, hE j]
  calc
    dist₁ (spend E q) (spend E s) = ∑ i, |∑ j, (E i j - h i) * (q j - s j)| := by
      simp only [dist₁, hsub]
    _ ≤ ∑ i, ∑ j, (E i j - h i) * |q j - s j| := by
      apply sum_le_sum
      intro i _
      simpa only [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hh i _))] using
        (abs_sum_le_sum_abs (fun j => (E i j - h i) * (q j - s j)) univ)
    _ = (1 - ∑ i, h i) * dist₁ q s := by
      rw [sum_comm]
      simp_rw [← sum_mul, hcol]
      rw [← mul_sum, dist₁]

private lemma positive_case : PositiveCase := by
  intro n m _ _ V E hV hE hsum
  classical
  have hex (q : State m) := opt_exists hV (spend_pos hE q.property) (spend_sum hsum q.property)
  let F (q : State m) : State m :=
    ⟨WithLp.toLp 1 (hex q).choose, fun j => ((hex q).choose_spec.1 j).le,
      opt_sum hV (spend_sum hsum q.property) (hex q).choose_spec⟩
  have hF (q : State m) : Opt V (spend E (point q)) (point (F q)) := (hex q).choose_spec
  have hcontract (h : Vec n) (_ : ∀ i, 0 ≤ h i) (hh : ∀ i j, h i ≤ E i j)
      (q s : State m) :
      dist₁ (point (F q)) (point (F s)) ≤ (1 - ∑ i, h i) * dist₁ (point q) (point s) :=
    (opt_dist_le hV (spend_sum hsum q.property) (spend_sum hsum s.property)
      (fun i => (spend_pos hE s.property i).le) (hF q) (hF s)).trans
      (spend_dist_le hsum hh q.property s.property)
  refine ⟨F, ?_, hcontract, ?_⟩
  · intro q y
    constructor
    · exact fun hy => opt_unique hV (spend_sum hsum q.property)
        (fun i => (spend_pos hE q.property i).le) hy (hF q)
    · rintro rfl
      exact hF q
  · have hclosed : IsClosed {x : PiLp 1 (fun _ : Fin m => ℝ) | Simplex x.ofLp} :=
      (isClosed_stdSimplex ℝ (Fin m)).preimage (PiLp.continuous_ofLp 1 _)
    let _ : CompleteSpace (State m) := completeSpace_coe_iff_isComplete.mpr hclosed.isComplete
    let _ : Nonempty (State m) := ⟨⟨WithLp.toLp 1 (Pi.single (0 : Fin m) 1),
      single_mem_stdSimplex ℝ (0 : Fin m)⟩⟩
    let h : Vec n := fun i => univ.inf' univ_nonempty (E i)
    have hpos (i : Fin n) : 0 < h i := by
      obtain ⟨j, -, hj⟩ := exists_mem_eq_inf' univ_nonempty (E i)
      change 0 < univ.inf' univ_nonempty (E i)
      rw [hj]
      exact hE i j
    have hlower (i : Fin n) (j : Fin m) : h i ≤ E i j := inf'_le _ (mem_univ j)
    have hupper : ∑ i, h i ≤ 1 :=
      (sum_le_sum fun i _ => hlower i (0 : Fin m)).trans_eq (hsum 0)
    have hdpos : 0 < ∑ i, h i := sum_pos (fun i _ => hpos i) univ_nonempty
    let C : ℝ≥0 := ⟨1 - ∑ i, h i, sub_nonneg.mpr hupper⟩
    have hCF : ContractingWith C F := by
      refine ⟨?_, LipschitzWith.of_dist_le_mul fun q s => ?_⟩
      · change (C : ℝ) < 1
        change 1 - ∑ i, h i < 1
        linarith
      · change dist (F q).val (F s).val ≤ (C : ℝ) * dist q.val s.val
        rw [lp_dist_eq, lp_dist_eq]
        exact hcontract h (fun i => (hpos i).le) hlower q s
    exact ⟨ContractingWith.fixedPoint F hCF, hCF.fixedPoint_isFixedPt,
      fun _ ht => hCF.fixedPoint_unique ht, hCF.tendsto_iterate_fixedPoint⟩

/-- When each buyer's own good minimizes its price-to-value ratio, spending that
buyer's budget on that good certifies optimality at the price equal to the budget. -/
private lemma opt_of_diagonal_min {m : ℕ} [NeZero m] {V : Fin m → Vec m}
    (hV : ∀ i j, 0 < V i j) {p : Vec m} (hp : Pos p)
    (hdiag : ∀ i j, p i / V i i ≤ p j / V i j) : Opt V p p := by
  refine ⟨hp, fun y hy => ?_⟩
  have hterm (i : Fin m) :
      p i * Real.log (minRatio V y i) - p i * Real.log (minRatio V p i) ≤ y i - p i := by
    have hmin : minRatio V p i = p i / V i i :=
      le_antisymm (minRatio_le V p i i) (le_inf' _ _ fun j _ => hdiag i j)
    have hlog := Real.log_le_log (minRatio_pos hV hy i) (minRatio_le V y i i)
    have ht := Real.log_le_sub_one_of_pos (div_pos (hy i) (hp i))
    have hdiff : Real.log (y i / V i i) - Real.log (p i / V i i) =
        Real.log (y i / p i) := by
      rw [Real.log_div (hy i).ne' (hV i i).ne', Real.log_div (hp i).ne' (hV i i).ne',
        Real.log_div (hy i).ne' (hp i).ne']
      ring
    have hbound : Real.log (minRatio V y i) - Real.log (minRatio V p i) ≤ y i / p i - 1 := by
      rw [hmin]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbound (hp i).le
    have hcancel : p i * (y i / p i) = y i := by
      rw [mul_comm, div_mul_cancel₀ _ (hp i).ne']
    linarith [hmul]
  have hsum := sum_le_sum (fun i (_ : i ∈ univ) => hterm i)
  simp only [sum_sub_distrib] at hsum
  change (∑ j, p j) - weightedLog V p p ≤ (∑ j, y j) - weightedLog V p y
  unfold weightedLog
  linarith

private lemma three_good_update {p q : Vec 3} (h : spend end3 q = p) (hp : Pos p)
    (hs : ∑ j, p j = 1) (hdiag : ∀ i j, p i / val3 i i ≤ p j / val3 i j) :
    ∀ y, Opt val3 (spend end3 q) y ↔ y = p := by
  have hV (i j : Fin 3) : 0 < val3 i j := by
    by_cases hij : i = j <;> norm_num [val3, hij]
  have hopt := opt_of_diagonal_min hV hp hdiag
  rw [h]
  intro y
  exact ⟨fun hy => opt_unique hV hs (fun j => (hp j).le) hy hopt,
    fun hy => hy.symm ▸ hopt⟩

theorem OMA.solution : type_of% @OMA.S_mo_366817.main := by
  refine ⟨positive_case, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h (0 : Fin 3)
    norm_num [unif, other] at h0
  · apply three_good_update
    · funext i
      fin_cases i <;> norm_num [spend, end3, unif, other, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro i
      fin_cases i <;> norm_num [other]
    · norm_num [other, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [other, val3]
  · apply three_good_update
    · funext i
      fin_cases i <;> norm_num [spend, end3, unif, other, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro i
      norm_num [unif]
    · norm_num [unif, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [unif, val3]
