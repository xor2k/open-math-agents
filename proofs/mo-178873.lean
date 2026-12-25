import OMAStatements.S_mo_178873

open OMA.S_mo_178873
open scoped ENNReal NNReal Topology

theorem two0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
theorem two_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num

theorem w_add (a b : ℝ) : w (a + b) = w a * w b := ENNReal.rpow_add a b two0 two_top
theorem w_rpow (a b : ℝ) : w a ^ b = w (a * b) := (ENNReal.rpow_mul 2 a b).symm
theorem w_zero : w 0 = 1 := ENNReal.rpow_zero
theorem w_ne_top (a : ℝ) : w a ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero two0 two_top
theorem w_cancel (a : ℝ) : w (-a) * w a = 1 := by rw [← w_add, neg_add_cancel, w_zero]

noncomputable def geo (c : ℝ) : ℝ≥0∞ := ∑' k : ℕ, w (-(k * c))

theorem geo_ne_top (c : ℝ) (hc : 0 < c) : geo c ≠ ⊤ := by
  have e : geo c = ∑' k : ℕ, (w (-c)) ^ k := by
    refine tsum_congr fun k => ?_
    rw [← ENNReal.rpow_natCast, w_rpow]
    congr 1
    ring
  rw [e, ENNReal.tsum_geometric]
  have : w (-c) < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt this).ne'

theorem head_geo (c : ℝ) (m : ℕ) : ∑ n ∈ Finset.range m, w (n * c) ≤ w (m * c) * geo c := by
  rw [← Finset.sum_range_reflect (fun n : ℕ => w (n * c)) m]
  have : ∀ j ∈ Finset.range m, w (((m - 1 - j : ℕ) : ℝ) * c) ≤ w (m * c) * w (-(j * c)) * w (-c) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have e : (((m - 1 - j : ℕ)) : ℝ) = (m : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      norm_num
    rw [← w_add, ← w_add, e]
    apply le_of_eq
    congr 1
    ring
  rcases le_or_gt 0 c with h | h
  · refine (Finset.sum_le_sum this).trans ?_
    have le1 : w (-c) ≤ 1 := by
      rw [← w_zero]
      exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc ∑ j ∈ Finset.range m, w (m * c) * w (-(j * c)) * w (-c)
        ≤ ∑ j ∈ Finset.range m, w (m * c) * w (-(j * c)) :=
          Finset.sum_le_sum fun j _ => mul_le_of_le_one_right' le1
      _ = w (m * c) * ∑ j ∈ Finset.range m, w (-(j * c)) := (Finset.mul_sum _ _ _).symm
      _ ≤ w (m * c) * geo c := by
          gcongr
          exact ENNReal.sum_le_tsum _
  · have : geo c = ⊤ := by
      have h1 : ∀ k : ℕ, (1 : ℝ≥0∞) ≤ w (-(k * c)) := by
        intro k
        rw [← w_zero]
        refine ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      have := ENNReal.tsum_le_tsum h1
      rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at this
      exact top_le_iff.1 this
    rw [this, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.rpow_pos (by norm_num) two_top).ne'

theorem swap_bound (c : ℝ) (hc : 0 ≤ c) (u : ℕ → ℝ≥0∞) :
    (∑' m : ℕ, w (-(m * c)) * ∑ n ∈ Finset.range m, u n) ≤
      geo c * ∑' n : ℕ, u n * w (-(n * c)) := by
  have e : (∑' m : ℕ, w (-(m * c)) * ∑ n ∈ Finset.range m, u n) =
      ∑' n : ℕ, ∑' m : ℕ, if n < m then w (-(m * c)) * u n else 0 := by
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun m => ?_
    rw [tsum_eq_sum (s := Finset.range m), Finset.mul_sum]
    · exact Finset.sum_congr rfl fun n hn => (if_pos (Finset.mem_range.1 hn)).symm
    · exact fun n hn => if_neg fun h => hn (Finset.mem_range.2 h)
  rw [e, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have tail : (∑' m : ℕ, if n < m then w (-(m * c)) * u n else 0) =
      ∑' k : ℕ, w (-(((k + (n + 1) : ℕ) : ℝ) * c)) * u n := by
    rw [← Summable.sum_add_tsum_nat_add' (k := n + 1) ENNReal.summable]
    have z : ∑ i ∈ Finset.range (n + 1), (if n < i then w (-(i * c)) * u n else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.1 hi; omega)
    rw [z, zero_add]
    exact tsum_congr fun k => if_pos (by omega)
  rw [tail]
  have : ∀ k : ℕ, w (-(((k + (n + 1) : ℕ) : ℝ) * c)) * u n =
      w (-(k * c)) * (w (-c) * (u n * w (-(n * c)))) := by
    intro k
    have : w (-(((k + (n + 1) : ℕ) : ℝ) * c)) = w (-(k * c)) * (w (-c) * w (-(n * c))) := by
      rw [← w_add, ← w_add]
      congr 1
      push_cast
      ring
    rw [this]
    ring
  rw [tsum_congr this, ENNReal.tsum_mul_right]
  change geo c * (w (-c) * (u n * w (-(n * c)))) ≤ geo c * (u n * w (-(n * c)))
  refine mul_le_mul_right ?_ _
  have le1 : w (-c) ≤ 1 := by
    rw [← w_zero]
    exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact mul_le_of_le_one_left' le1

theorem rpow_add_le_two (a b : ℝ≥0∞) (p : ℝ) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ w p * (a ^ p + b ^ p) := by
  have h : a + b ≤ 2 * max a b := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  refine (ENNReal.rpow_le_rpow h hp).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
  refine mul_le_mul_right ?_ (w p)
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_add_self
  · rw [max_eq_left h]; exact le_self_add

theorem sum_rpow_le (a : ℕ → ℝ≥0∞) (p : ℝ) (h0 : 0 < p) (h1 : p ≤ 1) (m : ℕ) :
    (∑ n ∈ Finset.range m, a n) ^ p ≤ ∑ n ∈ Finset.range m, a n ^ p := by
  induction m with
  | zero => simp [ENNReal.zero_rpow_of_pos h0]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (ENNReal.rpow_add_le_add_rpow _ _ h0.le h1).trans (add_le_add ih le_rfl)

theorem hardy (b q r : ℝ) (hb : 0 < b) (hq : 0 < q) (hr : 0 < r) :
    ∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ a : ℕ → ℝ≥0∞,
      (∑' m : ℕ, (w (-(m * b)) * (∑ n ∈ Finset.range m, a n ^ q) ^ (1 / q)) ^ r) ≤
        H * ∑' n : ℕ, (a n * w (-(n * b))) ^ r := by
  have expand : ∀ (a : ℕ → ℝ≥0∞) (m : ℕ),
      (w (-(m * b)) * (∑ n ∈ Finset.range m, a n ^ q) ^ (1 / q)) ^ r =
        w (-(m * (b * r))) * (∑ n ∈ Finset.range m, a n ^ q) ^ (r / q) := by
    intro a m
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, w_rpow, ← ENNReal.rpow_mul]
    congr 2
    · ring
    · ring
  have term : ∀ (a : ℕ → ℝ≥0∞) (n : ℕ),
      a n ^ r * w (-(n * (b * r))) = (a n * w (-(n * b))) ^ r := by
    intro a n
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, w_rpow]
    congr 2
    ring
  rcases le_or_gt r q with h | h
  · refine ⟨geo (b * r), geo_ne_top _ (mul_pos hb hr), fun a => ?_⟩
    rw [tsum_congr (expand a), ← tsum_congr (term a)]
    refine le_trans (ENNReal.tsum_le_tsum fun m => ?_)
      (swap_bound (b * r) (mul_pos hb hr).le (fun n => a n ^ r))
    refine mul_le_mul_right ?_ _
    refine (sum_rpow_le _ (r / q) (div_pos hr hq) ((div_le_one hq).2 h) m).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp
  · set ε : ℝ := b / 2 with hε
    have hε0 : 0 < ε := by positivity
    set t : ℝ := r / q with ht
    have ht1 : 1 < t := (one_lt_div hq).2 h
    have ht0 : 0 < t := by linarith
    set t' : ℝ := t / (t - 1) with ht'
    have ht'0 : 0 < t' := div_pos ht0 (by linarith)
    have hconj : t.HolderConjugate t' := Real.HolderConjugate.conjExponent ht1
    set c : ℝ := ε * q * t' with hc
    have hc0 : 0 < c := by positivity
    set G : ℝ≥0∞ := geo c ^ (t / t') with hG
    have Gtop : G ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (div_pos ht0 ht'0).le (geo_ne_top _ hc0)
    refine ⟨G * geo (ε * r), ENNReal.mul_ne_top Gtop (geo_ne_top _ (mul_pos hε0 hr)), fun a => ?_⟩
    have holder : ∀ m : ℕ, (∑ n ∈ Finset.range m, a n ^ q) ^ t ≤
        G * w (m * (ε * r)) * ∑ n ∈ Finset.range m, a n ^ r * w (-(n * (ε * r))) := by
      intro m
      have H := ENNReal.inner_le_Lp_mul_Lq (Finset.range m)
        (fun n => a n ^ q * w (-(n * (ε * q)))) (fun n => w (n * (ε * q))) hconj
      have l : ∑ n ∈ Finset.range m, (a n ^ q * w (-(n * (ε * q)))) * w (n * (ε * q))
          = ∑ n ∈ Finset.range m, a n ^ q := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_assoc, w_cancel, mul_one]
      have r1 : ∑ n ∈ Finset.range m, (a n ^ q * w (-(n * (ε * q)))) ^ t
          = ∑ n ∈ Finset.range m, a n ^ r * w (-(n * (ε * r))) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ ht0.le, w_rpow, ← ENNReal.rpow_mul]
        congr 2
        · rw [ht]; field_simp
        · rw [ht]; field_simp
      have r2 : ∑ n ∈ Finset.range m, (w (n * (ε * q))) ^ t' = ∑ n ∈ Finset.range m, w (n * c) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [w_rpow, hc]
        congr 1
        ring
      rw [l, r1, r2] at H
      refine (ENNReal.rpow_le_rpow H ht0.le).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ ht0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel ht0.ne', ENNReal.rpow_one, one_div_mul_eq_div, mul_comm]
      refine mul_le_mul_left ?_ _
      refine (ENNReal.rpow_le_rpow (head_geo c m) (div_pos ht0 ht'0).le).trans (le_of_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (div_pos ht0 ht'0).le, w_rpow, mul_comm, ← hG]
      congr 2
      rw [hc, ht]
      field_simp
    rw [tsum_congr (expand a), ← tsum_congr (term a)]
    have step : ∀ m : ℕ, w (-(m * (b * r))) * (∑ n ∈ Finset.range m, a n ^ q) ^ t ≤
        G * (w (-(m * (ε * r))) * ∑ n ∈ Finset.range m, a n ^ r * w (-(n * (ε * r)))) := by
      intro m
      refine (mul_le_mul_right (holder m) _).trans (le_of_eq ?_)
      have : w (-(m * (b * r))) * w (m * (ε * r)) = w (-(m * (ε * r))) := by
        rw [← w_add]
        congr 1
        rw [hε]; ring
      rw [← this]
      ring
    refine (ENNReal.tsum_le_tsum step).trans ?_
    rw [ENNReal.tsum_mul_left, mul_assoc]
    refine mul_le_mul_right ?_ G
    refine (swap_bound (ε * r) (mul_pos hε0 hr).le _).trans (le_of_eq ?_)
    congr 1
    refine tsum_congr fun n => ?_
    rw [mul_assoc, ← w_add]
    congr 2
    rw [hε]; ring

theorem OMA.solution : type_of% @OMA.S_mo_178873.main := by
  intro s q θ r hs hq hθ hθ1 hr
  have hq' : (0 : ℝ) ≤ 1 / q := by positivity
  set b : ℝ := (1 - θ) * s with hb
  have hb0 : 0 < b := mul_pos (by linarith) hs
  obtain ⟨H, Htop, hH⟩ := hardy b q r hb0 hq hr
  set G : ℝ≥0∞ := geo (s * q) with hG
  have Gtop : G ≠ ⊤ := geo_ne_top _ (mul_pos hs hq)
  set A : ℝ≥0∞ := w q ^ (1 / q) * w (1 / q) * (G ^ (1 / q) + 1) with hA
  have Atop : A ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq' (w_ne_top _)) (w_ne_top _))
    (ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg hq' Gtop, ENNReal.one_ne_top⟩)
  set B : ℝ≥0∞ := w (1 / q) * w 1 + 1 with hB
  have Btop : B ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (w_ne_top _) (w_ne_top _), ENNReal.one_ne_top⟩
  set D : ℝ≥0∞ := B ^ r * w r * (1 + H) with hD
  have Dtop : D ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr.le Btop) (w_ne_top _))
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, Htop⟩)
  refine ⟨(A + B + D).toNNReal, ?_⟩
  intro X _ V hV hne f
  have Ctop : A + B + D ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨Atop, Btop⟩, Dtop⟩
  have hC : (((A + B + D).toNNReal : ℝ≥0) : ℝ≥0∞) = A + B + D := ENNReal.coe_toNNReal Ctop
  rw [hC]
  have anti : ∀ (g : X) {n m : ℕ}, n ≤ m → E V m g ≤ E V n g := by
    intro g n m h
    exact biInf_mono fun v hv => hV h hv
  have tri : ∀ (g h : X) (n : ℕ), E V n g ≤ edist g h + E V n h := by
    intro g h n
    unfold E
    simp only [ENNReal.add_iInf]
    exact le_iInf₂ fun v hv => (iInf₂_le v hv).trans (edist_triangle g h v)
  have single : ∀ (g : X) (m : ℕ), w (m * s) * E V m g ≤ N V s q g := by
    intro g m
    have h := ENNReal.le_tsum (f := fun n : ℕ => (w (n * s) * E V n g) ^ q) m
    have h' := ENNReal.rpow_le_rpow h hq'
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one] at h'
  have lowE : ∀ m : ℕ, E V m f ≤ K V s q f m := by
    intro m
    refine le_iInf fun g => (tri f g m).trans (add_le_add le_rfl ?_)
    refine le_of_eq_of_le ?_ (mul_le_mul_right (single g m) (w (-(m * s))))
    rw [← mul_assoc, w_cancel, one_mul]
  have lowH : ∀ m : ℕ, w (-(m * s)) * head V s q f m ≤ A * K V s q f m := by
    intro m
    have key : ∀ g : X, w (-(m * s)) * head V s q f m ≤ A * (edist f g + w (-(m * s)) * N V s q g) := by
      intro g
      set d := edist f g with hd
      set S : ℝ≥0∞ := ∑' n : ℕ, (w (n * s) * E V n g) ^ q with hS
      have h1 : ∑ n ∈ Finset.range m, (w (n * s) * E V n f) ^ q ≤
          w q * (w (m * (s * q)) * G * d ^ q + S) := by
        have each : ∀ n ∈ Finset.range m, (w (n * s) * E V n f) ^ q ≤
            w q * (w (n * (s * q)) * d ^ q + (w (n * s) * E V n g) ^ q) := by
          intro n _
          have h : w (n * s) * E V n f ≤ w (n * s) * d + w (n * s) * E V n g := by
            rw [← mul_add]
            exact mul_le_mul_right (tri f g n) _
          refine (ENNReal.rpow_le_rpow h hq.le).trans ((rpow_add_le_two _ _ q hq.le).trans (le_of_eq ?_))
          rw [ENNReal.mul_rpow_of_nonneg _ d hq.le, w_rpow, mul_assoc]
        refine (Finset.sum_le_sum each).trans ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
        exact mul_le_mul_right (add_le_add (mul_le_mul_left (head_geo (s * q) m) _)
          (ENNReal.sum_le_tsum _)) _
      have h2 : head V s q f m ≤ w q ^ (1 / q) * (w (1 / q) *
          (w (m * s) * G ^ (1 / q) * d + N V s q g)) := by
        refine (ENNReal.rpow_le_rpow h1 hq').trans ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq']
        refine mul_le_mul_right ((rpow_add_le_two _ _ _ hq').trans (le_of_eq ?_)) _
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq', ENNReal.mul_rpow_of_nonneg _ _ hq', w_rpow,
          ← ENNReal.rpow_mul d, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
        have : (m : ℝ) * (s * q) * (1 / q) = m * s := by field_simp
        rw [this]
        rfl
      refine (mul_le_mul_right h2 _).trans ?_
      have e : w (-(m * s)) * (w q ^ (1 / q) * (w (1 / q) * (w (m * s) * G ^ (1 / q) * d + N V s q g)))
          = w q ^ (1 / q) * w (1 / q) *
            ((w (-(m * s)) * w (m * s)) * G ^ (1 / q) * d + w (-(m * s)) * N V s q g) := by ring
      rw [e, w_cancel, one_mul, hA, mul_assoc (w q ^ (1 / q) * w (1 / q))]
      refine mul_le_mul_right ?_ _
      rw [add_mul, one_mul, mul_add]
      exact add_le_add le_self_add le_add_self
    unfold K
    rw [ENNReal.mul_iInf_of_ne (a := A)]
    · exact le_iInf key
    · rw [hA]
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · exact (ENNReal.rpow_pos (ENNReal.rpow_pos (by norm_num) two_top) (w_ne_top _)).ne'
      · exact (ENNReal.rpow_pos (by norm_num) two_top).ne'
      · simp
    · exact Atop
  have upK : ∀ m : ℕ, K V s q f m ≤ B * (E V m f + w (-(m * s)) * head V s q f m) := by
    intro m
    set F : ℝ≥0∞ → ℝ≥0∞ := fun ε => (E V m f + ε) + w (-(m * s)) *
      (∑ n ∈ Finset.range m, (w (n * s) * (E V n f + (E V m f + ε))) ^ q) ^ (1 / q) with hF
    have bound : ∀ ε : ℝ≥0∞, 0 < ε → K V s q f m ≤ F ε := by
      intro ε hε
      by_cases htop : E V m f = ⊤
      · simp only [hF, htop, top_add]
        exact le_top
      by_cases hεt : ε = ⊤
      · simp only [hF, hεt, add_top, top_add]
        exact le_top
      have : E V m f < E V m f + ε := ENNReal.lt_add_right htop hε.ne'
      conv at this => lhs; unfold E
      obtain ⟨v, hv⟩ := iInf_lt_iff.1 this
      obtain ⟨hvV, hvd⟩ := iInf_lt_iff.1 hv
      refine (iInf_le _ v).trans (add_le_add hvd.le (mul_le_mul_right ?_ _))
      have zero : ∀ n, m ≤ n → E V n v = 0 := by
        intro n hn
        refine le_antisymm ?_ bot_le
        exact (iInf₂_le v (hV hn hvV)).trans (le_of_eq (edist_self v))
      unfold N
      rw [tsum_eq_sum (s := Finset.range m)]
      · refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun n _ => ?_) hq'
        refine ENNReal.rpow_le_rpow (mul_le_mul_right ?_ _) hq.le
        refine (tri v f n).trans ?_
        rw [add_comm (E V n f), edist_comm]
        exact add_le_add hvd.le le_rfl
      · intro n hn
        rw [zero n (by simpa using hn), mul_zero, ENNReal.zero_rpow_of_pos hq]
    have cont : Continuous F := by
      have c1 : Continuous fun ε : ℝ≥0∞ => E V m f + ε := continuous_const.add continuous_id
      refine c1.add ((ENNReal.continuous_const_mul (w_ne_top _)).comp ?_)
      refine ENNReal.continuous_rpow_const.comp ?_
      refine continuous_finsetSum _ fun n _ => ?_
      refine ENNReal.continuous_rpow_const.comp ?_
      exact (ENNReal.continuous_const_mul (w_ne_top _)).comp (continuous_const.add c1)
    have lim : K V s q f m ≤ F 0 := by
      refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ≥0∞)) (cont.continuousAt.continuousWithinAt) ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact bound ε hε
    refine lim.trans ?_
    have h1 : (∑ n ∈ Finset.range m, (w (n * s) * (E V n f + (E V m f + 0))) ^ q) ^ (1 / q)
        ≤ w 1 * head V s q f m := by
      have each : ∀ n ∈ Finset.range m, (w (n * s) * (E V n f + (E V m f + 0))) ^ q ≤
          w q * (w (n * s) * E V n f) ^ q := by
        intro n hn
        have le : E V m f ≤ E V n f := anti f (Finset.mem_range.1 hn).le
        have h : w (n * s) * (E V n f + (E V m f + 0)) ≤ 2 * (w (n * s) * E V n f) := by
          rw [add_zero, two_mul, mul_add]
          exact add_le_add le_rfl (mul_le_mul_right le _)
        refine (ENNReal.rpow_le_rpow h hq.le).trans (le_of_eq ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
        rfl
      refine (ENNReal.rpow_le_rpow (Finset.sum_le_sum each) hq').trans (le_of_eq ?_)
      rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ hq', w_rpow, mul_one_div_cancel hq.ne']
      rfl
    simp only [hF]
    refine (add_le_add (le_of_eq (add_zero _)) (mul_le_mul_right h1 _)).trans ?_
    have w1 : (1 : ℝ≥0∞) ≤ B := by rw [hB]; exact le_add_self
    have w2 : w 1 ≤ B := by
      rw [hB]
      refine le_trans ?_ le_self_add
      refine le_mul_of_one_le_left' ?_
      rw [← w_zero]
      exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hq'
    rw [mul_add B]
    refine add_le_add (le_mul_of_one_le_left' w1) ?_
    rw [← mul_assoc, mul_comm (w (-(m * s))), mul_assoc]
    exact mul_le_mul_left w2 _
  refine ⟨fun m => ⟨lowE m, (lowH m).trans (mul_le_mul_left (le_self_add.trans le_self_add) _),
    (upK m).trans (mul_le_mul_left (le_add_self.trans le_self_add) _)⟩, ?_, ?_⟩
  · exact ENNReal.tsum_le_tsum fun m => ENNReal.rpow_le_rpow (mul_le_mul_right (lowE m) _) hr.le
  refine le_trans ?_ (mul_le_mul_left (show D ≤ A + B + D from le_add_self) _)
  set a : ℕ → ℝ≥0∞ := fun n => w (n * s) * E V n f with ha
  set T : ℝ≥0∞ := ∑' m : ℕ, (w (m * (θ * s)) * E V m f) ^ r with hT
  have shift : ∀ m : ℕ, w (m * (θ * s)) * w (-(m * s)) = w (-(m * b)) := by
    intro m
    rw [← w_add]
    congr 1
    rw [hb]; ring
  have back : ∀ n : ℕ, a n * w (-(n * b)) = w (n * (θ * s)) * E V n f := by
    intro n
    have : w (n * s) * w (-(n * b)) = w (n * (θ * s)) := by
      rw [← w_add]
      congr 1
      rw [hb]; ring
    simp only [ha]
    rw [← this]
    ring
  have each : ∀ m : ℕ, (w (m * (θ * s)) * K V s q f m) ^ r ≤ B ^ r * w r *
      ((w (m * (θ * s)) * E V m f) ^ r +
        (w (-(m * b)) * (∑ n ∈ Finset.range m, a n ^ q) ^ (1 / q)) ^ r) := by
    intro m
    have h : w (m * (θ * s)) * K V s q f m ≤ B * (w (m * (θ * s)) * E V m f +
        w (-(m * b)) * (∑ n ∈ Finset.range m, a n ^ q) ^ (1 / q)) := by
      refine (mul_le_mul_right (upK m) _).trans (le_of_eq ?_)
      rw [← shift m]
      unfold head
      simp only [ha]
      ring
    refine (ENNReal.rpow_le_rpow h hr.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, mul_assoc]
    exact mul_le_mul_right (rpow_add_le_two _ _ r hr.le) _
  refine (ENNReal.tsum_le_tsum each).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, hD, mul_assoc (B ^ r * w r)]
  refine mul_le_mul_right ?_ _
  rw [add_mul, one_mul, ← hT]
  refine add_le_add le_rfl ((hH a).trans (le_of_eq ?_))
  rw [hT]
  congr 1
  exact tsum_congr fun n => by rw [back n]
