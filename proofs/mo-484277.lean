import OMAStatements.S_mo_484277

namespace MO484277Proof

open OMA.S_mo_484277

private lemma coord_abs_le_one_of_mem_disk {x : Point} (hx : x ∈ disk) :
    |x.ofLp 0| ≤ 1 ∧ |x.ofLp 1| ≤ 1 := by
  have hnorm : ‖x‖ ≤ 1 := by simpa [disk, Metric.mem_closedBall, dist_zero_right] using hx
  have hsq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≤ 1 := by
    have h1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  constructor
  · have : x.ofLp 0 ^ 2 ≤ 1 := by linarith [sq_nonneg (x.ofLp 1)]
    nlinarith [abs_nonneg (x.ofLp 0), sq_abs (x.ofLp 0)]
  · have : x.ofLp 1 ^ 2 ≤ 1 := by linarith [sq_nonneg (x.ofLp 0)]
    nlinarith [abs_nonneg (x.ofLp 1), sq_abs (x.ofLp 1)]

private lemma dist_le_two_of_mem_disk {x y : Point} (hx : x ∈ disk) (hy : y ∈ disk) :
    dist x y ≤ 2 := by
  have hx' : dist x 0 ≤ 1 := by simpa [disk, Metric.mem_closedBall] using hx
  have hy' : dist y 0 ≤ 1 := by simpa [disk, Metric.mem_closedBall] using hy
  calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
    _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
    _ ≤ 1 + 1 := add_le_add hx' hy'
    _ = 2 := by norm_num

private lemma dist_le_add_abs (x y : Point) :
    dist x y ≤ |x.ofLp 0 - y.ofLp 0| + |x.ofLp 1 - y.ofLp 1| := by
  rw [dist_eq_norm]
  have hsq : ‖x - y‖ ^ 2 ≤ (|x.ofLp 0 - y.ofLp 0| + |x.ofLp 1 - y.ofLp 1|) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [← sq_abs (x.ofLp 0 - y.ofLp 0), ← sq_abs (x.ofLp 1 - y.ofLp 1)]
    nlinarith [abs_nonneg (x.ofLp 0 - y.ofLp 0), abs_nonneg (x.ofLp 1 - y.ofLp 1)]
  nlinarith [norm_nonneg (x - y), abs_nonneg (x.ofLp 0 - y.ofLp 0),
    abs_nonneg (x.ofLp 1 - y.ofLp 1)]

private lemma abs_sub_le_dist (x y : Point) (k : Fin 2) :
    |x.ofLp k - y.ofLp k| ≤ dist x y := by
  rw [dist_eq_norm]
  have hsq : |x.ofLp k - y.ofLp k| ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, sq_abs]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    fin_cases k
    · dsimp; linarith [sq_nonneg (x.ofLp 1 - y.ofLp 1)]
    · dsimp; linarith [sq_nonneg (x.ofLp 0 - y.ofLp 0)]
  nlinarith [norm_nonneg (x - y), abs_nonneg (x.ofLp k - y.ofLp k)]

private lemma sum_sub_succ_castSucc : ∀ (n : ℕ) (g : Fin (n + 1) → ℝ),
    ∑ r : Fin n, (g r.succ - g r.castSucc) = g (Fin.last n) - g 0
  | 0, g => by simp
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_sub_succ_castSucc n (fun i => g i.castSucc)
    have hcast : ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc := fun i => Fin.ext rfl
    simp_rw [hcast]
    have hsucc : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext (by simp)
    have h0 : Fin.castSucc (0 : Fin (n + 1)) = 0 := Fin.ext rfl
    rw [hsucc]
    linarith [ih, show g (Fin.castSucc (0 : Fin (n + 1))) = g 0 from congr_arg g h0]

private lemma shortestLength_le_ten_sqrt {n : ℕ} (hn : 1 ≤ n)
    (p : Fin (n + 1) → Point) (hp : ∀ i, p i ∈ disk) :
    shortestLength p ≤ 10 * Real.sqrt (n + 1) := by
  let k : ℕ := Nat.sqrt (n + 1)
  have hk_pos : 1 ≤ k := by
    rw [Nat.le_sqrt]
    omega
  have hk_le_nat : k * k ≤ n + 1 := Nat.sqrt_le (n + 1)
  have hlt_succ_nat : n + 1 < (k + 1) * (k + 1) := Nat.lt_succ_sqrt (n + 1)
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk_ge1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have hsqrt_ge_k : (k : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := by
    have h1 : (k : ℝ) ^ 2 ≤ (n : ℝ) + 1 := by
      have : (k * k : ℕ) ≤ n + 1 := hk_le_nat
      have h2 : ((k * k : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr this
      push_cast at h2
      linarith [sq (k : ℝ)]
    rw [← Real.sqrt_sq hk_pos_r.le]
    exact Real.sqrt_le_sqrt h1
  have hsqrt_lt_k1 : Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ) + 1 := by
    have h1 : (n : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by
      have : n + 1 ≤ (k + 1) * (k + 1) := hlt_succ_nat.le
      have h2 : ((n + 1 : ℕ) : ℝ) ≤ (((k + 1) * (k + 1) : ℕ) : ℝ) := Nat.cast_le.mpr this
      push_cast at h2
      linarith [sq ((k : ℝ) + 1)]
    calc Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (((k : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (k : ℝ) + 1 := Real.sqrt_sq (by linarith)
  have hsqrt_le_2k : Real.sqrt ((n : ℝ) + 1) ≤ 2 * (k : ℝ) := by linarith
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := by linarith
  let s : Fin (n + 1) → ℕ := fun i => min (k - 1) ⌊((p i).ofLp 0 + 1) * (k : ℝ) / 2⌋₊
  have hs_le : ∀ i, (s i : ℝ) ≤ (k : ℝ) := fun i => by
    have h1 : s i ≤ k - 1 := min_le_left _ _
    have h2 : (s i : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr h1
    have h3 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk_pos]
      simp
    linarith
  have hx_bounds : ∀ i, -1 + 2 * (s i : ℝ) / (k : ℝ) ≤ (p i).ofLp 0 ∧
      (p i).ofLp 0 ≤ -1 + 2 * ((s i : ℝ) + 1) / (k : ℝ) := fun i => by
    have hcoord := coord_abs_le_one_of_mem_disk (hp i)
    have hpx := abs_le.mp hcoord.1
    set z : ℝ := ((p i).ofLp 0 + 1) * (k : ℝ) / 2
    have hz_nonneg : 0 ≤ z := by
      dsimp [z]
      have : 0 ≤ (p i).ofLp 0 + 1 := by linarith [hpx.1]
      positivity
    have hz_le_k : z ≤ (k : ℝ) := by
      dsimp [z]
      have : (p i).ofLp 0 + 1 ≤ 2 := by linarith [hpx.2]
      nlinarith
    by_cases hfl : ⌊z⌋₊ ≤ k - 1
    · have hs_eq : s i = ⌊z⌋₊ := min_eq_right hfl
      rw [hs_eq]
      have hfl1 : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le hz_nonneg
      have hfl2 : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
      have hleft : -1 + 2 * (⌊z⌋₊ : ℝ) / (k : ℝ) ≤ (p i).ofLp 0 := by
        have : 2 * (⌊z⌋₊ : ℝ) ≤ ((p i).ofLp 0 + 1) * (k : ℝ) := by
          dsimp [z] at hfl1
          linarith
        have hdiv := (div_le_iff₀ hk_pos_r).mpr this
        linarith
      have hright : (p i).ofLp 0 ≤ -1 + 2 * ((⌊z⌋₊ : ℝ) + 1) / (k : ℝ) := by
        have : ((p i).ofLp 0 + 1) * (k : ℝ) ≤ 2 * ((⌊z⌋₊ : ℝ) + 1) := by
          dsimp [z] at hfl2
          linarith
        have hdiv := (le_div_iff₀ hk_pos_r).mpr this
        linarith
      exact ⟨hleft, hright⟩
    · have hfl_gt : k - 1 < ⌊z⌋₊ := lt_of_not_ge hfl
      have hfl_ge : k ≤ ⌊z⌋₊ := by omega
      have hs_eq : s i = k - 1 := min_eq_left (Nat.le_of_lt hfl_gt)
      rw [hs_eq, Nat.cast_sub hk_pos, Nat.cast_one]
      have hk_le_fl : (k : ℝ) ≤ (⌊z⌋₊ : ℝ) := Nat.cast_le.mpr hfl_ge
      have hfl_le_z : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le hz_nonneg
      have hz_ge_k : (k : ℝ) ≤ z := hk_le_fl.trans hfl_le_z
      have hp1 : 1 ≤ (p i).ofLp 0 := by
        dsimp [z] at hz_ge_k
        nlinarith
      have hpeq : (p i).ofLp 0 = 1 := le_antisymm hpx.2 hp1
      rw [hpeq]
      constructor
      · have : 2 * ((k : ℝ) - 1) / (k : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hk_pos_r]
          linarith
        linarith
      · have : (k : ℝ) - 1 + 1 = (k : ℝ) := by ring
        rw [this, mul_div_cancel_right₀ _ hk_pos_r.ne']
        norm_num
  let key : Fin (n + 1) → ℝ := fun i => (s i : ℝ) + ((p i).ofLp 1 + 1) / 3
  let σ : Equiv.Perm (Fin (n + 1)) := Tuple.sort key
  have hmono : Monotone (key ∘ σ) := Tuple.monotone_sort key
  have hedge : ∀ r : Fin n,
      dist (p (σ r.castSucc)) (p (σ r.succ)) ≤
        2 / (k : ℝ) + ((p (σ r.succ)).ofLp 1 - (p (σ r.castSucc)).ofLp 1) +
          4 * ((s (σ r.succ) : ℝ) - (s (σ r.castSucc) : ℝ)) := by
    intro r
    let u := σ r.castSucc
    let v := σ r.succ
    change dist (p u) (p v) ≤
      2 / (k : ℝ) + ((p v).ofLp 1 - (p u).ofLp 1) + 4 * ((s v : ℝ) - (s u : ℝ))
    have hkey : key u ≤ key v := hmono (Fin.castSucc_le_succ r)
    have hyu := abs_le.mp (coord_abs_le_one_of_mem_disk (hp u)).2
    have hyv := abs_le.mp (coord_abs_le_one_of_mem_disk (hp v)).2
    have hsu_le_sv : s u ≤ s v := by
      by_contra hlt
      have hlt' : s v + 1 ≤ s u := by omega
      have hcast : (s v : ℝ) + 1 ≤ (s u : ℝ) := by exact_mod_cast hlt'
      dsimp [key] at hkey
      linarith [hyu.1, hyv.2]
    rcases eq_or_lt_of_le hsu_le_sv with hseq | hslt
    · have hxu := hx_bounds u
      have hxv := hx_bounds v
      rw [hseq] at hxu
      have hdx : |(p u).ofLp 0 - (p v).ofLp 0| ≤ 2 / (k : ℝ) := by
        rw [abs_le]
        have h2k : 2 * ((s v : ℝ) + 1) / (k : ℝ) - 2 * (s v : ℝ) / (k : ℝ) = 2 / (k : ℝ) := by
          field_simp [hk_pos_r.ne']
          ring
        constructor <;> linarith
      have hy_le : (p u).ofLp 1 ≤ (p v).ofLp 1 := by
        dsimp [key] at hkey
        rw [hseq] at hkey
        linarith
      have hdy : |(p u).ofLp 1 - (p v).ofLp 1| = (p v).ofLp 1 - (p u).ofLp 1 := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy_le)]
      have hdist := dist_le_add_abs (p u) (p v)
      rw [hseq]
      linarith
    · have hslt1 : s u + 1 ≤ s v := hslt
      have hcast : (s u : ℝ) + 1 ≤ (s v : ℝ) := by exact_mod_cast hslt1
      have hd2 : dist (p u) (p v) ≤ 2 := dist_le_two_of_mem_disk (hp u) (hp v)
      have h2k_nonneg : 0 ≤ 2 / (k : ℝ) := by positivity
      linarith [hyu.2, hyv.1]
  have hpath : pathLength p σ ≤ (n : ℝ) * (2 / (k : ℝ)) + 2 + 4 * (k : ℝ) := by
    calc pathLength p σ
        = ∑ r : Fin n, dist (p (σ r.castSucc)) (p (σ r.succ)) := rfl
      _ ≤ ∑ r : Fin n, (2 / (k : ℝ) + ((p (σ r.succ)).ofLp 1 - (p (σ r.castSucc)).ofLp 1) +
            4 * ((s (σ r.succ) : ℝ) - (s (σ r.castSucc) : ℝ))) :=
          Finset.sum_le_sum fun r _ => hedge r
      _ = (∑ _r : Fin n, 2 / (k : ℝ)) +
            (∑ r : Fin n, ((p (σ r.succ)).ofLp 1 - (p (σ r.castSucc)).ofLp 1)) +
            4 * ∑ r : Fin n, ((s (σ r.succ) : ℝ) - (s (σ r.castSucc) : ℝ)) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (n : ℝ) * (2 / (k : ℝ)) +
            ((p (σ (Fin.last n))).ofLp 1 - (p (σ 0)).ofLp 1) +
            4 * ((s (σ (Fin.last n)) : ℝ) - (s (σ 0) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            sum_sub_succ_castSucc n (fun i => (p (σ i)).ofLp 1),
            sum_sub_succ_castSucc n (fun i => (s (σ i) : ℝ))]
      _ ≤ (n : ℝ) * (2 / (k : ℝ)) + 2 + 4 * (k : ℝ) := by
          have hy_last := abs_le.mp (coord_abs_le_one_of_mem_disk (hp (σ (Fin.last n)))).2
          have hy_zero := abs_le.mp (coord_abs_le_one_of_mem_disk (hp (σ 0))).2
          have hs_last := hs_le (σ (Fin.last n))
          have hs_zero : (0 : ℝ) ≤ (s (σ 0) : ℝ) := Nat.cast_nonneg _
          linarith
  have hmain_calc : (n : ℝ) * (2 / (k : ℝ)) + 2 + 4 * (k : ℝ) ≤ 10 * Real.sqrt ((n : ℝ) + 1) := by
    have hdiv_bound : (n : ℝ) * (2 / (k : ℝ)) ≤ 4 * Real.sqrt ((n : ℝ) + 1) := by
      have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hsq : (n : ℝ) + 1 = Real.sqrt ((n : ℝ) + 1) ^ 2 :=
        (Real.sq_sqrt (by positivity)).symm
      have h1 : (n : ℝ) * 2 ≤ 4 * Real.sqrt ((n : ℝ) + 1) * (k : ℝ) := by
        calc (n : ℝ) * 2 ≤ ((n : ℝ) + 1) * 2 := by linarith
          _ = 2 * Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) := by
            conv_lhs => rw [hsq]
            ring
          _ ≤ 2 * Real.sqrt ((n : ℝ) + 1) * (2 * (k : ℝ)) := by
              exact mul_le_mul_of_nonneg_left hsqrt_le_2k (by positivity)
          _ = 4 * Real.sqrt ((n : ℝ) + 1) * (k : ℝ) := by ring
      rw [show (n : ℝ) * (2 / (k : ℝ)) = ((n : ℝ) * 2) / (k : ℝ) by ring]
      exact (div_le_iff₀ hk_pos_r).mpr h1
    linarith
  exact le_trans (Finset.inf'_le (pathLength p) (Finset.mem_univ σ)) (hpath.trans hmain_calc)

private lemma exists_grid_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ q : Fin (n + 1) → Point, Function.Injective q ∧ (∀ i, q i ∈ disk) ∧
      (1 / 8 : ℝ) * Real.sqrt (n + 1) ≤ shortestLength q := by
  let m : ℕ := Nat.sqrt n + 1
  have hm_pos : 1 ≤ m := by omega
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hn_lt_mm : n + 1 ≤ m * m := Nat.lt_succ_sqrt n
  have hm_bound : (m : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) + 1) := by
    have h1 : ((Nat.sqrt n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by
      have : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      have hcast : ((Nat.sqrt n * Nat.sqrt n : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr this
      push_cast at hcast
      linarith [sq ((Nat.sqrt n : ℕ) : ℝ)]
    have h2 : ((Nat.sqrt n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
      exact Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have h4 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := by
      conv_lhs => rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have hm_cast : (m : ℝ) = ((Nat.sqrt n : ℕ) : ℝ) + 1 := by
      dsimp [m]
      push_cast
      ring
    linarith
  let q : Fin (n + 1) → Point := fun i =>
    WithLp.toLp 2 ![((i.val / m : ℕ) : ℝ) / (2 * (m : ℝ)), ((i.val % m : ℕ) : ℝ) / (2 * (m : ℝ))]
  have hq_disk : ∀ i, q i ∈ disk := fun i => by
    have hdiv_lt : i.val / m < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_le i.isLt hn_lt_mm)
    have hmod_lt : i.val % m < m := Nat.mod_lt _ hm_pos
    have h0_le : 0 ≤ (q i).ofLp 0 ∧ (q i).ofLp 0 ≤ 1 / 2 := by
      have hdiv_r : ((i.val / m : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hdiv_lt.le
      simp only [q, Matrix.cons_val_zero]
      constructor
      · positivity
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
    have h1_le : 0 ≤ (q i).ofLp 1 ∧ (q i).ofLp 1 ≤ 1 / 2 := by
      have hmod_r : ((i.val % m : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmod_lt.le
      simp only [q, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      constructor
      · positivity
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
    have hnorm_sq : ‖q i‖ ^ 2 ≤ 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [h0_le.1, h0_le.2, h1_le.1, h1_le.2]
    have hnorm : ‖q i‖ ≤ 1 := by nlinarith [norm_nonneg (q i)]
    simpa [disk, Metric.mem_closedBall, dist_zero_right] using hnorm
  have hq_sep : ∀ {i j : Fin (n + 1)}, i ≠ j → 1 / (2 * (m : ℝ)) ≤ dist (q i) (q j) := by
    intro i j hij
    have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
    have hpair : i.val / m ≠ j.val / m ∨ i.val % m ≠ j.val % m := by
      by_contra hboth
      push Not at hboth
      apply hne
      rw [← Nat.div_add_mod i.val m, ← Nat.div_add_mod j.val m, hboth.1, hboth.2]
    have hnat_sep : ∀ a b : ℕ, a ≠ b → (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := fun a b hab => by
      rcases lt_or_gt_of_ne hab with h1 | h2
      · have h1' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h1
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have h2' : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast h2
        rw [abs_of_nonneg (by linarith)]
        linarith
    rcases hpair with hdiv | hmod
    · have hsep := hnat_sep _ _ hdiv
      have h0 := abs_sub_le_dist (q i) (q j) 0
      simp only [q, Matrix.cons_val_zero] at h0
      have heq : |((i.val / m : ℕ) : ℝ) / (2 * (m : ℝ)) - ((j.val / m : ℕ) : ℝ) / (2 * (m : ℝ))| =
          |((i.val / m : ℕ) : ℝ) - ((j.val / m : ℕ) : ℝ)| / (2 * (m : ℝ)) := by
        rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * (m : ℝ))]
      rw [heq] at h0
      have hdiv_le : 1 / (2 * (m : ℝ)) ≤
          |((i.val / m : ℕ) : ℝ) - ((j.val / m : ℕ) : ℝ)| / (2 * (m : ℝ)) :=
        div_le_div_of_nonneg_right hsep (by positivity)
      linarith
    · have hsep := hnat_sep _ _ hmod
      have h1 := abs_sub_le_dist (q i) (q j) 1
      simp only [q, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      have heq : |((i.val % m : ℕ) : ℝ) / (2 * (m : ℝ)) - ((j.val % m : ℕ) : ℝ) / (2 * (m : ℝ))| =
          |((i.val % m : ℕ) : ℝ) - ((j.val % m : ℕ) : ℝ)| / (2 * (m : ℝ)) := by
        rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * (m : ℝ))]
      rw [heq] at h1
      have hdiv_le : 1 / (2 * (m : ℝ)) ≤
          |((i.val % m : ℕ) : ℝ) - ((j.val % m : ℕ) : ℝ)| / (2 * (m : ℝ)) :=
        div_le_div_of_nonneg_right hsep (by positivity)
      linarith
  have hq_inj : Function.Injective q := by
    intro i j hqij
    by_contra hij
    have h1 := hq_sep hij
    rw [hqij, dist_self] at h1
    have hpos : (0 : ℝ) < 1 / (2 * (m : ℝ)) := by positivity
    linarith
  refine ⟨q, hq_inj, hq_disk, ?_⟩
  refine Finset.le_inf' _ _ fun σ _ => ?_
  have hpath : (n : ℝ) / (2 * (m : ℝ)) ≤ pathLength q σ := by
    calc (n : ℝ) / (2 * (m : ℝ))
        = ∑ _r : Fin n, 1 / (2 * (m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ ∑ r : Fin n, dist (q (σ r.castSucc)) (q (σ r.succ)) := by
          refine Finset.sum_le_sum fun r _ => hq_sep ?_
          intro heq
          have := σ.injective heq
          exact Fin.castSucc_lt_succ.ne this
  have hbound : (1 / 8 : ℝ) * Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) / (2 * (m : ℝ)) := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : 2 * (m : ℝ) * Real.sqrt ((n : ℝ) + 1) ≤ 8 * (n : ℝ) := by
      have hsq : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
        Real.mul_self_sqrt (by positivity)
      calc 2 * (m : ℝ) * Real.sqrt ((n : ℝ) + 1)
          ≤ 2 * (2 * Real.sqrt ((n : ℝ) + 1)) * Real.sqrt ((n : ℝ) + 1) := by
            gcongr
        _ = 4 * (Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by ring
        _ = 4 * ((n : ℝ) + 1) := by rw [hsq]
        _ ≤ 8 * (n : ℝ) := by linarith
    rw [show (1 / 8 : ℝ) * Real.sqrt ((n : ℝ) + 1) = Real.sqrt ((n : ℝ) + 1) / 8 by ring]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  exact hbound.trans hpath

private lemma continuous_finset_inf' {ι X : Type*} [DecidableEq ι] [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x => s.inf' hs (fun i => f i x) := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs (Finset.not_nonempty_empty)
  | @insert a s ha ih =>
    by_cases hs_ne : s.Nonempty
    · have hcon : (fun x => (insert a s).inf' hs (fun i => f i x)) =
          fun x => min (f a x) (s.inf' hs_ne (fun i => f i x)) := by
        ext x
        exact Finset.inf'_insert hs_ne (f := fun i => f i x)
      rw [hcon]
      refine (hf a (Finset.mem_insert_self a s)).min ?_
      exact ih hs_ne fun i hi => hf i (Finset.mem_insert_of_mem hi)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
      subst hs_ne
      have hsing : (fun x => Finset.inf' (insert a (∅ : Finset ι)) hs (fun i => f i x)) =
          fun x => f a x := by
        ext x
        simp
      rw [hsing]
      exact hf a (Finset.mem_singleton_self a)

private lemma continuous_shortestLength {n : ℕ} :
    Continuous (shortestLength (n := n)) := by
  refine continuous_finset_inf' Finset.univ Finset.univ_nonempty (fun σ p => pathLength p σ) ?_
  intro σ _
  refine continuous_finsetSum Finset.univ fun i _ => ?_
  exact (continuous_apply (σ i.castSucc)).dist (continuous_apply (σ i.succ))

private lemma exists_maximizer {n : ℕ} :
    ∃ p₀ : Fin (n + 1) → Point, (∀ i, p₀ i ∈ disk) ∧
      ∀ q : Fin (n + 1) → Point, (∀ i, q i ∈ disk) → shortestLength q ≤ shortestLength p₀ := by
  let K : Set (Fin (n + 1) → Point) := Set.pi Set.univ fun _ => disk
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall (0 : Point) 1
  have hK_ne : K.Nonempty := ⟨fun _ => 0, fun _ _ => Metric.mem_closedBall_self zero_le_one⟩
  rcases hK_compact.exists_isMaxOn hK_ne continuous_shortestLength.continuousOn with
    ⟨p₀, hp₀, hmax⟩
  refine ⟨p₀, fun i => hp₀ i (Set.mem_univ i), fun q hq => ?_⟩
  exact hmax (fun i _ => hq i)

private noncomputable def listLen : List Point → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => dist x y + listLen (y :: xs)

private lemma listLen_append_le_insert :
    ∀ (l₁ l₂ : List Point) (x : Point), listLen (l₁ ++ l₂) ≤ listLen (l₁ ++ [x] ++ l₂)
  | [], [], _ => by simp [listLen]
  | [], y :: ys, x => by
    simp only [List.nil_append, List.singleton_append, listLen]
    linarith [dist_nonneg (x := x) (y := y)]
  | [u], [], x => by
    simp only [List.cons_append, List.nil_append, listLen]
    linarith [dist_nonneg (x := u) (y := x)]
  | [u], y :: ys, x => by
    simp only [List.cons_append, List.nil_append, listLen]
    linarith [dist_triangle u x y]
  | u :: v :: us, l₂, x => by
    have ih := listLen_append_le_insert (v :: us) l₂ x
    simp only [List.cons_append, listLen] at ih ⊢
    linarith

private lemma listLen_dup :
    ∀ (l₁ l₂ : List Point) (x : Point), listLen (l₁ ++ [x, x] ++ l₂) = listLen (l₁ ++ [x] ++ l₂)
  | [], l₂, x => by
    simp [listLen]
  | [u], l₂, x => by
    simp [listLen]
  | u :: v :: us, l₂, x => by
    have ih := listLen_dup (v :: us) l₂ x
    simp only [List.cons_append, listLen] at ih ⊢
    linarith

private lemma sum_dist_eq_listLen_ofFn :
    ∀ (n : ℕ) (f : Fin (n + 1) → Point),
      ∑ i : Fin n, dist (f i.castSucc) (f i.succ) = listLen (List.ofFn f)
  | 0, f => by simp [listLen]
  | n + 1, f => by
    rw [Fin.sum_univ_succ]
    have hcast : ∑ i : Fin n, dist (f i.succ.castSucc) (f i.succ.succ) =
        ∑ i : Fin n, dist (f i.castSucc.succ) (f i.succ.succ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show i.succ.castSucc = i.castSucc.succ from Fin.ext rfl]
    rw [hcast, sum_dist_eq_listLen_ofFn n (fun i => f i.succ)]
    conv_rhs => rw [List.ofFn_succ, List.ofFn_succ]
    simp [Fin.succ_zero_eq_one, Fin.castSucc_zero, listLen]

private lemma pathLength_eq_listLen_map {n : ℕ} (p : Fin (n + 1) → Point)
    (σ : Equiv.Perm (Fin (n + 1))) :
    pathLength p σ = listLen ((List.ofFn σ).map p) := by
  have h := sum_dist_eq_listLen_ofFn n (p ∘ σ)
  rw [List.map_ofFn]
  exact h

private lemma exists_point_in_disk_not_mem (S : Finset Point) :
    ∃ z ∈ disk, z ∉ S := by
  let g : ℕ → Point := fun k => WithLp.toLp 2 ![1 / ((k : ℝ) + 1), 0]
  have hg_inj : Function.Injective g := by
    intro a b hab
    have h0 := congr_arg (fun v : Point => v.ofLp 0) hab
    simp only [g, Matrix.cons_val_zero, one_div, inv_inj] at h0
    have hnat : (a : ℝ) = (b : ℝ) := by linarith
    exact Nat.cast_injective hnat
  have hg_disk : ∀ k : ℕ, g k ∈ disk := fun k => by
    have hnorm_sq : ‖g k‖ ^ 2 ≤ 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      have h1 : (1 / ((k : ℝ) + 1)) ^ 2 ≤ 1 ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [div_le_one (by positivity)]
        linarith
      linarith
    have hnorm : ‖g k‖ ≤ 1 := by nlinarith [norm_nonneg (g k)]
    simpa [disk, Metric.mem_closedBall, dist_zero_right] using hnorm
  rcases (Set.infinite_range_of_injective hg_inj).exists_notMem_finset S with ⟨z, ⟨k, rfl⟩, hzS⟩
  exact ⟨g k, hg_disk k, hzS⟩

private lemma shortestLength_le_update_of_eq {n : ℕ} (q : Fin (n + 1) → Point)
    {a b : Fin (n + 1)} (hab : a ≠ b) (hqab : q a = q b) (z : Point) :
    shortestLength q ≤ shortestLength (Function.update q b z) := by
  refine Finset.le_inf' _ _ fun σ _ => ?_
  let L : List (Fin (n + 1)) := List.ofFn σ
  have hL_len : L.length = n + 1 := List.length_ofFn
  have hL_nodup : L.Nodup := List.nodup_ofFn.mpr σ.injective
  have hb_mem : b ∈ L := by
    rw [List.mem_ofFn]
    exact ⟨σ⁻¹ b, by simp⟩
  have ha_mem : a ∈ L := by
    rw [List.mem_ofFn]
    exact ⟨σ⁻¹ a, by simp⟩
  rcases List.append_of_mem hb_mem with ⟨L₁, L₂, hL_eq⟩
  let L' : List (Fin (n + 1)) := L₁ ++ L₂
  have hL_nodup' : (L₁ ++ b :: L₂).Nodup := hL_eq ▸ hL_nodup
  have hL'_nodup : L'.Nodup := by
    rw [List.nodup_append] at hL_nodup' ⊢
    rcases hL_nodup' with ⟨h1, h2, hdisj⟩
    exact ⟨h1, (List.nodup_cons.mp h2).2, fun x hx y hy => hdisj x hx y (List.mem_cons_of_mem b hy)⟩
  have hb_not_L' : b ∉ L' := by
    intro hb'
    rw [List.nodup_append] at hL_nodup'
    rcases hL_nodup' with ⟨_, h2, hdisj⟩
    rcases List.mem_append.mp hb' with hb1 | hb2
    · exact hdisj b hb1 b (List.mem_cons_self) rfl
    · exact (List.nodup_cons.mp h2).1 hb2
  have ha_mem_L' : a ∈ L' := by
    have ha12 : a ∈ L₁ ++ b :: L₂ := hL_eq ▸ ha_mem
    rcases List.mem_append.mp ha12 with ha1 | ha2
    · exact List.mem_append_left L₂ ha1
    · rcases List.mem_cons.mp ha2 with rfl | ha2'
      · exact absurd rfl hab
      · exact List.mem_append_right L₁ ha2'
  rcases List.append_of_mem ha_mem_L' with ⟨M₁, M₂, hL'_eq⟩
  let L_new : List (Fin (n + 1)) := M₁ ++ [a, b] ++ M₂
  have hL_new_len : L_new.length = n + 1 := by
    have hlen1 : L.length = L₁.length + L₂.length + 1 := by
      rw [hL_eq, List.length_append, List.length_cons]
      omega
    have hlen2 : L'.length = M₁.length + M₂.length + 1 := by
      rw [hL'_eq, List.length_append, List.length_cons]
      omega
    have hlen' : L'.length = L₁.length + L₂.length := List.length_append
    simp only [L_new, List.length_append, List.length_cons, List.length_nil]
    omega
  have hL_new_nodup : L_new.Nodup := by
    have hb_not_M : b ∉ M₁ ++ a :: M₂ := hL'_eq ▸ hb_not_L'
    have hM_nodup : (M₁ ++ a :: M₂).Nodup := hL'_eq ▸ hL'_nodup
    have hM_nodup' := List.nodup_append.mp hM_nodup
    have hM2_nodup : (b :: M₂).Nodup :=
      List.nodup_cons.mpr ⟨fun hb2 => hb_not_M (List.mem_append_right M₁ (List.mem_cons_of_mem a hb2)),
        (List.nodup_cons.mp hM_nodup'.2.1).2⟩
    have ha_not_bM2 : a ∉ b :: M₂ := by
      intro ha
      rcases List.mem_cons.mp ha with rfl | ha2
      · exact hab rfl
      · exact (List.nodup_cons.mp hM_nodup'.2.1).1 ha2
    have habM2_nodup : (a :: b :: M₂).Nodup := List.nodup_cons.mpr ⟨ha_not_bM2, hM2_nodup⟩
    have hdisj : ∀ x ∈ M₁, ∀ y ∈ a :: b :: M₂, x ≠ y := by
      intro x hx y hy hxy
      subst hxy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hM_nodup'.2.2 x hx x List.mem_cons_self rfl
      · rcases List.mem_cons.mp hy' with rfl | hy''
        · exact hb_not_M (List.mem_append_left (a :: M₂) hx)
        · exact hM_nodup'.2.2 x hx x (List.mem_cons_of_mem a hy'') rfl
    have heq : L_new = M₁ ++ (a :: b :: M₂) := by simp [L_new]
    rw [heq]
    exact List.nodup_append.mpr ⟨hM_nodup'.1, habM2_nodup, hdisj⟩
  let f : Fin (n + 1) → Fin (n + 1) := fun i => L_new[i.val]'(by rw [hL_new_len]; exact i.isLt)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hval : i.val = j.val := (hL_new_nodup.getElem_inj_iff).mp hij
    exact Fin.ext hval
  let τ : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hofFn_τ : List.ofFn τ = L_new := by
    apply List.ext_getElem (by simp [hL_new_len])
    intro i h1 h2
    rw [List.getElem_ofFn]
    rfl
  have hmap_L' : L'.map (Function.update q b z) = L'.map q := by
    refine List.map_congr_left fun x hx => ?_
    have hxb : x ≠ b := fun h => hb_not_L' (h ▸ hx)
    exact Function.update_of_ne hxb z q
  have hcalc : pathLength q τ ≤ pathLength (Function.update q b z) σ := by
    rw [pathLength_eq_listLen_map q τ, hofFn_τ]
    rw [pathLength_eq_listLen_map (Function.update q b z) σ]
    have h1 : listLen (L_new.map q) = listLen (M₁.map q ++ [q a, q b] ++ M₂.map q) := by
      simp [L_new]
    have h2 : listLen (M₁.map q ++ [q a, q b] ++ M₂.map q) =
        listLen (M₁.map q ++ [q a] ++ M₂.map q) := by
      rw [← hqab]
      exact listLen_dup (M₁.map q) (M₂.map q) (q a)
    have h3 : listLen (M₁.map q ++ [q a] ++ M₂.map q) = listLen (L'.map q) := by
      rw [hL'_eq]
      simp
    have h4 : listLen (L'.map (Function.update q b z)) ≤
        listLen (L₁.map (Function.update q b z) ++ [z] ++ L₂.map (Function.update q b z)) := by
      simp only [L', List.map_append]
      exact listLen_append_le_insert (L₁.map (Function.update q b z)) (L₂.map (Function.update q b z)) z
    have h5 : listLen (L₁.map (Function.update q b z) ++ [z] ++ L₂.map (Function.update q b z)) =
        listLen (L.map (Function.update q b z)) := by
      rw [hL_eq]
      simp [Function.update_self]
    rw [h1, h2, h3, ← hmap_L']
    exact h4.trans_eq h5
  exact le_trans (Finset.inf'_le (pathLength q) (Finset.mem_univ τ)) hcalc

private lemma exists_injective_ge_aux {n : ℕ} :
    ∀ (k : ℕ) (q : Fin (n + 1) → Point), (∀ i, q i ∈ disk) →
      (n + 1) - (Finset.univ.image q).card ≤ k →
      ∃ p : Fin (n + 1) → Point, Function.Injective p ∧ (∀ i, p i ∈ disk) ∧
        shortestLength q ≤ shortestLength p
  | 0, q, hq, hk => by
    have hcard : n + 1 ≤ (Finset.univ.image q).card := by omega
    have hle : (Finset.univ.image q).card ≤ (Finset.univ : Finset (Fin (n + 1))).card :=
      Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    have heq : (Finset.univ.image q).card = (Finset.univ : Finset (Fin (n + 1))).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    have hinj : Function.Injective q := by
      intro a b hab
      exact (Finset.card_image_iff.mp heq) (Finset.mem_univ a) (Finset.mem_univ b) hab
    exact ⟨q, hinj, hq, le_rfl⟩
  | k + 1, q, hq, hk => by
    by_cases hinj : Function.Injective q
    · exact ⟨q, hinj, hq, le_rfl⟩
    · have hnot_inj := hinj
      simp only [Function.Injective, not_forall] at hnot_inj
      rcases hnot_inj with ⟨a, b, hqab, hab⟩
      rcases exists_point_in_disk_not_mem (Finset.univ.image q) with ⟨z, hz_disk, hz_not⟩
      let q' : Fin (n + 1) → Point := Function.update q b z
      have hq'_disk : ∀ i, q' i ∈ disk := fun i => by
        by_cases hib : i = b
        · subst hib; simpa [q'] using hz_disk
        · simpa [q', hib] using hq i
      have himg_eq : Finset.univ.image q' = insert z (Finset.univ.image q) := by
        ext w
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨i, rfl⟩
          by_cases hib : i = b
          · subst hib; left; simp [q']
          · right; exact ⟨i, by simp [q', hib]⟩
        · rintro (rfl | ⟨i, rfl⟩)
          · exact ⟨b, by simp [q']⟩
          · by_cases hib : i = b
            · subst hib; exact ⟨a, by simp [q', hab, hqab]⟩
            · exact ⟨i, by simp [q', hib]⟩
      have hcard_lt : (Finset.univ.image q).card < n + 1 := by
        have hle : (Finset.univ.image q).card ≤ n + 1 := by
          simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin (n + 1)))) (f := q))
        by_contra hge
        have heq : (Finset.univ.image q).card = (Finset.univ : Finset (Fin (n + 1))).card := by
          simp only [Finset.card_univ, Fintype.card_fin]
          omega
        exact hinj fun x y hxy => (Finset.card_image_iff.mp heq) (Finset.mem_univ x) (Finset.mem_univ y) hxy
      have hcard' : (Finset.univ.image q').card = (Finset.univ.image q).card + 1 := by
        rw [himg_eq, Finset.card_insert_of_notMem hz_not]
      have hk' : (n + 1) - (Finset.univ.image q').card ≤ k := by omega
      rcases exists_injective_ge_aux k q' hq'_disk hk' with ⟨p, hp_inj, hp_disk, hp_len⟩
      have hstep := shortestLength_le_update_of_eq q hab hqab z
      exact ⟨p, hp_inj, hp_disk, hstep.trans hp_len⟩

private lemma exists_injective_ge {n : ℕ} (q : Fin (n + 1) → Point) (hq : ∀ i, q i ∈ disk) :
    ∃ p : Fin (n + 1) → Point, Function.Injective p ∧ (∀ i, p i ∈ disk) ∧
      shortestLength q ≤ shortestLength p :=
  exists_injective_ge_aux (n + 1) q hq (Nat.sub_le _ _)

end MO484277Proof

theorem OMA.solution : type_of% @OMA.S_mo_484277.main := by
  refine ⟨1 / 8, 10, by norm_num, by norm_num, fun n hn => ?_⟩
  rcases MO484277Proof.exists_maximizer (n := n) with ⟨p₀, hp₀_disk, hp₀_max⟩
  rcases MO484277Proof.exists_injective_ge p₀ hp₀_disk with ⟨p, hp_inj, hp_disk, hp_ge⟩
  refine ⟨p, hp_inj, hp_disk, ?_, ?_, ?_⟩
  · intro q _ hq_disk
    exact (hp₀_max q hq_disk).trans hp_ge
  · rcases MO484277Proof.exists_grid_lower_bound hn with ⟨qg, _, hqg_disk, hqg_lb⟩
    exact hqg_lb.trans ((hp₀_max qg hqg_disk).trans hp_ge)
  · exact MO484277Proof.shortestLength_le_ten_sqrt hn p hp_disk
