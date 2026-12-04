import OMAStatements.S_mo_236595
open OMA.S_mo_236595
open Filter Finset
open scoped Topology BigOperators

lemma mo236595_select (P : ℕ → ℕ → ℕ → Prop)
    (h : ∀ t N, ∃ i j, N ≤ i ∧ N ≤ j ∧ P t i j) :
    ∃ k j : ℕ → ℕ, StrictMono k ∧ StrictMono j ∧ ∀ t, P t (k t) (j t) := by
  classical
  choose i j hi hj hp using h
  let w : ℕ → ℕ × ℕ := Nat.rec (i 0 0, j 0 0) fun n z =>
    (i (n + 1) (max z.1 z.2 + 1), j (n + 1) (max z.1 z.2 + 1))
  refine ⟨fun n => (w n).1, fun n => (w n).2, ?_, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) (hi _ _)
  · apply strictMono_nat_of_lt_succ
    intro n
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right _ _)) (hj _ _)
  · intro n
    cases n
    · exact hp 0 0
    · exact hp _ _

lemma mo236595_scalar (u : ℕ → ℝ)
    (h : ∀ k j : ℕ → ℕ, StrictMono k → StrictMono j →
      Summable (fun n => (u (k n) - u (j n)) ^ 2)) :
    ∃ a : ℝ, Tendsto u atTop (𝓝 a) ∧ Summable (fun n => (u n - a) ^ 2) := by
  have hc : CauchySeq u := by
    by_contra hn
    rw [Metric.cauchySeq_iff] at hn
    push Not at hn
    obtain ⟨e, he, hb⟩ := hn
    obtain ⟨k, j, hk, hj, hjk⟩ :=
      mo236595_select (fun _ i j => e ≤ dist (u i) (u j)) (fun _ N => by
        obtain ⟨i, hi, j, hj, hij⟩ := hb N
        exact ⟨i, j, hi, hj, hij⟩)
    have hlim := (h k j hk hj).tendsto_atTop_zero
    have hz : e ^ 2 ≤ (0 : ℝ) := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun n => by
      have hh := hjk n
      rw [Real.dist_eq] at hh
      nlinarith [sq_abs (u (k n) - u (j n))])
    exact (not_le_of_gt (sq_pos_of_pos he)) hz
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a, ha, ?_⟩
  have hlim : Tendsto (fun n => (u n - a) ^ 2) atTop (𝓝 0) := by
    simpa using (ha.sub (tendsto_const_nhds (x := a))).pow 2
  obtain ⟨_, j, _, hj, hjb⟩ :=
    mo236595_select (fun t _ j => (u j - a) ^ 2 ≤ (1 / 2 : ℝ) ^ t) (fun t N => by
      have hh := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < (1 / 2 : ℝ) ^ t by positivity))
      obtain ⟨M, hM⟩ := eventually_atTop.1 hh
      exact ⟨N, max N M, le_rfl, le_max_left _ _, le_of_lt (hM _ (le_max_right _ _))⟩)
  have hg : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  have hs := ((h id j strictMono_id hj).mul_left (2 : ℝ)).add (hg.mul_left (2 : ℝ))
  refine hs.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
  dsimp
  nlinarith [hjb n, sq_nonneg ((u n - u (j n)) - (u (j n) - a))]

lemma mo236595_average (u : ℕ → ℝ) (a : ℝ)
    (h : Summable (fun i => (u i - a) ^ 2)) (n : ℕ) :
    ((n : ℝ) + 1) *
        ‖((((n : ℝ) + 1) ^ 2)⁻¹ * ∑ i ∈ range ((n + 1) ^ 2), u i) - a‖ ≤
      Real.sqrt (∑' i, (u i - a) ^ 2) := by
  let r : ℝ := (n : ℝ) + 1
  let m : ℕ := (n + 1) ^ 2
  let S : ℝ := ∑' i, (u i - a) ^ 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hm : (m : ℝ) = r ^ 2 := by simp [m, r, Nat.cast_pow, Nat.cast_add]
  have hS : 0 ≤ S := tsum_nonneg fun _ => sq_nonneg _
  have hb : ∑ i ∈ range m, (u i - a) ^ 2 ≤ S :=
    h.sum_le_tsum _ (fun i _ => sq_nonneg _)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (range m) (fun i => u i - a) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, card_range, nsmul_eq_mul] at hc
  rw [hm] at hc
  have he : (∑ i ∈ range m, (u i - a)) =
      r ^ 2 * (r⁻¹ ^ 2 * (∑ i ∈ range m, u i) - a) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_range, hm]
    field_simp
  rw [he, inv_pow] at hc
  change r * ‖(r ^ 2)⁻¹ * (∑ i ∈ range m, u i) - a‖ ≤ Real.sqrt S
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hS, mul_pow, Real.norm_eq_abs, sq_abs]
  have hd := hc.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg r))
  have hh : 0 < r ^ 2 := sq_pos_of_pos hr
  have hp : (r ^ 2 * ((r ^ 2)⁻¹ * (∑ i ∈ range m, u i) - a) ^ 2) * r ^ 2 ≤ S * r ^ 2 := by
    calc
      _ = (r ^ 2 * ((r ^ 2)⁻¹ * (∑ i ∈ range m, u i) - a)) ^ 2 := by ring
      _ ≤ _ := hd
  by_contra! hbad
  exact (not_lt_of_ge hp) (mul_lt_mul_of_pos_right hbad hh)

lemma mo236595_rate (C e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C < e * ((n : ℝ) + 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C / e)
  refine ⟨N, fun n hn => ?_⟩
  rw [mul_comm e]
  apply (div_lt_iff₀ he).mp
  have hh : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

set_option maxHeartbeats 1000000 in
lemma mo236595_complete (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] : IsWeaklyTwoSequentiallyComplete X := by
  classical
  intro x hx
  have h (f : StrongDual ℝ X) :
      ∃ b : ℝ, Tendsto (fun n => f (x n)) atTop (𝓝 b) ∧
        Summable (fun n => (f (x n) - b) ^ 2) := by
    apply mo236595_scalar
    intro k j hk hj
    simpa only [map_sub, sq_abs] using hx k j hk hj f
  choose b hb hsum using h
  let A (n : ℕ) : X :=
    ((((n : ℝ) + 1) ^ 2)⁻¹) • ∑ i ∈ range ((n + 1) ^ 2), x i
  let D (f : StrongDual ℝ X) : ℝ := Real.sqrt (∑' i, (f (x i) - b f) ^ 2)
  have havg (f : StrongDual ℝ X) (n : ℕ) :
      ((n : ℝ) + 1) * ‖f (A n) - b f‖ ≤ D f := by
    simpa only [A, D, map_smul, smul_eq_mul, map_sum] using
      mo236595_average (fun i => f (x i)) (b f) (hsum f) n
  let L := NormedSpace.inclusionInDoubleDualLi ℝ (E := X)
  let g (p : ℕ × ℕ) : StrongDual ℝ (StrongDual ℝ X) :=
    L (((min p.1 p.2 : ℕ) + 1 : ℝ) • (A p.1 - A p.2))
  have hg (f : StrongDual ℝ X) : ∃ C : ℝ, ∀ p, ‖g p f‖ ≤ C := by
    refine ⟨D f + D f, ?_⟩
    rintro ⟨n, m⟩
    let r : ℝ := (min n m : ℕ) + 1
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hn : r ≤ (n : ℝ) + 1 := by
      have hh : ((min n m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast min_le_left n m
      exact add_le_add hh le_rfl
    have hm : r ≤ (m : ℝ) + 1 := by
      have hh : ((min n m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast min_le_right n m
      exact add_le_add hh le_rfl
    change ‖f (r • (A n - A m))‖ ≤ _
    rw [map_smul, map_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    calc
      r * ‖f (A n) - f (A m)‖ =
          r * ‖(f (A n) - b f) - (f (A m) - b f)‖ := by
            rw [sub_sub_sub_cancel_right]
      _ ≤ r * (‖f (A n) - b f‖ + ‖f (A m) - b f‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr
      _ ≤ D f + D f := by
        rw [mul_add]
        exact add_le_add ((mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans (havg f n))
          ((mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans (havg f m))
  obtain ⟨C, hC⟩ := banach_steinhaus (g := g) hg
  have hc : CauchySeq A := by
    refine Metric.cauchySeq_iff.mpr (fun e he => ?_)
    obtain ⟨N, hN⟩ := mo236595_rate C e he
    refine ⟨N, fun m hm n hn => ?_⟩
    let r : ℝ := (min m n : ℕ) + 1
    have hr : 0 < r := by dsimp [r]; positivity
    have hh := hC (m, n)
    change ‖L (r • (A m - A n))‖ ≤ C at hh
    rw [L.norm_map, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.le] at hh
    rw [dist_eq_norm]
    have ht := hN (min m n) (le_min hm hn)
    by_contra! hbad
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hbad hr.le))
      (hh.trans_lt (by simpa only [r, mul_comm] using ht))
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a, fun f => ?_⟩
  have ht : Tendsto (fun n => f (A n)) atTop (𝓝 (b f)) := by
    refine Metric.tendsto_atTop.mpr (fun e he => ?_)
    obtain ⟨N, hN⟩ := mo236595_rate (D f) e he
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    by_contra! hbad
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hbad (by positivity)))
      ((havg f n).trans_lt (by simpa only [mul_comm] using hN n hn))
  have he : f a = b f := tendsto_nhds_unique (f.continuous.tendsto a |>.comp ha) ht
  simpa only [map_sub, sq_abs, he] using hsum f

theorem OMA.solution : type_of% @OMA.S_mo_236595.main := by
  exact mo236595_complete (StrongDual ℝ JamesSpace)
