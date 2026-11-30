import OMAStatements.S_mo_264161

namespace OMA.S_mo_264161.Aux

open OMA.S_mo_264161

lemma part1 (n t : ℕ) [NeZero n] (B : Finset (ZMod n)ˣ) (hB : Avoids n t B)
    (q L : ℕ) (hq : 2 ≤ q) (hqn : q.Coprime n) (hqL : q ^ L ≤ t) :
    (L + 1) * B.card ≤ n.totient := by
  classical
  set u : (ZMod n)ˣ := ZMod.unitOfCoprime q hqn with hu
  have hdisj : (Set.Pairwise (↑(Finset.range (L+1)) : Set ℕ)
      (fun i j => Disjoint (B.image (fun b => u ^ i * b)) (B.image (fun b => u ^ j * b)))) := by
    have key : ∀ i j, i < j → j ≤ L →
        Disjoint (B.image (fun b => u ^ i * b)) (B.image (fun b => u ^ j * b)) := by
      intro i j hij hjL
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 hx'
      have h1 : a = u ^ (j - i) * b := by
        have : u ^ j = u ^ i * u ^ (j - i) := by
          rw [← pow_add]; congr 1; omega
        rw [this, mul_assoc] at hab
        exact (mul_left_cancel hab).symm
      have h2 : (a : ZMod n) = ((q ^ (j - i) : ℕ) : ZMod n) * (b : ZMod n) := by
        rw [h1]; simp [hu]
      refine hB a ha b hb (q ^ (j - i)) ?_ ?_ h2
      · calc 2 ≤ q := hq
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ (j - i) := Nat.pow_le_pow_right (by omega) (by omega)
      · calc q ^ (j - i) ≤ q ^ L := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ t := hqL
    intro i hi j hj hne
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_or_gt_of_ne hne with h | h
    · exact key i j h (by omega)
    · exact (key j i h (by omega)).symm
  have hcard := Finset.card_biUnion hdisj
  have hsub : (Finset.range (L+1)).biUnion (fun i => B.image (fun b => u ^ i * b)) ⊆
      Finset.univ := Finset.subset_univ _
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.card_univ, ZMod.card_units_eq_totient] at hle
  have himg : ∀ i, (B.image (fun b => u ^ i * b)).card = B.card := fun i =>
    Finset.card_image_of_injective _ (fun x y hxy => mul_left_cancel hxy)
  simp only [himg, Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
  exact hle

open Filter Asymptotics Real in
lemma lemR : ∃ k0 : ℕ, ∀ k ≥ k0, 2 ^ (k+1) ≤ primorial (2 * k + 2) := by
  have h1 : (fun x : ℝ => Real.log (x + 1)) =o[atTop] id := by
    have := Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    refine this.trans_isBigO ?_
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    simp only [Function.comp, id, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  have h2 : (fun x : ℝ => 2 * √x * Real.log x) =o[atTop] id := by
    have hlog := isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)
    have hs : (fun x : ℝ => 2 * √x) =O[atTop] (fun x : ℝ => x ^ (1/2 : ℝ)) := by
      refine IsBigO.of_bound 2 ?_
      filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      rw [Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      simp
    have := hs.mul_isLittleO hlog
    refine this.congr' (EventuallyEq.refl _ _) ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [← Real.rpow_add hx]; norm_num
  have h3 := (h1.add h2).bound (c := Real.log 2 / 2) (by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually h3)
  refine ⟨M, fun k hk => ?_⟩
  have hm := hM (2 * k + 2) (by omega)
  have hθ := Chebyshev.theta_ge (2 * k + 2)
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at hθ
  simp only [Real.norm_eq_abs, id] at hm
  have hpos : (0:ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by positivity
  rw [abs_of_nonneg hpos] at hm
  have hle : Real.log (((2:ℕ) ^ (k + 1) : ℕ) : ℝ) ≤ Real.log ((primorial (2 * k + 2) : ℕ) : ℝ) := by
    have habs := le_abs_self (Real.log (((2 * k + 2 : ℕ) : ℝ) + 1) +
      2 * √(((2 * k + 2 : ℕ) : ℝ)) * Real.log (((2 * k + 2 : ℕ) : ℝ)))
    rw [Nat.cast_pow, Real.log_pow]
    push_cast at hθ hm habs ⊢
    nlinarith
  have := (Real.log_le_log_iff (by positivity) (by exact_mod_cast primorial_pos _)).1 hle
  exact_mod_cast this

open Filter in
lemma lemS (K : ℕ) : ∃ k1 : ℕ, ∀ k ≥ k1, 2 * K * ((2 * k + 2) ^ K + 2) ≤ 2 ^ k := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt K (r := (2:ℝ)) one_lt_two
  set C : ℕ := 2 * K * (4 ^ K + 2) + 1 with hC
  have hCpos : (0:ℝ) < (C:ℝ) := by positivity
  obtain ⟨k1, hk1⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (show (0:ℝ) < 1 / C by positivity)))
  refine ⟨max k1 1, fun k hk => ?_⟩
  have hr := hk1 k (by omega)
  have hr2 : (k:ℝ) ^ K * C < 2 ^ k := by
    rw [div_lt_div_iff₀ (by positivity) hCpos] at hr
    linarith
  have hr3 : k ^ K * C < 2 ^ k := by exact_mod_cast hr2
  have hk1' : 1 ≤ k := by omega
  have hkK : 1 ≤ k ^ K := Nat.one_le_pow _ _ (by omega)
  have hpow : (2 * k + 2) ^ K ≤ 4 ^ K * k ^ K := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) K
  calc 2 * K * ((2 * k + 2) ^ K + 2) ≤ 2 * K * (4 ^ K * k ^ K + 2 * k ^ K) := by
        gcongr; omega
    _ = (2 * K * (4 ^ K + 2)) * k ^ K := by ring
    _ ≤ C * k ^ K := by gcongr; omega
    _ ≤ 2 ^ k := by rw [mul_comm]; exact hr3.le

lemma lemQ (K : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∃ q : ℕ, q.Prime ∧ ¬ q ∣ n ∧ 2 * K * (q ^ K + 2) ≤ n := by
  obtain ⟨k0, hk0⟩ := lemR
  obtain ⟨k1, hk1⟩ := lemS K
  refine ⟨2 ^ (max k0 k1 + 1), fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by
    have : 0 < 2 ^ (max k0 k1 + 1) := by positivity
    omega
  set k := Nat.log 2 n with hk
  have hkge : max k0 k1 + 1 ≤ k := by
    rw [hk]; exact Nat.le_log_of_pow_le (by norm_num) hn
  have hnlt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hnge : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn0
  by_contra hcon
  push Not at hcon
  -- every prime ≤ 2k+2 divides n, or else violates the bound
  have hall : ∀ p ∈ Finset.filter Nat.Prime (Finset.range (2 * k + 2 + 1)), p ∣ n := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    by_contra hpn
    have := hcon p hp.2 hpn
    have h2 : 2 * K * (p ^ K + 2) ≤ 2 * K * ((2 * k + 2) ^ K + 2) := by
      gcongr; omega
    have h3 := hk1 k (by omega)
    omega
  have hdvd : primorial (2 * k + 2) ∣ n := by
    unfold primorial
    exact Finset.prod_primes_dvd n (fun p hp => (Finset.mem_filter.1 hp).2.prime) hall
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
  have := hk0 k (by omega)
  omega

end OMA.S_mo_264161.Aux

open OMA.S_mo_264161 OMA.S_mo_264161.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_264161.main := by
  refine ⟨fun n t hn _ _ B hB q L hq hqn hqL => ?_, fun K => ?_⟩
  · haveI : NeZero n := ⟨by omega⟩
    exact part1 n t B hB q L hq hqn hqL
  · obtain ⟨N, hN⟩ := lemQ K
    refine ⟨N, fun n hnN hn B ht hB => ?_⟩
    haveI : NeZero n := ⟨by omega⟩
    have hBc : B.card ≤ n.totient := by
      have := Finset.card_le_univ B
      rwa [ZMod.card_units_eq_totient] at this
    have htn : n.totient ≤ n := Nat.totient_le n
    by_cases hK : K * n.totient ≤ n
    · calc K * B.card ≤ K * n.totient := Nat.mul_le_mul_left K hBc
        _ ≤ n := hK
    · push Not at hK
      obtain ⟨q, hqp, hqn, hqb⟩ := hN n hnN
      have hcop : q.Coprime n := (Nat.Prime.coprime_iff_not_dvd hqp).2 hqn
      have hqK : q ^ K ≤ n.totient / 2 - 2 := by
        have h1 : K * (2 * (q ^ K + 2)) < K * n.totient := by
          calc K * (2 * (q ^ K + 2)) = 2 * K * (q ^ K + 2) := by ring
            _ ≤ n := hqb
            _ < K * n.totient := hK
        have h2 := lt_of_mul_lt_mul_left h1
        omega
      have := part1 n _ B hB q K hqp.two_le hcop hqK
      nlinarith
