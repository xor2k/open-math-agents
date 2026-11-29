import OMAStatements.S_mo_198866
import Mathlib

namespace OMA.P_mo_198866

open Finset Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt

open Classical in
/-- reciprocals of the primes in the residue class `b` -/
noncomputable def h {q : ℕ} (b : ZMod q) (n : ℕ) : ℝ :=
  if n.Prime ∧ (n : ZMod q) = b then 1 / (n : ℝ) else 0

lemma h_nonneg {q : ℕ} (b : ZMod q) (n : ℕ) : 0 ≤ h b n := by
  unfold h; split_ifs <;> positivity

/-- The sum of `1 / p` over the primes in an invertible residue class diverges. Derived from
Mathlib's lower bound for the von Mangoldt series of a residue class near `s = 1`. -/
lemma not_summable_h {q : ℕ} [NeZero q] {b : ZMod q} (hb : IsUnit b) : ¬ Summable (h b) := by
  intro H
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound hb
  have hG := summable_residueClass_non_primes_div b
  have hc : 0 < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := Nat.totient_pos.mpr (NeZero.pos q)
    positivity
  have hT : Tendsto (fun n => ∑ i ∈ range n, h b i) atTop (𝓝 (∑' n, h b n)) :=
    H.tendsto_sum_tsum_nat
  obtain ⟨N, hN⟩ := ((tendsto_order.1 hT).1 (∑' n, h b n - (q.totient : ℝ)⁻¹ / 2)
    (by linarith)).exists
  have hGnn : ∀ n : ℕ, 0 ≤ (if n.Prime then 0 else residueClass b n) / (n : ℝ) := by
    intro n
    refine div_nonneg ?_ (Nat.cast_nonneg n)
    split_ifs
    · exact le_rfl
    · exact residueClass_nonneg b n
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (q.totient : ℝ)⁻¹ / δ - C ≤
        (∑' n : ℕ, (if n.Prime then 0 else residueClass b n) / (n : ℝ))
          + (∑ n ∈ range N, residueClass b n) + ((q.totient : ℝ)⁻¹ / 2) / δ := by
    intro δ hδ hδ1
    have h1 := hC (x := 1 + δ) ⟨by linarith, by linarith⟩
    rw [add_sub_cancel_left] at h1
    have hu : HasSum (fun n : ℕ => if n ∈ range N then residueClass b n else 0)
        (∑ n ∈ range N, residueClass b n) := by
      have : HasSum (fun n : ℕ => if n ∈ range N then residueClass b n else 0)
          (∑ n ∈ range N, if n ∈ range N then residueClass b n else 0) :=
        hasSum_sum_of_ne_finset_zero (fun n hn => if_neg hn)
      rwa [sum_congr rfl (fun n hn => if_pos hn)] at this
    have hv : HasSum (fun n : ℕ => if n ∈ range N then h b n else 0)
        (∑ n ∈ range N, h b n) := by
      have : HasSum (fun n : ℕ => if n ∈ range N then h b n else 0)
          (∑ n ∈ range N, if n ∈ range N then h b n else 0) :=
        hasSum_sum_of_ne_finset_zero (fun n hn => if_neg hn)
      rwa [sum_congr rfl (fun n hn => if_pos hn)] at this
    have hRs := (hG.hasSum.add hu).add ((H.hasSum.sub hv).mul_left (1 / δ))
    have hdn : 0 ≤ 1 / δ := by positivity
    have pt : ∀ n : ℕ, residueClass b n / (n : ℝ) ^ (1 + δ) ≤
        (if n.Prime then 0 else residueClass b n) / (n : ℝ)
          + (if n ∈ range N then residueClass b n else 0)
          + 1 / δ * (h b n - if n ∈ range N then h b n else 0) := by
      intro n
      have hr := residueClass_nonneg b n
      have t1 := hGnn n
      have t2 : 0 ≤ (if n ∈ range N then residueClass b n else 0) := by
        split_ifs
        · exact hr
        · exact le_rfl
      have t3 : 0 ≤ h b n - (if n ∈ range N then h b n else 0) := by
        split_ifs
        · simp
        · simpa using h_nonneg b n
      have t4 := mul_nonneg hdn t3
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h0 : residueClass b 0 / ((0 : ℕ) : ℝ) ^ (1 + δ) = 0 := by
          rw [residueClass_apply_zero, zero_div]
        rw [h0]
        exact add_nonneg (add_nonneg t1 t2) t4
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hpos : (0 : ℝ) < n := by linarith
      have hpow : (n : ℝ) ≤ (n : ℝ) ^ (1 + δ) :=
        Real.self_le_rpow_of_one_le hn1 (by linarith)
      by_cases hp : n.Prime
      · by_cases hcl : (n : ZMod q) = b
        · have hre : residueClass b n = Real.log n := by
            rw [residueClass, Set.indicator_of_mem (by exact hcl)]
            exact vonMangoldt_apply_prime hp
          by_cases hlt : n ∈ range N
          · have h5 : residueClass b n / (n : ℝ) ^ (1 + δ) ≤ residueClass b n :=
              div_le_self hr (le_trans hn1 hpow)
            rw [if_pos hlt] at t2 ⊢
            linarith
          · have hh : h b n = 1 / (n : ℝ) := by
              unfold h; rw [if_pos ⟨hp, hcl⟩]
            have hlog : Real.log n ≤ (n : ℝ) ^ δ / δ :=
              Real.log_le_rpow_div (by positivity) hδ
            have hsplit : (n : ℝ) ^ (1 + δ) = n * (n : ℝ) ^ δ := by
              rw [Real.rpow_add hpos, Real.rpow_one]
            have hnd : (0 : ℝ) < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hpos δ
            have h5 : residueClass b n / (n : ℝ) ^ (1 + δ) ≤ 1 / δ * (1 / (n : ℝ)) := by
              rw [hre, hsplit, div_le_iff₀ (by positivity)]
              have e : 1 / δ * (1 / (n : ℝ)) * (n * (n : ℝ) ^ δ) = (n : ℝ) ^ δ / δ := by
                field_simp
              rw [e]; exact hlog
            simp only [if_neg hlt, sub_zero, hh] at t4 t2 ⊢
            linarith
        · have hre : residueClass b n = 0 := by
            rw [residueClass, Set.indicator_of_notMem (by exact hcl)]
          have h0 : residueClass b n / (n : ℝ) ^ (1 + δ) = 0 := by rw [hre, zero_div]
          rw [h0]
          exact add_nonneg (add_nonneg t1 t2) t4
      · have h5 : residueClass b n / (n : ℝ) ^ (1 + δ) ≤ residueClass b n / (n : ℝ) :=
          div_le_div_of_nonneg_left hr hpos hpow
        rw [if_neg hp] at t1 ⊢
        linarith
    have nn : ∀ n : ℕ, 0 ≤ residueClass b n / (n : ℝ) ^ (1 + δ) := fun n =>
      div_nonneg (residueClass_nonneg b n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hL : Summable fun n : ℕ => residueClass b n / (n : ℝ) ^ (1 + δ) :=
      Summable.of_nonneg_of_le nn pt hRs.summable
    have h2 := hL.tsum_le_tsum pt hRs.summable
    rw [hRs.tsum_eq] at h2
    have h3 : 1 / δ * (∑' n, h b n - ∑ n ∈ range N, h b n) ≤ (q.totient : ℝ)⁻¹ / 2 / δ := by
      calc 1 / δ * (∑' n, h b n - ∑ n ∈ range N, h b n)
          ≤ 1 / δ * ((q.totient : ℝ)⁻¹ / 2) := mul_le_mul_of_nonneg_left (by linarith) hdn
        _ = (q.totient : ℝ)⁻¹ / 2 / δ := by ring
    have h4 : (∑' n : ℕ, (if n.Prime then 0 else residueClass b n) / (n : ℝ)) =
        ∑' n : ℕ, (if n.Prime then 0 else residueClass b n) / (n : ℝ) := rfl
    linarith
  set c := (q.totient : ℝ)⁻¹ with hcdef
  set K := (∑' n : ℕ, (if n.Prime then 0 else residueClass b n) / (n : ℝ))
          + (∑ n ∈ range N, residueClass b n) with hK
  -- c / (2 δ) ≤ K + C for all δ in (0, 1]: impossible
  have hK0 : 0 ≤ K + C := by
    have := key 1 one_pos le_rfl
    simp only [div_one] at this
    linarith
  have hδ0 : 0 < c / (2 * (K + C + 1)) := by positivity
  have hδ1 : c / (2 * (K + C + 1)) ≤ 1 ∨ 1 < c / (2 * (K + C + 1)) := le_or_gt _ _
  rcases hδ1 with hδ1 | hδ1
  · have := key _ hδ0 hδ1
    have e1 : c / (c / (2 * (K + C + 1))) = 2 * (K + C + 1) := by field_simp
    have e2 : c / 2 / (c / (2 * (K + C + 1))) = K + C + 1 := by field_simp
    rw [e1, e2] at this
    linarith
  · have := key 1 one_pos le_rfl
    simp only [div_one] at this
    rw [lt_div_iff₀ (by positivity)] at hδ1
    linarith

/-- A finite set of primes in the class `b` with small Euler product. -/
lemma exists_small_prod {q : ℕ} [NeZero q] {b : ZMod q} (hb : IsUnit b) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ (p : ZMod q) = b) ∧
      ∏ p ∈ T, (1 - 1 / (p : ℝ)) < ε := by
  classical
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg (h_nonneg b)).1 (not_summable_h hb)
  obtain ⟨N, hN⟩ := (ht.eventually_gt_atTop (-Real.log ε)).exists
  obtain ⟨T, hTd⟩ : ∃ T : Finset ℕ,
      T = (range N).filter (fun n : ℕ => n.Prime ∧ (n : ZMod q) = b) := ⟨_, rfl⟩
  have hTm : ∀ p ∈ T, p.Prime ∧ (p : ZMod q) = b := fun p hp => by
    rw [hTd] at hp
    exact (mem_filter.1 hp).2
  refine ⟨T, hTm, ?_⟩
  have hs : ∑ n ∈ range N, h b n =
      ∑ p ∈ T, 1 / (p : ℝ) := by
    rw [hTd, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    unfold h
    exact if_congr Iff.rfl rfl rfl
  calc ∏ p ∈ T, (1 - 1 / (p : ℝ))
      ≤ ∏ p ∈ T, Real.exp (-(1 / (p : ℝ))) := by
        refine prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
        · have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (hTm p hp).1.one_le
          have : 1 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).2 h1
          linarith
        · have := Real.add_one_le_exp (-(1 / (p : ℝ)))
          linarith
    _ = Real.exp (∑ p ∈ T, (-(1 / (p : ℝ)))) := (Real.exp_sum _ _).symm
    _ < Real.exp (Real.log ε) := by
        rw [sum_neg_distrib, ← hs]
        exact Real.exp_lt_exp.2 (by linarith)
    _ = ε := Real.exp_log hε

lemma totient_prod (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ((∏ p ∈ T, p).totient : ℝ) = ((∏ p ∈ T, p : ℕ) : ℝ) * ∏ p ∈ T, (1 - 1 / (p : ℝ)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    have hpp := hT p (mem_insert_self _ _)
    have hT' : ∀ r ∈ T, r.Prime := fun r hr => hT r (mem_insert_of_mem hr)
    have hcop : Nat.Coprime p (∏ r ∈ T, r) :=
      Nat.Coprime.prod_right fun r hr =>
        (Nat.coprime_primes hpp (hT' r hr)).2 (fun e => hp (e ▸ hr))
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    rw [prod_insert hp, prod_insert hp, Nat.totient_mul hcop, Nat.totient_prime hpp,
      Nat.cast_mul, ih hT', Nat.cast_mul, Nat.cast_pred hpp.pos]
    field_simp

lemma main_gt {q : ℕ} (hq : 2 < q) (a : ℤ) (ha : Int.gcd a q = 1) :
    Tendsto (fun x : ℝ =>
      (Set.ncard {n : ℕ | n ∈ OMA.S_mo_198866.D a q ∧ (n : ℝ) ≤ x} : ℝ) / x) atTop (𝓝 0) := by
  have : NeZero q := ⟨by omega⟩
  have hu : IsUnit ((a : ZMod q)) :=
    (ZMod.coe_int_isUnit_iff_isCoprime a q).2
      (Int.isCoprime_iff_gcd_eq_one.2 (by rw [Int.gcd_comm]; exact ha))
  have hb : IsUnit (-(a : ZMod q)) := hu.neg
  have hne : (a : ZMod q) ≠ -(a : ZMod q) := by
    intro e
    have h2 : (2 : ZMod q) * a = 0 := by
      rw [two_mul]
      nth_rewrite 1 [e]
      exact neg_add_cancel _
    have h3 : (2 : ZMod q) = 0 := (hu.mul_left_eq_zero).1 h2
    have h4 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).1 (by exact_mod_cast h3)
    have := Nat.le_of_dvd (by norm_num) h4
    omega
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT, hprod⟩ := exists_small_prod hb (half_pos hε)
  have hφ := totient_prod T (fun p hp => (hT p hp).1)
  have hMpos : 0 < ∏ p ∈ T, p := prod_pos fun p hp => (hT p hp).1.pos
  have hcopM : ∀ n : ℕ, n ∈ OMA.S_mo_198866.D a q → (∏ p ∈ T, p).Coprime n := by
    rintro n ⟨hn0, hnD⟩
    refine Nat.Coprime.prod_left fun p hp => ?_
    obtain ⟨hpp, hpc⟩ := hT p hp
    rw [Nat.Prime.coprime_iff_not_dvd hpp]
    intro hdvd
    have e : ((p : ℤ) : ZMod q) = (a : ZMod q) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).2 (hnD p hpp hdvd)
    rw [Int.cast_natCast, hpc] at e
    exact hne e.symm
  generalize (∏ p ∈ T, p) = M at hφ hMpos hcopM
  refine ⟨max 1 (4 * M.totient / ε), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 4 * M.totient / ε ≤ x := le_trans (le_max_right _ _) hx
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hsub : {n : ℕ | n ∈ OMA.S_mo_198866.D a q ∧ (n : ℝ) ≤ x} ⊆
      ↑((Ico 0 (0 + (⌊x⌋₊ + 1))).filter (fun n => M.Coprime n)) := by
    rintro n ⟨hnD, hnx⟩
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ico]
    refine ⟨⟨Nat.zero_le _, ?_⟩, ?_⟩
    · have := Nat.le_floor hnx
      omega
    · exact hcopM n hnD
  have hcard := Nat.Ico_filter_coprime_le (a := M) 0 (⌊x⌋₊ + 1) hMpos.ne'
  have hle : (Set.ncard {n : ℕ | n ∈ OMA.S_mo_198866.D a q ∧ (n : ℝ) ≤ x} : ℝ) ≤
      M.totient * (x / M + 2) := by
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have h2 : (((⌊x⌋₊ + 1) / M : ℕ) : ℝ) ≤ x / M + 1 := by
      calc (((⌊x⌋₊ + 1) / M : ℕ) : ℝ) ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ) / M := Nat.cast_div_le
        _ ≤ (x + 1) / M := by
          have := Nat.floor_le (by linarith : 0 ≤ x)
          apply div_le_div_of_nonneg_right _ hMr.le
          push_cast; linarith
        _ ≤ x / M + 1 := by
          rw [add_div]
          have : 1 / (M : ℝ) ≤ 1 := (div_le_one hMr).2 (by exact_mod_cast hMpos)
          linarith
    have h3 : (Set.ncard {n : ℕ | n ∈ OMA.S_mo_198866.D a q ∧ (n : ℝ) ≤ x} : ℝ) ≤
        ((M.totient * ((⌊x⌋₊ + 1) / M + 1) : ℕ) : ℝ) := by
      exact_mod_cast h1.trans hcard
    refine h3.trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hxpos : 0 < x := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hxpos.le),
    div_lt_iff₀ hxpos]
  have e : (M.totient : ℝ) * (x / M) = x * ∏ p ∈ T, (1 - 1 / (p : ℝ)) := by
    rw [hφ]; field_simp
  have h5 : x * ∏ p ∈ T, (1 - 1 / (p : ℝ)) < x * (ε / 2) :=
    mul_lt_mul_of_pos_left hprod hxpos
  have h6 : 4 * (M.totient : ℝ) ≤ x * ε := (div_le_iff₀ hε).1 hx2
  have h7 : (M.totient : ℝ) * (x / M + 2) = (M.totient : ℝ) * (x / M) + 2 * M.totient := by ring
  linarith

lemma card_odd (n : ℕ) : #((range n).filter Odd) = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), ih]
      obtain ⟨k, rfl⟩ := h
      omega
    · rw [ih]
      obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.1 h
      omega

lemma D_two (a : ℤ) (ha : Int.gcd a ((2 : ℕ) : ℤ) = 1) (n : ℕ) :
    n ∈ OMA.S_mo_198866.D a 2 ↔ Odd n := by
  have ha1 : a % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one a with h | h
    · exfalso
      have h1 : (2 : ℤ) ∣ a := Int.dvd_of_emod_eq_zero h
      have h2 : (2 : ℤ) ∣ (Int.gcd a ((2 : ℕ) : ℤ) : ℤ) := Int.dvd_coe_gcd h1 (by norm_num)
      rw [ha] at h2
      omega
    · exact h
  constructor
  · rintro ⟨hn, hD⟩
    by_contra hodd
    have he : 2 ∣ n := (Nat.not_odd_iff_even.1 hodd).two_dvd
    have := hD 2 Nat.prime_two he
    unfold Int.ModEq at this
    omega
  · intro hodd
    refine ⟨hodd.pos, fun p hp hpn => ?_⟩
    have hpo : p % 2 = 1 := Nat.odd_iff.1 (Odd.of_dvd_nat hodd hpn)
    unfold Int.ModEq
    omega

lemma main_two (a : ℤ) (ha : Int.gcd a ((2 : ℕ) : ℤ) = 1) :
    Tendsto (fun x : ℝ =>
      (Set.ncard {n : ℕ | n ∈ OMA.S_mo_198866.D a 2 ∧ (n : ℝ) ≤ x} : ℝ) / x) atTop
      (𝓝 (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (2 / ε), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 2 / ε ≤ x := le_trans (le_max_right _ _) hx
  have hxe : 2 ≤ x * ε := (div_le_iff₀ hε).1 hx2
  have hset : {n : ℕ | n ∈ OMA.S_mo_198866.D a 2 ∧ (n : ℝ) ≤ x} =
      ↑((range (⌊x⌋₊ + 1)).filter Odd) := by
    ext n
    simp only [Set.mem_ofPred_eq, coe_filter, mem_range, D_two a ha]
    rw [← Nat.le_floor_iff (by linarith), Nat.lt_succ_iff]
    exact and_comm
  rw [hset, Set.ncard_coe_finset, card_odd, Real.dist_eq]
  have hf1 := Nat.floor_le (by linarith : 0 ≤ x)
  have hf2 := Nat.lt_floor_add_one x
  obtain ⟨c, hc⟩ : ∃ c, c = (⌊x⌋₊ + 1) / 2 := ⟨_, rfl⟩
  rw [← hc]
  have h1 : 2 * c ≤ ⌊x⌋₊ + 1 := by omega
  have h2 : ⌊x⌋₊ ≤ 2 * c := by omega
  have h1' : (2 : ℝ) * c ≤ x + 1 := by
    have : ((2 * c : ℕ) : ℝ) ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this
    linarith
  have h2' : x - 1 ≤ 2 * c := by
    have : ((⌊x⌋₊ : ℕ) : ℝ) ≤ ((2 * c : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at this
    linarith
  have e : (c : ℝ) / x - 1 / 2 = (2 * c - x) / (2 * x) := by field_simp
  rw [e, abs_lt]
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    nlinarith
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith

end OMA.P_mo_198866

theorem OMA.solution : type_of% @OMA.S_mo_198866.main := by
  intro q hq a ha
  by_cases h2 : q = 2
  · subst h2
    rw [if_pos rfl]
    exact OMA.P_mo_198866.main_two a ha
  · rw [if_neg h2]
    exact OMA.P_mo_198866.main_gt (by omega) a ha
