import OMAStatements.S_mo_460457

open OMA.S_mo_460457
open Filter Polynomial

namespace OMA.P_mo_460457

theorem eventually_geom {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (C : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ k ≥ N, C * r ^ k < ε := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul C
  rw [mul_zero] at h
  exact eventually_atTop.mp (h.eventually (gt_mem_nhds hε))

theorem padicInv_le (p : ℕ) [Fact p.Prime] {n : ℤ} (hn : n ≠ 0) :
    ‖(n : ℚ_[p])‖⁻¹ ≤ (n.natAbs : ℝ) := by
  rw [Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hn), ← zpow_neg, neg_neg,
    Padic.valuation_intCast, zpow_natCast]
  change (p : ℝ) ^ padicValNat p n.natAbs ≤ (n.natAbs : ℝ)
  exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (pow_padicValNat_dvd (p := p))

theorem primitive {p : ℕ} [Fact p.Prime] {g : ℤ → ℚ_[p]} (hg : g 0 = 0) :
    OMA.S_mo_460457.logDeriv p (fun n => g n / (n : ℚ_[p])) = g := by
  funext n
  by_cases hn : n = 0
  · simp [hn, OMA.S_mo_460457.logDeriv, hg]
  · rw [OMA.S_mo_460457.logDeriv, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hn)]

theorem daggerPrimitive {p : ℕ} [Fact p.Prime] {g : ℤ → ℚ_[p]}
    (h : IsDaggerLaurent p g) : IsDaggerLaurent p (fun n => g n / (n : ℚ_[p])) := by
  obtain ⟨C, r, hC, hr, hr', h⟩ := h
  let s := (1 + r) / 2
  let q := s / r
  have hs : r < s := by dsimp [s]; linarith
  have hq : 1 < q := (lt_div_iff₀ hr).2 (by simpa using hs)
  have hq0 : 0 < q - 1 := sub_pos.mpr hq
  refine ⟨C / (q - 1), s, div_pos hC hq0, hr.trans hs, by dsimp [s]; linarith, ?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn, (div_pos hC hq0).le]
  have hk : (n.natAbs : ℝ) ≤ q ^ n.natAbs / (q - 1) :=
    (le_div_iff₀ hq0).2 (by linarith [one_add_mul_sub_le_pow (show -1 ≤ q by linarith) n.natAbs])
  have hqr : r * q = s := by dsimp [q]; field_simp
  rw [norm_div, div_eq_mul_inv]
  calc
    _ ≤ (C * r ^ n.natAbs) * (q ^ n.natAbs / (q - 1)) :=
      mul_le_mul (h n) ((padicInv_le p hn).trans hk) (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
    _ = _ := by rw [← hqr, mul_pow]; ring

theorem tateCounter (p : ℕ) [Fact p.Prime] :
    ∃ g, IsTateLaurent p g ∧ g 0 = 0 ∧
      ¬ ∃ f, IsTateLaurent p f ∧ OMA.S_mo_460457.logDeriv p f = g := by
  classical
  let g : ℤ → ℚ_[p] := fun n => if ∃ k : ℕ, n = (p : ℤ)^k then (n : ℚ_[p]) else 0
  refine ⟨g, ?_, by simp [g], ?_⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := eventually_geom (norm_nonneg (p : ℚ_[p])) Padic.norm_p_lt_one 1 hε
    refine ⟨p ^ N, fun n hn => ?_⟩
    dsimp [g]
    split_ifs with h
    · obtain ⟨k, rfl⟩ := h
      rw [Int.natAbs_pow, Int.natAbs_natCast] at hn
      have hk : N ≤ k := (pow_le_pow_iff_right₀ (Fact.out : p.Prime).one_lt).mp hn
      simpa only [Int.cast_pow, Int.cast_natCast, norm_pow, one_mul] using hN k hk
    · simpa using hε
  · rintro ⟨f, hf, he⟩
    obtain ⟨N, hN⟩ := hf 1 zero_lt_one
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    have hlarge : N ≤ p ^ N := (N.lt_pow_self hp).le
    have hn : N ≤ ((p : ℤ)^N).natAbs := by simpa [Int.natAbs_pow] using hlarge
    have heN := congrFun he ((p : ℤ)^N)
    simp only [OMA.S_mo_460457.logDeriv, g, if_pos (show ∃ k : ℕ, (p : ℤ)^N = (p : ℤ)^k from ⟨N, rfl⟩)] at heN
    have hne : (((p : ℤ)^N : ℤ) : ℚ_[p]) ≠ 0 :=
      Int.cast_ne_zero.mpr (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
    have hfN : f ((p : ℤ)^N) = 1 := mul_left_cancel₀ hne (heN.trans (mul_one _).symm)
    simpa [hfN] using hN _ hn

theorem ellipticDerivative {K : Type} [Field K] (a b : K) :
    (ellipticPoly a b).derivative = C (3 : K) * X ^ 2 + C a := by
  simp [ellipticPoly, derivative_add, derivative_mul, derivative_X_pow, C_ofNat] <;> norm_num

theorem diffCoeff {K : Type} [Field K] (a b : K) (Q : K[X]) {n : ℕ} (h : Q.natDegree ≤ n) :
    (ellipticDiff a b Q).coeff (n + 2) = Q.coeff n * ((n : K) + 2⁻¹ * 3) := by
  have hex : ellipticDiff a b Q = Q.derivative * X^3 + C a * (Q.derivative * X) +
      C b * Q.derivative + C ((2 : K)⁻¹ * 3) * (Q * X^2) + C (2⁻¹ * a) * Q := by
    rw [ellipticDiff, ellipticDerivative]
    simp only [ellipticPoly, map_mul]
    ring
  have hz (k : ℕ) (hk : n < k) : Q.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (h.trans_lt hk)
  rw [hex]
  simp only [coeff_add, coeff_C_mul, coeff_mul_X_pow', coeff_mul_X, coeff_derivative, hz (n+2) (by omega),
    hz (n+3) (by omega), show n+2-1+1 = n+2 by omega, show n+2-2 = n by omega,
    show 2 ≤ n+2 by omega, if_true, zero_mul, mul_zero, add_zero]
  cases n with
  | zero => simp; ring
  | succ n =>
    rw [if_pos (by omega), show n.succ+2-3 = n by omega]
    simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    ring

theorem diffAdd {K : Type} [Field K] (a b : K) (Q R : K[X]) :
    ellipticDiff a b (Q + R) = ellipticDiff a b Q + ellipticDiff a b R := by
  simp only [ellipticDiff, derivative_add]; ring

theorem diffSub {K : Type} [Field K] (a b : K) (Q R : K[X]) :
    ellipticDiff a b (Q - R) = ellipticDiff a b Q - ellipticDiff a b R := by
  simp only [ellipticDiff, derivative_sub]; ring

theorem normalForm {K : Type} [Field K] [CharZero K] (a b : K) (P : K[X]) :
    ∃! t : K × K × K[X], P = C t.1 + C t.2.1 * X + ellipticDiff a b t.2.2 := by
  have hne (n : ℕ) : (n : K) + 2⁻¹ * 3 ≠ 0 := by
    intro h
    have h2 : (2 : K) ≠ 0 := by norm_num
    field_simp at h
    have hn : ((n * 2 + 3 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact hn (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_zero] using h)
  have hex (S : K[X]) : ∃ u v T, S = C u + C v * X + ellipticDiff a b T := by
    induction S using (measure (fun S : K[X] => S.natDegree)).wf.induction with
    | h S ih =>
      by_cases hl : S.natDegree < 2
      · refine ⟨S.coeff 0, S.coeff 1, 0, ?_⟩
        simpa [Finset.sum_range_succ, ellipticDiff] using S.as_sum_range_C_mul_X_pow' hl
      · let n := S.natDegree - 2
        have hd : n + 2 = S.natDegree := by dsimp [n]; omega
        let T := C (S.coeff (n+2) / ((n : K) + 2⁻¹ * 3)) * X ^ n
        have hT : T.natDegree ≤ n := natDegree_C_mul_X_pow_le _ _
        have hs : (S - ellipticDiff a b T).natDegree < S.natDegree := by
          rw [← hd, Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
          intro k hk
          have hn : n ≤ k - 2 := by omega
          have hk' : k - 2 + 2 = k := by omega
          rw [coeff_sub, ← hk', diffCoeff a b T (hT.trans hn)]
          by_cases he : k = n+2
          · subst k
            simp [T, coeff_C_mul_X_pow, div_mul_cancel₀ _ (hne n)]
          · rw [coeff_eq_zero_of_natDegree_lt (show S.natDegree < k-2+2 by omega),
              coeff_eq_zero_of_natDegree_lt (show T.natDegree < k-2 by omega)]
            ring
        obtain ⟨u, v, U, hU⟩ := ih _ hs
        exact ⟨u, v, U+T, by rw [diffAdd]; linear_combination hU⟩
  obtain ⟨u, v, Q, hQ⟩ := hex P
  refine ⟨⟨u,v,Q⟩, hQ, ?_⟩
  rintro ⟨x,y,R⟩ hR
  change P = C x + C y * X + ellipticDiff a b R at hR
  have hh : ellipticDiff a b (R-Q) = C (u-x) + C (v-y) * X := by
    rw [diffSub, map_sub, map_sub]; linear_combination hQ - hR
  have he : R-Q = 0 := by
    by_contra hn
    have hc := congrArg (fun S : K[X] => S.coeff ((R-Q).natDegree+2)) hh
    rw [diffCoeff a b _ le_rfl, coeff_natDegree] at hc
    simp [coeff_add, coeff_C_mul, coeff_C, coeff_X, show (R-Q).natDegree+2 ≠ 0 by omega,
      show (R-Q).natDegree+2 ≠ 1 by omega, show 1 ≠ (R-Q).natDegree+2 by omega,
      show 0 ≠ (R-Q).natDegree+2 by omega] at hc
    exact hne _ (hc.resolve_left hn)
  have hR' := sub_eq_zero.mp he
  rw [hR', sub_self, ellipticDiff, derivative_zero, zero_mul, mul_zero, zero_mul, zero_add] at hh
  have hu := congrArg (fun S : K[X] => S.coeff 0) hh
  have hv := congrArg (fun S : K[X] => S.coeff 1) hh
  simp [coeff_add, coeff_C_mul] at hu hv
  exact Prod.ext (sub_eq_zero.mp hu.symm).symm (Prod.ext (sub_eq_zero.mp hv.symm).symm hR')

end OMA.P_mo_460457

open OMA.P_mo_460457

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_460457.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, tateCounter p⟩
    · rintro a ⟨N, hN⟩
      let M := ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖a n‖
      have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      have hC : 0 < (1+M)/(1/2 : ℝ)^N := by positivity
      refine ⟨(1+M)/(1/2 : ℝ)^N, 1/2, hC, by norm_num, by norm_num, ?_⟩
      intro n
      by_cases hn : N ≤ n.natAbs
      · rw [hN n hn, norm_zero]; positivity
      · have hm : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
          rw [Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs]
          exact_mod_cast (show n.natAbs ≤ N by omega)
        have hb : ‖a n‖ ≤ M := Finset.single_le_sum (fun _ _ => norm_nonneg _) hm
        calc
          _ ≤ 1 + M := by linarith
          _ = (1+M)/(1/2 : ℝ)^N * (1/2)^N := (div_mul_cancel₀ _ (by positivity)).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hC.le
    · rintro a ⟨C,r,_,hr,hr',h⟩ ε hε
      obtain ⟨N,hN⟩ := eventually_geom hr.le hr' C hε
      exact ⟨N, fun n hn => (h n).trans_lt (hN _ hn)⟩
    · rintro a ⟨N,hN⟩
      exact ⟨N, fun n hn => by simp [OMA.S_mo_460457.logDeriv, hN n hn]⟩
    · rintro a ⟨C,r,hC,hr,hr',h⟩
      exact ⟨C,r,hC,hr,hr',fun n => by
        rw [OMA.S_mo_460457.logDeriv, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one n)).trans (h n)⟩
    · rintro g ⟨N,hN⟩
      constructor
      · intro hg
        exact ⟨_, ⟨N, fun n hn => by simp [hN n hn]⟩, primitive hg⟩
      · rintro ⟨f,_,hf⟩; rw [← hf]; simp [OMA.S_mo_460457.logDeriv]
    · intro g h
      constructor
      · exact fun hg => ⟨_, daggerPrimitive h, primitive hg⟩
      · rintro ⟨f,_,hf⟩; rw [← hf]; simp [OMA.S_mo_460457.logDeriv]
    · intro g h
      let z : ℤ → ℚ_[p] := fun n => if n = 0 then 0 else g n
      have hz : IsDaggerLaurent p z := by
        obtain ⟨C,r,hC,hr,hr',h⟩ := h
        refine ⟨C,r,hC,hr,hr',fun n => ?_⟩
        dsimp [z]
        split_ifs
        · simpa using (show 0 ≤ C*r^n.natAbs by positivity)
        · exact h n
      refine ⟨(fun n => if n = 0 then g 0 else 0), _, ⟨1, fun n hn => ?_⟩,
        daggerPrimitive hz, fun n => ?_, by simp⟩
      · have : n ≠ 0 := by rintro rfl; simp at hn
        simp [this]
      · rw [congrFun (primitive (g := z) (by simp [z])) n]
        by_cases hn : n = 0 <;> simp [z, hn]
  · intro K _ _ a b
    refine ⟨?_, normalForm a b⟩
    rw [ellipticDerivative]
    simp only [ellipticPoly, map_add, map_mul, map_pow, map_natCast, C_ofNat]
    ring
  · intro K _ HB HG HT HB' HG' HT' _ _ _ _ _ _ _ _ _ _ _ _
      i q i' q' fB fG fT hi hq he hi' hq' he' hB hT hbijB hbijT
    constructor
    · apply (injective_iff_map_eq_zero fG).2
      intro x hx
      have hqx : q x = 0 := hbijT.1 (by rw [← hT, hx, map_zero, map_zero])
      obtain ⟨b,rfl⟩ := (he x).1 hqx
      have hb : fB b = 0 := hi' (by rw [← hB, hx, map_zero])
      rw [show b = 0 from hbijB.1 (by rw [hb, map_zero]), map_zero]
    · intro y
      obtain ⟨t,ht⟩ := hbijT.2 (q' y)
      obtain ⟨x,hx⟩ := hq t
      obtain ⟨b,hb⟩ := (he' (y - fG x)).1 (by rw [map_sub, hT, hx, ht, sub_self])
      obtain ⟨a,ha⟩ := hbijB.2 b
      refine ⟨i a + x, ?_⟩
      rw [map_add, hB, ha, hb, sub_add_cancel]
