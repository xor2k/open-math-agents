import OMAStatements.S_mo_480365

/-!
Rankin's bound controls the total length of the covering by counting pairs of smooth integers.
Products of distinct primes give the lower bound needed to find two smooth integers whose
logarithms lie in the same interval of width half the approximation radius.
-/

namespace OMA.P_mo_480365

open Filter Finset MeasureTheory Real
open OMA.S_mo_480365
open scoped Topology

noncomputable section

private def smooths (x : ℕ) (y : ℝ) : Finset ℕ := x.smoothNumbersUpTo (⌊y⌋₊ + 1)

private lemma mem_smooths {x n : ℕ} {y : ℝ} :
    n ∈ smooths x y ↔ n ≤ x ∧ IsSmooth y n := by
  rw [smooths, Nat.mem_smoothNumbersUpTo, Nat.mem_smoothNumbers_iff_forall_le]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hn, hs⟩
    refine ⟨Nat.pos_of_ne_zero hn, fun p hp hpn => ?_⟩
    exact (Nat.le_floor_iff' hp.ne_zero).mp
      (Nat.le_of_lt_succ (hs p (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpn) hp hpn))
  · rintro ⟨hn, hs⟩
    exact ⟨hn.ne', fun p _ hp hpn =>
      Nat.lt_succ_of_le ((Nat.le_floor_iff' hp.ne_zero).mpr (hs p hp hpn))⟩

private def eulerProduct (N : ℕ) (σ : ℝ) : ℝ :=
  ∏ p ∈ N.primesLE, (1 - (p : ℝ) ^ (-σ))⁻¹

private def natPowerHom (σ : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-σ)
  map_one' := by simp
  map_mul' a b := by
    simp only [Nat.cast_mul]
    exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

-- The finite Euler product and Rankin estimate use Erdos687.erdos_687.variants.fgkmt.R1.H2.
private lemma sum_smooth_le_eulerProduct {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n ∈ (N + 1).smoothNumbers) :
    (∑ n ∈ S, (n : ℝ) ^ (-σ)) ≤ eulerProduct N σ := by
  classical
  have hprime {p : ℕ} (hp : p.Prime) : ‖natPowerHom σ p‖ < 1 := by
    change ‖(p : ℝ) ^ (-σ)‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hσ)
  have hsum :=
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := natPowerHom σ) hprime (N + 1)).2
  rw [← Finset.sum_subtype_of_mem _ hS]
  exact sum_le_hasSum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hsum

private lemma smooth_count_rankin (x : ℕ) (y : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ((smooths x y).card : ℝ) ≤ (x : ℝ) ^ σ * eulerProduct ⌊y⌋₊ σ := by
  have hsum := sum_smooth_le_eulerProduct (N := ⌊y⌋₊) hσ (smooths x y)
    (fun _ hn => (Nat.mem_smoothNumbersUpTo.mp hn).2)
  have hpoint (n : ℕ) (hn : n ∈ smooths x y) : (1 : ℝ) ≤ (x : ℝ) ^ σ * (n : ℝ) ^ (-σ) := by
    have hn' := mem_smooths.mp hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'.2.1
    have hnx : (n : ℝ) ≤ x := by exact_mod_cast hn'.1
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hn0 σ)).mpr
      (by simpa only [one_mul] using Real.rpow_le_rpow hn0.le hnx hσ.le)
  calc
    ((smooths x y).card : ℝ) = ∑ _n ∈ smooths x y, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ smooths x y, (x : ℝ) ^ σ * (n : ℝ) ^ (-σ) := Finset.sum_le_sum hpoint
    _ = (x : ℝ) ^ σ * ∑ n ∈ smooths x y, (n : ℝ) ^ (-σ) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (Nat.cast_nonneg x) σ)

private lemma euler_factor_le_exp {σ p : ℝ} (hσ : 0 < σ) (hp : 2 ≤ p) :
    (1 - p ^ (-σ))⁻¹ ≤ exp ((1 - (2 : ℝ) ^ (-σ))⁻¹ * p ^ (-σ)) := by
  let u := p ^ (-σ)
  let v := (2 : ℝ) ^ (-σ)
  have hu : 0 ≤ u := rpow_nonneg (by linarith) _
  have huv : u ≤ v := rpow_le_rpow_of_nonpos (by norm_num) hp (by linarith)
  have hv : v < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hd : 0 < 1 - u := by linarith
  change (1 - u)⁻¹ ≤ exp ((1 - v)⁻¹ * u)
  calc
    (1 - u)⁻¹ = u / (1 - u) + 1 := by field_simp; ring
    _ ≤ u / (1 - v) + 1 := by gcongr
    _ = (1 - v)⁻¹ * u + 1 := by ring
    _ ≤ _ := add_one_le_exp _

-- A convergent power sum bounds the logarithm of the Euler product.
private lemma eulerProduct_le_exp {σ e : ℝ} (hσ : 0 < σ) (he : 0 < e)
    (hse : 1 < σ + e) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : ℝ, 0 ≤ y → eulerProduct ⌊y⌋₊ σ ≤ exp (C * y ^ e) := by
  let w (n : ℕ) := (n : ℝ) ^ (-(σ + e))
  let D := (1 - (2 : ℝ) ^ (-σ))⁻¹
  have hw (n : ℕ) : 0 ≤ w n := rpow_nonneg (Nat.cast_nonneg _) _
  have hD : 0 ≤ D := inv_nonneg.mpr (sub_nonneg.mpr
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)).le)
  have hs : Summable w := Real.summable_nat_rpow.mpr (by linarith)
  refine ⟨D * (∑' n : ℕ, w n), mul_nonneg hD (tsum_nonneg hw), ?_⟩
  intro y hy
  let P := (⌊y⌋₊ : ℕ).primesLE
  have hprime (p : ℕ) (hp : p ∈ P) : (2 : ℝ) ≤ p := by
    exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
  have hsum : (∑ p ∈ P, (p : ℝ) ^ (-σ)) ≤ (∑' n : ℕ, w n) * y ^ e := by
    calc
      _ ≤ ∑ p ∈ P, w p * y ^ e := by
        apply Finset.sum_le_sum
        intro p hp
        have hp0 : 0 < (p : ℝ) := by have := hprime p hp; linarith
        have hpy : (p : ℝ) ≤ y := (Nat.le_floor_iff hy).mp (Nat.mem_primesLE.mp hp).1
        calc
          (p : ℝ) ^ (-σ) = w p * (p : ℝ) ^ e := by
            dsimp only [w]
            rw [← rpow_add hp0, show -(σ + e) + e = -σ by ring]
          _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow hp0.le hpy he.le) (hw p)
      _ = (∑ p ∈ P, w p) * y ^ e := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hs.sum_le_tsum P (fun n _ => hw n))
        (rpow_nonneg hy e)
  calc
    eulerProduct ⌊y⌋₊ σ ≤ ∏ p ∈ P, exp (D * (p : ℝ) ^ (-σ)) := by
      apply Finset.prod_le_prod
      · intro p hp
        exact inv_nonneg.mpr (sub_nonneg.mpr
          (rpow_lt_one_of_one_lt_of_neg (by linarith [hprime p hp]) (by linarith)).le)
      · exact fun p hp => euler_factor_le_exp hσ (hprime p hp)
    _ = exp (D * ∑ p ∈ P, (p : ℝ) ^ (-σ)) := by rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ _ := exp_le_exp.mpr (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum hD)

private lemma tendsto_log_nat : Tendsto (fun n : ℕ => log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma eventually_smooth_count_upper {a : ℝ} (ha : 1 < a) (ha' : a < 200 / 199) :
    ∃ b : ℝ, b < 1 / 200 ∧ ∀ᶠ x : ℕ in atTop,
      ((smooths x (log x ^ a)).card : ℝ) ≤ (x : ℝ) ^ b := by
  have ha0 : 0 < a := by linarith
  have hthreshold : 1 - 1 / a < (1 / 200 : ℝ) := by
    have : (199 / 200 : ℝ) < 1 / a := (lt_div_iff₀ ha0).mpr (by linarith)
    linarith
  obtain ⟨σ, hσlo, hσhi⟩ := exists_between hthreshold
  have hσ : 0 < σ := by linarith [(div_lt_one ha0).mpr ha]
  obtain ⟨b, hbσ, hb⟩ := exists_between hσhi
  obtain ⟨e, helo, hehi⟩ := exists_between (show 1 - σ < 1 / a by linarith)
  have he : 0 < e := by linarith
  obtain ⟨C, _, hproduct⟩ := eulerProduct_le_exp hσ he (by linarith : 1 < σ + e)
  have hgap : 0 < 1 - a * e := by linarith [(lt_div_iff₀ ha0).mp hehi]
  have htend := (tendsto_rpow_atTop hgap).const_mul_atTop (sub_pos.mpr hbσ)
  have hcost : ∀ᶠ t : ℝ in atTop, C ≤ (b - σ) * t ^ (1 - a * e) :=
    htend.eventually (eventually_ge_atTop C)
  refine ⟨b, hb, ?_⟩
  filter_upwards [tendsto_log_nat.eventually hcost,
    tendsto_log_nat.eventually (eventually_ge_atTop (1 : ℝ)), eventually_ge_atTop (1 : ℕ)]
    with x hcostx ht hx
  change C ≤ (b - σ) * log x ^ (1 - a * e) at hcostx
  have ht0 : 0 < log x := by linarith
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hexp : C * (log x ^ a) ^ e ≤ (b - σ) * log x := by
    rw [← rpow_mul ht0.le]
    have h := mul_le_mul_of_nonneg_right hcostx (rpow_nonneg ht0.le (a * e))
    rwa [mul_assoc, ← rpow_add ht0, show 1 - a * e + a * e = 1 by ring, rpow_one] at h
  have hy : 0 ≤ log x ^ a := rpow_nonneg ht0.le a
  calc
    _ ≤ (x : ℝ) ^ σ * eulerProduct ⌊log x ^ a⌋₊ σ := smooth_count_rankin x _ hσ
    _ ≤ (x : ℝ) ^ σ * exp ((b - σ) * log x) := by
      exact mul_le_mul_of_nonneg_left ((hproduct _ hy).trans (exp_le_exp.mpr hexp))
        (rpow_nonneg hx0.le σ)
    _ = (x : ℝ) ^ b := by
      simp only [rpow_def_of_pos hx0, ← exp_add]
      congr 1
      ring

private lemma volume_covered_le (x : ℕ) (y : ℝ) :
    volume (Covered x y) ≤
      ENNReal.ofReal (2 * approximationRadius x * ((smooths x y).card : ℝ) ^ 2) := by
  let S := (smooths x y) ×ˢ (smooths x y)
  let r := approximationRadius x
  let I (p : ℕ × ℕ) : Set ℝ := Set.Icc ((p.1 : ℝ) / p.2 - r) ((p.1 : ℝ) / p.2 + r)
  have hsub : Covered x y ⊆ ⋃ p ∈ S, I p := by
    intro t ht
    obtain ⟨_, q, ⟨hq, _⟩, ht⟩ := ht
    obtain ⟨a, b, ha, hb, hsa, hsb, rfl⟩ := hq
    have hab : (a, b) ∈ S := mem_product.mpr
      ⟨mem_smooths.mpr ⟨ha, hsa⟩, mem_smooths.mpr ⟨hb, hsb⟩⟩
    refine Set.mem_iUnion.mpr ⟨(a, b), Set.mem_iUnion.mpr ⟨hab, ?_⟩⟩
    have ht' : |t - (a : ℝ) / b| ≤ r := ht
    obtain ⟨hlo, hhi⟩ := abs_le.mp ht'
    exact ⟨by dsimp [I]; linarith, by dsimp [I]; linarith⟩
  have hvolume (p : ℕ × ℕ) : volume (I p) = ENNReal.ofReal (2 * r) := by
    dsimp only [I]
    rw [Real.volume_Icc]
    congr 1
    ring
  calc
    volume (Covered x y) ≤ volume (⋃ p ∈ S, I p) := measure_mono hsub
    _ ≤ ∑ p ∈ S, volume (I p) := measure_biUnion_finset_le S I
    _ = _ := by
      simp only [hvolume, Finset.sum_const, nsmul_eq_mul, S, card_product]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul]
      congr 1
      change _ = 2 * r * _
      ring

private lemma covering {a : ℝ} (ha : 1 < a) (ha' : a < 200 / 199) :
    Tendsto (fun x : ℕ => volume (Covered x (log x ^ a))) atTop (𝓝 0) := by
  obtain ⟨b, hb, hcount⟩ := eventually_smooth_count_upper ha ha'
  have hneg : 0 < 1 / 100 - 2 * b := by linarith
  have hr : Tendsto (fun x : ℕ => (x : ℝ) ^ (-(1 / 100 - 2 * b))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hneg).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun x : ℕ => 2 * (x : ℝ) ^ (2 * b - 1 / 100)) atTop (𝓝 0) := by
    simpa only [neg_sub, mul_zero] using hr.const_mul (2 : ℝ)
  have hlim' := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_zero] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hcount, eventually_ge_atTop (1 : ℕ)] with x hs hx
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  refine (volume_covered_le x _).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ 2 * approximationRadius x * ((x : ℝ) ^ b) ^ 2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2)
        (mul_nonneg (by norm_num) (rpow_nonneg hx0.le _))
    _ = 2 * (x : ℝ) ^ (2 * b - 1 / 100) := by
      rw [approximationRadius, sq, ← rpow_add hx0, mul_assoc, ← rpow_add hx0]
      rw [show -1 / 100 + (b + b) = 2 * b - 1 / 100 by ring]

private lemma eventually_log_le_mul {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, log t ≤ c * t := by
  filter_upwards [isLittleO_log_id_atTop.bound hc, eventually_ge_atTop (0 : ℝ)] with t h ht
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg ht] at h
  exact (le_abs_self (log t)).trans h

-- The Chebyshev estimate follows the argument of
-- Erdos5.erdos_5.variants.hildebrand_maier.R1.H1.R1.H2, using ψ directly.
private lemma eventually_primes_lower : ∀ᶠ y : ℝ in atTop,
    y / 2 ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) * log y := by
  filter_upwards [eventually_log_le_mul (show (0 : ℝ) < 1 / 16 by norm_num),
    eventually_ge_atTop (32 : ℝ)] with y hlog hy
  have hy0 : 0 < y := by linarith
  have hlogadd : log (y + 2) ≤ log 2 + log y := by
    rw [← log_mul (by norm_num) hy0.ne']
    exact log_le_log (by linarith) (by linarith)
  have hpsi := Chebyshev.psi_ge' hy0.le
  have hpi := Chebyshev.psi_le_primeCounting_mul_log' y
  have hprod := mul_le_mul_of_nonneg_left
    (show (2 / 3 : ℝ) ≤ log 2 by linarith [log_two_gt_d9]) (show 0 ≤ y - 1 by linarith)
  linarith [log_two_lt_d9]

-- Products of distinct primes are recovered from their prime factors,
-- as in Erdos968.erdos_968.variants.infinite_decreasingTriples.
private lemma choose_primes_le_smooths {x k : ℕ} {y : ℝ} (hy : 0 ≤ y) (hk : y ^ k ≤ x) :
    (Nat.primeCounting ⌊y⌋₊).choose k ≤ (smooths x y).card := by
  let P := (⌊y⌋₊ : ℕ).primesLE
  have hprime (s : Finset ℕ) (hs : s ∈ P.powersetCard k) (p : ℕ) (hp : p ∈ s) : p.Prime :=
    Nat.prime_of_mem_primesLE ((mem_powersetCard.mp hs).1 hp)
  rw [← Nat.primesLE_card_eq_primeCounting, ← card_powersetCard]
  change (P.powersetCard k).card ≤ (smooths x y).card
  apply card_le_card_of_injOn (fun s : Finset ℕ => ∏ p ∈ s, p)
  · intro s hs
    have hs' := mem_powersetCard.mp hs
    have hpos : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (hprime s hs p hp).pos
    have hp_le (p : ℕ) (hp : p ∈ s) : (p : ℝ) ≤ y :=
      (Nat.le_floor_iff hy).mp (Nat.le_of_mem_primesLE (hs'.1 hp))
    have hprod : (∏ p ∈ s, (p : ℝ)) ≤ y ^ k := by
      calc
        _ ≤ ∏ _p ∈ s, y := Finset.prod_le_prod (fun p _ => Nat.cast_nonneg p) hp_le
        _ = _ := by rw [Finset.prod_const, hs'.2]
    have hle : (∏ p ∈ s, p) ≤ x := by
      have h := hprod.trans hk
      rw [← Nat.cast_prod] at h
      exact_mod_cast h
    refine mem_smooths.mpr ⟨hle, hpos, fun p hp hpdvd => ?_⟩
    have hp' : p ∈ (∏ q ∈ s, q).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hpos.ne'⟩
    rw [Nat.primeFactors_prod (hprime s hs)] at hp'
    exact hp_le p hp'
  · intro s hs t ht heq
    simpa only [Nat.primeFactors_prod (hprime s hs), Nat.primeFactors_prod (hprime t ht)]
      using congrArg Nat.primeFactors heq

private lemma pow_le_choose_of_mul {m k : ℕ} {z : ℝ} (hz : 1 ≤ z)
    (h : 2 * (k : ℝ) * z ≤ m) : z ^ k ≤ (m.choose k : ℝ) := by
  have hkz : (k : ℝ) ≤ (k : ℝ) * z := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hkm : k ≤ m := by exact_mod_cast (show (k : ℝ) ≤ m by linarith)
  have hle : (k : ℝ) * z ≤ ((m + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ m + 1), Nat.cast_add, Nat.cast_one]
    linarith
  have hf : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast k.factorial_le_pow
  have hmul : z ^ k * k.factorial ≤ (((m + 1 - k : ℕ) : ℝ)) ^ k := by
    calc
      _ ≤ z ^ k * (k : ℝ) ^ k := mul_le_mul_of_nonneg_left hf (pow_nonneg (by linarith) _)
      _ = ((k : ℝ) * z) ^ k := by rw [mul_comm (k : ℝ) z, mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg k) (by linarith)) hle _
  exact ((le_div_iff₀ (by exact_mod_cast k.factorial_pos)).mpr hmul).trans (Nat.pow_le_choose k m)

private lemma eventually_smooth_count_lower {a b : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hab : a * b < a - 1) : ∀ᶠ x : ℕ in atTop,
      (x : ℝ) ^ b ≤ ((smooths x (log x ^ a)).card : ℝ) := by
  obtain ⟨d, hdlo, hdhi⟩ := exists_between hab
  have ha0 : 0 < a := by linarith
  have hd : 0 < d := (mul_pos ha0 hb).trans hdlo
  have hgap : 0 < d / a - b := by
    apply sub_pos.mpr
    exact (lt_div_iff₀ ha0).mpr (by simpa only [mul_comm] using hdlo)
  have hdom := (tendsto_rpow_atTop (sub_pos.mpr hdhi)).eventually (eventually_ge_atTop (4 : ℝ))
  have hprimes := (tendsto_rpow_atTop ha0).eventually eventually_primes_lower
  have hslow := eventually_log_le_mul (div_pos hgap hd)
  filter_upwards [tendsto_log_nat.eventually hdom, tendsto_log_nat.eventually hprimes,
    tendsto_log_nat.eventually hslow, tendsto_log_nat.eventually (eventually_gt_atTop (1 : ℝ)),
    eventually_ge_atTop (1 : ℕ)] with x hdomx hπ hslowx ht hx
  let t := log x
  let y := t ^ a
  let k := ⌊t / log y⌋₊
  let m := Nat.primeCounting ⌊y⌋₊
  change 1 < t at ht
  change 4 ≤ t ^ (a - 1 - d) at hdomx
  change y / 2 ≤ (m : ℝ) * log y at hπ
  change log t ≤ (d / a - b) / d * t at hslowx
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have ht0 : 0 < t := by linarith
  have hy0 : 0 < y := rpow_pos_of_pos ht0 _
  have hlogy_eq : log y = a * log t := log_rpow ht0 a
  have hlogy : 0 < log y := hlogy_eq ▸ mul_pos ha0 (log_pos ht)
  have hk_upper : (k : ℝ) * log y ≤ t :=
    (le_div_iff₀ hlogy).mp (Nat.floor_le (div_nonneg ht0.le hlogy.le))
  have hk_lower : t < ((k : ℝ) + 1) * log y :=
    (div_lt_iff₀ hlogy).mp (Nat.lt_floor_add_one (t / log y))
  have hsize : y ^ k ≤ (x : ℝ) := by
    apply (log_le_log_iff (pow_pos hy0 _) hx0).mp
    rw [log_pow]
    exact hk_upper
  have hdom' : 4 * (t ^ d * t) ≤ y := by
    have h := mul_le_mul_of_nonneg_right hdomx (rpow_nonneg ht0.le (d + 1))
    rw [← rpow_add ht0, show a - 1 - d + (d + 1) = a by ring, rpow_add ht0, rpow_one] at h
    exact h
  have hprime : 2 * (k : ℝ) * t ^ d ≤ m := by
    apply (mul_le_mul_iff_left₀ hlogy).mp
    calc
      2 * (k : ℝ) * t ^ d * log y = (2 * t ^ d) * ((k : ℝ) * log y) := by ring
      _ ≤ (2 * t ^ d) * t := mul_le_mul_of_nonneg_left hk_upper (by positivity)
      _ ≤ y / 2 := by linarith only [hdom']
      _ ≤ (m : ℝ) * log y := hπ
  have hslow' : d * log t ≤ (d / a - b) * t := by
    rw [mul_comm d (log t)]
    apply (le_div_iff₀ hd).mp
    simpa only [div_mul_eq_mul_div₀] using hslowx
  have hfloorLog : t / a < ((k : ℝ) + 1) * log t := by
    apply (div_lt_iff₀ ha0).mpr
    rw [hlogy_eq] at hk_lower
    linarith only [hk_lower]
  have hlower : (d / a) * t < ((k : ℝ) + 1) * (d * log t) := by
    calc
      (d / a) * t = (t / a) * d := by ring
      _ < (((k : ℝ) + 1) * log t) * d := mul_lt_mul_of_pos_right hfloorLog hd
      _ = _ := by ring
  have hpower : (x : ℝ) ^ b ≤ (t ^ d) ^ k := by
    apply (log_le_log_iff (rpow_pos_of_pos hx0 _) (pow_pos (rpow_pos_of_pos ht0 _) _)).mp
    rw [log_rpow hx0, log_pow, log_rpow ht0]
    change b * t ≤ (k : ℝ) * (d * log t)
    linarith only [hlower, hslow']
  calc
    (x : ℝ) ^ b ≤ (t ^ d) ^ k := hpower
    _ ≤ (m.choose k : ℝ) := pow_le_choose_of_mul (one_le_rpow ht.le hd.le) hprime
    _ ≤ _ := by exact_mod_cast choose_primes_le_smooths hy0.le hsize

-- Will Sawin's pigeonhole observation in mo-480365 and the logarithmic spacing argument
-- of Noam Elkies in mo-202316 give a quotient close to one.
private lemma quotient_of_many_smooths {x : ℕ} {y r : ℝ} (hx : 1 ≤ x) (hr : 0 < r)
    (hr₁ : r ≤ 1) (hcount : 2 * log x / r + 1 < ((smooths x y).card : ℝ)) :
    ∃ q ∈ Quotients x y ∩ Set.Icc (1 / 2 : ℝ) 2, 1 < q ∧ q - 1 < r := by
  let f (n : ℕ) := ⌊2 * log n / r⌋₊
  let B := Finset.range (f x + 1)
  have hmaps : Set.MapsTo f (smooths x y : Set ℕ) B := by
    intro n hn
    obtain ⟨hnx, hns, _⟩ := mem_smooths.mp hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hns
    have hlog := log_le_log hn0 (show (n : ℝ) ≤ x by exact_mod_cast hnx)
    refine mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ?_))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) hr.le
  have hB : (B.card : ℝ) ≤ 2 * log x / r + 1 := by
    dsimp only [B, f]
    rw [card_range, Nat.cast_add, Nat.cast_one]
    have hlog := log_nonneg (show (1 : ℝ) ≤ x by exact_mod_cast hx)
    gcongr
    exact Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) hlog) hr.le)
  have hcard : B.card < (smooths x y).card := by exact_mod_cast hB.trans_lt hcount
  obtain ⟨n, hn, m, hm, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hpair : ∃ n ∈ smooths x y, ∃ m ∈ smooths x y, m < n ∧ f n = f m := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨m, hm, n, hn, hlt, heq.symm⟩
    · exact ⟨n, hn, m, hm, hgt, heq⟩
  obtain ⟨n, hn, m, hm, hmn, heq⟩ := hpair
  have hn' := mem_smooths.mp hn
  have hm' := mem_smooths.mp hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'.2.1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm'.2.1
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm'.2.1)
  have hLn : 2 * log n / r < (f n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hLm : (f m : ℝ) ≤ 2 * log m / r :=
    Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (log_nonneg hm1)) hr.le)
  have hgap : log n - log m < r / 2 := by
    rw [heq] at hLn
    have h := (div_lt_iff₀ hr).mp (hLn.trans_le (add_le_add hLm le_rfl))
    have he : (2 * log m / r + 1) * r = 2 * log m + r := by field_simp
    rw [he] at h
    linarith
  have hrlog : r / 2 ≤ log (1 + r) := by
    have h1r : 0 < 1 + r := by positivity
    have h := one_sub_inv_le_log_of_pos h1r
    have he : 1 - (1 + r)⁻¹ = r / (1 + r) := by field_simp; ring
    rw [he] at h
    exact (div_le_div_of_nonneg_left hr.le h1r (by linarith)).trans h
  have hgt : 1 < (n : ℝ) / m := (one_lt_div hm0).mpr (by exact_mod_cast hmn)
  have hlt : (n : ℝ) / m < 1 + r := by
    apply (log_lt_log_iff (div_pos hn0 hm0) (by positivity)).mp
    rw [log_div hn0.ne' hm0.ne']
    exact hgap.trans_le hrlog
  refine ⟨(n : ℝ) / m, ⟨⟨n, m, hn'.1, hm'.1, hn'.2, hm'.2, rfl⟩, ?_⟩, hgt, ?_⟩
  · exact ⟨by linarith, by linarith⟩
  · linarith

private lemma eventually_bin_count_lt {b : ℝ} (hb : 1 / 100 < b) : ∀ᶠ x : ℕ in atTop,
    2 * log x / approximationRadius x + 1 < (x : ℝ) ^ b := by
  let δ := b - 1 / 100
  have hδ : 0 < δ := sub_pos.mpr hb
  have hlog := (isLittleO_log_rpow_atTop hδ).bound (show (0 : ℝ) < 1 / 4 by norm_num)
  have hbig := ((tendsto_rpow_atTop (show 0 < b by linarith)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog, hbig,
    eventually_ge_atTop (1 : ℕ)] with x hlogx hbigx hx
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hlog' : log x ≤ (1 / 4) * (x : ℝ) ^ δ := by
    change ‖log (x : ℝ)‖ ≤ (1 / 4) * ‖(x : ℝ) ^ δ‖ at hlogx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hx0.le δ)] at hlogx
    exact (le_abs_self _).trans hlogx
  have hpow : (x : ℝ) ^ δ * (x : ℝ) ^ (1 / 100 : ℝ) = (x : ℝ) ^ b := by
    rw [← rpow_add hx0, show δ + 1 / 100 = b by dsimp only [δ]; ring]
  have hmul := mul_le_mul_of_nonneg_right hlog' (rpow_nonneg hx0.le (1 / 100))
  rw [mul_assoc, hpow] at hmul
  change (4 : ℝ) ≤ (x : ℝ) ^ b at hbigx
  rw [approximationRadius, show (-1 / 100 : ℝ) = -(1 / 100) by ring,
    rpow_neg hx0.le, div_inv_eq_mul, mul_assoc]
  linarith only [hmul, hbigx]

private lemma near_one {a : ℝ} (ha : 100 / 99 < a) :
    ∀ᶠ x : ℕ in atTop, ∃ q ∈ Quotients x (log x ^ a) ∩ Set.Icc (1 / 2 : ℝ) 2,
      1 < q ∧ q - 1 < approximationRadius x := by
  have ha₁ : 1 < a := by linarith
  have ha₀ : 0 < a := by linarith
  have hthreshold : (1 / 100 : ℝ) < (a - 1) / a := (lt_div_iff₀ ha₀).mpr (by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_between hthreshold
  have hab : a * b < a - 1 := by simpa only [mul_comm] using (lt_div_iff₀ ha₀).mp hb'
  have hcount := eventually_smooth_count_lower ha₁ (by linarith : 0 < b) hab
  filter_upwards [hcount, eventually_bin_count_lt hb, eventually_ge_atTop (1 : ℕ)]
    with x hcountx hbins hx
  have hx₁ : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hr : 0 < approximationRadius x := rpow_pos_of_pos (by linarith) _
  have hr₁ : approximationRadius x ≤ 1 := rpow_le_one_of_one_le_of_nonpos hx₁ (by norm_num)
  exact quotient_of_many_smooths hx hr hr₁ (hbins.trans_le hcountx)

end
end OMA.P_mo_480365

theorem OMA.solution : type_of% @OMA.S_mo_480365.main := by
  exact ⟨fun _ => OMA.P_mo_480365.covering, fun _ => OMA.P_mo_480365.near_one⟩
