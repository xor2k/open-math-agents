import OMAStatements.S_mo_480365

open Filter MeasureTheory Finset
open scoped BigOperators Topology

namespace OMA.Mo480365Helpers

open OMA.S_mo_480365

private lemma mem_smooth {x n : ℕ} {y : ℝ} (hy : 0 ≤ y) :
    n ∈ x.smoothNumbersUpTo (⌊y⌋₊ + 1) ↔ n ≤ x ∧ IsSmooth y n := by
  rw [Nat.mem_smoothNumbersUpTo, Nat.mem_smoothNumbers_iff_forall_le]
  simp only [IsSmooth, Nat.pos_iff_ne_zero, Nat.lt_succ_iff, Nat.le_floor_iff hy]
  constructor
  · rintro ⟨hx, hn, h⟩
    exact ⟨hx, hn, fun p hp hd => h p (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hp hd⟩
  · rintro ⟨hx, hn, h⟩
    exact ⟨hx, hn, fun p _ hp hd => h p hp hd⟩

private lemma prime_sum_bound {M : ℕ} (hM : 1 ≤ M) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    (∑ p ∈ (M + 1).primesBelow, (p : ℝ) ^ (-s)) ≤ (M : ℝ) ^ (1 - s) / (1 - s) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-s)) (Set.Icc (1 : ℝ) M) :=
    fun u hu v _ huv => Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) huv (neg_nonpos.mpr hs.le)
  calc
    _ ≤ ∑ p ∈ Ico 1 M, ((p : ℝ) + 1) ^ (-s) := by
      classical
      let P := (M + 1).primesBelow
      let shift := fun p : ℕ => p - 1
      have hinj : (P : Set ℕ).InjOn shift := by
        intro p hp q hq h
        have hp' := (Nat.mem_primesBelow.mp hp).2.two_le
        have hq' := (Nat.mem_primesBelow.mp hq).2.two_le
        dsimp [shift] at h
        omega
      calc
        _ = ∑ p ∈ P.image shift, ((p : ℝ) + 1) ^ (-s) := by
          rw [sum_image hinj]
          refine sum_congr rfl fun p hp => ?_
          have hp' := (Nat.mem_primesBelow.mp hp).2.two_le
          simp [shift, Nat.cast_sub (by omega : 1 ≤ p)]
        _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro p hp
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
          obtain ⟨hqM, hq'⟩ := Nat.mem_primesBelow.mp hq
          have := hq'.two_le
          exact mem_Ico.mpr ⟨by dsimp [shift]; omega, by dsimp [shift]; omega⟩
    _ ≤ ∫ t in (1 : ℝ)..(M : ℝ), t ^ (-s) := by
      simpa only [Nat.cast_add, Nat.cast_one] using AntitoneOn.sum_le_integral_Ico (f := fun t : ℝ => t ^ (-s)) hM
        (by simpa only [Nat.cast_one] using hanti)
    _ ≤ _ := by
      rw [integral_rpow (Or.inl (by linarith : -1 < -s))]
      rw [Real.one_rpow, show -s + 1 = 1 - s by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)

private lemma smooth_bound {x M : ℕ} (hx : 1 ≤ x) (hM : 1 ≤ M) {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) :
    ((x.smoothNumbersUpTo (M + 1)).card : ℝ) ≤
      (x : ℝ) ^ s * Real.exp ((M : ℝ) ^ (1 - s) / ((1 - (2 : ℝ) ^ (-s)) * (1 - s))) := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => if n = 0 then 0 else (n : ℝ) ^ (-s)
      map_one' := by simp
      map_mul' := by
        intro a b
        by_cases ha : a = 0
        · simp [ha]
        by_cases hb : b = 0
        · simp [hb]
        simp [ha, hb, Nat.cast_mul, Real.mul_rpow] }
  have hf_nonneg (n : ℕ) : 0 ≤ f n := by
    change 0 ≤ (if n = 0 then 0 else (n : ℝ) ^ (-s))
    split <;> positivity
  have hf_val {n : ℕ} (hn : n ≠ 0) : f n = (n : ℝ) ^ (-s) := if_neg hn
  have htwo : (2 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs)
  let D : ℝ := 1 - (2 : ℝ) ^ (-s)
  have hD : 0 < D := sub_pos.mpr htwo
  have hf_le {p : ℕ} (hp : p.Prime) : f p ≤ (2 : ℝ) ^ (-s) := by
    rw [hf_val hp.ne_zero]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le) (by linarith)
  have hf_lt : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg p)]
    exact (hf_le hp).trans_lt htwo
  obtain ⟨hsum, heuler⟩ :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hf_lt (M + 1)
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  let T := x.smoothNumbersUpTo (M + 1)
  let U := T.subtype (fun n => n ∈ (M + 1).smoothNumbers)
  have hsub : (∑ u ∈ U, f (u : ℕ)) = ∑ n ∈ T, f n := by
    exact Finset.sum_subtype_of_mem f (fun n hn => (Nat.mem_smoothNumbersUpTo.mp hn).2)
  have hsum' : Summable (fun n : (M + 1).smoothNumbers => f n) := heuler.summable
  have hcoef : (T.card : ℝ) ≤ (x : ℝ) ^ s * ∏ p ∈ (M + 1).primesBelow, (1 - f p)⁻¹ := by
    calc
      _ = ∑ n ∈ T, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ T, (x : ℝ) ^ s * f n := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hnx, hns⟩ := Nat.mem_smoothNumbersUpTo.mp hn
        have hn0 := (Nat.mem_smoothNumbers_iff_forall_le.mp hns).1
        rw [hf_val hn0, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
        exact (one_le_div (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn0) _)).mpr
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnx) hs.le)
      _ = (x : ℝ) ^ s * ∑ u ∈ U, f (u : ℕ) := by rw [hsub, mul_sum]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← heuler.tsum_eq]
        exact hsum'.sum_le_tsum U (fun n _ => hf_nonneg n)
  have hfactor (p : ℕ) (hp : p ∈ (M + 1).primesBelow) :
      (1 - f p)⁻¹ ≤ Real.exp (f p / D) := by
    have hden : D ≤ 1 - f p := sub_le_sub_left (hf_le (Nat.mem_primesBelow.mp hp).2) 1
    have hdpos : 0 < 1 - f p := hD.trans_le hden
    have hinv : 0 < (1 - f p)⁻¹ := inv_pos.mpr hdpos
    rw [← Real.exp_log hinv]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (1 - f p)⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv
      _ = f p / (1 - f p) := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left (hf_nonneg p) hD hden
  refine hcoef.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    _ ≤ ∏ p ∈ (M + 1).primesBelow, Real.exp (f p / D) :=
      prod_le_prod (fun p hp => inv_nonneg.mpr (sub_nonneg.mpr
        ((hf_le (Nat.mem_primesBelow.mp hp).2).trans htwo.le))) hfactor
    _ = Real.exp ((∑ p ∈ (M + 1).primesBelow, (p : ℝ) ^ (-s)) / D) := by
      rw [← Real.exp_sum, sum_div]
      congr 1
      refine sum_congr rfl fun p hp => ?_
      rw [hf_val (Nat.mem_primesBelow.mp hp).2.ne_zero]
    _ ≤ _ := Real.exp_le_exp.mpr (by
      rw [mul_comm D, ← div_div]
      exact div_le_div_of_nonneg_right (prime_sum_bound hM hs hs') hD.le)

private lemma volume_bound {x : ℕ} {y : ℝ} (hy : 0 ≤ y) :
    volume (Covered x y) ≤
      ENNReal.ofReal ((↑(x.smoothNumbersUpTo (⌊y⌋₊ + 1)).card : ℝ) ^ 2 *
        (2 * approximationRadius x)) := by
  let T := x.smoothNumbersUpTo (⌊y⌋₊ + 1)
  let r := approximationRadius x
  let I : ℕ × ℕ → Set ℝ := fun ab =>
    Set.Icc ((ab.1 : ℝ) / ab.2 - r) ((ab.1 : ℝ) / ab.2 + r)
  have hsub : Covered x y ⊆ ⋃ ab ∈ T ×ˢ T, I ab := by
    rintro t ⟨_, q, ⟨hq, _⟩, ht⟩
    obtain ⟨a, b, ha, hb, has, hbs, rfl⟩ := hq
    have hab : (a, b) ∈ T ×ˢ T :=
      mem_product.mpr ⟨(mem_smooth hy).mpr ⟨ha, has⟩, (mem_smooth hy).mpr ⟨hb, hbs⟩⟩
    refine Set.mem_iUnion.mpr ⟨(a, b), Set.mem_iUnion.mpr ⟨hab, ?_⟩⟩
    have ht' := abs_le.mp ht
    exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have hr : 0 ≤ r := Real.rpow_nonneg (by positivity) _
  calc
    _ ≤ volume (⋃ ab ∈ T ×ˢ T, I ab) := measure_mono hsub
    _ ≤ ∑ ab ∈ T ×ˢ T, volume (I ab) := measure_biUnion_finset_le _ _
    _ = _ := by
      have hI (ab : ℕ × ℕ) : volume (I ab) = ENNReal.ofReal (2 * r) := by
        dsimp [I]
        rw [Real.volume_Icc]
        congr 1
        ring
      simp only [hI]
      rw [← ENNReal.ofReal_sum_of_nonneg (f := fun _ : ℕ × ℕ => 2 * r)
        (fun _ _ => mul_nonneg (by norm_num) hr)]
      simp only [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, pow_two]
      rfl

private lemma cover_limit (a : ℝ) (ha : 1 < a) (ha' : a < 200 / 199) :
    Tendsto (fun x : ℕ => volume (Covered x (Real.log x ^ a))) atTop (nhds 0) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < 1 - 1 / a := sub_pos.mpr ((div_lt_iff₀ ha0).mpr (by linarith))
  have ha2 : 1 - 1 / a < 1 / 200 := by
    have h : (199 : ℝ) / 200 < 1 / a := (lt_div_iff₀ ha0).mpr (by linarith)
    linarith
  let s : ℝ := (1 - 1 / a + 1 / 200) / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hs' : s < 1 / 200 := by dsimp [s]; linarith
  have hs1 : s < 1 := by linarith
  have hsa : 1 - 1 / a < s := by dsimp [s]; linarith
  let b : ℝ := a * (1 - s)
  have hb : b < 1 := by
    dsimp [b]
    have h : 1 - s < 1 / a := by linarith
    calc
      a * (1 - s) < a * (1 / a) := mul_lt_mul_of_pos_left h ha0
      _ = 1 := by field_simp
  let D : ℝ := (1 - (2 : ℝ) ^ (-s)) * (1 - s)
  have hD : 0 < D := mul_pos
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs)))
    (sub_pos.mpr hs1)
  let e : ℝ := (1 / 200 - s) / 2
  have he : 0 < e := by dsimp [e]; linarith
  have hexp : 0 < (1 / 100 : ℝ) - 2 * (s + e) := by dsimp [e]; linarith
  have hnat : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hDtop := (tendsto_rpow_atTop (sub_pos.mpr hb)).comp hlog
  have hlimit : Tendsto (fun x : ℕ => ENNReal.ofReal
      (2 * (x : ℝ) ^ (-(1 / 100 - 2 * (s + e))))) atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop hexp).comp hnat
    simpa only [Function.comp_apply, mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (h.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimit
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hlog.eventually_ge_atTop (1 : ℝ), hDtop.eventually_ge_atTop (1 / (D * e)),
    eventually_ge_atTop (1 : ℕ)] with x hL hlarge hx
  let L : ℝ := Real.log x
  let y : ℝ := L ^ a
  let M := ⌊y⌋₊
  change 1 ≤ L at hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hy : 1 ≤ y := Real.one_le_rpow hL ha0.le
  have hy0 : 0 ≤ y := by linarith
  have hM : 1 ≤ M := Nat.le_floor (by simpa only [Nat.cast_one] using hy)
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hlarge' : 1 / (D * e) ≤ L ^ (1 - b) := hlarge
  have hLE : (M : ℝ) ^ (1 - s) / D ≤ e * L := by
    have hfloor := Real.rpow_le_rpow (Nat.cast_nonneg M) (Nat.floor_le hy0) (sub_nonneg.mpr hs1.le)
    have hp : y ^ (1 - s) = L ^ b := (Real.rpow_mul hL0.le a (1 - s)).symm
    rw [hp] at hfloor
    have hprod := (le_div_iff₀ (Real.rpow_pos_of_pos hL0 b)).mp
      (show 1 / (D * e) ≤ L / L ^ b by simpa only [Real.rpow_sub hL0, Real.rpow_one] using hlarge')
    have hprod' := (div_le_iff₀ (mul_pos hD he)).mp (show L ^ b / (D * e) ≤ L by
      simpa only [one_div, inv_mul_eq_div] using hprod)
    apply (div_le_iff₀ hD).mpr
    exact hfloor.trans (by nlinarith only [hprod'])
  have hcard : ((x.smoothNumbersUpTo (M + 1)).card : ℝ) ≤ (x : ℝ) ^ (s + e) := by
    calc
      _ ≤ (x : ℝ) ^ s * Real.exp ((M : ℝ) ^ (1 - s) / D) := smooth_bound hx hM hs hs1
      _ ≤ (x : ℝ) ^ s * Real.exp (e * L) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hLE) (by positivity)
      _ = _ := by rw [mul_comm e L, ← Real.rpow_def_of_pos hx0, ← Real.rpow_add hx0]
  refine (volume_bound hy0).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ ((x : ℝ) ^ (s + e)) ^ 2 * (2 * approximationRadius x) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2)
        (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _))
    _ = _ := by
      rw [approximationRadius, pow_two, ← Real.rpow_add hx0]
      rw [mul_left_comm, ← Real.rpow_add hx0]
      congr 2
      ring

private lemma choose_bound {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    ((n : ℝ) / k) ^ k ≤ n.choose k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  calc
    _ = ∏ _i ∈ range k, (n : ℝ) / k := by rw [prod_const, card_range]
    _ ≤ ∏ i ∈ range k, ((n - i : ℕ) : ℝ) / ((k - i : ℕ) : ℝ) := by
      refine prod_le_prod (fun _ _ => by positivity) fun i hi => ?_
      have hik := mem_range.mp hi
      have hi' : (i : ℝ) < k := by exact_mod_cast hik
      rw [Nat.cast_sub (by omega : i ≤ n), Nat.cast_sub hik.le, div_le_div_iff₀ hk0 (sub_pos.mpr hi')]
      nlinarith [mul_nonneg (sub_nonneg.mpr hkn') (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    _ = _ := by
      rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range,
        ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      exact mul_div_cancel_left₀ _ hf.ne'

private lemma squarefree_products {x k : ℕ} {y : ℝ} (hy : 0 ≤ y)
    (hxy : y ^ k ≤ (x : ℝ)) :
    (⌊y⌋₊ + 1).primesBelow.card.choose k ≤ (x.smoothNumbersUpTo (⌊y⌋₊ + 1)).card := by
  let P := (⌊y⌋₊ + 1).primesBelow
  have hp {p : ℕ} (h : p ∈ P) : p.Prime ∧ (p : ℝ) ≤ y := by
    obtain ⟨hl, hprime⟩ := Nat.mem_primesBelow.mp h
    exact ⟨hprime, (Nat.le_floor_iff hy).mp (Nat.lt_succ_iff.mp hl)⟩
  let F : Finset ℕ → ℕ := fun s => ∏ p ∈ s, p
  have hdiv {s : Finset ℕ} (hs : s ⊆ P) {p : ℕ} (hprime : p.Prime) :
      p ∣ F s ↔ p ∈ s := by
    rw [Prime.dvd_finsetProd_iff hprime.prime]
    constructor
    · rintro ⟨q, hq, hd⟩
      rwa [(Nat.dvd_prime_two_le (hp (hs hq)).1 hprime.two_le).mp hd]
    · exact fun h => ⟨p, h, dvd_rfl⟩
  rw [← card_powersetCard]
  refine card_le_card_of_injOn F ?_ ?_
  · intro s hs
    have hs' := mem_powersetCard.mp hs
    apply (mem_smooth hy).mpr
    refine ⟨?_, ?_, fun p hp' hd => (hp (hs'.1 ((hdiv hs'.1 hp').mp hd))).2⟩
    · have hprod : (F s : ℝ) ≤ y ^ k := by
        change ((∏ p ∈ s, p : ℕ) : ℝ) ≤ y ^ k
        rw [Nat.cast_prod, ← hs'.2, ← prod_const]
        exact prod_le_prod (fun _ _ => by positivity) (fun p h => (hp (hs'.1 h)).2)
      exact_mod_cast hprod.trans hxy
    · exact prod_pos fun p h => (hp (hs'.1 h)).1.pos
  · intro s hs t ht heq
    have hs' := (mem_powersetCard.mp hs).1
    have ht' := (mem_powersetCard.mp ht).1
    ext p
    constructor
    · intro h
      exact (hdiv ht' (hp (hs' h)).1).mp (heq ▸ (hdiv hs' (hp (hs' h)).1).mpr h)
    · intro h
      exact (hdiv hs' (hp (ht' h)).1).mp (heq.symm ▸ (hdiv ht' (hp (ht' h)).1).mpr h)

private lemma close_quotient {x : ℕ} {y r : ℝ} (hy : 0 ≤ y) (hx : 1 ≤ x)
    (hr : 0 < r) (hr' : r ≤ 1)
    (hcard : 1 + 3 * Real.log (x : ℝ) / r < (x.smoothNumbersUpTo (⌊y⌋₊ + 1)).card) :
    ∃ q ∈ Quotients x y ∩ Set.Icc (1 / 2 : ℝ) 2, 1 < q ∧ q - 1 < r := by
  let T := x.smoothNumbersUpTo (⌊y⌋₊ + 1)
  let u := fun n : ℕ => 3 * Real.log (n : ℝ) / r
  let B := range (⌊u x⌋₊ + 1)
  have hc : B.card < T.card := by
    rw [card_range]
    have hxlog := Real.log_nonneg (by exact_mod_cast hx : (1 : ℝ) ≤ x)
    have hfloor : (⌊u x⌋₊ : ℝ) ≤ u x :=
      Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) hxlog) hr.le)
    have hcast : (⌊u x⌋₊ : ℝ) + 1 < (T.card : ℝ) := by
      change 1 + u x < (T.card : ℝ) at hcard
      linarith
    exact_mod_cast hcast
  have maps : Set.MapsTo (fun n => ⌊u n⌋₊) (T : Set ℕ) (B : Set ℕ) := by
    intro n hn
    obtain ⟨hnx, hn0, _⟩ := (mem_smooth hy).mp hn
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    exact Nat.floor_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hnx))
        (by norm_num)) hr.le)
  obtain ⟨i, hi, j, hj, hij, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc maps
  suffices ordered : ∀ {i j : ℕ}, i ∈ T → j ∈ T → j < i → ⌊u i⌋₊ = ⌊u j⌋₊ →
      ∃ q ∈ Quotients x y ∩ Set.Icc (1 / 2 : ℝ) 2, 1 < q ∧ q - 1 < r by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ordered hj hi h heq.symm
    · exact ordered hi hj h heq
  intro m n hm hn hnm hf
  obtain ⟨hmx, hms⟩ := (mem_smooth hy).mp hm
  obtain ⟨hnx, hns⟩ := (mem_smooth hy).mp hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hms.1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hns.1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hns.1
  have hlt : u m < u n + 1 := by
    have h1 := Nat.lt_floor_add_one (u m)
    have h2 := Nat.floor_le (show 0 ≤ u n from
      div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hn1)) hr.le)
    rw [hf] at h1
    linarith
  let q : ℝ := (m : ℝ) / n
  have hq1 : 1 < q := (one_lt_div hn0).mpr (by exact_mod_cast hnm)
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hlogq : Real.log q < r / 3 := by
    rw [Real.log_div hm0.ne' hn0.ne']
    dsimp [u] at hlt
    have h := (div_lt_iff₀ hr).mp hlt
    rw [add_mul, div_mul_cancel₀ _ hr.ne', one_mul] at h
    linarith
  have hq2 : q ≤ 2 := by
    by_contra! h
    have hlog2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h.le
    have hhalf := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hhalf
    linarith
  have hnear : q - 1 < r := by
    have hlog := Real.one_sub_inv_le_log_of_pos hq0
    rw [← one_div, show 1 - 1 / q = (q - 1) / q by field_simp] at hlog
    have hh := (div_le_iff₀ hq0).mp hlog
    have hh' := mul_lt_mul_of_pos_right hlogq hq0
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hq2)]
  exact ⟨q, ⟨⟨m, n, hmx, hnx, hms, hns, rfl⟩, by constructor <;> linarith⟩, hq1, hnear⟩

private lemma log_small {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, Real.log t ≤ ε * t ^ d := by
  filter_upwards [(isLittleO_log_rpow_atTop hd).bound hε, eventually_ge_atTop (0 : ℝ)]
    with t ht ht0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0 d)] at ht
  exact (le_abs_self _).trans ht

private lemma prime_count :
    ∀ᶠ y : ℝ in atTop,
      (Real.log 2 / 2) * y / Real.log y ≤ ((⌊y⌋₊ + 1).primesBelow.card : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [log_small (d := 1) zero_lt_one (show 0 < Real.log 2 / 4 by positivity),
    eventually_ge_atTop (8 : ℝ)] with y hlog hy
  have hy0 : 0 < y := by linarith
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog' : Real.log (y + 2) ≤ Real.log 2 + Real.log y := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hy0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hf := Chebyshev.psi_ge' hy0.le
  have hg := Chebyshev.psi_le_primeCounting_mul_log' y
  have hy2 := mul_nonneg (show 0 ≤ y - 8 by linarith) hlog2.le
  change _ ≤ ((Nat.primesLE ⌊y⌋₊).card : ℝ)
  rw [Nat.primesLE_card_eq_primeCounting, div_le_iff₀ hlogy]
  rw [Real.rpow_one] at hlog
  nlinarith only [hf, hg, hy2, hlog', hlog]

private lemma near_limit (a : ℝ) (ha : 100 / 99 < a) :
    ∀ᶠ x : ℕ in atTop, ∃ q ∈ Quotients x (Real.log x ^ a) ∩ Set.Icc (1 / 2 : ℝ) 2,
      1 < q ∧ q - 1 < approximationRadius x := by
  have ha0 : 0 < a := by linarith
  let d : ℝ := (a / 100 + (a - 1)) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hd' : d < a - 1 := by dsimp [d]; linarith
  have hda : 1 / 100 < d / a := (lt_div_iff₀ ha0).mpr (by dsimp [d]; linarith)
  let e : ℝ := (1 / 100 + d / a) / 2
  have he : 1 / 100 < e := by dsimp [e]; linarith
  have he' : e < d / a := by dsimp [e]; linarith
  have he0 : 0 < e := by linarith
  let c : ℝ := Real.log 2 / 2
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hnat : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop := Real.tendsto_log_atTop.comp hnat
  have hyTop : Tendsto (fun x : ℕ => Real.log x ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha0).comp hlog
  have hrTop : Tendsto (fun x : ℕ => Real.log x ^ (a - 1 - d)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hd')).comp hlog
  have heTop : Tendsto (fun x : ℕ => (x : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he0).comp hnat
  have hkSmall := hlog.eventually (log_small (d := 1) zero_lt_one (div_pos zero_lt_one ha0))
  have margin := hlog.eventually (log_small (d := 1) zero_lt_one
    (div_pos (sub_pos.mpr he') hd))
  have hrad := hnat.eventually (log_small (sub_pos.mpr he) (show (0 : ℝ) < 1 / 6 by norm_num))
  filter_upwards [hyTop.eventually prime_count, hrTop.eventually_ge_atTop (1 / c),
    hlog.eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (1 : ℕ), hkSmall, margin, hrad,
    heTop.eventually_ge_atTop (3 : ℝ)] with x hprime hratio hL hx hk' hm hr' heLarge
  let L : ℝ := Real.log x
  let y : ℝ := L ^ a
  let N := (⌊y⌋₊ + 1).primesBelow.card
  let k := ⌊L / (a * Real.log L)⌋₊
  let r := approximationRadius x
  change 2 ≤ L at hL
  change c * y / Real.log y ≤ (N : ℝ) at hprime
  change 1 / c ≤ L ^ (a - 1 - d) at hratio
  change Real.log L ≤ (1 / a) * L ^ (1 : ℝ) at hk'
  change Real.log L ≤ ((d / a - e) / d) * L ^ (1 : ℝ) at hm
  change L ≤ (1 / 6 : ℝ) * (x : ℝ) ^ (e - 1 / 100) at hr'
  rw [Real.rpow_one] at hk' hm
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hden : 0 < a * Real.log L := mul_pos ha0 hlogL
  have hy : 0 < y := Real.rpow_pos_of_pos hL0 a
  have hlogy : Real.log y = a * Real.log L := Real.log_rpow hL0 a
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hS0 : 0 ≤ L / (a * Real.log L) := div_nonneg hL0.le hden.le
  have hk : 0 < k := by
    have h : (1 : ℝ) ≤ L / (a * Real.log L) := by
      apply (one_le_div hden).mpr
      calc
        a * Real.log L ≤ a * ((1 / a) * L) := mul_le_mul_of_nonneg_left hk' ha0.le
        _ = L := by field_simp
    exact Nat.le_floor (by simpa only [Nat.cast_one] using h)
  have hk_le : (k : ℝ) ≤ L / (a * Real.log L) := Nat.floor_le hS0
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkN : (k : ℝ) * L ^ d ≤ N := by
    have hratio' : 1 ≤ c * L ^ (a - 1 - d) := by
      simpa only [mul_comm c, one_div, inv_mul_cancel₀ hc.ne'] using
        (mul_le_mul_of_nonneg_right hratio hc.le)
    calc
      _ ≤ (L / (a * Real.log L)) * L ^ d := mul_le_mul_of_nonneg_right hk_le (by positivity)
      _ = L ^ (1 + d) / (a * Real.log L) := by rw [Real.rpow_add hL0, Real.rpow_one]; ring
      _ ≤ c * y / Real.log y := by
        rw [hlogy]
        apply div_le_div_of_nonneg_right _ hden.le
        calc
          _ ≤ (c * L ^ (a - 1 - d)) * L ^ (1 + d) := le_mul_of_one_le_left (by positivity) hratio'
          _ = c * y := by
            rw [mul_assoc, ← Real.rpow_add hL0, show a - 1 - d + (1 + d) = a by ring]
      _ ≤ _ := hprime
  have hkN' : k ≤ N := by
    have h := (le_mul_of_one_le_right hk0.le (Real.one_le_rpow hL1 hd.le)).trans hkN
    exact_mod_cast h
  have hprod : y ^ k ≤ (x : ℝ) := by
    apply (Real.log_le_log_iff (pow_pos hy _) hx0).mp
    rw [Real.log_pow, hlogy]
    exact (le_div_iff₀ hden).mp hk_le
  have hmargin : d * Real.log L ≤ (d / a - e) * L := by
    calc
      _ ≤ d * (((d / a - e) / d) * L) := mul_le_mul_of_nonneg_left hm hd.le
      _ = _ := by field_simp
  have hpow : (x : ℝ) ^ e ≤ (L ^ d) ^ k := by
    have hf : L / (a * Real.log L) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hf' := (div_lt_iff₀ hden).mp hf
    have hlt : (d / a) * L < ((k : ℝ) + 1) * (d * Real.log L) := by
      calc
        _ < (d / a) * (((k : ℝ) + 1) * (a * Real.log L)) :=
          mul_lt_mul_of_pos_left hf' (div_pos hd ha0)
        _ = _ := by field_simp
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 _) (pow_pos (Real.rpow_pos_of_pos hL0 _) _)).mp
    rw [Real.log_rpow hx0, Real.log_pow, Real.log_rpow hL0]
    change e * L ≤ (k : ℝ) * (d * Real.log L)
    linarith only [hlt, hmargin]
  have hcard : (x : ℝ) ^ e ≤ (x.smoothNumbersUpTo (⌊y⌋₊ + 1)).card := by
    calc
      _ ≤ (L ^ d) ^ k := hpow
      _ ≤ ((N : ℝ) / k) ^ k := pow_le_pow_left₀ (by positivity)
        ((le_div_iff₀ hk0).mpr (by simpa only [mul_comm] using hkN)) _
      _ ≤ (N.choose k : ℝ) := choose_bound hk hkN'
      _ ≤ _ := by exact_mod_cast squarefree_products hy.le hprod
  have hr0 : 0 < r := Real.rpow_pos_of_pos hx0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hmul : (x : ℝ) ^ (e - 1 / 100) = (x : ℝ) ^ e * r := by
    unfold r approximationRadius
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hscaled : 3 * L / r ≤ (x : ℝ) ^ e / 2 := by
    apply (div_le_iff₀ hr0).mpr
    rw [hmul] at hr'
    linarith only [hr']
  have hlast : 1 + 3 * L / r < (x : ℝ) ^ e := by linarith only [hscaled, heLarge]
  exact close_quotient hy.le hx hr0 hr1 (hlast.trans_le hcard)

end OMA.Mo480365Helpers

open OMA.Mo480365Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_480365.main :=
  ⟨cover_limit, near_limit⟩
