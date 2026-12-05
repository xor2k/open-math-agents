import OMAStatements.S_oeis_a070961
import Mathlib
open OMA.S_oeis_a070961
open ArithmeticFunction Filter Finset Real

private def interval (N : ℕ) := Icc 1 N

private noncomputable def wt (m : ℕ) : ℝ := (m : ℝ)⁻¹

private noncomputable def mass (N : ℕ) (f : ℕ → ℝ) : ℝ := ∑ m ∈ interval N, wt m * f m

private def level (j : ℤ) (m : ℕ) : ℝ := if (cardFactors m : ℤ) = j then 1 else 0

private def ind (d m : ℕ) : ℝ := if d ∣ m then 1 else 0

private lemma mul_interval {d : ℕ} (hd : 0 < d) (N : ℕ) :
    (interval N).filter (fun m => d ∣ m) = (interval (N / d)).image (fun m => d * m) := by
  ext m
  simp only [interval, mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨hm, hN⟩, q, rfl⟩
    refine ⟨q, ⟨?_, (Nat.le_div_iff_mul_le hd).2 (by simpa [mul_comm] using hN)⟩, rfl⟩
    by_contra! h
    simp [show q = 0 by omega] at hm
  · rintro ⟨q, ⟨hq, hN⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos hd hq, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).1 hN⟩,
      dvd_mul_right d q⟩

private lemma mass_mul {d : ℕ} (hd : 0 < d) (N : ℕ) (f : ℕ → ℝ) :
    mass N (fun m => ind d m * f m) = wt d * mass (N / d) (fun m => f (d * m)) := by
  unfold mass
  simp only [ind, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, ← sum_filter]
  rw [mul_interval hd, sum_image (fun _ _ _ _ h => mul_left_cancel₀ hd.ne' h), mul_sum]
  apply sum_congr rfl
  intro m hm
  simp [wt, Nat.cast_mul, mul_assoc]
  ring

private lemma mass_tail {d : ℕ} (hd : 0 < d) (N : ℕ) (f : ℕ → ℝ)
    (hf : ∀ m, 0 ≤ f m ∧ f m ≤ 1) :
    0 ≤ mass N f - mass (N / d) f ∧ mass N f - mass (N / d) f ≤ d := by
  have hs : interval (N / d) ⊆ interval N := Icc_subset_Icc_right (Nat.div_le_self _ _)
  have he := sum_sdiff (f := fun m => wt m * f m) hs
  unfold mass
  rw [sub_eq_of_eq_add he.symm]
  constructor
  · exact sum_nonneg fun m _ => mul_nonneg (by unfold wt; positivity) (hf m).1
  · calc
      _ ≤ ∑ m ∈ interval N \ interval (N / d), (1 : ℝ) / ((N / d : ℕ) + 1) := by
        apply sum_le_sum
        intro m hm
        have h := mem_sdiff.mp hm
        have hlt : N / d < m := by
          simp only [interval, mem_Icc] at h
          omega
        have hcast : ((N / d : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hlt
        calc
          _ ≤ wt m * 1 := mul_le_mul_of_nonneg_left (hf m).2 (by unfold wt; positivity)
          _ ≤ _ := by simp only [mul_one, wt, ← one_div]; gcongr
      _ ≤ (N : ℝ) / ((N / d : ℕ) + 1) := by
        rw [sum_const, nsmul_eq_mul, mul_one_div]
        gcongr
        have := card_le_card (sdiff_subset (s := interval N) (t := interval (N / d)))
        simpa [interval] using this
      _ ≤ d := by
        rw [div_le_iff₀ (by positivity)]
        have hh := Nat.lt_div_mul_add (a := N) hd
        exact_mod_cast (show N ≤ d * (N / d + 1) by nlinarith)

private lemma ind_error {d : ℕ} (hd : 0 < d) (N : ℕ) :
    |mass N (ind d) - wt d * mass N (fun _ => 1)| ≤ 1 := by
  have h := mass_mul hd N (fun _ => 1)
  simp only [mul_one] at h
  rw [h, ← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ wt d by unfold wt; positivity), abs_sub_comm]
  have ht := mass_tail hd N (fun _ => 1) (fun _ => by norm_num)
  rw [abs_of_nonneg ht.1]
  refine (mul_le_mul_of_nonneg_left ht.2 (by unfold wt; positivity)).trans_eq ?_
  simp [wt, Nat.cast_ne_zero.mpr hd.ne']

private lemma prime_shift {p : ℕ} (hp : p.Prime) (N : ℕ) (j : ℤ) :
    |mass N (fun m => ind p m * level j m) - wt p * mass N (level (j - 1))| ≤ 1 := by
  have hh : mass (N / p) (fun m => level j (p * m)) = mass (N / p) (level (j - 1)) := by
    apply sum_congr rfl
    intro m hm
    have hm0 : m ≠ 0 := by have := (mem_Icc.mp hm).1; omega
    congr 1
    simp only [level]
    rw [cardFactors_mul hp.ne_zero hm0, cardFactors_apply_prime hp, Nat.cast_add, Nat.cast_one]
    simp only [show (1 + (cardFactors m : ℤ) = j) ↔ (cardFactors m : ℤ) = j - 1 by omega]
  rw [mass_mul hp.pos, hh, ← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ wt p by unfold wt; positivity), abs_sub_comm]
  have ht := mass_tail hp.pos N (level (j - 1)) (fun m => by unfold level; split_ifs <;> norm_num)
  rw [abs_of_nonneg ht.1]
  refine (mul_le_mul_of_nonneg_left ht.2 (by unfold wt; positivity)).trans_eq ?_
  simp [wt, Nat.cast_ne_zero.mpr hp.ne_zero]

private lemma ratio_le (n : ℕ) : (a n : ℝ) / n ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)).2
  exact_mod_cast (Finset.card_filter_le _ _).trans (show (Finset.Icc 1 n).card ≤ n by simp)
private lemma mass_sum {ι : Type*} (P : Finset ι) (N : ℕ) (f : ι → ℕ → ℝ) :
    mass N (fun m => ∑ p ∈ P, f p m) = ∑ p ∈ P, mass N (f p) := by
  simp only [mass, mul_sum]
  exact sum_comm

private lemma mass_sub (N : ℕ) (f g : ℕ → ℝ) :
    mass N (fun m => f m - g m) = mass N f - mass N g := by
  simp [mass, mul_sub, sum_sub_distrib]

private lemma mass_add (N : ℕ) (f g : ℕ → ℝ) :
    mass N (fun m => f m + g m) = mass N f + mass N g := by
  simp [mass, mul_add, sum_add_distrib]

private lemma mass_scale (N : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    mass N (fun m => c * f m) = c * mass N f := by
  simp only [mass, mul_sum]
  apply sum_congr rfl
  intro m hm
  ring

private lemma mass_mono (N : ℕ) {f g : ℕ → ℝ} (h : ∀ m ∈ interval N, f m ≤ g m) :
    mass N f ≤ mass N g :=
  sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (h m hm) (by unfold wt; positivity)

private lemma harmonic_bound (N : ℕ) : mass N (fun _ => 1) ≤ 1 + Real.log N := by
  convert harmonic_le_one_add_log N using 1
  unfold mass harmonic
  push_cast
  simp only [mul_one, wt]
  apply sum_bij (fun m _ => m - 1)
  · intro m hm
    simp only [interval, mem_Icc] at hm
    simp only [mem_range]
    omega
  · intro m hm k hk he
    simp only [interval, mem_Icc] at hm hk
    omega
  · intro k hk
    simp only [mem_range] at hk
    exact ⟨k+1, by simp [interval]; omega, by omega⟩
  · intro m hm
    simp only [interval, mem_Icc] at hm
    exact congrArg (fun x : ℝ => x⁻¹) (by exact_mod_cast (Nat.sub_add_cancel hm.1).symm)

private lemma variance (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (N : ℕ) :
    mass N (fun m => (∑ p ∈ P, (ind p m - wt p)) ^ 2) ≤
      (∑ p ∈ P, wt p) * mass N (fun _ => 1) + 3 * (P.card : ℝ)^2 := by
  have hw (p : ℕ) (h : p ∈ P) : 0 ≤ wt p ∧ wt p ≤ 1 := by
    unfold wt
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast (hp p h).one_le)⟩
  have hb (p q : ℕ) (hpm : p ∈ P) (hqm : q ∈ P) :
      mass N (fun m => (ind p m - wt p) * (ind q m - wt q)) ≤
        (if p = q then wt p * mass N (fun _ => 1) else 0) + 3 := by
    have ep := abs_le.mp (ind_error (hp p hpm).pos N)
    have eq := abs_le.mp (ind_error (hp q hqm).pos N)
    have ep' := mul_le_mul_of_nonneg_left ep.1 (hw q hqm).1
    have eq' := mul_le_mul_of_nonneg_left eq.1 (hw p hpm).1
    have H : mass N (fun m => (ind p m - wt p) * (ind q m - wt q)) =
        mass N (fun m => ind p m * ind q m) -
          wt q * mass N (ind p) - wt p * mass N (ind q) +
          wt p * wt q * mass N (fun _ => 1) := by
      conv_lhs =>
        arg 2
        intro m
        rw [show (ind p m - wt p) * (ind q m - wt q) =
          ind p m * ind q m - wt q * ind p m - wt p * ind q m + (wt p * wt q) * 1 by ring]
      rw [mass_add, mass_sub, mass_sub, mass_scale, mass_scale, mass_scale]
    rw [H]
    by_cases h : p = q
    · subst q
      rw [if_pos rfl]
      have he : (fun m => ind p m * ind p m) = ind p := by
        funext m
        unfold ind
        split_ifs <;> norm_num
      rw [he]
      have hnon : 0 ≤ mass N (fun _ => 1) := sum_nonneg fun m _ => by unfold wt; positivity
      nlinarith [ep.2, mul_nonneg (sq_nonneg (wt p)) hnon, (hw p hpm).2]
    · simp only [if_neg h, zero_add]
      have he : (fun m => ind p m * ind q m) = ind (p * q) := by
        funext m
        have hcop := (Nat.coprime_primes (hp p hpm) (hp q hqm)).mpr h
        have hh : p * q ∣ m ↔ p ∣ m ∧ q ∣ m :=
          ⟨fun hm => ⟨(dvd_mul_right p q).trans hm, (dvd_mul_left q p).trans hm⟩,
            fun hm => hcop.mul_dvd_of_dvd_of_dvd hm.1 hm.2⟩
        simp only [ind, hh]
        by_cases h₁ : p ∣ m <;> by_cases h₂ : q ∣ m <;> simp [h₁, h₂]
      have hh := (abs_le.mp (ind_error (Nat.mul_pos (hp p hpm).pos (hp q hqm).pos) N)).2
      have hmul : wt (p*q) = wt p * wt q := by simp [wt, Nat.cast_mul, mul_comm]
      rw [he]
      rw [hmul] at hh
      nlinarith [(hw p hpm).2, (hw q hqm).2]
  simp only [pow_two, sum_mul, mul_sum, mass_sum]
  refine (sum_le_sum fun p hpm => sum_le_sum fun q hqm => hb q p hqm hpm).trans_eq ?_
  simp only [sum_add_distrib, sum_ite_eq', sum_const, nsmul_eq_mul, ← sum_mul]
  rw [sum_congr rfl (fun x hx => if_pos hx), ← sum_mul]
  push_cast
  ring

private lemma shift_small (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ j : ℤ,
      |mass N (level j) - mass N (level (j - 1))| ≤ δ * Real.log N := by
  obtain ⟨n, hn⟩ := (((not_summable_iff_tendsto_nat_atTop_of_nonneg fun n =>
    Set.indicator_nonneg (fun n _ => by positivity) n).1
    not_summable_one_div_on_primes).eventually_ge_atTop (16 / δ ^ 2 + 1)).exists
  let P := (range n).filter Nat.Prime
  let M := ∑ p ∈ P, wt p
  have hM : 16 / δ ^ 2 + 1 ≤ M := by simpa [M, P, wt, Set.indicator_apply, sum_filter] using hn
  have hMpos : 0 < M := by linarith [show 0 ≤ 16 / δ ^ 2 by positivity]
  have hp : ∀ p ∈ P, p.Prime := fun p h => (mem_filter.mp h).2
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually_ge_atTop (1 + (3 * (P.card : ℝ)^2 / (δ * M / 2) + P.card) /
    (δ * M / 4))] with N hN j
  let H := mass N (fun _ => 1)
  let v : ℕ → ℝ := fun m => ∑ p ∈ P, (ind p m - wt p)
  let t := δ * M / 4
  have ht : 0 < t := by dsimp [t]; positivity
  have hv := variance P hp N
  have hH := harmonic_bound N
  have he (m : ℕ) : |v m * level j m| ≤ t + v m ^ 2 / (4*t) := by
    have hb : |v m| ≤ t + v m ^ 2 / (4*t) := by
      have hh := sq_nonneg (|v m| - 2*t)
      have hvv : |v m|^2 = v m^2 := sq_abs _
      have hform : t + v m^2 / (4*t) = (4*t*t + v m^2)/(4*t) := by field_simp
      rw [hform, le_div_iff₀ (by positivity)]
      nlinarith only [hh, hvv]
    unfold level
    split_ifs <;> simp_all <;> positivity
  have hvb : |mass N (fun m => v m * level j m)| ≤ t * H + (M*H + 3*(P.card:ℝ)^2) / (4*t) := by
    calc
      _ ≤ mass N (fun m => |v m * level j m|) := by
        unfold mass
        refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun m _ => ?_)
        rw [abs_mul, abs_of_nonneg (show 0 ≤ wt m by unfold wt; positivity)]
      _ ≤ mass N (fun m => t + (4*t)⁻¹ * v m ^ 2) := mass_mono N fun m _ => by
        simpa [div_eq_mul_inv, mul_comm] using he m
      _ ≤ _ := by
        rw [mass_add, show (fun _ : ℕ => t) = (fun _ => t*1) by simp, mass_scale, mass_scale]
        apply add_le_add_right
        rw [div_eq_mul_inv, mul_comm _ ((4*t)⁻¹)]
        exact mul_le_mul_of_nonneg_left hv (by positivity)
  have hs : |mass N (fun m => v m * level j m) -
      M * (mass N (level (j-1)) - mass N (level j))| ≤ P.card := by
    dsimp [v, M]
    simp only [sum_mul, mass_sum, ← sum_sub_distrib]
    simp only [sub_mul, mass_sub, mass_scale, mul_sub, sub_sub_sub_cancel_right]
    exact (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_sum fun p hm => prime_shift (hp p hm) N j)
  have hc : M * |mass N (level j) - mass N (level (j-1))| ≤
      t * H + (M*H + 3*(P.card:ℝ)^2) / (4*t) + P.card := by
    rw [abs_sub_comm (mass N (level j)), show M * |mass N (level (j - 1)) - mass N (level j)| = |M * (mass N (level (j - 1)) - mass N (level j))| by rw [abs_mul, abs_of_pos hMpos]]
    have h := abs_sub_le (M * (mass N (level (j - 1)) - mass N (level j)))
      (mass N (fun m => v m * level j m)) 0
    rw [sub_zero, sub_zero, abs_sub_comm (M * _) _] at h
    linarith
  have hcoef : M / (4*t) ≤ t := by
    rw [div_le_iff₀ (by positivity)]
    dsimp [t]
    have hh : 16 ≤ M * δ^2 := by
      have hh := (div_le_iff₀ (sq_pos_of_pos hδ)).mp (show 16 / δ^2 ≤ M by linarith)
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hh hMpos.le]
  have hhn : 0 ≤ H := sum_nonneg fun m _ => by unfold wt; positivity
  change _ ≤ Real.log N at hN
  have hbig : 1 + (3*(P.card:ℝ)^2 / (4*t) + P.card) / t ≤ Real.log N := by
    refine le_trans ?_ hN
    gcongr
    dsimp [t]
    nlinarith
  have htbig := (div_le_iff₀ ht).mp (show (3*(P.card:ℝ)^2 / (4*t) + P.card) / t ≤ Real.log N - 1 by linarith)
  have hh : M * |mass N (level j) - mass N (level (j-1))| ≤ M * (δ * Real.log N) := by
    rw [add_div] at hc
    have hh' : M * H / (4*t) ≤ t * H := by
      rw [mul_comm M H, mul_div_assoc, mul_comm H]
      exact mul_le_mul_of_nonneg_right hcoef hhn
    have hhh := mul_le_mul_of_nonneg_left hH ht.le
    dsimp [H] at *
    have heq : M * (δ * Real.log N) = 4*t*Real.log N := by dsimp [t]; ring
    rw [heq]
    have hlog1 : 1 ≤ Real.log N := le_trans (le_add_of_nonneg_right (by positivity)) hbig
    nlinarith [mul_le_mul_of_nonneg_left hlog1 ht.le]
  exact le_of_mul_le_mul_left hh hMpos
private lemma uniform_mass (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ j : ℤ, mass N (level j) ≤ ε * Real.log N := by
  obtain ⟨L, hL⟩ := exists_nat_gt (4 / ε)
  have hL₀ : (0 : ℝ) < L := lt_trans (by positivity) hL
  let δ := ε / (2 * L)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [shift_small δ hδ, hlog.eventually_ge_atTop 1] with N hN hlogN j
  change 1 ≤ Real.log N at hlogN
  have hs (i : ℕ) : mass N (level j) ≤ mass N (level (j - i)) + i * (δ * Real.log N) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hh := (abs_le.mp (hN (j - i))).2
      push_cast
      rw [show j - ((i : ℤ) + 1) = j - i - 1 by ring]
      linarith
  by_contra! h
  have hb (i : ℕ) (hi : i ∈ range L) : ε / 2 * Real.log N ≤ mass N (level (j - i)) := by
    have hi' : (i : ℝ) ≤ L := by exact_mod_cast (mem_range.mp hi).le
    have hm := mul_le_mul_of_nonneg_right hi' (show 0 ≤ δ * Real.log N by positivity)
    have he : (L : ℝ) * (δ * Real.log N) = ε / 2 * Real.log N := by
      dsimp [δ]
      field_simp
    rw [he] at hm
    linarith [hs i]
  have hsum : ∑ i ∈ range L, mass N (level (j - i)) ≤ mass N (fun _ => 1) := by
    rw [← mass_sum]
    apply mass_mono
    intro m hm
    unfold level
    have he (i : ℕ) : ((cardFactors m : ℤ) = j - i) ↔ (i : ℤ) = j - cardFactors m := by omega
    simp only [he]
    by_cases hz : 0 ≤ j - (cardFactors m : ℤ)
    · let k := (j - (cardFactors m : ℤ)).toNat
      have hk : (k : ℤ) = j - cardFactors m := Int.toNat_of_nonneg hz
      simp only [← hk, Int.ofNat_inj, sum_ite_eq', sum_ite_eq]
      split_ifs <;> norm_num
    · have hne (i : ℕ) : ¬ (i : ℤ) = j - (cardFactors m : ℤ) := by omega
      simp [hne]
  have hh := (sum_le_sum hb).trans (hsum.trans (harmonic_bound N))
  simp only [sum_const, card_range, nsmul_eq_mul] at hh
  have hLL := (div_lt_iff₀ hε).mp hL
  nlinarith [mul_le_mul_of_nonneg_right hLL.le (show 0 ≤ Real.log N by linarith)]

private lemma divisor_sum (N : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ z ∈ interval N, ∑ d ∈ z.divisors, F d (z / d)) =
      ∑ d ∈ interval N, ∑ m ∈ interval (N / d), F d m := by
  have h (z : ℕ) (hz : z ∈ interval N) :
      z.divisors = (interval N).filter (fun d => d ∣ z) := by
    have hz' := mem_Icc.mp hz
    ext d
    simp only [Nat.mem_divisors, mem_filter, interval, mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hz'.1,
      (Nat.le_of_dvd hz'.1 h.1).trans hz'.2⟩, h.1⟩, fun h => ⟨h.2, by omega⟩⟩
  calc
    _ = ∑ z ∈ interval N, ∑ d ∈ interval N, if d ∣ z then F d (z / d) else 0 := by
      exact sum_congr rfl fun z hz => by rw [h z hz, sum_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      have hd' : 0 < d := (mem_Icc.mp hd).1
      rw [← sum_filter, mul_interval hd', sum_image (fun _ _ _ _ h => mul_left_cancel₀ hd'.ne' h)]
      exact sum_congr rfl fun m _ => by rw [Nat.mul_div_cancel_left _ hd']

private lemma prime_log_sum (N : ℕ) :
    ∑ d ∈ (interval N).filter Nat.Prime, vonMangoldt d ≤ (Real.log 4 + 4) * N := by
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
  have hEq : ∑ d ∈ interval N, vonMangoldt d = Chebyshev.psi (N : ℝ) := by
    rw [Chebyshev.psi, Nat.floor_natCast]
    refine sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [interval, mem_Icc, mem_Ioc]
    omega
  rw [hEq]
  exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
private lemma sum_vonMangoldt_not_prime_div_le (N : ℕ) :
    ∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), vonMangoldt d / (d : ℝ) ≤ 40 := by
  have hcov : (Icc 1 N).filter (fun d => ¬d.Prime) ⊆
      (range (N + 1)).biUnion fun k =>
        (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime) := by
    intro d hd
    simp only [mem_filter, mem_Icc] at hd
    simp only [mem_biUnion, mem_range, mem_filter, mem_Ico]
    refine ⟨Nat.log 2 d, ?_, ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) d⟩, hd.2⟩
    have hlt : Nat.log 2 d < d := Nat.log_lt_self 2 (by omega)
    omega
  have hdisj : Set.PairwiseDisjoint (range (N + 1) : Set ℕ) fun k =>
      (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime) := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [disjoint_left]
    intro d hda hdb
    simp only [mem_filter, mem_Ico] at hda hdb
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hlt
      omega
  have h1 : ∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), vonMangoldt d / (d : ℝ) ≤
      ∑ k ∈ range (N + 1),
        ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), vonMangoldt d / (d : ℝ) := by
    rw [← sum_biUnion hdisj]
    exact sum_le_sum_of_subset_of_nonneg hcov fun d _ _ =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
  have hstep : ∀ k : ℕ,
      ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), vonMangoldt d / (d : ℝ) ≤
        2 * sqrt 2 * ((k + 1 : ℝ) * (sqrt 2)⁻¹ ^ k) := by
    intro k
    have hpow_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hle_div : ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), vonMangoldt d / (d : ℝ) ≤
        (∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), vonMangoldt d) / ((2 ^ k : ℕ) : ℝ) := by
      rw [sum_div]
      refine sum_le_sum fun d hd => ?_
      have hd_ge : 2 ^ k ≤ d := (mem_Ico.mp (mem_filter.mp hd).1).1
      exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hpow_pos (by exact_mod_cast hd_ge)
    have hsub_psi : ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), vonMangoldt d ≤
        Chebyshev.psi ((2 ^ (k + 1) : ℕ) : ℝ) - Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      intro d hd
      simp only [mem_filter, mem_Ico, mem_Ioc] at hd ⊢
      have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
      exact ⟨⟨by omega, le_of_lt hd.1.2⟩, hd.2⟩
    have hdiff := Chebyshev.psi_sub_theta_le (x := ((2 ^ (k + 1) : ℕ) : ℝ)) (by
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      exact_mod_cast this)
    have hlog2 : Real.log 2 ≤ 1 := by
      have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hsqrt_pow_aux : ∀ j : ℕ, sqrt ((2 : ℝ) ^ j) = (sqrt 2) ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ m ih => rw [pow_succ, sqrt_mul (by positivity), ih, pow_succ]
    have hsqrt_pow : sqrt ((2 ^ (k + 1) : ℕ) : ℝ) = sqrt 2 * (sqrt 2) ^ k := by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ', sqrt_mul (by norm_num), hsqrt_pow_aux]
    have hpow2 : ((2 ^ k : ℕ) : ℝ) = (sqrt 2) ^ k * (sqrt 2) ^ k := by
      rw [← mul_pow, mul_self_sqrt (by norm_num)]; norm_cast
    have hlog_pow : Real.log ((2 ^ (k + 1) : ℕ) : ℝ) ≤ (k + 1 : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
      push_cast
      nlinarith
    have hnum : 2 * sqrt ((2 ^ (k + 1) : ℕ) : ℝ) * Real.log ((2 ^ (k + 1) : ℕ) : ℝ) ≤
        2 * sqrt 2 * (sqrt 2) ^ k * (k + 1 : ℝ) := by
      rw [hsqrt_pow]
      have hpos1 : 0 ≤ 2 * (sqrt 2 * (sqrt 2) ^ k) := by positivity
      nlinarith
    calc ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), vonMangoldt d / (d : ℝ)
        ≤ (2 * sqrt ((2 ^ (k + 1) : ℕ) : ℝ) * Real.log ((2 ^ (k + 1) : ℕ) : ℝ)) /
            ((2 ^ k : ℕ) : ℝ) := by
          exact le_trans hle_div (div_le_div_of_nonneg_right (le_trans hsub_psi hdiff) hpow_pos.le)
      _ ≤ (2 * sqrt 2 * (sqrt 2) ^ k * (k + 1 : ℝ)) / ((2 ^ k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum hpow_pos.le
      _ = 2 * sqrt 2 * ((k + 1 : ℝ) * (sqrt 2)⁻¹ ^ k) := by
          rw [hpow2, inv_pow]
          have hs_ne : (sqrt 2) ^ k ≠ 0 := by positivity
          field_simp [hs_ne]
  set r : ℝ := (sqrt 2)⁻¹
  have hs2_gt : (7 : ℝ) / 5 < sqrt 2 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2_lt : sqrt 2 < (3 : ℝ) / 2 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 5 / 7 := by
    rw [show r = (sqrt 2)⁻¹ from rfl, inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  have h1mr_ge : (2 : ℝ) / 7 < 1 - r := by linarith
  have h1mr_pos : 0 < 1 - r := by linarith
  have hident : ∀ M : ℕ, (1 - r) * ∑ k ∈ range M, ((k + 1 : ℝ) * r ^ k) =
      (∑ k ∈ range M, r ^ k) - (M : ℝ) * r ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ, mul_add, ih]
      push_cast
      rw [pow_succ]
      ring
  have hgeom0 : ∀ M : ℕ, (1 - r) * ∑ k ∈ range M, r ^ k = 1 - r ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hgeom : ∑ k ∈ range (N + 1), ((k + 1 : ℝ) * r ^ k) ≤ 1 / (1 - r) ^ 2 := by
    rw [le_div_iff₀ (pow_pos h1mr_pos 2)]
    have hA : (1 - r) * ∑ k ∈ range (N + 1), ((k + 1 : ℝ) * r ^ k) ≤
        ∑ k ∈ range (N + 1), r ^ k := by
      rw [hident]
      have : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * r ^ (N + 1) := by positivity
      linarith
    have hB : (1 - r) * ∑ k ∈ range (N + 1), r ^ k ≤ 1 := by
      rw [hgeom0]
      have : (0 : ℝ) ≤ r ^ (N + 1) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left hA h1mr_pos.le
    calc (∑ k ∈ range (N + 1), ((k + 1 : ℝ) * r ^ k)) * (1 - r) ^ 2
        = (1 - r) * ((1 - r) * ∑ k ∈ range (N + 1), ((k + 1 : ℝ) * r ^ k)) := by ring
      _ ≤ (1 - r) * ∑ k ∈ range (N + 1), r ^ k := hmul
      _ ≤ 1 := hB
  have hsum_step : ∑ k ∈ range (N + 1),
      ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), vonMangoldt d / (d : ℝ) ≤
      2 * sqrt 2 * (1 / (1 - r) ^ 2) := by
    calc _ ≤ ∑ k ∈ range (N + 1), (2 * sqrt 2 * ((k + 1 : ℝ) * r ^ k)) :=
            sum_le_sum fun k _ => hstep k
      _ = 2 * sqrt 2 * ∑ k ∈ range (N + 1), ((k + 1 : ℝ) * r ^ k) := by
            rw [mul_sum]
      _ ≤ 2 * sqrt 2 * (1 / (1 - r) ^ 2) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
  have hfinal : 2 * sqrt 2 * (1 / (1 - r) ^ 2) ≤ 40 := by
    have hsq : (4 : ℝ) / 49 ≤ (1 - r) ^ 2 := by nlinarith
    have hinv : 1 / (1 - r) ^ 2 ≤ 49 / 4 := by
      rw [div_le_iff₀ (pow_pos h1mr_pos 2)]
      nlinarith
    nlinarith
  exact le_trans (le_trans h1 hsum_step) hfinal

private noncomputable def countLevel (N : ℕ) (j : ℤ) : ℝ :=
  ∑ m ∈ interval N, level j m

private lemma log_count_upper (N : ℕ) (j : ℤ) :
    ∑ m ∈ interval N, level j m * Real.log (m : ℝ) ≤
      (Real.log 4 + 4) * N * mass N (level (j - 1)) + 40 * N := by
  let F : ℕ → ℕ → ℝ := fun d m => vonMangoldt d * level j (d * m)
  have he : (∑ z ∈ interval N, level j z * Real.log (z : ℝ)) =
      ∑ z ∈ interval N, ∑ d ∈ z.divisors, F d (z / d) := by
    apply sum_congr rfl
    intro z hz
    rw [← vonMangoldt_sum, mul_sum]
    apply sum_congr rfl
    intro d hd
    unfold F
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), mul_comm]
  rw [he, divisor_sum, ← sum_filter_add_sum_filter_not (interval N) Nat.Prime]
  apply add_le_add
  · have hh : ∑ d ∈ (interval N).filter Nat.Prime, ∑ m ∈ interval (N / d), F d m =
        ∑ m ∈ interval N, level (j - 1) m *
          ∑ d ∈ (interval (N / m)).filter Nat.Prime, vonMangoldt d := by
      calc
        _ = ∑ d ∈ (interval N).filter Nat.Prime, ∑ m ∈ interval N,
            if d*m ≤ N then vonMangoldt d * level (j - 1) m else 0 := by
          apply sum_congr rfl
          intro d hd
          have hp := (mem_filter.mp hd).2
          rw [← sum_filter]
          apply sum_congr
          · ext m
            simp only [interval, mem_filter, mem_Icc, Nat.le_div_iff_mul_le hp.pos]
            constructor <;> intro h
            · exact ⟨⟨h.1, le_trans (Nat.le_div_iff_mul_le hp.pos |>.2 h.2) (Nat.div_le_self _ _)⟩,
                by simpa [mul_comm] using h.2⟩
            · exact ⟨h.1.1, by simpa [mul_comm] using h.2⟩
          · intro m hm
            have hm0 : m ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp hm).1).1; omega
            simp only [F, level, cardFactors_mul hp.ne_zero hm0, cardFactors_apply_prime hp,
              Nat.cast_add, Nat.cast_one, show ∀ k : ℤ, (1 + k = j) ↔ k = j - 1 by intro k; omega]
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro m hm
          have hm0 : 0 < m := (mem_Icc.mp hm).1
          rw [← sum_filter, mul_sum]
          apply sum_congr
          · ext d
            simp only [interval, mem_filter, mem_Icc, Nat.le_div_iff_mul_le hm0]
            constructor
            · rintro ⟨⟨hd, hp⟩, h⟩
              exact ⟨⟨hd.1, h⟩, hp⟩
            · rintro ⟨⟨hd, h⟩, hp⟩
              exact ⟨⟨⟨hd, (Nat.le_div_iff_mul_le hm0 |>.2 h).trans (Nat.div_le_self _ _)⟩, hp⟩, h⟩
          · intro d hd
            exact mul_comm _ _
    rw [hh]
    unfold mass
    rw [mul_sum]
    apply sum_le_sum
    intro m hm
    have hl : 0 ≤ level (j - 1) m := by unfold level; split_ifs <;> norm_num
    have hc : 0 ≤ Real.log 4 + 4 := by positivity
    have hb := (prime_log_sum (N / m)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_div_le : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / m) hc)
    calc
      _ ≤ level (j - 1) m * ((Real.log 4 + 4) * (N / (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hb hl
      _ = _ := by unfold wt; rw [div_eq_mul_inv]; ring
  · calc
      _ ≤ ∑ d ∈ (interval N).filter (fun d => ¬d.Prime), (N : ℝ) * (vonMangoldt d / d) := by
        apply sum_le_sum
        intro d hd
        calc
          _ ≤ ∑ m ∈ interval (N / d), vonMangoldt d := by
            apply sum_le_sum
            intro m hm
            unfold F level
            split_ifs <;> simp [vonMangoldt_nonneg]
          _ = vonMangoldt d * ((N / d : ℕ) : ℝ) := by
            simp [interval, nsmul_eq_mul, mul_comm]
          _ ≤ _ := by
            rw [show (N : ℝ) * (vonMangoldt d / d) = vonMangoldt d * (N / d) by ring]
            exact mul_le_mul_of_nonneg_left Nat.cast_div_le vonMangoldt_nonneg
      _ ≤ _ := by
        rw [← mul_sum, mul_comm (40 : ℝ)]
        exact mul_le_mul_of_nonneg_left (sum_vonMangoldt_not_prime_div_le N) (Nat.cast_nonneg N)

private lemma eventual_count :
    ∀ᶠ N : ℕ in atTop, ∀ j : ℤ, countLevel N j ≤ (N : ℝ) / 5 := by
  let C := Real.log 4 + 4
  have hC : 0 < C := by dsimp [C]; positivity
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [uniform_mass (1 / (40*C)) (by positivity), hlog.eventually_ge_atTop 1600,
    eventually_ge_atTop (100 : ℕ)] with N hu hlg hN j
  change 1600 ≤ Real.log N at hlg
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsmall : (∑ m ∈ interval (N/10), level j m) ≤ (N : ℝ) / 10 := by
    refine (sum_le_sum (g := fun _ => (1 : ℝ)) (fun m _ => ?_)).trans ?_
    · unfold level
      split_ifs <;> norm_num
    · simpa [interval] using (Nat.cast_div_le : ((N / 10 : ℕ) : ℝ) ≤ (N : ℝ) / 10)
  have hs : interval (N/10) ⊆ interval N := Icc_subset_Icc_right (Nat.div_le_self _ _)
  have hup := log_count_upper N j
  have h1 := mul_le_mul_of_nonneg_left (hu (j-1)) (show 0 ≤ C*N by positivity)
  have he : C * (N : ℝ) * (1 / (40*C) * Real.log N) = N * Real.log N / 40 := by
    field_simp
    <;> ring
  rw [he] at h1
  have h2 := mul_le_mul_of_nonneg_right hlg (Nat.cast_nonneg N : 0 ≤ (N : ℝ))
  have hlow :
      (Real.log N / 2) * (∑ m ∈ interval N \ interval (N/10), level j m) ≤
      ∑ m ∈ interval N, level j m * Real.log (m : ℝ) := by
    rw [mul_sum]
    refine (sum_le_sum fun m hm => ?_).trans
      (sum_le_sum_of_subset_of_nonneg sdiff_subset fun m hm _ => ?_)
    · have h := mem_sdiff.mp hm
      simp only [interval, mem_Icc] at h
      have hh : N/10 < m := by omega
      have h' : (N : ℝ) / 10 ≤ m := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 10)]
        have hh' : N < m * 10 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mp hh
        exact_mod_cast hh'.le
      have hN100 : (100 : ℝ) ≤ N := by exact_mod_cast hN
      have hl := Real.log_le_log (by positivity) h'
      have hl' := Real.log_le_log (by norm_num : (0 : ℝ) < 100) hN100
      rw [Real.log_div hNp.ne' (by norm_num : (10 : ℝ) ≠ 0)] at hl
      rw [show (100 : ℝ) = 10^2 by norm_num, Real.log_pow] at hl'
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left (by push_cast at hl'; linarith)
      unfold level
      split_ifs <;> norm_num
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
      have hl : 0 ≤ level j m := by unfold level; split_ifs <;> norm_num
      exact mul_nonneg hl (Real.log_nonneg hm1)
  have hbig : ∑ m ∈ interval N \ interval (N/10), level j m ≤ (N : ℝ) / 10 := by
    apply le_of_mul_le_mul_left _ (show 0 < Real.log N / 2 by linarith)
    change C * (N : ℝ) * _ + _ ≥ _ at hup
    linarith
  unfold countLevel
  rw [← sum_sdiff (f := level j) hs]
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a070961.main) := by
  intro hm
  have hc : atTop.IsCoboundedUnder (· ≥ ·) (fun n : ℕ => (a n : ℝ) / n) :=
    (show atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ => (a n : ℝ) / n) from
      ⟨1, eventually_map.mpr (Eventually.of_forall ratio_le)⟩).isCoboundedUnder_ge
  have hh : ∀ᶠ n : ℕ in atTop, (8 / 10 : ℝ) ≤ (a n : ℝ) / n := by
    filter_upwards [eventual_count, eventually_ge_atTop 1] with n hn hn1
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h := hn (cardFactors n)
    have he : countLevel n (cardFactors n) + (a n : ℝ) = n := by
      unfold countLevel a level
      simp only [Int.ofNat_inj, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      norm_cast
      unfold interval
      rw [card_filter_add_card_filter_not]
      simp [interval]
    rw [le_div_iff₀ hp]
    linarith
  exact (not_lt_of_ge (le_liminf_of_le hc hh)) hm.2.2
