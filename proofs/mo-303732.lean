import OMAStatements.S_mo_303732

/-!
# Proof of existence of a weight function on fewer than 3p points of F_p^2

For any prime `p > 10` and primitive `p`-th root of unity `ω ∈ ℂ`, we construct a weight
function `w` supported on `S = {(x, 0)} ∪ {(0, y)} ∪ {(x, x)}` of size `|S| ≤ 3p - 1 < 3p`.
Using `f(x) = 1` for `1 ≤ x ≤ (p-1)/2`, `f(x) = -ω^{p-x}` for `(p-1)/2 < x < p`, and `f(0) = 0`,
we have `f(x) + ω^{(-x).val} f(-x) = 0` for all `x`, while `∑ z, f(z) ≠ 0`. Setting
`w(0,0) = -∑ z, f(z)`, `w(x,0) = f(x)`, `w(0,y) = f(y)`, and `w(x,x) = -f(x)` for `x, y ≠ 0`
gives vanishing row, column, and twisted diagonal sums and nonzero weight on every point of `S`,
hence meeting every affine line in `F_p^2`.
-/

namespace OMA.Proof_mo_303732

open scoped BigOperators

noncomputable def f (p : ℕ) (ω : ℂ) (x : ZMod p) : ℂ :=
  if x = 0 then 0
  else if x.val ≤ (p - 1) / 2 then 1
  else -(ω ^ ((-x).val))

noncomputable def w (p : ℕ) [NeZero p] (ω : ℂ) (s : ZMod p × ZMod p) : ℂ :=
  if s.1 = 0 ∧ s.2 = 0 then -(∑ z : ZMod p, f p ω z)
  else if s.2 = 0 then f p ω s.1
  else if s.1 = 0 then f p ω s.2
  else if s.2 = s.1 then -(f p ω s.1)
  else 0

lemma odd_of_prime_gt_ten {p : ℕ} (hp : Nat.Prime p) (hp10 : 10 < p) :
    p = 2 * ((p - 1) / 2) + 1 := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  omega

lemma val_neg_eq {p : ℕ} [Fact (Nat.Prime p)] {x : ZMod p} (hx : x ≠ 0) :
    (-x).val = p - x.val := by
  have hp : Nat.Prime p := Fact.out
  have hpos : 0 < p := hp.pos
  have hlt1 : x.val < p := ZMod.val_lt x
  have hlt2 : (-x).val < p := ZMod.val_lt (-x)
  have hx0 : x.val ≠ 0 := by
    intro h
    apply hx
    exact (ZMod.val_eq_zero x).mp h
  have hnx0 : (-x).val ≠ 0 := by
    intro h
    apply hx
    have : -x = 0 := (ZMod.val_eq_zero (-x)).mp h
    simpa using congrArg Neg.neg this
  have hadd : (x.val + (-x).val) % p = 0 := by
    rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
  rcases Nat.dvd_of_mod_eq_zero hadd with ⟨q, hq⟩
  have hsum_pos : 0 < x.val + (-x).val := by omega
  have hsum_lt : x.val + (-x).val < 2 * p := by omega
  have hq1 : q = 1 := by nlinarith
  subst hq1
  rw [mul_one] at hq
  omega

lemma f_pair_eq_zero {p : ℕ} [Fact (Nat.Prime p)] (hp10 : 10 < p)
    {ω : ℂ} (hω : IsPrimitiveRoot ω p) (x : ZMod p) :
    f p ω x + ω ^ ((-x).val) * f p ω (-x) = 0 := by
  have hp : Nat.Prime p := Fact.out
  have hodd := odd_of_prime_gt_ten hp hp10
  by_cases hx : x = 0
  · subst hx
    simp [f]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    have hvnx : (-x).val = p - x.val := val_neg_eq hx
    have hvx : x.val = p - (-x).val := by
      have hlt : x.val < p := ZMod.val_lt x
      omega
    have hx_pos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
    have hlt : x.val < p := ZMod.val_lt x
    by_cases hhalf : x.val ≤ (p - 1) / 2
    · have hnhalf : ¬ ((-x).val ≤ (p - 1) / 2) := by omega
      simp only [f, hx, hnx, ↓reduceIte, hhalf, hnhalf, neg_neg]
      rw [mul_neg, ← pow_add, hvnx]
      have hexp : p - x.val + x.val = p := by omega
      rw [hexp, hω.pow_eq_one]
      ring
    · have hnhalf : (-x).val ≤ (p - 1) / 2 := by omega
      simp only [f, hx, hnx, ↓reduceIte, hhalf, hnhalf]
      ring

lemma omega_ne_zero {p : ℕ} (hp10 : 10 < p) {ω : ℂ} (hω : IsPrimitiveRoot ω p) : ω ≠ 0 := by
  intro h0
  have hpow := hω.pow_eq_one
  rw [h0, zero_pow (by omega)] at hpow
  exact zero_ne_one hpow

lemma f_ne_zero {p : ℕ} [Fact (Nat.Prime p)] (hp10 : 10 < p)
    {ω : ℂ} (hω : IsPrimitiveRoot ω p) {x : ZMod p} (hx : x ≠ 0) :
    f p ω x ≠ 0 := by
  dsimp [f]
  rw [if_neg hx]
  split_ifs
  · exact one_ne_zero
  · exact neg_ne_zero.mpr (pow_ne_zero _ (omega_ne_zero hp10 hω))

lemma re_pow_lt_one {p : ℕ} (hp10 : 10 < p) {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    {k : ℕ} (hk0 : 0 < k) (hkp : k < p) :
    (ω ^ k).re < 1 := by
  have hnorm_pow : ‖ω‖ ^ p = 1 := by
    rw [← norm_pow, hω.pow_eq_one, norm_one]
  have hnorm1 : ‖ω‖ = 1 := by
    have hnonneg : 0 ≤ ‖ω‖ := norm_nonneg ω
    have hp0 : p ≠ 0 := by omega
    exact (pow_left_inj₀ hnonneg zero_le_one hp0).mp (by simpa using hnorm_pow)
  have hnorm_k : ‖ω ^ k‖ = 1 := by
    rw [norm_pow, hnorm1, one_pow]
  have hns : (ω ^ k).re ^ 2 + (ω ^ k).im ^ 2 = 1 := by
    have hsq : Complex.normSq (ω ^ k) = ‖ω ^ k‖ ^ 2 := Complex.normSq_eq_norm_sq (ω ^ k)
    rw [Complex.normSq_apply, hnorm_k, one_pow] at hsq
    nlinarith
  have hne1 : ω ^ k ≠ 1 := by
    intro h1
    have hdvd : p ∣ k := (hω.pow_eq_one_iff_dvd k).mp h1
    exact Nat.not_dvd_of_pos_of_lt hk0 hkp hdvd
  by_contra hge
  push Not at hge
  have him0 : (ω ^ k).im = 0 := by nlinarith
  have hre1 : (ω ^ k).re = 1 := by nlinarith
  apply hne1
  exact Complex.ext hre1 him0

lemma sum_f_ne_zero {p : ℕ} [Fact (Nat.Prime p)] (hp10 : 10 < p)
    {ω : ℂ} (hω : IsPrimitiveRoot ω p) :
    ∑ z : ZMod p, f p ω z ≠ 0 := by
  have hp : Nat.Prime p := Fact.out
  have hodd := odd_of_prime_gt_ten hp hp10
  let A : Finset (ZMod p) := Finset.univ.filter (fun z => z ≠ 0 ∧ z.val ≤ (p - 1) / 2)
  let B : Finset (ZMod p) := Finset.univ.filter (fun z => z ≠ 0 ∧ ¬ z.val ≤ (p - 1) / 2)
  have hsplit : ∑ z : ZMod p, f p ω z =
      (∑ z : ZMod p, if z ∈ A then f p ω z else 0) +
      (∑ z : ZMod p, if z ∈ B then f p ω z else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro z _
    by_cases hz : z = 0
    · subst hz
      have hA : (0 : ZMod p) ∉ A := by simp [A]
      have hB : (0 : ZMod p) ∉ B := by simp [B]
      simp [f, hA]
    · by_cases hhalf : z.val ≤ (p - 1) / 2
      · have hA : z ∈ A := by simp [A, hz, hhalf]
        have hB : z ∉ B := by simp [B, hhalf]
        simp [hA, hB]
      · have hA : z ∉ A := by simp [A, hhalf]
        have hB : z ∈ B := by simp [B, hz]; omega
        simp [hA, hB]
  have hB_eq : (∑ z : ZMod p, if z ∈ B then f p ω z else 0) =
      ∑ z : ZMod p, if z ∈ A then -(ω ^ z.val) else 0 := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod p))]
    refine Finset.sum_congr rfl ?_
    intro z _
    dsimp [Equiv.neg]
    by_cases hz : z = 0
    · subst hz
      have hA : (0 : ZMod p) ∉ A := by simp [A]
      have hB : -(0 : ZMod p) ∉ B := by simp [B]
      simp [f, hA]
    · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
      have hvnz : (-z).val = p - z.val := val_neg_eq hz
      have hlt : z.val < p := ZMod.val_lt z
      have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h => hz ((ZMod.val_eq_zero z).mp h))
      by_cases hhalf : z.val ≤ (p - 1) / 2
      · have hnhalf : ¬ (-z).val ≤ (p - 1) / 2 := by omega
        have hA : z ∈ A := by simp [A, hz, hhalf]
        have hB : -z ∈ B := by simp [B, hnz]; omega
        simp only [hB, hA, ↓reduceIte, f, hnz, hnhalf, neg_neg]
      · have hnhalf : (-z).val ≤ (p - 1) / 2 := by omega
        have hA : z ∉ A := by simp [A, hhalf]
        have hB : -z ∉ B := by simp [B, hnhalf]
        simp [hA, hB]
  have hA_eq : (∑ z : ZMod p, if z ∈ A then f p ω z else 0) =
      ∑ z : ZMod p, if z ∈ A then (1 : ℂ) else 0 := by
    refine Finset.sum_congr rfl ?_
    intro z _
    by_cases hz : z ∈ A
    · have hz' := hz
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hz'
      simp [hz, f, hz'.1, hz'.2]
    · simp [hz]
  have hsum_comb : ∑ z : ZMod p, f p ω z = ∑ z ∈ A, (1 - ω ^ z.val) := by
    rw [hsplit, hA_eq, hB_eq, ← Finset.sum_add_distrib]
    have h1 : (∑ x : ZMod p, ((if x ∈ A then (1 : ℂ) else 0) + if x ∈ A then -(ω ^ x.val) else 0)) =
        ∑ x : ZMod p, if x ∈ A then (1 - ω ^ x.val) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro x _
      split_ifs <;> ring
    rw [h1, ← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hre : (∑ z : ZMod p, f p ω z).re = ∑ z ∈ A, (1 - (ω ^ z.val).re) := by
    rw [hsum_comb, Complex.re_sum]
    refine Finset.sum_congr rfl ?_
    intro z _
    simp
  have h1A : (1 : ZMod p) ∈ A := by
    have : NeZero p := ⟨by omega⟩
    have h1_ne : (1 : ZMod p) ≠ 0 := by
      intro h
      have hval := congrArg ZMod.val h
      rw [ZMod.val_one p, ZMod.val_zero] at hval
      omega
    have hval1 : (1 : ZMod p).val = 1 := ZMod.val_one p
    simp [A, h1_ne, hval1]
    omega
  have hpos_sum : 0 < (∑ z : ZMod p, f p ω z).re := by
    rw [hre]
    refine Finset.sum_pos ?_ ⟨1, h1A⟩
    intro z hz
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hz_pos : 0 < z.val := Nat.pos_of_ne_zero (fun h => hz.1 ((ZMod.val_eq_zero z).mp h))
    have hz_lt : z.val < p := ZMod.val_lt z
    exact sub_pos.mpr (re_pow_lt_one hp10 hω hz_pos hz_lt)
  intro h0
  rw [h0, Complex.zero_re] at hpos_sum
  exact lt_irrefl 0 hpos_sum

lemma row_sum_zero {p : ℕ} [Fact (Nat.Prime p)] (y : ZMod p) (ω : ℂ) :
    (∑ x : ZMod p, w p ω (x, y)) = 0 := by
  by_cases hy : y = 0
  · subst hy
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
    have hw0 : w p ω (0, 0) = -(∑ z : ZMod p, f p ω z) := by simp [w]
    have hrest : ∑ x ∈ Finset.univ.erase (0 : ZMod p), w p ω (x, 0) =
        ∑ x ∈ Finset.univ.erase (0 : ZMod p), f p ω x := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
      simp [w, hx0]
    have hsumf : ∑ z : ZMod p, f p ω z =
        ∑ x ∈ Finset.univ.erase (0 : ZMod p), f p ω x := by
      rw [← Finset.add_sum_erase Finset.univ (f p ω) (Finset.mem_univ (0 : ZMod p))]
      have hf0 : f p ω 0 = 0 := by simp [f]
      rw [hf0, zero_add]
    rw [hw0, hrest, hsumf]
    ring
  · have hsub : ∑ x : ZMod p, w p ω (x, y) = ∑ x ∈ ({0, y} : Finset (ZMod p)), w p ω (x, y) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro x _ hxnot
      have hx0 : x ≠ 0 := fun h => hxnot (by simp [h])
      have hxy : x ≠ y := fun h => hxnot (by simp [h])
      simp [w, hx0, hy, hxy.symm]
    rw [hsub, Finset.sum_pair (Ne.symm hy)]
    have hw0y : w p ω (0, y) = f p ω y := by simp [w, hy]
    have hwyy : w p ω (y, y) = -(f p ω y) := by simp [w, hy]
    rw [hw0y, hwyy]
    ring

lemma col_sum_zero {p : ℕ} [Fact (Nat.Prime p)] (x : ZMod p) (ω : ℂ) :
    (∑ y : ZMod p, w p ω (x, y)) = 0 := by
  by_cases hx : x = 0
  · subst hx
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
    have hw0 : w p ω (0, 0) = -(∑ z : ZMod p, f p ω z) := by simp [w]
    have hrest : ∑ y ∈ Finset.univ.erase (0 : ZMod p), w p ω (0, y) =
        ∑ y ∈ Finset.univ.erase (0 : ZMod p), f p ω y := by
      refine Finset.sum_congr rfl ?_
      intro y hy
      have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
      simp [w, hy0]
    have hsumf : ∑ z : ZMod p, f p ω z =
        ∑ y ∈ Finset.univ.erase (0 : ZMod p), f p ω y := by
      rw [← Finset.add_sum_erase Finset.univ (f p ω) (Finset.mem_univ (0 : ZMod p))]
      have hf0 : f p ω 0 = 0 := by simp [f]
      rw [hf0, zero_add]
    rw [hw0, hrest, hsumf]
    ring
  · have hsub : ∑ y : ZMod p, w p ω (x, y) = ∑ y ∈ ({0, x} : Finset (ZMod p)), w p ω (x, y) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro y _ hynot
      have hy0 : y ≠ 0 := fun h => hynot (by simp [h])
      have hyx : y ≠ x := fun h => hynot (by simp [h])
      simp [w, hx, hy0, hyx]
    rw [hsub, Finset.sum_pair (Ne.symm hx)]
    have hwx0 : w p ω (x, 0) = f p ω x := by simp [w, hx]
    have hwxx : w p ω (x, x) = -(f p ω x) := by simp [w, hx]
    rw [hwx0, hwxx]
    ring

lemma diag_sum_zero {p : ℕ} [Fact (Nat.Prime p)] (hp10 : 10 < p)
    {ω : ℂ} (hω : IsPrimitiveRoot ω p) (b : ZMod p) :
    (∑ x : ZMod p, ω ^ x.val * w p ω (x, x + b)) = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [add_zero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
    have hw0 : ω ^ (0 : ZMod p).val * w p ω (0, 0) = -(∑ z : ZMod p, f p ω z) := by
      simp [w]
    have hrest : ∑ x ∈ Finset.univ.erase (0 : ZMod p), ω ^ x.val * w p ω (x, x) =
        -(∑ x : ZMod p, ω ^ x.val * f p ω x) := by
      rw [← Finset.add_sum_erase Finset.univ (fun x : ZMod p => ω ^ x.val * f p ω x)
        (Finset.mem_univ (0 : ZMod p))]
      have hf0 : ω ^ (0 : ZMod p).val * f p ω 0 = 0 := by simp [f]
      rw [hf0, zero_add, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
      simp [w, hx0]
    have hneg : ∑ x : ZMod p, ω ^ x.val * f p ω x = -(∑ z : ZMod p, f p ω z) := by
      rw [← Equiv.sum_comp (Equiv.neg (ZMod p))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro z _
      dsimp [Equiv.neg]
      have hpair := f_pair_eq_zero hp10 hω z
      exact eq_neg_of_add_eq_zero_right hpair
    rw [hw0, hrest, hneg]
    ring
  · have hnb : -b ≠ 0 := neg_ne_zero.mpr hb
    have hsub : ∑ x : ZMod p, ω ^ x.val * w p ω (x, x + b) =
        ∑ x ∈ ({0, -b} : Finset (ZMod p)), ω ^ x.val * w p ω (x, x + b) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro x _ hxnot
      have hx0 : x ≠ 0 := fun h => hxnot (by simp [h])
      have hxb : x + b ≠ 0 := by
        intro h
        apply hxnot
        have : x = -b := eq_neg_of_add_eq_zero_left h
        simp [this]
      have hne : x + b ≠ x := by
        intro h
        apply hb
        simpa using h
      simp [w, hx0, hxb, hne]
    rw [hsub, Finset.sum_pair (Ne.symm hnb)]
    have hw0 : ω ^ (0 : ZMod p).val * w p ω (0, 0 + b) = f p ω b := by
      simp [w, hb]
    have hwnb : ω ^ (-b).val * w p ω (-b, -b + b) = ω ^ (-b).val * f p ω (-b) := by
      simp [w, hnb]
    rw [hw0, hwnb]
    exact f_pair_eq_zero hp10 hω b

lemma blocking {p : ℕ} [Fact (Nat.Prime p)] (hp10 : 10 < p)
    {ω : ℂ} (hω : IsPrimitiveRoot ω p) (a b u v : ZMod p) (huv : u ≠ 0 ∨ v ≠ 0) :
    ∃ t : ZMod p, w p ω (a + t * u, b + t * v) ≠ 0 := by
  by_cases hu : u ≠ 0
  · refine ⟨-a * u⁻¹, ?_⟩
    have hfst : a + (-a * u⁻¹) * u = 0 := by
      calc a + (-a * u⁻¹) * u = a - a * (u⁻¹ * u) := by ring
        _ = a - a * 1 := by rw [inv_mul_cancel₀ hu]
        _ = 0 := by ring
    rw [hfst]
    by_cases hsnd : b + (-a * u⁻¹) * v = 0
    · rw [hsnd]
      have hw : w p ω (0, 0) = -(∑ z : ZMod p, f p ω z) := by simp [w]
      rw [hw]
      exact neg_ne_zero.mpr (sum_f_ne_zero hp10 hω)
    · have hw : w p ω (0, b + (-a * u⁻¹) * v) = f p ω (b + (-a * u⁻¹) * v) := by
        dsimp only [w]
        rw [if_neg (fun h => hsnd h.2), if_neg hsnd, if_pos rfl]
      rw [hw]
      exact f_ne_zero hp10 hω hsnd
  · push Not at hu
    have hv : v ≠ 0 := huv.resolve_left (not_not.mpr hu)
    refine ⟨-b * v⁻¹, ?_⟩
    have hsnd : b + (-b * v⁻¹) * v = 0 := by
      calc b + (-b * v⁻¹) * v = b - b * (v⁻¹ * v) := by ring
        _ = b - b * 1 := by rw [inv_mul_cancel₀ hv]
        _ = 0 := by ring
    rw [hsnd]
    by_cases hfst : a + (-b * v⁻¹) * u = 0
    · rw [hfst]
      have hw : w p ω (0, 0) = -(∑ z : ZMod p, f p ω z) := by simp [w]
      rw [hw]
      exact neg_ne_zero.mpr (sum_f_ne_zero hp10 hω)
    · have hw : w p ω (a + (-b * v⁻¹) * u, 0) = f p ω (a + (-b * v⁻¹) * u) := by
        dsimp only [w]
        rw [if_neg (fun h => hfst h.1), if_pos rfl]
      rw [hw]
      exact f_ne_zero hp10 hω hfst

end OMA.Proof_mo_303732

theorem OMA.solution : type_of% @OMA.S_mo_303732.main := by
  intro p hp hp10 ω hω
  let L1 : Finset (ZMod p × ZMod p) := Finset.univ.image (fun x : ZMod p => (x, 0))
  let L2 : Finset (ZMod p × ZMod p) := Finset.univ.image (fun y : ZMod p => (0, y))
  let L3 : Finset (ZMod p × ZMod p) := Finset.univ.image (fun x : ZMod p => (x, x))
  let S : Finset (ZMod p × ZMod p) := (L1 ∪ L2) ∪ L3
  refine ⟨S, OMA.Proof_mo_303732.w p ω, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hL1 : L1.card ≤ p := by
      calc L1.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_image_le
        _ = p := ZMod.card p
    have hL2 : L2.card ≤ p := by
      calc L2.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_image_le
        _ = p := ZMod.card p
    have hL3 : L3.card ≤ p := by
      calc L3.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_image_le
        _ = p := ZMod.card p
    have h00 : (0, 0) ∈ L1 ∩ L2 := by
      simp [L1, L2]
    have hinter : 1 ≤ (L1 ∩ L2).card := Finset.card_pos.mpr ⟨(0, 0), h00⟩
    have hL12 : (L1 ∪ L2).card + (L1 ∩ L2).card = L1.card + L2.card :=
      Finset.card_union_add_card_inter L1 L2
    have hS : S.card ≤ (L1 ∪ L2).card + L3.card := Finset.card_union_le (L1 ∪ L2) L3
    omega
  · intro ⟨x, y⟩ hs
    have hx : x ≠ 0 := by
      intro hx0
      apply hs
      simp [S, L2, hx0]
    have hy : y ≠ 0 := by
      intro hy0
      apply hs
      simp [S, L1, hy0]
    have hxy : y ≠ x := by
      intro h
      apply hs
      simp [S, L3, h]
    simp [OMA.Proof_mo_303732.w, hx, hy, hxy]
  · intro y
    exact OMA.Proof_mo_303732.row_sum_zero y ω
  · intro x
    exact OMA.Proof_mo_303732.col_sum_zero x ω
  · intro b
    exact OMA.Proof_mo_303732.diag_sum_zero hp10 hω b
  · intro a b u v huv
    exact OMA.Proof_mo_303732.blocking hp10 hω a b u v huv
