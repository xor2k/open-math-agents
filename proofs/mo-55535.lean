import OMAStatements.S_mo_55535
import Mathlib

open OMA.S_mo_55535
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

/-- A set with holes of a fixed relative radius at arbitrarily small scales is null. -/
private lemma null_of_holes (S : Set ℝ) {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (holes : ∀ x ∈ S, ∀ ε > 0, ∃ y r, 0 < r ∧ r < ε ∧
      closedBall y (c * r) ⊆ closedBall x r ∧ Disjoint (closedBall y (c * r)) S) :
    volume S = 0 := by
  by_contra hS
  obtain ⟨x, hx, hd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hS
    (Besicovitch.ae_tendsto_measure_inter_div volume S)
  have hc'' : ENNReal.ofReal (1 - c) < 1 := ENNReal.ofReal_lt_one.mpr (by linarith)
  have hev := hd.eventually (lt_mem_nhds hc'')
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨y, r, hr, hrε, hball, hdisj⟩ := holes x hx ε hε
  have hrU : r ∈ U := hεU (by simpa [mem_ball, Real.dist_eq, abs_of_pos hr] using hrε)
  have hlarge : ENNReal.ofReal (1 - c) <
      volume (S ∩ closedBall x r) / volume (closedBall x r) := hsub ⟨hrU, hr⟩
  have hdisj' : Disjoint (closedBall y (c * r)) (S ∩ closedBall x r) :=
    hdisj.mono_right inter_subset_left
  have hsum : volume (closedBall y (c * r)) + volume (S ∩ closedBall x r) ≤
      volume (closedBall x r) := by
    rw [← measure_union' hdisj' measurableSet_closedBall]
    exact measure_mono (union_subset hball inter_subset_right)
  have hsplit : volume (closedBall x r) = volume (closedBall y (c * r)) +
      ENNReal.ofReal (1 - c) * volume (closedBall x r) := by
    rw [Real.volume_closedBall, Real.volume_closedBall, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hsmall : volume (S ∩ closedBall x r) ≤
      ENNReal.ofReal (1 - c) * volume (closedBall x r) :=
    ENNReal.le_of_add_le_add_left (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top)
      (hsum.trans_eq hsplit)
  exact (not_le_of_gt hlarge) ((ENNReal.div_le_iff_le_mul
    (Or.inr ENNReal.ofReal_ne_top)
    (Or.inl (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top))).2 hsmall)

/-- Dirichlet approximation with an arbitrarily large, possibly unreduced denominator. -/
private lemma dirichlet_large (a : ℝ) (Q : ℕ) (hQ : 0 < Q) :
    ∃ (q : ℕ) (p : ℤ), Q ≤ q ∧ |a - (p : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
  obtain ⟨k, hk, hkQ, he⟩ :=
    Real.exists_nat_abs_mul_sub_round_le a (n := Q ^ 3) (by positivity)
  let p := round ((k : ℝ) * a)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [Nat.cast_pow] at he
  have ha : |a - (p : ℝ) / k| ≤ 1 / (((Q : ℝ) ^ 3 + 1) * k) := by
    rw [← div_div, le_div_iff₀ hkR]
    have heq : (a - (p : ℝ) / k) * k = (k : ℝ) * a - p := by
      field_simp
    rwa [← heq, abs_mul, abs_of_pos hkR] at he
  by_cases h : Q ≤ k
  · refine ⟨k, p, h, ha.trans ?_⟩
    have hh : (k : ℝ) ≤ (Q : ℝ) ^ 3 := by exact_mod_cast hkQ
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]
    gcongr
    linarith
  · refine ⟨Q * k, (Q : ℤ) * p, by nlinarith, ?_⟩
    rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_div_mul_left _ _ hQR.ne']
    refine ha.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have hh : (k : ℝ) ≤ Q := by exact_mod_cast (le_of_not_ge h)
    have hmul := mul_le_mul_of_nonneg_left hh (sq_nonneg (Q : ℝ))
    rw [mul_pow, sq (k : ℝ), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hkR.le
    nlinarith

private def nearRat (K q : ℕ) (p : ℤ) (a : ℝ) : Prop :=
  |a - (p : ℝ) / q| ≤ 1 / (8 * (K : ℝ) * (q : ℝ) ^ 2)

/-- The Dirichlet intervals can be shrunk by any fixed positive factor almost everywhere. -/
private lemma ae_nearRat (K : ℕ) (hK : 2 ≤ K) (N : ℕ) :
    ∀ᵐ a : ℝ ∂volume, ∃ (q : ℕ) (p : ℤ), N + 1 ≤ q ∧ nearRat K q p a := by
  rw [ae_iff]
  apply null_of_holes (c := 1 / (16 * (K : ℝ)))
  · positivity
  · have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
    rw [div_lt_one (by positivity)]
    linarith
  intro a _ ε hε
  obtain ⟨Q, hQ⟩ := exists_nat_gt (2 / ε)
  obtain ⟨q, p, hq, ha⟩ := dirichlet_large a (Q + N + 1) (by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hqQ : (Q : ℝ) ≤ q := by exact_mod_cast (show Q ≤ q by omega)
  have hqε : 2 / ε < (q : ℝ) ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hq1 (show (0 : ℝ) ≤ q by positivity)
    rw [one_mul, ← sq] at hh
    exact (hQ.trans_le hqQ).trans_le hh
  have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  let r : ℝ := 2 / (q : ℝ) ^ 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrε : r < ε := by
    dsimp [r]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀ hε).mp hqε]
  have hrad : (1 / (16 * (K : ℝ))) * r = 1 / (8 * (K : ℝ) * (q : ℝ) ^ 2) := by
    dsimp [r]
    ring
  have hc : 1 / (16 * (K : ℝ)) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  refine ⟨(p : ℝ) / q, r, hr, hrε, ?_, ?_⟩
  · intro x hx
    apply mem_closedBall.mpr
    have hh := (mem_closedBall.mp hx).trans (mul_le_mul_of_nonneg_right hc hr.le)
    have ht : dist ((p : ℝ) / q) a ≤ r / 2 := by
      rw [dist_comm, Real.dist_eq]
      convert ha using 1
      dsimp [r]
      ring
    linarith [dist_triangle x ((p : ℝ) / q) a]
  · refine Set.disjoint_left.mpr fun x hx hxS => hxS ?_
    exact ⟨q, p, by omega, by simpa only [nearRat, mem_closedBall, Real.dist_eq, hrad] using hx⟩

private def goodIntercept (q : ℕ) (b : ℝ) : Prop :=
  ∃ m : ℤ, |(q : ℝ) * (b + 1 / 2) - ((m : ℝ) + 1 / 2)| ≤ 1 / 4

/-- Each sufficiently fine intercept grid supplies a hole in the exceptional set. -/
private lemma ae_goodIntercept (a : ℝ) (K N : ℕ)
    (ha : ∀ M : ℕ, ∃ (q : ℕ) (p : ℤ), M + 1 ≤ q ∧ nearRat K q p a) :
    ∀ᵐ b : ℝ ∂volume,
      ∃ (q : ℕ) (p : ℤ), N + 1 ≤ q ∧ nearRat K q p a ∧ goodIntercept q b := by
  rw [ae_iff]
  refine null_of_holes _ (c := 1 / 4) (by norm_num) (by norm_num) ?_
  intro x _ ε hε
  obtain ⟨Q, hQ⟩ := exists_nat_gt (1 / ε)
  obtain ⟨q, p, hq, hap⟩ := ha (Q + N)
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqQ : (Q : ℝ) ≤ q := by exact_mod_cast (show Q ≤ q by omega)
  let r : ℝ := 1 / q
  have hr : 0 < r := by dsimp [r]; positivity
  have hrε : r < ε := by
    exact (one_div_lt hqr hε).2 (hQ.trans_le hqQ)
  let m := round ((q : ℝ) * (x + 1 / 2) - 1 / 2)
  let y : ℝ := ((m : ℝ) + 1 / 2) / q - 1 / 2
  have hy : ∀ b : ℝ, (q : ℝ) * (b + 1 / 2) - ((m : ℝ) + 1 / 2) =
      (b - y) * q := by
    intro b
    dsimp [y]
    field_simp
    ring
  have hxy : dist x y ≤ r / 2 := by
    have hh := abs_sub_round ((q : ℝ) * (x + 1 / 2) - 1 / 2)
    change |(q : ℝ) * (x + 1 / 2) - 1 / 2 - (m : ℝ)| ≤ 1 / 2 at hh
    rw [sub_sub, add_comm (1 / 2 : ℝ), hy, abs_mul, abs_of_pos hqr] at hh
    rw [Real.dist_eq]
    dsimp [r]
    rw [div_div, mul_comm (q : ℝ) 2, ← div_div, le_div_iff₀ hqr]
    exact hh
  refine ⟨y, r, hr, hrε, ?_, ?_⟩
  · intro b hb
    have hb' := mem_closedBall.mp hb
    apply mem_closedBall.mpr
    linarith [dist_triangle b y x, dist_comm y x]
  · refine Set.disjoint_left.mpr fun b hb hbS => hbS ⟨q, p, by omega, hap, m, ?_⟩
    rw [hy, abs_mul, abs_of_pos hqr]
    have hb' : |b - y| ≤ 1 / 4 * r := by simpa only [mem_closedBall, Real.dist_eq] using hb
    calc
      |b - y| * (q : ℝ) ≤ (1 / 4 * r) * q := mul_le_mul_of_nonneg_right hb' hqr.le
      _ = 1 / 4 := by dsimp [r]; field_simp

/-- The rounded samples are constant throughout a small slope interval. -/
private lemma round_stable {q n : ℕ} {p m : ℤ} {b s : ℝ}
    (hq : 0 < q) (hn : 0 < n)
    (hb : |(q : ℝ) * (b + 1 / 2) - ((m : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hs : |s - (p : ℝ) / q| ≤ 1 / (8 * (q : ℝ) * (n : ℝ)))
    (i : ℕ) (hi : i ≤ n) :
    round ((i : ℝ) * s + b) = ⌊(((i : ℤ) * p + m : ℤ) : ℝ) / q⌋ := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hiR : (i : ℝ) ≤ n := by exact_mod_cast hi
  let z : ℤ := (i : ℤ) * p + m
  let k := ⌊(z : ℝ) / q⌋
  have hk := Int.floor_eq_iff.mp (show ⌊(z : ℝ) / q⌋ = k from rfl)
  have hklo := (le_div_iff₀ hqr).mp hk.1
  have hkhi := (div_lt_iff₀ hqr).mp hk.2
  have hkhi' : (z : ℝ) + 1 ≤ ((k : ℝ) + 1) * q := by
    have h : z < (k + 1) * (q : ℤ) := by exact_mod_cast hkhi
    exact_mod_cast (show z + 1 ≤ (k + 1) * (q : ℤ) by omega)
  have hqi : (q : ℝ) * i ≤ (q : ℝ) * n := mul_le_mul_of_nonneg_left hiR hqr.le
  have hpert : |((q : ℝ) * i) * (s - (p : ℝ) / q)| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ) * i)]
    calc
      (q : ℝ) * i * |s - (p : ℝ) / q| ≤
          ((q : ℝ) * n) * (1 / (8 * (q : ℝ) * n)) :=
        mul_le_mul hqi hs (abs_nonneg _) (by positivity)
      _ = 1 / 8 := by field_simp
  have heq : (q : ℝ) * ((i : ℝ) * s + b + 1 / 2) =
      (z : ℝ) + 1 / 2 + ((q : ℝ) * i) * (s - (p : ℝ) / q) +
        ((q : ℝ) * (b + 1 / 2) - ((m : ℝ) + 1 / 2)) := by
    push_cast [z]
    field_simp
    ring
  rw [round_eq, Int.floor_eq_iff]
  have hb' := abs_le.mp hb
  have hp' := abs_le.mp hpert
  change (k : ℝ) ≤ (i : ℝ) * s + b + 1 / 2 ∧
      (i : ℝ) * s + b + 1 / 2 < (k : ℝ) + 1
  constructor
  · apply (mul_le_mul_iff_right₀ hqr).mp
    rw [heq]
    nlinarith [hb'.1, hp'.1]
  · apply (mul_lt_mul_iff_right₀ hqr).mp
    rw [heq]
    nlinarith [hb'.2, hp'.2]

private lemma slope_between {n : ℕ} {a b s : ℝ}
    (hs : ∀ i : ℕ, i ≤ n → round ((i : ℝ) * a + b) = round ((i : ℝ) * s + b))
    {ij : ℕ × ℕ} (hij : ij ∈ pairs n) :
    lower a b ij ≤ s ∧ s ≤ upper a b ij := by
  obtain ⟨i, j⟩ := ij
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hij
  have hi := hs i hij.1.1.2
  have hj := hs j hij.1.2.2
  have hpos : (0 : ℝ) < (j : ℝ) - i := sub_pos.mpr (by exact_mod_cast hij.2)
  have he₁ := abs_le.mp (abs_sub_round ((i : ℝ) * s + b))
  have he₂ := abs_le.mp (abs_sub_round ((j : ℝ) * s + b))
  constructor
  · simp only [lower, hi, hj, Int.cast_sub]
    rw [div_le_iff₀ hpos]
    nlinarith [he₁.2, he₂.1]
  · simp only [upper, hi, hj, Int.cast_sub]
    rw [le_div_iff₀ hpos]
    nlinarith [he₁.1, he₂.2]

/-- A slope interval of width (1/(4qn)) gives a lower bound of (n/(4q))
for the scaled width. -/
private lemma scaled_lower_bound {K q : ℕ} {p : ℤ} {a b : ℝ} (hK : 2 ≤ K) (hq : 0 < q)
    (ha : nearRat K q p a) (hb : goodIntercept q b) :
    (K : ℝ) / 4 ≤ f (K * q) a b * ((K * q : ℕ) : ℝ) ^ 2 := by
  obtain ⟨m, hm⟩ := hb
  let n := K * q
  have hn : 2 ≤ n := by dsimp [n]; nlinarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  let r : ℝ := (p : ℝ) / q
  let d : ℝ := 1 / (8 * (q : ℝ) * (n : ℝ))
  have hd : 0 < d := by dsimp [d]; positivity
  have ha' : |a - r| ≤ d := by
    unfold nearRat at ha
    convert ha using 1
    dsimp [d, n]
    push_cast
    ring
  have hagree (s : ℝ) (hs : |s - r| ≤ d) (i : ℕ) (hi : i ≤ n) :
      round ((i : ℝ) * a + b) = round ((i : ℝ) * s + b) :=
    (round_stable hq (by omega) hm ha' i hi).trans (round_stable hq (by omega) hm hs i hi).symm
  have h₁ : |r - d - r| ≤ d := by
    rw [show r - d - r = -d by ring, abs_neg, abs_of_pos hd]
  have h₂ : |r + d - r| ≤ d := by
    rw [show r + d - r = d by ring, abs_of_pos hd]
  have hne : (pairs n).Nonempty := ⟨(1, 2), by simp [pairs, hn, show 1 ≤ n by omega]⟩
  have hsup : (pairs n).sup' hne (lower a b) ≤ r - d :=
    Finset.sup'_le _ _ fun _ hij => (slope_between (hagree _ h₁) hij).1
  have hinf : r + d ≤ (pairs n).inf' hne (upper a b) :=
    Finset.le_inf' _ _ fun _ hij => (slope_between (hagree _ h₂) hij).2
  have hf : 2 * d ≤ f n a b := by
    rw [f, dif_pos hne]
    linarith
  calc
    (K : ℝ) / 4 = (2 * d) * (n : ℝ) ^ 2 := by
      dsimp [d, n]
      push_cast
      have hKR : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
      field_simp
      ring
    _ ≤ f n a b * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hf (sq_nonneg _)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_55535.main) := by
  intro h
  have ha : ∀ᵐ a : ℝ ∂volume, ∀ K N : ℕ, ∃ (q : ℕ) (p : ℤ),
      N + 1 ≤ q ∧ nearRat (K + 2) q p a := by
    exact ae_all_iff.2 fun K => ae_all_iff.2 fun N => ae_nearRat (K + 2) (by omega) N
  obtain ⟨a, ha', hmain⟩ := (ha.and (Measure.ae_ae_of_ae_prod h)).exists
  have hb : ∀ᵐ b : ℝ ∂volume, ∀ K N : ℕ, ∃ (q : ℕ) (p : ℤ),
      N + 1 ≤ q ∧ nearRat (K + 2) q p a ∧ goodIntercept q b :=
    ae_all_iff.2 fun K => ae_all_iff.2 fun N => ae_goodIntercept a (K + 2) N (ha' K)
  obtain ⟨b, hb', hbO⟩ := (hb.and hmain).exists
  obtain ⟨C, hC⟩ := hbO.bound
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * C)
  obtain ⟨q, p, hq, hap, hbq⟩ := hb' K N
  let n := (K + 2) * q
  have hn : N ≤ n := by dsimp [n]; nlinarith
  have hqpos : 0 < q := by omega
  have hn' : 0 < (n : ℝ) := by
    have : 0 < n := by dsimp [n]; positivity
    exact_mod_cast this
  have hex := scaled_lower_bound (by omega : 2 ≤ K + 2) hqpos hap hbq
  have hupper := hN n hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / (n : ℝ) ^ 2)]
    at hupper
  have hf : f n a b ≤ C / (n : ℝ) ^ 2 := by
    rw [← mul_one_div]
    exact (le_abs_self _).trans hupper
  have hle : f n a b * (n : ℝ) ^ 2 ≤ C := (le_div_iff₀ (by positivity)).mp hf
  have hK' : (K : ℝ) ≤ ((K + 2 : ℕ) : ℝ) := by exact_mod_cast (show K ≤ K + 2 by omega)
  have hcontr := hex.trans hle
  linarith
