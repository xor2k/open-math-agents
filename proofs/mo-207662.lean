import OMAStatements.S_mo_207662
import Mathlib

open OMA.S_mo_207662
open scoped BigOperators

namespace DelPezzoProof

private theorem class_ext {k : ℕ} {a b : DPClass k}
    (hn : a.n = b.n) (hm : ∀ i, a.m i = b.m i) : a = b := by
  cases a
  cases b
  simp_all [funext_iff]

private theorem sum_eq {k : ℕ} (f : Fin k → ℤ) :
    finIntSum k f = ∑ i, f i := by
  induction k with
  | zero => simp [finIntSum]
  | succ k ih =>
    rw [finIntSum, ih, Fin.sum_univ_castSucc]
    rfl

private theorem degree {k : ℕ} (b : DPClass k) :
    acDeg b = 3 * b.n + ∑ i, b.m i := by
  simp [acDeg, dpDot, antiCan, sum_eq, Finset.sum_neg_distrib]

private theorem self_dot {k : ℕ} (b : DPClass k) :
    dpDot b b = b.n * b.n - ∑ i, b.m i * b.m i := by
  simp [dpDot, sum_eq]

private theorem anti_square (k : ℕ) :
    dpDot (antiCan k) (antiCan k) = 9 - (k : ℤ) := by
  simp [self_dot, antiCan, Finset.sum_const]

private theorem degree_add {k : ℕ} (a b : DPClass k) :
    acDeg (dpAdd a b) = acDeg a + acDeg b := by
  simp only [degree, dpAdd, Finset.sum_add_distrib]
  ring

private theorem indecomp_weight {k : ℕ} {Eff : DPClass k → Prop}
    (w : DPClass k → ℤ) (wa : ∀ x y, w (dpAdd x y) = w x + w y)
    (wp : ∀ x, Eff x → 1 ≤ w x) {b : DPClass k} (hb : Eff b) (hw : w b = 1) :
    IsIndecomposable Eff b := by
  refine ⟨hb, fun x y hx hy he => ?_⟩
  have h := wa x y
  rw [he, hw] at h
  have := wp x hx
  have := wp y hy
  omega

private theorem cauchy {k : ℕ} (f : Fin k → ℤ) :
    (∑ i, f i) ^ 2 ≤ (k : ℤ) * ∑ i, f i * f i := by
  simpa [pow_two] using
    (Finset.sum_mul_sq_le_sq_mul_sq (R := ℤ) Finset.univ (fun _ : Fin k => 1) f)

private theorem hodge_aux {k : ℕ} (hk : k ≤ 8) (b : DPClass k) :
    ((k : ℤ) * b.n + 3 * ∑ i, b.m i) ^ 2 ≤
      (k : ℤ) * (acDeg b ^ 2 - (9 - (k : ℤ)) * dpDot b b) := by
  have h := sub_nonneg.mpr (cauchy b.m)
  have hc : 0 ≤ 9 - (k : ℤ) := by omega
  have hp := mul_nonneg hc h
  rw [degree, self_dot]
  linarith only [show
      (k : ℤ) * ((3 * b.n + ∑ i, b.m i) ^ 2 -
        (9 - (k : ℤ)) * (b.n * b.n - ∑ i, b.m i * b.m i)) -
      ((k : ℤ) * b.n + 3 * ∑ i, b.m i) ^ 2 =
        (9 - (k : ℤ)) * ((k : ℤ) * (∑ i, b.m i * b.m i) -
          (∑ i, b.m i) ^ 2) by ring, hp]

private theorem hodge {k : ℕ} (hk : k ≤ 8) (b : DPClass k) :
    (9 - (k : ℤ)) * dpDot b b ≤ acDeg b * acDeg b := by
  by_cases h : k = 0
  · subst k
    simp [degree, self_dot]
    ring_nf
    exact le_rfl
  · have hk' : 0 < (k : ℤ) := by omega
    have hh := (sq_nonneg _).trans (hodge_aux hk b)
    have := nonneg_of_mul_nonneg_right hh hk'
    rwa [pow_two, sub_nonneg] at this

private theorem adjunction {k : ℕ} (b : DPClass k) : 2 ∣ dpDot b b - acDeg b := by
  have hs : ∀ (k : ℕ) (f : Fin k → ℤ),
      2 ∣ finIntSum k (fun i => f i * (f i + 1)) := by
    intro k
    induction k with
    | zero => intro f; simp [finIntSum]
    | succ k ih =>
      intro f
      rw [finIntSum]
      exact dvd_add (ih _) (Int.even_mul_succ_self _).two_dvd
  have h := dvd_sub (dvd_sub (Int.even_mul_pred_self b.n).two_dvd (hs k b.m))
    (show (2 : ℤ) ∣ 2 * b.n from ⟨b.n, rfl⟩)
  rw [show dpDot b b - acDeg b =
      b.n * (b.n - 1) - finIntSum k (fun i => b.m i * (b.m i + 1)) - 2 * b.n by
    rw [self_dot, degree, sum_eq, show (∑ i, b.m i * (b.m i + 1)) =
      (∑ i, b.m i * b.m i) + ∑ i, b.m i by
        simp [mul_add, Finset.sum_add_distrib]]
    ring]
  exact h

private theorem sum_zero_at {k : ℕ} {f : Fin k → ℤ}
    (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 0) (i : Fin k) : f i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hf j).mp hs i (Finset.mem_univ i)

private theorem unique_eight (b : DPClass 8) (hd : acDeg b = 1)
    (hb : 0 ≤ dpDot b b) : b = antiCan 8 := by
  have h := hodge (by decide : 8 ≤ 8) b
  rw [hd] at h
  norm_num at h
  obtain ⟨z, hz⟩ := adjunction b
  rw [hd] at hz
  have hd' : dpDot b b = 1 := by omega
  have ha := hodge_aux (by decide : 8 ≤ 8) b
  rw [hd, hd'] at ha
  norm_num at ha
  have hsum : (∑ i, b.m i) = 1 - 3 * b.n := by
    rw [degree] at hd
    omega
  rw [hsum] at ha
  have hn : b.n = 3 := by nlinarith only [ha]
  rw [hn] at hsum
  rw [self_dot, hn] at hd'
  have hzsum : (∑ i, (b.m i + 1) ^ 2) = 0 := by
    have hp : (∑ i, (b.m i + 1) ^ 2) =
        (∑ i, b.m i * b.m i) + (2 * ∑ i, b.m i) + 8 := by
      simp_rw [show ∀ x : ℤ, (x + 1) ^ 2 = x * x + 2 * x + 1 by intro x; ring]
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hp]
    omega
  refine class_ext hn fun i => ?_
  have hi := sum_zero_at (fun j => sq_nonneg (b.m j + 1)) hzsum i
  change b.m i = -1
  nlinarith only [hi]

private theorem part_one : Part1 := by
  refine ⟨anti_square, fun _ => adjunction, ?_, fun _ => hodge, ?_, ?_⟩
  · intro k Eff b hp hb h
    exact indecomp_weight acDeg degree_add hp hb h
  · intro k hk b hd hb
    have h := hodge (show k ≤ 8 by omega) b
    rw [hd] at h
    have hp : 2 ≤ 9 - (k : ℤ) := by omega
    have hnonpos : dpDot b b ≤ 0 := by
      by_contra! hh
      have hh' : 1 ≤ dpDot b b := by omega
      nlinarith only [h, mul_nonneg (show 0 ≤ 9 - (k : ℤ) - 2 by omega)
        (show 0 ≤ dpDot b b - 1 by omega), hp, hh']
    obtain ⟨z, hz⟩ := adjunction b
    rw [hd] at hz
    exact ⟨by omega, hd⟩
  · intro b hd hb
    by_cases h : dpDot b b = -1
    · exact Or.inl ⟨h, hd⟩
    · exact Or.inr (unique_eight b hd (by omega))

private def class_sub {k : ℕ} (b a : DPClass k) : DPClass k :=
  ⟨b.n - a.n, fun i => b.m i - a.m i⟩

private theorem add_class_sub {k : ℕ} (a b : DPClass k) :
    dpAdd a (class_sub b a) = b := by
  apply class_ext <;> simp [dpAdd, class_sub]

private theorem eff_one (b : DPClass 1) :
    Eff1 b ↔ 0 ≤ b.n ∧ 0 ≤ b.n + b.m 0 ∧ 1 ≤ 2 * b.n + b.m 0 := by
  constructor
  · rintro ⟨hne, hn, hm⟩
    change 0 ≤ b.n + b.m 0 at hm
    refine ⟨hn, hm, ?_⟩
    by_contra! hw
    apply hne
    refine class_ext (show b.n = 0 by omega) fun i => ?_
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change b.m 0 = 0
    omega
  · rintro ⟨hn, hm, hw⟩
    refine ⟨?_, hn, hm⟩
    rintro rfl
    norm_num [dpZero] at hw

private theorem eff_two (b : DPClass 2) :
    Eff2 b ↔ 0 ≤ b.n ∧ 0 ≤ b.n + b.m 0 ∧ 0 ≤ b.n + b.m 1 ∧
      1 ≤ 3 * b.n + b.m 0 + b.m 1 := by
  constructor
  · rintro ⟨a, d, c, hp, hn, h0, h1⟩
    change b.m 0 = (a : ℤ) - c at h0
    change b.m 1 = (d : ℤ) - c at h1
    omega
  · rintro ⟨hn, h0, h1, hw⟩
    refine ⟨(b.n + b.m 0).toNat, (b.n + b.m 1).toNat, b.n.toNat, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · change b.m 0 = _; omega
    · change b.m 1 = _; omega

private theorem class_ext_two {a b : DPClass 2}
    (hn : a.n = b.n) (h0 : a.m 0 = b.m 0) (h1 : a.m 1 = b.m 1) : a = b := by
  apply class_ext hn
  intro i
  fin_cases i
  · exact h0
  · exact h1

private theorem indecomp_zero (b : DPClass 0) :
    IsIndecomposable Eff0 b ↔ b = dpLine 0 := by
  constructor
  · intro h
    have hp : 1 ≤ b.n := h.1
    have hn : b.n = 1 := by
      by_contra hh
      apply h.2 (dpLine 0) (class_sub b (dpLine 0)) (by change (1 : ℤ) ≤ 1; decide)
      · change 1 ≤ b.n - 1
        omega
      · exact add_class_sub _ _
    exact class_ext hn fun i => Fin.elim0 i
  · rintro rfl
    exact indecomp_weight DPClass.n (fun _ _ => rfl) (fun _ h => h)
      (by change (1 : ℤ) ≤ 1; decide) rfl

private theorem indecomp_one (b : DPClass 1) :
    IsIndecomposable Eff1 b ↔ b = dpExcep 0 ∨ b = dpSubExcep1 := by
  constructor
  · intro h
    obtain ⟨hn, hm, hw⟩ := (eff_one b).mp h.1
    have he : 2 * b.n + b.m 0 = 1 := by
      by_contra hh
      have split (a : DPClass 1) (ha : Eff1 a) (ha₀ : a.n ≤ b.n)
          (ha₁ : a.n + a.m 0 ≤ b.n + b.m 0) (ha₂ : 2 * a.n + a.m 0 = 1) : False := by
        apply h.2 a (class_sub b a) ha _ (add_class_sub a b)
        rw [eff_one]
        dsimp [class_sub]
        omega
      by_cases hm' : 1 ≤ b.n + b.m 0
      · exact split (dpExcep 0) (by rw [eff_one]; decide) hn hm' (by decide)
      · refine split dpSubExcep1 (by rw [eff_one]; decide) ?_ (by change 0 ≤ _; exact hm)
          (by decide)
        change 1 ≤ b.n
        omega
    by_cases hn' : b.n = 0
    · left
      apply class_ext hn'
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change b.m 0 = 1
      omega
    · right
      apply class_ext (show b.n = 1 by omega)
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change b.m 0 = -1
      omega
  · rintro (rfl | rfl) <;>
      exact indecomp_weight (fun a : DPClass 1 => 2 * a.n + a.m 0)
        (fun a b => by simp [dpAdd]; ring) (fun a h => ((eff_one a).mp h).2.2)
        (by rw [eff_one]; decide) (by decide)

private theorem indecomp_two (b : DPClass 2) :
    IsIndecomposable Eff2 b ↔ b = dpExcep 0 ∨ b = dpExcep 1 ∨ b = dpLine2 := by
  constructor
  · intro h
    obtain ⟨hn, h0, h1, hw⟩ := (eff_two b).mp h.1
    have he : 3 * b.n + b.m 0 + b.m 1 = 1 := by
      by_contra hh
      have split (a : DPClass 2) (ha : Eff2 a) (ha₀ : a.n ≤ b.n)
          (ha₁ : a.n + a.m 0 ≤ b.n + b.m 0) (ha₂ : a.n + a.m 1 ≤ b.n + b.m 1)
          (ha₃ : 3 * a.n + a.m 0 + a.m 1 = 1) : False := by
        apply h.2 a (class_sub b a) ha _ (add_class_sub a b)
        rw [eff_two]
        dsimp [class_sub]
        omega
      by_cases h0' : 1 ≤ b.n + b.m 0
      · exact split (dpExcep 0) (by rw [eff_two]; decide) hn h0' h1 (by decide)
      by_cases h1' : 1 ≤ b.n + b.m 1
      · exact split (dpExcep 1) (by rw [eff_two]; decide) hn h0 h1' (by decide)
      refine split dpLine2 (by rw [eff_two]; decide) ?_ h0 h1 (by decide)
      change 1 ≤ b.n
      omega
    by_cases hn' : b.n = 0
    · by_cases h0' : b.m 0 = 1
      · left
        refine class_ext_two hn' h0' ?_
        change b.m 1 = 0
        omega
      · right
        left
        refine class_ext_two hn' ?_ ?_
        · change b.m 0 = 0
          omega
        · change b.m 1 = 1
          omega
    · right
      right
      refine class_ext_two (show b.n = 1 by omega) ?_ ?_
      · change b.m 0 = -1
        omega
      · change b.m 1 = -1
        omega
  · rintro (rfl | rfl | rfl) <;>
      exact indecomp_weight (fun a : DPClass 2 => 3 * a.n + a.m 0 + a.m 1)
        (fun a b => by simp [dpAdd]; ring) (fun a h => ((eff_two a).mp h).2.2.2)
        (by rw [eff_two]; decide) (by decide)

private theorem part_two : Part2 := by
  refine ⟨indecomp_zero, indecomp_one, ?_, indecomp_two, ?_⟩
  · intro h
    apply h.2 (dpExcep 0) (class_sub (dpLine 1) (dpExcep 0))
    · rw [eff_one]; decide
    · rw [eff_one]; decide
    · exact add_class_sub _ _
  · intro h
    apply h.2 (dpExcep 0) (class_sub (dpLine 2) (dpExcep 0))
    · rw [eff_two]; decide
    · rw [eff_two]; decide
    · exact add_class_sub _ _

private theorem adjacent_nonneg (x : ℤ) : 0 ≤ x * (x + 1) := by
  by_cases h : 0 ≤ x
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem sum_adjacent {k : ℕ} (f : Fin k → ℤ) (t : ℤ) :
    (∑ i, (f i + t) * (f i + t + 1)) =
      (∑ i, f i * f i) + (2 * t + 1) * (∑ i, f i) + (k : ℤ) * (t * (t + 1)) := by
  simp_rw [show ∀ x : ℤ, (x + t) * (x + t + 1) =
    x * x + (2 * t + 1) * x + t * (t + 1) by intro x; ring]
  simp [Finset.sum_add_distrib, Finset.mul_sum]

private theorem exceptional_sums {k : ℕ} {b : DPClass k} (h : IsExceptional b) :
    (∑ i, b.m i) = 1 - 3 * b.n ∧ (∑ i, b.m i * b.m i) = b.n * b.n + 1 := by
  obtain ⟨hq, hs⟩ := h
  rw [self_dot] at hq
  rw [degree] at hs
  exact ⟨by omega, by omega⟩

private theorem exceptional_bounds {k : ℕ} (hk : k ≤ 8) {b : DPClass k}
    (h : IsExceptional b) :
    (9 - (k : ℤ)) * b.n * b.n - 6 * b.n + (1 - (k : ℤ)) ≤ 0 ∧
    0 ≤ b.n ∧ b.n ≤ (maxExcepDeg k : ℤ) := by
  obtain ⟨hs, hq⟩ := exceptional_sums h
  have hc := cauchy b.m
  rw [hs, hq] at hc
  have hquad : (9 - (k : ℤ)) * b.n * b.n - 6 * b.n + (1 - (k : ℤ)) ≤ 0 := by
    nlinarith only [hc]
  have hbase : b.n ^ 2 - 6 * b.n - 7 ≤ 0 := by
    have hp := mul_nonneg (show 0 ≤ 8 - (k : ℤ) by omega)
      (show 0 ≤ b.n * b.n + 1 by nlinarith only [sq_nonneg b.n])
    nlinarith only [hquad, hp]
  refine ⟨hquad, ?_, ?_⟩
  · have hlo : -1 ≤ b.n := by
      by_contra! hn
      have hn' : b.n ≤ -2 := by omega
      nlinarith only [hbase, hn', sq_nonneg (b.n + 2)]
    by_contra! hn
    have he : b.n = -1 := by omega
    have hp := Finset.sum_nonneg (s := Finset.univ)
      (fun i (_ : i ∈ Finset.univ) => adjacent_nonneg (b.m i + (-1)))
    rw [sum_adjacent, hs, hq] at hp
    norm_num [he] at hp
  · by_cases hk' : k = 8
    · have hhi : b.n ≤ 7 := by
        by_contra! hn
        have hn' : 8 ≤ b.n := by omega
        nlinarith only [hbase, hn', sq_nonneg (b.n - 8)]
      have hne : b.n ≠ 7 := by
        intro he
        have hp := Finset.sum_nonneg (s := Finset.univ)
          (fun i (_ : i ∈ Finset.univ) => adjacent_nonneg (b.m i + 2))
        rw [sum_adjacent, hs, hq] at hp
        norm_num [he, hk'] at hp
      subst k
      norm_num [maxExcepDeg]
      omega
    · by_contra! hn
      have hn' : (maxExcepDeg k : ℤ) + 1 ≤ b.n := by omega
      have hp := sq_nonneg (b.n - ((maxExcepDeg k : ℤ) + 1))
      have hk'' : k ≤ 7 := by omega
      interval_cases k <;> norm_num [maxExcepDeg] at hquad hn' hp <;>
        nlinarith only [hquad, hn', hp]

private theorem exceptional_zero {k : ℕ} (b : DPClass k) (h : IsExceptional b)
    (hn : b.n = 0) : ∃ i : Fin k, b = dpExcep i := by
  obtain ⟨hs, hq⟩ := exceptional_sums h
  norm_num [hn] at hs hq
  have hz : (∑ i, (b.m i + (-1)) * (b.m i + (-1) + 1)) = 0 := by
    rw [sum_adjacent, hs, hq]
    norm_num
  have hm (i : Fin k) : b.m i = 0 ∨ b.m i = 1 := by
    have hh := mul_eq_zero.mp (sum_zero_at (fun j => adjacent_nonneg (b.m j + (-1))) hz i)
    omega
  have he : ∃ i, b.m i = 1 := by
    by_contra! hh
    have hh' (i : Fin k) : b.m i = 0 := (hm i).resolve_right (hh i)
    simp [hh'] at hs
  obtain ⟨i, hi⟩ := he
  refine ⟨i, class_ext hn fun j => ?_⟩
  by_cases hji : j = i
  · simp [dpExcep, hji, hi]
  · have hr : (∑ l ∈ Finset.univ.erase i, b.m l) = 0 := by
      have hh := Finset.sum_erase_add Finset.univ b.m (Finset.mem_univ i)
      omega
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => show 0 ≤ b.m l by rcases hm l with hl | hl <;> omega)).mp
      hr j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    simp [dpExcep, hji, hj]

private theorem exceptional_small {k : ℕ} (b : DPClass k) (h : IsExceptional b)
    (hn : b.n = 1 ∨ b.n = 2) : ∀ i, b.m i = 0 ∨ b.m i = -1 := by
  obtain ⟨hs, hq⟩ := exceptional_sums h
  have hz : (∑ i, (b.m i + (0 : ℤ)) * (b.m i + 0 + 1)) = 0 := by
    rw [sum_adjacent, hs, hq]
    rcases hn with hn | hn <;> norm_num [hn]
  intro i
  have hh := mul_eq_zero.mp (sum_zero_at (fun j => adjacent_nonneg (b.m j + 0)) hz i)
  omega

private theorem part_three : Part3 := by
  refine ⟨?_, fun _ hk _ => exceptional_bounds hk, fun _ => exceptional_zero, ?_, ?_⟩
  · intro b h
    have hd := h.2
    rw [degree] at hd
    simp at hd
    omega
  · intro k b h hn
    refine ⟨exceptional_small b h (Or.inl hn), ?_⟩
    rw [sum_eq, (exceptional_sums h).1, hn]
    decide
  · intro k b h hn
    refine ⟨exceptional_small b h (Or.inr hn), ?_⟩
    rw [sum_eq, (exceptional_sums h).1, hn]
    decide

private def line_through {k : ℕ} (a b : Fin k) : DPClass k :=
  ⟨1, fun i => if i = a ∨ i = b then -1 else 0⟩

private def conic_seven : DPClass 7 :=
  ⟨2, fun i => if i.val < 2 then 0 else -1⟩

private theorem part_four : Part4 := by
  refine ⟨?_, ?_, ?_, ?_, unique_eight⟩
  · refine ⟨[dpExcep 0, dpExcep 1, dpExcep 2, line_through 0 1, line_through 0 2,
      line_through 1 2], rfl, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold IsExceptional; decide)
    · refine class_ext rfl (fun i => ?_)
      fin_cases i <;> decide
  · refine ⟨[line_through 0 1, line_through 2 3, line_through 4 5], rfl, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> (unfold IsExceptional; decide)
    · refine class_ext rfl (fun i => ?_)
      fin_cases i <;> decide
  · refine ⟨[line_through 0 1, conic_seven], rfl, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> (unfold IsExceptional; decide)
    · refine class_ext rfl (fun i => ?_)
      fin_cases i <;> decide
  · intro Eff hp he
    exact indecomp_weight acDeg degree_add hp he (anti_square 8)

end DelPezzoProof

theorem OMA.solution : type_of% @OMA.S_mo_207662.main :=
  ⟨DelPezzoProof.part_one, DelPezzoProof.part_two,
    DelPezzoProof.part_three, DelPezzoProof.part_four⟩
