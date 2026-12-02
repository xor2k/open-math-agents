import OMAStatements.S_mo_143065
import Mathlib

namespace H143065
open OMA.S_mo_143065

lemma N_mk (x y : ℤ) : N (⟨x, y⟩ : O) = x * x + x * y + 3 * y * y := by
  rw [N, QuadraticAlgebra.norm_def]; ring

lemma N_nonneg (z : O) : 0 ≤ N z := by
  obtain ⟨x, y⟩ := z
  rw [N_mk]; nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]

lemma N_eq_zero (z : O) : N z = 0 ↔ z = 0 := by
  obtain ⟨x, y⟩ := z
  rw [N_mk]
  constructor
  · intro h
    have hy : y = 0 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
    subst hy
    have hx : x = 0 := by nlinarith
    subst hx; rfl
  · intro h
    simp only [QuadraticAlgebra.ext_iff, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] at h
    obtain ⟨rfl, rfl⟩ := h; ring

lemma N_mul (z w : O) : N (z * w) = N z * N w := by
  simp [N]

lemma N_star (z : O) : N (star z) = N z := by
  simp [N]

lemma mul_star_eq (z : O) : z * star z = ⟨N z, 0⟩ := by
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]; rfl

lemma isDomain : IsDomain O := by
  have : NoZeroDivisors O := by
    constructor
    intro z w h
    have := congrArg N h
    rw [N_mul, (N_eq_zero 0).2 rfl] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact Or.inl ((N_eq_zero z).1 h1)
    · exact Or.inr ((N_eq_zero w).1 h1)
  exact NoZeroDivisors.to_isDomain O

/-- key identity: (a - q b) * star b = a * star b - q * N b -/
lemma rem_star (a b q : O) :
    (a - q * b) * star b = a * star b - q * ⟨N b, 0⟩ := by
  rw [sub_mul, mul_assoc, mul_star_eq]

lemma qmul (s t n : ℤ) : (⟨s, t⟩ : O) * ⟨n, 0⟩ = ⟨s * n, t * n⟩ := by
  ext <;> simp

lemma euclid (a b : O) (hb : b ≠ 0) : ∃ q r : O, a = q * b + r ∧ N r < N b := by
  have hn : 0 < N b := lt_of_le_of_ne (N_nonneg b) (fun h => hb ((N_eq_zero b).1 h.symm))
  set n := N b with hndef
  set u := (a * star b).re
  set v := (a * star b).im
  set t := (2 * v + n) / (2 * n)
  have h2n : 0 < 2 * n := by omega
  have ht1 := Int.mul_ediv_add_emod (2 * v + n) (2 * n)
  have ht2 := Int.emod_nonneg (2 * v + n) (ne_of_gt h2n)
  have ht3 := Int.emod_lt_of_pos (2 * v + n) h2n
  set Y := v - t * n
  set s := (2 * u + Y + n) / (2 * n)
  have hs1 := Int.mul_ediv_add_emod (2 * u + Y + n) (2 * n)
  have hs2 := Int.emod_nonneg (2 * u + Y + n) (ne_of_gt h2n)
  have hs3 := Int.emod_lt_of_pos (2 * u + Y + n) h2n
  set X := u - s * n
  refine ⟨⟨s, t⟩, a - ⟨s, t⟩ * b, by ring, ?_⟩
  have key : N (a - ⟨s, t⟩ * b) * n = X * X + X * Y + 3 * Y * Y := by
    have e : N (a - ⟨s, t⟩ * b) * n = N ((a - ⟨s, t⟩ * b) * star b) := by
      rw [N_mul, N_star]
    rw [e, rem_star, ← hndef, qmul]
    have : a * star b = ⟨u, v⟩ := rfl
    rw [this, QuadraticAlgebra.mk_sub_mk, N_mk]
  have hY1 : -n ≤ 2 * Y := by nlinarith
  have hY2 : 2 * Y < n := by nlinarith
  have hX1 : -n ≤ 2 * X + Y := by nlinarith
  have hX2 : 2 * X + Y < n := by nlinarith
  have hlt : X * X + X * Y + 3 * Y * Y < n * n := by nlinarith
  rw [← key] at hlt
  exact lt_of_mul_lt_mul_right hlt hn.le

lemma remBound (a b r q : O) (h : a = q * b + r) (hr : N r < N b) :
    11 * ((a * star b).im - q.im * N b) ^ 2 < 4 * (N b) ^ 2 ∧
    (2 * ((a * star b).re - q.re * N b) + ((a * star b).im - q.im * N b)) ^ 2 < 4 * (N b) ^ 2 := by
  have hn : 0 < N b := lt_of_le_of_lt (N_nonneg r) hr
  have hr' : r = a - q * b := by rw [h]; ring
  have key : N r * N b = ((a * star b).re - q.re * N b) * ((a * star b).re - q.re * N b)
      + ((a * star b).re - q.re * N b) * ((a * star b).im - q.im * N b)
      + 3 * ((a * star b).im - q.im * N b) * ((a * star b).im - q.im * N b) := by
    have e : N r * N b = N (r * star b) := by rw [N_mul, N_star]
    rw [e, hr', rem_star]
    obtain ⟨s, t⟩ := q
    rw [qmul]
    have : a * star b = ⟨(a * star b).re, (a * star b).im⟩ := rfl
    rw [this, QuadraticAlgebra.mk_sub_mk, N_mk]
  have h0 := N_nonneg r
  have hlt : N r * N b < N b * N b := mul_lt_mul_of_pos_right hr hn
  constructor <;> nlinarith [sq_nonneg (2 * ((a * star b).re - q.re * N b) + ((a * star b).im - q.im * N b)),
    sq_nonneg ((a * star b).im - q.im * N b)]

lemma chain_inv {g : Bool} {a b : O} {k : ℕ} (h : Chain g a b k) :
    (k = 1 ∧ IsRem a b 0) ∨ ∃ r k', k = k' + 1 ∧ IsRem a b r ∧ r ≠ 0 ∧
      (g = true → ∀ r' : O, IsRem a b r' → N r ≤ N r') ∧ Chain g b r k' := by
  cases h with
  | last h0 => exact Or.inl ⟨rfl, h0⟩
  | step hr hne hg hc => exact Or.inr ⟨_, _, rfl, hr, hne, hg, hc⟩

lemma chain_pos {g : Bool} {a b : O} {k : ℕ} (h : Chain g a b k) : 1 ≤ k := by
  cases h <;> omega

lemma rem_0 (r : O) (h : IsRem ⟨-3, 4⟩ ⟨-5, 2⟩ r) : r = ⟨-4, -1⟩ ∨ r = ⟨2, 2⟩ ∨ r = ⟨1, -3⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨-3, 4⟩ - q * ⟨-5, 2⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ 0 := by nlinarith
  have ht2 : -1 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ 2 := by nlinarith) <;> (have hs2 : 0 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_0_0 : IsRem ⟨-3, 4⟩ ⟨-5, 2⟩ ⟨-4, -1⟩ :=
  ⟨⟨⟨1, -1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma isrem_0_1 : IsRem ⟨-3, 4⟩ ⟨-5, 2⟩ ⟨2, 2⟩ :=
  ⟨⟨⟨1, 0⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma isrem_0_2 : IsRem ⟨-3, 4⟩ ⟨-5, 2⟩ ⟨1, -3⟩ :=
  ⟨⟨⟨2, -1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_1 (r : O) (h : IsRem ⟨-5, 2⟩ ⟨1, -3⟩ r) : r = ⟨-4, -1⟩ ∨ r = ⟨4, 0⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨-5, 2⟩ - q * ⟨1, -3⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ 0 := by nlinarith
  have ht2 : -1 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ 0 := by nlinarith) <;> (have hs2 : -1 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_1_0 : IsRem ⟨-5, 2⟩ ⟨1, -3⟩ ⟨-4, -1⟩ :=
  ⟨⟨⟨-1, 0⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma isrem_1_1 : IsRem ⟨-5, 2⟩ ⟨1, -3⟩ ⟨4, 0⟩ :=
  ⟨⟨⟨0, -1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_2 (r : O) (h : IsRem ⟨-5, 2⟩ ⟨-4, -1⟩ r) : r = ⟨2, -2⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨-5, 2⟩ - q * ⟨-4, -1⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ 0 := by nlinarith
  have ht2 : -1 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ 2 := by nlinarith) <;> (have hs2 : 0 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_2_0 : IsRem ⟨-5, 2⟩ ⟨-4, -1⟩ ⟨2, -2⟩ :=
  ⟨⟨⟨1, -1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_3 (r : O) (h : IsRem ⟨1, -3⟩ ⟨-4, -1⟩ r) : r = ⟨-2, 2⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨1, -3⟩ - q * ⟨-4, -1⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ 1 := by nlinarith
  have ht2 : 0 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ 1 := by nlinarith) <;> (have hs2 : -1 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_3_0 : IsRem ⟨1, -3⟩ ⟨-4, -1⟩ ⟨-2, 2⟩ :=
  ⟨⟨⟨0, 1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_4 (r : O) (h : IsRem ⟨-5, 2⟩ ⟨2, 2⟩ r) : r = ⟨3, 0⟩ ∨ r = ⟨1, -2⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨-5, 2⟩ - q * ⟨2, 2⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ 1 := by nlinarith
  have ht2 : 1 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ 0 := by nlinarith) <;> (have hs2 : -1 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_4_0 : IsRem ⟨-5, 2⟩ ⟨2, 2⟩ ⟨3, 0⟩ :=
  ⟨⟨⟨-1, 1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma isrem_4_1 : IsRem ⟨-5, 2⟩ ⟨2, 2⟩ ⟨1, -2⟩ :=
  ⟨⟨⟨0, 1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_5 (r : O) (h : IsRem ⟨1, -3⟩ ⟨4, 0⟩ r) : r = ⟨1, 1⟩ ∨ r = ⟨-3, 1⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨1, -3⟩ - q * ⟨4, 0⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ -1 := by nlinarith
  have ht2 : -1 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ 1 := by nlinarith) <;> (have hs2 : 0 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_5_0 : IsRem ⟨1, -3⟩ ⟨4, 0⟩ ⟨1, 1⟩ :=
  ⟨⟨⟨0, -1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma isrem_5_1 : IsRem ⟨1, -3⟩ ⟨4, 0⟩ ⟨-3, 1⟩ :=
  ⟨⟨⟨1, -1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_6 (r : O) (h : IsRem ⟨-4, -1⟩ ⟨-2, 2⟩ r) : r = ⟨0, 1⟩ ∨ r = ⟨2, -1⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨-4, -1⟩ - q * ⟨-2, 2⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ 1 := by nlinarith
  have ht2 : 1 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ 0 := by nlinarith) <;> (have hs2 : -1 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_6_0 : IsRem ⟨-4, -1⟩ ⟨-2, 2⟩ ⟨0, 1⟩ :=
  ⟨⟨⟨-1, 1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma isrem_6_1 : IsRem ⟨-4, -1⟩ ⟨-2, 2⟩ ⟨2, -1⟩ :=
  ⟨⟨⟨0, 1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_7 (r : O) (h : IsRem ⟨-4, -1⟩ ⟨2, -2⟩ r) : r = ⟨2, -1⟩ ∨ r = ⟨0, 1⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨-4, -1⟩ - q * ⟨2, -2⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ -1 := by nlinarith
  have ht2 : -1 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ 1 := by nlinarith) <;> (have hs2 : 0 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_7_0 : IsRem ⟨-4, -1⟩ ⟨2, -2⟩ ⟨2, -1⟩ :=
  ⟨⟨⟨0, -1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma isrem_7_1 : IsRem ⟨-4, -1⟩ ⟨2, -2⟩ ⟨0, 1⟩ :=
  ⟨⟨⟨1, -1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_8 (r : O) (h : IsRem ⟨2, 2⟩ ⟨1, -2⟩ r) : r = ⟨-2, -1⟩ ∨ r = ⟨3, 0⟩ ∨ r = ⟨-3, 1⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨2, 2⟩ - q * ⟨1, -2⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ 1 := by nlinarith
  have ht2 : 0 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ -1 := by nlinarith) <;> (have hs2 : -2 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_8_0 : IsRem ⟨2, 2⟩ ⟨1, -2⟩ ⟨-2, -1⟩ :=
  ⟨⟨⟨-2, 1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma isrem_8_1 : IsRem ⟨2, 2⟩ ⟨1, -2⟩ ⟨3, 0⟩ :=
  ⟨⟨⟨-1, 0⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma isrem_8_2 : IsRem ⟨2, 2⟩ ⟨1, -2⟩ ⟨-3, 1⟩ :=
  ⟨⟨⟨-1, 1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_9 (r : O) (h : IsRem ⟨1, -2⟩ ⟨-3, 1⟩ r) : r = ⟨1, 1⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨1, -2⟩ - q * ⟨-3, 1⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ 1 := by nlinarith
  have ht2 : 0 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ 0 := by nlinarith) <;> (have hs2 : -2 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_9_0 : IsRem ⟨1, -2⟩ ⟨-3, 1⟩ ⟨1, 1⟩ :=
  ⟨⟨⟨-1, 1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_10 (r : O) (h : IsRem ⟨1, -2⟩ ⟨-2, -1⟩ r) : r = ⟨-2, 1⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨1, -2⟩ - q * ⟨-2, -1⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ 1 := by nlinarith
  have ht2 : 0 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ 1 := by nlinarith) <;> (have hs2 : 0 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_10_0 : IsRem ⟨1, -2⟩ ⟨-2, -1⟩ ⟨-2, 1⟩ :=
  ⟨⟨⟨0, 1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_11 (r : O) (h : IsRem ⟨1, -2⟩ ⟨3, 0⟩ r) : r = ⟨1, 1⟩ ∨ r = ⟨-2, 1⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨1, -2⟩ - q * ⟨3, 0⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ -1 := by nlinarith
  have ht2 : -1 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ 1 := by nlinarith) <;> (have hs2 : 0 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_11_0 : IsRem ⟨1, -2⟩ ⟨3, 0⟩ ⟨1, 1⟩ :=
  ⟨⟨⟨0, -1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma isrem_11_1 : IsRem ⟨1, -2⟩ ⟨3, 0⟩ ⟨-2, 1⟩ :=
  ⟨⟨⟨1, -1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_12 (r : O) (h : IsRem ⟨2, 2⟩ ⟨3, 0⟩ r) : r = ⟨2, -1⟩ ∨ r = ⟨-1, -1⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨2, 2⟩ - q * ⟨3, 0⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ 1 := by nlinarith
  have ht2 : 1 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ 1 := by nlinarith) <;> (have hs2 : 0 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_12_0 : IsRem ⟨2, 2⟩ ⟨3, 0⟩ ⟨2, -1⟩ :=
  ⟨⟨⟨0, 1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma isrem_12_1 : IsRem ⟨2, 2⟩ ⟨3, 0⟩ ⟨-1, -1⟩ :=
  ⟨⟨⟨1, 1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_13 (r : O) (h : IsRem ⟨4, 0⟩ ⟨-3, 1⟩ r) : r = ⟨1, 1⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨4, 0⟩ - q * ⟨-3, 1⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ 0 := by nlinarith
  have ht2 : -1 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ 0 := by nlinarith) <;> (have hs2 : -2 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_13_0 : IsRem ⟨4, 0⟩ ⟨-3, 1⟩ ⟨1, 1⟩ :=
  ⟨⟨⟨-1, 0⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_14 (r : O) (h : IsRem ⟨2, -2⟩ ⟨2, -1⟩ r) : r = ⟨0, -1⟩ ∨ r = ⟨-2, 0⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨2, -2⟩ - q * ⟨2, -1⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ 0 := by nlinarith
  have ht2 : -1 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ 2 := by nlinarith) <;> (have hs2 : 1 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_14_0 : IsRem ⟨2, -2⟩ ⟨2, -1⟩ ⟨0, -1⟩ :=
  ⟨⟨⟨1, 0⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma isrem_14_1 : IsRem ⟨2, -2⟩ ⟨2, -1⟩ ⟨-2, 0⟩ :=
  ⟨⟨⟨2, 0⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_15 (r : O) (h : IsRem ⟨3, 0⟩ ⟨-1, -1⟩ r) : r = ⟨-2, 0⟩ ∨ r = ⟨-1, 1⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨3, 0⟩ - q * ⟨-1, -1⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ 1 := by nlinarith
  have ht2 : 0 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ 0 := by nlinarith) <;> (have hs2 : -2 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_15_0 : IsRem ⟨3, 0⟩ ⟨-1, -1⟩ ⟨-2, 0⟩ :=
  ⟨⟨⟨-2, 1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma isrem_15_1 : IsRem ⟨3, 0⟩ ⟨-1, -1⟩ ⟨-1, 1⟩ :=
  ⟨⟨⟨-1, 1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_16 (r : O) (h : IsRem ⟨3, 0⟩ ⟨2, -1⟩ r) : r = ⟨0, -1⟩ ∨ r = ⟨-2, 0⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨3, 0⟩ - q * ⟨2, -1⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ 1 := by nlinarith
  have ht2 : 0 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ 1 := by nlinarith) <;> (have hs2 : 0 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_16_0 : IsRem ⟨3, 0⟩ ⟨2, -1⟩ ⟨0, -1⟩ :=
  ⟨⟨⟨0, 1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma isrem_16_1 : IsRem ⟨3, 0⟩ ⟨2, -1⟩ ⟨-2, 0⟩ :=
  ⟨⟨⟨1, 1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_17 (r : O) (h : IsRem ⟨4, 0⟩ ⟨1, 1⟩ r) : r = ⟨0, 1⟩ ∨ r = ⟨-1, 0⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨4, 0⟩ - q * ⟨1, 1⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ -1 := by nlinarith
  have ht2 : -1 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ 2 := by nlinarith) <;> (have hs2 : 1 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_17_0 : IsRem ⟨4, 0⟩ ⟨1, 1⟩ ⟨0, 1⟩ :=
  ⟨⟨⟨1, -1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma isrem_17_1 : IsRem ⟨4, 0⟩ ⟨1, 1⟩ ⟨-1, 0⟩ :=
  ⟨⟨⟨2, -1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_18 (r : O) (h : IsRem ⟨-1, -1⟩ ⟨-1, 1⟩ r) : r = ⟨1, 0⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨-1, -1⟩ - q * ⟨-1, 1⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ 1 := by nlinarith
  have ht2 : 1 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ -1 := by nlinarith) <;> (have hs2 : -2 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_18_0 : IsRem ⟨-1, -1⟩ ⟨-1, 1⟩ ⟨1, 0⟩ :=
  ⟨⟨⟨-1, 1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_19 (r : O) (h : IsRem ⟨2, -2⟩ ⟨0, 1⟩ r) : r = ⟨-1, 0⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨2, -2⟩ - q * ⟨0, 1⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ -1 := by nlinarith
  have ht2 : -1 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ -1 := by nlinarith) <;> (have hs2 : -2 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_19_0 : IsRem ⟨2, -2⟩ ⟨0, 1⟩ ⟨-1, 0⟩ :=
  ⟨⟨⟨-1, -1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_20 (r : O) (h : IsRem ⟨2, -1⟩ ⟨0, -1⟩ r) : r = ⟨-1, 0⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨2, -1⟩ - q * ⟨0, -1⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ 1 := by nlinarith
  have ht2 : 1 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ 1 := by nlinarith) <;> (have hs2 : 0 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_20_0 : IsRem ⟨2, -1⟩ ⟨0, -1⟩ ⟨-1, 0⟩ :=
  ⟨⟨⟨0, 1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_21 (r : O) (h : IsRem ⟨-1, 1⟩ ⟨1, 0⟩ r) : r = ⟨0, 0⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨-1, 1⟩ - q * ⟨1, 0⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ 1 := by nlinarith
  have ht2 : 1 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ -1 := by nlinarith) <;> (have hs2 : -1 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_21_0 : IsRem ⟨-1, 1⟩ ⟨1, 0⟩ ⟨0, 0⟩ :=
  ⟨⟨⟨-1, 1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_22 (r : O) (h : IsRem ⟨0, -1⟩ ⟨-1, 0⟩ r) : r = ⟨0, 0⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨0, -1⟩ - q * ⟨-1, 0⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ 1 := by nlinarith
  have ht2 : 1 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ 0 := by nlinarith) <;> (have hs2 : 0 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_22_0 : IsRem ⟨0, -1⟩ ⟨-1, 0⟩ ⟨0, 0⟩ :=
  ⟨⟨⟨0, 1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma rem_23 (r : O) (h : IsRem ⟨0, 1⟩ ⟨-1, 0⟩ r) : r = ⟨0, 0⟩ := by
  obtain ⟨⟨q, hq⟩, hn⟩ := h
  obtain ⟨h1, h2⟩ := remBound _ _ _ _ hq hn
  have hr : r = ⟨0, 1⟩ - q * ⟨-1, 0⟩ := by rw [hq]; ring
  subst hr
  obtain ⟨s, t⟩ := q
  simp only [N_mk, star, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk_sub_mk] at h1 h2 hn
  norm_num at h1 h2 hn
  have ht1 : t ≤ -1 := by nlinarith
  have ht2 : -1 ≤ t := by nlinarith
  interval_cases t <;> (have hs1 : s ≤ 0 := by nlinarith) <;> (have hs2 : 0 ≤ s := by nlinarith) <;>
    interval_cases s <;> simp_all [QuadraticAlgebra.ext_iff]

lemma isrem_23_0 : IsRem ⟨0, 1⟩ ⟨-1, 0⟩ ⟨0, 0⟩ :=
  ⟨⟨⟨0, -1⟩, by ext <;> simp⟩, by simp only [N_mk]; norm_num⟩

lemma lb_19 : ∀ k, Chain false ⟨2, -2⟩ ⟨0, 1⟩ k → 2 ≤ k := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, -, hc⟩
  · rcases rem_19 _ h0 with h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_19 _ hr with rfl
    · have := chain_pos hc; omega

lemma lb_14 : ∀ k, Chain false ⟨2, -2⟩ ⟨2, -1⟩ k → 2 ≤ k := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, -, hc⟩
  · rcases rem_14 _ h0 with h | h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_14 _ hr with rfl | rfl
    · have := chain_pos hc; omega
    · have := chain_pos hc; omega

lemma lb_16 : ∀ k, Chain false ⟨3, 0⟩ ⟨2, -1⟩ k → 2 ≤ k := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, -, hc⟩
  · rcases rem_16 _ h0 with h | h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_16 _ hr with rfl | rfl
    · have := chain_pos hc; omega
    · have := chain_pos hc; omega

lemma lb_15 : ∀ k, Chain false ⟨3, 0⟩ ⟨-1, -1⟩ k → 2 ≤ k := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, -, hc⟩
  · rcases rem_15 _ h0 with h | h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_15 _ hr with rfl | rfl
    · have := chain_pos hc; omega
    · have := chain_pos hc; omega

lemma lb_17 : ∀ k, Chain false ⟨4, 0⟩ ⟨1, 1⟩ k → 2 ≤ k := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, -, hc⟩
  · rcases rem_17 _ h0 with h | h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_17 _ hr with rfl | rfl
    · have := chain_pos hc; omega
    · have := chain_pos hc; omega

lemma lb_12 : ∀ k, Chain false ⟨2, 2⟩ ⟨3, 0⟩ k → 3 ≤ k := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, -, hc⟩
  · rcases rem_12 _ h0 with h | h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_12 _ hr with rfl | rfl
    · have := lb_16 k' hc; omega
    · have := lb_15 k' hc; omega

lemma lb_10 : ∀ k, Chain false ⟨1, -2⟩ ⟨-2, -1⟩ k → 2 ≤ k := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, -, hc⟩
  · rcases rem_10 _ h0 with h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_10 _ hr with rfl
    · have := chain_pos hc; omega

lemma lb_11 : ∀ k, Chain false ⟨1, -2⟩ ⟨3, 0⟩ k → 2 ≤ k := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, -, hc⟩
  · rcases rem_11 _ h0 with h | h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_11 _ hr with rfl | rfl
    · have := chain_pos hc; omega
    · have := chain_pos hc; omega

lemma lb_9 : ∀ k, Chain false ⟨1, -2⟩ ⟨-3, 1⟩ k → 2 ≤ k := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, -, hc⟩
  · rcases rem_9 _ h0 with h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_9 _ hr with rfl
    · have := chain_pos hc; omega

lemma lb_13 : ∀ k, Chain false ⟨4, 0⟩ ⟨-3, 1⟩ k → 2 ≤ k := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, -, hc⟩
  · rcases rem_13 _ h0 with h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_13 _ hr with rfl
    · have := chain_pos hc; omega

lemma lb_8 : ∀ k, Chain false ⟨2, 2⟩ ⟨1, -2⟩ k → 3 ≤ k := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, -, hc⟩
  · rcases rem_8 _ h0 with h | h | h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_8 _ hr with rfl | rfl | rfl
    · have := lb_10 k' hc; omega
    · have := lb_11 k' hc; omega
    · have := lb_9 k' hc; omega

lemma lb_7 : ∀ k, Chain false ⟨-4, -1⟩ ⟨2, -2⟩ k → 3 ≤ k := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, -, hc⟩
  · rcases rem_7 _ h0 with h | h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_7 _ hr with rfl | rfl
    · have := lb_14 k' hc; omega
    · have := lb_19 k' hc; omega

lemma lb_6 : ∀ k, Chain false ⟨-4, -1⟩ ⟨-2, 2⟩ k → 2 ≤ k := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, -, hc⟩
  · rcases rem_6 _ h0 with h | h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_6 _ hr with rfl | rfl
    · have := chain_pos hc; omega
    · have := chain_pos hc; omega

lemma lb_5 : ∀ k, Chain false ⟨1, -3⟩ ⟨4, 0⟩ k → 3 ≤ k := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, -, hc⟩
  · rcases rem_5 _ h0 with h | h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_5 _ hr with rfl | rfl
    · have := lb_17 k' hc; omega
    · have := lb_13 k' hc; omega

lemma lb_4 : ∀ k, Chain false ⟨-5, 2⟩ ⟨2, 2⟩ k → 4 ≤ k := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, -, hc⟩
  · rcases rem_4 _ h0 with h | h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_4 _ hr with rfl | rfl
    · have := lb_12 k' hc; omega
    · have := lb_8 k' hc; omega

lemma lb_2 : ∀ k, Chain false ⟨-5, 2⟩ ⟨-4, -1⟩ k → 4 ≤ k := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, -, hc⟩
  · rcases rem_2 _ h0 with h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_2 _ hr with rfl
    · have := lb_7 k' hc; omega

lemma lb_3 : ∀ k, Chain false ⟨1, -3⟩ ⟨-4, -1⟩ k → 3 ≤ k := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, -, hc⟩
  · rcases rem_3 _ h0 with h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_3 _ hr with rfl
    · have := lb_6 k' hc; omega

lemma lb_1 : ∀ k, Chain false ⟨-5, 2⟩ ⟨1, -3⟩ k → 4 ≤ k := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, -, hc⟩
  · rcases rem_1 _ h0 with h | h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_1 _ hr with rfl | rfl
    · have := lb_3 k' hc; omega
    · have := lb_5 k' hc; omega

lemma lb_0 : ∀ k, Chain false ⟨-3, 4⟩ ⟨-5, 2⟩ k → 5 ≤ k := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, -, hc⟩
  · rcases rem_0 _ h0 with h | h | h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_0 _ hr with rfl | rfl | rfl
    · have := lb_2 k' hc; omega
    · have := lb_4 k' hc; omega
    · have := lb_1 k' hc; omega

lemma g_21 : ∀ k, Chain true ⟨-1, 1⟩ ⟨1, 0⟩ k → k = 1 := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, hg, hc⟩
  · rfl
  · rcases rem_21 _ hr with rfl
    · exact absurd rfl hne

lemma g_22 : ∀ k, Chain true ⟨0, -1⟩ ⟨-1, 0⟩ k → k = 1 := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, hg, hc⟩
  · rfl
  · rcases rem_22 _ hr with rfl
    · exact absurd rfl hne

lemma g_18 : ∀ k, Chain true ⟨-1, -1⟩ ⟨-1, 1⟩ k → k = 2 := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, hg, hc⟩
  · rcases rem_18 _ h0 with h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_18 _ hr with rfl
    · have := g_21 k' hc; omega

lemma g_20 : ∀ k, Chain true ⟨2, -1⟩ ⟨0, -1⟩ k → k = 2 := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, hg, hc⟩
  · rcases rem_20 _ h0 with h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_20 _ hr with rfl
    · have := g_22 k' hc; omega

lemma g_16 : ∀ k, Chain true ⟨3, 0⟩ ⟨2, -1⟩ k → k = 3 := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, hg, hc⟩
  · rcases rem_16 _ h0 with h | h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_16 _ hr with rfl | rfl
    · have := g_20 k' hc; omega
    · have := hg rfl _ isrem_16_0; simp only [N_mk] at this; norm_num at this

lemma g_15 : ∀ k, Chain true ⟨3, 0⟩ ⟨-1, -1⟩ k → k = 3 := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, hg, hc⟩
  · rcases rem_15 _ h0 with h | h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_15 _ hr with rfl | rfl
    · have := hg rfl _ isrem_15_1; simp only [N_mk] at this; norm_num at this
    · have := g_18 k' hc; omega

lemma g_12 : ∀ k, Chain true ⟨2, 2⟩ ⟨3, 0⟩ k → k = 4 := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, hg, hc⟩
  · rcases rem_12 _ h0 with h | h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_12 _ hr with rfl | rfl
    · have := g_16 k' hc; omega
    · have := g_15 k' hc; omega

lemma g_4 : ∀ k, Chain true ⟨-5, 2⟩ ⟨2, 2⟩ k → k = 5 := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, hg, hc⟩
  · rcases rem_4 _ h0 with h | h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_4 _ hr with rfl | rfl
    · have := g_12 k' hc; omega
    · have := hg rfl _ isrem_4_0; simp only [N_mk] at this; norm_num at this

lemma g_0 : ∀ k, Chain true ⟨-3, 4⟩ ⟨-5, 2⟩ k → k = 6 := by
  intro k h
  rcases chain_inv h with ⟨rfl, h0⟩ | ⟨r, k', rfl, hr, hne, hg, hc⟩
  · rcases rem_0 _ h0 with h | h | h <;> simp [QuadraticAlgebra.ext_iff] at h
  · rcases rem_0 _ hr with rfl | rfl | rfl
    · have := hg rfl _ isrem_0_1; simp only [N_mk] at this; norm_num at this
    · have := g_4 k' hc; omega
    · have := hg rfl _ isrem_0_1; simp only [N_mk] at this; norm_num at this

lemma ex5 : Chain false ⟨-3, 4⟩ ⟨-5, 2⟩ 5 :=
  (Chain.step isrem_0_0 (by simp [QuadraticAlgebra.ext_iff]) (by simp)
    (Chain.step isrem_2_0 (by simp [QuadraticAlgebra.ext_iff]) (by simp)
    (Chain.step isrem_7_1 (by simp [QuadraticAlgebra.ext_iff]) (by simp)
    (Chain.step isrem_19_0 (by simp [QuadraticAlgebra.ext_iff]) (by simp)
    (Chain.last isrem_23_0)))))

lemma exg6 : Chain true ⟨-3, 4⟩ ⟨-5, 2⟩ 6 :=
  (Chain.step isrem_0_1 (by simp [QuadraticAlgebra.ext_iff]) (fun _ r' hr' => by rcases rem_0 _ hr' with rfl | rfl | rfl <;> simp only [N_mk] <;> norm_num)
    (Chain.step isrem_4_0 (by simp [QuadraticAlgebra.ext_iff]) (fun _ r' hr' => by rcases rem_4 _ hr' with rfl | rfl <;> simp only [N_mk] <;> norm_num)
    (Chain.step isrem_12_0 (by simp [QuadraticAlgebra.ext_iff]) (fun _ r' hr' => by rcases rem_12 _ hr' with rfl | rfl <;> simp only [N_mk] <;> norm_num)
    (Chain.step isrem_16_0 (by simp [QuadraticAlgebra.ext_iff]) (fun _ r' hr' => by rcases rem_16 _ hr' with rfl | rfl <;> simp only [N_mk] <;> norm_num)
    (Chain.step isrem_20_0 (by simp [QuadraticAlgebra.ext_iff]) (fun _ r' hr' => by rcases rem_20 _ hr' with rfl <;> simp only [N_mk] <;> norm_num)
    (Chain.last isrem_22_0))))))

end H143065

open H143065 in
theorem OMA.solution : type_of% @OMA.S_mo_143065.main := by
  refine ⟨isDomain, fun z => ⟨N_nonneg z, N_eq_zero z⟩, fun a b hb => euclid a b hb, ex5, lb_0, exg6, g_0⟩
