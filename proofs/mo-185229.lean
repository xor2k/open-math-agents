import OMAStatements.S_mo_185229
import Mathlib.Tactic

namespace OMA.Mo185229

open OMA.S_mo_185229

private lemma two_dvd_mul_succ (x : Int) : 2 ∣ x * (x + 1) := by
  have hm : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hm with hm | hm
  · obtain ⟨q, rfl⟩ : ∃ q, x = 2 * q := ⟨x / 2, by omega⟩
    exact ⟨q * (2 * q + 1), by ring⟩
  · obtain ⟨q, rfl⟩ : ∃ q, x = 2 * q + 1 := ⟨x / 2, by omega⟩
    exact ⟨(2 * q + 1) * (q + 1), by ring⟩

private lemma two_dvd_mul_pred (x : Int) : 2 ∣ x * (x - 1) := by
  have h := two_dvd_mul_succ (x - 1)
  have heq : (x - 1) * ((x - 1) + 1) = x * (x - 1) := by ring
  rwa [heq] at h

private lemma six_dvd_three_consec (n : Int) : 6 ∣ (n - 1) * n * (n + 1) := by
  have h2 : 2 ∣ (n - 1) * n * (n + 1) := by
    rcases two_dvd_mul_pred n with ⟨k, hk⟩
    refine ⟨k * (n + 1), ?_⟩
    calc (n - 1) * n * (n + 1) = (n * (n - 1)) * (n + 1) := by ring
    _ = 2 * k * (n + 1) := by rw [hk]
    _ = 2 * (k * (n + 1)) := by ring
  have h3 : 3 ∣ (n - 1) * n * (n + 1) := by
    have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hm with hm | hm | hm
    · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q := ⟨n / 3, by omega⟩
      exact ⟨(3 * q - 1) * q * (3 * q + 1), by ring⟩
    · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 1 := ⟨n / 3, by omega⟩
      exact ⟨q * (3 * q + 1) * (3 * q + 2), by ring⟩
    · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 2 := ⟨n / 3, by omega⟩
      exact ⟨(3 * q + 1) * (3 * q + 2) * (q + 1), by ring⟩
  rcases h2 with ⟨x, hx⟩
  rcases h3 with ⟨y, hy⟩
  exact ⟨x - y, by linarith⟩

private lemma twentyfour_dvd_four_consec (n : Int) : 24 ∣ (n - 1) * n * (n + 1) * (n + 2) := by
  have h8 : 8 ∣ (n - 1) * n * (n + 1) * (n + 2) := by
    have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hm with hm | hm | hm | hm
    · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q := ⟨n / 4, by omega⟩
      exact ⟨(4 * q - 1) * q * (4 * q + 1) * (2 * q + 1), by ring⟩
    · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 1 := ⟨n / 4, by omega⟩
      exact ⟨q * (4 * q + 1) * (2 * q + 1) * (4 * q + 3), by ring⟩
    · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 2 := ⟨n / 4, by omega⟩
      exact ⟨(4 * q + 1) * (2 * q + 1) * (4 * q + 3) * (q + 1), by ring⟩
    · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 3 := ⟨n / 4, by omega⟩
      exact ⟨(2 * q + 1) * (4 * q + 3) * (q + 1) * (4 * q + 5), by ring⟩
  have h3 : 3 ∣ (n - 1) * n * (n + 1) * (n + 2) := by
    rcases six_dvd_three_consec n with ⟨k, hk⟩
    refine ⟨2 * k * (n + 2), ?_⟩
    rw [hk]; ring
  rcases h8 with ⟨x, hx⟩
  rcases h3 with ⟨y, hy⟩
  exact ⟨3 * x - y, by linarith⟩

private lemma four_dvd_sq_sub_five (n : Int) : 4 ∣ n * n * (n * n - 5) := by
  have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hm with hm | hm
  · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q := ⟨n / 2, by omega⟩
    exact ⟨q * q * (4 * q * q - 5), by ring⟩
  · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    exact ⟨(2 * q + 1) * (2 * q + 1) * (q * q + q - 1), by ring⟩

private def poly24 (S : SurfaceHRRData) (n : Int) : Int :=
  12 * chiL S * (chiL S + 1)
  - 12 * n * n * (S.L2 - S.LK)
  + 4 * n * (n * n - 1) * S.LK
  - (n - 1) * n * (n + 1) * (n + 2) * S.K2
  + 6 * n * n * (n * n - 5) * S.chiO

private lemma two_mul_chiL (S : SurfaceHRRData) :
    2 * chiL S = S.L2 - S.LK + 2 * S.chiO := by
  have h : 2 * ((S.L2 - S.LK) / 2) = S.L2 - S.LK := Int.mul_ediv_cancel' S.wu_parity
  unfold chiL
  linarith

private lemma twentyfour_mul_universalChi (S : SurfaceHRRData) (n : Int) :
    24 * universalChi S n = poly24 S n := by
  have h1 : 2 * ((chiL S * (chiL S + 1)) / 2) = chiL S * (chiL S + 1) :=
    Int.mul_ediv_cancel' (two_dvd_mul_succ (chiL S))
  have h2 : 2 * ((S.L2 - S.LK) / 2) = S.L2 - S.LK :=
    Int.mul_ediv_cancel' S.wu_parity
  have h3 : 6 * (((n - 1) * n * (n + 1)) / 6) = (n - 1) * n * (n + 1) :=
    Int.mul_ediv_cancel' (six_dvd_three_consec n)
  have h4 : 24 * (((n - 1) * n * (n + 1) * (n + 2)) / 24) = (n - 1) * n * (n + 1) * (n + 2) :=
    Int.mul_ediv_cancel' (twentyfour_dvd_four_consec n)
  have h5 : 4 * ((n * n * (n * n - 5)) / 4) = n * n * (n * n - 5) :=
    Int.mul_ediv_cancel' (four_dvd_sq_sub_five n)
  unfold universalChi poly24
  linear_combination
    12 * h1 - 12 * n * n * h2 + 4 * S.LK * h3 - S.K2 * h4 + 6 * S.chiO * h5

private lemma sumNat_const (n : Nat) :
    sumNat n (fun _ => (1 : ℚ)) = (n : ℚ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumNat n (fun _ => (1 : ℚ)) + 1 = ((n + 1 : Nat) : ℚ)
    rw [ih]; push_cast; ring

private lemma sumNat_id (n : Nat) :
    sumNat n (fun j => (j : ℚ)) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    change sumNat n (fun j => (j : ℚ)) + (n : ℚ) = ((n + 1 : Nat) : ℚ) * (((n + 1 : Nat) : ℚ) - 1) / 2
    rw [ih]; push_cast; ring

private lemma sumNat_ch2 (S : SurfaceHRRData) (r n : Nat) (hn : n ≤ r + 1) :
    sumNat n (fun j =>
      let a : ℚ := (j : ℚ)
      let b : ℚ := ((r - j : Nat) : ℚ)
      (a * a * ((S.K2 : ℚ) - 2 * (S.c2 : ℚ)) + 2 * a * b * (S.c2 : ℚ)) / 2) =
    (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) / 12 * ((S.K2 : ℚ) - 2 * (S.c2 : ℚ))
    + (n : ℚ) * ((n : ℚ) - 1) * (3 * (r : ℚ) - 2 * (n : ℚ) + 1) / 6 * (S.c2 : ℚ) := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    have hn' : n ≤ r + 1 := Nat.le_of_succ_le hn
    have hnr : n ≤ r := Nat.le_of_lt_succ hn
    change sumNat n (fun j =>
      ((j : ℚ) * (j : ℚ) * ((S.K2 : ℚ) - 2 * (S.c2 : ℚ)) + 2 * (j : ℚ) * ((r - j : Nat) : ℚ) * (S.c2 : ℚ)) / 2)
      + ((n : ℚ) * (n : ℚ) * ((S.K2 : ℚ) - 2 * (S.c2 : ℚ)) + 2 * (n : ℚ) * ((r - n : Nat) : ℚ) * (S.c2 : ℚ)) / 2
      = _
    rw [ih hn', Nat.cast_sub hnr]
    push_cast
    ring

private lemma chSymOmega_eq (S : SurfaceHRRData) (r : Nat) :
    chSymOmega S r =
    { rk := (r : ℚ) + 1
      c1L := 0
      c1K := (r : ℚ) * ((r : ℚ) + 1) / 2
      ch2 := (r : ℚ) * ((r : ℚ) + 1) * (2 * (r : ℚ) + 1) / 12 * ((S.K2 : ℚ) - 2 * (S.c2 : ℚ))
             + ((r : ℚ) - 1) * (r : ℚ) * ((r : ℚ) + 1) / 6 * (S.c2 : ℚ) } := by
  unfold chSymOmega
  have h1 := sumNat_const (r + 1)
  have h2 := sumNat_id (r + 1)
  have h3 := sumNat_ch2 S r (r + 1) (le_refl _)
  simp only [Nat.cast_add, Nat.cast_one] at h1 h2 h3
  rw [h1, h2, h3]
  congr 1 <;> ring

private lemma twentyfour_mul_chiExcep (S : SurfaceHRRData) (k : Int) :
    24 * chiExcep S k = ((poly24 S k - poly24 S (k - 2) : Int) : ℚ) := by
  have hc2 : (S.c2 : ℚ) = 12 * (S.chiO : ℚ) - (S.K2 : ℚ) := by
    have h : (S.K2 + S.c2 : Int) = 12 * S.chiO := S.noether
    have hq : ((S.K2 + S.c2 : Int) : ℚ) = ((12 * S.chiO : Int) : ℚ) := congrArg (Int.cast : Int → ℚ) h
    push_cast at hq
    linarith
  unfold chiExcep
  split_ifs with hk0 hk1
  · have hr : ((-k).toNat : ℚ) = -(k : ℚ) := by
      have hcast : ((-k).toNat : Int) = -k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast hcast
    rw [chSymOmega_eq, hr]
    unfold hrrSurface chMul chLine tdSurface poly24
    simp only []
    push_cast
    rw [hc2]
    ring
  · subst hk1
    unfold poly24
    push_cast
    ring
  · have hr : ((k - 2).toNat : ℚ) = (k : ℚ) - 2 := by
      have hcast : ((k - 2).toNat : Int) = k - 2 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast hcast
    rw [chSymOmega_eq, hr]
    unfold hrrSurface chMul chLine tdSurface poly24
    simp only []
    push_cast
    rw [hc2]
    ring

private lemma universalChi_zero (S : SurfaceHRRData) :
    universalChi S 0 = (chiL S * (chiL S + 1)) / 2 := by
  have h1 := twentyfour_mul_universalChi S 0
  have h2 : 2 * ((chiL S * (chiL S + 1)) / 2) = chiL S * (chiL S + 1) :=
    Int.mul_ediv_cancel' (two_dvd_mul_succ (chiL S))
  unfold poly24 at h1
  linarith

private lemma universalChi_neg_one (S : SurfaceHRRData) :
    universalChi S (-1) = (chiL S * (chiL S - 1)) / 2 := by
  have h1 := twentyfour_mul_universalChi S (-1)
  have h2 : 2 * ((chiL S * (chiL S - 1)) / 2) = chiL S * (chiL S - 1) :=
    Int.mul_ediv_cancel' (two_dvd_mul_pred (chiL S))
  have h3 := two_mul_chiL S
  unfold poly24 at h1
  have h4 : 24 * universalChi S (-1) = 12 * chiL S * (chiL S + 1) - 12 * (S.L2 - S.LK) - 24 * S.chiO := by
    linarith
  have h5 : 12 * chiL S * (chiL S + 1) - 12 * (S.L2 - S.LK) - 24 * S.chiO = 12 * chiL S * (chiL S - 1) := by
    linear_combination 12 * h3
  linarith

private lemma universalChi_jump (S : SurfaceHRRData) (k : Int) :
    ((universalChi S k - universalChi S (k - 2) : Int) : ℚ) = chiExcep S k := by
  have h1 := twentyfour_mul_universalChi S k
  have h2 := twentyfour_mul_universalChi S (k - 2)
  have h3 := twentyfour_mul_chiExcep S k
  have h4 : 24 * ((universalChi S k - universalChi S (k - 2) : Int) : ℚ) =
      ((poly24 S k - poly24 S (k - 2) : Int) : ℚ) := by
    have hz : 24 * (universalChi S k - universalChi S (k - 2)) = poly24 S k - poly24 S (k - 2) := by
      linarith
    exact_mod_cast hz
  linarith

private def canonicalSystem (S : SurfaceHRRData) : HilbertTwoSystem S where
  chiHilb := universalChi S
  chi_zero := universalChi_zero S
  chi_neg_one := universalChi_neg_one S
  equiv_jump := universalChi_jump S

private lemma system_eq_universal (S : SurfaceHRRData) (H : HilbertTwoSystem S) (n : Int) :
    H.chiHilb n = universalChi S n := by
  let d : Int → Int := fun m => H.chiHilb m - universalChi S m
  have hd0 : d 0 = 0 := by
    change H.chiHilb 0 - universalChi S 0 = 0
    rw [H.chi_zero, universalChi_zero S]; ring
  have hd1 : d (-1) = 0 := by
    change H.chiHilb (-1) - universalChi S (-1) = 0
    rw [H.chi_neg_one, universalChi_neg_one S]; ring
  have hjump : ∀ k : Int, d k = d (k - 2) := by
    intro k
    have hq1 := H.equiv_jump k
    have hq2 := universalChi_jump S k
    have hq : ((H.chiHilb k - H.chiHilb (k - 2) : Int) : ℚ) =
        ((universalChi S k - universalChi S (k - 2) : Int) : ℚ) := hq1.trans hq2.symm
    have hz : H.chiHilb k - H.chiHilb (k - 2) = universalChi S k - universalChi S (k - 2) :=
      Int.cast_injective hq
    change H.chiHilb k - universalChi S k = H.chiHilb (k - 2) - universalChi S (k - 2)
    linarith
  have hstep : ∀ k : Int, d (2 * k) = 0 ∧ d (2 * k - 1) = 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => exact ⟨by simpa using hd0, by simpa using hd1⟩
    | succ k ih =>
      have ha := hjump (2 * ((k:Int) + 1))
      have hb := hjump (2 * ((k:Int) + 1) - 1)
      have ha' : 2 * ((k:Int) + 1) - 2 = 2 * (k:Int) := by ring
      have hb' : 2 * ((k:Int) + 1) - 1 - 2 = 2 * (k:Int) - 1 := by ring
      rw [ha'] at ha
      rw [hb'] at hb
      exact ⟨ha.trans ih.1, hb.trans ih.2⟩
    | pred k ih =>
      have ha := hjump (2 * (-(k:Int)))
      have hb := hjump (2 * (-(k:Int)) - 1)
      have ha' : 2 * (-(k:Int)) - 2 = 2 * (-(k:Int) - 1) := by ring
      have hb' : 2 * (-(k:Int)) - 1 - 2 = 2 * (-(k:Int) - 1) - 1 := by ring
      rw [ha'] at ha
      rw [hb'] at hb
      exact ⟨ha.symm.trans ih.1, hb.symm.trans ih.2⟩
  have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
  have hdn : d n = 0 := by
    rcases hm with hm | hm
    · have hn : n = 2 * (n / 2) := by omega
      rw [hn]; exact (hstep (n / 2)).1
    · have hn : n = 2 * ((n / 2) + 1) - 1 := by omega
      rw [hn]; exact (hstep ((n / 2) + 1)).2
  change H.chiHilb n - universalChi S n = 0 at hdn
  linarith

private lemma part1_proof :
    ∀ a b : Nat,
      let chi : Int := (a : Int) - (b : Int)
      let invChi : Int := ((a : Int) * ((a : Int) + 1)) / 2 + ((b : Int) * ((b : Int) - 1)) / 2 - (a : Int) * (b : Int)
      let antiChi : Int := ((a : Int) * ((a : Int) - 1)) / 2 + ((b : Int) * ((b : Int) + 1)) / 2 - (a : Int) * (b : Int)
      invChi = (chi * (chi + 1)) / 2 ∧
      antiChi = (chi * (chi - 1)) / 2 ∧
      invChi + antiChi = chi * chi := by
  intro a b chi invChi antiChi
  have ha1 : 2 * (((a : Int) * ((a : Int) + 1)) / 2) = (a : Int) * ((a : Int) + 1) :=
    Int.mul_ediv_cancel' (two_dvd_mul_succ (a : Int))
  have ha2 : 2 * (((a : Int) * ((a : Int) - 1)) / 2) = (a : Int) * ((a : Int) - 1) :=
    Int.mul_ediv_cancel' (two_dvd_mul_pred (a : Int))
  have hb1 : 2 * (((b : Int) * ((b : Int) + 1)) / 2) = (b : Int) * ((b : Int) + 1) :=
    Int.mul_ediv_cancel' (two_dvd_mul_succ (b : Int))
  have hb2 : 2 * (((b : Int) * ((b : Int) - 1)) / 2) = (b : Int) * ((b : Int) - 1) :=
    Int.mul_ediv_cancel' (two_dvd_mul_pred (b : Int))
  have hc1 : 2 * ((chi * (chi + 1)) / 2) = chi * (chi + 1) :=
    Int.mul_ediv_cancel' (two_dvd_mul_succ chi)
  have hc2 : 2 * ((chi * (chi - 1)) / 2) = chi * (chi - 1) :=
    Int.mul_ediv_cancel' (two_dvd_mul_pred chi)
  have hinv : invChi = (chi * (chi + 1)) / 2 := by
    have hpoly : (a : Int) * ((a : Int) + 1) + (b : Int) * ((b : Int) - 1) - 2 * (a : Int) * (b : Int) =
        chi * (chi + 1) := by dsimp [chi]; ring
    dsimp [invChi]
    linarith
  have hanti : antiChi = (chi * (chi - 1)) / 2 := by
    have hpoly : (a : Int) * ((a : Int) - 1) + (b : Int) * ((b : Int) + 1) - 2 * (a : Int) * (b : Int) =
        chi * (chi - 1) := by dsimp [chi]; ring
    dsimp [antiChi]
    linarith
  refine ⟨hinv, hanti, ?_⟩
  rw [hinv, hanti]
  have hpoly : chi * (chi + 1) + chi * (chi - 1) = 2 * (chi * chi) := by ring
  linarith

private lemma part2_proof :
    ∀ S : SurfaceHRRData,
      (Nonempty (HilbertTwoSystem S)) ∧
      (∀ (H : HilbertTwoSystem S) (n : Int),
        H.chiHilb n = universalChi S n ∧
        24 * H.chiHilb n =
          12 * chiL S * (chiL S + 1)
          - 12 * n * n * (S.L2 - S.LK)
          + 4 * n * (n * n - 1) * S.LK
          - (n - 1) * n * (n + 1) * (n + 2) * S.K2
          + 6 * n * n * (n * n - 5) * S.chiO) := by
  intro S
  refine ⟨⟨canonicalSystem S⟩, ?_⟩
  intro H n
  have heq := system_eq_universal S H n
  refine ⟨heq, ?_⟩
  rw [heq]
  exact twentyfour_mul_universalChi S n

private lemma h24_of (S : SurfaceHRRData) (H : HilbertTwoSystem S) (n : Int) :
    24 * H.chiHilb n = poly24 S n := by
  rw [system_eq_universal S H n]; exact twentyfour_mul_universalChi S n

private lemma part3_proof :
    ∀ S : SurfaceHRRData,
      (∃ T : SurfaceHRRData,
        T.chiO = S.chiO ∧ T.K2 = S.K2 ∧
        T.L2 = S.K2 - 2 * S.LK + S.L2 ∧ T.LK = S.K2 - S.LK) ∧
      (∀ H : HilbertTwoSystem S, H.chiHilb 1 = H.chiHilb (-1)) ∧
      (∀ (T : SurfaceHRRData) (H : HilbertTwoSystem S) (HT : HilbertTwoSystem T),
        T.chiO = S.chiO → T.K2 = S.K2 →
        T.L2 = S.K2 - 2 * S.LK + S.L2 → T.LK = S.K2 - S.LK →
        ∀ n : Int, H.chiHilb n = HT.chiHilb (-n)) := by
  intro S
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨{
      chiO := S.chiO
      K2 := S.K2
      c2 := S.c2
      noether := S.noether
      L2 := S.K2 - 2 * S.LK + S.L2
      LK := S.K2 - S.LK
      wu_parity := by
        rcases S.wu_parity with ⟨m, hm⟩
        exact ⟨m, by linarith⟩
    }, rfl, rfl, rfl, rfl⟩
  · intro H
    have h1 := h24_of S H 1
    have h2 := h24_of S H (-1)
    have hpoly : poly24 S 1 = poly24 S (-1) := by unfold poly24; ring
    linarith
  · intro T H HT hchiO hK2 hL2 hLK n
    have hchiL : chiL T = chiL S := by
      have hT := two_mul_chiL T
      have hS := two_mul_chiL S
      linarith
    have h1' := h24_of S H n
    have h2' := h24_of T HT (-n)
    have hpoly : poly24 S n = poly24 T (-n) := by
      unfold poly24
      rw [hchiL, hchiO, hK2, hL2, hLK]
      ring
    linarith

private lemma part4_proof :
    (∀ (S : SurfaceHRRData) (H : HilbertTwoSystem S) (dS n : Int),
        S.chiO = 1 → S.K2 = dS →
        24 * H.chiHilb n =
          12 * chiL S * (chiL S + 1)
          - 12 * n * n * (S.L2 - S.LK)
          + 4 * n * (n * n - 1) * S.LK
          - (n - 1) * n * (n + 1) * (n + 2) * dS
          + 6 * n * n * (n * n - 5)) ∧
     (∀ d : Int,
        (∃ S : SurfaceHRRData, S.chiO = 1 ∧ S.K2 = 9 ∧ S.L2 = d * d ∧ S.LK = -3 * d) ∧
        (∀ (S : SurfaceHRRData) (H : HilbertTwoSystem S),
          S.chiO = 1 → S.K2 = 9 → S.L2 = d * d → S.LK = -3 * d →
          (∀ n : Int,
            8 * H.chiHilb n =
              (d + n + 1) * (d + n + 2) * (d * d - 2 * d * n + 3 * d - n * n - 3 * n + 4)) ∧
          H.chiHilb (-d) = ((d + 1) * (d + 2)) / 2 ∧
          H.chiHilb (-d - 1) = 0 ∧
          H.chiHilb (-d - 2) = 0)) := by
  refine ⟨?_, ?_⟩
  · intro S H dS n hchiO hK2
    have h := ((part2_proof S).2 H n).2
    rw [hchiO, hK2] at h
    linarith
  · intro d
    refine ⟨?_, ?_⟩
    · refine ⟨{
        chiO := 1
        K2 := 9
        c2 := 3
        noether := by norm_num
        L2 := d * d
        LK := -3 * d
        wu_parity := by
          rcases two_dvd_mul_succ d with ⟨k, hk⟩
          refine ⟨k + d, ?_⟩
          linear_combination hk
      }, rfl, rfl, rfl, rfl⟩
    · intro S H hchiO hK2 hL2 hLK
      have hp2 : ∀ n : Int,
          8 * H.chiHilb n =
            (d + n + 1) * (d + n + 2) * (d * d - 2 * d * n + 3 * d - n * n - 3 * n + 4) := by
        intro n
        have h24 := h24_of S H n
        have h2chi : 2 * chiL S = d * d + 3 * d + 2 := by
          have h := two_mul_chiL S
          rw [hchiO, hL2, hLK] at h
          linarith
        have hchi_sq : 12 * chiL S * (chiL S + 1) = 3 * (2 * chiL S) * (2 * chiL S + 2) := by ring
        have hpoly : poly24 S n =
            3 * ((d + n + 1) * (d + n + 2) * (d * d - 2 * d * n + 3 * d - n * n - 3 * n + 4)) := by
          unfold poly24
          rw [hchi_sq, h2chi, hchiO, hK2, hL2, hLK]
          ring
        linarith
      refine ⟨hp2, ?_, ?_, ?_⟩
      · have hnd := hp2 (-d)
        have h2 : 2 * (((d + 1) * (d + 2)) / 2) = (d + 1) * (d + 2) := by
          have hdvd := two_dvd_mul_succ (d + 1)
          have heq : (d + 1) * (d + 2) = (d + 1) * ((d + 1) + 1) := by ring
          rw [heq]
          exact Int.mul_ediv_cancel' hdvd
        have hpoly : (d + (-d) + 1) * (d + (-d) + 2) *
            (d * d - 2 * d * (-d) + 3 * d - (-d) * (-d) - 3 * (-d) + 4) =
            4 * ((d + 1) * (d + 2)) := by ring
        linarith
      · have hnd1 := hp2 (-d - 1)
        have hpoly : (d + (-d - 1) + 1) * (d + (-d - 1) + 2) *
            (d * d - 2 * d * (-d - 1) + 3 * d - (-d - 1) * (-d - 1) - 3 * (-d - 1) + 4) = 0 := by ring
        linarith
      · have hnd2 := hp2 (-d - 2)
        have hpoly : (d + (-d - 2) + 1) * (d + (-d - 2) + 2) *
            (d * d - 2 * d * (-d - 2) + 3 * d - (-d - 2) * (-d - 2) - 3 * (-d - 2) + 4) = 0 := by ring
        linarith

private lemma part5_proof :
    (∀ (S : SurfaceHRRData) (H : HilbertTwoSystem S) (n : Int),
        S.chiO = 2 → S.K2 = 0 → S.LK = 0 →
        let q : Int := S.L2 - 2 * n * n
        8 * H.chiHilb n = (q + 6) * (q + 4) ∧
        H.chiHilb n = ((q / 2 + 3) * (q / 2 + 2)) / 2) ∧
     (∀ (S : SurfaceHRRData) (H : HilbertTwoSystem S) (n : Int),
        S.chiO = 0 → S.K2 = 0 → S.LK = 0 →
        8 * H.chiHilb n = S.L2 * (S.L2 - 4 * n * n + 2)) := by
  refine ⟨?_, ?_⟩
  · intro S H n hchiO hK2 hLK q
    have h24 := h24_of S H n
    have h2chi : 2 * chiL S = S.L2 + 4 := by
      have h := two_mul_chiL S
      rw [hchiO, hLK] at h
      linarith
    have hchi_sq : 12 * chiL S * (chiL S + 1) = 3 * (2 * chiL S) * (2 * chiL S + 2) := by ring
    have h8 : 8 * H.chiHilb n = (q + 6) * (q + 4) := by
      have hpoly : poly24 S n = 3 * ((q + 6) * (q + 4)) := by
        unfold poly24
        rw [hchi_sq, h2chi, hchiO, hK2, hLK]
        dsimp [q]
        ring
      linarith
    refine ⟨h8, ?_⟩
    have hq_even : 2 ∣ q := by
      rcases S.wu_parity with ⟨m, hm⟩
      rw [hLK] at hm
      refine ⟨m - n * n, ?_⟩
      dsimp [q]
      linarith
    have hq2 : 2 * (q / 2) = q := Int.mul_ediv_cancel' hq_even
    have hprod2 : 2 * (((q / 2 + 3) * (q / 2 + 2)) / 2) = (q / 2 + 3) * (q / 2 + 2) := by
      have hdvd := two_dvd_mul_succ (q / 2 + 2)
      have heq : (q / 2 + 3) * (q / 2 + 2) = (q / 2 + 2) * ((q / 2 + 2) + 1) := by ring
      rw [heq]
      exact Int.mul_ediv_cancel' hdvd
    have hpoly : 4 * ((q / 2 + 3) * (q / 2 + 2)) = (q + 6) * (q + 4) := by
      linear_combination (2 * (q / 2) + q + 10) * hq2
    linarith
  · intro S H n hchiO hK2 hLK
    have h24 := h24_of S H n
    have h2chi : 2 * chiL S = S.L2 := by
      have h := two_mul_chiL S
      rw [hchiO, hLK] at h
      linarith
    have hchi_sq : 12 * chiL S * (chiL S + 1) = 3 * (2 * chiL S) * (2 * chiL S + 2) := by ring
    have hpoly : poly24 S n = 3 * (S.L2 * (S.L2 - 4 * n * n + 2)) := by
      unfold poly24
      rw [hchi_sq, h2chi, hchiO, hK2, hLK]
      ring
    linarith

end OMA.Mo185229

theorem OMA.solution : type_of% @OMA.S_mo_185229.main :=
  ⟨OMA.Mo185229.part1_proof,
   OMA.Mo185229.part2_proof,
   OMA.Mo185229.part3_proof,
   OMA.Mo185229.part4_proof,
   OMA.Mo185229.part5_proof⟩
