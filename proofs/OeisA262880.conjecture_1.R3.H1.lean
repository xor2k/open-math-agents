import OMAReductions.R_OeisA262880_conjecture_1_R3
import Mathlib

/-!
# Local solubility for a square and weighted cubes

Over odd prime fields, a nonzero square and two scaled cubes suffice. For the
prime 2, the identity `(4 * v + 1)^2 = 8 * (2 * v^2 + v) + 1` reduces the
problem to a quadratic with odd derivative.
-/

open Finset
open scoped Pointwise

private def nonzeroPowers {q : ℕ} [Fact q.Prime] (a : ZMod q) (d : ℕ) : Finset (ZMod q) :=
  (univ.erase 0).image fun x => a * x ^ d

private theorem card_nonzeroPowers {q : ℕ} [Fact q.Prime] {a : ZMod q} (ha : a ≠ 0)
    {d : ℕ} (hd : 0 < d) : q - 1 ≤ d * (nonzeroPowers a d).card := by
  have hcard : (univ.erase (0 : ZMod q)).card = q - 1 := by simp [ZMod.card]
  rw [← hcard, nonzeroPowers]
  apply card_le_mul_card_image
  intro b _
  calc
    _ ≤ (Polynomial.nthRootsFinset d (b / a)).card := by
      apply card_le_card
      intro x hx
      rw [Polynomial.mem_nthRootsFinset hd]
      have he : a * x ^ d = b := (mem_filter.mp hx).2
      exact (eq_div_iff ha).2 (by simpa only [mul_comm] using he)
    _ ≤ d := by
      rw [Polynomial.nthRootsFinset_def]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem card_cubeImage {q : ℕ} [Fact q.Prime] {a : ZMod q} (ha : a ≠ 0) :
    q - 1 ≤ 3 * ((univ.image (fun x : ZMod q => a * x ^ 3)).card - 1) := by
  let C := (univ : Finset (ZMod q)).image (fun x => a * x ^ 3)
  have hz : (0 : ZMod q) ∈ C := mem_image.mpr ⟨0, mem_univ _, by simp⟩
  have hsub : nonzeroPowers a 3 ⊆ C.erase 0 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact mem_erase.mpr ⟨mul_ne_zero ha (pow_ne_zero _ (mem_erase.mp hx).1),
      mem_image_of_mem _ (mem_univ _)⟩
  rw [← card_erase_of_mem hz]
  exact (card_nonzeroPowers ha (by decide)).trans (Nat.mul_le_mul_left 3 (card_le_card hsub))

private theorem square_add_two_cubes {q : ℕ} [hprime : Fact q.Prime] (hq : 5 ≤ q)
    {a b : ZMod q} (ha : a ≠ 0) (hb : b ≠ 0) (target : ZMod q) :
    ∃ u x y : ZMod q, u ≠ 0 ∧ u ^ 2 + a * x ^ 3 + b * y ^ 3 = target := by
  let S := nonzeroPowers (1 : ZMod q) 2
  let C := univ.image (fun x : ZMod q => a * x ^ 3)
  let D := univ.image (fun y : ZMod q => b * y ^ 3)
  have hS : S.Nonempty := ⟨1, mem_image.mpr ⟨1, by simp, by simp⟩⟩
  have hC : C.Nonempty := ⟨_, mem_image_of_mem _ (mem_univ (0 : ZMod q))⟩
  have hD : D.Nonempty := ⟨_, mem_image_of_mem _ (mem_univ (0 : ZMod q))⟩
  have hs : q - 1 ≤ 2 * S.card := card_nonzeroPowers one_ne_zero (by decide)
  have hc : q - 1 ≤ 3 * (C.card - 1) := card_cubeImage ha
  have hd : q - 1 ≤ 3 * (D.card - 1) := card_cubeImage hb
  have hsc := ZMod.cauchy_davenport hprime.out hS hC
  have hscd := ZMod.cauchy_davenport hprime.out (hS.add hC) hD
  have hle : (S + C + D).card ≤ q := by
    simpa only [ZMod.card] using card_le_univ (S + C + D)
  have hcard : (S + C + D).card = Fintype.card (ZMod q) := by
    rw [ZMod.card]
    omega
  have hm : target ∈ S + C + D := by
    rw [((S + C + D).card_eq_iff_eq_univ).mp hcard]
    exact mem_univ _
  obtain ⟨v, hv, t, ht, rfl⟩ := mem_add.mp hm
  obtain ⟨r, hr, s, hss, rfl⟩ := mem_add.mp hv
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hr
  obtain ⟨x, _, rfl⟩ := mem_image.mp hss
  obtain ⟨y, _, rfl⟩ := mem_image.mp ht
  exact ⟨u, x, y, (mem_erase.mp hu).1, by rw [one_mul]⟩

private theorem first_coefficient_bounds : ∀ bc ∈ OeisA262880.pairs1, 0 < bc.1 ∧ bc.1 ≤ 4 := by
  decide

private theorem two_ne_zero_zmod {q : ℕ} [Fact q.Prime] (hodd : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  have hq : q.Prime := Fact.out
  exact (ZMod.natCast_eq_zero_iff 2 q).not.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_le_of_ne hq.two_le (Ne.symm hodd)))

private theorem odd_prime_representation {q : ℕ} [hprime : Fact q.Prime] (hodd : q ≠ 2)
    {b : ℕ} (hb : 0 < b ∧ b ≤ 4) (n : ℕ) :
    ∃ u x y : ZMod q, u ≠ 0 ∧ u ^ 2 + 8 * (x ^ 3 + (b : ZMod q) * y ^ 3) = 8 * n + 1 := by
  by_cases h3 : q = 3
  · subst q
    exact ⟨1, n, 0, one_ne_zero, by rw [ZMod.pow_card]; ring⟩
  have hq5 : 5 ≤ q := by
    have h := hprime.out.eq_two_or_odd.resolve_left hodd
    have := hprime.out.two_le
    omega
  have hb' : (b : ZMod q) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff b q).not.mpr (Nat.not_dvd_of_pos_of_lt hb.1 (by omega))
  have h8 : (8 : ZMod q) ≠ 0 := by
    rw [show (8 : ZMod q) = 2 ^ 3 by norm_num]
    exact pow_ne_zero _ (two_ne_zero_zmod hodd)
  obtain ⟨u, x, y, hu, h⟩ := square_add_two_cubes hq5 h8 (mul_ne_zero h8 hb') (8 * n + 1)
  exact ⟨u, x, y, hu, by simpa only [mul_add, mul_assoc, add_assoc] using h⟩

private theorem lift_quadratic {q : ℕ} [Fact q.Prime] (a b c N u : ℕ)
    (hu : Nat.ModEq q (a * u ^ 2 + b * u + c) N)
    (hderiv : 2 * (a : ZMod q) * (u : ZMod q) + (b : ZMod q) ≠ 0) (k : ℕ) :
    ∃ v : ℕ, Nat.ModEq q v u ∧ Nat.ModEq (q ^ k) (a * v ^ 2 + b * v + c) N := by
  induction k with
  | zero =>
    exact ⟨u, Nat.ModEq.refl _, by rw [pow_zero]; exact Nat.modEq_one⟩
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      exact ⟨u, Nat.ModEq.refl _, by simpa only [zero_add, pow_one] using hu⟩
    obtain ⟨v, hv, hroot⟩ := ih
    let m := q ^ k
    let D := 2 * a * v + b
    have hm : q ∣ m := dvd_pow_self q hk
    have hv' : (v : ZMod q) = (u : ZMod q) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hv
    have hD : (D : ZMod q) ≠ 0 := by simpa [D, hv'] using hderiv
    obtain ⟨e, he⟩ := (hroot.dvd : (m : ℤ) ∣ (N : ℤ) - (a * v ^ 2 + b * v + c : ℕ))
    -- If the error is m * e, the correction is m * s with s * D = e modulo q.
    let s := ((e : ZMod q) / (D : ZMod q)).val
    have hs : ((s * D : ℕ) : ZMod q) = (e : ZMod q) := by
      rw [Nat.cast_mul]
      simpa only [s, ZMod.natCast_zmod_val] using div_mul_cancel₀ (e : ZMod q) hD
    have hcorr : (q : ℤ) ∣ e - ((s * D : ℕ) : ℤ) := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp
      simpa only [Int.cast_natCast] using hs
    refine ⟨v + m * s, ?_, ?_⟩
    · have hstep : Nat.ModEq q (v + m * s) v := by
        simpa only [zero_mul, add_zero] using
          (Nat.ModEq.refl v).add (hm.modEq_zero_nat.mul_right s)
      exact hstep.trans hv
    · obtain ⟨d, hd⟩ := hm
      obtain ⟨r, hr⟩ := hcorr
      have hd' : (m : ℤ) = (q : ℤ) * (d : ℤ) := by exact_mod_cast hd
      apply Nat.modEq_iff_dvd.mpr
      refine ⟨r - a * d * (s : ℤ) ^ 2, ?_⟩
      rw [show q ^ (k + 1) = m * q from pow_succ q k]
      dsimp only [D] at hr
      push_cast at he hr ⊢
      rw [← (Nat.cast_pow q k : (m : ℤ) = (q : ℤ) ^ k)] at he
      linear_combination he + (m : ℤ) * hr - (a : ℤ) * (m : ℤ) * (s : ℤ) ^ 2 * hd'

theorem OMA.solution : OMA.R_OeisA262880_conjecture_1_R3.H1 := by
  intro bc hbc n q hq k
  let hprime : Fact q.Prime := ⟨hq⟩
  by_cases htwo : q = 2
  · subst q
    have hbase : Nat.ModEq 2 (2 * n ^ 2 + 1 * n + 0) n := by
      simpa only [one_mul, add_zero, zero_add] using
        (dvd_mul_right 2 (n ^ 2)).modEq_zero_nat.add (Nat.ModEq.refl n)
    have hderiv : 2 * ((2 : ℕ) : ZMod 2) * (n : ZMod 2) + ((1 : ℕ) : ZMod 2) ≠ 0 := by
      rw [ZMod.natCast_self 2]
      simp
    obtain ⟨v, _, hv⟩ := lift_quadratic 2 1 0 n n hbase hderiv k
    refine ⟨4 * v + 1, 0, 0, 0, ?_, ?_⟩
    · exact Nat.coprime_two_right.mpr ⟨2 * v, by omega⟩
    · have h := (hv.mul_left 8).add (Nat.ModEq.refl 1)
      simpa [show (4 * v + 1) ^ 2 = 8 * (2 * v ^ 2 + v) + 1 by ring] using h
  · obtain ⟨u, x, y, hu, hxy⟩ := odd_prime_representation htwo (first_coefficient_bounds bc hbc) n
    let c := 8 * (x.val ^ 3 + bc.1 * y.val ^ 3)
    have hbase : Nat.ModEq q (1 * u.val ^ 2 + 0 * u.val + c) (8 * n + 1) := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa [c] using hxy
    have hderiv : 2 * ((1 : ℕ) : ZMod q) * (u.val : ZMod q) + ((0 : ℕ) : ZMod q) ≠ 0 := by
      simpa using mul_ne_zero (two_ne_zero_zmod htwo) hu
    obtain ⟨v, hv, hmod⟩ := lift_quadratic 1 0 c (8 * n + 1) u.val hbase hderiv k
    refine ⟨v, x.val, y.val, 0, ?_, ?_⟩
    · apply (ZMod.isUnit_iff_coprime _ _).mp
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hv, ZMod.natCast_zmod_val]
      exact isUnit_iff_ne_zero.mpr hu
    · simpa [c] using hmod
