import OMAStatements.S_mo_350238
import Mathlib.Data.ZMod.Basic

open Equiv.Perm

private theorem rotation_even_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    sign (Equiv.addRight (1 : ZMod n)) = 1 ↔ Odd n := by
  let r : Equiv.Perm (ZMod n) := Equiv.addRight 1
  have h1 : (1 : ZMod n) ≠ 0 := by
    have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
    exact one_ne_zero
  have hmove (x : ZMod n) : r x ≠ x := by
    change x + 1 ≠ x
    intro hx
    apply h1
    exact add_left_cancel (hx.trans (add_zero x).symm)
  have hpow (k : ℕ) : (r ^ k) 0 = (k : ZMod n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply, ih, Nat.cast_succ]
      rfl
  have hcycle : r.IsCycle := by
    refine ⟨0, hmove 0, fun {y} _ => ⟨(y.val : ℤ), ?_⟩⟩
    rw [zpow_natCast, hpow, ZMod.natCast_zmod_val]
  classical
  have hs : r.support = Finset.univ := by
    ext x
    simp [mem_support, hmove]
  change sign r = 1 ↔ Odd n
  rw [hcycle.sign, hs, Finset.card_univ, ZMod.card, ← mul_neg_one, ← pow_succ,
    neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)]
  rw [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero, Nat.odd_iff]
  omega

private theorem reflection_even_iff {n : ℕ} [NeZero n] (hn : Odd n) :
    sign (Equiv.neg (ZMod n)) = 1 ↔ Even ((n - 1) / 2) := by
  classical
  let s : Equiv.Perm (ZMod n) := Equiv.neg (ZMod n)
  have hsq : s ^ 2 = 1 := by
    ext x
    simp [pow_two, mul_apply, s]
  have hfixed : Fintype.card (Function.fixedPoints s) = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨0, neg_zero⟩, fun x => ?_⟩
    apply Subtype.ext
    have hx : -(x : ZMod n) = x := x.property
    exact (ZMod.add_self_eq_zero_iff_eq_zero hn).mp (eq_neg_iff_add_eq_zero.mp hx.symm)
  change sign s = 1 ↔ _
  rw [sign_of_pow_two_eq_one hsq, ZMod.card, hfixed,
    neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)]

theorem OMA.solution : type_of% @OMA.S_mo_350238.main := by
  intro n _ hn
  classical
  rw [Subgroup.closure_le]
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
    mem_alternatingGroup]
  rw [rotation_even_iff hn]
  constructor
  · rintro ⟨ho, hs⟩
    have he := (reflection_even_iff ho).mp hs
    rw [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at he
    rw [Nat.odd_iff] at ho
    omega
  · intro hm
    have ho : Odd n := Nat.odd_iff.mpr (by omega)
    refine ⟨ho, (reflection_even_iff ho).mpr ?_⟩
    rw [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]
    omega
