import OMAStatements.S_mo_337690
import Mathlib

namespace OMA.P_mo_337690

open OMA.S_mo_337690

private lemma dihedral_hom {G : Type*} [Group G] (n : ℕ) (x t : G)
    (hx : x ^ n = 1) (ht : t ^ 2 = 1) (htx : t * x * t⁻¹ = x⁻¹) :
    ∃ φ : DihedralGroup n →* G, φ (DihedralGroup.r 1) = x ∧ φ (DihedralGroup.sr 0) = t := by
  have ht_inv : t⁻¹ = t := by
    apply inv_eq_of_mul_eq_one_right
    simpa [sq] using ht
  have ht2 : t * t = 1 := by simpa [sq] using ht
  have htx' : t * x = x⁻¹ * t := by
    have := congrArg (· * t) htx
    simpa [mul_assoc, ht_inv, ht2] using this
  have htx_pow : ∀ j : ℕ, t * x ^ j = (x ^ j)⁻¹ * t := by
    intro j
    induction j with
    | zero => simp
    | succ r ih =>
      calc t * x ^ (r + 1) = (t * x ^ r) * x := by rw [pow_succ, mul_assoc]
        _ = (x ^ r)⁻¹ * (t * x) := by rw [ih, mul_assoc]
        _ = (x ^ r)⁻¹ * x⁻¹ * t := by rw [htx', mul_assoc]
        _ = (x ^ (r + 1))⁻¹ * t := by rw [← mul_inv_rev, ← pow_succ']
  let powZ : ZMod n → G :=
    match n with
    | 0 => fun (a : ℤ) => x ^ a
    | _ + 1 => fun a => x ^ (ZMod.val a)
  have hpowZ_zero : powZ 0 = 1 := by
    cases n with
    | zero => exact zpow_zero x
    | succ m => simp [powZ]
  have hpowZ_one : powZ 1 = x := by
    cases n with
    | zero => exact zpow_one x
    | succ m =>
      dsimp only [powZ]
      by_cases hm : m = 0
      · subst hm
        have h0 : ((1 : ZMod 1).val) = 0 := by decide
        rw [h0, pow_zero]
        simpa using hx.symm
      · have hgt : 1 < m + 1 := by omega
        have : Fact (1 < m + 1) := ⟨hgt⟩
        rw [ZMod.val_one, pow_one]
  have hpowZ_add : ∀ a b : ZMod n, powZ (a + b) = powZ a * powZ b := by
    intro a b
    cases n with
    | zero => exact zpow_add x a b
    | succ m =>
      dsimp only [powZ]
      rw [ZMod.val_add, ← pow_add]
      conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) (m + 1), pow_add, pow_mul, hx, one_pow, one_mul]
  have hpowZ_neg : ∀ a : ZMod n, powZ (-a) = (powZ a)⁻¹ := by
    intro a
    apply eq_inv_of_mul_eq_one_left
    rw [← hpowZ_add, neg_add_cancel, hpowZ_zero]
  have ht_powZ : ∀ a : ZMod n, t * powZ a = (powZ a)⁻¹ * t := by
    intro a
    cases n with
    | zero =>
      have hz : ∀ z : ℤ, t * x ^ z = (x ^ z)⁻¹ * t := by
        intro z
        induction z using Int.induction_on with
        | zero => simp
        | succ i ih =>
          calc t * x ^ ((i : ℤ) + 1) = (t * x ^ (i : ℤ)) * x := by rw [zpow_add_one, mul_assoc]
            _ = (x ^ (i : ℤ))⁻¹ * (t * x) := by rw [ih, mul_assoc]
            _ = (x ^ (i : ℤ))⁻¹ * x⁻¹ * t := by rw [htx', mul_assoc]
            _ = (x ^ ((i : ℤ) + 1))⁻¹ * t := by rw [← mul_inv_rev, ← zpow_one_add, add_comm]
        | pred i ih =>
          have htxi : t * x⁻¹ = x * t := by
            calc t * x⁻¹ = x * (x⁻¹ * t * x⁻¹) := by group
              _ = x * ((t * x) * x⁻¹) := by rw [← htx']
              _ = x * t := by group
          calc t * x ^ (-(i : ℤ) - 1) = (t * x ^ (-(i : ℤ))) * x⁻¹ := by rw [zpow_sub_one, mul_assoc]
            _ = (x ^ (-(i : ℤ)))⁻¹ * (t * x⁻¹) := by rw [ih, mul_assoc]
            _ = (x ^ (-(i : ℤ)))⁻¹ * x * t := by rw [htxi, mul_assoc]
            _ = (x * (x ^ (-(i : ℤ)))⁻¹) * t := by
                  congr 1
                  rw [← zpow_neg, ← zpow_add_one, ← zpow_one_add, add_comm]
            _ = (x ^ (-(i : ℤ) - 1))⁻¹ * t := by
                  congr 1; rw [zpow_sub_one, mul_inv_rev, inv_inv]
      exact hz a
    | succ m => exact htx_pow a.val
  let φ : DihedralGroup n →* G :=
    { toFun := fun g => match g with
        | DihedralGroup.r i => powZ i
        | DihedralGroup.sr i => t * powZ i
      map_one' := hpowZ_zero
      map_mul' := fun g h => by
        cases g with
        | r i =>
          cases h with
          | r j => exact hpowZ_add i j
          | sr j =>
            change t * powZ (j - i) = powZ i * (t * powZ j)
            have hi' : powZ i * t = t * (powZ i)⁻¹ := by
              calc powZ i * t = powZ i * (t * (powZ i * (powZ i)⁻¹)) := by simp
                _ = powZ i * ((t * powZ i) * (powZ i)⁻¹) := by simp [mul_assoc]
                _ = powZ i * (((powZ i)⁻¹ * t) * (powZ i)⁻¹) := by rw [ht_powZ i]
                _ = t * (powZ i)⁻¹ := by simp [mul_assoc]
            have hcomm : (powZ i)⁻¹ * powZ j = powZ j * (powZ i)⁻¹ := by
              rw [← hpowZ_neg, ← hpowZ_add, ← hpowZ_add, add_comm]
            calc t * powZ (j - i)
                = t * (powZ j * (powZ i)⁻¹) := by rw [sub_eq_add_neg, hpowZ_add, hpowZ_neg]
              _ = t * ((powZ i)⁻¹ * powZ j) := by rw [hcomm]
              _ = (t * (powZ i)⁻¹) * powZ j := by rw [mul_assoc]
              _ = (powZ i * t) * powZ j := by rw [hi']
              _ = powZ i * (t * powZ j) := by rw [mul_assoc]
        | sr i =>
          cases h with
          | r j =>
            change t * powZ (i + j) = t * powZ i * powZ j
            rw [hpowZ_add, mul_assoc]
          | sr j =>
            change powZ (j - i) = t * powZ i * (t * powZ j)
            rw [sub_eq_add_neg, hpowZ_add, hpowZ_neg]
            have htt : t * t = 1 := by simpa [sq] using ht
            calc powZ j * (powZ i)⁻¹ = (powZ i)⁻¹ * powZ j := by
                  rw [← hpowZ_neg, ← hpowZ_add, add_comm, hpowZ_add, hpowZ_neg]
              _ = (powZ i)⁻¹ * (t * t) * powZ j := by rw [htt, mul_one]
              _ = ((powZ i)⁻¹ * t) * (t * powZ j) := by simp [mul_assoc]
              _ = t * powZ i * (t * powZ j) := by rw [← ht_powZ i] }
  exact ⟨φ, hpowZ_one, by change t * powZ 0 = t; rw [hpowZ_zero, mul_one]⟩

private lemma curvs_classify (k l m : ℕ) (hk : 2 ≤ k) (hkl : k ≤ l) (hlm : l ≤ m) :
    ((1 : ℚ) / k + 1 / l + 1 / m > 1 ↔
        k = 2 ∧ l = 2 ∨ (k = 2 ∧ l = 3 ∧ (m = 3 ∨ m = 4 ∨ m = 5))) ∧
    ((1 : ℚ) / k + 1 / l + 1 / m = 1 ↔
        (k = 2 ∧ l = 3 ∧ m = 6) ∨ (k = 2 ∧ l = 4 ∧ m = 4) ∨ (k = 3 ∧ l = 3 ∧ m = 3)) := by
  have hk_pos : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hl_pos : (0 : ℚ) < l := by exact_mod_cast (by omega : 0 < l)
  have hm_pos : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hk_ne : (k : ℚ) ≠ 0 := ne_of_gt hk_pos
  have hl_ne : (l : ℚ) ≠ 0 := ne_of_gt hl_pos
  have hm_ne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
  have hsum_frac : (1 : ℚ) / k + 1 / l + 1 / m =
      ((l * m + k * m + k * l : ℕ) : ℚ) / ((k * l * m : ℕ) : ℚ) := by
    push_cast; field_simp [hk_ne, hl_ne, hm_ne]
  have hclear_gt : (1 : ℚ) / k + 1 / l + 1 / m > 1 ↔ l * m + k * m + k * l > k * l * m := by
    have hmul_pos : (0 : ℚ) < ((k * l * m : ℕ) : ℚ) := by
      push_cast; exact mul_pos (mul_pos hk_pos hl_pos) hm_pos
    rw [hsum_frac, gt_iff_lt, one_lt_div hmul_pos]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  have hclear_eq : (1 : ℚ) / k + 1 / l + 1 / m = 1 ↔ l * m + k * m + k * l = k * l * m := by
    have hmul_ne : ((k * l * m : ℕ) : ℚ) ≠ 0 := by
      push_cast; exact mul_ne_zero (mul_ne_zero hk_ne hl_ne) hm_ne
    rw [hsum_frac, div_eq_one_iff_eq hmul_ne]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  constructor
  · -- > 1
    rw [hclear_gt]
    constructor
    · intro hnat
      have hk_le3 : k ≤ 3 := by
        by_contra hgt; push Not at hgt
        have h1 : k * m ≤ l * m := Nat.mul_le_mul_right m hkl
        have h2 : k * l ≤ l * m := by rw [mul_comm k l]; exact Nat.mul_le_mul_left l (hkl.trans hlm)
        have h3 : 4 * (l * m) ≤ k * (l * m) := Nat.mul_le_mul_right (l * m) hgt
        have hlm_pos : 0 < l * m := Nat.mul_pos (by omega) (by omega)
        have h4 : k * l * m = k * (l * m) := mul_assoc k l m
        set lm := l * m
        omega
      interval_cases k
      · have hl_le3 : l ≤ 3 := by
          by_contra hgt; push Not at hgt
          have h1 : 2 * m ≤ l * m := Nat.mul_le_mul_right m (by omega)
          have h2 : 2 * l ≤ 2 * m := Nat.mul_le_mul_left 2 hlm
          have h3 : 4 * m ≤ l * m := Nat.mul_le_mul_right m hgt
          nlinarith
        interval_cases l
        · left; exact ⟨rfl, rfl⟩
        · have hm_le5 : m ≤ 5 := by nlinarith
          right; exact ⟨rfl, rfl, by omega⟩
      · have h1 : 3 * m ≤ l * m := Nat.mul_le_mul_right m hkl
        have h2 : 3 * l ≤ 3 * m := Nat.mul_le_mul_left 3 hlm
        have h3 : 3 * (l * m) = 3 * l * m := (mul_assoc 3 l m).symm
        nlinarith
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl | rfl⟩) <;> nlinarith
  · -- = 1
    rw [hclear_eq]
    constructor
    · intro h
      have hk_le3 : k ≤ 3 := by
        by_contra hgt; push Not at hgt
        have h1 : k * m ≤ l * m := Nat.mul_le_mul_right m hkl
        have h2 : k * l ≤ l * m := by rw [mul_comm k l]; exact Nat.mul_le_mul_left l (hkl.trans hlm)
        have h3 : 4 * (l * m) ≤ k * (l * m) := Nat.mul_le_mul_right (l * m) hgt
        have hlm_pos : 0 < l * m := Nat.mul_pos (by omega) (by omega)
        have h4 : k * l * m = k * (l * m) := mul_assoc k l m
        set lm := l * m
        omega
      interval_cases k
      · have hl_le4 : l ≤ 4 := by nlinarith
        interval_cases l
        · nlinarith
        · left; exact ⟨rfl, rfl, by nlinarith⟩
        · right; left; exact ⟨rfl, rfl, by nlinarith⟩
      · have hl_le3 : l ≤ 3 := by nlinarith
        interval_cases l
        · right; right; exact ⟨rfl, rfl, by nlinarith⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num

end OMA.P_mo_337690

open OMA.P_mo_337690 OMA.S_mo_337690 in
theorem OMA.solution : type_of% @OMA.S_mo_337690.main := by
  refine ⟨?_, curvs_classify, ?_⟩
  · intro G _ k l m X Y T ⟨hXk, hYl, hXYm, hT2, hTX, hTY⟩
    have hT_inv : T⁻¹ = T := inv_eq_of_mul_eq_one_right (by simpa [sq] using hT2)
    refine ⟨dihedral_hom k X T hXk hT2 hTX, dihedral_hom l Y T hYl hT2 hTY, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [show X⁻¹ * Y * X = X⁻¹ * Y * (X⁻¹)⁻¹ by rw [inv_inv], conj_pow, hYl, mul_one, mul_inv_cancel]
      · rw [inv_pow, show Y⁻¹ * X * Y = Y⁻¹ * X * (Y⁻¹)⁻¹ by rw [inv_inv], conj_pow, hXk,
          mul_one, mul_inv_cancel, inv_one]
      · rw [inv_inv]
        set u := Y⁻¹ * X * Y
        set v := X⁻¹ * Y * X
        have hconj : v * u = u⁻¹ * (u * v) * (u⁻¹)⁻¹ := by group
        rw [hconj, conj_pow, hXYm, mul_one, inv_inv, inv_mul_cancel]
    · calc T * (Y⁻¹ * X * Y) * T⁻¹
          = (T * Y * T⁻¹)⁻¹ * (T * X * T⁻¹) * (T * Y * T⁻¹) := by group
        _ = (Y⁻¹)⁻¹ * X⁻¹ * Y⁻¹ := by rw [hTX, hTY]
        _ = Y * X⁻¹ * Y⁻¹ := by rw [inv_inv]
    · calc T * (X⁻¹ * Y * X) * T⁻¹
          = (T * X * T⁻¹)⁻¹ * (T * Y * T⁻¹) * (T * X * T⁻¹) := by group
        _ = X * Y⁻¹ * X⁻¹ := by rw [hTX, hTY, inv_inv]
    · rw [sq]
      calc X * Y * T * (X * Y * T)
          = X * Y * (T * X * T⁻¹) * (T * Y * T⁻¹) * (T * T) := by group
        _ = X * Y * X⁻¹ * Y⁻¹ := by rw [hTX, hTY, show T * T = 1 by simpa [sq] using hT2, mul_one]
  · let X : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let Y : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
    let T : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hperm_rel : X ^ 2 = 1 ∧ Y ^ 3 = 1 ∧ (X * Y) ^ 3 = 1 ∧ T ^ 2 = 1 ∧
        T * X * T⁻¹ = X⁻¹ ∧ T * Y * T⁻¹ = Y⁻¹ := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (ext i; fin_cases i <;>
          simp [X, Y, T, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.swap_apply_def])
    have hne_rel : X ≠ 1 ∧ Y ≠ 1 ∧ T ≠ 1 ∧ (Y⁻¹ * X * Y) * (X⁻¹ * Y * X) ≠ 1 := by
      refine ⟨fun h => by have := congrArg (· 0) h; simp [X, Equiv.swap_apply_def] at this,
        fun h => by have := congrArg (· 0) h; simp [Y, Equiv.swap_apply_def] at this,
        fun h => by have := congrArg (· 0) h; simp [T, Equiv.swap_apply_def] at this,
        fun h => by
          have := congrArg (· 0) h
          simp [X, Y, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.swap_apply_def] at this⟩
    have hpow4 : ((Y⁻¹ * X * Y) * (X⁻¹ * Y * X)) ^ 3 = 1 := by
      ext i; fin_cases i <;>
        simp [X, Y, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.swap_apply_def]
    have ord_prime : ∀ {g : Equiv.Perm (Fin 4)} {q : ℕ}, (q = 2 ∨ q = 3) → g ^ q = 1 → g ≠ 1 →
        orderOf g = q := by
      intro g q hq hg hne
      have hdvd : orderOf g ∣ q := orderOf_dvd_of_pow_eq_one hg
      have hne1 : orderOf g ≠ 1 := fun h1 => hne (orderOf_eq_one_iff.mp h1)
      rcases hq with rfl | rfl
      · have hle : orderOf g ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
        have hpos : 0 < orderOf g := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
        omega
      · have hle : orderOf g ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
        have hpos : 0 < orderOf g := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
        have hne2 : orderOf g ≠ 2 := fun h2 => by rw [h2] at hdvd; norm_num at hdvd
        omega
    refine ⟨X, Y, T, ⟨hperm_rel.1, hperm_rel.2.1, hpow4, hperm_rel.2.2.2.1,
      hperm_rel.2.2.2.2.1, hperm_rel.2.2.2.2.2⟩, ?_, ?_, ?_, ?_⟩
    · exact ord_prime (Or.inl rfl) hperm_rel.1 hne_rel.1
    · exact ord_prime (Or.inr rfl) hperm_rel.2.1 hne_rel.2.1
    · exact ord_prime (Or.inl rfl) hperm_rel.2.2.2.1 hne_rel.2.2.1
    · exact ord_prime (Or.inr rfl) hpow4 hne_rel.2.2.2
