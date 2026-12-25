import OMAStatements.S_mo_310235
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_310235.main := by
  constructor
  · intro p q hp hq hpq
    have hbd : ∀ m n : ℕ, 1 ≤ m → q ^ m ≡ 1 [MOD p ^ n] → p ^ n ≤ q ^ m - 1 := by
      intro m n hm hmod
      have hgt : 1 < q ^ m := Nat.one_lt_pow (show m ≠ 0 by omega) hq.one_lt
      have hd : p ^ n ∣ q ^ m - 1 := (Nat.modEq_iff_dvd' hgt.le).mp hmod.symm
      exact Nat.le_of_dvd (by omega) hd
    refine ⟨hbd, fun M ↦ ⟨q ^ M, fun n hn ↦ ?_⟩⟩
    have hcop : Nat.Coprime q (p ^ n) := ((Nat.coprime_primes hq hp).mpr hpq.symm).pow_right n
    have hord_pos : 0 < orderOf (q : ZMod (p ^ n)) := by
      have hu : IsUnit (q : ZMod (p ^ n)) := (ZMod.isUnit_iff_coprime q (p ^ n)).mpr hcop
      exact isOfFinOrder_iff_pow_eq_one.mp (hu.isOfFinOrder) |>.choose_spec.1 |> fun _ ↦
        orderOf_pos_iff.mpr hu.isOfFinOrder
    have hpow : (q : ZMod (p ^ n)) ^ orderOf (q : ZMod (p ^ n)) = 1 := pow_orderOf_eq_one _
    have hmod : q ^ orderOf (q : ZMod (p ^ n)) ≡ 1 [MOD p ^ n] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast; exact hpow
    have hle := hbd (orderOf (q : ZMod (p ^ n))) n hord_pos hmod
    by_contra hlt
    push Not at hlt
    have hp_ge : q ^ M < p ^ n := by
      have h1 : q ^ M < 2 ^ (q ^ M) := Nat.lt_two_pow_self
      have h2 : 2 ^ (q ^ M) ≤ p ^ (q ^ M) := Nat.pow_le_pow_left hp.two_le _
      have h3 : p ^ (q ^ M) ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
      omega
    have hq_le : q ^ orderOf (q : ZMod (p ^ n)) ≤ q ^ M :=
      Nat.pow_le_pow_right hq.pos hlt.le
    omega
  · intro q B h hq hh hle n
    let : Fact q.Prime := ⟨hq⟩
    refine ⟨pow_padicValNat_dvd, Nat.pow_le_pow_right hq.pos (hle n), fun hdvd ↦ ?_⟩
    have h1 := (padicValNat_dvd_iff_le (show h n ≠ 0 by have := hh n; omega)).mp hdvd
    have := hle n
    omega
