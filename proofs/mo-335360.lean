import OMAStatements.S_mo_335360
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335360.main := by
  intro G _ _ _ n hn
  have hm_pos : 0 < Nat.card G := Nat.card_pos
  have hn_pos : 0 < n := Nat.pos_of_dvd_of_pos hn hm_pos
  set m := Nat.card G
  set q := m / n
  have hqm : q * n = m := Nat.div_mul_cancel hn
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hm_pos hn) hn_pos
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = m := orderOf_eq_card_of_forall_mem_zpowers hg
  have hgm : g ^ m = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one g
  let f : Fin n → {x : G // x ^ n = 1} := fun i =>
    ⟨g ^ (i.val * q), by
      rw [← pow_mul, mul_assoc, hqm, mul_comm i.val m, pow_mul, hgm, one_pow]⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro i j hij
      have hij' : g ^ (i.val * q) = g ^ (j.val * q) := congrArg Subtype.val hij
      wlog hle : i.val ≤ j.val generalizing i j
      · exact (this hij.symm hij'.symm (le_of_not_ge hle)).symm
      have hsub : g ^ ((j.val - i.val) * q) = 1 := by
        rw [Nat.sub_mul, pow_sub _ (Nat.mul_le_mul_right q hle), hij', mul_inv_cancel]
      have hdvd : m ∣ (j.val - i.val) * q := by
        rw [← hord]
        exact orderOf_dvd_of_pow_eq_one hsub
      rw [← hqm] at hdvd
      have hdvd' : n ∣ j.val - i.val := by
        rw [mul_comm q n] at hdvd
        exact Nat.dvd_of_mul_dvd_mul_right hq_pos hdvd
      have hlt : j.val - i.val < n := lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
      have hzero : j.val - i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
      ext
      omega
    · rintro ⟨x, hx⟩
      obtain ⟨k, hk⟩ := hg x
      dsimp at hk
      subst hk
      have hk_int : (g ^ (k % (m : ℤ))) = g ^ k := by
        conv_rhs => rw [← Int.emod_add_mul_ediv k m]
        rw [zpow_add, zpow_mul, zpow_natCast, hgm, one_zpow, mul_one]
      have hkn : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (by positivity)
      set a : ℕ := (k % (m : ℤ)).toNat
      have ha : (a : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg hkn
      have hxa : g ^ k = g ^ a := by
        rw [← hk_int, ← ha, zpow_natCast]
      have hx' : (g ^ a) ^ n = 1 := hxa ▸ hx
      have hdvd : m ∣ a * n := by
        rw [← hord]
        apply orderOf_dvd_of_pow_eq_one
        rw [pow_mul]
        exact hx'
      rw [← hqm] at hdvd
      have hqa : q ∣ a := Nat.dvd_of_mul_dvd_mul_right hn_pos hdvd
      obtain ⟨r, hr⟩ := hqa
      refine ⟨⟨r % n, Nat.mod_lt r hn_pos⟩, ?_⟩
      ext
      dsimp [f]
      rw [hxa, hr]
      conv_rhs => rw [← Nat.mod_add_div r n]
      rw [mul_comm q (r % n + n * (r / n)), add_mul, pow_add, mul_assoc n (r / n) q,
        mul_comm n ((r / n) * q), mul_assoc (r / n) q n, hqm, mul_comm (r / n) m,
        pow_mul g m (r / n), hgm, one_pow, mul_one]
  rw [← Nat.card_eq_of_bijective f hf_bij, Nat.card_eq_fintype_card, Fintype.card_fin]
