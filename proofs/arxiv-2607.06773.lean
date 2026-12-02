import OMAStatements.S_arxiv_2607_06773
import Mathlib
namespace H
lemma vbound (r m k : ℕ) (hr : 3 ≤ r) (ho : Odd r) (hm : 0 < m) (hk : 2 ^ k ∣ r ^ m - 1) :
    k + 1 ≤ padicValNat 2 (r ^ 2 - 1) + padicValNat 2 m := by
  have hrm : 3 ≤ r ^ m := le_trans hr (Nat.le_self_pow hm.ne' r)
  have h1 : k ≤ padicValNat 2 (r ^ m - 1) := (padicValNat_dvd_iff_le (by omega)).mp hk
  have hodd : Odd (r ^ m) := ho.pow
  have h2 : 1 ≤ padicValNat 2 (r ^ m + 1) := by
    apply (padicValNat_dvd_iff_le (by omega)).mp
    simpa using hodd.add_one.two_dvd
  have e1 : r ^ (2 * m) - 1 = (r ^ m - 1) * (r ^ m + 1) := by
    have := Nat.sq_sub_sq (r ^ m) 1
    rw [one_pow] at this; rw [pow_mul', this, mul_comm]
  have e2 : r ^ 2 - 1 = (r + 1) * (r - 1) := by
    have := Nat.sq_sub_sq r 1
    rwa [one_pow] at this
  have L := padicValNat.pow_two_sub_one (x := r) (n := 2 * m) (by omega)
    (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr ho) (by omega) (even_two_mul m)
  rw [e1, padicValNat.mul (by omega) (by omega), padicValNat.mul (by norm_num) hm.ne',
    padicValNat_self] at L
  rw [e2, padicValNat.mul (by omega) (by omega)]
  omega
lemma diff (k r a b : ℕ) (ℓ A : ℤ) (hr : 3 ≤ r) (ho : Odd r) (hl : Odd ℓ) (hab : a < b)
    (ha : ℓ * (r : ℤ) ^ a ≡ A [ZMOD 2 ^ k]) (hb : ℓ * (r : ℤ) ^ b ≡ A [ZMOD 2 ^ k]) :
    2 ^ k ∣ r ^ (b - a) - 1 := by
  have h := (ha.trans hb.symm)
  have hd : (2:ℤ) ^ k ∣ (ℓ * (r:ℤ) ^ a) * ((r:ℤ) ^ (b - a) - 1) := by
    have := (Int.ModEq.dvd h)
    have e : ℓ * (r:ℤ) ^ b - ℓ * (r:ℤ) ^ a = (ℓ * (r:ℤ) ^ a) * ((r:ℤ) ^ (b - a) - 1) := by
      rw [show b = a + (b - a) by omega, pow_add]; rw [show a + (b - a) - a = b - a by omega]; ring
    rwa [e] at this
  have hc : IsCoprime ((2:ℤ) ^ k) (ℓ * (r:ℤ) ^ a) := by
    apply IsCoprime.pow_left
    have : Odd (ℓ * (r:ℤ) ^ a) := hl.mul (by exact_mod_cast ho.pow)
    obtain ⟨c, hc⟩ := this
    exact ⟨-c, 1, by rw [hc]; ring⟩
  have := hc.dvd_of_dvd_mul_left hd
  have h1 : 1 ≤ r ^ (b - a) := Nat.one_le_pow _ _ (by omega)
  have : ((2 ^ k : ℕ) : ℤ) ∣ ((r ^ (b - a) - 1 : ℕ) : ℤ) := by push_cast [h1]; exact this
  exact_mod_cast this
lemma mainH : ∀ (k r : ℕ) (ℓ A : ℤ), 1 ≤ k → 3 ≤ r → Odd r → Odd ℓ →
    ((Finset.range (2 ^ k)).filter fun n => ℓ * (r : ℤ) ^ n ≡ A [ZMOD 2 ^ k]).card ≤
      2 ^ (padicValNat 2 (r ^ 2 - 1) - 1) := by
  intro k r ℓ A _ hr ho hl
  set t := padicValNat 2 (r ^ 2 - 1)
  set S := (Finset.range (2 ^ k)).filter fun n => ℓ * (r : ℤ) ^ n ≡ A [ZMOD 2 ^ k]
  by_cases hkt : k + 1 ≤ t
  · calc S.card ≤ (Finset.range (2 ^ k)).card := Finset.card_filter_le _ _
      _ = 2 ^ k := Finset.card_range _
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  · push Not at hkt
    set D := 2 ^ (k + 1 - t)
    have hD : 0 < D := by positivity
    have ht1 : 1 ≤ t := by
      have h9 : 9 ≤ r ^ 2 := by nlinarith
      apply (padicValNat_dvd_iff_le (by omega)).mp
      have : Odd (r ^ 2) := ho.pow
      obtain ⟨c, hc⟩ := this
      simp only [pow_one]; exact ⟨c, by omega⟩
    have hkD : 2 ^ k = D * 2 ^ (t - 1) := by rw [← pow_add]; congr 1; omega
    have key : ∀ a ∈ S, ∀ b ∈ S, a < b → D ∣ b - a := by
      intro a ha b hb hab
      simp only [S, Finset.mem_filter] at ha hb
      have := vbound r (b - a) k hr ho (by omega) (diff k r a b ℓ A hr ho hl hab ha.2 hb.2)
      have hv : k + 1 - t ≤ padicValNat 2 (b - a) := by omega
      exact (pow_dvd_pow 2 hv).trans pow_padicValNat_dvd
    calc S.card ≤ (Finset.range (2 ^ (t - 1))).card := by
          apply Finset.card_le_card_of_injOn (fun n => n / D)
          · intro n hn
            simp only [S, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hn
            simp only [Finset.coe_range, Set.mem_Iio]
            rw [Nat.div_lt_iff_lt_mul hD]; rw [hkD] at hn; linarith [hn.1]
          · intro a ha b hb hab
            simp only at hab
            have ha' : a ∈ S := ha
            have hb' : b ∈ S := hb
            rcases lt_trichotomy a b with h | h | h
            · obtain ⟨c, hc⟩ := key a ha' b hb' h
              have h1 := Nat.div_add_mod a D
              have h2 := Nat.div_add_mod b D
              have : b = a + D * c := by omega
              have hc0 : c ≠ 0 := by rintro rfl; omega
              rw [this, Nat.add_mul_div_left _ _ hD] at hab; omega
            · exact h
            · obtain ⟨c, hc⟩ := key b hb' a ha' h
              have : a = b + D * c := by omega
              have hc0 : c ≠ 0 := by rintro rfl; omega
              rw [this, Nat.add_mul_div_left _ _ hD] at hab; omega
      _ = _ := Finset.card_range _
end H
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06773.main := H.mainH
