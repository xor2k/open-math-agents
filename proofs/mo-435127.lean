import OMAStatements.S_mo_435127
import Mathlib

open OMA.S_mo_435127

namespace OMA_Helpers

lemma power {K : Type} [Field K] (f : K → ℤ)
    (hm : ∀ x y, x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y)
    (p : K) (hp : p ≠ 0) (hf : f p = 1) (n : ℤ) : f (p ^ n) = n := by
  induction n using Int.induction_on with
  | zero =>
    have h := hm 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    rw [zpow_zero]
    omega
  | succ n ih =>
    rw [zpow_add₀ hp, zpow_one, hm _ _ (zpow_ne_zero _ hp) hp, ih, hf]
  | pred n ih =>
    have h := hm (p ^ (-(n : ℤ) - 1)) p (zpow_ne_zero _ hp) hp
    rw [← zpow_add_one₀ hp, sub_add_cancel, ih, hf] at h
    omega

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_435127.main := by
  intro K L _ _ _ v w π R hπ hv hR hu hm a ha
  have heq : R a = v.val a := by
    have hp := zpow_ne_zero (-v.val a) hπ
    have h := hu _ (mul_ne_zero ha hp) (by
      rw [v.mul _ _ ha hp, power _ v.mul π hπ hv, add_neg_cancel])
    rw [hm _ _ ha hp, power _ hm π hπ hR] at h
    omega
  refine ⟨heq, ?_⟩
  intro r e hr span h2 hw2 he extv
  have nz : ∀ z : K, z ≠ 0 → algebraMap K L z ≠ 0 :=
    fun z hz => (map_ne_zero_iff _ (algebraMap K L).injective).mpr hz
  have hma := nz a ha
  have hr0 : r ≠ 0 := by
    intro h
    simp [← hr, h] at hma
  have hs := extv a ha
  rw [← hr, sq, w.mul _ _ hr0 hr0] at hs
  rw [heq]
  constructor
  · rintro ⟨k, hk⟩
    have hwr : w.val r = e * k := by
      rw [hk] at hs
      nlinarith
    obtain ⟨b, hb, hwb⟩ := w.uniformizer
    obtain ⟨x, y, hxy⟩ := span b
    suffices hd : e ∣ (1 : ℤ) by
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hd
      omega
    have base : ∀ z : K, algebraMap K L z ≠ 0 → e ∣ w.val (algebraMap K L z) := by
      intro z hz
      exact ⟨v.val z, extv z (by rintro rfl; simp at hz)⟩
    have rad : ∀ t : L, t ≠ 0 → t = algebraMap K L y * r → e ∣ w.val t := by
      rintro t ht rfl
      have hy : algebraMap K L y ≠ 0 := left_ne_zero_of_mul ht
      rw [w.mul _ _ hy hr0, hwr]
      exact dvd_add (base y hy) (dvd_mul_right _ _)
    by_cases hx : algebraMap K L x = 0
    · rw [hx, zero_add] at hxy
      exact hwb ▸ rad b hb hxy
    have dx := base x hx
    rcases lt_trichotomy (w.val (algebraMap K L x)) (w.val b) with h | h | h
    · have hdouble := mul_ne_zero h2 hx
      have hv2 := w.mul _ _ h2 hx
      rw [hw2, zero_add] at hv2
      obtain ⟨hc, hwc⟩ := w.sub _ _ hdouble hb (hv2.trans_lt h)
      have norm : algebraMap K L (x ^ 2 - y ^ 2 * a) =
          b * (2 * algebraMap K L x - b) := by
        rw [map_sub, map_mul, map_pow, map_pow, ← hr, hxy]
        ring
      have hn := base (x ^ 2 - y ^ 2 * a) (norm.symm ▸ mul_ne_zero hb hc)
      rw [norm, w.mul _ _ hb hc, hwc, hv2, hwb] at hn
      exact (dvd_add_left dx).mp hn
    · rwa [h, hwb] at dx
    · obtain ⟨ht, hwt⟩ := w.sub _ _ hb hx h
      rw [← hwb, ← hwt]
      apply rad _ ht
      rw [hxy, add_sub_cancel_left]
  · rintro rfl
    exact ⟨w.val r, by omega⟩
