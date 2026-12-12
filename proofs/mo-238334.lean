import OMAStatements.S_mo_238334
import Mathlib.Tactic.Ring

open OMA.S_mo_238334 Polynomial

namespace Mo238334Proof

private theorem augmentation (p : ℕ) (s : Polynomial ℤ) (hs : s.coeff 0 = 0) :
    zpRel p (C (p : ℤ) * s) 0 := by
  constructor
  · simp [hs]
  · intro n _
    rw [coeff_zero, sub_zero, coeff_C_mul]
    exact ⟨s.coeff n, rfl⟩

private theorem power_nonzero (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    ¬ zpRel p (X ^ k) 0 := by
  intro h
  cases k with
  | zero =>
    have hc := h.1
    rw [coeff_X_pow_self, coeff_zero] at hc
    exact one_ne_zero hc
  | succ k =>
    have hd := h.2 (k + 1) (by omega)
    rw [coeff_X_pow_self, coeff_zero, sub_zero] at hd
    have hp' := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) hd
    omega

private theorem collapse {R : Type} [CommRing R] {S : Submonoid R}
    (h : (0 : R) ∈ S) {M : Type} [AddCommGroup M] [Module R M] :
    isLocZero (M := M) S := by
  intro m
  exact ⟨⟨0, h⟩, zero_smul R m⟩

end Mo238334Proof

open Mo238334Proof

theorem OMA.solution : type_of% @OMA.S_mo_238334.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R H_rel H_X H_F H_rel' _ _ _ _ _ _ _ _ _ S j iStar δ
      hexact₁ hexact₂ hloc₁ hloc₂
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, s⟩ ⟨b, t⟩ ⟨v, hv⟩
      refine ⟨v, ?_⟩
      change (v : R) • ((t : R) • iStar a - (s : R) • iStar b) = 0
      simpa only [map_smul, map_sub, map_zero] using congrArg iStar hv
    · rintro ⟨a, s⟩ ⟨b, t⟩ ⟨v, hv⟩
      change (v : R) • ((t : R) • iStar a - (s : R) • iStar b) = 0 at hv
      let d : H_X := (t : R) • a - (s : R) • b
      have hd : iStar ((v : R) • d) = 0 := by
        simpa only [d, map_smul, map_sub] using hv
      obtain ⟨u, hu⟩ := (hexact₁ _).mp hd
      obtain ⟨w, hw⟩ := hloc₁ u
      refine ⟨w * v, ?_⟩
      change ((w : R) * (v : R)) • d = 0
      rw [mul_smul, ← hu, ← j.map_smul, hw, map_zero]
    · rintro ⟨y, s⟩
      obtain ⟨t, ht⟩ := hloc₂ (δ y)
      have hδ : δ ((t : R) • y) = 0 := by rwa [map_smul]
      obtain ⟨x, hx⟩ := (hexact₂ _).mp hδ
      refine ⟨(x, s * t), 1, ?_⟩
      change (1 : R) • ((s : R) • iStar x - ((s : R) * (t : R)) • y) = 0
      rw [hx, mul_smul, sub_self, smul_zero]
  · intro p hp
    refine ⟨?_, ?_, augmentation p X coeff_X_zero⟩
    · intro h
      have hc := h.1
      rw [coeff_C_zero, coeff_zero] at hc
      omega
    · simpa only [pow_one] using power_nonzero p hp 1
  · intro p hp
    exact ⟨augmentation p, power_nonzero p hp⟩
  · intro R _ p q a b hcoprime x y hpx hqy S hxS hyS
    obtain ⟨r, hr⟩ := hxS
    obtain ⟨s, hs⟩ := hyS
    have hab : (a : R) * (p : R) + (b : R) * (q : R) = 1 := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using
        congrArg (fun z : ℤ => (z : R)) hcoprime
    have hxy : x * y = 0 := by
      calc
        x * y = ((a : R) * (p : R) + (b : R) * (q : R)) * (x * y) := by
          rw [hab, one_mul]
        _ = (a : R) * ((p : R) * x) * y + (b : R) * ((q : R) * y) * x := by
          ring
        _ = 0 := by simp [hpx, hqy]
    have hprod : (r * x) * (s * y) = 0 := by
      rw [show (r * x) * (s * y) = (r * s) * (x * y) by ring, hxy, mul_zero]
    have hz : (0 : R) ∈ S := hprod ▸ S.mul_mem hr hs
    exact ⟨hz, fun {_} _ _ => collapse hz⟩
  · intro R _ p u hpu x hpx S hxS
    have hx : x = 0 := by
      calc
        x = (u * (p : R)) * x := by rw [hpu, one_mul]
        _ = 0 := by rw [mul_assoc, hpx, mul_zero]
    obtain ⟨r, hr⟩ := hxS
    have hz : (0 : R) ∈ S := by simpa [hx] using hr
    exact ⟨hx, hz, fun {_} _ _ => collapse hz⟩
