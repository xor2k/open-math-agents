import OMAReductions.R_OeisA5258_conjecture_R2
import Mathlib

open Polynomial

theorem OMA.solution : OMA.R_OeisA5258_conjecture_R2.H1 := by
  unfold OMA.R_OeisA5258_conjecture_R2.H1
  intro p d f hp h0 hl hl2 hc hirr
  have := Fact.mk hp
  have hprim : f.IsPrimitive := by
    intro r hr
    obtain ⟨q, hq⟩ := hr
    have := congrArg (fun z => z.coeff 0) hq
    simp only [coeff_C_mul, h0] at this
    exact IsUnit.of_mul_eq_one (b := (q.coeff 0)) this.symm
  have hirrZ : ¬ Irreducible f := by
    rwa [hprim.irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
  have hnu : ¬ IsUnit f := by
    intro hu
    rcases Polynomial.isUnit_iff.mp hu with ⟨r, hr, hrf⟩
    have : f.leadingCoeff = r := by rw [← hrf, leadingCoeff_C]
    rw [this] at hl
    exact hp.one_lt.ne' (by
      have := Int.natAbs_dvd_natAbs.mpr hl
      rcases Int.isUnit_iff.mp hr with h | h <;> subst h <;> simp_all)
  rw [irreducible_iff] at hirrZ
  push_neg at hirrZ
  obtain ⟨a, b, hab, ha, hb⟩ := hirrZ hnu
  have hpa := isPrimitive_of_dvd hprim (Dvd.intro b hab.symm)
  have hpb := isPrimitive_of_dvd hprim (Dvd.intro_left a hab.symm)
  have degpos : ∀ q : ℤ[X], q.IsPrimitive → ¬ IsUnit q → 0 < q.natDegree := by
    intro q hq hu
    by_contra h0'
    push_neg at h0'
    have hq0 : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    have hu0 : IsUnit (q.coeff 0) := hq _ ⟨1, by rw [mul_one]; exact hq0⟩
    rw [hq0] at hu
    exact hu (isUnit_C.mpr hu0)
  have hlc : f.leadingCoeff = a.leadingCoeff * b.leadingCoeff := by rw [hab, leadingCoeff_mul]
  -- one of the leading coefficients is not divisible by p
  have key : ∀ u v : ℤ[X], f = u * v → ¬ (p : ℤ) ∣ u.leadingCoeff → u.natDegree ≤ d := by
    intro u v huv hu
    have hu' : (Int.castRingHom (ZMod p)) u.leadingCoeff ≠ 0 := by
      simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hu
    have e1 : (u.map (Int.castRingHom (ZMod p))).natDegree = u.natDegree :=
      natDegree_map_of_leadingCoeff_ne_zero _ hu'
    have hf0 : f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
      intro h
      have := congrArg (fun q => q.coeff 0) h
      simp [h0] at this
    have hfd : (f.map (Int.castRingHom (ZMod p))).natDegree ≤ d := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [coeff_map]
      simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hc k (by exact_mod_cast hk)
    have hm : f.map (Int.castRingHom (ZMod p)) = u.map (Int.castRingHom (ZMod p)) * v.map (Int.castRingHom (ZMod p)) := by
      rw [huv, Polynomial.map_mul]
    rw [hm] at hf0 hfd
    have hv0 : v.map (Int.castRingHom (ZMod p)) ≠ 0 := right_ne_zero_of_mul hf0
    have hu0 : u.map (Int.castRingHom (ZMod p)) ≠ 0 := left_ne_zero_of_mul hf0
    rw [natDegree_mul hu0 hv0] at hfd
    omega
  have fin : ∀ u : ℤ[X], u ∣ f → u.IsPrimitive → ¬ IsUnit u → u.natDegree ≤ d →
      ∃ g : ℚ[X], g ∣ f.map (Int.castRingHom ℚ) ∧ 0 < g.natDegree ∧ g.natDegree ≤ d := by
    intro u hu hpu hnu hd
    refine ⟨u.map (Int.castRingHom ℚ), Polynomial.map_dvd _ hu, ?_, ?_⟩
    · rw [natDegree_map_eq_of_injective (RingHom.injective_int _)]; exact degpos u hpu hnu
    · rw [natDegree_map_eq_of_injective (RingHom.injective_int _)]; exact hd
  by_cases hpa' : (p : ℤ) ∣ a.leadingCoeff
  · have hpb' : ¬ (p : ℤ) ∣ b.leadingCoeff := by
      intro h
      apply hl2
      rw [hlc, pow_two]
      exact mul_dvd_mul hpa' h
    exact fin b (Dvd.intro_left a hab.symm) hpb hb (key b a (by rw [hab, mul_comm]) hpb')
  · exact fin a (Dvd.intro b hab.symm) hpa ha (key a b hab hpa')
