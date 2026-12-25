import OMAStatements.S_mo_357327
import Mathlib

open OMA.S_mo_357327

theorem OMA.solution : type_of% @OMA.S_mo_357327.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ f H _
    exact ⟨{
      toFun := fun ψ =>
        ⟨fun n =>
          { toFun := fun h => (ψ h).1 n
            map_one' := by simp [map_one]
            map_mul' := fun a b => by simp [map_mul] },
         fun n => MonoidHom.ext fun h => (ψ h).2 n⟩
      invFun := fun ⟨φ, hφ⟩ =>
        { toFun := fun h => ⟨fun n => φ n h, fun n => DFunLike.congr_fun (hφ n) h⟩
          map_one' := Subtype.ext (funext fun n => map_one (φ n))
          map_mul' := fun a b => Subtype.ext (funext fun n => map_mul (φ n) a b) }
      left_inv := fun ψ => MonoidHom.ext fun h => Subtype.ext (funext fun n => rfl)
      right_inv := fun ⟨φ, _⟩ => Subtype.ext (funext fun n => MonoidHom.ext fun h => rfl)
    }⟩
  · intro ℓ m k hcop φ
    have hcop_pow : Nat.Coprime m (ℓ ^ k) := hcop.pow_right k
    ext x
    have h1 : m • φ x = 0 := by
      rw [← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero (ZMod m) m, zero_mul, map_zero]
    have h2 : (ℓ ^ k) • φ x = 0 := by
      rw [nsmul_eq_mul, CharP.cast_eq_zero (ZMod (ℓ ^ k)) (ℓ ^ k), zero_mul]
    have hbez : (m : ℤ) * Nat.gcdA m (ℓ ^ k) + (ℓ ^ k : ℤ) * Nat.gcdB m (ℓ ^ k) = 1 := by
      have := Nat.gcd_eq_gcd_ab m (ℓ ^ k)
      rw [hcop_pow.gcd_eq_one, Nat.cast_one] at this
      exact this.symm
    have h1z : (m : ℤ) • φ x = 0 := by simpa only [natCast_zsmul] using h1
    have h2z : ((ℓ ^ k : ℕ) : ℤ) • φ x = 0 := by simpa only [natCast_zsmul] using h2
    calc φ x = (1 : ℤ) • φ x := (one_zsmul _).symm
      _ = ((m : ℤ) * Nat.gcdA m (ℓ ^ k) + ((ℓ ^ k : ℕ) : ℤ) * Nat.gcdB m (ℓ ^ k)) • φ x := by
            rw [← hbez]; norm_cast
      _ = Nat.gcdA m (ℓ ^ k) • ((m : ℤ) • φ x) +
            Nat.gcdB m (ℓ ^ k) • (((ℓ ^ k : ℕ) : ℤ) • φ x) := by
            rw [add_zsmul, mul_comm (m : ℤ), mul_zsmul, mul_comm ((ℓ ^ k : ℕ) : ℤ), mul_zsmul]
      _ = 0 := by rw [h1z, h2z, smul_zero, smul_zero, add_zero]
  · intro m n hcop
    exact ⟨(ZMod.chineseRemainder hcop).toAddEquiv⟩
  · intro ℓ m k hcop
    have hcop_pow : Nat.Coprime m (ℓ ^ k) := hcop.pow_right k
    constructor
    · have hu : IsUnit (m : ZMod (ℓ ^ k)) := (ZMod.isUnit_iff_coprime m (ℓ ^ k)).mpr hcop_pow
      obtain ⟨u, hmu⟩ := hu
      rw [← hmu]
      exact (Units.mulLeft u).bijective
    · have hu : IsUnit (ℓ : ZMod m) := (ZMod.isUnit_iff_coprime ℓ m).mpr hcop.symm
      obtain ⟨u, hlu⟩ := hu
      rw [← hlu]
      exact (Units.mulLeft u).bijective
