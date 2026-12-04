import OMAStatements.S_mo_357338
import Mathlib

open OMA.S_mo_357338

theorem OMA.solution : type_of% @OMA.S_mo_357338.main := by
  intro x y t n _ hcop hprod
  have hsum : (2 : ℤ) ∣ x + y ↔ ((2 : ℤ) ∣ x ↔ (2 : ℤ) ∣ y) := by
    simpa only [even_iff_two_dvd] using (Int.even_add (m := x) (n := y))
  have hboth (hx : (2 : ℤ) ∣ x) (hy : (2 : ℤ) ∣ y) : False := by
    have hu : IsUnit (2 : ℤ) := hcop.isUnit_of_dvd' hx hy
    first
    | exact Int.prime_two.not_isUnit hu
    | exact Int.prime_two.not_unit hu
  have liftPower {a b c : ℤ} (ha : (2 : ℤ) ∣ a)
      (hb : ¬ (2 : ℤ) ∣ b) (hc : ¬ (2 : ℤ) ∣ c)
      (he : a * (b * c) = t ^ n) : (2 : ℤ) ^ n ∣ a := by
    have htwo : (2 : ℤ) ∣ a * (b * c) := dvd_mul_of_dvd_left ha (b * c)
    rw [he] at htwo
    have ht : (2 : ℤ) ∣ t := Int.prime_two.dvd_of_dvd_pow htwo
    have hp : (2 : ℤ) ^ n ∣ a * (b * c) := by
      rw [he]
      exact pow_dvd_pow_of_dvd ht n
    exact Int.prime_two.pow_dvd_of_dvd_mul_right n (Int.prime_two.not_dvd_mul hb hc) hp
  by_cases hx : (2 : ℤ) ∣ x
  · have hy : ¬ (2 : ℤ) ∣ y := hboth hx
    have hz : ¬ (2 : ℤ) ∣ x + y := fun hz => hy ((hsum.mp hz).mp hx)
    have he : x * (y * (x + y)) = t ^ n := by
      calc
        x * (y * (x + y)) = x * y * (x + y) := by ac_rfl
        _ = t ^ n := hprod
    exact Or.inl ⟨liftPower hx hy hz he, hy, hz⟩
  · by_cases hy : (2 : ℤ) ∣ y
    · have hz : ¬ (2 : ℤ) ∣ x + y := fun hz => hx ((hsum.mp hz).mpr hy)
      have he : y * (x * (x + y)) = t ^ n := by
        calc
          y * (x * (x + y)) = x * y * (x + y) := by ac_rfl
          _ = t ^ n := hprod
      exact Or.inr (Or.inl ⟨liftPower hy hx hz he, hx, hz⟩)
    · have hz : (2 : ℤ) ∣ x + y :=
        hsum.mpr ⟨fun h => (hx h).elim, fun h => (hy h).elim⟩
      have he : (x + y) * (x * y) = t ^ n := by
        calc
          (x + y) * (x * y) = x * y * (x + y) := by ac_rfl
          _ = t ^ n := hprod
      exact Or.inr (Or.inr ⟨liftPower hz hx hy he, hx, hy⟩)
