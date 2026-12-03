import OMAStatements.S_mo_292734
import Mathlib

open scoped IsMulCommutative

theorem OMA.solution : type_of% @OMA.S_mo_292734.main := by
  intro p G _ _ hp hG H _ hH
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : H.FiniteIndex := inferInstance
  obtain ⟨n, hn⟩ := hG.exists_card_eq
  have hd : H.index ∣ p ^ n := by
    rw [← hn]; exact Subgroup.index_dvd_card H
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 hd
  have key : ∀ g : G, ((MonoidHom.transfer (MonoidHom.id H) g : H) : G) = g ^ (p ^ k) := by
    intro g
    rw [MonoidHom.transfer_eq_pow (MonoidHom.id H) g (fun m g₀ hm => by
      have hc := Subgroup.mem_center_iff.1 (hH hm) g₀
      have e : g₀ * (g₀⁻¹ * g ^ m * g₀) * g₀⁻¹ = g^m := by group
      have e2 : g₀ * (g₀⁻¹ * g ^ m * g₀) * g₀⁻¹ = g₀⁻¹ * g ^ m * g₀ := by
        rw [hc]; group
      rw [← e2, e])]
    simp [hk]
  refine ⟨k, hk, key, ?_, ?_⟩
  · ext x; simp only [Set.mem_range, key]
  · intro hex
    ext g
    obtain ⟨c, hc⟩ := hex
    have : g ^ (p ^ k) = 1 := by
      rw [hc, pow_mul, Monoid.pow_exponent_eq_one, one_pow]
    have h3 := key g
    rw [this] at h3
    simpa using h3
