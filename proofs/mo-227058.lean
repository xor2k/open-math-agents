import OMAStatements.S_mo_227058
import Mathlib

namespace OMA_Helpers

theorem hom_zero (a : ℤ) (ha : a.natAbs ≠ 1) (u : Localization.Away a →ₗ[ℤ] ℤ) : u = 0 := by
  ext x
  by_contra hx
  obtain ⟨n, hn⟩ := Int.finiteMultiplicity_iff.mpr ⟨ha, hx⟩
  apply hn
  have h1 : (a : Localization.Away a) * IsLocalization.Away.invSelf a = 1 := by
    rw [← eq_intCast (algebraMap ℤ (Localization.Away a)) a]
    exact IsLocalization.Away.mul_invSelf a
  have h2 : ((a ^ (n + 1) : ℤ) : Localization.Away a) *
      ((IsLocalization.Away.invSelf a) ^ (n + 1) * x) = x := by
    rw [Int.cast_pow, ← mul_assoc, ← mul_pow, h1, one_pow, one_mul]
  refine ⟨u ((IsLocalization.Away.invSelf a) ^ (n + 1) * x), ?_⟩
  have h3 := map_zsmul u.toAddMonoidHom (a ^ (n + 1))
    ((IsLocalization.Away.invSelf a) ^ (n + 1) * x)
  rw [zsmul_eq_mul, h2, smul_eq_mul] at h3
  exact h3

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_227058.main := by
  have h2 := OMA_Helpers.hom_zero 2 (by decide)
  have h3 := OMA_Helpers.hom_zero 3 (by decide)
  refine ⟨?_, h2, h3, ?_⟩
  · rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]
    exact ⟨-1, 1, by norm_num⟩
  · intro h
    obtain ⟨p, hp⟩ := h 1
    simp [h2 p.1, h3 p.2] at hp
