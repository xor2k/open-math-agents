import OMAStatements.S_mo_195960
import Mathlib

open Polynomial in
theorem OMA_Helpers.key {R : Type} [CommRing R] [Nontrivial R] (k : ℕ)
    (a b : Polynomial (Polynomial R)) (t : Polynomial R)
    (ha : a.eval t = 0) (hb : b.eval t = X ^ k ∨ b.eval t = - X ^ k) :
    ¬ IsUnit (algebraMap (Polynomial (Polynomial R)) (Localization.Away b) a) := by
  intro h
  rw [IsLocalization.algebraMap_isUnit_iff (Submonoid.powers b)] at h
  obtain ⟨m, ⟨n, rfl⟩, c, hc⟩ := h
  have h2 := congrArg (Polynomial.eval t) hc
  simp only [eval_pow, eval_mul, ha, zero_mul] at h2
  have h3 : ((X : Polynomial R) ^ k) ^ n = 0 := by
    rcases hb with hb | hb
    · rwa [hb] at h2
    · rw [hb, neg_pow] at h2
      have := congrArg (fun z => (-1 : Polynomial R) ^ n * z) h2
      simpa [← mul_assoc, ← mul_pow] using this
  exact ((monic_X_pow (R := R) k).pow n).ne_zero h3

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_195960.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ k hk y y'
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact OMA_Helpers.key k y y' 0 (by simp [y]) (Or.inl (by simp [y']))
    · exact OMA_Helpers.key k y' y (-X ^ k) (by simp [y']) (Or.inr (by simp [y]))
    · refine ⟨(algEquivAevalXAddC (X ^ k : Polynomial R)).toRingEquiv, ?_, ?_⟩
      · simp [y, y']
      · intro c
        exact (algEquivAevalXAddC (X ^ k : Polynomial R)).commutes c
    · simp [y, y', hk.ne']
  · intro A _ v f
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  · intro p hp
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have : (q + 1) ^ 2 - 1 = q ^ 2 + 2 * q := by
      have : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
      omega
    rw [this, Nat.add_sub_cancel]
    ring
