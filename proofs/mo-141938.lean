import OMAStatements.S_mo_141938

open scoped BigOperators
open Polynomial OMA.S_mo_141938

theorem OMA.solution : type_of% @OMA.S_mo_141938.main := by
  intro K _ p hp _
  have transpose (i j : ℕ) : (delta K i).comp (hasseDeriv j) =
      ((i + j).choose j : K) • delta K (i + j) := by
    apply LinearMap.ext
    intro f
    simp only [delta, LinearMap.comp_apply, LinearMap.smul_apply, lcoeff_apply,
      hasseDeriv_coeff, smul_eq_mul]
  have atZero (i : ℕ) : (delta K 0).comp (hasseDeriv i) = delta K i := by
    simpa using transpose 0 i
  refine ⟨?_, transpose, ?_, atZero p, ?_⟩
  · intro N u
    simp only [atZero]
    constructor
    · intro hu
      refine ⟨fun i => u (X ^ i), LinearMap.ext fun f => ?_⟩
      -- The monomials of degree at most N represent the truncation modulo X^(N+1).
      let trunc : K[X] := ∑ i ∈ Finset.range (N + 1), f.coeff i • X ^ i
      have htrunc (i : ℕ) (hi : i < N + 1) : trunc.coeff i = f.coeff i := by
        simp [trunc, coeff_smul, coeff_X_pow, mul_ite, Finset.mem_range.mpr hi]
      have h := hu (f - trunc) (X_pow_dvd_iff.mpr fun i hi => by
        rw [coeff_sub, htrunc i hi, sub_self])
      rw [map_sub, sub_eq_zero] at h
      rw [h]
      simp only [trunc, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        delta, lcoeff_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · rintro ⟨a, rfl⟩ f hf
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, delta, lcoeff_apply]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [X_pow_dvd_iff.mp hf i (Finset.mem_range.mp hi), smul_zero]
  · apply LinearMap.ext
    intro f
    have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
    change (derivative f).coeff (p - 1) = 0
    rw [coeff_derivative, ← Nat.cast_add_one, hp_sub, CharP.cast_eq_zero K p, mul_zero]
  · intro h
    have hX := LinearMap.congr_fun h (X ^ p : K[X])
    simp only [delta, lcoeff_apply, coeff_X_pow_self, LinearMap.zero_apply, one_ne_zero] at hX
