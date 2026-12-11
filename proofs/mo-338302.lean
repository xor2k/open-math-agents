import OMAStatements.S_mo_338302

namespace OMA.Mo338302

open OMA.S_mo_338302

private theorem modular_const_mul {p : ℕ} {f : UpperHalfPlane → ℂ}
    (hf : Modular p f) (c : ℂ) : Modular p (fun z => c * f z) := by
  refine ⟨?_, ?_⟩
  · intro γ hγ z
    exact congrArg (fun t => c * t) (hf.1 γ hγ z)
  · intro γ
    obtain ⟨w, hw, F, hF, Y, hY⟩ := hf.2 γ
    refine ⟨w, hw, fun t => c * F t, ?_, Y, ?_⟩
    · simpa only [Pi.mul_def] using (MeromorphicAt.const c (0 : ℂ)).mul hF
    · intro z hz
      exact congrArg (fun t => c * t) (hY z hz)

end OMA.Mo338302

open OMA.S_mo_338302 in
theorem OMA.solution : type_of% @OMA.S_mo_338302.main := by
  classical
  intro p _ _ L hL _ a ha hmin k hk A hA f hf hmod hpow
  let g := quotient L (a / (k : ℚ))
  have hg : Continuous g := Complex.continuous_exp.comp (continuous_const.mul hL)
  have hg_ne (z : UpperHalfPlane) : g z ≠ 0 := Complex.exp_ne_zero _
  have hg_pow (z : UpperHalfPlane) : g z ^ k = quotient L a z := by
    change Complex.exp (((a / (k : ℚ) : ℚ) : ℂ) * L z) ^ k = _
    rw [← Complex.exp_nat_mul]
    unfold quotient
    congr 1
    push_cast
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  let R : Finset ℂ := (Polynomial.nthRoots k A).toFinset
  have hmaps : Set.MapsTo (fun z => f z / g z) Set.univ (↑R : Set ℂ) := by
    intro z _
    change f z / g z ∈ R
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_nthRoots hk).mpr
    rw [div_pow, hpow z, ← hg_pow z, mul_div_cancel_right₀ _ (pow_ne_zero _ (hg_ne z))]
  have hconn : IsPreconnected (Set.univ : Set UpperHalfPlane) := isPreconnected_univ
  have hR : (↑R : Set ℂ).Nonempty := ⟨_, hmaps (Set.mem_univ UpperHalfPlane.I)⟩
  obtain ⟨c, _, hc⟩ := hconn.eqOn_const_of_mapsTo
    R.finite_toSet.isDiscrete (hf.div hg hg_ne).continuousOn hmaps hR
  have hc' (z : UpperHalfPlane) : f z = c * g z :=
    (div_eq_iff (hg_ne z)).mp (hc (Set.mem_univ z))
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hz := hpow UpperHalfPlane.I
    rw [hc' UpperHalfPlane.I, hc0, zero_mul, zero_pow hk.ne'] at hz
    exact (mul_ne_zero hA (Complex.exp_ne_zero _)) hz.symm
  have hg_mod : Modular p g := by
    have heq : g = fun z => c⁻¹ * f z := by
      funext z
      rw [hc' z, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    rw [heq]
    exact OMA.Mo338302.modular_const_mul hmod _
  have hkQ : (0 : ℚ) < k := by exact_mod_cast hk
  have hle := hmin (a / (k : ℚ)) (div_pos ha hkQ) hg_mod
  by_contra hne
  have hkQ' : (1 : ℚ) < k := by exact_mod_cast (show 1 < k by omega)
  exact (not_lt_of_ge hle) (div_lt_self ha hkQ')
