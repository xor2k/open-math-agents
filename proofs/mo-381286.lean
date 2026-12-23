import OMAStatements.S_mo_381286
open Polynomial OMA.S_mo_381286
namespace OMA_Helpers

lemma potential_deriv (n : ℕ) : derivative (potential n) = X ^ n := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [potential, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_one, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]

lemma split_diff (n : ℕ) (D : ℂ[X] →ₗ[ℂ] ℂ[X])
    (h : ∀ f : ℂ[X], f ≠ 0 → (D f - X ^ n * f).degree < f.degree) :
    LinearMap.ker D = ⊥ ∧ IsCompl (LinearMap.range D) (degreeLT ℂ n) := by
  have high (f : ℂ[X]) (hf : f ≠ 0) : (n : WithBot ℕ) ≤ (D f).degree := by
    have hn : (X : ℂ[X]) ^ n * f ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hf
    have lt := (h f hf).trans_le (degree_le_of_dvd (dvd_mul_left f (X ^ n)) hn)
    have eq := degree_add_eq_right_of_degree_lt lt
    rw [sub_add_cancel] at eq
    rw [eq, ← degree_X_pow (R := ℂ) (n := n)]
    exact degree_le_of_dvd (dvd_mul_right _ _) hn
  have low (f : ℂ[X]) (hf : D f ∈ degreeLT ℂ n) : f = 0 := by
    by_contra hn
    exact (high f hn).not_gt (mem_degreeLT.mp hf)
  refine ⟨?_, Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
  · apply eq_bot_iff.mpr
    intro f hf
    change f = 0
    apply low
    rw [LinearMap.mem_ker.mp hf]
    exact zero_mem _
  · rintro _ ⟨f, rfl⟩ hf
    rw [low f hf, map_zero]
  · apply eq_top_iff.mpr
    intro p hp
    clear hp
    induction p using (InvImage.wf (fun f : ℂ[X] => f.degree) wellFounded_lt).induction with
    | h p ih =>
      let q := p /ₘ (X ^ n)
      have hr : p %ₘ (X ^ n) ∈ degreeLT ℂ n := by
        apply mem_degreeLT.mpr
        simpa using degree_modByMonic_lt p (monic_X_pow n)
      have he : D q - X ^ n * q ∈ LinearMap.range D ⊔ degreeLT ℂ n := by
        by_cases hq : q = 0
        · simp [hq]
        exact ih _ ((h q hq).trans_le (degree_divByMonic_le _ _))
      have hd : D q ∈ LinearMap.range D ⊔ degreeLT ℂ n :=
        Submodule.mem_sup_left ⟨q, rfl⟩
      have hm := sub_mem hd he
      rw [sub_sub_cancel] at hm
      have hs := add_mem (Submodule.mem_sup_right hr) hm
      unfold q at hs
      rwa [modByMonic_add_div] at hs

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_381286.main := by
  intro n
  obtain ⟨ht, ct⟩ := split_diff n (twistedDiff n) fun f hf => by
    change (derivative f + derivative (potential n) * f - X ^ n * f).degree < _
    rw [potential_deriv, add_sub_cancel_right]
    exact degree_derivative_lt hf
  obtain ⟨hm, cm⟩ := split_diff n (mulDiff n) fun f hf => by
    change (derivative (potential n) * f - X ^ n * f).degree < _
    rw [potential_deriv, sub_self, degree_zero]
    exact bot_lt_iff_ne_bot.mpr (by simpa using hf)
  let e := Submodule.quotientEquivOfIsCompl _ _ ct
  let g := Submodule.quotientEquivOfIsCompl _ _ cm
  refine ⟨ht, ?_, hm, ⟨e.trans g.symm⟩⟩
  rw [(e.trans (degreeLTEquiv ℂ n)).finrank_eq]
  simp
