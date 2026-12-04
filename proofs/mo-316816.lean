import OMAStatements.S_mo_316816

open OMA.S_mo_316816
open Filter Asymptotics Polynomial

lemma OMA.mo316816_node_injective (T : ℕ) :
    Function.Injective (@node T) := by
  intro i j h
  have hh := congrArg (fun x : ℝ => x⁻¹) h
  simp only [node, inv_inv] at hh
  have hval : i.val + 1 = j.val + 1 := by exact_mod_cast hh
  exact Fin.ext (by omega)

lemma OMA.mo316816_eval (y : ℝ) (p : ℝ[X]) :
    Polynomial.evalRingHom y p = p.eval y := rfl

lemma OMA.mo316816_interpolation (T : ℕ) (p : ℝ[X])
    (hp : p.degree < (T + 1 : ℕ)) :
    (∑ i : Fin (T + 1), weight i * p.eval (node i)) = p.eval 0 := by
  classical
  have hi : Lagrange.interpolate Finset.univ node (fun i : Fin (T + 1) => p.eval (node i)) = p := by
    have hinj : Set.InjOn (@node T) (↑(Finset.univ : Finset (Fin (T + 1)))) :=
      (OMA.mo316816_node_injective T).injOn
    have hp' : p.degree < ((Finset.univ : Finset (Fin (T + 1))).card : ℕ) := by simpa using hp
    exact (Lagrange.eq_interpolate hinj hp').symm
  have h := congrArg (Polynomial.evalRingHom (0 : ℝ)) hi
  change (Polynomial.evalRingHom (0 : ℝ))
    (∑ i : Fin (T + 1), C (p.eval (node i)) * Lagrange.basis Finset.univ node i) = p.eval 0 at h
  rw [map_sum] at h
  simpa only [map_mul, OMA.mo316816_eval, Polynomial.eval_C, weight, mul_comm] using h

lemma OMA.mo316816_cancel (T : ℕ) (c : Fin (T + 1) → ℝ) (g : ℕ) :
    (∑ i : Fin (T + 1), weight i *
      (∑ t : Fin (T + 1), c t * (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val)) = c 0 := by
  classical
  let x : ℝ := (Real.log (g : ℝ))⁻¹
  let p : ℝ[X] := ∑ t : Fin (T + 1), C (c t * x ^ t.val) * X ^ t.val
  have hp : p.degree < (T + 1 : ℕ) := by
    have hd : p.natDegree ≤ T := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      apply Finset.sum_eq_zero
      intro t ht
      have htn : t.val ≠ n := by omega
      simp [Ne.symm htn]
    exact lt_of_le_of_lt (Polynomial.degree_le_natDegree) (by exact_mod_cast Nat.lt_succ_of_le hd)
  have he (y : ℝ) : p.eval y = ∑ t : Fin (T + 1), c t * x ^ t.val * y ^ t.val := by
    change (Polynomial.evalRingHom y) (∑ t : Fin (T + 1), C (c t * x ^ t.val) * X ^ t.val) = _
    rw [map_sum]
    simp only [map_mul, map_pow, OMA.mo316816_eval, Polynomial.eval_C, Polynomial.eval_X]
  have hi (i : Fin (T + 1)) :
      p.eval (node i) =
        ∑ t : Fin (T + 1), c t * (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val := by
    rw [he]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Nat.cast_pow, Real.log_pow, mul_inv, mul_pow]
    unfold node x
    ring
  have hzero : p.eval 0 = c 0 := by
    rw [he, Finset.sum_eq_single (0 : Fin (T + 1))]
    · simp
    · intro t ht hne
      have hv : t.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [zero_pow hv]
    · simp
  simpa only [hi, hzero] using OMA.mo316816_interpolation T p hp

lemma OMA.mo316816_remainder (f : ℕ → ℝ)
    (hf : f =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹)) (k : ℕ) :
    (fun g : ℕ => f (g ^ (k + 1))) =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp hf
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  refine isBigO_iff.mpr ⟨|C|, eventually_atTop.mpr ⟨max N 1, ?_⟩⟩
  intro g hg
  have hg1 : 1 ≤ g := le_trans (le_max_right _ _) hg
  have hgpow : g ≤ g ^ (k + 1) := by
    have hpow : 0 < g ^ k := pow_pos (by omega) _
    rw [pow_succ]
    nlinarith
  have hpowN : N ≤ g ^ (k + 1) := le_trans (le_trans (le_max_left _ _) hg) hgpow
  have hpos : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hle : (g : ℝ) ≤ ((g ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hgpow
  have hinv := inv_anti₀ hpos hle
  have h := hN _ hpowN
  simp only [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hpos)),
    abs_of_nonneg (inv_nonneg.mpr (le_trans (le_of_lt hpos) hle))] at h ⊢
  exact h.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
    (mul_le_mul_of_nonneg_left hinv (abs_nonneg C)))

theorem OMA.solution : type_of% @OMA.S_mo_316816.main := by
  classical
  intro T b c hb
  let f : ℕ → ℝ := fun g => b g - ∑ t : Fin (T + 1), c t * (Real.log (g : ℝ))⁻¹ ^ t.val
  have hi (i : Fin (T + 1)) :
      (fun g : ℕ => weight i * f (g ^ (i.val + 1))) =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹) := by
    exact (OMA.mo316816_remainder f hb i.val).const_mul_left _
  have hs : (fun g : ℕ => ∑ i : Fin (T + 1), weight i * f (g ^ (i.val + 1)))
      =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹) := by
    exact IsBigO.fun_sum fun i _ => hi i
  convert hs using 1
  ext g
  simp only [f, mul_sub, Finset.sum_sub_distrib, OMA.mo316816_cancel]
