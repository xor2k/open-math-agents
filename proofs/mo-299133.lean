import OMAStatements.S_mo_299133
import Mathlib

namespace OMA.S_mo_299133

open MvPolynomial

lemma comm_d : Function.Commute dq dp := by
  intro f
  have h : ⁅(pderiv 0 : Derivation ℂ Obs Obs), (pderiv 1 : Derivation ℂ Obs Obs)⁆ = 0 := by
    refine MvPolynomial.derivation_ext fun i => ?_
    fin_cases i <;> simp [Derivation.commutator_apply, pderiv_X]
  have := congrArg (fun D : Derivation ℂ Obs Obs => D f) h
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at this
  exact sub_eq_zero.mp this

lemma bidiff_swap (n : ℕ) (f g : Obs) : bidiff n g f = C ((-1) ^ n) * bidiff n f g := by
  unfold bidiff
  rw [← Finset.sum_range_reflect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have e1 : n + 1 - 1 - k = n - k := by omega
  have e2 : n - (n - k) = k := by omega
  rw [e1, e2, Nat.choose_symm hk', ← mul_assoc (C ((-1 : ℂ) ^ n)), ← C_mul]
  have e3 : ((-1 : ℂ)) ^ n * ((-1) ^ k * (n.choose k : ℂ)) = (-1) ^ (n - k) * (n.choose k : ℂ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'
    have : ((-1 : ℂ)) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    rw [Nat.add_sub_cancel_left, pow_add]
    linear_combination ((-1 : ℂ) ^ m * ((k + m).choose k : ℂ)) * this
  rw [e3]
  ring

lemma deg_pderiv (i : Fin 2) (f : Obs) (m : ℕ) (h : f.totalDegree ≤ m) :
    (pderiv i f).totalDegree ≤ m - 1 := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [pderiv_monomial]
  by_cases h0 : s i = 0
  · simp [h0]
  · refine (totalDegree_monomial_le _ _).trans ?_
    have h1 : (s.sum fun _ e => e) ≤ m := (le_totalDegree hs).trans h
    have h2 : (s - Finsupp.single i 1) + Finsupp.single i 1 = s := by
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj]
    have h3 := congrArg (fun t : Fin 2 →₀ ℕ => t.sum fun _ e => e) h2
    have hs' : ∀ t : Fin 2 →₀ ℕ, (t.sum fun _ e => e) = t 0 + t 1 := fun t => by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    change ((s - Finsupp.single i 1).sum fun _ e => e) ≤ m - 1
    rw [hs'] at h1 ⊢
    simp only [hs'] at h3
    simp only [Finsupp.add_apply] at h3
    have h4 : (Finsupp.single i 1 : Fin 2 →₀ ℕ) 0 + (Finsupp.single i 1 : Fin 2 →₀ ℕ) 1 = 1 := by
      fin_cases i <;> simp
    omega

lemma pderiv_zero_of (i : Fin 2) (f : Obs) (h : f.totalDegree = 0) : pderiv i f = 0 := by
  rw [totalDegree_eq_zero_iff_eq_C.mp h]; simp

lemma iter (i : Fin 2) (n : ℕ) : ∀ (f : Obs) (m : ℕ), f.totalDegree ≤ m →
    ((pderiv i)^[n] f).totalDegree ≤ m - n ∧ (m < n → (pderiv i)^[n] f = 0) := by
  induction n with
  | zero => intro f m h; simpa using h
  | succ n ih =>
    intro f m h
    rw [Function.iterate_succ_apply]
    by_cases hm : m = 0
    · rw [pderiv_zero_of i f (by omega)]
      have : (pderiv i)^[n] (0 : Obs) = 0 := by
        clear ih
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply, map_zero, ih]
      simp [this]
    · obtain ⟨a, b⟩ := ih _ (m - 1) (deg_pderiv i f m h)
      exact ⟨by omega, fun h' => b (by omega)⟩

lemma iter_dq (n : ℕ) (f : Obs) (m : ℕ) (h : f.totalDegree ≤ m) :
    (dq^[n] f).totalDegree ≤ m - n ∧ (m < n → dq^[n] f = 0) := by
  have hq : dq = ⇑(pderiv 0 : Derivation ℂ Obs Obs) := rfl
  rw [hq]
  exact iter 0 n f m h

lemma iter_dp (n : ℕ) (f : Obs) (m : ℕ) (h : f.totalDegree ≤ m) :
    (dp^[n] f).totalDegree ≤ m - n ∧ (m < n → dp^[n] f = 0) := by
  have hp : dp = ⇑(pderiv 1 : Derivation ℂ Obs Obs) := rfl
  rw [hp]
  exact iter 1 n f m h

lemma bidiff_zero (n : ℕ) (f g : Obs) (h : f.totalDegree < n) : bidiff n f g = 0 := by
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h0 : dq^[n - k] (dp^[k] f) = 0 := by
    obtain ⟨a, b⟩ := iter_dp k f _ le_rfl
    by_cases hc : k = n
    · subst hc
      rw [Nat.sub_self, Function.iterate_zero_apply]
      exact b h
    · exact (iter_dq (n - k) (dp^[k] f) _ a).2 (by omega)
  rw [h0]; simp

lemma bidiff_one (f g : Obs) : bidiff 1 f g = poisson f g := by
  simp [bidiff, poisson, Finset.sum_range_succ, sub_eq_add_neg]

/-- The coefficient of the n-th bidifferential operator in the commutator. -/
noncomputable def cf (ħ : ℂ) (n : ℕ) : ℂ :=
  (Complex.I * ħ / 2) ^ n / (n.factorial : ℂ) * (1 - (-1) ^ n)

lemma moyal_eq (ħ : ℂ) (f g : Obs) :
    moyal ħ f g = ∑ n ∈ Finset.range (f.totalDegree + g.totalDegree + 2),
      C (cf ħ n) * bidiff n f g := by
  rw [moyal, star, star, add_comm g.totalDegree, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [bidiff_swap n f g, cf, C_mul, C_sub, C_1]
  ring

lemma split_sum (N : ℕ) (F : ℕ → Obs) (h0 : F 0 = 0) (h2 : F 2 = 0) :
    ∑ n ∈ Finset.range (N + 2), F n = F 1 + ∑ j ∈ Finset.range (N - 1), F (j + 3) := by
  rcases N with _ | N
  · simp [Finset.sum_range_succ, h0]
  · rw [show N + 1 + 2 = N + 3 from rfl, Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_range_succ']
    simp only [Nat.zero_add, Nat.add_sub_cancel, h0, h2, add_zero]
    rw [add_comm]

lemma moyal_split (ħ : ℂ) (f g : Obs) :
    moyal ħ f g = C (Complex.I * ħ) * poisson f g +
      ∑ j ∈ Finset.range (f.totalDegree + g.totalDegree - 1),
        C (cf ħ (j + 3)) * bidiff (j + 3) f g := by
  rw [moyal_eq, split_sum _ (fun n => C (cf ħ n) * bidiff n f g) (by simp [cf]) (by simp [cf]),
    bidiff_one]
  congr 3
  simp [cf]; ring

lemma cube_poisson_ne (ħ : ℂ) (h : ħ ≠ 0) : (C (3 / 2 * Complex.I * ħ ^ 3) : Obs) ≠ 0 := by
  rw [Ne, C_eq_zero]
  simp [h, Complex.I_ne_zero]

lemma t1 : dp (q ^ 3) = 0 := by simp [dp, q, pderiv_X]

lemma t2 : dq^[3] (q ^ 3) = C 6 := by
  have e1 : dq (q ^ 3) = C 3 * q ^ 2 := by simp [dq, q, map_ofNat]
  have e2 : dq (C 3 * q ^ 2) = C 6 * q := by
    simp only [dq, q, pderiv_C_mul, pderiv_pow, pderiv_X_self]
    simp only [map_ofNat]; push_cast; ring
  have e3 : dq (C 6 * q) = C 6 := by simp [dq, q]
  rw [Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2,
    Function.iterate_succ_apply, e3, Function.iterate_zero_apply]

lemma t3 : dp^[3] (p ^ 3) = C 6 := by
  have e1 : dp (p ^ 3) = C 3 * p ^ 2 := by simp [dp, p, map_ofNat]
  have e2 : dp (C 3 * p ^ 2) = C 6 * p := by
    simp only [dp, p, pderiv_C_mul, pderiv_pow, pderiv_X_self]
    simp only [map_ofNat]; push_cast; ring
  have e3 : dp (C 6 * p) = C 6 := by simp [dp, p]
  rw [Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2,
    Function.iterate_succ_apply, e3, Function.iterate_zero_apply]

lemma dq_zero (k : ℕ) : dq^[k] (0 : Obs) = 0 := by
  have h : dq (0 : Obs) = 0 := map_zero (pderiv (R := ℂ) (0 : Fin 2))
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, h, ih]

lemma dp_zero (k : ℕ) : dp^[k] (0 : Obs) = 0 := by
  have h : dp (0 : Obs) = 0 := map_zero (pderiv (R := ℂ) (1 : Fin 2))
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, h, ih]

lemma b3 : bidiff 3 (q ^ 3) (p ^ 3) = C 36 := by
  rw [bidiff, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
  · rw [Nat.sub_zero, Function.iterate_zero_apply, Function.iterate_zero_apply, t2, t3, ← C_mul,
      ← C_mul]
    congr 1
    norm_num
  · intro k _
    rw [Function.iterate_succ_apply dp k (q ^ 3), t1, dp_zero, dq_zero, zero_mul, mul_zero]

lemma cube (ħ : ℂ) : moyal ħ (q ^ 3) (p ^ 3) =
    C (Complex.I * ħ) * poisson (q ^ 3) (p ^ 3) - C (3 / 2 * Complex.I * ħ ^ 3) := by
  have d1 : (q ^ 3).totalDegree = 3 := by simp [q, totalDegree_X_pow]
  have d2 : (p ^ 3).totalDegree = 3 := by simp [p, totalDegree_X_pow]
  rw [moyal_split, d1, d2, show 3 + 3 - 1 = 4 + 1 from rfl, Finset.sum_range_succ',
    Finset.sum_eq_zero, zero_add, zero_add, b3, ← C_mul, sub_eq_add_neg, ← C_neg]
  · congr 2
    simp only [cf, Nat.factorial]
    push_cast
    have : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    rw [div_pow, mul_pow, this]
    ring
  · intro k _
    rw [bidiff_zero _ _ _ (by omega), mul_zero]

end OMA.S_mo_299133

open MvPolynomial OMA.S_mo_299133 in
theorem OMA.solution : type_of% @OMA.S_mo_299133.main := by
  refine ⟨fun f g => ⟨f.totalDegree + g.totalDegree - 1, fun j => C ((Complex.I / 2) ^ (j + 3) / ((j + 3).factorial : ℂ) *
    (1 - (-1) ^ (j + 3))) * bidiff (j + 3) f g, fun ħ => ?_⟩, ?_, cube, ?_⟩
  · rw [moyal_split, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
    congr 2
    rw [cf, mul_div_right_comm, mul_pow, pow_add ħ]
    ring
  · intro ħ f g h
    rw [moyal_split, Finset.sum_eq_zero, add_zero]
    intro j _
    rw [bidiff_zero _ _ _ (by omega), mul_zero]
  · intro ħ h e
    rw [cube, sub_eq_self] at e
    exact cube_poisson_ne ħ h e
