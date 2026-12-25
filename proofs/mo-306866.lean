import OMAStatements.S_mo_306866
import Mathlib

namespace OMA_H_S

open Polynomial OMA.S_mo_306866

lemma newton (c : ℂ) (n : ℕ) : (newtonStep c)^[n] (0, 0) =
    ((quadMap c)^[n] 0, aeval c (derivative (mandelbrotPoly n))) := by
  induction n with
  | zero => simp [mandelbrotPoly]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have h : (quadMap c)^[n] 0 = aeval c (mandelbrotPoly n) := by
      clear ih
      induction n with
      | zero => simp [mandelbrotPoly]
      | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [mandelbrotPoly, quadMap]
    simp only [newtonStep]
    rw [h]
    refine Prod.ext rfl ?_
    simp [mandelbrotPoly, derivative_pow, map_ofNat]

lemma pert (C δ : ℂ) (n : ℕ) : (perturbStep C δ)^[n] (0, 0) =
    ((quadMap C)^[n] 0, (quadMap (C + δ))^[n] 0 - (quadMap C)^[n] 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [perturbStep, quadMap]
    refine Prod.ext rfl ?_
    ring

lemma deg (n : ℕ) : (mandelbrotPoly (n+1)).Monic ∧ (mandelbrotPoly (n+1)).natDegree = 2^n := by
  induction n with
  | zero =>
    have : mandelbrotPoly 1 = X := by simp [mandelbrotPoly]
    rw [this]; simp [monic_X]
  | succ n ih =>
    obtain ⟨hm, hd⟩ := ih
    have h2 : (mandelbrotPoly (n+1)^2).natDegree = 2^(n+1) := by
      rw [hm.natDegree_pow, hd, pow_succ]; ring
    have hlt : (X : ℤ[X]).degree < (mandelbrotPoly (n+1)^2).degree := by
      apply degree_lt_degree
      rw [natDegree_X, h2]
      exact Nat.one_lt_two_pow (by omega)
    have e : mandelbrotPoly (n+1+1) = mandelbrotPoly (n+1)^2 + X := rfl
    rw [e]
    refine ⟨(hm.pow 2).add_of_left hlt, ?_⟩
    rw [natDegree_add_eq_left_of_degree_lt hlt, h2]

lemma bound (c : ℂ) (n : ℕ) (hn : 1 ≤ n) (h : aeval c (mandelbrotPoly n) = 0) : ‖c‖ ≤ 2 := by
  by_contra hc
  push Not at hc
  have key : ∀ m, 1 ≤ m → ‖c‖ ≤ ‖aeval c (mandelbrotPoly m)‖ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp [mandelbrotPoly]
    | succ m _ ih =>
      have e : aeval c (mandelbrotPoly (m+1)) = (aeval c (mandelbrotPoly m))^2 + c := by
        simp [mandelbrotPoly]
      rw [e]
      have := norm_sub_le ((aeval c (mandelbrotPoly m))^2 + c) c
      rw [add_sub_cancel_right, norm_pow] at this
      nlinarith [norm_nonneg c]
  have := key n hn
  rw [h, norm_zero] at this
  linarith

lemma simple (c : ℂ) (n : ℕ) (hn : 1 ≤ n) (h : aeval c (mandelbrotPoly n) = 0) :
    aeval c (derivative (mandelbrotPoly n)) ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  intro hd
  have hint : IsIntegral ℤ c := ⟨_, (deg m).1, h⟩
  have hi : IsIntegral ℤ (aeval c (mandelbrotPoly m)) := by
    have : ∀ p : ℤ[X], IsIntegral ℤ (aeval c p) := fun p => by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact hp.add hq
      | monomial k a =>
        rw [aeval_monomial]; exact isIntegral_algebraMap.mul (hint.pow k)
    exact this _
  have hd' : IsIntegral ℤ (aeval c (derivative (mandelbrotPoly m))) := by
    have : ∀ p : ℤ[X], IsIntegral ℤ (aeval c p) := fun p => by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact hp.add hq
      | monomial k a =>
        rw [aeval_monomial]; exact isIntegral_algebraMap.mul (hint.pow k)
    exact this _
  have e : aeval c (derivative (mandelbrotPoly (m+1))) =
      2 * (aeval c (mandelbrotPoly m) * aeval c (derivative (mandelbrotPoly m))) + 1 := by
    simp [mandelbrotPoly, derivative_pow, map_ofNat, mul_assoc]
  rw [e] at hd
  set w := aeval c (mandelbrotPoly m) * aeval c (derivative (mandelbrotPoly m)) with hw
  have hwi : IsIntegral ℤ w := hi.mul hd'
  have hw2 : w = algebraMap ℚ ℂ (-1/2) := by
    have : w = -1/2 := by linear_combination hd/2
    rw [this]; simp
  rw [hw2] at hwi
  have hq : IsIntegral ℤ (-1/2 : ℚ) :=
    (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp hwi
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  have : (2 * k : ℚ) = -1 := by
    have hk' : (k:ℚ) = -1/2 := by simpa using hk
    rw [hk']; norm_num
  have : 2 * k = -1 := by exact_mod_cast this
  omega

end OMA_H_S

open Polynomial OMA.S_mo_306866 in
theorem OMA.solution : type_of% @OMA.S_mo_306866.main := by
  refine ⟨fun n c => OMA_H_S.newton c n, fun n C δ => by rw [OMA_H_S.pert], fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  have hm := OMA_H_S.deg m
  simp only [Nat.add_sub_cancel]
  refine ⟨hm.1, hm.2, fun c hc => ⟨OMA_H_S.simple c _ hn hc, OMA_H_S.bound c _ hn hc⟩, ?_⟩
  set P := (mandelbrotPoly (m+1)).map (Int.castRingHom ℂ) with hP
  have hPm : P.Monic := hm.1.map _
  have hsep : P.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro c
    rw [count_roots]
    by_contra h
    push Not at h
    have := (one_lt_rootMultiplicity_iff_isRoot hPm.ne_zero).mp h
    have ev : ∀ q : ℤ[X], (q.map (Int.castRingHom ℂ)).eval c = aeval c q := fun q => by
      rw [eval_map, aeval_def, algebraMap_int_eq]
    obtain ⟨h1, h2⟩ := this
    rw [IsRoot, hP, ev] at h1
    rw [IsRoot, hP, derivative_map, ev] at h2
    exact OMA_H_S.simple c _ hn h1 h2
  rw [Multiset.toFinset_card_of_nodup hsep, IsAlgClosed.card_roots_eq_natDegree, hP,
    hm.1.natDegree_map, hm.2]
