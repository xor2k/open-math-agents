import OMAStatements.S_mo_298698
import Mathlib

open Polynomial OMA.S_mo_298698

namespace OMA_Helpers

lemma deriv_sparse (s : SparsePoly) : toPoly (derivSparse s) = (toPoly s).derivative := by
  induction s with
  | nil => simp [toPoly, derivSparse]
  | cons hd tl ih =>
    obtain ⟨c, d⟩ := hd
    have e1 : toPoly ((c, d) :: tl) = C c * X ^ d + toPoly tl := by simp [toPoly]
    have e2 : toPoly (derivSparse ((c, d) :: tl)) =
        (if d = 0 then C 0 * X ^ 0 else C (c * (d : Int)) * X ^ (d - 1)) + toPoly (derivSparse tl) := by
      simp only [toPoly, derivSparse, List.map_cons, List.sum_cons]
      split_ifs <;> simp
    rw [e2, e1, derivative_add, ih, derivative_C_mul_X_pow]
    by_cases h : d = 0
    · subst h; simp
    · simp [h]

lemma bez_aux (ps us : List (Polynomial Int)) (a n : Int) (hl : us.length = ps.length)
    (h : ∀ f ∈ ps, n ∣ f.eval a) : n ∣ ((List.zipWith (· * ·) us ps).sum).eval a := by
  induction ps generalizing us with
  | nil => cases us <;> simp_all
  | cons f fs ih =>
    cases us with
    | nil => simp at hl
    | cons u us =>
      simp only [List.zipWith_cons_cons, List.sum_cons, eval_add, eval_mul]
      apply dvd_add
      · exact Dvd.dvd.mul_left (h f (by simp)) _
      · have := ih us (by simpa using hl) (fun g hg => h g (by simp [hg]))
        exact this

lemma bez (ps : List (Polynomial Int)) (R : Nat) (hR : HasResultantBound ps R) (n a : Int)
    (h : IsSimultaneousRootMod ps n a) : n ∣ (R : Int) := by
  obtain ⟨_, us, hl, hs⟩ := hR
  have := bez_aux ps us a n hl h
  rw [hs] at this
  simpa using this

lemma schur (g : Polynomial Int) (hg : 1 ≤ g.natDegree) (N : Nat) :
    ∃ q : Nat, q.Prime ∧ N < q ∧ ∃ a : Int, (q : Int) ∣ g.eval a := by
  by_cases hc0 : g.eval 0 = 0
  · obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (N + 1)
    exact ⟨q, hq2, by omega, 0, by rw [hc0]; exact dvd_zero _⟩
  · obtain ⟨c, hcdef⟩ : ∃ c, c = g.eval 0 := ⟨_, rfl⟩
    have hc : c ≠ 0 := by rw [hcdef]; exact hc0
    obtain ⟨M, hMdef⟩ : ∃ M : Int, M = (N.factorial : Int) := ⟨_, rfl⟩
    have hM : M ≠ 0 := by rw [hMdef]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hP : g ^ 2 - C (c ^ 2) ≠ 0 := by
      intro h
      have h2 : g ^ 2 = C (c ^ 2) := sub_eq_zero.mp h
      have := congrArg natDegree h2
      rw [natDegree_pow, natDegree_C] at this
      omega
    have hfin : {x : Int | IsRoot (g ^ 2 - C (c ^ 2)) x}.Finite :=
      (g ^ 2 - C (c ^ 2)).finite_setOf_isRoot hP
    have hinf : (Set.range fun t : Int => c * M * t).Infinite :=
      Set.infinite_range_of_injective (fun x y h => mul_left_cancel₀ (mul_ne_zero hc hM) h)
    obtain ⟨x, ⟨t, ht⟩, hx⟩ : ∃ x ∈ Set.range (fun t : Int => c * M * t),
        x ∉ {x : Int | IsRoot (g ^ 2 - C (c ^ 2)) x} := by
      by_contra hcon
      push_neg at hcon
      exact hinf (hfin.subset hcon)
    have ht' : x = c * M * t := ht.symm
    have hx' : (g.eval x) ^ 2 - c ^ 2 ≠ 0 := by simpa [IsRoot] using hx
    obtain ⟨k, hk⟩ := sub_dvd_eval_sub x 0 g
    rw [← hcdef] at hk
    obtain ⟨m, hmdef⟩ : ∃ m : Int, m = 1 + M * t * k := ⟨_, rfl⟩
    have hv : g.eval x = c * m := by
      have : g.eval x = c + (x - 0) * k := by linarith
      rw [this, ht', hmdef]; ring
    have hm1 : m ≠ 1 := by intro h; apply hx'; rw [hv, h]; ring
    have hm2 : m ≠ -1 := by intro h; apply hx'; rw [hv, h]; ring
    have hna : m.natAbs ≠ 1 := by omega
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hna
    have hqm : (q : Int) ∣ m := Int.natCast_dvd.mpr hqd
    refine ⟨q, hq, ?_, x, ?_⟩
    · by_contra hlt
      push_neg at hlt
      have h1 : q ∣ N.factorial := Nat.dvd_factorial hq.pos hlt
      have h2 : (q : Int) ∣ M := by rw [hMdef]; exact_mod_cast h1
      have h3 : (q : Int) ∣ M * t * k := Dvd.dvd.mul_right (h2.mul_right t) k
      have h4 : (q : Int) ∣ 1 := by
        have e : (1 : Int) = m - M * t * k := by rw [hmdef]; ring
        rw [e]; exact dvd_sub hqm h3
      have h5 : q ∣ 1 := by exact_mod_cast h4
      exact hq.one_lt.ne' (Nat.dvd_one.mp h5)
    · rw [hv]; exact Dvd.dvd.mul_left hqm c

lemma hensel (g : Polynomial Int) (p : Nat) (a0 : Int) (h0 : (p : Int) ∣ g.eval a0)
    (hc : IsCoprime (g.derivative.eval a0) (p : Int)) :
    ∀ e : Nat, 1 ≤ e → ∃ a : Int, (p : Int) ∣ a - a0 ∧ (p : Int) ^ e ∣ g.eval a := by
  intro e he
  induction e, he using Nat.le_induction with
  | base => exact ⟨a0, by simp, by simpa using h0⟩
  | succ e he ih =>
    obtain ⟨a, ha, hg⟩ := ih
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    obtain ⟨s, hs⟩ := hg
    obtain ⟨u, v, huv⟩ := hc
    obtain ⟨j, hj⟩ : (p : Int) ∣ g.derivative.eval a - g.derivative.eval a0 :=
      dvd_trans ha (sub_dvd_eval_sub a a0 g.derivative)
    have hu : u * g.derivative.eval a = 1 - (v - u * j) * p := by
      have : g.derivative.eval a = g.derivative.eval a0 + p * j := by linarith
      rw [this]; linear_combination huv
    obtain ⟨k, hk⟩ := g.binomExpansion a (-(u * g.eval a))
    refine ⟨a - u * g.eval a, ?_, ?_⟩
    · have : (p : Int) ∣ g.eval a := by
        rw [hs]; exact Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _
      have e1 : a - u * g.eval a - a0 = (a - a0) - u * g.eval a := by ring
      rw [e1]; exact dvd_sub ha (Dvd.dvd.mul_left this u)
    · have e1 : a - u * g.eval a = a + -(u * g.eval a) := by ring
      rw [e1, hk]
      refine ⟨s * (v - u * j) + k * u ^ 2 * s ^ 2 * (p : Int) ^ e', ?_⟩
      rw [hs]
      linear_combination (-((p : Int) ^ (e' + 1) * s)) * hu

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_298698.main := by
  refine ⟨OMA_Helpers.deriv_sparse, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ps R hR
    refine ⟨fun n a h => OMA_Helpers.bez ps R hR n a h, ?_⟩
    rintro rfl n hn a h
    have h0 := OMA_Helpers.bez ps 1 hR n a h
    have h1 : n ∣ 1 := by exact_mod_cast h0
    have := Nat.dvd_one.mp h1
    omega
  · rintro ps ⟨g, hg, hd⟩ N
    obtain ⟨q, hq, hN, a, ha⟩ := OMA_Helpers.schur g hg N
    refine ⟨q, hq, hN, a, fun f hf => ?_⟩
    exact dvd_trans ha (Polynomial.eval_dvd (hd f hf))
  · intro ps R hR p hp
    refine ⟨R + 1, fun e he a h => ?_⟩
    have hd := OMA_Helpers.bez ps R hR _ a h
    have h1 : p ^ e ∣ R := by exact_mod_cast hd
    have h2 := Nat.le_of_dvd hR.1 h1
    have h3 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp e
    have h4 : e < 2 ^ e := Nat.lt_two_pow_self
    omega
  · intro ps g hg p hp a0 h0 hc e he
    obtain ⟨a, _, ha⟩ := OMA_Helpers.hensel g p a0 h0 hc e he
    exact ⟨a, fun f hf => dvd_trans ha (Polynomial.eval_dvd (hg f hf))⟩
  · refine ⟨⟨X ^ 2 + 1, ?_, ?_⟩, ?_, ?_⟩
    · have : natDegree (X ^ 2 + 1 : Polynomial Int) = 2 := by compute_degree!
      omega
    · intro f hf
      simp only [OMA.S_mo_298698.falseNegPolys, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact dvd_rfl
      · exact dvd_mul_right _ _
    · intro a h
      have h1 := h (X ^ 2 + 1) (by simp [OMA.S_mo_298698.falseNegPolys])
      simp at h1
      have h2 : (a ^ 2 + 1) % 3 = 0 := Int.emod_eq_zero_of_dvd h1
      rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with h | h | h <;>
        simp [pow_two, Int.add_emod, Int.mul_emod, h] at h2
    · intro a h
      have h1 := h (X ^ 2 + 1) (by simp [OMA.S_mo_298698.falseNegPolys])
      simp at h1
      have h2 : (a ^ 2 + 1) % 4 = 0 := Int.emod_eq_zero_of_dvd h1
      rcases (by omega : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3) with h | h | h | h <;>
        simp [pow_two, Int.add_emod, Int.mul_emod, h] at h2
  · refine ⟨⟨by norm_num, [C (-3), C 2], by simp [OMA.S_mo_298698.falsePosPolys], ?_⟩, ?_, ?_⟩
    · simp [OMA.S_mo_298698.falsePosPolys]
      have : (C (-3) * (2 * X) + C 2 * (3 * X + 1) : Polynomial Int) = C 2 := by
        simp only [map_neg, C_ofNat]; ring
      simpa using this
    · intro f hf
      simp only [OMA.S_mo_298698.falsePosPolys, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp
    · intro a h
      have h1 := h (2 * X) (by simp [OMA.S_mo_298698.falsePosPolys])
      have h2 := h (3 * X + 1) (by simp [OMA.S_mo_298698.falsePosPolys])
      simp at h1 h2
      omega
