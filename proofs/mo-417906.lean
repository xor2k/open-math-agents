import OMAStatements.S_mo_417906
import Mathlib

namespace OMA_Helpers
open Polynomial

noncomputable def F (a b : ℚ) (p q : ℚ[X]) : ℚ[X] :=
  p^3 + (C a * p^1 * q^2 + C b * p^0 * q^3)

noncomputable def stp (a b : ℚ) (pq : ℚ[X] × ℚ[X]) : ℚ[X] × ℚ[X] :=
  (pq.1^4 + (C (-2*a) * pq.1^2 * pq.2^2 + C (-8*b) * pq.1^1 * pq.2^3 + C (a^2) * pq.1^0 * pq.2^4),
   C 4 * pq.2 * F a b pq.1 pq.2)

noncomputable def pqs (a b : ℚ) : ℕ → ℚ[X] × ℚ[X]
  | 0 => (X, 1)
  | n+1 => stp a b (pqs a b n)

theorem mon (c : ℚ) (p q : ℚ[X]) (i j : ℕ) :
    natDegree (C c * p^i * q^j) ≤ i * natDegree p + j * natDegree q :=
  (natDegree_mul_le).trans (add_le_add ((natDegree_C_mul_le _ _).trans natDegree_pow_le)
    natDegree_pow_le)

theorem lead (s r : ℚ[X]) (h : natDegree r < natDegree s) :
    natDegree (s + r) = natDegree s ∧ leadingCoeff (s + r) = leadingCoeff s :=
  ⟨natDegree_add_eq_left_of_natDegree_lt h, leadingCoeff_add_of_degree_lt' (degree_lt_degree h)⟩

theorem Fdeg (a b : ℚ) (p q : ℚ[X]) (hd : natDegree p = natDegree q + 1) :
    natDegree (F a b p q) = 3 * natDegree q + 3 ∧ leadingCoeff (F a b p q) = leadingCoeff p ^ 3 := by
  have h3 : natDegree (p^3) = 3 * natDegree p := natDegree_pow p 3
  have hr : natDegree (C a * p^1 * q^2 + C b * p^0 * q^3) ≤ 3 * natDegree q + 2 :=
    (natDegree_add_le _ _).trans (max_le (by have := mon a p q 1 2; omega)
      (by have := mon b p q 0 3; omega))
  obtain ⟨h1, h2⟩ := lead (p^3) (C a * p^1 * q^2 + C b * p^0 * q^3) (by omega)
  unfold F
  exact ⟨by rw [h1]; omega, by rw [h2, leadingCoeff_pow]⟩

theorem inv (a b : ℚ) (n : ℕ) : (pqs a b n).2 ≠ 0 ∧
    natDegree (pqs a b n).1 = natDegree (pqs a b n).2 + 1 ∧
    leadingCoeff (pqs a b n).2 = 4^n * leadingCoeff (pqs a b n).1 := by
  induction n with
  | zero => simp [pqs]
  | succ n ih =>
    obtain ⟨hq, hd, hl⟩ := ih
    set p := (pqs a b n).1
    set q := (pqs a b n).2
    obtain ⟨hF1, hF2⟩ := Fdeg a b p q hd
    have hF0 : F a b p q ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hF1; omega
    have h4 : natDegree (p^4) = 4 * natDegree p := natDegree_pow p 4
    have hr : natDegree (C (-2*a) * p^2 * q^2 + C (-8*b) * p^1 * q^3 + C (a^2) * p^0 * q^4)
        ≤ 4 * natDegree q + 2 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
        (by have := mon (-2*a) p q 2 2; omega) (by have := mon (-8*b) p q 1 3; omega)))
        (by have := mon (a^2) p q 0 4; omega))
    obtain ⟨h1, h2⟩ := lead (p^4)
      (C (-2*a) * p^2 * q^2 + C (-8*b) * p^1 * q^3 + C (a^2) * p^0 * q^4) (by omega)
    have hC : C (4:ℚ) * q ≠ 0 := mul_ne_zero (by simp) hq
    have hq' : C (4:ℚ) * q * F a b p q ≠ 0 := mul_ne_zero hC hF0
    have e : pqs a b (n+1) = stp a b (p, q) := rfl
    rw [e]
    simp only [stp]
    refine ⟨hq', ?_, ?_⟩
    · rw [h1, natDegree_mul hC hF0, natDegree_C_mul (by norm_num), hF1]
      omega
    · rw [h2, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, hl, hF2, leadingCoeff_pow,
        pow_succ]
      ring

theorem cubK {K : Type*} [Field K] (α β A B : K) (hB : B ≠ 0) :
    (A/B)^3 + α*(A/B) + β = (A^3 + α*A*B^2 + β*B^3) / B^3 := by
  field_simp

theorem stepK {K : Type*} [Field K] [CharZero K] (α β A B G T y : K) (hB : B ≠ 0)
    (hG : G ≠ 0) (hGd : G = A^3 + α*A*B^2 + β*B^3) (hy : T * y^2 = (A/B)^3 + α*(A/B) + β) :
    T * (y * (A^6 + 5*α*A^4*B^2 + 20*β*A^3*B^3 - 5*α^2*A^2*B^4 - 4*α*β*A*B^5
      - (8*β^2+α^3)*B^6) / (8*G^2))^2
    = ((A^4 - 2*α*A^2*B^2 - 8*β*A*B^3 + α^2*B^4)/(4*B*G))^3
      + α*((A^4 - 2*α*A^2*B^2 - 8*β*A*B^3 + α^2*B^4)/(4*B*G)) + β := by
  have k : (A^4 - 2*α*A^2*B^2 - 8*β*A*B^3 + α^2*B^4)^3
      + α*(A^4 - 2*α*A^2*B^2 - 8*β*A*B^3 + α^2*B^4)*(4*B*G)^2 + β*(4*B*G)^3
      = (A^6 + 5*α*A^4*B^2 + 20*β*A^3*B^3 - 5*α^2*A^2*B^4 - 4*α*β*A*B^5
      - (8*β^2+α^3)*B^6)^2 := by subst hGd; ring
  have hy' : T * y^2 = G / B^3 := by rw [hy, cubK _ _ _ _ hB, hGd]
  have e : T * (y * (A^6 + 5*α*A^4*B^2 + 20*β*A^3*B^3 - 5*α^2*A^2*B^4 - 4*α*β*A*B^5
      - (8*β^2+α^3)*B^6) / (8*G^2))^2 = (T * y^2) *
      ((A^6 + 5*α*A^4*B^2 + 20*β*A^3*B^3 - 5*α^2*A^2*B^4 - 4*α*β*A*B^5
      - (8*β^2+α^3)*B^6)^2 / (8*G^2)^2) := by ring
  have h4 : 4*B*G ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hB) hG
  have h8 : B^3 * (8*G^2)^2 ≠ 0 := by simp [hB, hG]
  rw [e, hy', cubK _ _ _ _ h4, div_mul_div_comm, div_eq_div_iff h8 (pow_ne_zero _ h4), ← k]
  ring

end OMA_Helpers

open Polynomial OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_417906.main := by
  intro a b
  have hinj : Function.Injective (algebraMap ℚ[X] (RatFunc ℚ)) := IsFractionRing.injective _ _
  set alg := algebraMap ℚ[X] (RatFunc ℚ)
  let x : ℕ → RatFunc ℚ := fun n => alg (pqs a b n).1 / alg (pqs a b n).2
  have hB : ∀ n, alg (pqs a b n).2 ≠ 0 := fun n =>
    (map_ne_zero_iff _ hinj).mpr (inv a b n).1
  have hF : ∀ n, F a b (pqs a b n).1 (pqs a b n).2 ≠ 0 := fun n => by
    intro h
    have := (Fdeg a b _ _ (inv a b n).2.1).1
    rw [h, natDegree_zero] at this; omega
  have hG : ∀ n, alg (pqs a b n).1 ^ 3 + RatFunc.C a * alg (pqs a b n).1 * alg (pqs a b n).2 ^ 2
      + RatFunc.C b * alg (pqs a b n).2 ^ 3 ≠ 0 := fun n => by
    have := (map_ne_zero_iff _ hinj).mpr (hF n)
    simp only [F, map_add, map_mul, map_pow, RatFunc.algebraMap_C, pow_one, pow_zero,
      mul_one, alg] at this ⊢
    convert this using 1
    ring
  have hc : ∀ n, S_mo_417906.cubic a b (x n) ≠ 0 := fun n => by
    simp only [S_mo_417906.cubic, x]
    rw [cubK _ _ _ _ (hB n)]
    exact div_ne_zero (hG n) (pow_ne_zero _ (hB n))
  have hy : ∀ n, ∃ y, S_mo_417906.cubic a b RatFunc.X * y ^ 2 = S_mo_417906.cubic a b (x n)
      ∧ y ≠ 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, ?_, one_ne_zero⟩
      simp [x, pqs, alg, RatFunc.algebraMap_X]
    | succ n ih =>
      obtain ⟨y, hy1, _⟩ := ih
      set A := alg (pqs a b n).1
      set B := alg (pqs a b n).2
      have e1 : alg (pqs a b (n+1)).1 = A^4 - 2*RatFunc.C a*A^2*B^2 - 8*RatFunc.C b*A*B^3
          + RatFunc.C a^2*B^4 := by
        show alg (stp a b (pqs a b n)).1 = _
        simp only [stp, map_add, map_mul, map_pow, RatFunc.algebraMap_C, map_neg, pow_one,
          pow_zero, mul_one, A, B, alg]
        simp only [map_ofNat]
        ring
      have e2 : alg (pqs a b (n+1)).2 = 4*B*(A^3 + RatFunc.C a*A*B^2 + RatFunc.C b*B^3) := by
        show alg (stp a b (pqs a b n)).2 = _
        simp only [stp, F, map_add, map_mul, map_pow, RatFunc.algebraMap_C, pow_one,
          pow_zero, mul_one, A, B, alg]
        simp only [map_ofNat]
        ring
      have key := stepK (RatFunc.C a) (RatFunc.C b) A B _ _ y (hB n) (hG n) rfl hy1
      rw [← e1, ← e2] at key
      refine ⟨_, key, ?_⟩
      intro h0
      rw [h0] at key
      apply hc (n+1)
      show (alg (pqs a b (n+1)).1 / alg (pqs a b (n+1)).2) ^ 3 +
        RatFunc.C a * (alg (pqs a b (n+1)).1 / alg (pqs a b (n+1)).2) + RatFunc.C b = 0
      rw [← key]
      simp
  choose y hy using hy
  refine ⟨x, y, ?_, fun n => ⟨(hy n).1, (hy n).2, ?_⟩⟩
  · intro m n hmn
    simp only [x] at hmn
    rw [div_eq_div_iff (hB m) (hB n), ← map_mul, ← map_mul] at hmn
    have h := congrArg leadingCoeff (hinj hmn)
    rw [leadingCoeff_mul, leadingCoeff_mul, (inv a b n).2.2, (inv a b m).2.2] at h
    have hpm : leadingCoeff (pqs a b m).1 ≠ 0 := by
      rw [Ne, leadingCoeff_eq_zero]; intro h0; have := (inv a b m).2.1; rw [h0] at this; simp at this
    have hpn : leadingCoeff (pqs a b n).1 ≠ 0 := by
      rw [Ne, leadingCoeff_eq_zero]; intro h0; have := (inv a b n).2.1; rw [h0] at this; simp at this
    have h4 : (4:ℚ)^n = 4^m := by
      have : leadingCoeff (pqs a b m).1 * leadingCoeff (pqs a b n).1 * ((4:ℚ)^n - 4^m) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' (mul_ne_zero hpm hpn)
      · linear_combination h'
    have h4' : (4:ℕ)^n = 4^m := by exact_mod_cast h4
    exact (Nat.pow_right_injective (by norm_num : 2 ≤ 4) h4').symm
  · intro c hcx
    simp only [x] at hcx
    rw [div_eq_iff (hB n), ← RatFunc.algebraMap_C, ← map_mul] at hcx
    have h := congrArg natDegree (hinj hcx)
    have := natDegree_C_mul_le c (pqs a b n).2
    have := (inv a b n).2.1
    omega
