import OMAStatements.S_mo_311115
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.List.FinRange

open OMA.S_mo_311115

namespace DarbouxProof

variable {n : ℕ}

noncomputable abbrev E (n : ℕ) := ExteriorAlgebra ℝ (DarbouxSpace n)

lemma anti (x y : DarbouxSpace n) :
    ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y =
      -(ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ x) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := ℝ) (x + y)
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero,
    ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

lemma commutePair (x : DarbouxSpace n) (i : Fin n) :
    Commute (ExteriorAlgebra.ι ℝ x) (pairForm i) := by
  unfold pairForm eForm fForm
  show _ * (_ * _) = _ * _
  rw [← mul_assoc, anti x, neg_mul, mul_assoc, anti x, mul_neg, neg_neg, mul_assoc]

lemma pairs (i j : Fin n) : Commute (pairForm i) (pairForm j) :=
  (commutePair _ j).mul_left (commutePair _ j)

lemma eKill (i : Fin n) : eForm i * pairForm i = 0 := by
  rw [pairForm, ← mul_assoc, eForm, ExteriorAlgebra.ι_sq_zero, zero_mul]

lemma fKill (i : Fin n) : fForm i * pairForm i = 0 := by
  rw [pairForm, ← mul_assoc, fForm, eForm, anti, neg_mul, mul_assoc,
    ExteriorAlgebra.ι_sq_zero, mul_zero, neg_zero]

lemma pairKill (i : Fin n) : pairForm i * pairForm i = 0 := by
  change (eForm i * fForm i) * pairForm i = 0
  rw [mul_assoc, fKill, mul_zero]

noncomputable def S (l : List (Fin n)) : E n := (l.map pairForm).sum
noncomputable def V (l : List (Fin n)) : E n := (l.map pairForm).prod
noncomputable def omitV (l : List (Fin n)) (i : Fin n) : E n :=
  V (l.filter (· ≠ i))
noncomputable def H (l : List (Fin n)) : E n := (l.map (omitV l)).sum

lemma vCons (i : Fin n) (l : List (Fin n)) : V (i :: l) = pairForm i * V l := by
  simp [V]

lemma omitSelf (i : Fin n) (l : List (Fin n)) (hi : i ∉ l) :
    omitV (i :: l) i = V l := by
  unfold omitV
  rw [List.filter_cons_of_neg (by simp), List.filter_eq_self.mpr]
  intro j hj
  simp only [decide_eq_true_eq]
  exact fun h => hi (h ▸ hj)

lemma omitOther {i j : Fin n} (l : List (Fin n)) (h : j ≠ i) :
    omitV (j :: l) i = pairForm j * omitV l i := by
  unfold omitV
  rw [List.filter_cons_of_pos (by simpa using h), vCons]

lemma extractPair {i : Fin n} {l : List (Fin n)} (hl : l.Nodup) (hi : i ∈ l) :
    pairForm i * omitV l i = V l := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj, ht⟩ := List.nodup_cons.mp hl
    by_cases h : j = i
    · subst j
      rw [omitSelf i l hj, vCons]
    · have hmem := (List.mem_cons.mp hi).resolve_left (Ne.symm h)
      rw [omitOther l h, ← mul_assoc, (pairs i j).eq, mul_assoc, ih ht hmem, vCons]

lemma killOther {z : E n} {i j : Fin n} (hz : z * pairForm i = 0) (h : i ≠ j) :
    z * hodgeStarPair j = 0 := by
  let l := (List.finRange n).filter (· ≠ j)
  have hi : i ∈ l := by simp [l, h]
  have hl : l.Nodup := (List.nodup_finRange n).filter _
  change z * V l = 0
  rw [← extractPair hl hi, ← mul_assoc, hz, zero_mul]

lemma mulSum (z : E n) (l : List (Fin n)) (g : Fin n → E n) :
    z * (l.map g).sum = (l.map fun i => z * g i).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

lemma hit {z : E n} {i : Fin n} (hz : z * pairForm i = 0) :
    z * hodgeStarSymp n = z * hodgeStarPair i := by
  unfold hodgeStarSymp
  rw [mulSum, List.sum_map_eq_nsmul_single i _ (fun j hj _ => killOther hz hj.symm),
    List.count_finRange, one_smul]

lemma mixed {x y : E n} {i j : Fin n} (hx : x * pairForm i = 0)
    (hy : y * pairForm j = 0) (hc : Commute y (pairForm i)) (h : i ≠ j) :
    x * y * hodgeStarSymp n = 0 := by
  have hz : x * y * pairForm i = 0 := by
    rw [mul_assoc, hc.eq, ← mul_assoc, hx, zero_mul]
  rw [hit hz, mul_assoc, killOther hy h.symm, mul_zero]

lemma hCons {i : Fin n} {l : List (Fin n)} (hi : i ∉ l) :
    H (i :: l) = V l + pairForm i * H l := by
  unfold H
  rw [List.map_cons, List.sum_cons, omitSelf i l hi, mulSum]
  congr 2
  apply List.map_congr_left
  intro j hj
  exact omitOther l (fun h => hi (h.symm ▸ hj))

lemma sCons (i : Fin n) (l : List (Fin n)) : S (i :: l) = pairForm i + S l := by
  simp [S]

lemma powerCons (i : Fin n) (l : List (Fin n)) (k : ℕ) :
    S (i :: l) ^ (k + 1) = S l ^ (k + 1) + (k + 1) • (pairForm i * S l ^ k) := by
  have hc : Commute (S l) (pairForm i) := by
    apply Commute.list_sum_left
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact pairs j i
  induction k with
  | zero => simp [sCons, add_comm]
  | succ k ih =>
    rw [pow_succ', ih, sCons, add_mul, mul_add, mul_add, mul_smul_comm,
      ← mul_assoc (pairForm i) (pairForm i), pairKill, zero_mul, smul_zero, add_zero,
      mul_smul_comm, ← mul_assoc (S l) (pairForm i), hc.eq, mul_assoc,
      ← pow_succ', ← pow_succ', add_left_comm, ← succ_nsmul']

lemma top (l : List (Fin n)) :
    S l ^ l.length = l.length.factorial • V l ∧ S l ^ (l.length + 1) = 0 := by
  induction l with
  | nil => simp [S, V]
  | cons i l ih =>
    rw [List.length_cons, powerCons, powerCons i l (l.length + 1), ih.2, ih.1,
      zero_add, mul_smul_comm, smul_smul, Nat.factorial_succ, vCons]
    simp [pow_succ (S l) (l.length + 1), ih.2]

lemma penultimate (l : List (Fin n)) (hl : l.Nodup) (hne : l ≠ []) :
    S l ^ (l.length - 1) = (l.length - 1).factorial • H l := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    rw [List.length_cons, Nat.add_sub_cancel, hCons hi]
    cases l with
    | nil => simp [V, H]
    | cons j l =>
      have hp := ih ht (by simp)
      rw [List.length_cons, Nat.add_sub_cancel] at hp
      have hv := (top (j :: l)).1
      rw [List.length_cons] at hv
      rw [List.length_cons, powerCons, hv, hp, mul_smul_comm, smul_smul,
        ← Nat.factorial_succ, smul_add]

end DarbouxProof

open DarbouxProof

theorem OMA.solution : type_of% @OMA.S_mo_311115.main := by
  constructor
  · intro n hn
    have ht := (top (List.finRange n)).1
    rw [List.length_finRange] at ht
    have hne : List.finRange n ≠ [] := by
      intro h
      have he := List.length_finRange (n := n)
      rw [h, List.length_nil] at he
      omega
    have hp := penultimate (List.finRange n) (List.nodup_finRange n) hne
    rw [List.length_finRange] at hp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.cast_smul_eq_nsmul]
      exact ht
    · have hfac : ((n - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [← Nat.cast_smul_eq_nsmul ℝ] at hp
      change ((n - 1).factorial : ℝ)⁻¹ • S (List.finRange n) ^ (n - 1) =
        H (List.finRange n)
      rw [hp, inv_smul_smul₀ hfac]
    · intro i
      rw [hit (pairKill i)]
      exact extractPair (List.nodup_finRange n) (List.mem_finRange i)
    · intro i j
      by_cases h : i = j
      · subst j
        rw [eForm, ExteriorAlgebra.ι_sq_zero, zero_mul]
      · exact mixed (eKill i) (eKill j) (commutePair _ i) h
    · intro i j
      by_cases h : i = j
      · subst j
        rw [fForm, ExteriorAlgebra.ι_sq_zero, zero_mul]
      · exact mixed (fKill i) (fKill j) (commutePair _ i) h
    · intro i j h
      exact mixed (eKill i) (fKill j) (commutePair _ i) h
  · intro A _ _ d star s c n ω hd h1 hω hs
    have hp : ∀ k : ℕ, d (ω ^ k) = 0 := by
      intro k
      induction k with
      | zero => rw [pow_zero, h1]
      | succ k ih => rw [pow_succ, hd, ih, hω, zero_mul, mul_zero, add_zero]
    have hstar : d (star ω) = 0 := by rw [hs, map_smul, hp, smul_zero]
    dsimp only
    simp [hstar, hω]
