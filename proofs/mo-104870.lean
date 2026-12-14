import OMAStatements.S_mo_104870
import Mathlib

open OMA.S_mo_104870 Finset

namespace GraphBounds

variable {n d : ℕ}

lemma fs (f : Fin n → ℚ) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, finSum, ih]
    rfl

lemma fc (p : Fin n → Bool) :
    (finCount p : ℚ) = ∑ i, if p i then (1 : ℚ) else 0 := by
  induction n with
  | zero => simp [finCount]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, finCount, Nat.cast_add, ih]
    simp [Fin.last]

lemma ones (G : RegGraph n d) (i : Fin n) :
    adjMul G (fun _ => 1) i = (d : ℚ) := by
  rw [adjMul, fs, ← fc, G.deg_eq]

lemma symmetric (G : RegGraph n d) (u v : Fin n → ℚ) :
    innerProd (adjMul G u) v = innerProd u (adjMul G v) := by
  simp only [innerProd, adjMul, fs, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [G.symm j i]
  split <;> simp

lemma radius (G : RegGraph n d) (l : ℚ) (v : Fin n → ℚ)
    (h : IsEigenvector G l v) : l * l ≤ (d : ℚ) * d := by
  obtain ⟨k, hk⟩ := h.1
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => |v j|) ⟨k, mem_univ _⟩
  have hp : 0 < |v i| := (abs_pos.mpr hk).trans_le (hi k (mem_univ _))
  have hl : |l| ≤ (d : ℚ) := by
    apply le_of_mul_le_mul_right _ hp
    rw [← abs_mul, ← h.2 i, ← ones G i, adjMul, adjMul, fs, fs, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro j _
    cases G.adj i j <;> simp [hi j (mem_univ _)]
  simpa [← sq, sq_abs] using pow_le_pow_left₀ (abs_nonneg l) hl 2

lemma mean (G : RegGraph n d) (l : ℚ) (v : Fin n → ℚ)
    (h : IsEigenvector G l v) (hne : l ≠ d) : finSum v = 0 := by
  have e := symmetric G v (fun _ => 1)
  simp only [innerProd, fs, h.2, ones, mul_one, ← mul_sum, ← sum_mul] at e
  rw [fs]
  exact (mul_eq_zero.mp (show (l - d) * (∑ i, v i) = 0 by
    rw [sub_mul, e, mul_comm, sub_self])).resolve_left (sub_ne_zero.mpr hne)

lemma ceiling (v : Fin n → ℚ) (hz : finSum v = 0) (hn : 1 ≤ n) (i : Fin n) :
    (n : ℚ) * (v i * v i) ≤ ((n - 1 : ℕ) : ℚ) * normSq v := by
  rw [fs] at hz
  have h : (∑ j ∈ univ.erase i, v j) ^ 2 ≤
      ((univ.erase i).card : ℚ) * ∑ j ∈ univ.erase i, v j ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [sum_erase_eq_sub (mem_univ i), hz, card_erase_of_mem (mem_univ i),
    card_univ, Fintype.card_fin, sum_erase_eq_sub (mem_univ i),
    Nat.cast_sub hn, Nat.cast_one] at h
  simp only [sq] at h
  rw [normSq, fs, Nat.cast_sub hn, Nat.cast_one]
  linarith

lemma fourth (v : Fin n → ℚ) :
    normSq v * normSq v ≤ (n : ℚ) * fourthSum v := by
  have h : (∑ j, v j * v j) ^ 2 ≤ ((univ : Finset (Fin n)).card : ℚ) *
      ∑ j : Fin n, (v j * v j) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  simpa [normSq, fourthSum, fs, sq] using h

lemma clique (d : ℕ) (v : Fin (d + 1) → ℚ)
    (hne : ∃ i, v i ≠ 0) (hz : finSum v = 0) :
    IsEigenvector (completeRegGraph d) (-1) v := by
  refine ⟨hne, fun i => ?_⟩
  rw [fs] at hz
  rw [adjMul, fs]
  calc
    _ = ∑ j, (v j - if i = j then v j else 0) := by
      apply sum_congr rfl
      intro j _
      by_cases e : i = j <;> simp [completeRegGraph, ← Fin.ext_iff, e]
    _ = _ := by simp [sum_sub_distrib, hz]

lemma flat (d : ℕ) :
    ∃ v : Fin ((d + 1) + (d + 1)) → ℚ,
      IsEigenvector (twoCliqueGraph d) (d : ℚ) v ∧ finSum v = 0 ∧
      (((d + 1) + (d + 1) : ℕ) : ℚ) * fourthSum v = normSq v * normSq v := by
  let v : Fin ((d + 1) + (d + 1)) → ℚ := fun i => if i.val < d + 1 then 1 else -1
  have sqv : ∀ i, v i * v i = 1 := by
    intro i
    unfold v
    split <;> norm_num
  refine ⟨v, ⟨⟨0, by simp [v]⟩, fun i => ?_⟩, ?_, ?_⟩
  · rw [← ones (twoCliqueGraph d) i, adjMul, adjMul, fs, fs, sum_mul]
    apply sum_congr rfl
    intro j _
    by_cases e : (twoCliqueGraph d).adj i j = true
    · simp only [e, if_true, one_mul]
      simp only [twoCliqueGraph, decide_eq_true_eq] at e
      unfold v
      split <;> split <;> first | rfl | omega
    · simp [e]
  · rw [fs, Fin.sum_univ_add]
    have hl (x : Fin (d + 1)) : v (Fin.castAdd (d + 1) x) = 1 := if_pos x.isLt
    have hr (x : Fin (d + 1)) : v (Fin.natAdd (d + 1) x) = -1 :=
      if_neg (by simp only [Fin.val_natAdd]; omega)
    simp only [hl, hr]
    simp
  · simp [fourthSum, normSq, fs, sqv]

lemma sparse (d : ℕ) (hd : 3 ≤ d) :
    ∃ v : Fin ((d + 1) + (d + 1)) → ℚ,
      IsEigenvector (twoCliqueGraph d) (-1) v ∧ normSq v = 2 ∧ fourthSum v = 2 := by
  let a : Fin ((d + 1) + (d + 1)) := ⟨0, by omega⟩
  let b : Fin ((d + 1) + (d + 1)) := ⟨1, by omega⟩
  have ab : a ≠ b := by simp [a, b]
  let v := fun i => (if i = a then (1 : ℚ) else 0) - (if i = b then 1 else 0)
  have sqv : ∀ i, v i * v i =
      (if i = a then (1 : ℚ) else 0) + (if i = b then 1 else 0) := by
    intro i
    by_cases h : i = a
    · simp [v, h, ab]
    · by_cases k : i = b <;> simp [v, h, k, ab.symm]
  have fv : ∀ i, v i * v i * (v i * v i) = v i * v i := by
    intro i
    rw [sqv]
    by_cases h : i = a
    · simp [h, ab]
    · by_cases k : i = b <;> simp [h, k, ab.symm]
  refine ⟨v, ⟨⟨a, by simp [v, ab]⟩, fun i => ?_⟩, ?_, ?_⟩
  · let w := fun j => if (twoCliqueGraph d).adj i j then (1 : ℚ) else 0
    have e : adjMul (twoCliqueGraph d) v i = w a - w b := by
      rw [adjMul, fs]
      calc
        _ = ∑ j, ((if j = a then w j else 0) - (if j = b then w j else 0)) := by
          apply sum_congr rfl
          intro j _
          cases h : (twoCliqueGraph d).adj i j <;> simp [v, w, h]
        _ = _ := by simp [sum_sub_distrib]
    rw [e]
    simp only [w, v, twoCliqueGraph, decide_eq_true_eq, Fin.ext_iff, a, b]
    split_ifs <;> first | omega | norm_num <;> omega
  · norm_num [normSq, fs, sqv, sum_add_distrib]
  · simp only [fourthSum, fs, fv]
    norm_num [sqv, sum_add_distrib]

end GraphBounds

open GraphBounds

theorem OMA.solution : type_of% @OMA.S_mo_104870.main := by
  refine ⟨fun n d G => ⟨symmetric G, ones G, radius G, mean G⟩,
    ?_, clique, ?_, ?_, ?_, fun d hd => ⟨flat d, sparse d hd⟩⟩
  · intro n v hz
    refine ⟨?_, ceiling v hz, fourth v⟩
    intro hn
    obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => v j * v j)
      ⟨⟨0, hn⟩, mem_univ _⟩
    refine ⟨i, ?_⟩
    rw [normSq, fs]
    calc
      _ ≤ ∑ _j : Fin n, v i * v i := sum_le_sum hi
      _ = _ := by simp
  · refine ⟨fun i => if i.val < 2 then 1 else -1, ?_⟩
    unfold IsEigenvector
    decide +kernel
  · refine ⟨fun i => if i.val = 0 then 3 else -1, ?_⟩
    unfold IsEigenvector
    decide +kernel
  · refine ⟨fun i => if i.val < 4 then 1 else -1, ?_⟩
    unfold IsEigenvector
    decide +kernel
