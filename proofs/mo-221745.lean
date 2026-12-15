import OMAStatements.S_mo_221745

namespace OMA.S_mo_221745.Proof

private lemma factor_aux (n : Nat) (hn : 1 ≤ n) :
    2 ^ v2Nat n * oddPartNat n = n ∧ oddPartNat n % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [v2Nat, oddPartNat]
    by_cases h : n = 0 ∨ n % 2 = 1
    · rw [dif_pos h, dif_pos h]
      exact ⟨by simp, by omega⟩
    · rw [dif_neg h, dif_neg h]
      obtain ⟨hfac, hrem⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨?_, hrem⟩
      rw [Nat.pow_add, Nat.pow_one, Nat.mul_assoc, hfac]
      omega

private lemma factor_unique (n v m : Nat) (hn : 1 ≤ n)
    (heq : 2 ^ v * m = n) (hm : m % 2 = 1) :
    v = v2Nat n ∧ m = oddPartNat n := by
  induction v generalizing n with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at heq
    subst n
    rw [v2Nat, oddPartNat, dif_pos (Or.inr hm), dif_pos (Or.inr hm)]
    exact ⟨rfl, rfl⟩
  | succ v ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm] at heq
    have h : ¬ (n = 0 ∨ n % 2 = 1) := by omega
    obtain ⟨hv, ho⟩ := ih (n / 2) (by omega) (by omega)
    rw [v2Nat, oddPartNat, dif_neg h, dif_neg h]
    exact ⟨by omega, ho⟩

private lemma map_factor_eq (xs : List Nat) (hx : ∀ x ∈ xs, 1 ≤ x) :
    xs.map (fun a => 2 ^ v2Nat a * oddPartNat a) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    rw [(factor_aux x (hx x (by simp))).1, ih (fun y hy => hx y (by simp [hy]))]

private lemma redInt2_add (x y : Int) :
    redInt2 (x + y) = xor (redInt2 x) (redInt2 y) := by
  unfold redInt2
  rw [Int.add_emod]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> decide

private lemma redInt2_sub (x y : Int) :
    redInt2 (x - y) = xor (redInt2 x) (redInt2 y) := by
  unfold redInt2
  rw [Int.sub_emod]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> decide

private lemma redInt2_mul (x y : Int) :
    redInt2 (x * y) = (redInt2 x && redInt2 y) := by
  unfold redInt2
  rw [Int.mul_emod]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> decide

private lemma bool_dot_assoc :
    ∀ a1 a2 b1 b2 b3 b4 c1 c2 : Bool,
      xor (xor (a1 && b1) (a2 && b3) && c1) (xor (a1 && b2) (a2 && b4) && c2) =
      xor (a1 && xor (b1 && c1) (b2 && c2)) (a2 && xor (b3 && c1) (b4 && c2)) := by
  decide

private lemma mat2F2Mul_assoc (A B C : Mat2F2) :
    mat2F2Mul (mat2F2Mul A B) C = mat2F2Mul A (mat2F2Mul B C) := by
  rcases A with ⟨a1, a2, a3, a4⟩
  rcases B with ⟨b1, b2, b3, b4⟩
  rcases C with ⟨c1, c2, c3, c4⟩
  simp only [mat2F2Mul, Prod.mk.injEq]
  exact ⟨bool_dot_assoc a1 a2 b1 b2 b3 b4 c1 c3,
         bool_dot_assoc a1 a2 b1 b2 b3 b4 c2 c4,
         bool_dot_assoc a3 a4 b1 b2 b3 b4 c1 c3,
         bool_dot_assoc a3 a4 b1 b2 b3 b4 c2 c4⟩

private lemma mat2F2Mul_id_left (A : Mat2F2) : mat2F2Mul mat2F2Id A = A := by
  rcases A with ⟨a, b, c, d⟩
  revert a b c d
  decide

private lemma mat2F2Tr_mul_comm (A B : Mat2F2) :
    mat2F2Tr (mat2F2Mul A B) = mat2F2Tr (mat2F2Mul B A) := by
  rcases A with ⟨a, b, c, d⟩
  rcases B with ⟨e, f, g, h⟩
  revert a b c d e f g h
  decide

private lemma mat2F2Mul_inv_comm (P Q : Mat2F2) :
    mat2F2Mul P Q = mat2F2Id → mat2F2Mul Q P = mat2F2Id := by
  rcases P with ⟨a, b, c, d⟩
  rcases Q with ⟨e, f, g, h⟩
  revert a b c d e f g h
  decide

private lemma mat2F2Det_mul (A B : Mat2F2) :
    mat2F2Det (mat2F2Mul A B) = (mat2F2Det A && mat2F2Det B) := by
  rcases A with ⟨a, b, c, d⟩
  rcases B with ⟨e, f, g, h⟩
  revert a b c d e f g h
  decide

private lemma gl2_classify (M : Mat2F2) :
    mat2F2Det M = true →
    (mat2F2Tr M = false → mat2F2Mul M M = mat2F2Id) ∧
    (mat2F2Tr M = true → M ≠ mat2F2Id ∧ mat2F2Pow M 3 = mat2F2Id) ∧
    mat2F2Pow M 6 = mat2F2Id := by
  rcases M with ⟨a, b, c, d⟩
  revert a b c d
  decide

private lemma gl2_even_trace_comm (A B : Mat2F2) :
    mat2F2Det A = true → mat2F2Det B = true →
    mat2F2Tr A = false → mat2F2Tr B = false →
    mat2F2Tr (mat2F2Mul A B) = false →
    mat2F2Mul A B = mat2F2Mul B A := by
  rcases A with ⟨a, b, c, d⟩
  rcases B with ⟨e, f, g, h⟩
  revert a b c d e f g h
  decide

end OMA.S_mo_221745.Proof

open OMA.S_mo_221745 OMA.S_mo_221745.Proof

theorem OMA.solution : type_of% @OMA.S_mo_221745.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, gl2_classify, ?_⟩
  · intro n hn
    obtain ⟨hfac, hodd⟩ := factor_aux n hn
    exact ⟨hfac, hodd, fun v m => factor_unique n v m hn⟩
  · intro as bs has hbs hsum
    rw [map_factor_eq as has, map_factor_eq bs hbs, hsum]
  · decide
  · intro A B
    simp only [redMat2, mat2ZMul, mat2F2Mul, redInt2_add, redInt2_mul]
  · intro A
    constructor
    · simp only [redMat2, mat2ZTr, mat2F2Tr, redInt2_add]
    · simp only [redMat2, mat2ZDet, mat2F2Det, redInt2_sub, redInt2_mul]
  · intro P Q A hpq
    constructor
    · rw [mat2F2Tr_mul_comm, ← mat2F2Mul_assoc, mat2F2Mul_inv_comm P Q hpq,
        mat2F2Mul_id_left]
    · have hdet : (mat2F2Det P && mat2F2Det Q) = true := by
        rw [← mat2F2Det_mul, hpq]
        rfl
      obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp hdet
      rw [mat2F2Det_mul, mat2F2Det_mul, hp, hq, Bool.true_and, Bool.and_true]
  · intro G mulG rhoBar hmul hdet
    constructor
    · intro htr
      refine ⟨fun g => (gl2_classify _ (hdet g)).1 (htr g), ?_⟩
      intro g h
      apply gl2_even_trace_comm _ _ (hdet g) (hdet h) (htr g) (htr h)
      rw [← hmul]
      exact htr (mulG g h)
    · exact fun g => (gl2_classify _ (hdet g)).2.1
