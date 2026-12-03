import OMAStatements.S_mo_390125
open OMA.S_mo_390125

namespace OMALU390125

open Matrix

def lead {k n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (h : k ≤ n) :
    Matrix (Fin k) (Fin k) ℝ :=
  M.submatrix (Fin.castLE h) (Fin.castLE h)

lemma lead_self {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    lead M (le_refl n) = M := by
  ext i j
  rfl

lemma lead_mul {k n : ℕ} (L U : Matrix (Fin n) (Fin n) ℝ) (h : k ≤ n)
    (hl : ∀ i j, i < j → L i j = 0) :
    lead (L * U) h = lead L h * lead U h := by
  classical
  ext i j
  let e : Fin k ↪ Fin n :=
    ⟨Fin.castLE h, fun _ _ he => Fin.ext (congrArg (fun x : Fin n => x.val) he)⟩
  have hs : ∑ x ∈ Finset.univ.map e, L (e i) x * U x (e j) =
      ∑ x : Fin n, L (e i) x * U x (e j) := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro x _ hx
    have hkx : k ≤ x.val := by
      by_contra! hlt
      exact hx (Finset.mem_map.mpr ⟨⟨x.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hix : e i < x := Nat.lt_of_lt_of_le i.isLt hkx
    rw [hl _ _ hix, zero_mul]
  rw [Finset.sum_map] at hs
  exact hs.symm

def border {n : ℕ} (a : ℝ) (r c : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (Fin.cases (Fin.cases a r) (fun i => Fin.cases (c i) (M i)))

@[simp] lemma border_zero_zero {n : ℕ} (a : ℝ) (r c : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) : border a r c M 0 0 = a := rfl

@[simp] lemma border_zero_succ {n : ℕ} (a : ℝ) (r c : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : border a r c M 0 j.succ = r j := rfl

@[simp] lemma border_succ_zero {n : ℕ} (a : ℝ) (r c : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : border a r c M i.succ 0 = c i := rfl

@[simp] lemma border_succ_succ {n : ℕ} (a : ℝ) (r c : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : border a r c M i.succ j.succ = M i j := rfl

lemma lead_border {k n : ℕ} (h : k ≤ n) (a : ℝ) (r c : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    lead (border a r c M) (Nat.succ_le_succ h) =
      border a (fun j => r (Fin.castLE h j)) (fun i => c (Fin.castLE h i)) (lead M h) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [lead, Fin.castLE_succ]

lemma lower_border {n : ℕ} (a : ℝ) (c : Fin n → ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) (hl : ∀ i j, i < j → L i j = 0) :
    ∀ i j, i < j → border a (fun _ => 0) c L i j = 0 := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp
  exact hl _ _

lemma upper_border {n : ℕ} (a : ℝ) (r : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (hu : ∀ i j, j < i → U i j = 0) :
    ∀ i j, j < i → border a r (fun _ => 0) U i j = 0 := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp
  exact hu _ _

lemma border_mul {n : ℕ} (a b : ℝ) (r c : Fin n → ℝ)
    (L U : Matrix (Fin n) (Fin n) ℝ) :
    border a (fun _ => 0) c L * border b r (fun _ => 0) U =
      border (a * b) (fun j => a * r j) (fun i => c i * b)
        (Matrix.of fun i j => c i * r j + (L * U) i j) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

lemma det_border {n : ℕ} (a : ℝ) (r : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    (border a r (fun _ => 0) S).det = a * S.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hs : (border a r (fun _ => 0) S).submatrix (Fin.succAbove 0) Fin.succ = S := by
    ext i j
    simp
  rw [hs]
  simp

lemma factor (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ k (hk : k ≤ n), (lead M hk).det ≠ 0) :
    ∃ L U : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, i < j → L i j = 0) ∧
      (∀ i j, j < i → U i j = 0) ∧
      (∀ i, U i i = 1) ∧ M = L * U := by
  induction n with
  | zero =>
    refine ⟨1, 1, ?_, ?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · ext i
      exact Fin.elim0 i
  | succ n ih =>
    let a := M 0 0
    let r : Fin n → ℝ := fun j => M 0 j.succ
    let c : Fin n → ℝ := fun i => M i.succ 0
    let S : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j => M i.succ j.succ - c i / a * r j
    have ha : a ≠ 0 := by
      have h₁ : 1 ≤ n + 1 := by omega
      have hp := h 1 h₁
      rw [Matrix.det_fin_one] at hp
      change M (Fin.castLE h₁ 0) (Fin.castLE h₁ 0) ≠ 0 at hp
      rwa [Fin.castLE_zero (n := 0)] at hp
    let E := border 1 (fun _ => 0) (fun i => c i / a) (1 : Matrix (Fin n) (Fin n) ℝ)
    let T := border a r (fun _ => 0) S
    have hE : ∀ i j, i < j → E i j = 0 :=
      lower_border _ _ _ (fun i j hij => Matrix.one_apply_ne (ne_of_lt hij))
    have hMT : M = E * T := by
      change M = border 1 (fun _ => 0) (fun i => c i / a) 1 * border a r (fun _ => 0) S
      rw [border_mul]
      ext i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp [a]
      · simp [r]
      · simp [c, a, ha]
      · simp only [border_succ_succ, Matrix.one_mul, Matrix.of_apply, S]
        ring
    have hS : ∀ k (hk : k ≤ n), (lead S hk).det ≠ 0 := by
      intro k hk
      have ht := h (k + 1) (Nat.succ_le_succ hk)
      rw [hMT, lead_mul _ _ _ hE, Matrix.det_mul] at ht
      have ht' := right_ne_zero_of_mul ht
      rw [show lead T (Nat.succ_le_succ hk) = _ from
        lead_border hk a r (fun _ => 0) S, det_border] at ht'
      exact right_ne_zero_of_mul ht'
    obtain ⟨L, U, hl, hu, hd, hLU⟩ := ih S hS
    refine ⟨border a (fun _ => 0) c L, border 1 (fun j => r j / a) (fun _ => 0) U,
      lower_border _ _ _ hl, upper_border _ _ _ hu, ?_, ?_⟩
    · intro i
      cases i using Fin.cases <;> simp [hd]
    · rw [border_mul]
      ext i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp [a]
      · change r _ = a * (r _ / a)
        rw [mul_comm, div_mul_cancel₀ _ ha]
      · simp [c]
      · rename_i i j
        simp only [border_succ_succ, Matrix.of_apply]
        rw [← congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i j) hLU]
        simp only [S, Matrix.of_apply]
        ring

end OMALU390125

open Matrix OMALU390125

theorem OMA.solution : type_of% @OMA.S_mo_390125.main := by
  intro n A σ hA
  let M := A.submatrix σ id
  change (∃ L U : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, i < j → L i j = 0) ∧ L.det ≠ 0 ∧
      (∀ i j, j < i → U i j = 0) ∧ (∀ i, U i i = 1) ∧ M = L * U) ↔
    ∀ k (hk : k < n), (lead M hk.le).det ≠ 0
  have hM : M.det ≠ 0 := by
    change (A.submatrix σ id).det ≠ 0
    rw [Matrix.det_permute]
    exact mul_ne_zero (by exact_mod_cast Units.ne_zero (Equiv.Perm.sign σ)) hA
  constructor
  · rintro ⟨L, U, hl, hld, hu, hd, hLU⟩ k hk
    have hl' : L.IsLowerTriangular := fun i j hij => hl _ _ hij
    rw [Matrix.det_of_isLowerTriangular L hl'] at hld
    have hlk : (lead L hk.le).IsLowerTriangular := fun i j hij => hl _ _ hij
    have huk : (lead U hk.le).IsUpperTriangular := fun i j hij => hu _ _ hij
    rw [hLU, lead_mul _ _ _ hl, Matrix.det_mul,
      Matrix.det_of_isLowerTriangular _ hlk, Matrix.det_of_isUpperTriangular huk]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) (Finset.prod_ne_zero_iff.mpr ?_)
    · intro i _
      exact Finset.prod_ne_zero_iff.mp hld _ (Finset.mem_univ _)
    · intro i _
      change U (Fin.castLE hk.le i) (Fin.castLE hk.le i) ≠ 0
      rw [hd]
      exact one_ne_zero
  · intro hm
    have hall : ∀ k (hk : k ≤ n), (lead M hk).det ≠ 0 := by
      intro k hk
      rcases lt_or_eq_of_le hk with hlt | rfl
      · exact hm k hlt
      · simpa only [lead_self] using hM
    obtain ⟨L, U, hl, hu, hd, hLU⟩ := factor n M hall
    rw [hLU, Matrix.det_mul] at hM
    exact ⟨L, U, hl, left_ne_zero_of_mul hM, hu, hd, hLU⟩
