import OMAStatements.S_arxiv_2106_02111

open OMA.S_arxiv_2106_02111
open scoped BigOperators

set_option maxHeartbeats 1000000 in
lemma OMA.syncBlockIsUnit (n : ℕ) (a b β γ : ℝ)
    (hδ : b - β ≠ 0)
    (hdet : a * (b - β + (n : ℝ) * β) - (n : ℝ) * γ ^ 2 ≠ 0) :
    IsUnit (Matrix.fromBlocks
      (fun (_ _ : Unit) => a)
      (fun (_ : Unit) (_ : Fin n) => γ)
      (fun (_ : Fin n) (_ : Unit) => γ)
      (fun i j : Fin n => if i = j then b else β)) := by
  let A : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (fun _ _ => a) (fun _ _ => γ) (fun _ _ => γ)
      (fun i j => if i = j then b else β)
  change IsUnit A
  apply Matrix.mulVec_injective_iff_isUnit.mp
  suffices hker : ∀ v : Unit ⊕ Fin n → ℝ, A.mulVec v = 0 → v = 0 by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hker
    rw [Matrix.mulVec_sub, hxy, sub_self]
  intro v hv
  let x : ℝ := v (Sum.inl ())
  let s : ℝ := ∑ j : Fin n, v (Sum.inr j)
  have htop : a * x + γ * s = 0 := by
    have h := congrFun hv (Sum.inl ())
    rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_sum_type] at h
    change (∑ u : Unit, a * v (Sum.inl u)) +
      (∑ j : Fin n, γ * v (Sum.inr j)) = 0 at h
    simpa only [Fintype.sum_unique, x, s, Finset.mul_sum] using h
  have hrow (i : Fin n) : γ * x + (b - β) * v (Sum.inr i) + β * s = 0 := by
    have h := congrFun hv (Sum.inr i)
    rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_sum_type] at h
    change (∑ u : Unit, γ * v (Sum.inl u)) +
      (∑ j : Fin n, (if i = j then b else β) * v (Sum.inr j)) = 0 at h
    have hdiag :
        (∑ j : Fin n, if i = j then (b - β) * v (Sum.inr j) else 0) =
          (b - β) * v (Sum.inr i) := by
      calc
        _ = (if i = i then (b - β) * v (Sum.inr i) else 0) := by
          apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
          intro j _ hji
          simp [Ne.symm hji]
        _ = _ := by simp
    have hsum :
        (∑ j : Fin n, (if i = j then b else β) * v (Sum.inr j)) =
          (b - β) * v (Sum.inr i) + β * s := by
      calc
        _ = ∑ j : Fin n,
            ((if i = j then (b - β) * v (Sum.inr j) else 0) + β * v (Sum.inr j)) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hij : i = j <;> simp [hij] <;> ring
        _ = _ := by
          rw [Finset.sum_add_distrib, hdiag, ← Finset.mul_sum]
    rw [hsum] at h
    simpa only [Fintype.sum_unique, x, add_assoc] using h
  have htotal : ((n : ℝ) * γ) * x + (b - β + (n : ℝ) * β) * s = 0 := by
    have h : (∑ i : Fin n, (γ * x + (b - β) * v (Sum.inr i) + β * s)) = 0 := by
      simp [hrow]
    have hsum : (∑ i : Fin n, (b - β) * v (Sum.inr i)) = (b - β) * s :=
      (Finset.mul_sum Finset.univ (fun i : Fin n => v (Sum.inr i)) (b - β)).symm
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linear_combination h
  have hx : x = 0 := by
    have h : (a * (b - β + (n : ℝ) * β) - (n : ℝ) * γ ^ 2) * x = 0 := by
      linear_combination (b - β + (n : ℝ) * β) * htop - γ * htotal
    exact (mul_eq_zero.mp h).resolve_left hdet
  have hs : s = 0 := by
    have h : (a * (b - β + (n : ℝ) * β) - (n : ℝ) * γ ^ 2) * s = 0 := by
      linear_combination a * htotal - ((n : ℝ) * γ) * htop
    exact (mul_eq_zero.mp h).resolve_left hdet
  funext i
  cases i with
  | inl u =>
      cases u
      exact hx
  | inr i =>
      have hi : (b - β) * v (Sum.inr i) = 0 := by
        simpa only [hx, hs, mul_zero, zero_add, add_zero] using hrow i
      exact (mul_eq_zero.mp hi).resolve_left hδ

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_02111.main := by
  intro d α t hd hα hda _ ht
  let m : ℝ := 2 * (d : ℝ)
  let c : ℝ := 1 - m * α
  let H : ℝ := m - 1 + c * t
  let a : ℝ := m * c ^ 2 * (1 - α * t) / (1 - α)
  let b : ℝ := α * (1 - c * t)
  let β : ℝ := α ^ 2 / (1 - α) * H
  let γ : ℝ := α / (1 - α) * c * H
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm : 1 ≤ m := by
    dsimp [m]
    linarith
  have hmα : m * α < 1 := hda
  have hα₁ : 0 < 1 - α := by
    have hle : α ≤ m * α := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hm hα.le
    linarith
  have hc : 0 < c := sub_pos.mpr hmα
  have ht₁ : 0 < 1 - t := sub_pos.mpr ht
  have hcast : ((2 * d : ℕ) : ℝ) = m := by
    simp [m, Nat.cast_mul]
  have hdiff : b - β = α * c * (1 - t) / (1 - α) := by
    dsimp [b, β, H, c]
    field_simp [ne_of_gt hα₁] <;> ring
  have hdiffpos : 0 < b - β := by
    rw [hdiff]
    exact div_pos (mul_pos (mul_pos hα hc) ht₁) hα₁
  have hdet : a * (b - β + m * β) - m * γ ^ 2 = m * c * (b - β) := by
    rw [hdiff]
    dsimp [a, β, γ, H, c]
    field_simp [ne_of_gt hα₁] <;> ring
  refine OMA.syncBlockIsUnit (2 * d) a b β γ (ne_of_gt hdiffpos) ?_
  rw [hcast, hdet]
  exact ne_of_gt (mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one hm) hc) hdiffpos)
