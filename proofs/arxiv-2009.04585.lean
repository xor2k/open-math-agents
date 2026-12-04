import OMAStatements.S_arxiv_2009_04585
import Mathlib

open OMA.S_arxiv_2009_04585

lemma nat_lt_succ_of_le {n m : ℕ} (h : n ≤ m) : n < m + 1 := by
  omega

lemma int_cast_nonneg (n : ℕ) : (0 : ℤ) ≤ (n : ℤ) := by
  omega

lemma int_one_le_of_pos {z : ℤ} (h : 0 < z) : 1 ≤ z := by
  omega

lemma nat_le_toNat_of_cast_le {n : ℕ} {z : ℤ} (h : (n : ℤ) ≤ z) : n ≤ z.toNat := by
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04585.main := by
  intro ι N _ _ v q hq w
  classical
  let B : ℕ := (q w).toNat
  have hS : {a : ι → ℕ | ∀ i, a i ≤ B}.Finite := by
    let g : {a : ι → ℕ | ∀ i, a i ≤ B} → (ι → Fin (B + 1)) := fun a i =>
      ⟨a.1 i, by
        have ha := a.2
        rw [Set.mem_setOf_eq] at ha
        exact nat_lt_succ_of_le (ha i)⟩
    have hg : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      funext i
      exact congrArg Fin.val (congrFun hab i)
    haveI : Finite {a : ι → ℕ | ∀ i, a i ≤ B} := Finite.of_injective g hg
    exact {a : ι → ℕ | ∀ i, a i ≤ B}.toFinite
  refine hS.subset ?_
  intro a ha
  rw [Set.mem_setOf_eq] at ha ⊢
  intro j
  let f : ι → ℤ := fun i => (a i : ℤ) * q (v i)
  have hsum : Finset.sum Finset.univ f = q w := by
    rw [← ha, map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    change (a i : ℤ) * q (v i) = q (a i • v i)
    rw [map_nsmul, nsmul_eq_mul]
  have hfj_le_sum : f j ≤ Finset.sum Finset.univ f := by
    apply Finset.single_le_sum
    all_goals first
      | exact Finset.mem_univ j
      | (intro i _; exact mul_nonneg (int_cast_nonneg (a i)) (le_of_lt (hq i)))
  have haj_le_fj : (a j : ℤ) ≤ f j := by
    have hm := mul_le_mul_of_nonneg_left (int_one_le_of_pos (hq j)) (int_cast_nonneg (a j))
    rw [mul_one] at hm
    exact hm
  have haj_le_qw : (a j : ℤ) ≤ q w := by
    rw [← hsum]
    exact le_trans haj_le_fj hfj_le_sum
  exact nat_le_toNat_of_cast_le haj_le_qw
