import OMAStatements.S_mo_264074
import Mathlib

namespace OMA.P264074
open Matrix

def V (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; b, 0, a; a, 0, -b]

def s : Fin 3 → ℝ := ![1, 1, 0]

noncomputable def A (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (1 : Matrix (Fin 3) (Fin 3) ℝ) *
    (Matrix.of fun (r : Fin 3) (j : Fin 3) => if r.val = j.val then s j else 0) * (V a b)ᵀ

lemma V_orth (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : (V a b)ᵀ * V a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith [hab]

lemma s_anti : Antitone s := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp_all [s] <;> omega

lemma s_nonneg : ∀ j, 0 ≤ s j := by intro j; fin_cases j <;> simp [s]

lemma s_pos : ∀ j : Fin 3, 0 < s j ↔ j.val < 2 := by intro j; fin_cases j <;> simp [s]

lemma c0 (a b : ℝ) : (A a b).col 0 = ![0, 1, 0] := by
  ext r; fin_cases r <;> simp [A, V, s, Matrix.mul_apply, Fin.sum_univ_three]

lemma c1 (a b : ℝ) : (A a b).col 1 = ![b, 0, 0] := by
  ext r; fin_cases r <;> simp [A, V, s, Matrix.mul_apply, Fin.sum_univ_three]

lemma c2 (a b : ℝ) : (A a b).col 2 = ![a, 0, 0] := by
  ext r; fin_cases r <;> simp [A, V, s, Matrix.mul_apply, Fin.sum_univ_three]

lemma hli (a b : ℝ) (hb : b ≠ 0) :
    LinearIndependent ℝ (fun j : Fin 2 => (A a b).col (Fin.castLE (by norm_num : 2 ≤ 3) j)) := by
  have hfam : (fun j : Fin 2 => (A a b).col (Fin.castLE (by norm_num : 2 ≤ 3) j)) =
      ![(A a b).col 0, (A a b).col 1] := by
    funext j; fin_cases j <;> rfl
  rw [hfam, LinearIndependent.pair_iff]
  intro p q hpq
  rw [c0, c1] at hpq
  have e1 := congrFun hpq 1
  have e0 := congrFun hpq 0
  simp at e1 e0
  refine ⟨e1, ?_⟩
  rcases e0 with h | h
  · exact h
  · exact absurd h hb

lemma hspan (a b : ℝ) (hb : b ≠ 0) : ∀ j, (A a b).col j ∈ Submodule.span ℝ
      (Set.range fun l : Fin 2 => (A a b).col (Fin.castLE (by norm_num : 2 ≤ 3) l)) := by
  intro j
  have m1 : (A a b).col 1 ∈ Submodule.span ℝ
      (Set.range fun l : Fin 2 => (A a b).col (Fin.castLE (by norm_num : 2 ≤ 3) l)) :=
    Submodule.subset_span ⟨1, rfl⟩
  fin_cases j
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact m1
  · have : (A a b).col 2 = (a / b) • (A a b).col 1 := by
      rw [c1, c2]; ext r; fin_cases r <;> simp; field_simp
    show (A a b).col 2 ∈ _
    rw [this]; exact Submodule.smul_mem _ _ m1

lemma case0 (a b c : ℝ)
    (hi : ∀ x : Fin 3 → ℝ, (∀ j : Fin 3, j.val < 2 - 1 → x j = 0) →
      c ^ 2 * ∑ j, x j ^ 2 ≤
        ∑ r ∈ Finset.univ.filter (fun r : Fin 3 => 2 - 1 ≤ r.val),
          (∑ j, V a b (Equiv.swap (Fin.castLE (by norm_num : 2 ≤ 3) (0 : Fin 2))
            ⟨2 - 1, by omega⟩ r) j * x j) ^ 2) : c ^ 2 ≤ b ^ 2 := by
  have := hi ![0, 0, 1] (by intro j hj; fin_cases j <;> simp_all)
  simp [Finset.sum_filter, Fin.sum_univ_three, V, Equiv.swap_apply_def] at this
  simpa using this

lemma case1 (a b c : ℝ)
    (hi : ∀ x : Fin 3 → ℝ, (∀ j : Fin 3, j.val < 2 - 1 → x j = 0) →
      c ^ 2 * ∑ j, x j ^ 2 ≤
        ∑ r ∈ Finset.univ.filter (fun r : Fin 3 => 2 - 1 ≤ r.val),
          (∑ j, V a b (Equiv.swap (Fin.castLE (by norm_num : 2 ≤ 3) (1 : Fin 2))
            ⟨2 - 1, by omega⟩ r) j * x j) ^ 2) : c ^ 2 ≤ 0 := by
  have := hi ![0, 1, 0] (by intro j hj; fin_cases j <;> simp_all)
  simp [Finset.sum_filter, Fin.sum_univ_three, V, Equiv.swap_apply_def] at this
  simpa using this

theorem dis : ¬ (type_of% @OMA.S_mo_264074.main) := by
  intro h
  obtain ⟨c, hc, h⟩ := h 3 3 2 le_rfl (by norm_num) (by norm_num)
  set t : ℝ := c / 4 with ht
  have ht0 : 0 < t := by positivity
  have hd : 0 < 1 + t ^ 2 := by positivity
  set a : ℝ := (1 - t ^ 2) / (1 + t ^ 2) with ha
  set b : ℝ := 2 * t / (1 + t ^ 2) with hb
  have hb0 : 0 < b := by positivity
  have hbc : b < c := by
    rw [hb, div_lt_iff₀ hd]; nlinarith [sq_nonneg t]
  have hab : a ^ 2 + b ^ 2 = 1 := by
    rw [ha, hb]; field_simp; ring
  obtain ⟨i, hi⟩ := h (A a b) 1 (V a b) s (by simp) (V_orth a b hab) s_anti s_nonneg s_pos rfl
    (hli a b hb0.ne') (hspan a b hb0.ne')
  fin_cases i
  · have := case0 a b c hi
    nlinarith
  · have := case1 a b c hi
    nlinarith

end OMA.P264074

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264074.main) := OMA.P264074.dis
