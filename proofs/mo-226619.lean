import OMAStatements.S_mo_226619
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination

open scoped Matrix

namespace OMA.S_mo_226619.Helper

private lemma symm_cartan (n : ℕ) : (affineCartanA n).IsSymm := by
  ext i j
  have adj : (i = j + 1 ∨ i = j - 1) ↔ (j = i + 1 ∨ j = i - 1) := by
    constructor <;> rintro (h | h)
    · right; rw [h, add_sub_cancel_right]
    · left; rw [h, sub_add_cancel]
    · right; rw [h, add_sub_cancel_right]
    · left; rw [h, sub_add_cancel]
  simp only [Matrix.transpose_apply, affineCartanA, adj, eq_comm (a := j) (b := i)]

private lemma row {n : ℕ} (hn : 2 ≤ n) (v : ZMod (n + 1) → ℝ) (i : ZMod (n + 1)) :
    (affineCartanA n *ᵥ v) i = 2 * v i - v (i + 1) - v (i - 1) := by
  have small (k : ℕ) (hk : 0 < k) (hle : k ≤ 2) : (k : ZMod (n + 1)) ≠ 0 := by
    intro h
    have hv := ZMod.val_natCast_of_lt (show k < n + 1 by omega)
    rw [h, ZMod.val_zero] at hv
    omega
  have h1 : (1 : ZMod (n + 1)) ≠ 0 := by simpa using small 1 (by decide) (by decide)
  have h2 : (2 : ZMod (n + 1)) ≠ 0 := by simpa using small 2 (by decide) (by decide)
  have ha : i ≠ i + 1 := fun h => h1 (by linear_combination -h)
  have hb : i ≠ i - 1 := fun h => h1 (by linear_combination h)
  have hc : i + 1 ≠ i - 1 := fun h => h2 (by linear_combination h)
  have entry (j : ZMod (n + 1)) :
      affineCartanA n i j * v j =
        (if j = i then 2 * v j else 0) +
        (if j = i + 1 then -v j else 0) +
        (if j = i - 1 then -v j else 0) := by
    by_cases h : j = i
    · subst j; simp [affineCartanA, ha, hb]
    by_cases hp : j = i + 1
    · subst j; simp [affineCartanA, ha, ha.symm, hc]
    by_cases hm : j = i - 1
    · subst j; simp [affineCartanA, hb, hb.symm, hc.symm]
    simp [affineCartanA, h, Ne.symm h, hp, hm]
  simp only [Matrix.mulVec, dotProduct, entry, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, sub_eq_add_neg]

private lemma energy {n : ℕ} (hn : 2 ≤ n) (v : ZMod (n + 1) → ℝ) :
    dotProduct v (affineCartanA n *ᵥ v) = ∑ i : ZMod (n + 1), (v i - v (i + 1)) ^ 2 := by
  have shift : ∑ i, v i * (v i - v (i - 1)) = ∑ i, v (i + 1) * (v (i + 1) - v i) := by
    simpa using (Equiv.sum_comp (Equiv.addRight (1 : ZMod (n + 1)))
      (fun i => v i * (v i - v (i - 1)))).symm
  calc
    _ = (∑ i, v i * (v i - v (i + 1))) + ∑ i, v i * (v i - v (i - 1)) := by
      rw [dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [row hn]
      ring
    _ = _ := by
      rw [shift, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring

private lemma kernel {n : ℕ} (hn : 2 ≤ n) :
    LinearMap.ker (Matrix.toLin' (affineCartanA n)) =
      Submodule.span ℝ ({fun _ => (1 : ℝ)} : Set (ZMod (n + 1) → ℝ)) := by
  apply le_antisymm
  · intro v hv
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv
    have hz := (energy hn v).symm
    rw [hv, dotProduct_zero] at hz
    have step (i : ZMod (n + 1)) : v i = v (i + 1) := by
      have hs : (v i - v (i + 1)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hz i (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
    have hnat (k : ℕ) : v (k : ZMod (n + 1)) = v 0 := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, ← step, ih]
    refine Submodule.mem_span_singleton.mpr ⟨v 0, ?_⟩
    funext i
    simpa using (hnat i.val).symm
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    change (fun _ : ZMod (n + 1) => (1 : ℝ)) ∈ LinearMap.ker (Matrix.toLin' (affineCartanA n))
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    funext i
    rw [row hn]
    norm_num

end OMA.S_mo_226619.Helper

open OMA.S_mo_226619.Helper

theorem OMA.solution : type_of% @OMA.S_mo_226619.main := by
  intro n hn
  refine ⟨symm_cartan n, ?_, kernel hn, ?_⟩
  · intro v
    rw [energy hn]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rw [kernel hn]
    apply finrank_span_singleton
    intro h
    exact one_ne_zero (show (1 : ℝ) = 0 from congr_fun h 0)
