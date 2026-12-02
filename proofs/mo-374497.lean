import OMAStatements.S_mo_374497
import Mathlib

open scoped Padic
open Function

namespace OMA.H374497
open OMA.S_mo_374497

instance f3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩

lemma n3 : ‖(3 : PadicAlgCl 3)‖ = 1/3 := by
  have h : ((3:ℚ_[3]) : PadicAlgCl 3) = 3 := map_ofNat _ 3
  rw [← h, PadicAlgCl.norm_extends]
  have := Padic.norm_p (p := 3)
  norm_num at this ⊢; exact this

lemma n2 : ‖(2 : PadicAlgCl 3)‖ = 1 := by
  have h : ((2:ℚ_[3]) : PadicAlgCl 3) = 2 := map_ofNat _ 2
  rw [← h, PadicAlgCl.norm_extends]
  have := (Padic.norm_natCast_eq_one_iff (p := 3) (n := 2)).mpr (by norm_num)
  exact_mod_cast this

end OMA.H374497

open OMA.H374497 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374497.main) := by
  intro hm
  let a : ℕ → PadicAlgCl 3 := fun i => if i = 1 then 3 else if i = 3 then 1 else 0
  let f : PadicAlgCl 3 → PadicAlgCl 3 := fun x => 3 * x + x ^ 3
  have key := hm 3 ⊥ a f 1 ?_ ?_ ?_ ?_ ?_ ?_ 1 one_pos
  · obtain ⟨e⟩ := key
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : PadicAlgCl 3) (by norm_num : 0 < 2)
    have hy0 : y ≠ 0 := by rintro rfl; norm_num at hy
    have hny : ‖y‖ < 1 := by
      have : ‖y‖ ^ 2 = 1/3 := by rw [← norm_pow, hy, norm_neg, n3]
      nlinarith [norm_nonneg y]
    have mem : ∀ z : PadicAlgCl 3, z ^ 2 = -3 → ‖z‖ < 1 → z ∈ OMA.S_mo_374497.torsion 3 f 1 := by
      intro z hz hn
      refine ⟨hn, ?_, ?_⟩
      · simp only [Function.iterate_one, f]
        have : z ^ 3 = z * z ^ 2 := by ring
        rw [this, hz]; ring
      · simp only [Nat.sub_self, Function.iterate_zero, id]; rintro rfl; norm_num at hz
    have sub : ∀ u v : OMA.S_mo_374497.preFixed 3 f 1, u = v := by
      have z0 : ∀ u : OMA.S_mo_374497.preFixed 3 f 1, (u : PadicAlgCl 3) = 0 := by
        rintro ⟨x, hx1, hx2⟩
        simp only [Nat.sub_self, Function.iterate_one, Function.iterate_zero, id, f] at hx2
        have h : x * (2 + x ^ 2) = 0 := by linear_combination hx2
        rcases mul_eq_zero.mp h with h | h
        · exact h
        · exfalso
          have : ‖(2:PadicAlgCl 3)‖ ≤ max ‖2 + x^2‖ ‖x^2‖ := by
            have := (PadicAlgCl.isNonarchimedean 3) (2 + x^2) (-(x^2))
            simpa using this
          rw [h, n2, norm_zero, norm_pow] at this
          have : ‖x‖^2 < 1 := by nlinarith [norm_nonneg x]
          simp at *; linarith
      intro u v; exact Subtype.ext (by rw [z0, z0])
    have := sub (e ⟨y, mem y hy hny⟩) (e ⟨-y, mem (-y) (by rw [neg_sq, hy]) (by rwa [norm_neg])⟩)
    have := congrArg Subtype.val (e.injective this)
    simp only at this
    have : (2:PadicAlgCl 3) * y = 0 := by linear_combination this
    simp [hy0] at this
  · intro i; refine ⟨?_, ?_⟩
    · simp only [a]; split_ifs
      · exact IntermediateField.natCast_mem _ 3
      · exact IntermediateField.one_mem _
      · exact IntermediateField.zero_mem _
    · simp only [a]; split_ifs <;> norm_num [n3]
  · simp [a]
  · exact ⟨1, by simp [a], by norm_num [a, n3], by intro j hj; interval_cases j; simp [a]⟩
  · simp [a]
  · intro i hi; simp at hi; interval_cases i <;> norm_num [a, n3]
  · intro x _
    have hz : ∀ i ∉ Finset.range 4, a i * x ^ i = 0 := by
      intro i hi; simp at hi
      have h1 : i ≠ 1 := by omega
      have h3 : i ≠ 3 := by omega
      simp [a, h1, h3]
    have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) hz
    convert this using 1
    simp [Finset.sum_range_succ, a, f]
