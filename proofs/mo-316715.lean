import OMAStatements.S_mo_316715
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_316715

@[simp] lemma fl_inl (x y : ℂ) (i : ℕ) :
    (Sum.inl (x, y) : Plane) ∈ fixedLine i ↔ y = i * x + (i : ℂ)^2 := Iff.rfl
@[simp] lemma fl_inr (d : Option ℂ) (i : ℕ) :
    (Sum.inr d : Plane) ∈ fixedLine i ↔ d = some (i : ℂ) := Iff.rfl
@[simp] lemma mv_inl (x y t : ℂ) :
    (Sum.inl (x, y) : Plane) ∈ moving t ↔ x = 2 * t - 1 := Iff.rfl
@[simp] lemma mv_inr (d : Option ℂ) (t : ℂ) :
    (Sum.inr d : Plane) ∈ moving t ↔ d = none := Iff.rfl
@[simp] lemma fx (p : Plane) : p ∈ fixed ↔ ∃ i : ℕ, i < 7 ∧ p ∈ fixedLine i := Iff.rfl

end OMA_Helpers

open OMA.S_mo_316715 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_316715.main := by
  refine ⟨?_, by simp, by norm_num, ?_⟩
  · intro p i j k hi hj hk
    rcases p with ⟨x, y⟩ | d
    · rw [fl_inl] at hi hj hk
      by_contra h
      push_neg at h
      obtain ⟨h1, h2, h3⟩ := h
      have e1 : ((i:ℂ) - j) * (x + i + j) = 0 := by linear_combination hj - hi
      have e2 : ((i:ℂ) - k) * (x + i + k) = 0 := by linear_combination hk - hi
      have n1 : (i:ℂ) - j ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast h1
      have n2 : (i:ℂ) - k ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast h2
      have a1 := (mul_eq_zero.mp e1).resolve_left n1
      have a2 := (mul_eq_zero.mp e2).resolve_left n2
      have : (j:ℂ) = k := by linear_combination a1 - a2
      exact h3 (by exact_mod_cast this)
    · rw [fl_inr] at hi hj hk
      subst hi
      simp at hj
      left; exact_mod_cast hj
  · intro χ b hfin hmov hun hcompl heul
    have key : ∀ t, euler b t = 4 - χ fixed + χ (fixed ∩ moving t) := by
      intro t
      have := hun t; have := hcompl t; have := heul t; have := hmov t
      linarith
    have h0 : χ (fixed ∩ moving 0) = 6 := by
      have : fixed ∩ moving 0 = ((({Sum.inl (-1, 0), Sum.inl (-1, 2), Sum.inl (-1, 6),
          Sum.inl (-1, 12), Sum.inl (-1, 20), Sum.inl (-1, 30)} : Finset Plane)) : Set Plane) := by
        ext p
        rcases p with ⟨x, y⟩ | d
        · simp only [fx, fl_inl, mv_inl, Set.mem_inter_iff, Finset.coe_insert,
            Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨i, hi, hy⟩, hx⟩
            have hx' : x = -1 := by rw [hx]; ring
            subst hx'
            interval_cases i <;> norm_num at hy <;> simp [hy] <;> norm_num
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨0, by norm_num, by norm_num⟩, by norm_num⟩
            · exact ⟨⟨2, by norm_num, by norm_num⟩, by norm_num⟩
            · exact ⟨⟨3, by norm_num, by norm_num⟩, by norm_num⟩
            · exact ⟨⟨4, by norm_num, by norm_num⟩, by norm_num⟩
            · exact ⟨⟨5, by norm_num, by norm_num⟩, by norm_num⟩
            · exact ⟨⟨6, by norm_num, by norm_num⟩, by norm_num⟩
        · simp
          rintro x - rfl
          simp
      rw [this, hfin]
      simp [Finset.card_insert_of_notMem]
    have h1 : χ (fixed ∩ moving (1/2)) = 7 := by
      have : fixed ∩ moving (1/2) = ((({Sum.inl (0, 0), Sum.inl (0, 1), Sum.inl (0, 4),
          Sum.inl (0, 9), Sum.inl (0, 16), Sum.inl (0, 25), Sum.inl (0, 36)} : Finset Plane)) : Set Plane) := by
        ext p
        rcases p with ⟨x, y⟩ | d
        · simp only [fx, fl_inl, mv_inl, Set.mem_inter_iff, Finset.coe_insert,
            Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨i, hi, hy⟩, hx⟩
            have hx' : x = 0 := by rw [hx]; ring
            subst hx'
            interval_cases i <;> norm_num at hy <;> simp [hy] <;> norm_num
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨0, by norm_num, by norm_num⟩, by norm_num⟩
            · exact ⟨⟨1, by norm_num, by norm_num⟩, by norm_num⟩
            · exact ⟨⟨2, by norm_num, by norm_num⟩, by norm_num⟩
            · exact ⟨⟨3, by norm_num, by norm_num⟩, by norm_num⟩
            · exact ⟨⟨4, by norm_num, by norm_num⟩, by norm_num⟩
            · exact ⟨⟨5, by norm_num, by norm_num⟩, by norm_num⟩
            · exact ⟨⟨6, by norm_num, by norm_num⟩, by norm_num⟩
        · simp
          rintro x - rfl
          simp
      rw [this, hfin]
      simp [Finset.card_insert_of_notMem]
    refine ⟨?_, ?_⟩
    · rw [key, key, h0, h1]; ring
    · intro h
      have e : euler b (1/2) = euler b 0 := by simp only [euler, h]
      rw [key, key, h0, h1] at e
      linarith
