import OMAStatements.S_mo_135743
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_135743.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ M _ _ F d P hd hP
    refine ⟨fun k v hv => ?_, fun h k v hv => ⟨hd k v hv, ?_⟩, fun h k v hv h0 => ⟨hP k v hv, ?_⟩⟩
    · exact (F k).sub_mem hv ((F k).add_mem (hd k _ (hP k v hv)) (hP k _ (hd k v hv)))
    · exact LinearMap.congr_fun h v
    · have h1 := LinearMap.congr_fun h v
      simpa [h0] using h1
  · intro R _ L M N _ _ _ _ _ _ μ S₁ S₂ T Q
    refine ⟨fun h a ha b hb => ha b (h hb), fun h a ha b hb => ?_⟩
    rw [h b hb a, ha b hb, map_zero]
  · intro K _ a c d ha hd
    have hmul : ∀ a' c' d' b' e' f' : K, a' * b' = 1 → c' * b' + d' * e' = 0 → d' * f' = 1 →
        OMA.S_mo_135743.low2 a' c' d' * OMA.S_mo_135743.low2 b' e' f' = 1 := by
      intro a' c' d' b' e' f' h1 h2 h3
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j
      · change a' * b' + 0 * e' = 1; rw [h1, zero_mul, add_zero]
      · change a' * 0 + 0 * f' = 0; ring
      · change c' * b' + d' * e' = 0; exact h2
      · change c' * 0 + d' * f' = 1; rw [h3, mul_zero, zero_add]
    refine ⟨hmul _ _ _ _ _ _ (mul_inv_cancel₀ ha) (by field_simp; ring) (mul_inv_cancel₀ hd),
      hmul _ _ _ _ _ _ (inv_mul_cancel₀ ha) (by field_simp; ring) (inv_mul_cancel₀ hd), ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at hij)
  · intro R _ n A B
    refine ⟨fun i j hij => ?_, fun hA hB => ⟨fun i j hij => ?_, fun i j hij => ?_⟩⟩
    · exact Matrix.one_apply_ne (fun h => by subst h; exact lt_irrefl _ hij)
    · rw [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h : i.val < k.val
      · rw [hA i k h, zero_mul]
      · rw [hB k j (by omega), mul_zero]
