import OMAStatements.S_mo_327638

open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327638.main) := by
  intro h
  have hderiv (n : ℕ) : iteratedDeriv n (id : ℝ → ℝ) 0 = if n = 1 then 1 else 0 := by
    change iteratedDeriv n (fun x : ℝ => x) 0 = _
    simpa using (iteratedDeriv_fun_pow_zero (𝕜 := ℝ) (n := n) (m := 1))
  -- At the lower terminal the noninteger orders vanish, and only order one contributes
  -- among the integer orders for the identity function.
  have hcaputo (t : ℝ) (ht : t ≠ 1) : OMA.S_mo_327638.caputo 0 id t 0 = 0 := by
    by_cases horder : t = (⌈t⌉₊ : ℝ)
    · have hceil : ⌈t⌉₊ ≠ 1 := by
        intro heq
        apply ht
        simpa [heq] using horder
      rw [OMA.S_mo_327638.caputo, if_pos horder, hderiv, if_neg hceil]
    · rw [OMA.S_mo_327638.caputo, if_neg horder, intervalIntegral.integral_same, zero_div]
  obtain ⟨C, hC⟩ := h id 0 0 le_rfl contDiff_id
  let x : ℝ := max 1 (C + 1)
  have hx : 0 < x := zero_lt_one.trans_le (le_max_left _ _)
  have hCx : C + 1 ≤ x := le_max_right _ _
  have hs : Summable (fun n : ℕ =>
      iteratedDeriv n (id : ℝ → ℝ) 0 * (x - 0)^n / (n.factorial : ℝ)) := by
    apply summable_of_ne_finset_zero (s := {1})
    intro n hn
    simp [hderiv, Finset.notMem_singleton.mp hn]
  have haz : (fun t : ℝ =>
      OMA.S_mo_327638.caputo 0 id t 0 / Real.Gamma (1 + t) * (x - 0)^t)
      =ᵐ[volume.restrict (Ici 0)] (fun _ => 0) := by
    filter_upwards [(volume.restrict (Ici (0 : ℝ))).ae_ne (1 : ℝ)] with t ht
    simp [hcaputo t ht]
  have hbound := hC x hx hs (Integrable.congr (integrable_zero _ _ _) haz.symm)
  rw [integral_congr_ae haz, integral_zero, sub_zero, id_eq, abs_of_pos hx] at hbound
  linarith
