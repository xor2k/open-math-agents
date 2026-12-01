import OMAStatements.S_mo_376523

open OMA.S_mo_376523
open scoped BigOperators

noncomputable section

private def negativeBit (a : ℝˣ) : ZMod 2 :=
  if (a : ℝ) < 0 then 1 else 0

private theorem negativeBit_mul (a b : ℝˣ) :
    negativeBit (a * b) = negativeBit a + negativeBit b := by
  rcases lt_or_gt_of_ne a.ne_zero with ha | ha <;>
    rcases lt_or_gt_of_ne b.ne_zero with hb | hb
  · have h : (1 : ZMod 2) + 1 = 0 := by decide
    simp [negativeBit, ha, hb, (mul_pos_of_neg_of_neg ha hb).not_gt, h]
  · simp [negativeBit, ha, hb.not_gt, mul_neg_of_neg_of_pos ha hb]
  · simp [negativeBit, ha.not_gt, hb, mul_neg_of_pos_of_neg ha hb]
  · simp [negativeBit, ha.not_gt, hb.not_gt, (mul_pos ha hb).not_gt]

private def signProduct {n : ℕ} (v : Fin n → ℝˣ) : ZMod 2 :=
  ∏ i, negativeBit (v i)

private theorem signProduct_update {n : ℕ} (v : Fin n → ℝˣ) (i : Fin n) (a : ℝˣ) :
    signProduct (Function.update v i a) =
      negativeBit a * ∏ j ∈ Finset.univ \ {i}, negativeBit (v j) := by
  unfold signProduct
  change (∏ j, (negativeBit ∘ Function.update v i a) j) = _
  rw [Function.comp_update, Finset.prod_update_of_mem (Finset.mem_univ i)]
  rfl

private theorem signProduct_steinberg {n : ℕ} (v : Fin n → ℝˣ) (i j : Fin n)
    (h : (v i : ℝ) + (v j : ℝ) = 1) : signProduct v = 0 := by
  have hex : ∃ t : Fin n, ¬ (v t : ℝ) < 0 := by
    by_cases hi : (v i : ℝ) < 0
    · exact ⟨j, by linarith⟩
    · exact ⟨i, hi⟩
  obtain ⟨t, ht⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [negativeBit, ht])

private theorem signProduct_kills_relations (n : ℕ) :
    relations n ℝ ≤ (FreeAbelianGroup.lift (@signProduct n)).ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  change FreeAbelianGroup.lift (@signProduct n) x = 0
  cases hx with
  | multilinear v i a b =>
      simp only [map_sub, FreeAbelianGroup.lift_apply_of, signProduct_update,
        negativeBit_mul, add_mul, add_sub_cancel_left, sub_self]
  | steinberg v i j _ h =>
      rw [FreeAbelianGroup.lift_apply_of, signProduct_steinberg v i j h]

private def symbol {n : ℕ} {K : Type} [Field K] (v : Fin n → Kˣ) : Milnor n K :=
  classOf (FreeAbelianGroup.of v)

-- The product of the indicators of negativity detects the all-minus-one symbol.
private theorem real_symbol_ne_zero (n : ℕ) :
    symbol (fun _ : Fin n => (-1 : ℝˣ)) ≠ 0 := by
  intro h
  have hm := (QuotientAddGroup.eq_zero_iff (FreeAbelianGroup.of
    (fun _ : Fin n => (-1 : ℝˣ)))).mp h
  have hz : FreeAbelianGroup.lift (@signProduct n)
      (FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℝˣ))) = 0 :=
    signProduct_kills_relations n hm
  rw [FreeAbelianGroup.lift_apply_of] at hz
  simp [signProduct, negativeBit] at hz

private theorem symbol_update_mul {n : ℕ} {K : Type} [Field K]
    (v : Fin n → Kˣ) (i : Fin n) (a b : Kˣ) :
    symbol (Function.update v i (a * b)) =
      symbol (Function.update v i a) + symbol (Function.update v i b) := by
  have h := (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure (Relation.multilinear v i a b) :
      _ ∈ relations n K)
  change classOf (_ - _ - _) = 0 at h
  simp only [map_sub] at h
  apply sub_eq_zero.mp
  rw [← sub_sub]
  exact h

private theorem symbol_eq_zero_of_one {n : ℕ} {K : Type} [Field K]
    (v : Fin n → Kˣ) (i : Fin n) (h : v i = 1) : symbol v = 0 := by
  have hm := symbol_update_mul v i 1 1
  rw [one_mul, ← h, Function.update_eq_self] at hm
  exact (add_left_cancel (show symbol v + 0 = symbol v + symbol v by
    rw [add_zero, ← hm])).symm

-- Over the complex numbers, expand the square of the imaginary unit in one coordinate
-- and combine the two resulting copies as the square of minus one in another coordinate.
private theorem complex_symbol_eq_zero (n : ℕ) (hn : 2 ≤ n) :
    symbol (fun _ : Fin n => (-1 : ℂˣ)) = 0 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : j ≠ i := by
    intro h
    have := congrArg Fin.val h
    change 1 = 0 at this
    omega
  let v : Fin n → ℂˣ := fun _ => -1
  let u := Units.mk0 Complex.I Complex.I_ne_zero
  have hu : u * u = (-1 : ℂˣ) := by
    apply Units.ext
    exact Complex.I_mul_I
  let w := Function.update v i u
  have hwj : w j = (-1 : ℂˣ) := Function.update_of_ne hij u v
  have hw : symbol w + symbol w = 0 := by
    have h := symbol_update_mul w j (-1) (-1)
    rw [neg_mul_neg, one_mul, ← hwj, Function.update_eq_self] at h
    exact h.symm.trans (symbol_eq_zero_of_one _ j (Function.update_self _ _ _))
  have h := symbol_update_mul v i u u
  rw [hu, show (-1 : ℂˣ) = v i from rfl, Function.update_eq_self] at h
  exact h.trans hw

theorem OMA.solution : type_of% @OMA.S_mo_376523.main := by
  intro n hn h
  obtain ⟨A, _, _, e, natural⟩ := h ℝ
  let f : ℝ →ₐ[ℝ] ℂ := Algebra.ofId ℝ ℂ
  let x : Words n ℝ := FreeAbelianGroup.of (fun _ => -1)
  have hx : classOf (FreeAbelianGroup.map (fun v i => Units.map f.toMonoidHom (v i)) x) = 0 := by
    dsimp only [x]
    rw [FreeAbelianGroup.map_of_apply]
    change symbol (fun _ : Fin n => Units.map f.toMonoidHom (-1 : ℝˣ)) = 0
    have hu : Units.map f.toMonoidHom (-1 : ℝˣ) = (-1 : ℂˣ) := by
      apply Units.ext
      simp
    rw [hu]
    exact complex_symbol_eq_zero n hn
  have heq : f.comp (e ℝ (classOf x)) = f.comp (e ℝ (classOf (0 : Words n ℝ))) := by
    rw [← natural ℝ ℂ f x, ← natural ℝ ℂ f 0, hx]
    simp only [map_zero]
  have hclass : classOf x = classOf (0 : Words n ℝ) :=
    (e ℝ).injective (AlgHom.ext fun a => f.injective (DFunLike.congr_fun heq a))
  exact real_symbol_ne_zero n (hclass.trans (map_zero _))
