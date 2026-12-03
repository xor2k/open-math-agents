import OMAStatements.S_mo_42806
import Mathlib

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_42806.main := by
  intro n C
  let V : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (C : Set (Fin n → ℝ))
  let d : ℕ := Module.finrank ℝ V
  by_cases hd : d = 0
  · refine ⟨∅, Finset.empty_subset C, by simp, ?_⟩
    intro x x' α hα _ y hy
    have : Subsingleton V := Module.finrank_zero_iff.mp hd
    have hy0 : (⟨y, Submodule.subset_span hy⟩ : V) = 0 := Subsingleton.elim _ _
    have hy_eq : y = 0 := congr_arg Subtype.val hy0
    simp only [hy_eq, zero_dotProduct, sub_self, abs_zero]
    positivity
  · have : NeZero d := ⟨hd⟩
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    obtain ⟨s, hsC, hs_span, hs_li⟩ := exists_linearIndependent ℝ (C : Set (Fin n → ℝ))
    have hs_fin : s.Finite := C.finite_toSet.subset hsC
    let : Fintype s := hs_fin.fintype
    let b_s : Module.Basis s ℝ V :=
      (Module.Basis.span hs_li).map (LinearEquiv.ofEq _ _ (by simpa using hs_span))
    have hcard : Fintype.card s = d := (Module.finrank_eq_card_basis b_s).symm
    let e : Fin d ≃ s := (Fintype.equivFinOfCardEq hcard).symm
    let B₀ : Module.Basis (Fin d) ℝ V := b_s.reindex e.symm
    have hB₀_mem : ∀ i : Fin d, (B₀ i : Fin n → ℝ) ∈ C := by
      intro i
      have : (B₀ i : Fin n → ℝ) = (e i : Fin n → ℝ) := by
        simp [B₀, b_s]
      rw [this]
      exact hsC (e i).2
    let toV : C → V := fun y => ⟨y.1, Submodule.subset_span y.2⟩
    let M : (Fin d → C) → Matrix (Fin d) (Fin d) ℝ :=
      fun v i j => B₀.repr (toV (v i)) j
    let f : (Fin d → C) → ℝ := fun v => |(M v).det|
    let v₀ : Fin d → C := fun i => ⟨(B₀ i : Fin n → ℝ), hB₀_mem i⟩
    have : Nonempty (Fin d → C) := ⟨v₀⟩
    obtain ⟨v_max, _, hv_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin d → C)) f Finset.univ_nonempty
    have hM_v₀ : M v₀ = 1 := by
      ext i j
      simp [M, v₀, toV, Matrix.one_apply, Finsupp.single_apply]
    have hf_pos : 0 < f v_max := by
      have h1 : f v₀ = 1 := by simp [f, hM_v₀]
      linarith [hv_max v₀ (Finset.mem_univ v₀)]
    have hdet_ne : (M v_max).det ≠ 0 := by
      intro h0
      simp [f, h0] at hf_pos
    have hv_li : LinearIndependent ℝ (fun i => toV (v_max i)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hsum : (∑ i, c i • M v_max i) = 0 := by
        ext k
        have h1 := congr_arg (fun w : V => B₀.repr w k) hc
        simpa [M, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul] using h1
      have hdet0 : ((M v_max).updateRow j (∑ i, c i • M v_max i)).det = 0 := by
        rw [hsum]
        exact Matrix.det_eq_zero_of_row_eq_zero j (by simp)
      rw [Matrix.det_updateRow_sum] at hdet0
      exact (mul_eq_zero.mp hdet0).resolve_right hdet_ne
    let B_max : Module.Basis (Fin d) ℝ V :=
      basisOfLinearIndependentOfCardEqFinrank hv_li (Fintype.card_fin d)
    let I : Finset (Fin n → ℝ) := Finset.univ.image (fun i => (v_max i : Fin n → ℝ))
    refine ⟨I, ?_, ?_, ?_⟩
    · intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨i, _, rfl⟩ := hz
      exact (v_max i).2
    · exact Finset.card_image_le.trans_eq (Fintype.card_fin d)
    · intro x x' α hα hI y hy
      let yC : C := ⟨y, hy⟩
      have hy_repr : toV yC = ∑ i, B_max.repr (toV yC) i • toV (v_max i) := by
        simpa [B_max] using (B_max.sum_repr (toV yC)).symm
      have hcoeff_le : ∀ k : Fin d, |B_max.repr (toV yC) k| ≤ 1 := by
        intro k
        have hrow : (fun j => B₀.repr (toV yC) j) =
            ∑ i, B_max.repr (toV yC) i • M v_max i := by
          ext j
          have h1 := congr_arg (fun w : V => B₀.repr w j) hy_repr
          simpa [M, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul] using h1
        have hupd : M (Function.update v_max k yC) =
            (M v_max).updateRow k (fun j => B₀.repr (toV yC) j) := by
          ext i j
          by_cases hik : i = k
          · subst hik; simp [M, Matrix.updateRow]
          · simp [M, Matrix.updateRow, hik]
        have hdet_eq : (M (Function.update v_max k yC)).det =
            B_max.repr (toV yC) k * (M v_max).det := by
          rw [hupd, hrow, Matrix.det_updateRow_sum]
          simp
        have hmax := hv_max (Function.update v_max k yC) (Finset.mem_univ _)
        simp only [f, hdet_eq, abs_mul] at hmax
        exact le_of_mul_le_mul_right (by linarith) hf_pos
      have hy_eq : y = ∑ i, B_max.repr (toV yC) i • (v_max i : Fin n → ℝ) := by
        have := congr_arg Subtype.val hy_repr
        simpa [toV] using this
      calc |y ⬝ᵥ x - y ⬝ᵥ x'|
        _ = |y ⬝ᵥ (x - x')| := by rw [dotProduct_sub]
        _ = |∑ i, B_max.repr (toV yC) i * ((v_max i : Fin n → ℝ) ⬝ᵥ (x - x'))| := by
            rw [hy_eq, sum_dotProduct]
            simp_rw [smul_dotProduct, smul_eq_mul]
        _ ≤ ∑ i, |B_max.repr (toV yC) i * ((v_max i : Fin n → ℝ) ⬝ᵥ (x - x'))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |B_max.repr (toV yC) i| * |(v_max i : Fin n → ℝ) ⬝ᵥ x - (v_max i : Fin n → ℝ) ⬝ᵥ x'| := by
            simp_rw [abs_mul, dotProduct_sub]
        _ ≤ ∑ _i : Fin d, 1 * α := by
            refine Finset.sum_le_sum fun i _ => ?_
            refine mul_le_mul (hcoeff_le i) ?_ (abs_nonneg _) zero_le_one
            exact hI (v_max i : Fin n → ℝ) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        _ = (d : ℝ) * α := by simp
