import OMAStatements.S_mo_20171

open MeasureTheory Set

namespace OMA.S_mo_20171

private theorem simplex_subset_cells (m n : ℕ) :
    simplex m n ⊆ ⋃ a : Grid m n, cell a := by
  rintro x ⟨hx, hsum⟩
  have hfloor (i : Fin m) : (⌊x i⌋₊ : ℝ) ≤ x i := Nat.floor_le (hx i)
  have hsumFloor : ∑ i : Fin m, ⌊x i⌋₊ ≤ n := by
    have h : (∑ i : Fin m, (⌊x i⌋₊ : ℝ)) ≤ n :=
      (Finset.sum_le_sum fun i _ ↦ hfloor i).trans hsum
    exact_mod_cast h
  have hcoord (i : Fin m) : ⌊x i⌋₊ ≤ n :=
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le ⌊x j⌋₊) (Finset.mem_univ i)).trans hsumFloor
  let a : Grid m n := ⟨fun i ↦ ⟨⌊x i⌋₊, Nat.lt_succ_of_le (hcoord i)⟩, hsumFloor⟩
  exact mem_iUnion.mpr ⟨a, fun i _ ↦ ⟨hfloor i, Nat.lt_floor_add_one (x i)⟩⟩

private theorem cells_subset_simplex (m n : ℕ) :
    (⋃ a : Grid m n, cell a) ⊆ simplex m ((n : ℝ) + m) := by
  intro x hx
  obtain ⟨a, ha⟩ := mem_iUnion.mp hx
  have hsum : ∑ i, anchor a i ≤ (n : ℝ) := by
    change (∑ i, ((a.val i : ℕ) : ℝ)) ≤ (n : ℝ)
    exact_mod_cast a.property
  refine ⟨fun i ↦ (Nat.cast_nonneg (a.val i : ℕ)).trans (ha i (mem_univ i)).1, ?_⟩
  calc
    ∑ i, x i ≤ ∑ i, (anchor a i + 1) :=
      Finset.sum_le_sum fun i _ ↦ (ha i (mem_univ i)).2.le
    _ = (∑ i, anchor a i) + (m : ℝ) := by simp [Finset.sum_add_distrib]
    _ ≤ (n : ℝ) + m := add_le_add_left hsum _

private theorem pairwise_disjoint_cells (m n : ℕ) :
    Pairwise (fun a b : Grid m n ↦ Disjoint (cell a) (cell b)) := by
  have floor_eq (a : Grid m n) {x : Fin m → ℝ} (hx : x ∈ cell a) (i : Fin m) :
      ⌊x i⌋₊ = (a.val i : ℕ) := by
    have hi := hx i (mem_univ i)
    exact (Nat.floor_eq_iff ((Nat.cast_nonneg (a.val i : ℕ)).trans hi.1)).2 hi
  intro a b hab
  refine disjoint_left.mpr fun x hxa hxb ↦ hab ?_
  apply Subtype.ext
  funext i
  exact Fin.ext ((floor_eq a hxa i).symm.trans (floor_eq b hxb i))

private theorem measurableSet_cell {m n : ℕ} (a : Grid m n) : MeasurableSet (cell a) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private theorem volume_cell {m n : ℕ} (a : Grid m n) : volume (cell a) = 1 := by
  rw [cell, Real.volume_pi_Ico]
  simp

end OMA.S_mo_20171

open OMA.S_mo_20171 in
theorem OMA.solution : type_of% @OMA.S_mo_20171.main := by
  classical
  intro m n g L hg hosc f S M
  have hf : Measurable f := hg.exp.ennreal_ofReal
  have exp_le_mul {u v : ℝ} (h : u ≤ L + v) :
      ENNReal.ofReal (Real.exp u) ≤ M * ENNReal.ofReal (Real.exp v) := by
    dsimp only [M]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)
  have upper (a : Grid m n) : (∫⁻ x in cell a, f x) ≤ M * f (anchor a) := by
    calc
      (∫⁻ x in cell a, f x) ≤ ∫⁻ _ in cell a, M * f (anchor a) :=
        setLIntegral_mono' (measurableSet_cell a) fun x hx ↦ by
          have h := (abs_le.mp (hosc a x hx)).2
          exact exp_le_mul (by linarith only [h])
      _ = M * f (anchor a) := by rw [setLIntegral_const, volume_cell, mul_one]
  have lower (a : Grid m n) : f (anchor a) ≤ M * (∫⁻ x in cell a, f x) := by
    calc
      f (anchor a) = ∫⁻ _ in cell a, f (anchor a) := by
        rw [setLIntegral_const, volume_cell, mul_one]
      _ ≤ ∫⁻ x in cell a, M * f x :=
        setLIntegral_mono' (measurableSet_cell a) fun x hx ↦ by
          have h := (abs_le.mp (hosc a x hx)).1
          exact exp_le_mul (by linarith only [h])
      _ = M * (∫⁻ x in cell a, f x) := lintegral_const_mul M hf
  have partition : (∫⁻ x in ⋃ a : Grid m n, cell a, f x) =
      ∑ a : Grid m n, ∫⁻ x in cell a, f x := by
    rw [lintegral_iUnion measurableSet_cell (pairwise_disjoint_cells m n), tsum_fintype]
  constructor
  · calc
      (∫⁻ x in simplex m n, f x) ≤ ∫⁻ x in ⋃ a : Grid m n, cell a, f x :=
        lintegral_mono_set (simplex_subset_cells m n)
      _ = ∑ a : Grid m n, ∫⁻ x in cell a, f x := partition
      _ ≤ ∑ a : Grid m n, M * f (anchor a) := Finset.sum_le_sum fun a _ ↦ upper a
      _ = M * S := (Finset.mul_sum _ _ _).symm
  · calc
      S ≤ ∑ a : Grid m n, M * (∫⁻ x in cell a, f x) := Finset.sum_le_sum fun a _ ↦ lower a
      _ = M * (∫⁻ x in ⋃ a : Grid m n, cell a, f x) := by
        rw [← Finset.mul_sum, ← partition]
      _ ≤ M * (∫⁻ x in simplex m ((n : ℝ) + m), f x) := by
        gcongr
        exact cells_subset_simplex m n
