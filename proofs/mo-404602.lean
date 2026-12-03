import OMAStatements.S_mo_404602
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404602.main := by
  intro X hpm h0 horth
  have h01 := horth 0 1 (by decide)
  have h02 := horth 0 2 (by decide)
  have h03 := horth 0 3 (by decide)
  have h12 := horth 1 2 (by decide)
  have h13 := horth 1 3 (by decide)
  have h23 := horth 2 3 (by decide)
  simp only [Fin.sum_univ_four] at h01 h02 h03 h12 h13 h23
  have p := hpm
  have hX : X = ![![1, X 0 1, X 0 2, X 0 3], ![1, X 1 1, X 1 2, X 1 3],
      ![1, X 2 1, X 2 2, X 2 3], ![1, X 3 1, X 3 2, X 3 3]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [h0]
  have a01 := hpm 0 1
  have a02 := hpm 0 2
  have a03 := hpm 0 3
  have a11 := hpm 1 1
  have a12 := hpm 1 2
  have a13 := hpm 1 3
  have a21 := hpm 2 1
  have a22 := hpm 2 2
  have a23 := hpm 2 3
  have a31 := hpm 3 1
  have a32 := hpm 3 2
  have a33 := hpm 3 3
  rw [hX] at h01 h02 h03 h12 h13 h23 ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0] at h01 h02 h03 h12 h13 h23
  generalize X 0 1 = x01 at *
  generalize X 0 2 = x02 at *
  generalize X 0 3 = x03 at *
  generalize X 1 1 = x11 at *
  generalize X 1 2 = x12 at *
  generalize X 1 3 = x13 at *
  generalize X 2 1 = x21 at *
  generalize X 2 2 = x22 at *
  generalize X 2 3 = x23 at *
  generalize X 3 1 = x31 at *
  generalize X 3 2 = x32 at *
  generalize X 3 3 = x33 at *
  rcases a01 with rfl | rfl <;> rcases a02 with rfl | rfl <;> rcases a03 with rfl | rfl <;>
  rcases a11 with rfl | rfl <;> rcases a12 with rfl | rfl <;> rcases a13 with rfl | rfl <;>
  (try (norm_num at h01; done)) <;> (try (norm_num at h02; done)) <;> (try (norm_num at h03; done)) <;>
  (try (norm_num at h12; done)) <;> (try (norm_num at h13; done)) <;>
  rcases a21 with rfl | rfl <;> rcases a22 with rfl | rfl <;> rcases a23 with rfl | rfl <;>
  (try (norm_num at h02; done)) <;> (try (norm_num at h12; done)) <;> (try (norm_num at h23; done)) <;>
  rcases a31 with rfl | rfl <;> rcases a32 with rfl | rfl <;> rcases a33 with rfl | rfl <;>
  (try (norm_num at h03; done)) <;> (try (norm_num at h13; done)) <;> (try (norm_num at h23; done)) <;>
  first
  | (left; decide)
  | (right; decide)
