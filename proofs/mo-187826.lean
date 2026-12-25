import OMAStatements.S_mo_187826
import Mathlib

namespace OMA.P_mo_187826

open OMA.S_mo_187826

lemma two_eq_zero_mv {n : ℕ} : (2 : MvPolynomial (Fin n) (ZMod 2)) = 0 := by
  rw [← map_ofNat (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin n) (ZMod 2)) 2,
    show (2 : ZMod 2) = 0 by decide, map_zero]

lemma add_self_mv {n : ℕ} (P : MvPolynomial (Fin n) (ZMod 2)) : P + P = 0 := by
  rw [← two_mul, two_eq_zero_mv, zero_mul]

lemma add_sq_char2 {n : ℕ} (P Q : MvPolynomial (Fin n) (ZMod 2)) :
    (P + Q) ^ 2 = P ^ 2 + Q ^ 2 := by
  calc (P + Q) ^ 2 = P ^ 2 + Q ^ 2 + 2 * (P * Q) := by ring
    _ = P ^ 2 + Q ^ 2 := by rw [two_eq_zero_mv, zero_mul, add_zero]

lemma totalSq_X {n : ℕ} (i : Fin n) :
    totalSq n (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.X i ^ 2 := by
  simp [totalSq]

lemma isHom_X {n : ℕ} (i : Fin n) :
    (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)).IsHomogeneous 1 :=
  MvPolynomial.isHomogeneous_X (ZMod 2) i

end OMA.P_mo_187826

open OMA.P_mo_187826 OMA.S_mo_187826 in
theorem OMA.solution : type_of% @OMA.S_mo_187826.main := by
  intro n i
  have hbu2_c1 : totalSq 2 (MvPolynomial.X 0 + MvPolynomial.X 1) =
      (MvPolynomial.X 0 + MvPolynomial.X 1) + (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 := by
    rw [map_add, totalSq_X, totalSq_X, add_sq_char2]; ring
  have hbu2_c2 : totalSq 2 (MvPolynomial.X 0 * MvPolynomial.X 1) =
      MvPolynomial.X 0 * MvPolynomial.X 1 +
      (MvPolynomial.X 0 + MvPolynomial.X 1) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
      (MvPolynomial.X 0 * MvPolynomial.X 1) ^ 2 := by
    rw [map_mul, totalSq_X, totalSq_X]; ring
  have h2_c2 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)).IsHomogeneous 2 :=
    (isHom_X 0).mul (isHom_X 1)
  have h2_c1c2 : ((MvPolynomial.X 0 + MvPolynomial.X 1) *
      (MvPolynomial.X 0 * MvPolynomial.X 1) : MvPolynomial (Fin 2) (ZMod 2)).IsHomogeneous 3 :=
    ((isHom_X 0).add (isHom_X 1)).mul h2_c2
  have h2_c2sq : ((MvPolynomial.X 0 * MvPolynomial.X 1) ^ 2 :
      MvPolynomial (Fin 2) (ZMod 2)).IsHomogeneous 4 := by
    rw [sq]; exact h2_c2.mul h2_c2
  have hbu2_h2 : homPart 2 (totalSq 2 (MvPolynomial.X 0 * MvPolynomial.X 1)) =
      MvPolynomial.X 0 * MvPolynomial.X 1 := by
    rw [hbu2_c2, homPart, map_add, map_add,
      MvPolynomial.homogeneousComponent_of_mem h2_c2,
      MvPolynomial.homogeneousComponent_of_mem h2_c1c2,
      MvPolynomial.homogeneousComponent_of_mem h2_c2sq]
    simp
  have hbu2_h3 : homPart 3 (totalSq 2 (MvPolynomial.X 0 * MvPolynomial.X 1)) =
      (MvPolynomial.X 0 + MvPolynomial.X 1) * (MvPolynomial.X 0 * MvPolynomial.X 1) := by
    rw [hbu2_c2, homPart, map_add, map_add,
      MvPolynomial.homogeneousComponent_of_mem h2_c2,
      MvPolynomial.homogeneousComponent_of_mem h2_c1c2,
      MvPolynomial.homogeneousComponent_of_mem h2_c2sq]
    simp
  have hbu2_h4 : homPart 4 (totalSq 2 (MvPolynomial.X 0 * MvPolynomial.X 1)) =
      (MvPolynomial.X 0 * MvPolynomial.X 1) ^ 2 := by
    rw [hbu2_c2, homPart, map_add, map_add,
      MvPolynomial.homogeneousComponent_of_mem h2_c2,
      MvPolynomial.homogeneousComponent_of_mem h2_c1c2,
      MvPolynomial.homogeneousComponent_of_mem h2_c2sq]
    simp
  -- BU(3)
  let y0 : MvPolynomial (Fin 3) (ZMod 2) := MvPolynomial.X 0
  let y1 : MvPolynomial (Fin 3) (ZMod 2) := MvPolynomial.X 1
  let y2 : MvPolynomial (Fin 3) (ZMod 2) := MvPolynomial.X 2
  let d1 := y0 + y1 + y2
  let d2 := y0 * y1 + y1 * y2 + y2 * y0
  let d3 := y0 * y1 * y2
  have hbu3_d1 : totalSq 3 d1 = d1 + d1 ^ 2 := by
    simp only [d1, y0, y1, y2, map_add, totalSq_X, add_sq_char2]; ring
  have hbu3_d2 : totalSq 3 d2 = d2 + (d1 * d2 + d3) + d2 ^ 2 := by
    simp only [d1, d2, d3, y0, y1, y2, map_add, map_mul, totalSq_X, add_sq_char2]
    have hrew :
        ((MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2) * (MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2) +
          (MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2) * (MvPolynomial.X 2 + MvPolynomial.X 2 ^ 2) +
          (MvPolynomial.X 2 + MvPolynomial.X 2 ^ 2) * (MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2) :
            MvPolynomial (Fin 3) (ZMod 2)) =
        ((MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 * MvPolynomial.X 2 +
            MvPolynomial.X 2 * MvPolynomial.X 0) +
          ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) *
            (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 * MvPolynomial.X 2 +
              MvPolynomial.X 2 * MvPolynomial.X 0) +
            MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) +
          ((MvPolynomial.X 0 * MvPolynomial.X 1) ^ 2 +
            (MvPolynomial.X 1 * MvPolynomial.X 2) ^ 2 +
            (MvPolynomial.X 2 * MvPolynomial.X 0) ^ 2)) -
        2 * (2 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) := by
      ring
    rw [hrew, two_eq_zero_mv, zero_mul, sub_zero]
  have hbu3_d3 : totalSq 3 d3 = d3 + d1 * d3 + d2 * d3 + d3 ^ 2 := by
    simp only [d1, d2, d3, y0, y1, y2, map_mul, totalSq_X]; ring
  have hd1_hom : d1.IsHomogeneous 1 := ((isHom_X 0).add (isHom_X 1)).add (isHom_X 2)
  have hd2_hom : d2.IsHomogeneous 2 :=
    (((isHom_X 0).mul (isHom_X 1)).add ((isHom_X 1).mul (isHom_X 2))).add ((isHom_X 2).mul (isHom_X 0))
  have hd3_hom : d3.IsHomogeneous 3 := ((isHom_X 0).mul (isHom_X 1)).mul (isHom_X 2)
  have hd1d2d3_hom : (d1 * d2 + d3).IsHomogeneous 3 := (hd1_hom.mul hd2_hom).add hd3_hom
  have hd2sq_hom : (d2 ^ 2).IsHomogeneous 4 := by rw [sq]; exact hd2_hom.mul hd2_hom
  have hd1d3_hom : (d1 * d3).IsHomogeneous 4 := hd1_hom.mul hd3_hom
  have hd2d3_hom : (d2 * d3).IsHomogeneous 5 := hd2_hom.mul hd3_hom
  have hd3sq_hom : (d3 ^ 2).IsHomogeneous 6 := by rw [sq]; exact hd3_hom.mul hd3_hom
  refine ⟨⟨hbu2_c1, hbu2_c2, hbu2_h2, hbu2_h3, hbu2_h4, by rw [hbu2_h3, add_self_mv]⟩,
    ⟨hbu3_d1, hbu3_d2, hbu3_d3, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hbu3_d2, homPart, map_add, map_add,
      MvPolynomial.homogeneousComponent_of_mem hd2_hom,
      MvPolynomial.homogeneousComponent_of_mem hd1d2d3_hom,
      MvPolynomial.homogeneousComponent_of_mem hd2sq_hom]
    simp [d1, d2, d3, y0, y1, y2]
  · rw [hbu3_d3, homPart, map_add, map_add, map_add,
      MvPolynomial.homogeneousComponent_of_mem hd3_hom,
      MvPolynomial.homogeneousComponent_of_mem hd1d3_hom,
      MvPolynomial.homogeneousComponent_of_mem hd2d3_hom,
      MvPolynomial.homogeneousComponent_of_mem hd3sq_hom]
    simp [d1, d2, d3, y0, y1, y2]
  · rw [hbu3_d3, homPart, map_add, map_add, map_add,
      MvPolynomial.homogeneousComponent_of_mem hd3_hom,
      MvPolynomial.homogeneousComponent_of_mem hd1d3_hom,
      MvPolynomial.homogeneousComponent_of_mem hd2d3_hom,
      MvPolynomial.homogeneousComponent_of_mem hd3sq_hom]
    simp [d1, d2, d3, y0, y1, y2]
  · rw [map_sum]
    have hsq_sum : ∀ s : Finset (Fin n),
        (∑ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2))) ^ 2 =
        ∑ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2)) ^ 2 := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, add_sq_char2, ih, Finset.sum_insert ha]
    simp_rw [totalSq_X]
    rw [Finset.sum_add_distrib, ← hsq_sum]
  · rw [totalSq_X, map_add, map_pow, totalSq_X, add_sq_char2]
    calc (MvPolynomial.X i + MvPolynomial.X i ^ 2) +
          (MvPolynomial.X i ^ 2 + (MvPolynomial.X i ^ 2) ^ 2)
        = MvPolynomial.X i + (MvPolynomial.X i ^ 2 + MvPolynomial.X i ^ 2) +
          MvPolynomial.X i ^ 4 := by ring
      _ = MvPolynomial.X i + MvPolynomial.X i ^ 4 := by rw [add_self_mv, add_zero]
