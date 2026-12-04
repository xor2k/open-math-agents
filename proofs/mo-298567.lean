import OMAStatements.S_mo_298567

open OMA.S_mo_298567
open scoped Quaternion BigOperators

private lemma quaternion_norm (r x y z : ℝ) :
    Quaternion.normSq (QuaternionAlgebra.mk r x y z : ℍ[ℝ]) =
      r^2 + x^2 + y^2 + z^2 := by
  erw [Quaternion.normSq_def, QuaternionAlgebra.re_mul,
    QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  ring

private noncomputable def qI : SU2 :=
  ⟨QuaternionAlgebra.mk (3 / 5) (4 / 5) 0 0, by
    norm_num [quaternion_norm]⟩

private noncomputable def qK : SU2 :=
  ⟨QuaternionAlgebra.mk (3 / 5) 0 0 (4 / 5), by
    norm_num [quaternion_norm]⟩

private def qOne : SU2 :=
  ⟨1, map_one Quaternion.normSq⟩

private lemma adj_zero (q : SU2) : adjointCoordinates q 0 = 0 := by
  have h : imaginaryQuaternion 0 = 0 := rfl
  rw [adjointCoordinates, h, mul_zero, zero_mul]
  funext i
  fin_cases i <;> rfl

private lemma adj_rotations :
    adjointCoordinates qI ![0, 1, 0] = ![0, -7 / 25, 24 / 25] ∧
    adjointCoordinates qK ![1, 0, 0] = ![-7 / 25, 24 / 25, 0] := by
  constructor <;> (funext i; fin_cases i) <;>
    norm_num [adjointCoordinates, imaginaryQuaternion, imaginaryCoordinates,
      qI, qK, Matrix.cons_val_two] <;>
    (repeat first
    | erw [QuaternionAlgebra.re_mul]
    | erw [QuaternionAlgebra.imI_mul]
    | erw [QuaternionAlgebra.imJ_mul]
    | erw [QuaternionAlgebra.imK_mul]
    | erw [QuaternionAlgebra.re_star]
    | erw [QuaternionAlgebra.imI_star]
    | erw [QuaternionAlgebra.imJ_star]
    | erw [QuaternionAlgebra.imK_star]) <;> norm_num

private lemma equal_of_metric (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : (2 * a)^2 * (-7 / 25) * (-7 / 25) +
      (2 * b)^2 * (24 / 25) * (24 / 25) = (2 * a)^2) :
    a = b := by
  have hs : a^2 = b^2 := by nlinarith only [h]
  have hp : (a - b) * (a + b) = 0 := by nlinarith only [hs]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (ne_of_gt (add_pos ha hb)))

private lemma circle_equal (A B : Fin 3 → ℝ)
    (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i)
    (h : Preserves A B (rightAction qI)) : A 1 = A 2 ∧ B 1 = B 2 := by
  constructor
  · apply equal_of_metric _ _ (hA 1) (hA 2)
    simpa [rightAction, metric, Fin.sum_univ_three, adj_rotations.1, adj_zero] using
      h.1 (qOne, qOne) (![0, 1, 0], 0) (![0, 1, 0], 0)
  · apply equal_of_metric _ _ (hB 1) (hB 2)
    simpa [rightAction, metric, Fin.sum_univ_three, adj_rotations.1, adj_zero] using
      h.1 (qOne, qOne) (0, ![0, 1, 0]) (0, ![0, 1, 0])

private lemma second_equal (A B : Fin 3 → ℝ)
    (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i)
    (h : Preserves A B (rightAction qK)) : A 0 = A 1 ∧ B 0 = B 1 := by
  constructor
  · apply equal_of_metric _ _ (hA 0) (hA 1)
    simpa [rightAction, metric, Fin.sum_univ_three, adj_rotations.2, adj_zero] using
      h.1 (qOne, qOne) (![1, 0, 0], 0) (![1, 0, 0], 0)
  · apply equal_of_metric _ _ (hB 0) (hB 1)
    simpa [rightAction, metric, Fin.sum_univ_three, adj_rotations.2, adj_zero] using
      h.1 (qOne, qOne) (0, ![1, 0, 0]) (0, ![1, 0, 0])

theorem OMA.solution : type_of% @OMA.S_mo_298567.main := by
  intro A B hA hB
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · intro h
    exact circle_equal A B hA hB (h qI ⟨rfl, rfl⟩)
  · intro h
    obtain ⟨hA12, hB12⟩ := circle_equal A B hA hB (h qI)
    obtain ⟨hA01, hB01⟩ := second_equal A B hA hB (h qK)
    exact ⟨⟨hA01, hA12⟩, ⟨hB01, hB12⟩⟩
