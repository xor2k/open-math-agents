import OMAStatements.S_mo_441200

open OMA.S_mo_441200

namespace OMA.Mo441200

/-- The oriented edges of the complete graph on six vertices, in the order of the basis. -/
private def edge : ℕ → Fin 6 × Fin 6
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (2, 1)
  | 4 => (1, 3)
  | 5 => (0, 3)
  | 6 => (0, 4)
  | 7 => (4, 1)
  | 8 => (0, 5)
  | 9 => (5, 1)
  | 10 => (4, 2)
  | 11 => (5, 2)
  | 12 => (2, 3)
  | 13 => (5, 4)
  | 14 => (3, 4)
  | 15 => (5, 3)
  | _ => (0, 0)

private abbrev Mat := Matrix (Fin 6) (Fin 6) ℂ

private def edgeMatrix (i : ℕ) : Mat :=
  Matrix.single (edge i).1 (edge i).2 1 - Matrix.single (edge i).2 (edge i).1 1

private theorem edgeCoordinates :
    ∀ i j : Fin 15,
      (((edge (j.val + 1)).1 = (edge (i.val + 1)).1 ∧
        (edge (j.val + 1)).2 = (edge (i.val + 1)).2) ↔ j = i) ∧
      ¬ ((edge (j.val + 1)).2 = (edge (i.val + 1)).1 ∧
         (edge (j.val + 1)).1 = (edge (i.val + 1)).2) := by
  decide

private theorem edgeMatrix_entry (i j : Fin 15) :
    edgeMatrix (j.val + 1) (edge (i.val + 1)).1 (edge (i.val + 1)).2 =
      if j = i then 1 else 0 := by
  obtain ⟨h, hn⟩ := edgeCoordinates i j
  simp [edgeMatrix, Matrix.single_apply, h, hn]

private theorem edgeMatrices_independent :
    LinearIndependent ℂ (fun i : Fin 15 => edgeMatrix (i.val + 1)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (fun M : Mat => M (edge (i.val + 1)).1 (edge (i.val + 1)).2) hg
  change (∑ j ∈ s, g j • edgeMatrix (j.val + 1)) _ _ = 0 at h
  simpa [Matrix.sum_apply, edgeMatrix_entry, mul_ite, hi] using h

private theorem prescribedBrackets :
    ∀ t ∈ triples,
      edgeMatrix t.1 * edgeMatrix t.2.1 - edgeMatrix t.2.1 * edgeMatrix t.1 = edgeMatrix t.2.2 ∧
      edgeMatrix t.2.1 * edgeMatrix t.2.2 - edgeMatrix t.2.2 * edgeMatrix t.2.1 = edgeMatrix t.1 ∧
      edgeMatrix t.2.2 * edgeMatrix t.1 - edgeMatrix t.1 * edgeMatrix t.2.2 = edgeMatrix t.2.1 := by
  intro t ht
  simp only [triples, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [edgeMatrix, edge, sub_mul, mul_sub, Fin.reduceEq, neg_add_eq_sub]

private def incident (i j : ℕ) : Prop :=
  (edge i).1 = (edge j).1 ∨ (edge i).1 = (edge j).2 ∨
  (edge i).2 = (edge j).1 ∨ (edge i).2 = (edge j).2

private instance (i j : ℕ) : Decidable (incident i j) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

private theorem incidence :
    ∀ i j : Fin 15, incident (i.val + 1) (j.val + 1) →
      triples.any (fun t => decide
        ((i.val + 1 = t.1 ∨ i.val + 1 = t.2.1 ∨ i.val + 1 = t.2.2) ∧
         (j.val + 1 = t.1 ∨ j.val + 1 = t.2.1 ∨ j.val + 1 = t.2.2))) = true := by
  decide

private theorem together_of_incident {i j : ℕ} (hi : i ∈ Finset.Icc 1 15)
    (hj : j ∈ Finset.Icc 1 15) (h : incident i j) : together i j := by
  have hi' := Finset.mem_Icc.mp hi
  have hj' := Finset.mem_Icc.mp hj
  let a : Fin 15 := ⟨i - 1, by omega⟩
  let b : Fin 15 := ⟨j - 1, by omega⟩
  have ha : a.val + 1 = i := by dsimp [a]; omega
  have hb : b.val + 1 = j := by dsimp [b]; omega
  have ht := incidence a b
  rw [ha, hb] at ht
  simpa only [together, List.any_eq_true, decide_eq_true_eq] using ht h

private theorem bracket_eq_zero {i j : ℕ} (h : ¬ incident i j) :
    edgeMatrix i * edgeMatrix j - edgeMatrix j * edgeMatrix i = 0 := by
  simp only [incident, not_or] at h
  obtain ⟨haa, hab, hba, hbb⟩ := h
  simp [edgeMatrix, sub_mul, mul_sub, haa, hab, hba, hbb,
    Ne.symm haa, Ne.symm hab, Ne.symm hba, Ne.symm hbb]

end OMA.Mo441200

open OMA.Mo441200 in
theorem OMA.solution : type_of% @OMA.S_mo_441200.main := by
  refine ⟨edgeMatrix, ?_, edgeMatrices_independent, prescribedBrackets, ?_⟩
  · intro i _
    simp [edgeMatrix, Matrix.transpose_sub, neg_sub]
  · intro i hi j hj h
    exact bracket_eq_zero (fun h' => h (together_of_incident hi hj h'))
