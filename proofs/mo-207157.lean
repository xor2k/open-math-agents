import OMAStatements.S_mo_207157

open OMA.S_mo_207157
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_207157.main := by
  constructor
  · intro n s hs x
    have hmixtures : vertexMixtures s = convexHull ℝ (s : Set (E n)) := by
      apply Set.ext
      intro y
      exact (Finset.mem_convexHull' (R := ℝ) (s := s) (x := y)).symm
    have hclosed : IsClosed (convexHull ℝ (s : Set (E n))) := by
      first
      | exact s.finite_toSet.isClosed_convexHull ℝ
      | exact s.finite_toSet.isClosed_convexHull
    have hnonempty : (convexHull ℝ (s : Set (E n))).Nonempty := by
      obtain ⟨v, hv⟩ := hs
      exact ⟨v, subset_convexHull ℝ (s : Set (E n)) hv⟩
    rw [fromVertices, hmixtures]
    have hmem : x ∈ convexHull ℝ (s : Set (E n)) ↔
        Metric.infDist x (convexHull ℝ (s : Set (E n))) = 0 :=
      hclosed.mem_iff_infDist_zero hnonempty
    rw [hmem]
    have hnonneg : 0 ≤ Metric.infDist x (convexHull ℝ (s : Set (E n))) :=
      Metric.infDist_nonneg
    constructor
    · intro h
      exact le_antisymm (by linarith only [h]) hnonneg
    · intro h
      linarith only [h]
  · intro n m a b x
    unfold fromHalfspaces
    have hnonneg (i : Fin m) : 0 ≤ max 0 (a i x - b i) := le_max_left _ _
    constructor
    · intro h i
      have hsum : (∑ j : Fin m, max 0 (a j x - b j)) = 0 := by
        have hle : 0 ≤ ∑ j : Fin m, max 0 (a j x - b j) :=
          Finset.sum_nonneg fun j _ => hnonneg j
        exact le_antisymm (by linarith only [h]) hle
      have hi : max 0 (a i x - b i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (s := Finset.univ) (f := fun j : Fin m => max 0 (a j x - b j))
          (fun j _ => hnonneg j)).mp hsum i (Finset.mem_univ i)
      apply sub_nonpos.mp
      calc
        a i x - b i ≤ max 0 (a i x - b i) := le_max_right _ _
        _ = 0 := hi
    · intro h
      have hsum : (∑ i : Fin m, max 0 (a i x - b i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact max_eq_left (sub_nonpos.mpr (h i))
      linarith only [hsum]
