import OMAStatements.S_mo_398367

-- adapted from `ortho_of_equidistant` in Erdos1088.erdos_1088.lean
private theorem inner_sub_sub_of_dist_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y a b : E} (ha : dist x a = dist y a)
    (hb : dist x b = dist y b) : inner ℝ (x - y) (a - b) = 0 := by
  rw [dist_eq_norm, dist_eq_norm] at ha hb
  have ha₂ := congrArg (fun t : ℝ => t ^ 2) ha
  have hb₂ := congrArg (fun t : ℝ => t ^ 2) hb
  rw [norm_sub_sq_real, norm_sub_sq_real] at ha₂ hb₂
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  linarith only [ha₂, hb₂]

/-- Distances to a finite affine spanning family distinguish all points of the set. -/
theorem OMA.solution : type_of% @OMA.S_mo_398367.main := by
  intro E _ _ X _ x₀ _ m _
  classical
  let s : Set E := Set.range fun x : X => x.val - x₀.val
  let n := Module.finrank ℝ (Submodule.span ℝ s)
  obtain ⟨v, hv, hspan, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ s
  change ∀ i : Fin n, ∃ x : X, x.val - x₀.val = v i at hv
  choose q hq using hv
  let p : Fin (n + 3) → X := Fin.addCases q (fun _ => x₀)
  refine ⟨n + 3, by omega, p, ?_⟩
  suffices he : {x | ∃ y : X, y ≠ x ∧ ∀ i, dist x (p i) = dist y (p i)} = ∅ by
    rw [he, MeasureTheory.measure_empty]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨y, hyx, hd⟩
  have hd₀ : dist x.val x₀.val = dist y.val x₀.val := by
    change dist x x₀ = dist y x₀
    simpa only [p, Fin.addCases_right] using hd (Fin.natAdd n (0 : Fin 3))
  have hdq (i : Fin n) : dist x.val (q i).val = dist y.val (q i).val := by
    change dist x (q i) = dist y (q i)
    simpa only [p, Fin.addCases_left] using hd (Fin.castAdd 3 i)
  -- The difference of the two points is orthogonal to the entire span.
  have hker : Submodule.span ℝ s ≤ (innerSL ℝ (x.val - y.val)).toLinearMap.ker := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change inner ℝ (x.val - y.val) (v i) = 0
    rw [← hq i]
    exact inner_sub_sub_of_dist_eq (hdq i) hd₀
  have hdiff : x.val - y.val ∈ Submodule.span ℝ s := by
    rw [show x.val - y.val = (x.val - x₀.val) - (y.val - x₀.val) by abel]
    exact (Submodule.span ℝ s).sub_mem (Submodule.subset_span ⟨x, rfl⟩)
      (Submodule.subset_span ⟨y, rfl⟩)
  have hzero : inner ℝ (x.val - y.val) (x.val - y.val) = 0 := hker hdiff
  exact hyx (Subtype.ext (sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hzero)).symm)
