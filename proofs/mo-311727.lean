import OMAStatements.S_mo_311727

open OMA.S_mo_311727
open Set Filter MeasureTheory Topology

namespace OMA.DecimalCounterexample

abbrev V := EuclideanSpace ℝ (Fin 1)

noncomputable def coords : V ≃ₗ[ℝ] (Fin 1 → ℝ) :=
  WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)

noncomputable def point (t : ℝ) : V := coords.symm (fun _ => t)

@[simp] lemma coord_point (t : ℝ) (i : Fin 1) : coords (point t) i = t := by
  simp [point]

lemma coord_injective : Function.Injective (fun x : V => coords x 0) := by
  intro x y h
  apply coords.injective
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  simpa only [hi] using h

@[simp] lemma point_zero : point 0 = 0 := by
  apply coord_injective
  simp

lemma point_coord (x : V) : point (coords x 0) = x := by
  apply coord_injective
  simp

noncomputable def vertices : Finset V := by
  classical
  exact {0, point 1}

def B : Set V := convexHull ℝ (vertices : Set V)

lemma mem_B (x : V) : x ∈ B ↔ coords x 0 ∈ Icc (0 : ℝ) 1 := by
  classical
  have hvertices : (vertices : Set V) = {0, point 1} := by
    ext y
    simp [vertices]
  rw [B, hvertices, convexHull_pair]
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have h : coords (a • (0 : V) + b • point 1) 0 = b := by simp
    rw [h]
    exact ⟨hb, by linarith⟩
  · intro hx
    refine ⟨1 - coords x 0, coords x 0, sub_nonneg.mpr hx.2, hx.1, by ring, ?_⟩
    apply coord_injective
    simp

lemma grid_repr (r : ℕ) {x : V} (hx : x ∈ decimalGrid coords r) :
    ∃ z : ℤ, point ((z : ℝ) / (10 : ℝ) ^ r) = x := by
  obtain ⟨z, hz⟩ := hx 0
  exact ⟨z, by simpa [hz] using point_coord x⟩

lemma grid_countable (r : ℕ) : (decimalGrid coords r).Countable := by
  exact (Set.countable_range (fun z : ℤ => point ((z : ℝ) / (10 : ℝ) ^ r))).mono
    (fun x hx => grid_repr r hx)

lemma grid_finite (r : ℕ) : (decimalGrid coords r ∩ B).Finite := by
  let f : ℤ → V := fun z => point ((z : ℝ) / (10 : ℝ) ^ r)
  apply (Set.finite_Icc (a := (0 : ℤ)) (b := (10 : ℤ) ^ r) |>.image f).subset
  intro x hx
  obtain ⟨z, rfl⟩ := grid_repr r hx.1
  have hz := (mem_B _).mp hx.2
  rw [coord_point] at hz
  have hp : (0 : ℝ) < 10 ^ r := by positivity
  have hl : (0 : ℝ) ≤ z := by simpa using (le_div_iff₀ hp).mp hz.1
  have hu : (z : ℝ) ≤ (10 : ℝ) ^ r := by
    simpa using (div_le_iff₀ hp).mp hz.2
  exact ⟨z, ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩, rfl⟩

lemma zero_grid (r : ℕ) : (0 : V) ∈ decimalGrid coords r := by
  intro i
  exact ⟨0, by simp⟩

lemma one_grid (r : ℕ) : point 1 ∈ decimalGrid coords r := by
  intro i
  refine ⟨(10 : ℤ) ^ r, ?_⟩
  simp

lemma zero_B : (0 : V) ∈ B := by
  rw [mem_B]
  simp

lemma open_interval : IsOpen {x : V | coords x 0 ∈ Ioo (0 : ℝ) 1} := by
  have hc : Continuous (fun x : V => coords x 0) :=
    (continuous_apply 0).comp coords.toLinearMap.continuous_of_finiteDimensional
  exact isOpen_Ioo.preimage hc

def E : Set V := B ∩ ⋃ r : ℕ, decimalGrid coords r

lemma E_countable : E.Countable := by
  exact (Set.countable_iUnion grid_countable).mono inter_subset_right

lemma grid_inter_E (r : ℕ) : decimalGrid coords r ∩ E = decimalGrid coords r ∩ B := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.1, hx.2.1⟩
  · intro hx
    exact ⟨hx.1, hx.2, mem_iUnion.mpr ⟨r, hx.1⟩⟩

end OMA.DecimalCounterexample

open OMA.DecimalCounterexample

theorem OMA.solution : type_of% @OMA.S_mo_311727.main := by
  refine ⟨1, V, inferInstance, inferInstance, inferInstance, inferInstance, coords,
    1, (AffineIsometryEquiv.refl ℝ V).toAffineIsometry, vertices, E, 1, ?_⟩
  change (∀ r, ∃ x ∈ range (fun x : V => x) ∩ decimalGrid coords r,
    ∃ y ∈ range (fun x : V => x) ∩ decimalGrid coords r, x ≠ y) ∧
    B ⊆ range (fun x : V => x) ∧ (interior B).Nonempty ∧
    (∀ r, (decimalGrid coords r ∩ B).Finite ∧ (decimalGrid coords r ∩ B).Nonempty) ∧
    E ⊆ B ∧ MeasurableSet E ∧
    Tendsto (gridMass coords B E) atTop (𝓝 (1 : ℝ)) ∧
    (1 : ℝ) ≠ (volume E / volume B).toReal
  refine ⟨?_, ?_, ?_, ?_, inter_subset_left, E_countable.measurableSet, ?_, ?_⟩
  · intro r
    refine ⟨0, ⟨⟨0, rfl⟩, zero_grid r⟩, point 1, ⟨⟨point 1, rfl⟩, one_grid r⟩, ?_⟩
    intro h
    have hh := congrArg (fun x : V => coords x 0) h
    simp at hh
  · exact fun x _ => ⟨x, rfl⟩
  · refine ⟨point (1 / 2), interior_maximal (s := B)
      (fun x hx => (mem_B x).mpr (Ioo_subset_Icc_self hx)) open_interval ?_⟩
    change coords (point (1 / 2)) 0 ∈ Ioo (0 : ℝ) 1
    rw [coord_point]
    norm_num
  · intro r
    exact ⟨grid_finite r, ⟨0, zero_grid r, zero_B⟩⟩
  · have hmass : gridMass coords B E = fun _ => (1 : ℝ) := by
      funext r
      rw [gridMass, grid_inter_E]
      apply div_self
      exact_mod_cast (Set.ncard_pos (grid_finite r)).mpr ⟨0, zero_grid r, zero_B⟩ |>.ne'
    rw [hmass]
    exact tendsto_const_nhds
  · have hz : volume E = 0 := E_countable.measure_zero volume
    simp [hz]
