import OMAStatements.S_mo_209824
open OMA.S_mo_209824
open Set MeasureTheory

private def moMat (a b : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => ![a, b] j i

private lemma mo_det (a b : Fin 2 → ℝ) :
    (moMat a b).det = a 0 * b 1 - a 1 * b 0 := by
  rw [Matrix.det_fin_two]
  simp [moMat, mul_comm]

private lemma mo_apply (a b x : Fin 2 → ℝ) (i : Fin 2) :
    Matrix.toLin' (moMat a b) x i = x 0 * a i + x 1 * b i := by
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, moMat, mul_comm]

private def moBox : Set (Fin 2 → ℝ) := Icc 0 1

private def moTri : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1}

private def moOpp : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ 1}

private lemma mo_box_mem (x : Fin 2 → ℝ) :
    x ∈ moBox ↔ x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1 := by
  constructor
  · intro hx
    exact ⟨⟨hx.1 0, hx.2 0⟩, ⟨hx.1 1, hx.2 1⟩⟩
  · rintro ⟨h0, h1⟩
    constructor
    · intro i
      fin_cases i
      · exact h0.1
      · exact h1.1
    · intro i
      fin_cases i
      · exact h0.2
      · exact h1.2

private lemma mo_polygon : IsConvexLatticePolygon moTri := by
  classical
  let S : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (1, 1)}
  let H := convexHull ℝ (latticePt '' (S : Set (ℤ × ℤ)))
  have hc : Convex ℝ moTri := by
    intro x hx y hy a b ha hb hab
    obtain ⟨hx1, hxy, hx0⟩ : 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 := hx
    obtain ⟨hy1, hyy, hy0⟩ : 0 ≤ y 1 ∧ y 1 ≤ y 0 ∧ y 0 ≤ 1 := hy
    change 0 ≤ a * x 1 + b * y 1 ∧
      a * x 1 + b * y 1 ≤ a * x 0 + b * y 0 ∧ a * x 0 + b * y 0 ≤ 1
    refine ⟨by positivity, add_le_add (mul_le_mul_of_nonneg_left hxy ha)
      (mul_le_mul_of_nonneg_left hyy hb), ?_⟩
    calc
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx0 ha)
        (mul_le_mul_of_nonneg_left hy0 hb)
      _ = 1 := by simpa using hab
  have hv (z : ℤ × ℤ) (hz : z ∈ S) : latticePt z ∈ H :=
    subset_convexHull ℝ _ ⟨z, hz, rfl⟩
  refine ⟨S, le_antisymm ?_ ?_, ?_⟩
  · intro x hx
    obtain ⟨hx1, hxx, hx0⟩ : 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 := hx
    let w : Fin 3 → ℝ := ![1 - x 0, x 0 - x 1, x 1]
    let z : Fin 3 → (Fin 2 → ℝ) :=
      ![latticePt (0, 0), latticePt (1, 0), latticePt (1, 1)]
    have hw (i : Fin 3) (_ : i ∈ Finset.univ) : 0 ≤ w i := by
      fin_cases i <;> simp [w, hx0, hxx, hx1]
    have hs : ∑ i, w i = 1 := by
      simp [Fin.sum_univ_succ, w]
    have hz (i : Fin 3) (_ : i ∈ Finset.univ) : z i ∈ H := by
      fin_cases i <;> apply hv <;> simp [S]
    have hsum : ∑ i, w i • z i ∈ H :=
      (convex_convexHull ℝ _).sum_mem hw hs hz
    have heq : (∑ i, w i • z i) = x := by
      funext i
      fin_cases i <;>
        simp [Fin.sum_univ_succ, w, z, latticePt, Pi.smul_apply]
    exact heq ▸ hsum
  · apply convexHull_min _ hc
    rintro _ ⟨z, hz, rfl⟩
    change z ∈ S at hz
    simp [S] at hz
    rcases hz with rfl | rfl | rfl <;> norm_num [moTri, latticePt]
  · let U : Set (Fin 2 → ℝ) := {x | 0 < x 1 ∧ x 1 < x 0 ∧ x 0 < 1}
    have hU : IsOpen U := by
      exact (isOpen_lt continuous_const (continuous_apply 1)).inter
        ((isOpen_lt (continuous_apply 1) (continuous_apply 0)).inter
          (isOpen_lt (continuous_apply 0) continuous_const))
    have hsub : U ⊆ moTri := by
      intro x hx
      obtain ⟨h1, h2, h3⟩ : 0 < x 1 ∧ x 1 < x 0 ∧ x 0 < 1 := hx
      exact ⟨h1.le, h2.le, h3.le⟩
    refine ⟨![(3 / 4 : ℝ), (1 / 4 : ℝ)], interior_maximal hsub hU ?_⟩
    norm_num [U]

private def moSwap : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  Matrix.toLin' (moMat ![0, 1] ![1, 0])

private lemma mo_swap_zero (x : Fin 2 → ℝ) : moSwap x 0 = x 1 := by
  simp [moSwap, mo_apply]

private lemma mo_swap_one (x : Fin 2 → ℝ) : moSwap x 1 = x 0 := by
  simp [moSwap, mo_apply]

private lemma mo_opp_image : moSwap '' moTri = moOpp := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change 0 ≤ moSwap y 0 ∧ moSwap y 0 ≤ moSwap y 1 ∧ moSwap y 1 ≤ 1
    simpa [moTri, mo_swap_zero, mo_swap_one] using hy
  · intro hx
    refine ⟨moSwap x, ?_, ?_⟩
    · change 0 ≤ moSwap x 1 ∧ moSwap x 1 ≤ moSwap x 0 ∧ moSwap x 0 ≤ 1
      simpa [moOpp, mo_swap_zero, mo_swap_one] using hx
    · funext i
      fin_cases i <;> simp [mo_swap_zero, mo_swap_one]

private lemma mo_opp_volume : volume moOpp = volume moTri := by
  rw [← mo_opp_image, Measure.addHaar_image_linearMap volume moSwap moTri]
  norm_num [moSwap, mo_det]

private lemma mo_union : moTri ∪ moOpp = moBox := by
  ext x
  rw [mo_box_mem]
  change ((0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1) ∨
    (0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ 1)) ↔
      (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1)
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨⟨h1.trans h2, h3⟩, ⟨h1, h2.trans h3⟩⟩
    · exact ⟨⟨h1, h2.trans h3⟩, ⟨h1.trans h2, h3⟩⟩
  · rintro ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩⟩
    rcases le_total (x 1) (x 0) with h | h
    · exact Or.inl ⟨h1, h, h0'⟩
    · exact Or.inr ⟨h0, h, h1'⟩

private lemma mo_inter_null : volume (moTri ∩ moOpp) = 0 := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' (moMat 1 0)
  have he : volume (L '' (univ : Set (Fin 2 → ℝ))) = 0 := by
    rw [Measure.addHaar_image_linearMap volume L univ]
    simp [L, mo_det]
  apply measure_mono_null _ he
  intro x hx
  have ht : x 1 ≤ x 0 := hx.1.2.1
  have ho : x 0 ≤ x 1 := hx.2.2.1
  refine ⟨![x 0, 0], mem_univ _, ?_⟩
  funext i
  fin_cases i <;> simp [L, mo_apply, le_antisymm ho ht]

private lemma mo_opp_measurable : MeasurableSet moOpp := by
  exact (isClosed_le continuous_const (continuous_apply 0)).measurableSet.inter
    ((isClosed_le (continuous_apply 0) (continuous_apply 1)).measurableSet.inter
      (isClosed_le (continuous_apply 1) continuous_const).measurableSet)

private lemma mo_box_volume : volume moBox = 1 := by
  change volume (Icc (0 : Fin 2 → ℝ) 1) = 1
  rw [Real.volume_Icc_pi]
  simp

private lemma mo_tri_area : area moTri = 1 / 2 := by
  have hadd : volume (moTri ∪ moOpp) = volume moTri + volume moOpp := by
    simpa only [mo_inter_null, add_zero] using
      (measure_union_add_inter (μ := volume) moTri mo_opp_measurable)
  rw [mo_union, mo_box_volume, mo_opp_volume] at hadd
  have hfin : volume moTri ≠ ⊤ := by
    intro ht
    simp [ht] at hadd
  have hr := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add hfin hfin, ENNReal.toReal_one] at hr
  change (volume moTri).toReal = _
  linarith

private lemma mo_translate (a : Fin 2 → ℝ) (s : Set (Fin 2 → ℝ)) :
    volume ((fun x => a + x) '' s) = volume s := by
  let f := MeasurableEquiv.addLeft a
  have hf : Measure.map f volume = volume :=
    (measurePreserving_add_left volume a).map_eq
  change volume (f '' s) = volume s
  calc
    _ = (Measure.map f volume) (f '' s) := by rw [hf]
    _ = volume (f ⁻¹' (f '' s)) := by rw [f.measurableEmbedding.map_apply]
    _ = volume s := by rw [Set.preimage_image_eq _ f.injective]

private lemma mo_par_volume (v a b : ℤ × ℤ) :
    volume (latticeParallelogram v a b) =
      ENNReal.ofReal |((a.1 * b.2 - a.2 * b.1 : ℤ) : ℝ)| := by
  let L := Matrix.toLin' (moMat (latticePt a) (latticePt b))
  have happ (x : Fin 2 → ℝ) : L x = x 0 • latticePt a + x 1 • latticePt b := by
    funext i
    exact mo_apply _ _ _ i
  have himage : latticeParallelogram v a b =
      (fun y => latticePt v + y) '' (L '' moBox) := by
    ext p
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      refine ⟨s • latticePt a + t • latticePt b, ⟨![s, t], (mo_box_mem _).2 ⟨hs, ht⟩, ?_⟩, ?_⟩
      · simp [happ]
      · exact (add_assoc _ _ _).symm
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨hx0, hx1⟩ := (mo_box_mem x).1 hx
      exact ⟨x 0, hx0, x 1, hx1, by rw [happ, add_assoc]⟩
  rw [himage, mo_translate, Measure.addHaar_image_linearMap volume L moBox, mo_box_volume, mul_one]
  simp [L, mo_det, latticePt]

theorem OMA.solution : type_of% @OMA.S_mo_209824.main := by
  intro α h
  obtain ⟨v, a, b, hsub, hle⟩ := h moTri mo_polygon
  let d : ℤ := a.1 * b.2 - a.2 * b.1
  have hvol : volume (latticeParallelogram v a b) = ENNReal.ofReal |(d : ℝ)| :=
    mo_par_volume v a b
  have hn : d ≠ 0 := by
    intro hz
    have hm := measure_mono (μ := volume) hsub
    rw [hvol, hz] at hm
    simp only [Int.cast_zero, abs_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hm
    have hr := congrArg ENNReal.toReal hm
    rw [ENNReal.toReal_zero] at hr
    have ht := mo_tri_area
    change (volume moTri).toReal = _ at ht
    linarith
  have hd : (1 : ℤ) ≤ |d| := by
    have hp := abs_pos.mpr hn
    omega
  have hb : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast hd
  have hp : area (latticeParallelogram v a b) = |(d : ℝ)| := by
    rw [area, hvol, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [mo_tri_area, hp] at hle
  linarith
