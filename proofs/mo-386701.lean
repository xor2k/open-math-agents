import OMAStatements.S_mo_386701

open MeasureTheory ValuativeRel Matrix Set Topology Filter
open scoped ENNReal NNReal Pointwise WithZero

namespace OMA.Mo386701

noncomputable section

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private abbrev residueCard (K : Type*) [Field K] [ValuativeRel K] : ℕ :=
  Nat.card (IsLocalRing.ResidueField ↥𝒪[K])

open S_mo_386701

private lemma secondCountable : SecondCountableTopology F := by
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  let : (Valued.v (R := F)).RankOne :=
    { hom' := (IsRankLeOne.nonempty.some.emb (R := F)).comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let := Valued.toNontriviallyNormedField F (ValueGroupWithZero F)
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  exact secondCountable_of_proper

private lemma integer_open : IsOpen (𝒪[F] : Set F) := by
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  exact Valued.isOpen_valuationSubring F

private lemma integer_compact : IsCompact (𝒪[F] : Set F) :=
  IsNonarchimedeanLocalField.isCompact_closedBall F 1

private lemma abs_congr {x y : F} (h : (valuation F) x = (valuation F) y) :
    normalizedAbs F x = normalizedAbs F y := by
  by_cases hx : x = 0
  · have hy : y = 0 := by simpa [hx] using h.symm
    rw [hx, hy]
  · have hy : y ≠ 0 := by
      intro hy
      exact hx (by simpa [hy] using h)
    simp [normalizedAbs, hx, hy, h]

private lemma field_t2 : T2Space F := by
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  have : T0Space F := ValuedRing.separated
  infer_instance

private lemma uniformizer_ne_zero {t : 𝒪[F]}
    (ht : 𝓂[F] = Ideal.span {t}) : (t : F) ≠ 0 := by
  have h := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mpr ht
  exact fun H ↦ h.ne_zero (Subtype.ext H)

private lemma uniformizer_value {t : 𝒪[F]}
    (ht : 𝓂[F] = Ideal.span {t}) : (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F) ((valuation F) (t : F)) = WithZero.exp (-1 : ℤ) := by
  have ht0 := uniformizer_ne_zero ht
  have ht1 : (valuation F) (t : F) < 1 := by
    apply (Valuation.mem_maximalIdeal_iff F (valuation F)).mp
    change t ∈ 𝓂[F]
    rw [ht]
    exact Ideal.subset_span (mem_singleton t)
  have hv : (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F) ((valuation F) (t : F)) ≠ 0 := by simpa using ht0
  have hle : WithZero.log ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F) ((valuation F) (t : F))) ≤ -1 := by
    have H : WithZero.log ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F) ((valuation F) (t : F))) < 0 := by
      rw [WithZero.log_lt_iff_lt_exp hv, WithZero.exp_zero, ← map_one (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F)]
      exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).strictMono ht1
    omega
  apply le_antisymm ((WithZero.log_le_iff_le_exp hv).mp hle)
  obtain ⟨x, hx⟩ := valuation_surjective ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).symm (WithZero.exp (-1 : ℤ)))
  have hx1 : (valuation F) x < 1 := by
    rw [hx, ← map_one (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).symm]
    apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).strictMono_symm
    rw [← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by decide)
  let r : 𝒪[F] := ⟨x, hx1.le⟩
  have hr : r ∈ 𝓂[F] := (Valuation.mem_maximalIdeal_iff F (valuation F)).2 hx1
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (ht ▸ hr)
  have hd : (valuation F) x = (valuation F) (t : F) * (valuation F) (s : F) := by
    change (valuation F) (r : F) = _
    rw [hs, Subring.coe_mul, map_mul]
  have hxs : (valuation F) x ≤ (valuation F) (t : F) := by
    rw [hd]
    exact mul_le_of_le_one_right zero_le s.property
  have H : (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F) ((valuation F) x) ≤ (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F) ((valuation F) (t : F)) := (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).strictMono.monotone hxs
  rwa [hx, OrderMonoidIso.apply_symm_apply] at H

private def absUnit : Fˣ →* ℝ≥0 where
  toFun x := (residueCard F : ℝ≥0) ^ WithZero.log ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F) ((valuation F) (x : F)))
  map_one' := by simp
  map_mul' x y := by
    simp only [Units.val_mul, map_mul]
    rw [WithZero.log_mul (by simp) (by simp),
      zpow_add₀ (by exact_mod_cast (Nat.card_pos (α := 𝓀[F])).ne')]

private lemma absUnit_coe (x : Fˣ) : (absUnit x : ℝ) = normalizedAbs F (x : F) := by
  simp [absUnit, normalizedAbs, x.ne_zero]

private lemma absUnit_uniformizer {t : 𝒪[F]} (ht : 𝓂[F] = Ideal.span {t}) :
    absUnit (Units.mk0 (t : F) (uniformizer_ne_zero ht)) = (residueCard F : ℝ≥0)⁻¹ := by
  simp [absUnit, uniformizer_value ht]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma unit_value (u : 𝒪[F]ˣ) :
    (valuation F) ((u : 𝒪[F]) : F) = 1 :=
  (Valuation.integer.integers (valuation F)).valuation_unit u

private lemma absUnit_integer (u : 𝒪[F]ˣ) : absUnit (Units.map 𝒪[F].subtype.toMonoidHom u) = 1 := by
  simp [absUnit, unit_value]

private def cell (a b : F) : Set F :=
  {x | ∃ u : 𝒪[F], x = a + b * (u : F)}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma cell_eq_vadd (a b : F) : cell a b = a +ᵥ b • (𝒪[F] : Set F) := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, ⟨u, u.property, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩

private lemma cell_open (a b : F) (hb : b ≠ 0) : IsOpen (cell a b) := by
  rw [cell_eq_vadd]
  exact (Homeomorph.addLeft a).isOpenMap _ ((Homeomorph.mulLeft₀ b hb).isOpenMap _ integer_open)

private def liftResidue (r : 𝓀[F]) : 𝒪[F] :=
  (IsLocalRing.residue_surjective r).choose

private lemma residue_lift (r : 𝓀[F]) : IsLocalRing.residue _ (liftResidue r) = r :=
  (IsLocalRing.residue_surjective r).choose_spec

private lemma mem_residue_cell {t : 𝒪[F]} (ht : 𝓂[F] = Ideal.span {t})
    (r : 𝓀[F]) (x : F) :
    x ∈ cell (liftResidue r : F) (t : F) ↔
      ∃ z : 𝒪[F], (z : F) = x ∧ IsLocalRing.residue _ z = r := by
  have hrt : IsLocalRing.residue _ t = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, ht]
    exact Ideal.subset_span (mem_singleton t)
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨liftResidue r + t * u, rfl, by simp [residue_lift, hrt]⟩
  · rintro ⟨z, rfl, hz⟩
    have hd : z - liftResidue r ∈ 𝓂[F] := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, residue_lift, hz, sub_self]
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (ht ▸ hd)
    exact ⟨u, congrArg Subtype.val (eq_add_of_sub_eq' hu)⟩

-- The residue classes determine the measure of a uniformizer multiple of the valuation ring.
section FieldMeasure

variable [MeasurableSpace F] [BorelSpace F]

private def fieldHaar : Measure F :=
  Measure.addHaarMeasure ⟨⟨𝒪[F], integer_compact⟩, by
    change (interior (𝒪[F] : Set F)).Nonempty
    rw [(integer_open (F := F)).interior_eq]
    exact ⟨0, Subring.zero_mem _⟩⟩

private instance : (fieldHaar (F := F)).IsAddHaarMeasure :=
  Measure.isAddHaarMeasure_addHaarMeasure _

private lemma fieldHaar_integer : fieldHaar (𝒪[F] : Set F) = 1 :=
  Measure.addHaarMeasure_self

private lemma cell_measure_translate (a b : F) :
    fieldHaar (cell a b) = fieldHaar (b • (𝒪[F] : Set F)) := by
  rw [cell_eq_vadd, measure_vadd]

private lemma fieldHaar_uniformizer {t : 𝒪[F]} (ht : 𝓂[F] = Ideal.span {t}) :
    fieldHaar ((t : F) • (𝒪[F] : Set F)) = (residueCard F : ℝ≥0∞)⁻¹ := by
  classical
  let := Fintype.ofFinite 𝓀[F]
  let C (r : 𝓀[F]) := cell (liftResidue r : F) (t : F)
  have hC : (⋃ r, C r) = (𝒪[F] : Set F) := by
    ext x
    simp only [mem_iUnion, C, mem_residue_cell ht]
    exact ⟨fun ⟨_, z, hz, _⟩ ↦ hz ▸ z.property, fun hx ↦ ⟨_, ⟨x, hx⟩, rfl, rfl⟩⟩
  have hdis : Pairwise (Function.onFun Disjoint C) := by
    intro r s hrs
    apply Set.disjoint_left.mpr
    intro x hr hs
    obtain ⟨u, hu, hur⟩ := (mem_residue_cell ht r x).mp hr
    obtain ⟨w, hw, hws⟩ := (mem_residue_cell ht s x).mp hs
    exact hrs (hur.symm.trans ((congrArg (IsLocalRing.residue _) (Subtype.ext (hu.trans hw.symm))).trans hws))
  have h := measure_iUnion (μ := fieldHaar) hdis
    (fun r ↦ (cell_open (liftResidue r : F) (t : F) (uniformizer_ne_zero ht)).measurableSet)
  rw [hC, fieldHaar_integer] at h
  simp only [C, cell_measure_translate, tsum_fintype, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card] at h
  have hq : (residueCard F : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := 𝓀[F])).ne'
  calc
    _ = (residueCard F : ℝ≥0∞)⁻¹ * ((residueCard F : ℝ≥0∞) * fieldHaar ((t : F) • (𝒪[F] : Set F))) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hq (ENNReal.natCast_ne_top _), one_mul]
    _ = _ := by rw [← h, mul_one]

variable [SecondCountableTopology F]

private lemma scalar_haar_char {t : 𝒪[F]} (ht : 𝓂[F] = Ideal.span {t}) (x : Fˣ) :
    distribHaarChar F x = absUnit x := by
  let τ : Fˣ := Units.mk0 (t : F) (uniformizer_ne_zero ht)
  have hτ : distribHaarChar F τ = absUnit τ := by
    apply ENNReal.coe_injective
    have h := distribHaarChar_mul (fieldHaar (F := F)) τ (𝒪[F] : Set F)
    rw [fieldHaar_integer, mul_one] at h
    change _ = fieldHaar ((t : F) • (𝒪[F] : Set F)) at h
    rw [h, fieldHaar_uniformizer ht, absUnit_uniformizer ht, ENNReal.coe_inv]
    · rfl
    · exact_mod_cast (Nat.card_pos (α := 𝓀[F])).ne'
  have hu (u : 𝒪[F]ˣ) : distribHaarChar F (Units.map 𝒪[F].subtype.toMonoidHom u) =
      absUnit (Units.map 𝒪[F].subtype.toMonoidHom u) := by
    have hs : (Units.map 𝒪[F].subtype.toMonoidHom u) • (𝒪[F] : Set F) = (𝒪[F] : Set F) := by
      ext z
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact (𝒪[F]).mul_mem (u : 𝒪[F]).property hr
      · intro hz
        let z' : 𝒪[F] := ((u⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) * ⟨z, hz⟩
        refine ⟨(z' : F), z'.property, ?_⟩
        change (u : 𝒪[F]).val * (((u⁻¹ : 𝒪[F]ˣ) : 𝒪[F]).val * z) = z
        rw [← mul_assoc, ← Subring.coe_mul, Units.mul_inv, Subring.coe_one, one_mul]
    rw [absUnit_integer]
    apply ENNReal.coe_injective
    have H := distribHaarChar_mul (fieldHaar (F := F))
      (Units.map 𝒪[F].subtype.toMonoidHom u) (𝒪[F] : Set F)
    rw [hs, fieldHaar_integer, mul_one] at H
    exact H
  have hirr := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).2 ht
  obtain ⟨n, u, h⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hirr x.ne_zero
  have hx : x = (Units.map 𝒪[F].subtype.toMonoidHom u) * τ ^ n := by
    apply Units.ext
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val]
    exact h
  rw [hx, map_mul, map_mul, map_zpow, map_zpow, hu, hτ]

private lemma cell_measure {t : 𝒪[F]} (ht : 𝓂[F] = Ideal.span {t}) (a : F) (n : ℤ) :
    fieldHaar (cell a ((t : F) ^ n)) = ENNReal.ofReal ((residueCard F : ℝ)⁻¹ ^ n) := by
  let τ : Fˣ := Units.mk0 (t : F) (uniformizer_ne_zero ht)
  rw [cell_measure_translate]
  have h := distribHaarChar_mul (fieldHaar (F := F)) (τ ^ n) (𝒪[F] : Set F)
  rw [fieldHaar_integer, mul_one, scalar_haar_char ht, map_zpow] at h
  have he : (τ ^ n) • (𝒪[F] : Set F) = (t : F) ^ n • (𝒪[F] : Set F) := by
    change (((τ ^ n : Fˣ) : F)) • (𝒪[F] : Set F) = _
    rw [Units.val_zpow_eq_zpow_val]
    rfl
  rw [← he, ← h]
  have he' : ((absUnit τ ^ n : ℝ≥0) : ℝ) = (residueCard F : ℝ)⁻¹ ^ n := by
    rw [show absUnit τ = (residueCard F : ℝ≥0)⁻¹ from absUnit_uniformizer ht]
    simp
  rw [← he', ENNReal.ofReal_coe_nnreal]

end FieldMeasure

variable {d : ℕ}

private abbrev MatrixSpace (F : Type*) (d : ℕ) := Matrix (Fin d) (Fin d) F

private abbrev MatrixGroup (F : Type*) [Field F] (d : ℕ) :=
  Matrix.GeneralLinearGroup (Fin d) F

local instance matrixMeasurableSpace [MeasurableSpace F] : MeasurableSpace (MatrixSpace F d) :=
  inferInstanceAs (MeasurableSpace (Fin d → Fin d → F))

local instance matrixBorelSpace [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] : BorelSpace (MatrixSpace F d) :=
  inferInstanceAs (BorelSpace (Fin d → Fin d → F))

local instance [SecondCountableTopology F] : SecondCountableTopology (MatrixSpace F d) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → F))

local instance : LocallyCompactSpace (MatrixSpace F d) :=
  inferInstanceAs (LocallyCompactSpace (Fin d → Fin d → F))

private def lattice : Set (MatrixSpace F d) := { X | ∀ i j, X i j ∈ 𝒪[F] }

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma lattice_pi : (lattice : Set (MatrixSpace F d)) =
    univ.pi (fun _ ↦ univ.pi fun _ ↦ (𝒪[F] : Set F)) := by
  ext X
  change (∀ i j, X i j ∈ 𝒪[F]) ↔
    ∀ i ∈ (univ : Set (Fin d)), ∀ j ∈ (univ : Set (Fin d)), X i j ∈ 𝒪[F]
  simp

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma matrixBox_pi (a : (MatrixSpace F d)) (b : F) (α : Fin d → Fin d → ℤ) :
    matrixBox a b α = univ.pi (fun i ↦ univ.pi fun j ↦ cell (a i j) (b ^ α i j)) := by
  ext X
  change (∀ i j, X i j ∈ cell (a i j) (b ^ α i j)) ↔
    ∀ i ∈ (univ : Set (Fin d)), ∀ j ∈ (univ : Set (Fin d)),
      X i j ∈ cell (a i j) (b ^ α i j)
  simp

private lemma matrixBox_open (a : (MatrixSpace F d)) {b : F} (hb : b ≠ 0) (α : Fin d → Fin d → ℤ) :
    IsOpen (matrixBox a b α) := by
  rw [matrixBox_pi]
  exact isOpen_set_pi finite_univ fun _ _ ↦ isOpen_set_pi finite_univ fun _ _ ↦
    cell_open _ _ (zpow_ne_zero _ hb)

-- Matrix Haar measure is the product of the coordinate Haar measures.
section MatrixMeasure

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

private def matrixHaar : Measure (MatrixSpace F d) :=
  Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : Fin d ↦ fieldHaar

private instance matrixHaar_isHaar : (matrixHaar (F := F) (d := d)).IsAddHaarMeasure := by
  change (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : Fin d ↦
    fieldHaar (F := F)).IsAddHaarMeasure
  exact
    { toIsAddLeftInvariant := Measure.pi.isAddLeftInvariant _
      toIsFiniteMeasureOnCompacts := inferInstance
      toIsOpenPosMeasure := Measure.pi.isOpenPosMeasure _ }

private lemma matrixHaar_lattice : matrixHaar (lattice : Set (MatrixSpace F d)) = 1 := by
  rw [lattice_pi]
  change (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : Fin d ↦ fieldHaar)
    (univ.pi fun _ ↦ univ.pi fun _ ↦ (𝒪[F] : Set F)) = 1
  simp [Measure.pi_pi, fieldHaar_integer]

private lemma matrixHaar_unique (μM : Measure (MatrixSpace F d)) [μM.IsAddHaarMeasure]
    (hM : μM (lattice : Set (MatrixSpace F d)) = 1) : μM = matrixHaar := by
  have H := Measure.isAddLeftInvariant_eq_smul μM (matrixHaar (F := F) (d := d))
  have h := congrArg (fun m : Measure (MatrixSpace F d) ↦ m lattice) H
  rw [hM, Measure.smul_apply, matrixHaar_lattice] at h
  change (1 : ℝ≥0∞) = _ * 1 at h
  rw [mul_one] at h
  have hc : μM.addHaarScalarFactor (matrixHaar (F := F) (d := d)) = 1 := by
    exact_mod_cast h.symm
  rw [H, hc, one_smul]

private lemma real_zpow_sum {ι : Type*} (r : ℝ) (hr : r ≠ 0) (s : Finset ι) (n : ι → ℤ) :
    r ^ (∑ i ∈ s, n i) = ∏ i ∈ s, r ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ hr, ih]

private lemma matrixHaar_box {t : 𝒪[F]} (ht : 𝓂[F] = Ideal.span {t})
    (a : (MatrixSpace F d)) (α : Fin d → Fin d → ℤ) :
    matrixHaar (matrixBox a (t : F) α) =
      ENNReal.ofReal ((residueCard F : ℝ)⁻¹ ^ (∑ i, ∑ j, α i j)) := by
  have hq : (residueCard F : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := 𝓀[F])).ne'
  rw [matrixBox_pi]
  change (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : Fin d ↦ fieldHaar)
    (univ.pi fun i ↦ univ.pi fun j ↦ cell (a i j) ((t : F) ^ α i j)) = _
  simp_rw [Measure.pi_pi, cell_measure ht, real_zpow_sum _ (inv_ne_zero hq)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Finset.prod_nonneg (fun _ _ ↦ by positivity))]
  congr 1
  funext i
  exact (ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)).symm

end MatrixMeasure

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma det_ne_zero_of_range {X : (MatrixSpace F d)} (hX : X ∈ range (Units.val : (MatrixGroup F d) → (MatrixSpace F d))) :
    X.det ≠ 0 := by
  obtain ⟨g, rfl⟩ := hX
  exact (Matrix.GeneralLinearGroup.det g).ne_zero

-- Affine interpolation in one row would give a singular matrix if its determinant changed valuation.
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma det_valuation_updateRow {a X : (MatrixSpace F d)} {t : F} {α : Fin d → Fin d → ℤ}
    (hbox : matrixBox a t α ⊆ range (Units.val : (MatrixGroup F d) → (MatrixSpace F d)))
    (hX : X ∈ matrixBox a t α) (i : Fin d) (r : Fin d → F)
    (hr : X.updateRow i r ∈ matrixBox a t α) :
    (valuation F) (X.updateRow i r).det = (valuation F) X.det := by
  classical
  let D := (X.updateRow i (r - X i)).det
  have hdet (c : F) :
      (X.updateRow i (X i + c • (r - X i))).det = X.det + c * D := by
    rw [det_updateRow_add, det_updateRow_smul, updateRow_eq_self]
  have hr' : X i + (1 : F) • (r - X i) = r := by
    simp [add_sub_cancel]
  have heq : (X.updateRow i r).det = X.det + D := by
    simpa [hr'] using hdet 1
  have hv : (valuation F) D < (valuation F) X.det := by
    by_contra! h
    have hD : D ≠ 0 := by
      intro hz
      have := (show (valuation F) X.det ≠ 0 by simpa using det_ne_zero_of_range (hbox hX))
      exact this (le_antisymm (by simpa [hz] using h) bot_le)
    let c : F := -X.det / D
    have hc : c ∈ 𝒪[F] := by
      change (valuation F) (-X.det / D) ≤ 1
      rwa [map_div₀, Valuation.map_neg, div_le_iff₀ (zero_lt_iff.mpr (by simpa using hD)), one_mul]
    have hb : X.updateRow i (X i + c • (r - X i)) ∈ matrixBox a t α := by
      intro j k
      by_cases hj : j = i
      · subst j
        obtain ⟨u, hu⟩ := hX i k
        obtain ⟨w, hw⟩ := hr i k
        rw [updateRow_self] at hw
        refine ⟨u + ⟨c, hc⟩ * (w - u), ?_⟩
        simp only [updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
          Subring.coe_add, Subring.coe_mul]
        rw [show ((↑(w - u) : F)) = (w : F) - (u : F) from rfl]
        rw [hu, hw]
        ring
      · exact ⟨(hX j k).choose, by rw [updateRow_ne hj]; exact (hX j k).choose_spec⟩
    apply det_ne_zero_of_range (hbox hb)
    rw [hdet]
    dsimp [c]
    rw [div_mul_cancel₀ _ hD, add_neg_cancel]
  apply Valuation.map_eq_of_sub_lt
  simpa [heq] using hv

private lemma abs_det_box {a X : (MatrixSpace F d)} {t : F} {α : Fin d → Fin d → ℤ}
    (hbox : matrixBox a t α ⊆ range (Units.val : (MatrixGroup F d) → (MatrixSpace F d)))
    (hX : X ∈ matrixBox a t α) :
    normalizedAbs F X.det = normalizedAbs F a.det := by
  classical
  let B (s : Finset (Fin d)) : (MatrixSpace F d) := of fun i j ↦ if i ∈ s then X i j else a i j
  have hB (s) : B s ∈ matrixBox a t α := by
    intro i j
    by_cases h : i ∈ s
    · simpa [B, h] using hX i j
    · exact ⟨0, by simp [B, h]⟩
  suffices ∀ s, (valuation F) (B s).det = (valuation F) a.det by
    apply abs_congr
    have h : B Finset.univ = X := by ext i j; simp [B]
    rw [← h]
    exact this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h : B ∅ = a := by ext i j; simp [B]
    rw [h]
  | insert i s hi ih =>
    have h : B (insert i s) = (B s).updateRow i (X i) := by
      ext j k
      by_cases hj : j = i
      · subst j
        simp [B, updateRow_self]
      · simp [B, Finset.mem_insert, hj]
    rw [h]
    exact (det_valuation_updateRow hbox (hB s) i (X i) (h ▸ hB _)).trans ih

private lemma gl_val_openEmbedding : IsOpenEmbedding (Units.val : (MatrixGroup F d) → (MatrixSpace F d)) := by
  have : T2Space F := field_t2
  let U : Set (MatrixSpace F d) := { X | X.det ≠ 0 }
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.preimage continuous_id.matrix_det
  let E : (MatrixGroup F d) ≃ U :=
    { toFun := fun g ↦ ⟨g.val, (GeneralLinearGroup.det g).ne_zero⟩
      invFun := fun X ↦ GeneralLinearGroup.mk'' X.val (isUnit_iff_ne_zero.mpr X.property)
      left_inv := fun _ ↦ Units.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let H : (MatrixGroup F d) ≃ₜ U :=
    { __ := E
      continuous_toFun := Units.continuous_val.subtype_mk _
      continuous_invFun := by
        apply Units.continuous_iff.mpr
        refine ⟨continuous_subtype_val, ?_⟩
        change Continuous fun X : U ↦ ((GeneralLinearGroup.mk'' X.val _)⁻¹ : (MatrixGroup F d)).val
        simp_rw [Matrix.coe_units_inv, GeneralLinearGroup.val_mk'', Matrix.inv_def,
          Ring.inverse_eq_inv]
        exact ((continuous_subtype_val.matrix_det).inv₀ (fun X ↦ X.property)).smul
          continuous_subtype_val.matrix_adjugate }
  exact hU.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding

section GroupMeasure

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

local instance : BorelSpace (MatrixGroup F d) := by
  constructor
  change MeasurableSpace.comap (Units.val : (MatrixGroup F d) → (MatrixSpace F d)) (matrixMeasurableSpace (F := F) (d := d)) = _
  rw [BorelSpace.measurable_eq (α := (MatrixSpace F d)), ← borel_comap,
    (gl_val_openEmbedding (F := F) (d := d)).isInducing.eq_induced]

local instance : LocallyCompactSpace (MatrixGroup F d) := gl_val_openEmbedding.locallyCompactSpace

local instance : SecondCountableTopology (MatrixGroup F d) := gl_val_openEmbedding.isEmbedding.secondCountableTopology

local instance : T2Space (MatrixGroup F d) := by
  have : T2Space F := field_t2
  exact gl_val_openEmbedding.isEmbedding.t2Space

private lemma gl_val_measurableEmbedding : MeasurableEmbedding (Units.val : (MatrixGroup F d) → (MatrixSpace F d)) :=
  gl_val_openEmbedding.measurableEmbedding

private def transvectionUnit (i j : Fin d) (hij : i ≠ j) (c : F) : (MatrixGroup F d) :=
  GeneralLinearGroup.mk'' (transvection i j c) (by rw [det_transvection_of_ne _ _ hij]; exact isUnit_one)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
private lemma transvectionUnit_smul_lattice (i j : Fin d) (hij : i ≠ j) (c : F)
    (hc : c ∈ 𝒪[F]) : transvectionUnit i j hij c • (lattice : Set (MatrixSpace F d)) = lattice := by
  have H (b : F) (hb : b ∈ 𝒪[F]) (X : (MatrixSpace F d)) (hX : X ∈ lattice) :
      transvectionUnit i j hij b • X ∈ lattice := by
    intro k l
    change (transvection i j b * X) k l ∈ 𝒪[F]
    by_cases h : k = i
    · subst k
      rw [transvection_mul_apply_same]
      exact (𝒪[F]).add_mem (hX _ _) ((𝒪[F]).mul_mem hb (hX _ _))
    · rw [transvection_mul_apply_of_ne _ _ _ _ h]
      exact hX _ _
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact H c hc Y hY
  · intro hX
    refine ⟨transvectionUnit i j hij (-c) • X, H (-c) ((𝒪[F]).neg_mem hc) X hX, ?_⟩
    change transvectionUnit i j hij c • (transvectionUnit i j hij (-c) • X) = X
    rw [smul_smul, show transvectionUnit i j hij c * transvectionUnit i j hij (-c) = 1 from ?_,
      one_smul]
    apply Units.ext
    change transvection i j c * transvection i j (-c) = 1
    rw [transvection_mul_transvection_same _ _ hij, add_neg_cancel, transvection_zero]

private lemma matrix_char_diagonal {t : 𝒪[F]} (ht : 𝓂[F] = Ideal.span {t})
    (D : Fin d → F) (hD : (diagonal D).det ≠ 0) (g : (MatrixGroup F d)) (hg : g.val = diagonal D) :
    distribHaarChar (MatrixSpace F d) g = absUnit (GeneralLinearGroup.det g) ^ d := by
  classical
  have hd (i : Fin d) : D i ≠ 0 := by
    rw [det_diagonal, Finset.prod_ne_zero_iff] at hD
    exact hD i (Finset.mem_univ _)
  let u (i : Fin d) : Fˣ := Units.mk0 (D i) (hd i)
  have hdet : GeneralLinearGroup.det g = ∏ i, u i := by
    apply Units.ext
    change g.val.det = _
    rw [hg, det_diagonal]
    exact (map_prod (Units.coeHom F) u Finset.univ).symm
  have hset : g • (lattice : Set (MatrixSpace F d)) =
      univ.pi (fun i ↦ univ.pi fun _ ↦ u i • (𝒪[F] : Set F)) := by
    ext X
    change (∃ Y : (MatrixSpace F d), Y ∈ lattice ∧ g • Y = X) ↔
      ∀ i ∈ (univ : Set (Fin d)), ∀ j ∈ (univ : Set (Fin d)), X i j ∈ u i • (𝒪[F] : Set F)
    simp only [mem_univ, true_implies]
    constructor
    · rintro ⟨Y, hY, rfl⟩ i j
      refine ⟨Y i j, hY i j, ?_⟩
      change D i * Y i j = (g.val * Y) i j
      rw [hg, diagonal_mul]
    · intro h
      choose Y hY hYX using h
      refine ⟨of Y, hY, ?_⟩
      ext i j
      change (g.val * of Y) i j = X i j
      rw [hg, diagonal_mul]
      exact hYX i j
  apply ENNReal.coe_injective
  have H := distribHaarChar_mul (matrixHaar (F := F) (d := d)) g (lattice : Set (MatrixSpace F d))
  rw [matrixHaar_lattice, mul_one, hset] at H
  rw [hdet, H]
  change (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : Fin d ↦ fieldHaar)
    (univ.pi fun i ↦ univ.pi fun _ ↦ u i • (𝒪[F] : Set F)) = _
  have hu (i : Fin d) : fieldHaar (u i • (𝒪[F] : Set F)) = absUnit (u i) := by
    simpa [scalar_haar_char ht, fieldHaar_integer] using
      (distribHaarChar_mul (fieldHaar (F := F)) (u i) (𝒪[F] : Set F)).symm
  simp_rw [Measure.pi_pi, hu, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [map_prod, ← Finset.prod_pow]
  push_cast
  rfl

private lemma matrix_char_transvection (T : TransvectionStruct (Fin d) F)
    (g : (MatrixGroup F d)) (hg : g.val = T.toMatrix) : distribHaarChar (MatrixSpace F d) g = absUnit (GeneralLinearGroup.det g) ^ d := by
  classical
  have hg' : g = transvectionUnit T.i T.j T.hij T.c := Units.ext hg
  have hdet : GeneralLinearGroup.det g = 1 := Units.ext (by change g.val.det = 1; rw [hg, T.det])
  rw [hdet, map_one, one_pow, hg']
  have h1 : distribHaarChar (MatrixSpace F d) (transvectionUnit T.i T.j T.hij (1 : F)) = 1 := by
    apply ENNReal.coe_injective
    have H := distribHaarChar_mul (matrixHaar (F := F) (d := d))
      (transvectionUnit T.i T.j T.hij (1 : F)) (lattice : Set (MatrixSpace F d))
    rw [transvectionUnit_smul_lattice _ _ _ _ (Subring.one_mem _), matrixHaar_lattice, mul_one] at H
    exact H
  by_cases hc : T.c = 0
  · have H : transvectionUnit T.i T.j T.hij T.c = (1 : (MatrixGroup F d)) := by
      apply Units.ext
      change transvection T.i T.j T.c = 1
      rw [hc, transvection_zero]
    rw [H, map_one]
  let D (i : Fin d) : F := if i = T.i then T.c else 1
  have hD : IsUnit (diagonal D).det := by
    rw [isUnit_iff_ne_zero, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ by by_cases h : i = T.i <;> simp [D, h, hc])
  let a : (MatrixGroup F d) := GeneralLinearGroup.mk'' (diagonal D) hD
  have hconj : a * transvectionUnit T.i T.j T.hij 1 =
      transvectionUnit T.i T.j T.hij T.c * a := by
    apply Units.ext
    change diagonal D * transvection T.i T.j 1 = transvection T.i T.j T.c * diagonal D
    simp only [transvection, Matrix.mul_add, Matrix.add_mul, mul_one, one_mul]
    congr 1
    ext i j
    rw [diagonal_mul, mul_diagonal]
    by_cases hi : i = T.i <;> by_cases hj : j = T.j
    · subst i
      subst j
      simp [D, T.hij.symm]
    · simp [Ne.symm hj]
    · simp [Ne.symm hi]
    · simp [Ne.symm hi]
  have H := congrArg (distribHaarChar (MatrixSpace F d)) hconj
  simp only [map_mul, h1, mul_one] at H
  exact mul_right_cancel₀ ((distribHaarChar_pos (A := (MatrixSpace F d)) (g := a)).ne')
    (by simpa using H.symm)

-- Diagonal matrices and transvections determine the character on all invertible matrices.
private lemma matrix_char {t : 𝒪[F]} (ht : 𝓂[F] = Ideal.span {t}) (g : (MatrixGroup F d)) :
    distribHaarChar (MatrixSpace F d) g = absUnit (GeneralLinearGroup.det g) ^ d := by
  let P (X : (MatrixSpace F d)) := ∀ u : (MatrixGroup F d), u.val = X →
    distribHaarChar (MatrixSpace F d) u = absUnit (GeneralLinearGroup.det u) ^ d
  apply (diagonal_transvection_induction_of_det_ne_zero P g.val
    (GeneralLinearGroup.det g).ne_zero (matrix_char_diagonal ht)
    matrix_char_transvection ?_) g rfl
  intro A B hA hB hPA hPB u hu
  let a : (MatrixGroup F d) := GeneralLinearGroup.mk'' A (isUnit_iff_ne_zero.mpr hA)
  let b : (MatrixGroup F d) := GeneralLinearGroup.mk'' B (isUnit_iff_ne_zero.mpr hB)
  have h : u = a * b := Units.ext hu
  rw [h, map_mul, hPA a rfl, hPB b rfl, map_mul, map_mul, mul_pow]

private lemma measure_mul_left (μM : Measure (MatrixSpace F d)) [μM.IsAddHaarMeasure]
    {t : 𝒪[F]} (ht : 𝓂[F] = Ideal.span {t}) (g : (MatrixGroup F d)) (s : Set (MatrixSpace F d)) :
    μM ((fun X ↦ g.val * X) '' s) =
      ((absUnit (GeneralLinearGroup.det g) ^ d : ℝ≥0) : ℝ≥0∞) * μM s := by
  have h := distribHaarChar_mul μM g s
  rw [matrix_char ht] at h
  exact h.symm

private lemma measure_transpose (μM : Measure (MatrixSpace F d)) [μM.IsAddHaarMeasure]
    (hM : μM (lattice : Set (MatrixSpace F d)) = 1) (s : Set (MatrixSpace F d)) : μM (transpose '' s) = μM s := by
  let A := transposeAddEquiv (Fin d) (Fin d) F
  have hcont : Continuous A := continuous_id.matrix_transpose
  have hcont' : Continuous A.symm := continuous_id.matrix_transpose
  let E : (MatrixSpace F d) ≃ₜ (MatrixSpace F d) := ⟨A.toEquiv, hcont, hcont'⟩
  have : (μM.map A).IsAddHaarMeasure := A.isAddHaarMeasure_map μM hcont hcont'
  have hnorm : (μM.map A) (lattice : Set (MatrixSpace F d)) = 1 := by
    change (μM.map E.toMeasurableEquiv) lattice = 1
    rw [E.toMeasurableEquiv.measurableEmbedding.map_apply]
    change μM (A ⁻¹' lattice) = 1
    have h : A ⁻¹' (lattice : Set (MatrixSpace F d)) = lattice := by
      ext X
      exact ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩
    rw [h, hM]
  have heq := (matrixHaar_unique (μM.map A) hnorm).trans (matrixHaar_unique μM hM).symm
  have H := E.toMeasurableEquiv.measurableEmbedding.map_apply μM (transpose '' s)
  change μM.map A (transpose '' s) = μM (transpose ⁻¹' (transpose '' s)) at H
  rw [heq, Set.preimage_image_eq _ Matrix.transpose_injective] at H
  exact H

private lemma measure_mul_right (μM : Measure (MatrixSpace F d)) [μM.IsAddHaarMeasure]
    (hM : μM (lattice : Set (MatrixSpace F d)) = 1) {t : 𝒪[F]} (ht : 𝓂[F] = Ideal.span {t}) (g : (MatrixGroup F d))
    (s : Set (MatrixSpace F d)) : μM ((fun X ↦ X * g.val) '' s) =
      ((absUnit (GeneralLinearGroup.det g) ^ d : ℝ≥0) : ℝ≥0∞) * μM s := by
  let a : (MatrixGroup F d) := GeneralLinearGroup.mk'' g.valᵀ (by
    rw [det_transpose]
    exact (GeneralLinearGroup.det g).isUnit)
  have hdet : GeneralLinearGroup.det a = GeneralLinearGroup.det g :=
    Units.ext (det_transpose g.val)
  rw [← measure_transpose μM hM ((fun X ↦ X * g.val) '' s)]
  rw [show transpose '' ((fun X ↦ X * g.val) '' s) =
      (fun X ↦ a.val * X) '' (transpose '' s) by
        rw [image_image, image_image]
        exact congrArg (fun f : (MatrixSpace F d) → (MatrixSpace F d) ↦ f '' s) (funext fun X ↦ transpose_mul X g.val)]
  rw [measure_mul_left μM ht, hdet, measure_transpose μM hM]

private def integralGL : Set (MatrixGroup F d) := range (GeneralLinearGroup.map 𝒪[F].subtype)

private def residueBox (t : 𝒪[F]) (R : Matrix (Fin d) (Fin d) 𝓀[F]) : Set (MatrixSpace F d) :=
  matrixBox (of fun i j ↦ (liftResidue (R i j) : F)) (t : F) (fun _ _ ↦ 1)

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
private lemma mem_residueBox {t : 𝒪[F]} (ht : 𝓂[F] = Ideal.span {t})
    (R : Matrix (Fin d) (Fin d) 𝓀[F]) (X : (MatrixSpace F d)) :
    X ∈ residueBox t R ↔ ∃ A : Matrix (Fin d) (Fin d) 𝒪[F],
      A.map 𝒪[F].subtype = X ∧ A.map (IsLocalRing.residue _) = R := by
  classical
  have H (i j : Fin d) : X i j ∈ cell (liftResidue (R i j) : F) (t : F) ↔
      ∃ z : 𝒪[F], (z : F) = X i j ∧ IsLocalRing.residue _ z = R i j :=
    mem_residue_cell ht _ _
  have HE : X ∈ residueBox t R ↔ ∀ i j, X i j ∈ cell (liftResidue (R i j) : F) (t : F) := by
    simp only [residueBox, matrixBox, mem_ofPred_eq, of_apply, zpow_one, cell]
  rw [HE]
  constructor
  · intro h
    choose z hz hr using fun i j ↦ (H i j).mp (h i j)
    exact ⟨of z, by ext i j; exact hz i j, by ext i j; exact hr i j⟩
  · rintro ⟨A, hX, hR⟩ i j
    exact (H i j).mpr ⟨A i j, congrArg (fun B : (MatrixSpace F d) ↦ B i j) hX,
      congrArg (fun B : Matrix (Fin d) (Fin d) 𝓀[F] ↦ B i j) hR⟩

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
private lemma integralGL_image {t : 𝒪[F]} (ht : 𝓂[F] = Ideal.span {t}) :
    (Units.val : (MatrixGroup F d) → (MatrixSpace F d)) '' integralGL =
      ⋃ r : GeneralLinearGroup (Fin d) 𝓀[F], residueBox t r.val := by
  ext X
  rw [mem_iUnion]
  constructor
  · rintro ⟨g, ⟨a, rfl⟩, rfl⟩
    refine ⟨GeneralLinearGroup.map (IsLocalRing.residue _) a, ?_⟩
    exact (mem_residueBox ht _ _).mpr ⟨a.val, rfl, rfl⟩
  · rintro ⟨r, hr⟩
    obtain ⟨A, hX, hR⟩ := (mem_residueBox ht _ _).mp hr
    have hdet : IsLocalRing.residue _ A.det ≠ 0 := by
      have H : IsLocalRing.residue _ A.det = (A.map (IsLocalRing.residue _)).det :=
        RingHom.map_det _ _
      rw [H, hR]
      exact (GeneralLinearGroup.det r).ne_zero
    let a := GeneralLinearGroup.mk'' A ((IsLocalRing.residue_ne_zero_iff_isUnit A.det).mp hdet)
    exact ⟨GeneralLinearGroup.map 𝒪[F].subtype a, ⟨a, rfl⟩, hX⟩

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
private lemma residueBox_disjoint {t : 𝒪[F]} (ht : 𝓂[F] = Ideal.span {t}) :
    Pairwise (Function.onFun Disjoint
      (fun r : GeneralLinearGroup (Fin d) 𝓀[F] ↦ (residueBox t r.val : Set (MatrixSpace F d)))) := by
  intro r s hrs
  apply Set.disjoint_left.mpr
  intro X hx hy
  obtain ⟨A, hA, hr⟩ := (mem_residueBox ht _ _).mp hx
  obtain ⟨B, hB, hs⟩ := (mem_residueBox ht _ _).mp hy
  have h : A = B := by
    ext i j
    exact congrArg (fun Y : (MatrixSpace F d) ↦ Y i j) (hA.trans hB.symm)
  exact hrs (Units.ext (hr.symm.trans (h ▸ hs)))

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
private lemma integralGL_det (g : (MatrixGroup F d)) (hg : g ∈ integralGL) :
    absUnit (GeneralLinearGroup.det g) = 1 := by
  obtain ⟨a, rfl⟩ := hg
  rw [GeneralLinearGroup.map_det]
  exact absUnit_integer (GeneralLinearGroup.det a)

private def mass (F : Type*) [Field F] [ValuativeRel F] (d : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 d, (1 - (Nat.card (IsLocalRing.ResidueField ↥𝒪[F]) : ℝ)⁻¹ ^ k)

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
private lemma mass_pos : 0 < mass F d := by
  have hq : (1 : ℝ) < residueCard F := by exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
  refine Finset.prod_pos (fun k hk ↦ sub_pos.mpr ?_)
  exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq)
    (by have := (Finset.mem_Icc.mp hk).1; omega)

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
private lemma residue_count (d : ℕ) :
    (Nat.card (GeneralLinearGroup (Fin d) 𝓀[F]) : ℝ) *
      (residueCard F : ℝ)⁻¹ ^ (d * d) = mass F d := by
  classical
  let := Fintype.ofFinite 𝓀[F]
  have hq : (1 : ℝ) < residueCard F := by exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
  have hq0 : (residueCard F : ℝ) ≠ 0 := (zero_lt_one.trans hq).ne'
  have hc : (Nat.card (GeneralLinearGroup (Fin d) 𝓀[F]) : ℝ) =
      ∏ i : Fin d, ((residueCard F : ℝ) ^ d - (residueCard F : ℝ) ^ (i : ℕ)) := by
    have hcard : residueCard F = Fintype.card 𝓀[F] := Nat.card_eq_fintype_card
    rw [Matrix.card_GL_field, Nat.cast_prod, hcard]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_sub, Nat.cast_pow, Nat.cast_pow]
    exact Nat.pow_le_pow_right (Fintype.card_pos) i.isLt.le
  have hpow : ((residueCard F : ℝ)⁻¹ ^ d) ^ d = ∏ _ : Fin d, (residueCard F : ℝ)⁻¹ ^ d := by
    simp [Finset.prod_const]
  rw [hc, pow_mul, hpow, ← Finset.prod_mul_distrib]
  unfold mass
  -- Reindex the factors by the difference between the dimension and the column index.
  refine Finset.prod_bij (fun i _ ↦ d - i.val) ?_ ?_ ?_ ?_
  · intro i _
    have := i.isLt
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    exact ⟨⟨d - k, by omega⟩, Finset.mem_univ _, by simp; omega⟩
  · intro i _
    rw [inv_pow_sub₀ hq0 i.isLt.le, sub_mul, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hq0)]
    ring

private lemma additive_mass_integralGL (μM : Measure (MatrixSpace F d)) [μM.IsAddHaarMeasure]
    (hM : μM (lattice : Set (MatrixSpace F d)) = 1) {t : 𝒪[F]} (ht : 𝓂[F] = Ideal.span {t}) :
    μM ((Units.val : (MatrixGroup F d) → (MatrixSpace F d)) '' integralGL) = ENNReal.ofReal (mass F d) := by
  classical
  let := Fintype.ofFinite 𝓀[F]
  let := Fintype.ofFinite (GeneralLinearGroup (Fin d) 𝓀[F])
  rw [integralGL_image ht, measure_iUnion (residueBox_disjoint ht)]
  · rw [matrixHaar_unique μM hM]
    simp only [residueBox, matrixHaar_box ht, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, tsum_fintype, ← Nat.card_eq_fintype_card, Nat.card_fin]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← Nat.cast_mul,
      zpow_natCast, residue_count (F := F)]
  · intro r
    exact (matrixBox_open _ (uniformizer_ne_zero ht) _).measurableSet

private lemma integralGL_measurable {t : 𝒪[F]} (ht : 𝓂[F] = Ideal.span {t}) :
    MeasurableSet (integralGL : Set (MatrixGroup F d)) := by
  apply gl_val_measurableEmbedding.measurableSet_image.mp
  rw [integralGL_image ht]
  exact MeasurableSet.iUnion (fun _ ↦ (matrixBox_open _ (uniformizer_ne_zero ht) _).measurableSet)

private def jacobian (g : (MatrixGroup F d)) : ℝ≥0∞ :=
  ((absUnit (GeneralLinearGroup.det g) ^ d : ℝ≥0) : ℝ≥0∞)

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
private lemma jacobian_mul (a b : (MatrixGroup F d)) : jacobian (a * b) = jacobian a * jacobian b := by
  simp [jacobian, mul_pow]

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
private lemma jacobian_ne_zero (g : (MatrixGroup F d)) : jacobian g ≠ 0 := by
  have H := ((Group.isUnit (GeneralLinearGroup.det g)).map absUnit).ne_zero
  unfold jacobian
  exact_mod_cast pow_ne_zero d H

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
private lemma jacobian_ne_top (g : (MatrixGroup F d)) : jacobian g ≠ ∞ := ENNReal.coe_ne_top

private def weightReal (g : (MatrixGroup F d)) : ℝ := (normalizedAbs F g.val.det)⁻¹ ^ d

private def weight (g : (MatrixGroup F d)) : ℝ≥0∞ := ENNReal.ofReal (weightReal g)

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
private lemma weight_eq (g : (MatrixGroup F d)) : weight g = (jacobian g)⁻¹ := by
  have H := ((Group.isUnit (GeneralLinearGroup.det g)).map absUnit).ne_zero
  rw [weight, weightReal, show g.val.det = (GeneralLinearGroup.det g : F) from rfl, ← absUnit_coe]
  rw [jacobian, ← ENNReal.coe_inv (pow_ne_zero d H), ← ENNReal.ofReal_coe_nnreal]
  simp only [NNReal.coe_inv, NNReal.coe_pow, inv_pow]

open scoped WithZeroTopology in
omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
private lemma weightReal_continuous : Continuous (weightReal : (MatrixGroup F d) → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro g
  have hn : (valuation F) g.val.det ≠ 0 := by simpa using (GeneralLinearGroup.det g).ne_zero
  have h : Continuous (fun x : (MatrixGroup F d) ↦ (valuation F) x.val.det) :=
    IsValuativeTopology.continuous_valuation.comp
      ((Units.continuous_val : Continuous (Units.val : (MatrixGroup F d) → (MatrixSpace F d))).matrix_det)
  have he := (WithZeroTopology.tendsto_of_ne_zero hn).mp (h.continuousAt (x := g))
  apply ContinuousAt.congr (f := fun _ : (MatrixGroup F d) ↦ weightReal g) continuousAt_const
  exact he.mono (fun x hx ↦ by
    change weightReal g = weightReal x
    unfold weightReal
    rw [abs_congr hx])

private lemma weight_measurable : Measurable (weight : (MatrixGroup F d) → ℝ≥0∞) :=
  ENNReal.continuous_ofReal.measurable.comp weightReal_continuous.measurable

-- The inverse determinant weight cancels the Jacobian of left and right multiplication.
private def densityMeasure (μM : Measure (MatrixSpace F d)) : Measure (MatrixGroup F d) :=
  (μM.comap (Units.val : (MatrixGroup F d) → (MatrixSpace F d))).withDensity weight

private lemma density_finite (μM : Measure (MatrixSpace F d)) [μM.IsAddHaarMeasure] :
    IsFiniteMeasureOnCompacts (densityMeasure μM) := by
  constructor
  intro K hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (weightReal_continuous (F := F)
    (d := d)).continuousOn
  have hle : ∀ g ∈ K, weight g ≤ ENNReal.ofReal C := fun g hg ↦
    ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) (hC g hg))
  rw [densityMeasure, withDensity_apply _ hK.measurableSet]
  apply lt_of_le_of_lt (setLIntegral_mono' hK.measurableSet hle)
  rw [lintegral_const, Measure.restrict_apply_univ, gl_val_measurableEmbedding.comap_apply]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((hK.image Units.continuous_val).measure_lt_top)

private lemma density_map_eq (μM : Measure (MatrixSpace F d)) (f : (MatrixGroup F d) ≃ᵐ (MatrixGroup F d)) (c : ℝ≥0∞)
    (hc0 : c ≠ 0) (hct : c ≠ ∞)
    (hs : ∀ s : Set (MatrixGroup F d), μM (Units.val '' (f '' s)) = c * μM (Units.val '' s))
    (hw : ∀ g, weight (f g) = c⁻¹ * weight g) :
    (densityMeasure μM).map f = densityMeasure μM := by
  let ρ := μM.comap (Units.val : (MatrixGroup F d) → (MatrixSpace F d))
  have hmap : ρ.map f.symm = c • ρ := by
    ext1 s hS
    rw [f.symm.measurableEmbedding.map_apply, ← f.image_eq_preimage_symm, Measure.smul_apply]
    change ρ (f '' s) = c * ρ s
    simp only [ρ, gl_val_measurableEmbedding.comap_apply]
    exact hs s
  have hmap' : (ρ.map f.symm).map f = ρ := by
    rw [Measure.map_map f.measurable f.symm.measurable]
    have H : (f : (MatrixGroup F d) → (MatrixGroup F d)) ∘ f.symm = id := funext f.apply_symm_apply
    rw [H, Measure.map_id]
  have hset (s : Set (MatrixGroup F d)) (hS : MeasurableSet s) :
      densityMeasure μM (f '' s) = densityMeasure μM s := by
    have H : ((ρ.map f.symm).restrict s).map f = ρ.restrict (f '' s) := by
      conv_rhs => rw [← hmap']
      rw [f.restrict_map, Set.preimage_image_eq _ f.injective]
    change ρ.withDensity weight (f '' s) = ρ.withDensity weight s
    rw [withDensity_apply _ (f.measurableEmbedding.measurableSet_image.mpr hS),
      withDensity_apply _ hS, ← H, f.measurableEmbedding.lintegral_map, hmap,
      Measure.restrict_smul, lintegral_smul_measure]
    simp_rw [hw]
    rw [lintegral_const_mul _ weight_measurable]
    exact ENNReal.mul_inv_cancel_left hc0 hct
  ext1 s hS
  rw [f.measurableEmbedding.map_apply, ← hset _ (f.measurable hS), Set.image_preimage_eq _ f.surjective]

private lemma density_left (μM : Measure (MatrixSpace F d)) [μM.IsAddHaarMeasure]
    {t : 𝒪[F]} (ht : 𝓂[F] = Ideal.span {t}) :
    (densityMeasure μM).IsMulLeftInvariant := by
  constructor
  intro g
  refine density_map_eq μM (MeasurableEquiv.mulLeft g) (jacobian g)
    (jacobian_ne_zero g) (jacobian_ne_top g) ?_ ?_
  · intro s
    change μM (Units.val '' ((fun u : (MatrixGroup F d) ↦ g * u) '' s)) = _
    rw [image_image]
    change μM ((fun u : (MatrixGroup F d) ↦ g.val * u.val) '' s) = _
    simpa only [image_image, jacobian] using measure_mul_left μM ht g (Units.val '' s)
  · intro u
    change weight (g * u) = _
    simp only [weight_eq, jacobian_mul]
    exact ENNReal.mul_inv (Or.inl (jacobian_ne_zero g)) (Or.inl (jacobian_ne_top g))

private lemma density_right (μM : Measure (MatrixSpace F d)) [μM.IsAddHaarMeasure]
    (hM : μM (lattice : Set (MatrixSpace F d)) = 1) {t : 𝒪[F]} (ht : 𝓂[F] = Ideal.span {t}) :
    (densityMeasure μM).IsMulRightInvariant := by
  constructor
  intro g
  refine density_map_eq μM (MeasurableEquiv.mulRight g) (jacobian g)
    (jacobian_ne_zero g) (jacobian_ne_top g) ?_ ?_
  · intro s
    change μM (Units.val '' ((fun u : (MatrixGroup F d) ↦ u * g) '' s)) = _
    rw [image_image]
    change μM ((fun u : (MatrixGroup F d) ↦ u.val * g.val) '' s) = _
    simpa only [image_image, jacobian] using measure_mul_right μM hM ht g (Units.val '' s)
  · intro u
    change weight (u * g) = _
    simp only [weight_eq, jacobian_mul]
    rw [ENNReal.mul_inv (Or.inl (jacobian_ne_zero u)) (Or.inl (jacobian_ne_top u)), mul_comm]

private lemma density_mass (μM : Measure (MatrixSpace F d)) [μM.IsAddHaarMeasure]
    (hM : μM (lattice : Set (MatrixSpace F d)) = 1) {t : 𝒪[F]} (ht : 𝓂[F] = Ideal.span {t}) :
    densityMeasure μM (integralGL : Set (MatrixGroup F d)) = ENNReal.ofReal (mass F d) := by
  rw [densityMeasure, withDensity_apply _ (integralGL_measurable ht)]
  calc
    _ = ∫⁻ _ in (integralGL : Set (MatrixGroup F d)), (1 : ℝ≥0∞) ∂(μM.comap (Units.val : (MatrixGroup F d) → (MatrixSpace F d))) := by
      apply setLIntegral_congr_fun (integralGL_measurable ht)
      intro g hg
      rw [weight_eq, jacobian, integralGL_det g hg, one_pow, ENNReal.coe_one, inv_one]
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, one_mul,
        gl_val_measurableEmbedding.comap_apply, additive_mass_integralGL μM hM ht]

private lemma normalized_eq (μM : Measure (MatrixSpace F d)) [μM.IsAddHaarMeasure]
    (hM : μM (lattice : Set (MatrixSpace F d)) = 1) {t : 𝒪[F]} (ht : 𝓂[F] = Ideal.span {t})
    (μ : Measure (MatrixGroup F d)) [μ.IsHaarMeasure] (hμ : μ (integralGL : Set (MatrixGroup F d)) = 1) :
    μ = glNormalizationConst F d • densityMeasure μM := by
  have := density_finite μM
  have := density_left μM ht
  have H := Measure.isMulLeftInvariant_eq_smul (densityMeasure μM) μ
  have he := congrArg (fun ν : Measure (MatrixGroup F d) ↦ ν integralGL) H
  rw [density_mass μM hM ht, Measure.smul_apply, hμ] at he
  change ENNReal.ofReal (mass F d) = (_ : ℝ≥0∞) * 1 at he
  rw [mul_one] at he
  have H' : densityMeasure μM = ENNReal.ofReal (mass F d) • μ := by
    rw [H, he]
    rfl
  change μ = ENNReal.ofReal (mass F d)⁻¹ • densityMeasure μM
  rw [ENNReal.ofReal_inv_of_pos mass_pos, H', smul_smul,
    ENNReal.inv_mul_cancel ((ENNReal.ofReal_pos.mpr mass_pos).ne') ENNReal.ofReal_ne_top, one_smul]

private lemma density_apply (μM : Measure (MatrixSpace F d)) (S : Set (MatrixGroup F d)) (hS : MeasurableSet S) :
    densityMeasure μM S =
      ∫⁻ x in (Units.val '' S), ENNReal.ofReal ((normalizedAbs F x.det)⁻¹ ^ d) ∂μM := by
  let V : (MatrixGroup F d) → (MatrixSpace F d) := Units.val
  have hV : MeasurableEmbedding V := gl_val_measurableEmbedding
  let W (x : (MatrixSpace F d)) := ENNReal.ofReal ((normalizedAbs F x.det)⁻¹ ^ d)
  rw [densityMeasure, withDensity_apply _ hS]
  change ∫⁻ g in S, W (V g) ∂(μM.comap V) = _
  rw [← hV.lintegral_map W, hV.restrict_comap, hV.map_comap, Measure.restrict_restrict]
  · rw [Set.inter_eq_self_of_subset_right (Set.image_subset_range V S)]
  · exact hV.measurableSet_range

private lemma main_aux (t : 𝒪[F]) (ht : 𝓂[F] = Ideal.span {t})
    (μM : Measure (MatrixSpace F d)) [μM.IsAddHaarMeasure] (μ : Measure (MatrixGroup F d)) [μ.IsHaarMeasure]
    (hM : μM lattice = 1) (hμ : μ integralGL = 1) :
    (∀ (a : (MatrixSpace F d)) (α : Fin d → Fin d → ℤ),
      μM (matrixBox a (t : F) α) =
        ENNReal.ofReal ((residueCard F : ℝ)⁻¹ ^ (∑ i, ∑ j, α i j))) ∧
    μ.IsMulRightInvariant ∧
    (∀ (S : Set (MatrixGroup F d)), MeasurableSet S →
      μ S = glNormalizationConst F d *
        ∫⁻ x in (Units.val '' S), ENNReal.ofReal ((normalizedAbs F x.det)⁻¹ ^ d) ∂μM) ∧
    (∀ (a : (MatrixSpace F d)) (α : Fin d → Fin d → ℤ),
      matrixBox a (t : F) α ⊆ range (Units.val : (MatrixGroup F d) → (MatrixSpace F d)) →
      μ (Units.val ⁻¹' matrixBox a (t : F) α) =
        glNormalizationConst F d * ENNReal.ofReal ((normalizedAbs F a.det)⁻¹ ^ d) *
          μM (matrixBox a (t : F) α)) := by
  have heq := normalized_eq μM hM ht μ hμ
  have hG (S : Set (MatrixGroup F d)) (hS : MeasurableSet S) :
      μ S = glNormalizationConst F d *
        ∫⁻ x in (Units.val '' S), ENNReal.ofReal ((normalizedAbs F x.det)⁻¹ ^ d) ∂μM := by
    conv_lhs => rw [heq]
    rw [Measure.smul_apply, smul_eq_mul, density_apply μM S hS]
  refine ⟨?_, ?_, hG, ?_⟩
  · intro a α
    rw [matrixHaar_unique μM hM]
    exact matrixHaar_box ht a α
  · have := density_right μM hM ht
    rw [heq]
    infer_instance
  · intro a α hbox
    have hB := (matrixBox_open a (uniformizer_ne_zero ht) α).measurableSet
    rw [hG _ (gl_val_measurableEmbedding.measurable hB), image_preimage_eq_inter_range,
      inter_eq_self_of_subset_left hbox]
    have hI :
        (∫⁻ x in matrixBox a (t : F) α, ENNReal.ofReal ((normalizedAbs F x.det)⁻¹ ^ d) ∂μM) =
          ∫⁻ _ in matrixBox a (t : F) α, ENNReal.ofReal ((normalizedAbs F a.det)⁻¹ ^ d) ∂μM := by
      apply setLIntegral_congr_fun hB
      intro x hx
      dsimp only
      rw [abs_det_box hbox hx]
    rw [hI, lintegral_const, Measure.restrict_apply_univ, mul_assoc]

end GroupMeasure

end

end OMA.Mo386701

open OMA.Mo386701 in
theorem OMA.solution : type_of% @OMA.S_mo_386701.main := by
  intro F _ _ _ _ d m hm
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have : SecondCountableTopology F := secondCountable
  have h : m = matrixMeasurableSpace (F := F) (d := d) :=
    (@BorelSpace.measurable_eq _ _ m hm).trans
      (@BorelSpace.measurable_eq _ _ (matrixMeasurableSpace (F := F) (d := d))
        (matrixBorelSpace (F := F) (d := d))).symm
  subst m
  exact main_aux
