import OMAStatements.S_arxiv_2509_06150

/-!
The polynomials `x² + yz` and `x²` have the same coordinate-section volumes below their
Newton diagrams. A section retaining both `y` and `z` has measure zero because `y = z`,
and every other section lies on the `x`-axis. The gradient of `x²` vanishes on `x = 0`.
-/

open OMA.S_arxiv_2509_06150
open MeasureTheory Set
open scoped BigOperators Classical Pointwise

namespace NewtonDiagramCounterexample

private abbrev I := Fin (2 + 1)
private abbrev Multi := I → ℕ
private abbrev RVec := I → ℝ
private abbrev CVec := I → ℂ

private def a : Multi := ![2, 0, 0]
private def b : Multi := ![0, 1, 1]

private theorem a_ne_b : a ≠ b := by
  intro h
  have h0 := congrFun h 0
  norm_num [a, b] at h0

private def coeff (c : ℂ) (α : Multi) : ℂ :=
  (if α = a then 1 else 0) + (if α = b then c else 0)

private def polynomial (c : ℂ) : ConvPowerSeries 2 where
  coeff := coeff c
  fn z := z 0 ^ 2 + c * (z 1 * z 2)
  radius := 1
  radius_pos := zero_lt_one
  hasSum_on := by
    intro z _
    convert (hasSum_ite_eq a (z 0 ^ 2)).add
      (hasSum_ite_eq b (c * (z 1 * z 2))) using 1
    funext α
    by_cases ha : α = a <;> by_cases hb : α = b
    · exact (a_ne_b (ha.symm.trans hb)).elim
    · subst α
      simp [coeff, hb]
      simp [a, Fin.prod_univ_three]
    · subst α
      simp [coeff, ha]
      simp [b, Fin.prod_univ_three]
    · simp [coeff, ha, hb]

private theorem fn_zero (c : ℂ) : (polynomial c).fn 0 = 0 := by
  simp [polynomial]

private theorem fderiv_apply (c : ℂ) (z w : CVec) :
    fderiv ℂ (polynomial c).fn z w =
      2 * z 0 * w 0 + c * (z 1 * w 2 + z 2 * w 1) := by
  let p (i : I) : CVec →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have h := ((p 0).hasFDerivAt.pow 2 (x := z)).add
    ((((p 1).hasFDerivAt (x := z)).mul ((p 2).hasFDerivAt (x := z))).const_mul c)
  have hp : HasFDerivAt (polynomial c).fn _ z := h
  rw [hp.fderiv]
  simp [p, add_mul, two_mul, mul_add]

private theorem isolated : HasIsolatedSingularityAtZero (polynomial 1) := by
  refine ⟨fn_zero 1, ?_, 1, zero_lt_one, ?_⟩
  · ext w
    simp [fderiv_apply]
  · intro z _ hz h
    apply hz
    funext i
    have h0 := congrArg (fun L : CVec →L[ℂ] ℂ => L (Pi.single 0 1)) h
    have h1 := congrArg (fun L : CVec →L[ℂ] ℂ => L (Pi.single 2 1)) h
    have h2 := congrArg (fun L : CVec →L[ℂ] ℂ => L (Pi.single 1 1)) h
    simp [fderiv_apply] at h0 h1 h2
    fin_cases i <;> assumption

private theorem not_isolated : ¬ HasIsolatedSingularityAtZero (polynomial 0) := by
  rintro ⟨_, _, r, hr, h⟩
  let z : CVec := Pi.single 1 (↑(r / 2) : ℂ)
  have hz : z ≠ 0 := by
    intro he
    have h1 : (↑(r / 2) : ℂ) = 0 := by simpa [z] using congrFun he 1
    exact (by positivity : 0 < r / 2).ne' (Complex.ofReal_eq_zero.mp h1)
  apply h z _ hz
  · ext w
    simp [fderiv_apply, z]
  · intro i
    fin_cases i <;> simp [z, Complex.norm_real, abs_of_pos hr] <;> linarith

private def scalar (e : Bool) : ℂ := if e then 1 else 0
private def series (e : Bool) : ConvPowerSeries 2 := polynomial (scalar e)
private def endpoint (e : Bool) : Multi := if e then b else a
private def realIndex (α : Multi) : RVec := fun i => α i

private theorem realIndex_nonneg (α : Multi) : 0 ≤ realIndex α := fun _ => Nat.cast_nonneg _

private theorem supp_series (e : Bool) (α : Multi) :
    α ∈ supp (series e) ↔ α = a ∨ α = endpoint e := by
  cases e <;> by_cases ha : α = a <;> by_cases hb : α = b <;>
    simp [supp, series, polynomial, scalar, coeff, endpoint, ha, hb, a_ne_b, a_ne_b.symm]

private def edge (e : Bool) : Set RVec := segment ℝ (realIndex a) (realIndex (endpoint e))

private theorem edge_repr {e : Bool} {q : RVec} (hq : q ∈ edge e) :
    ∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • realIndex a + t • realIndex (endpoint e) = q := by
  simpa only [edge, segment_eq_image, mem_image] using hq

private theorem edge_nonneg {e : Bool} {q : RVec} (hq : q ∈ edge e) : 0 ≤ q := by
  obtain ⟨t, ht, rfl⟩ := edge_repr hq
  exact add_nonneg (smul_nonneg (sub_nonneg.mpr ht.2) (realIndex_nonneg a))
    (smul_nonneg ht.1 (realIndex_nonneg (endpoint e)))

private theorem polyhedron_eq (e : Bool) :
    newtonPolyhedron (series e) = edge e + Ici (0 : RVec) := by
  let generator : Set RVec := ⋃ α ∈ supp (series e), Ici (realIndex α)
  change closure (convexHull ℝ generator) = _
  have hclosed : IsClosed (edge e + Ici (0 : RVec)) := by
    apply isClosed_Ici.add_left_of_isCompact
    rw [edge, segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have ha : realIndex a ∈ edge e := left_mem_segment ℝ _ _
  have hb : realIndex (endpoint e) ∈ edge e := right_mem_segment ℝ _ _
  apply Subset.antisymm
  · apply closure_minimal _ hclosed
    apply convexHull_min _ ((convex_segment _ _).add (convex_Ici _))
    intro u hu
    simp only [generator, mem_iUnion, mem_Ici] at hu
    obtain ⟨α, hα, hu⟩ := hu
    have hαedge : realIndex α ∈ edge e := by
      rcases (supp_series e α).mp hα with rfl | rfl
      · exact ha
      · exact hb
    exact Set.mem_add.mpr ⟨realIndex α, hαedge, u - realIndex α,
      sub_nonneg.mpr hu, add_sub_cancel (realIndex α) u⟩
  · intro u hu
    obtain ⟨q, hq, d, hd, rfl⟩ := Set.mem_add.mp hu
    obtain ⟨t, ht, rfl⟩ := edge_repr hq
    have hmem {α : Multi} (hα : α ∈ supp (series e)) :
        realIndex α + d ∈ convexHull ℝ generator := by
      apply subset_convexHull ℝ generator
      exact mem_iUnion.mpr ⟨α, mem_iUnion.mpr ⟨hα, mem_Ici.mpr (le_add_of_nonneg_right (mem_Ici.mp hd))⟩⟩
    have hA := hmem ((supp_series e a).mpr (Or.inl rfl))
    have hB := hmem ((supp_series e (endpoint e)).mpr (Or.inr rfl))
    apply subset_closure
    convert (convex_convexHull ℝ generator) hA hB (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t) using 1
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, sub_add_cancel, one_smul]

private theorem edge_subset_polyhedron (e : Bool) : edge e ⊆ newtonPolyhedron (series e) := by
  intro q hq
  rw [polyhedron_eq]
  exact Set.mem_add.mpr ⟨q, hq, 0, mem_Ici.mpr le_rfl, add_zero q⟩

private theorem weight_mono (v : I → ENNReal) {p q : RVec} (h : p ≤ q) :
    evalWeight v p ≤ evalWeight v q := by
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_right (ENNReal.ofReal_le_ofReal (h i)) _)

private theorem weight_add (v : I → ENNReal) {p q : RVec} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    evalWeight v (p + q) = evalWeight v p + evalWeight v q := by
  simp only [evalWeight, Pi.add_apply, ENNReal.ofReal_add (hp _) (hq _), mul_add,
    Finset.sum_add_distrib]

private theorem weight_smul (v : I → ENNReal) (p : RVec) {t : ℝ} (ht : 0 ≤ t) :
    evalWeight v (t • p) = ENNReal.ofReal t * evalWeight v p := by
  simp only [evalWeight, Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul ht, Finset.mul_sum,
    mul_left_comm (v _)]

private theorem weightInf_eq (e : Bool) (v : I → ENNReal) :
    weightInf (series e) v = min (evalWeight v (realIndex a))
      (evalWeight v (realIndex (endpoint e))) := by
  let m := min (evalWeight v (realIndex a)) (evalWeight v (realIndex (endpoint e)))
  change weightInf (series e) v = m
  have hle (q : RVec) (hq : q ∈ newtonPolyhedron (series e)) :
      weightInf (series e) v ≤ evalWeight v q :=
    iInf_le_of_le q (iInf_le _ hq)
  apply le_antisymm
  · exact le_min (hle _ (edge_subset_polyhedron e (left_mem_segment ℝ _ _)))
      (hle _ (edge_subset_polyhedron e (right_mem_segment ℝ _ _)))
  · apply le_iInf₂
    intro u hu
    rw [polyhedron_eq] at hu
    obtain ⟨q, hq, d, hd, rfl⟩ := Set.mem_add.mp hu
    refine le_trans ?_ (weight_mono v (le_add_of_nonneg_right hd))
    obtain ⟨t, ht, rfl⟩ := edge_repr hq
    have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rw [weight_add v (smul_nonneg ht' (realIndex_nonneg a))
      (smul_nonneg ht.1 (realIndex_nonneg _)), weight_smul v _ ht', weight_smul v _ ht.1]
    calc
      m = ENNReal.ofReal (1 - t) * m + ENNReal.ofReal t * m := by
        rw [← add_mul, ← ENNReal.ofReal_add ht' ht.1, sub_add_cancel, ENNReal.ofReal_one,
          one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_right (min_le_left _ _) _)
        (mul_le_mul_right (min_le_right _ _) _)

private theorem face_subset_edge (e : Bool) (v : I → ENNReal) (hv : ∀ i, 0 < v i) :
    compactFace (series e) v ⊆ edge e := by
  intro u hu
  obtain ⟨hu, hfinite, hweight⟩ := hu
  rw [polyhedron_eq] at hu
  obtain ⟨q, hq, d, hd, rfl⟩ := Set.mem_add.mp hu
  suffices d = 0 by simpa [this] using hq
  by_contra hne
  have hpos : 0 < evalWeight v d := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hdi : 0 < d i := lt_of_le_of_ne (hd i) (Ne.symm hi)
    exact (ENNReal.mul_pos (hv i).ne' (ENNReal.ofReal_pos.mpr hdi).ne').trans_le
      (Finset.single_le_sum (f := fun j => v j * ENNReal.ofReal (d j))
        (fun _ _ => zero_le) (Finset.mem_univ i))
  have hq_le : evalWeight v q ≤ evalWeight v (q + d) :=
    weight_mono v (le_add_of_nonneg_right hd)
  have hq_fin : evalWeight v q ≠ ⊤ := ne_top_of_le_ne_top (hweight ▸ hfinite) hq_le
  have hlt : evalWeight v q < evalWeight v (q + d) := by
    rw [weight_add v (edge_nonneg hq) hd]
    exact ENNReal.lt_add_right hq_fin hpos.ne'
  have hmin : weightInf (series e) v ≤ evalWeight v q :=
    iInf_le_of_le q (iInf_le _ (edge_subset_polyhedron e hq))
  exact (not_lt_of_ge hmin) (hweight ▸ hlt)

private theorem face_endpoint (e : Bool) (v : I → ENNReal)
    (hfin : weightInf (series e) v ≠ ⊤) :
    realIndex a ∈ compactFace (series e) v ∨
      realIndex (endpoint e) ∈ compactFace (series e) v := by
  have ha := edge_subset_polyhedron e (left_mem_segment ℝ (realIndex a) (realIndex (endpoint e)))
  have hb := edge_subset_polyhedron e (right_mem_segment ℝ (realIndex a) (realIndex (endpoint e)))
  by_cases h : evalWeight v (realIndex a) ≤ evalWeight v (realIndex (endpoint e))
  · exact Or.inl ⟨ha, hfin, by rw [weightInf_eq, min_eq_left h]⟩
  · exact Or.inr ⟨hb, hfin, by rw [weightInf_eq, min_eq_right (le_of_not_ge h)]⟩

private theorem facePartial_x (e : Bool) (v : I → ENNReal) (z : CVec)
    (ha : realIndex a ∈ compactFace (series e) v) :
    facePartial (series e) v 0 z = 2 * z 0 := by
  rw [facePartial, ← tsum_ite_eq a (fun _ => 2 * z 0)]
  apply tsum_congr
  intro α
  by_cases hα : α = a
  · subst α
    change (if realIndex a ∈ compactFace (series e) v then _ else _) = _
    rw [if_pos ha]
    simp [series, polynomial, coeff, a_ne_b]
    simp [a, Fin.prod_univ_three]
  · by_cases hβ : α = b
    · subst α
      simp only [if_neg a_ne_b.symm]
      split_ifs with h
      · simp [b]
      · rfl
    · simp [hα, series, polynomial, coeff, hβ]

private theorem facePartial_y (v : I → ENNReal) (z : CVec)
    (hb : realIndex b ∈ compactFace (series true) v) :
    facePartial (series true) v 1 z = z 2 := by
  rw [facePartial, ← tsum_ite_eq b (fun _ => z 2)]
  apply tsum_congr
  intro α
  by_cases hβ : α = b
  · subst α
    change (if realIndex b ∈ compactFace (series true) v then _ else _) = _
    rw [if_pos hb]
    simp [series, polynomial, coeff, a_ne_b.symm, scalar]
    simp [b, Fin.prod_univ_three]
  · by_cases hα : α = a
    · subst α
      simp only [if_neg a_ne_b]
      split_ifs with h
      · simp [a]
      · rfl
    · simp [hα, series, polynomial, coeff, hβ]

private theorem nondegenerate (e : Bool) : IsNewtonNondegenerate (series e) := by
  rintro v _ ⟨u, hu⟩ z hz
  rcases face_endpoint e v hu.2.1 with h | h
  · exact ⟨0, by rw [facePartial_x e v z h]; exact mul_ne_zero (by norm_num) (hz 0)⟩
  · cases e
    · exact ⟨0, by rw [facePartial_x false v z h]; exact mul_ne_zero (by norm_num) (hz 0)⟩
    · exact ⟨1, by rw [facePartial_y v z h]; exact hz 2⟩

private theorem a_in_diagram (e : Bool) : realIndex a ∈ newtonDiagram (series e) := by
  let v : I → ENNReal := fun i => if i = 0 then 1 else ⊤
  have hv (i : I) : 0 < v i := by simp [v, apply_ite (fun x : ENNReal => 0 < x)]
  have hA : evalWeight v (realIndex a) = 2 := by
    simp [evalWeight, Fin.sum_univ_three, v, realIndex, a]
  have hle : evalWeight v (realIndex a) ≤ evalWeight v (realIndex (endpoint e)) := by
    cases e
    · exact le_rfl
    · simp [evalWeight, Fin.sum_univ_three, v, realIndex, endpoint, b]
  have hinf : weightInf (series e) v = 2 := by rw [weightInf_eq, min_eq_left hle, hA]
  refine mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv, ?_⟩⟩
  exact ⟨edge_subset_polyhedron e (left_mem_segment ℝ _ _), by simp [hinf], hA.trans hinf.symm⟩

private theorem diagram_subset_edge (e : Bool) : newtonDiagram (series e) ⊆ edge e := by
  intro u hu
  simp only [newtonDiagram, mem_iUnion] at hu
  obtain ⟨v, hv, hu⟩ := hu
  exact face_subset_edge e v hv hu

private theorem diagram_subset : newtonDiagram (series false) ⊆ newtonDiagram (series true) := by
  intro u hu
  have h := diagram_subset_edge false hu
  have h' : u = realIndex a := by simpa [edge, endpoint] using h
  exact h'.symm ▸ a_in_diagram true

private theorem under_plane (e : Bool) {u : RVec} (hu : u ∈ underDiagram (series e)) :
    u 1 = u 2 := by
  obtain ⟨s, _, q, hq, rfl⟩ := hu
  obtain ⟨t, _, rfl⟩ := edge_repr (diagram_subset_edge e hq)
  cases e <;> simp [Pi.smul_apply, realIndex, endpoint, a, b]

private theorem under_subset : underDiagram (series false) ⊆ underDiagram (series true) := by
  rintro u ⟨s, hs, q, hq, rfl⟩
  exact ⟨s, hs, q, diagram_subset hq, rfl⟩

private theorem under_axis {u : RVec} (hu : u ∈ underDiagram (series true)) (hy : u 1 = 0) :
    u ∈ underDiagram (series false) := by
  obtain ⟨s, hs, q, hq, rfl⟩ := hu
  by_cases hs0 : s = 0
  · exact ⟨s, hs, realIndex a, a_in_diagram false, by simp [hs0]⟩
  obtain ⟨t, _, rfl⟩ := edge_repr (diagram_subset_edge true hq)
  have hst : s * t = 0 := by
    simpa [Pi.smul_apply, realIndex, endpoint, a, b] using hy
  have ht0 : t = 0 := (mul_eq_zero.mp hst).resolve_left hs0
  exact ⟨s, hs, realIndex a, a_in_diagram false, by simp [ht0]⟩

private theorem section_volume (J : Finset I) :
    volume (coordEmbed J ⁻¹' underDiagram (series true)) =
      volume (coordEmbed J ⁻¹' underDiagram (series false)) := by
  by_cases h : 1 ∈ J ∧ 2 ∈ J
  · obtain ⟨h1, h2⟩ := h
    let i : J := ⟨1, h1⟩
    let j : J := ⟨2, h2⟩
    let p (k : J) : (J → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj k
    let L := p i - p j
    have hij : i ≠ j := by
      intro he
      have he' : (1 : I) = 2 := congrArg Subtype.val he
      exact (by decide : (1 : I) ≠ 2) he'
    have hproper : L.ker ≠ ⊤ := by
      intro he
      have hw : Pi.single i (1 : ℝ) ∈ L.ker := by rw [he]; exact Submodule.mem_top
      have hw' : L (Pi.single i (1 : ℝ)) = 0 := LinearMap.mem_ker.mp hw
      simp [L, p, hij.symm] at hw'
    have hzero (e : Bool) : volume (coordEmbed J ⁻¹' underDiagram (series e)) = 0 := by
      apply measure_mono_null _ (Measure.addHaar_submodule volume L.ker hproper)
      intro u hu
      have he := under_plane e hu
      change L u = 0
      simpa [L, p, i, j, coordEmbed, h1, h2, sub_eq_zero] using he
    rw [hzero true, hzero false]
  · suffices he : coordEmbed J ⁻¹' underDiagram (series true) =
        coordEmbed J ⁻¹' underDiagram (series false) by rw [he]
    apply Subset.antisymm _ (preimage_mono under_subset)
    intro u hu
    apply under_axis hu
    by_cases h1 : 1 ∈ J
    · have h2 : 2 ∉ J := fun h2 => h ⟨h1, h2⟩
      simpa [coordEmbed, h2] using under_plane true hu
    · simp [coordEmbed, h1]

private theorem newtonNumber_eq :
    newtonNumber (underDiagram (series true)) = newtonNumber (underDiagram (series false)) := by
  simp only [newtonNumber, section_volume]

private theorem support_nonempty (e : Bool) : (supp (series e)).Nonempty :=
  ⟨a, (supp_series e a).mpr (Or.inl rfl)⟩

end NewtonDiagramCounterexample

open NewtonDiagramCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_06150.main) := by
  intro h
  have heven : Even (2 : ℕ) := ⟨1, rfl⟩
  exact not_isolated (h 2 (series true) (series false) (Or.inl heven) (support_nonempty true)
    (nondegenerate true) isolated (support_nonempty false) (fn_zero 0) (nondegenerate false)
    diagram_subset newtonNumber_eq)
