import OMAStatements.S_mo_492446
import Mathlib

open OMA.S_mo_492446
open scoped BigOperators ENNReal Topology
open Set Finset MeasureTheory Module Filter

namespace OMA.Mo492446

/- The coordinate simplex has volume rⁿ/n!. -/

private def standard (n : ℕ) (r : ℝ) : Set (Space n) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ r}

private theorem volume_standard (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    volume (standard n r) = ENNReal.ofReal (r ^ n / n.factorial) := by
  induction n generalizing r with
  | zero =>
    have he : standard 0 r = univ := by ext x; simp [standard, hr]
    simp [he, volume_pi]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    let s : Set (ℝ × Space n) :=
      {x | x.1 ∈ Icc 0 r ∧ x.2 ∈ standard n (r - x.1)}
    have hs : MeasurableSet s := by
      apply MeasurableSet.inter
      · exact measurableSet_Icc.preimage measurable_fst
      · change MeasurableSet {x : ℝ × Space n | x.2 ∈ standard n (r - x.1)}
        rw [show {x : ℝ × Space n | x.2 ∈ standard n (r - x.1)} =
          (⋂ i : Fin n, {x : ℝ × Space n | 0 ≤ x.2 i}) ∩
            {x : ℝ × Space n | ∑ i, x.2 i ≤ r - x.1} by ext x; simp [standard]]
        exact ((isClosed_iInter fun i : Fin n => isClosed_le continuous_const
            ((continuous_apply (A := fun _ : Fin n => ℝ) i).comp (continuous_snd : Continuous (Prod.snd : ℝ × Space n → Space n)))).inter
          (isClosed_le (continuous_finsetSum _ (fun i _ =>
            (continuous_apply (A := fun _ : Fin n => ℝ) i).comp (continuous_snd : Continuous (Prod.snd : ℝ × Space n → Space n))))
            (continuous_const.sub continuous_fst))).measurableSet
    have he : e ⁻¹' s = standard (n+1) r := by
      ext x
      change ((x 0 ∈ Icc 0 r ∧ (∀ i : Fin n, 0 ≤ x i.succ) ∧
        ∑ i : Fin n, x i.succ ≤ r - x 0) ↔ _)
      simp only [standard, Set.mem_ofPred_eq, Fin.sum_univ_succ, Fin.forall_fin_succ, Set.mem_Icc]
      have hsum : (∀ i : Fin n, 0 ≤ x i.succ) → 0 ≤ ∑ i : Fin n, x i.succ :=
        fun h => Finset.sum_nonneg fun i _ => h i
      constructor
      · rintro ⟨⟨h0, _⟩, h1, h2⟩
        exact ⟨⟨h0,h1⟩, by linarith⟩
      · rintro ⟨⟨h0,h1⟩, h2⟩
        exact ⟨⟨h0, by linarith [hsum h1]⟩, h1, by linarith⟩
    have hm : MeasurePreserving e volume
        ((volume : Measure ℝ).prod (volume : Measure (Space n))) :=
      measurePreserving_piFinSuccAbove (fun _ => volume) 0
    rw [← he, hm.measure_preimage hs.nullMeasurableSet, Measure.prod_apply hs]
    have hsec (x : ℝ) : Prod.mk x ⁻¹' s =
        if x ∈ Icc 0 r then standard n (r-x) else ∅ := by
      split_ifs with h <;> ext y <;> change (_ ∧ _) ↔ _ <;> simp only [h, true_and, false_and, Set.mem_empty_iff_false]
    simp_rw [hsec, apply_ite, measure_empty]
    simp_rw [← Set.indicator_apply (s := Icc 0 r) (f := fun x => volume (standard n (r-x)))]
    rw [lintegral_indicator measurableSet_Icc]
    rw [setLIntegral_congr_fun measurableSet_Icc (g := fun x => ENNReal.ofReal ((r-x)^n / n.factorial))
      (fun x hx => ih _ (sub_nonneg.mpr hx.2))]
    have hc : Continuous (fun x : ℝ => (r-x)^n / (n.factorial : ℝ)) := by fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc)
      ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun x hx =>
        div_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _) (Nat.cast_nonneg _)))]
    congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr]
    simp only [intervalIntegral.integral_div]
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ n) r]
    simp only [sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero n),
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_div]

private abbrev Facet {n m : ℕ} (T : LatticeTriangulation n m) := ↥T.complex.facets
private abbrev Lift (n : ℕ) := ℝ × Space n
private def vertex {n : ℕ} (x : Space n) : Lift n := (1, x)

private theorem face_facet {n m : ℕ} (T : LatticeTriangulation n m)
    {s : Finset (Space n)} (hs : s ∈ T.complex.faces) :
    ∃ a : Facet T, s ⊆ a.val := by
  obtain ⟨t, hst, ht⟩ := T.finiteFaces.exists_le_maximal hs
  exact ⟨⟨t, ht.1, fun _ hu htu => le_antisymm htu (ht.2 hu htu)⟩, hst⟩

private theorem facetCover {n m : ℕ} (T : LatticeTriangulation n m) {x : Space n}
    (hx : x ∈ dilatedSimplex n m) : ∃ a : Facet T, x ∈ convexHull ℝ (a.val : Set (Space n)) := by
  rw [← T.support, Geometry.SimplicialComplex.mem_space_iff] at hx
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨a, ha⟩ := face_facet T hs
  exact ⟨a, convexHull_mono (Finset.coe_subset.mpr ha) hx⟩

private theorem lift_indep {n m : ℕ} {T : LatticeTriangulation n m} (a : Facet T) :
    LinearIndependent ℝ (fun i : a.val => vertex i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw i
  have hh := congrArg Prod.fst hw
  have hv := congrArg Prod.snd hw
  simp [vertex, Prod.fst_sum] at hh
  simp [vertex, Prod.snd_sum] at hv
  exact (affineIndependent_iff.mp (T.complex.indep a.property.1)) _ w hh hv i (mem_univ i)

private noncomputable def liftBasis {n m : ℕ} {T : LatticeTriangulation n m}
    (a : Facet T) : Basis a.val ℝ (Lift n) := by
  letI : Nonempty a.val := (T.complex.nonempty_of_mem_faces a.property.1).to_subtype
  exact basisOfLinearIndependentOfCardEqFinrank (lift_indep a) (by
    simp [Module.finrank_prod, T.fullDimensional a.val a.property, Nat.add_comm])

@[simp] private theorem liftBasis_apply {n m : ℕ} {T : LatticeTriangulation n m}
    (a : Facet T) (i : a.val) : liftBasis a i = vertex i.val := by
  simp [liftBasis]

private noncomputable def coord {n m : ℕ} {T : LatticeTriangulation n m}
    (a : Facet T) (i : a.val) : Lift n →ₗ[ℝ] ℝ := (liftBasis a).coord i

private theorem coord_sum {n m : ℕ} {T : LatticeTriangulation n m} (a : Facet T) (y : Lift n) :
    ∑ i, coord a i y = y.1 := by
  have h := congrArg Prod.fst ((liftBasis a).sum_repr y)
  simpa [coord, vertex, Prod.fst_sum] using h

private theorem coord_expand {n m : ℕ} {T : LatticeTriangulation n m}
    (a : Facet T) (w : a.val → ℝ) (i : a.val) :
    coord a i (∑ j, w j • vertex j.val) = w i := by
  classical
  have hv (j : a.val) : coord a i (vertex j.val) = if j = i then 1 else 0 := by
    conv_lhs => arg 2; rw [← liftBasis_apply a j]
    change (liftBasis a).repr (liftBasis a j) i = _
    rw [Basis.repr_self, Finsupp.single_apply]
  simp_rw [map_sum, map_smul, smul_eq_mul, hv, mul_ite, mul_one, mul_zero]
  exact Finset.sum_ite_eq' _ _ _ |>.trans (if_pos (Finset.mem_univ i))

private theorem expand_coord {n m : ℕ} {T : LatticeTriangulation n m} (a : Facet T) (y : Lift n) :
    ∑ i, coord a i y • vertex i.val = y := by simpa [coord] using (liftBasis a).sum_repr y

private theorem coord_nonneg_and_zero_outside {n m : ℕ} {T : LatticeTriangulation n m} (a : Facet T)
    {s : Finset (Space n)} (hs : s ⊆ a.val) {x : Space n}
    (hx : x ∈ convexHull ℝ (s : Set (Space n))) :
    ∀ i : a.val, 0 ≤ coord a i (vertex x) ∧ (i.val ∉ s → coord a i (vertex x) = 0) := by
  classical
  obtain ⟨w, hw, hsum, hx⟩ := Finset.mem_convexHull'.mp hx
  let c : a.val → ℝ := fun i => if i.val ∈ s then w i.val else 0
  have he : (∑ i, c i • vertex i.val) = vertex x := by
    have hh : ∑ j ∈ a.val, (if j ∈ s then w j else 0) = ∑ j ∈ s, w j := by
      rw [← Finset.sum_subset hs (fun j _ hj => by simp [hj])]
      exact Finset.sum_congr rfl fun j hj => by simp [hj]
    have hv : ∑ j ∈ a.val, (if j ∈ s then w j else 0) • j = ∑ j ∈ s, w j • j := by
      rw [← Finset.sum_subset hs (fun j _ hj => by simp [hj])]
      exact Finset.sum_congr rfl fun j hj => by simp [hj]
    apply Prod.ext
    · simp only [vertex, Prod.fst_sum, Prod.smul_fst, smul_eq_mul, mul_one]
      exact (Finset.sum_attach a.val (fun j => if j ∈ s then w j else 0)).trans (hh.trans hsum)
    · simp only [vertex, Prod.snd_sum, Prod.smul_snd]
      exact (Finset.sum_attach a.val (fun j => (if j ∈ s then w j else 0) • j)).trans (hv.trans hx)
  intro i
  rw [← he, coord_expand]
  by_cases hi : i.val ∈ s
  · simp [c, hi, hw _ hi]
  · simp [c, hi]

private theorem hull_of_nonneg_coords {n m : ℕ} {T : LatticeTriangulation n m} (a : Facet T)
    (y : Lift n) (hy : 0 < y.1) (h : ∀ i, 0 ≤ coord a i y) :
    y.1⁻¹ • y.2 ∈ convexHull ℝ (a.val : Set (Space n)) := by
  classical
  apply mem_convexHull_of_exists_fintype (fun i : a.val => y.1⁻¹ * coord a i y) Subtype.val
  · exact fun i => mul_nonneg (inv_nonneg.mpr hy.le) (h i)
  · rw [← Finset.mul_sum, coord_sum, inv_mul_cancel₀ hy.ne']
  · exact fun i => i.property
  · have hh := congrArg Prod.snd (expand_coord a y)
    simp only [Prod.snd_sum, Prod.smul_snd, vertex] at hh
    simpa [smul_sum, mul_smul] using congrArg (fun z : Space n => y.1⁻¹ • z) hh


/- A generic direction opens the walls whose vanishing coordinates decrease along the direction. -/

private def Cone (n m : ℕ) (y : Lift n) : Prop :=
  0 ≤ y.1 ∧ (∀ i, 0 ≤ y.2 i) ∧ ∑ i, y.2 i ≤ (m : ℝ) * y.1

private def Cell {n m : ℕ} {T : LatticeTriangulation n m} (q : Lift n) (a : Facet T)
    (y : Lift n) : Prop :=
  ∀ i, 0 ≤ coord a i y ∧ (coord a i q < 0 → 0 < coord a i y)

private theorem generic {n m : ℕ} (T : LatticeTriangulation n m) (hm : 0 < m) :
    ∃ q : Lift n, Cone n m q ∧ 0 < q.1 ∧ ∀ (a : Facet T) (i : a.val), coord a i q ≠ 0 := by
  classical
  let : Finite (Facet T) := (T.finiteFaces.subset T.complex.facets_subset).to_subtype
  let D (j : Σ a : Facet T, ↥a.val) : Set (Lift n) := {y | coord j.1 j.2 y ≠ 0}
  have Dc (j : Σ a : Facet T, ↥a.val) : Continuous (coord j.1 j.2 : Lift n → ℝ) :=
    LinearMap.continuous_of_finiteDimensional _
  have ho (j : Σ a : Facet T, ↥a.val) : IsOpen (D j) := isOpen_ne_fun (Dc j) continuous_const
  have hd (j : Σ a : Facet T, ↥a.val) : Dense (D j) := by
    rw [dense_iff_inter_open]
    intro V hV hne
    have hsurj : Function.Surjective (coord j.1 j.2) := by
      intro r
      refine ⟨r • liftBasis j.1 j.2, ?_⟩
      rw [map_smul]
      change r * (liftBasis j.1).repr (liftBasis j.1 j.2) j.2 = r
      simp only [Basis.repr_self, Finsupp.single_eq_same, mul_one]
    have him := IsModuleTopology.isOpenMap_of_surjective hsurj V hV
    have hn := hne.image (coord j.1 j.2)
    obtain ⟨r, hr, hr0⟩ := dense_iff_inter_open.mp (dense_compl_singleton (0 : ℝ)) _ him hn
    obtain ⟨q, hq, rfl⟩ := hr
    exact ⟨q, hq, hr0⟩
  let V : Set (Lift n) := {y | 0 < y.1 ∧ (∀ i, 0 < y.2 i) ∧ ∑ i, y.2 i < (m : ℝ) * y.1}
  have hV : IsOpen V := by
    have hVeq : V = {y : Lift n | 0 < y.1} ∩
        ((⋂ i : Fin n, {y : Lift n | 0 < y.2 i}) ∩
          {y : Lift n | ∑ i, y.2 i < (m : ℝ) * y.1}) := by ext y; simp [V]
    rw [hVeq]
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_iInter_of_finite fun i : Fin n => isOpen_lt continuous_const
        ((continuous_apply (A := fun _ : Fin n => ℝ) i).comp continuous_snd)).inter
          (isOpen_lt (continuous_finsetSum _ (fun i _ =>
            (continuous_apply (A := fun _ : Fin n => ℝ) i).comp continuous_snd))
            (continuous_const.mul continuous_fst)))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hVne : V.Nonempty := by
    refine ⟨(1, fun _ => (m : ℝ) / (n + 1)), ?_⟩
    change 0 < (1 : ℝ) ∧ (∀ i : Fin n, 0 < (m : ℝ) / (n+1)) ∧
      ∑ _ : Fin n, (m : ℝ) / (n+1) < (m : ℝ) * 1
    refine ⟨zero_lt_one, fun _ => by positivity, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨q, hq, hD⟩ := dense_iff_inter_open.mp (dense_iInter_of_isOpen ho hd) V hV hVne
  change 0 < q.1 ∧ (∀ i, 0 < q.2 i) ∧ ∑ i, q.2 i < (m : ℝ) * q.1 at hq
  exact ⟨q, ⟨hq.1.le, fun i => (hq.2.1 i).le, hq.2.2.le⟩, hq.1,
    fun a i => Set.mem_iInter.mp hD ⟨a,i⟩⟩

private theorem cell_cover {n m : ℕ} {T : LatticeTriangulation n m} {q y : Lift n}
    (hq : Cone n m q) (hq0 : 0 < q.1) (hy : Cone n m y) :
    ∃ a : Facet T, Cell q a y := by
  let : Finite (Facet T) := (T.finiteFaces.subset T.complex.facets_subset).to_subtype
  let l := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)
  have he : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
  have hc : ∀ᶠ t : ℝ in l, ∃ a : Facet T, ∀ i, 0 ≤ coord a i (y + t • q) := by
    filter_upwards [he] with t ht
    let z := y + t • q
    have hz : 0 < z.1 := add_pos_of_nonneg_of_pos hy.1 (mul_pos ht hq0)
    have hzs : z.1⁻¹ • z.2 ∈ dilatedSimplex n m := by
      refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hz.le)
        (add_nonneg (hy.2.1 i) (mul_nonneg ht.le (hq.2.1 i))), ?_⟩
      change ∑ i, z.1⁻¹ * z.2 i ≤ (m : ℝ)
      rw [← Finset.mul_sum, ← div_eq_inv_mul, div_le_iff₀ hz]
      change ∑ i, (y.2 i + t * q.2 i) ≤ (m : ℝ) * (y.1 + t * q.1)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, mul_left_comm (m : ℝ) t]
      exact add_le_add hy.2.2 (mul_le_mul_of_nonneg_left hq.2.2 ht.le)
    obtain ⟨a, ha⟩ := facetCover T hzs
    refine ⟨a, fun i => ?_⟩
    have h := (coord_nonneg_and_zero_outside a (Finset.Subset.refl _) ha i).1
    have hzv : z = z.1 • vertex (z.1⁻¹ • z.2) := by
      apply Prod.ext
      · change z.1 = z.1 * 1; simp
      · change z.2 = z.1 • (z.1⁻¹ • z.2)
        rw [smul_smul, mul_inv_cancel₀ hz.ne', one_smul]
    change 0 ≤ coord a i z
    rw [hzv, map_smul]
    exact mul_nonneg hz.le h
  have : l.NeBot := nhdsGT_neBot 0
  obtain ⟨a, ha⟩ := frequently_exists.mp hc.frequently
  refine ⟨a, fun i => ?_⟩
  change ∃ᶠ t : ℝ in l, ∀ i, 0 ≤ coord a i (y + t • q) at ha
  have hl : Tendsto (fun t : ℝ => coord a i y + t * coord a i q) l (𝓝 (coord a i y)) := by
    have hh : Continuous (fun t : ℝ => coord a i y + t * coord a i q) := by fun_prop
    simpa [ContinuousWithinAt] using hh.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
  have hnon : 0 ≤ coord a i y := isClosed_Ici.mem_of_frequently_of_tendsto
    (ha.mono fun t ht => by simpa [map_add, map_smul, smul_eq_mul] using ht i) hl
  refine ⟨hnon, fun hneg => ?_⟩
  obtain ⟨t, hta, ht⟩ := (ha.and_eventually he).exists
  have hh := hta i
  simp only [map_add, map_smul, smul_eq_mul] at hh
  linarith [mul_neg_of_pos_of_neg ht hneg]

private theorem cell_unique {n m : ℕ} {T : LatticeTriangulation n m} {q y : Lift n}
    (hq : ∀ (a : Facet T) (i : a.val), coord a i q ≠ 0)
    {a b : Facet T} (ha : Cell q a y) (hb : Cell q b y) : a = b := by
  let l := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)
  have : l.NeBot := nhdsGT_neBot 0
  have he : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
  have hp (c : Facet T) (hc : Cell q c y) :
      ∀ᶠ t : ℝ in l, ∀ i, 0 < coord c i (y + t • q) := by
    rw [Filter.eventually_all]
    intro i
    rcases (hq c i).lt_or_gt with h | h
    · have hcont : Continuous (fun t : ℝ => coord c i y + t * coord c i q) := by fun_prop
      have hh := hcont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
      have hlim : Tendsto (fun t : ℝ => coord c i y + t * coord c i q) l (𝓝 (coord c i y)) := by
        simpa [ContinuousWithinAt] using hh
      filter_upwards [hlim.eventually (lt_mem_nhds (hc i |>.2 h))] with t ht
      simpa [map_add, map_smul, smul_eq_mul] using ht
    · filter_upwards [he] with t ht
      simpa [map_add, map_smul, smul_eq_mul] using
        add_pos_of_nonneg_of_pos (hc i |>.1) (mul_pos ht h)
  obtain ⟨t, hta, htb⟩ := ((hp a ha).and (hp b hb)).exists
  let z := y + t • q
  have hz : 0 < z.1 := by
    rw [← coord_sum a z]
    have : Nonempty a.val := (T.complex.nonempty_of_mem_faces a.property.1).to_subtype
    exact Finset.sum_pos (fun i _ => hta i) Finset.univ_nonempty
  have hx := T.complex.inter_subset_convexHull a.property.1 b.property.1
    ⟨hull_of_nonneg_coords a z hz (fun i => (hta i).le), hull_of_nonneg_coords b z hz (fun i => (htb i).le)⟩
  classical
  apply Subtype.ext
  apply a.property.2 b.property.1
  intro i hi
  by_contra hn
  have h := (coord_nonneg_and_zero_outside a (s := a.val ∩ b.val) Finset.inter_subset_left (by simpa only [Finset.coe_inter] using hx) ⟨i, hi⟩).2
    (by simp [hn])
  have hzv : vertex (z.1⁻¹ • z.2) = z.1⁻¹ • z := by
    apply Prod.ext
    · exact (inv_mul_cancel₀ hz.ne').symm
    · rfl
  rw [hzv, map_smul, smul_eq_mul] at h
  exact (mul_pos (inv_pos.mpr hz) (hta ⟨i,hi⟩)).ne' h


private def IsLattice {n : ℕ} (y : Lift n) : Prop :=
  (∃ h : ℤ, (h : ℝ) = y.1) ∧ ∀ i, ∃ z : ℤ, (z : ℝ) = y.2 i

private theorem lattice_add {n : ℕ} {x y : Lift n} (hx : IsLattice x) (hy : IsLattice y) :
    IsLattice (x+y) := by
  constructor
  · obtain ⟨a, ha⟩ := hx.1
    obtain ⟨b, hb⟩ := hy.1
    exact ⟨a+b, by push_cast; exact congrArg₂ (· + ·) ha hb⟩
  · intro i
    obtain ⟨a, ha⟩ := hx.2 i
    obtain ⟨b, hb⟩ := hy.2 i
    exact ⟨a+b, by push_cast; exact congrArg₂ (· + ·) ha hb⟩

private theorem lattice_sub {n : ℕ} {x y : Lift n} (hx : IsLattice x) (hy : IsLattice y) :
    IsLattice (x-y) := by
  constructor
  · obtain ⟨a, ha⟩ := hx.1
    obtain ⟨b, hb⟩ := hy.1
    exact ⟨a-b, by push_cast; exact congrArg₂ (· - ·) ha hb⟩
  · intro i
    obtain ⟨a, ha⟩ := hx.2 i
    obtain ⟨b, hb⟩ := hy.2 i
    exact ⟨a-b, by push_cast; exact congrArg₂ (· - ·) ha hb⟩

private theorem vertex_mem {n m : ℕ} {T : LatticeTriangulation n m} (a : Facet T) (i : a.val) :
    i.val ∈ T.complex.vertices := T.complex.down_closed a.property.1
      (Finset.singleton_subset_iff.mpr i.property) (Finset.singleton_nonempty _)

private theorem lattice_sum {n m : ℕ} {T : LatticeTriangulation n m}
    (a : Facet T) (w : a.val → ℤ) (s : Finset a.val) :
    IsLattice (∑ i ∈ s, (w i : ℝ) • vertex i.val) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨0, by simp⟩, fun _ => ⟨0, by simp⟩⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine lattice_add ⟨⟨w i, by simp [vertex]⟩, fun j => ?_⟩ ih
    obtain ⟨z, hz⟩ := T.integral i.val (vertex_mem a i) j
    exact ⟨w i * z, by simp [vertex, Int.cast_mul, hz]⟩

private noncomputable def facetEquiv {n m : ℕ} {T : LatticeTriangulation n m} (a : Facet T) :
    Fin (n+1) ≃ ↥a.val := (Finset.equivFinOfCardEq (T.fullDimensional a.val a.property)).symm

private theorem diffMatrix_sum {n : ℕ} (v : Fin (n+1) → Space n) (w : Fin (n+1) → ℝ) :
    ∑ i, w i • v i =
      (Matrix.of fun i (j : Fin n) => v j.succ i - v 0 i : Matrix (Fin n) (Fin n) ℝ).mulVec
        (fun j => w j.succ) + (∑ i, w i) • v 0 := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Fin.sum_univ_succ (f := w), Fin.sum_univ_succ]
  simp_rw [mul_comm (v _ i)]
  ring

/- The edge matrix of a unit-volume lattice simplex has determinant ±1. -/

private theorem unimodular_coord {n m : ℕ} {T : LatticeTriangulation n m} (hT : Unimodular T)
    (a : Facet T) {y : Lift n} (hy : IsLattice y) :
    ∀ i, ∃ z : ℤ, (z : ℝ) = coord a i y := by
  classical
  let e := facetEquiv a
  let v : Fin (n+1) → Space n := fun i => (e i).val
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => v j.succ i - v 0 i
  let f := Matrix.toLin' D
  have hull : convexHull ℝ (a.val : Set (Space n)) =
      (fun x : Space n => x + v 0) '' ((⇑f) '' standard n 1) := by
    ext x
    constructor
    · intro hx
      let w : Fin (n+1) → ℝ := fun i => coord a (e i) (vertex x)
      have hsum : ∑ i, w i = 1 := (e.sum_comp _).trans (coord_sum a (vertex x))
      have hn (i) : 0 ≤ w i := (coord_nonneg_and_zero_outside a (Finset.Subset.refl _) hx (e i)).1
      have hh : ∑ i, w i • v i = x := by
        rw [show (∑ i, w i • v i) = ∑ i : a.val, coord a i (vertex x) • i.val from e.sum_comp (fun i : a.val => coord a i (vertex x) • i.val)]
        simpa only [Prod.snd_sum, Prod.smul_snd, vertex] using
          congrArg Prod.snd (expand_coord a (vertex x))
      refine ⟨f (fun j => w j.succ), ⟨_, ⟨fun j => hn j.succ, ?_⟩, rfl⟩, ?_⟩
      · rw [Fin.sum_univ_succ] at hsum
        linarith [hn 0]
      · rw [diffMatrix_sum, hsum, one_smul] at hh
        exact hh
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      let w : Fin (n+1) → ℝ := Fin.cons (1 - ∑ j, u j) u
      have hsum : ∑ i, w i = 1 := by rw [Fin.sum_univ_succ]; simp [w]
      refine mem_convexHull_of_exists_fintype w v ?_ hsum (fun i => (e i).property) ?_
      · intro i
        refine Fin.cases ?_ (fun j => hu.1 j) i
        exact sub_nonneg.mpr hu.2
      · rw [diffMatrix_sum, hsum, one_smul]
        rfl
  have hdet : LinearMap.det f = D.det := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n))]
    change (LinearMap.toMatrix' (Matrix.toLin' D)).det = _
    rw [LinearMap.toMatrix'_toLin']
  have hv := hT a.val a.property
  rw [hull, Set.image_add_right, measure_preimage_add_right, Measure.addHaar_image_linearMap,
    volume_standard n 1 zero_le_one, hdet] at hv
  have hd : |D.det| = 1 := by
    have hh := congrArg ENNReal.toReal hv
    simp [ENNReal.toReal_mul, ENNReal.toReal_inv, abs_nonneg] at hh
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp at hh
    exact hh
  let vi : Fin (n+1) → Fin n → ℤ := fun i j => (T.integral _ (vertex_mem a (e i)) j).choose
  have hvi (i j) : (vi i j : ℝ) = v i j := (T.integral _ (vertex_mem a (e i)) j).choose_spec
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => vi j.succ i - vi 0 i
  let cast := Int.castRingHom ℝ
  have hM : M.map cast = D := by ext i j; simp [M, D, cast, hvi]
  have hunit : IsUnit M.det := by
    apply Int.isUnit_iff_abs_eq.mpr
    have he : (M.det : ℝ) = D.det := (cast.map_det M).trans (congrArg Matrix.det hM)
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_abs, he, hd, Int.cast_one]
  let w : Fin (n+1) → ℝ := fun i => coord a (e i) y
  have hsum : ∑ i, w i = y.1 := (e.sum_comp _).trans (coord_sum a y)
  have he : ∑ i, w i • v i = y.2 := by
    rw [show (∑ i, w i • v i) = ∑ i : a.val, coord a i y • i.val from e.sum_comp (fun i : a.val => coord a i y • i.val)]
    simpa only [Prod.snd_sum, Prod.smul_snd, vertex] using congrArg Prod.snd (expand_coord a y)
  rw [diffMatrix_sum, hsum, ← eq_sub_iff_add_eq] at he
  obtain ⟨h, hh⟩ := hy.1
  let z : Fin n → ℤ := fun i => (hy.2 i).choose - h * vi 0 i
  have hz (i) : (z i : ℝ) = (y.2 - y.1 • v 0) i := by
    simp [z, hh, hvi, (hy.2 i).choose_spec]
  let N := M⁻¹
  have hN : N.map cast * D = 1 := by
    rw [← hM, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hunit]
    exact Matrix.map_one _ (map_zero cast) (map_one cast)
  let c := Matrix.mulVec N z
  have hc : (fun i => (c i : ℝ)) = fun i => w i.succ := by
    have hm : (fun i => (c i : ℝ)) = (N.map cast).mulVec (fun i => (z i : ℝ)) := by
      ext i
      simp [c, Matrix.mulVec, dotProduct, cast]
    rw [hm, show (fun i => (z i : ℝ)) = y.2 - y.1 • v 0 from funext hz,
      ← he, Matrix.mulVec_mulVec, hN, Matrix.one_mulVec]
  intro i
  obtain ⟨j, rfl⟩ := e.surjective i
  refine Fin.cases ?_ (fun j => ⟨c j, congrFun hc j⟩) j
  refine ⟨h - ∑ i, c i, ?_⟩
  rw [Fin.sum_univ_succ] at hsum
  push_cast
  rw [hh]
  change y.1 - ∑ i, (c i : ℝ) = w 0
  rw [show (∑ i, (c i : ℝ)) = ∑ i, w i.succ from congrArg (fun u : Space n => ∑ i, u i) hc]
  linarith


private noncomputable def liftSum {n m : ℕ} {T : LatticeTriangulation n m} (a : Facet T)
    (w : a.val → ℝ) : Lift n := ∑ i, w i • vertex i.val

private theorem liftSum_cone {n m : ℕ} {T : LatticeTriangulation n m} (a : Facet T)
    (w : a.val → ℝ) (hw : ∀ i, 0 ≤ w i) : Cone n m (liftSum a w) := by
  have hv (i : a.val) : i.val ∈ dilatedSimplex n m := by
    rw [← T.support]
    exact T.complex.vertices_subset_space (vertex_mem a i)
  have hv' (i : a.val) : (∀ j, 0 ≤ i.val j) ∧ ∑ j, i.val j ≤ (m : ℝ) := hv i
  have hh : (liftSum a w).1 = ∑ i, w i := by
    simp only [liftSum, Prod.fst_sum, Prod.smul_fst, vertex, smul_eq_mul, mul_one]
  have hx (j : Fin n) : (liftSum a w).2 j = ∑ i, w i * i.val j := by
    simp only [liftSum, Prod.snd_sum, Prod.smul_snd, vertex, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨hh ▸ Finset.sum_nonneg (fun i _ => hw i), fun j => ?_, ?_⟩
  · rw [hx]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ((hv' i).1 j)
  · simp_rw [hh, hx]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [mul_comm (m : ℝ), Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv' i).2 (hw i)

private def BoxInterval (strict : Prop) (x : ℝ) : Prop := by
  classical
  exact if strict then 0 < x ∧ x ≤ 1 else 0 ≤ x ∧ x < 1

private noncomputable def peel (strict : Prop) (x : ℝ) : ℤ := by
  classical
  exact if strict then ⌈x⌉ - 1 else ⌊x⌋

private theorem boxInterval_iff (p : Prop) (x : ℝ) (z : ℤ) :
    BoxInterval p (x - (z : ℝ)) ↔ peel p x = z := by
  classical
  by_cases hp : p
  · simp only [BoxInterval, peel, if_pos hp]
    rw [sub_eq_iff_eq_add, Int.ceil_eq_iff]
    push_cast
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · simp only [BoxInterval, peel, if_neg hp]
    rw [Int.floor_eq_iff]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private theorem boxInterval_nonneg {p : Prop} {x : ℝ} (h : BoxInterval p x) :
    0 ≤ x ∧ (p → 0 < x) := by
  classical
  by_cases hp : p <;> simp [BoxInterval, hp] at h ⊢
  · exact ⟨h.1.le, h.1⟩
  · exact h.1

private theorem peel_nonneg {p : Prop} {x : ℝ} (h : 0 ≤ x) (hp : p → 0 < x) :
    0 ≤ peel p x := by
  classical
  by_cases hp' : p
  · simp only [peel, if_pos hp']
    have hh : (0 : ℝ) < (⌈x⌉ : ℝ) := (hp hp').trans_le (Int.le_ceil x)
    have hi : (0 : ℤ) < ⌈x⌉ := by exact_mod_cast hh
    omega
  · simpa only [peel, if_neg hp'] using Int.floor_nonneg.mpr h

private abbrev Layer (n m d : ℕ) :=
  {y : Lift n // Cone n m y ∧ IsLattice y ∧ y.1 = (d : ℝ)}

private abbrev Box {n m : ℕ} {T : LatticeTriangulation n m} (q : Lift n) (d : ℕ) :=
  Σ a : Facet T, {y : Lift n // IsLattice y ∧ y.1 = (d : ℝ) ∧
    ∀ i, BoxInterval (coord a i q < 0) (coord a i y)}

private abbrev Weak (n d : ℕ) := {w : Fin (n+1) → ℕ // ∑ i, w i = d}

private theorem layer_finite (n m d : ℕ) : Finite (Layer n m d) := by
  classical
  let f (y : Layer n m d) (i : Fin n) := (y.property.2.1.2 i).choose
  have hf (y : Layer n m d) (i : Fin n) : (f y i : ℝ) = y.val.2 i :=
    (y.property.2.1.2 i).choose_spec
  have hlo (y : Layer n m d) (i : Fin n) : 0 ≤ f y i := by
    exact_mod_cast (hf y i ▸ y.property.1.2.1 i)
  have hhi (y : Layer n m d) (i : Fin n) : f y i ≤ (m*d : ℕ) := by
    have hh : y.val.2 i ≤ ∑ j, y.val.2 j :=
      Finset.single_le_sum (fun j _ => y.property.1.2.1 j) (Finset.mem_univ i)
    have h := hh.trans y.property.1.2.2
    rw [y.property.2.2, ← hf] at h
    exact_mod_cast h
  apply Finite.of_injective (fun y i => (⟨f y i, hlo y i, hhi y i⟩ : ↥(Set.Icc (0 : ℤ) (m*d : ℕ))))
  intro y z h
  apply Subtype.ext
  apply Prod.ext (y.property.2.2.trans z.property.2.2.symm)
  funext i
  exact (hf y i).symm.trans ((congrArg (fun a : ↥(Set.Icc (0 : ℤ) (m*d : ℕ)) => (a.val : ℝ))
    (congrFun h i)).trans (hf z i))

private theorem weak_finite (n d : ℕ) : Finite (Weak n d) := by
  apply Finite.of_injective (fun (w : Weak n d) (i : Fin (n+1)) =>
    (⟨w.val i, Nat.lt_succ_of_le ((Finset.single_le_sum
      (fun j _ => Nat.zero_le (w.val j)) (Finset.mem_univ i)).trans_eq w.property)⟩ : Fin (d+1)))
  intro u v h
  exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

private theorem box_finite {n m : ℕ} {T : LatticeTriangulation n m} (q : Lift n) (d : ℕ) :
    Finite (Box (T := T) q d) := by
  have : Finite (Facet T) := (T.finiteFaces.subset T.complex.facets_subset).to_subtype
  have : Finite (Layer n m d) := layer_finite n m d
  apply Finite.of_injective (fun (b : Box (T := T) q d) => (b.1, (⟨b.2.val, by
    rw [← expand_coord b.1 b.2.val]
    exact liftSum_cone _ _ (fun i => (boxInterval_nonneg (b.2.property.2.2 i)).1),
    b.2.property.1, b.2.property.2.1⟩ : Layer n m d)))
  rintro ⟨a,y⟩ ⟨b,z⟩ h
  have hf := congrArg Prod.fst h
  change a = b at hf
  subst b
  have hs : y.val = z.val := congrArg (fun p : Facet T × Layer n m d => p.2.val) h
  exact congrArg (Sigma.mk a) (Subtype.ext hs)

private noncomputable def assemble {n m d : ℕ} {T : LatticeTriangulation n m}
    (q : Lift n) (b : Box (T := T) q d) (w : Fin (n+1) → ℕ) : Lift n :=
  b.2.val + liftSum b.1 (fun i => (w ((facetEquiv b.1).symm i) : ℝ))

private theorem assemble_cell {n m d : ℕ} {T : LatticeTriangulation n m}
    (q : Lift n) (b : Box (T := T) q d) (w : Fin (n+1) → ℕ) : Cell q b.1 (assemble q b w) := by
  intro i
  have h := boxInterval_nonneg (b.2.property.2.2 i)
  simp only [assemble, map_add, liftSum, coord_expand]
  exact ⟨add_nonneg h.1 (Nat.cast_nonneg _), fun hi => add_pos_of_pos_of_nonneg (h.2 hi) (Nat.cast_nonneg _)⟩

private theorem assemble_peel {n m d : ℕ} {T : LatticeTriangulation n m}
    (q : Lift n) (b : Box (T := T) q d) (w : Fin (n+1) → ℕ) (i : b.1.val) :
    peel (coord b.1 i q < 0) (coord b.1 i (assemble q b w)) =
      (w ((facetEquiv b.1).symm i) : ℤ) := by
  apply (boxInterval_iff _ _ _).mp
  simpa only [assemble, map_add, liftSum, coord_expand, Int.cast_natCast, add_sub_cancel_right]
    using b.2.property.2.2 i

private theorem liftSum_nat_height {n m : ℕ} {T : LatticeTriangulation n m}
    (a : Facet T) (w : Fin (n+1) → ℕ) :
    (liftSum a (fun i => (w ((facetEquiv a).symm i) : ℝ))).1 = (↑(∑ j, w j) : ℝ) := by
  simp only [liftSum, Prod.fst_sum, Prod.smul_fst, vertex, smul_eq_mul, mul_one, Nat.cast_sum]
  exact (facetEquiv a).symm.sum_comp (fun j => (w j : ℝ))

private theorem assemble_mem {n m d : ℕ} {T : LatticeTriangulation n m}
    (q : Lift n) (b : Box (T := T) q d) (w : Fin (n+1) → ℕ) :
    Cone n m (assemble q b w) ∧ IsLattice (assemble q b w) ∧
      (assemble q b w).1 = (↑(d + ∑ j, w j) : ℝ) := by
  constructor
  · rw [← expand_coord b.1 (assemble q b w)]
    exact liftSum_cone _ _ (fun i => (assemble_cell q b w i).1)
  · refine ⟨lattice_add b.2.property.1 ?_, ?_⟩
    · simpa only [liftSum, Int.cast_natCast] using
        lattice_sum b.1 (fun i => (w ((facetEquiv b.1).symm i) : ℤ)) Finset.univ
    · simp [assemble, Prod.fst_add, b.2.property.2.1, liftSum_nat_height]


/-- Lattice points of height (h) split into box points and nonnegative integral translates. -/
private theorem layer_count {n m : ℕ} (T : LatticeTriangulation n m) {q : Lift n}
    (hq : Cone n m q) (hq0 : 0 < q.1)
    (hgen : ∀ (a : Facet T) (i : a.val), coord a i q ≠ 0) (h : ℕ) :
    Nat.card (Layer n m h) =
      ∑ d : Fin (h+1), Nat.card (Box (T := T) q d) * Nat.card (Weak n (h-d)) := by
  classical
  let L := Σ d : Fin (h+1), Box (T := T) q d × Weak n (h-d)
  let f (z : L) : Layer n m h :=
    ⟨assemble q z.2.1 z.2.2.val, (assemble_mem q z.2.1 z.2.2.val).1,
      (assemble_mem q z.2.1 z.2.2.val).2.1, by
      rw [(assemble_mem q z.2.1 z.2.2.val).2.2, z.2.2.property,
        Nat.add_sub_of_le (Nat.le_of_lt_succ z.1.isLt)]⟩
  have fi : Function.Injective f := by
    rintro ⟨d,⟨a,x⟩,w⟩ ⟨e,⟨b,y⟩,v⟩ hxy
    have hh : assemble q (T := T) (d := d) ⟨a,x⟩ w.val =
        assemble q (T := T) (d := e) ⟨b,y⟩ v.val := congrArg Subtype.val hxy
    have hab := cell_unique hgen
      (assemble_cell q (T := T) (d := d) ⟨a,x⟩ w.val)
      (hh ▸ assemble_cell q (T := T) (d := e) ⟨b,y⟩ v.val)
    change a = b at hab
    subst b
    have hw : w.val = v.val := by
      funext i
      have h₁ := assemble_peel q (T := T) (d := d) ⟨a,x⟩ w.val (facetEquiv a i)
      have h₂ := assemble_peel q (T := T) (d := e) ⟨a,y⟩ v.val (facetEquiv a i)
      rw [hh] at h₁
      have heq : (w.val i : ℤ) = (v.val i : ℤ) := by
        simpa only [Equiv.symm_apply_apply] using h₁.symm.trans h₂
      exact_mod_cast heq
    have hx : x.val = y.val := by
      apply add_right_cancel (b := liftSum a (fun i => (v.val ((facetEquiv a).symm i) : ℝ)))
      simpa only [assemble, hw] using hh
    have hde : d = e := by
      apply Fin.ext
      have hh' : (d.val : ℝ) = e.val := x.property.2.1.symm.trans
        ((congrArg Prod.fst hx).trans y.property.2.1)
      exact_mod_cast hh'
    subst e
    have hxy' : x = y := Subtype.ext hx
    have hwv : w = v := Subtype.ext hw
    subst y
    subst v
    rfl
  have fs : Function.Surjective f := by
    intro z
    obtain ⟨a, ha⟩ := cell_cover (T := T) hq hq0 z.property.1
    let p (i : a.val) := peel (coord a i q < 0) (coord a i z.val)
    have hp (i : a.val) : 0 ≤ p i := peel_nonneg (ha i).1 (ha i).2
    let w (j : Fin (n+1)) := (p (facetEquiv a j)).toNat
    have hw (i : a.val) : (w ((facetEquiv a).symm i) : ℤ) = p i := by
      simp only [w, Equiv.apply_symm_apply, Int.toNat_of_nonneg (hp i)]
    let u := liftSum a (fun i => (w ((facetEquiv a).symm i) : ℝ))
    let y := z.val - u
    have hy (i : a.val) : BoxInterval (coord a i q < 0) (coord a i y) := by
      simp only [y, u, liftSum, map_sub, coord_expand]
      rw [← Int.cast_natCast (w ((facetEquiv a).symm i)), hw]
      exact (boxInterval_iff _ _ _).mpr rfl
    have hyl : IsLattice y := lattice_sub z.property.2.1 (by
      simpa only [u, liftSum, Int.cast_natCast] using
        lattice_sum a (fun i => (w ((facetEquiv a).symm i) : ℤ)) Finset.univ)
    have hyn : 0 ≤ y.1 := by
      rw [← coord_sum a y]
      exact Finset.sum_nonneg fun i _ => (boxInterval_nonneg (hy i)).1
    obtain ⟨b, hb⟩ := hyl.1
    have hbn : 0 ≤ b := by exact_mod_cast (hb ▸ hyn)
    let d := b.toNat
    have hd : (d : ℝ) = y.1 := by
      rw [← hb, show (b : ℝ) = ((b.toNat : ℤ) : ℝ) by rw [Int.toNat_of_nonneg hbn]]
      rfl
    have hheight : d + ∑ j, w j = h := by
      have he : y.1 + u.1 = z.val.1 := by simp [y, Prod.fst_sub]
      rw [← hd, liftSum_nat_height a w, z.property.2.2] at he
      exact_mod_cast he
    let i : Fin (h+1) := ⟨d, by omega⟩
    have hws : ∑ j, w j = h - i := by change _ = h - d; omega
    let x : Box (T := T) q i := ⟨a, y, hyl, hd.symm, hy⟩
    refine ⟨⟨i, x, ⟨w, hws⟩⟩, Subtype.ext ?_⟩
    change y + u = z.val
    exact sub_add_cancel _ _
  have hb (d : Fin (h+1)) : Finite (Box (T := T) q d × Weak n (h-d)) := by
    let := box_finite (T := T) q d
    let := weak_finite n (h-d)
    infer_instance
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨fi,fs⟩)]
  change Nat.card (Σ d : Fin (h+1), Box (T := T) q d × Weak n (h-d)) = _
  rw [Nat.card_sigma]
  simp only [Nat.card_prod]

private theorem weak_zero (n : ℕ) : Nat.card (Weak n 0) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun x y => ?_⟩, ⟨⟨0, by simp⟩⟩⟩
  have hz (x : Weak n 0) (i) : x.val i = 0 := by
    exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun j _ => Nat.zero_le (x.val j))
      (Finset.mem_univ i)).trans_eq x.property)
  exact Subtype.ext (funext fun i => (hz x i).trans (hz y i).symm)

private theorem box_count_eq {n m : ℕ} {T U : LatticeTriangulation n m} {q r : Lift n}
    (hq : Cone n m q) (hq0 : 0 < q.1) (hqg : ∀ (a : Facet T) (i : a.val), coord a i q ≠ 0)
    (hr : Cone n m r) (hr0 : 0 < r.1) (hrg : ∀ (a : Facet U) (i : a.val), coord a i r ≠ 0)
    (d : ℕ) : Nat.card (Box (T := T) q d) = Nat.card (Box (T := U) r d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have hh := (layer_count T hq hq0 hqg d).symm.trans (layer_count U hr hr0 hrg d)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hh
    have he :
        (∑ i : Fin d, Nat.card (Box (T := T) q i.castSucc) * Nat.card (Weak n (d-i.castSucc))) =
        (∑ i : Fin d, Nat.card (Box (T := U) r i.castSucc) * Nat.card (Weak n (d-i.castSucc))) := by
      exact Finset.sum_congr rfl fun i _ => by
        simpa only [Fin.val_castSucc] using congrArg (· * Nat.card (Weak n (d-i.val))) (ih _ i.isLt)
    rw [he] at hh
    simp only [Fin.val_last, Nat.sub_self, weak_zero, mul_one] at hh
    exact Nat.add_left_cancel hh


/- Each facet contributes the Boolean interval of faces containing its forced vertices. -/

private noncomputable def forced {n m : ℕ} {T : LatticeTriangulation n m} (q : Lift n)
    (a : Facet T) : Finset (Space n) := by
  classical
  exact a.val.filter fun x => ∃ h : x ∈ a.val, coord a ⟨x,h⟩ q < 0

private theorem forced_subset {n m : ℕ} {T : LatticeTriangulation n m} (q : Lift n)
    (a : Facet T) : forced q a ⊆ a.val := by
  classical
  exact Finset.filter_subset _ _

private theorem mem_forced {n m : ℕ} {T : LatticeTriangulation n m} (q : Lift n)
    (a : Facet T) (i : a.val) : i.val ∈ forced q a ↔ coord a i q < 0 := by
  classical
  simp [forced, i.property]

private noncomputable def faceVector {n : ℕ} (s : Finset (Space n)) : Lift n :=
  ∑ x ∈ s, vertex x

private theorem faceVector_height {n : ℕ} (s : Finset (Space n)) :
    (faceVector s).1 = (s.card : ℝ) := by simp [faceVector, vertex, Prod.fst_sum]

private theorem faceVector_sum {n m : ℕ} {T : LatticeTriangulation n m} (a : Facet T)
    {s : Finset (Space n)} (hs : s ⊆ a.val) :
    faceVector s = liftSum a (fun i => if i.val ∈ s then (1 : ℝ) else 0) := by
  classical
  rw [liftSum, faceVector]
  change ∑ x ∈ s, vertex x = ∑ i ∈ a.val.attach, (if i.val ∈ s then (1 : ℝ) else 0) • vertex i.val
  rw [Finset.sum_attach a.val (fun x => (if x ∈ s then (1 : ℝ) else 0) • vertex x),
    ← Finset.sum_subset hs (fun j _ hj => by simp [hj])]
  exact Finset.sum_congr rfl fun j hj => by simp [hj]

private theorem coord_faceVector {n m : ℕ} {T : LatticeTriangulation n m} (a : Facet T)
    {s : Finset (Space n)} (hs : s ⊆ a.val) (i : a.val) :
    coord a i (faceVector s) = if i.val ∈ s then 1 else 0 := by
  classical
  rw [faceVector_sum a hs]
  apply coord_expand

private theorem faceVector_cell {n m : ℕ} {T : LatticeTriangulation n m} (q : Lift n)
    (a : Facet T) {s : Finset (Space n)} (hs : s ⊆ a.val) :
    Cell q a (faceVector s) ↔ forced q a ⊆ s := by
  classical
  simp only [Cell, coord_faceVector a hs]
  constructor
  · intro hc x hx
    let i : a.val := ⟨x, forced_subset q a hx⟩
    have hh := (hc i).2 ((mem_forced q a i).mp hx)
    by_contra hn
    simp [i, hn] at hh
  · intro h i
    by_cases hi : i.val ∈ s
    · simp [hi]
    · refine ⟨by simp [hi], fun h' => (hi (h ((mem_forced q a i).mpr h'))).elim⟩

private abbrev Grade {n m : ℕ} {T : LatticeTriangulation n m} (q : Lift n) (d : ℕ) :=
  {a : Facet T // (forced q a).card = d}

private noncomputable def gradeBox {n m d : ℕ} {T : LatticeTriangulation n m} (q : Lift n)
    (a : Grade (T := T) q d) : Box (T := T) q d := by
  classical
  let s := forced q a.val
  refine ⟨a.val, faceVector s, ?_, ?_, ?_⟩
  · rw [faceVector_sum a.val (forced_subset q a.val)]
    simpa only [liftSum, apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero] using
      lattice_sum a.val (fun i => if i.val ∈ s then 1 else 0) Finset.univ
  · rw [faceVector_height, a.property]
  · intro i
    change BoxInterval (coord a.val i q < 0) (coord a.val i (faceVector (forced q a.val)))
    rw [coord_faceVector a.val (forced_subset q a.val) i]
    simp only [mem_forced]
    by_cases hi : coord a.val i q < 0 <;> simp [BoxInterval, hi]

private theorem gradeBox_injective {n m d : ℕ} {T : LatticeTriangulation n m} (q : Lift n) :
    Function.Injective (gradeBox (T := T) (d := d) q) :=
  fun _ _ h => Subtype.ext (congrArg Sigma.fst h)

private theorem gradeBox_surjective {n m d : ℕ} {T : LatticeTriangulation n m} (q : Lift n)
    (hT : Unimodular T) : Function.Surjective (gradeBox (T := T) (d := d) q) := by
  classical
  rintro ⟨a,y⟩
  have he (i : a.val) : coord a i y.val = coord a i (faceVector (forced q a)) := by
    obtain ⟨z, hz⟩ := unimodular_coord hT a y.property.1 i
    have hh := y.property.2.2 i
    simp only [coord_faceVector a (forced_subset q a), mem_forced, ← hz]
    rw [← hz] at hh
    by_cases hi : coord a i q < 0
    · simp only [BoxInterval, if_pos hi] at hh ⊢
      have h₁ : (0 : ℤ) < z := by exact_mod_cast hh.1
      have h₂ : z ≤ (1 : ℤ) := by exact_mod_cast hh.2
      have hz1 : z = 1 := by omega
      simp [hz1]
    · simp only [BoxInterval, if_neg hi] at hh ⊢
      have h₁ : (0 : ℤ) ≤ z := by exact_mod_cast hh.1
      have h₂ : z < (1 : ℤ) := by exact_mod_cast hh.2
      have hz0 : z = 0 := by omega
      simp [hz0]
  have hv : y.val = faceVector (forced q a) := by
    rw [← expand_coord a y.val]
    simp_rw [he]
    exact expand_coord a _
  have hd : (forced q a).card = d := by
    have h := y.property.2.1
    rw [hv, faceVector_height] at h
    exact_mod_cast h
  refine ⟨⟨a, hd⟩, ?_⟩
  exact congrArg (Sigma.mk a) (Subtype.ext hv.symm)

private theorem face_interval_cover {n m : ℕ} {T : LatticeTriangulation n m} {q : Lift n}
    (hq : Cone n m q) (hq0 : 0 < q.1)
    {s : Finset (Space n)} (hs : s ∈ T.complex.faces) :
    ∃ a : Facet T, s ⊆ a.val ∧ forced q a ⊆ s := by
  classical
  obtain ⟨b, hb⟩ := face_facet T hs
  have hc : Cone n m (faceVector s) := by
    rw [faceVector_sum b hb]
    apply liftSum_cone
    intro i
    split_ifs <;> norm_num
  obtain ⟨a, ha⟩ := cell_cover hq hq0 hc
  have hpos : 0 < (faceVector s).1 := by
    rw [faceVector_height]
    exact_mod_cast (T.complex.nonempty_of_mem_faces hs).card_pos
  have hnon (i : b.val) : 0 ≤ coord b i (faceVector s) := by
    rw [coord_faceVector b hb]
    split_ifs <;> norm_num
  let x := (faceVector s).1⁻¹ • (faceVector s).2
  have hx : x ∈ convexHull ℝ ((b.val ∩ a.val : Finset (Space n)) : Set (Space n)) := by
    rw [Finset.coe_inter]
    exact T.complex.inter_subset_convexHull b.property.1 a.property.1
      ⟨hull_of_nonneg_coords b _ hpos hnon, hull_of_nonneg_coords a _ hpos (fun i => (ha i).1)⟩
  have hsub : s ⊆ a.val := by
    intro j hj
    by_contra hj'
    let i : b.val := ⟨j, hb hj⟩
    have hz := (coord_nonneg_and_zero_outside b Finset.inter_subset_left hx i).2
      (by simp [i, hj'])
    have hxv : vertex x = (faceVector s).1⁻¹ • faceVector s := by
      apply Prod.ext
      · exact (inv_mul_cancel₀ hpos.ne').symm
      · rfl
    rw [hxv, map_smul, coord_faceVector b hb, if_pos hj, smul_eq_mul, mul_one] at hz
    exact (inv_pos.mpr hpos).ne' hz
  exact ⟨a, hsub, (faceVector_cell q a hsub).mp ha⟩


private abbrev FaceInterval {n m : ℕ} {T : LatticeTriangulation n m} (q : Lift n)
    (a : Facet T) (k : ℕ) :=
  {s : Finset (Space n) // s ⊆ a.val ∧ forced q a ⊆ s ∧ s.card = k+1}

private theorem faceInterval_finite {n m : ℕ} {T : LatticeTriangulation n m} (q : Lift n)
    (a : Facet T) (k : ℕ) : Finite (FaceInterval q a k) := by
  classical
  apply Finite.of_injective (fun (s : FaceInterval q a k) =>
    (⟨s.val, Finset.mem_powerset.mpr s.property.1⟩ : ↥a.val.powerset))
  intro x y he
  exact Subtype.ext (congrArg (fun z : ↥a.val.powerset => z.val) he)

private def weight (n k d : ℕ) : ℕ :=
  if d ≤ k+1 then (n+1-d).choose (k+1-d) else 0

private theorem faceInterval_count {n m : ℕ} {T : LatticeTriangulation n m} (q : Lift n)
    (a : Facet T) (k : ℕ) : Nat.card (FaceInterval q a k) = weight n k (forced q a).card := by
  classical
  let s := forced q a
  change _ = weight n k s.card
  by_cases hd : s.card ≤ k+1
  · let P := (a.val \ s).powersetCard (k+1-s.card)
    let e : FaceInterval q a k ≃ ↥P :=
      { toFun := fun x => ⟨x.val \ s, Finset.mem_powersetCard.mpr
          ⟨Finset.sdiff_subset_sdiff x.property.1 (Finset.Subset.refl _),
            by rw [Finset.card_sdiff_of_subset x.property.2.1, x.property.2.2]⟩⟩
        invFun := fun y => by
          have hy := Finset.mem_powersetCard.mp y.property
          have hy' : Disjoint y.val s := Finset.disjoint_of_subset_left hy.1 Finset.sdiff_disjoint
          refine ⟨y.val ∪ s, Finset.union_subset (hy.1.trans Finset.sdiff_subset)
            (forced_subset q a), Finset.subset_union_right, ?_⟩
          rw [Finset.card_union_of_disjoint hy', hy.2, Nat.sub_add_cancel hd]
        left_inv := fun x => Subtype.ext (Finset.sdiff_union_of_subset x.property.2.1)
        right_inv := fun y => by
          apply Subtype.ext
          have hy := (Finset.mem_powersetCard.mp y.property).1
          have hdis : Disjoint y.val s := Finset.disjoint_of_subset_left hy Finset.sdiff_disjoint
          change (y.val ∪ s) \ s = y.val
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h, fun hx =>
            Finset.disjoint_left.mp hdis h hx⟩⟩ }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (forced_subset q a), T.fullDimensional a.val a.property,
      weight, if_pos hd]
  · have : IsEmpty (FaceInterval q a k) := ⟨fun x => hd
      ((Finset.card_le_card x.property.2.1).trans_eq x.property.2.2)⟩
    simp [weight, hd]

private theorem face_count_by_grade {n m : ℕ} (T : LatticeTriangulation n m) {q : Lift n}
    (hq : Cone n m q) (hq0 : 0 < q.1)
    (hgen : ∀ (a : Facet T) (i : a.val), coord a i q ≠ 0) (k : ℕ) :
    faceCount T k = ∑ d : Fin (n+2), Nat.card (Grade (T := T) q d) * weight n k d := by
  classical
  let : Finite (Facet T) := (T.finiteFaces.subset T.complex.facets_subset).to_subtype
  let : Fintype (Facet T) := Fintype.ofFinite _
  let F : Set (Finset (Space n)) := {s | s ∈ T.complex.faces ∧ s.card = k+1}
  let f (z : Σ a : Facet T, FaceInterval q a k) : F :=
    ⟨z.2.val, T.complex.down_closed z.1.property.1 z.2.property.1
      (Finset.card_pos.mp (by rw [z.2.property.2.2]; omega)), z.2.property.2.2⟩
  have fi : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have hxy : x.val = y.val := congrArg Subtype.val h
    have he := cell_unique hgen
      ((faceVector_cell q a x.property.1).mpr x.property.2.1)
      (hxy ▸ (faceVector_cell q b y.property.1).mpr y.property.2.1)
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext hxy)
  have fs : Function.Surjective f := by
    intro x
    obtain ⟨a, ha, hs⟩ := face_interval_cover hq hq0 x.property.1
    exact ⟨⟨a,x.val,ha,hs,x.property.2⟩, rfl⟩
  let hfinite (a : Facet T) : Finite (FaceInterval q a k) := faceInterval_finite q a k
  let ρ (a : Facet T) : Fin (n+2) :=
    ⟨(forced q a).card, Nat.lt_succ_of_le ((Finset.card_le_card (forced_subset q a)).trans_eq
      (T.fullDimensional a.val a.property))⟩
  let e := Equiv.sigmaFiberEquiv ρ
  calc
    faceCount T k = Nat.card (Σ a : Facet T, FaceInterval q a k) :=
      (Nat.card_congr (Equiv.ofBijective f ⟨fi,fs⟩)).symm
    _ = ∑ a : Facet T, weight n k (ρ a) := by
      rw [Nat.card_sigma]
      exact Finset.sum_congr rfl fun a _ => faceInterval_count q a k
    _ = ∑ z : Σ d : Fin (n+2), {a // ρ a = d}, weight n k (ρ (e z)) :=
      (e.sum_comp _).symm
    _ = ∑ d : Fin (n+2), Nat.card (Grade (T := T) q d) * weight n k d := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro d _
      have hd (a : {a // ρ a = d}) :
          weight n k (ρ (e ⟨d,a⟩)) = weight n k d := by
        change weight n k (ρ a.val) = weight n k d
        rw [a.property]
      simp_rw [hd, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      have hcard : Fintype.card {a // ρ a = d} = Nat.card (Grade (T := T) q d) := by
        rw [← Nat.card_eq_fintype_card]
        apply Nat.card_congr
        exact Equiv.subtypeEquivRight (fun a => ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩)
      rw [hcard]
      rfl

private theorem compare {n m : ℕ} (hm : 0 < m) (k : ℕ)
    (T U : LatticeTriangulation n m) (hU : Unimodular U) : faceCount T k ≤ faceCount U k := by
  obtain ⟨q, hq, hq0, hqg⟩ := generic T hm
  obtain ⟨r, hr, hr0, hrg⟩ := generic U hm
  rw [face_count_by_grade T hq hq0 hqg, face_count_by_grade U hr hr0 hrg]
  apply Finset.sum_le_sum
  intro d _
  apply Nat.mul_le_mul_right
  let : Finite (Box (T := T) q d) := box_finite q d
  calc
    Nat.card (Grade (T := T) q d) ≤ Nat.card (Box (T := T) q d) :=
      Nat.card_le_card_of_injective (gradeBox q) (gradeBox_injective q)
    _ = Nat.card (Box (T := U) r d) := box_count_eq hq hq0 hqg hr hr0 hrg d
    _ = Nat.card (Grade (T := U) r d) :=
      (Nat.card_congr (Equiv.ofBijective (gradeBox r)
        ⟨gradeBox_injective r, gradeBox_surjective r hU⟩)).symm

end OMA.Mo492446

theorem OMA.solution : type_of% @OMA.S_mo_492446.main := by
  intro n m hm k _ T U hU
  exact OMA.Mo492446.compare hm k T U hU
