import OMAStatements.S_mo_469655

/-!
Littlewood's descent can be run from opposite faces along an axis that separates the
proposed congruent pair. Each descent can stop only at a stack formed by that pair.
At the common face of the stack, the walls seen by the two descents must coincide,
giving distinct neighboring cubes of twice the stack's width.
-/

open Set
open OMA.S_mo_469655

namespace OMA.CubeDissection

noncomputable section

private abbrev Axis := Fin 3
private abbrev Motion := AffineIsometryEquiv ℝ Point Point

private def coord (k : Axis) : Point →L[ℝ] ℝ := EuclideanSpace.proj k

private def basis (k : Axis) : Point := EuclideanSpace.basisFun Axis ℝ k

private theorem basis_apply (k j : Axis) : basis k j = if j = k then 1 else 0 := by
  simp [basis, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

private theorem continuous_coord (k : Axis) : Continuous (fun x : Point => x k) :=
  (coord k).continuous

private def brick (a b : Axis → ℝ) : Set Point :=
  {x | ∀ k, x k ∈ Icc (a k) (b k)}

private def openBrick (a b : Axis → ℝ) : Set Point :=
  {x | ∀ k, x k ∈ Ioo (a k) (b k)}

private theorem closed_brick (a b : Axis → ℝ) : IsClosed (brick a b) := by
  have h : brick a b = ⋂ k, (fun x : Point => x k) ⁻¹' Icc (a k) (b k) := by
    ext x; simp [brick]
  rw [h]
  exact isClosed_iInter fun k => isClosed_Icc.preimage (continuous_coord k)

private theorem open_openBrick (a b : Axis → ℝ) : IsOpen (openBrick a b) := by
  have h : openBrick a b = ⋂ k, (fun x : Point => x k) ⁻¹' Ioo (a k) (b k) := by
    ext x; simp [openBrick]
  rw [h]
  exact isOpen_iInter_of_finite fun k => isOpen_Ioo.preimage (continuous_coord k)

private theorem interior_brick (a b : Axis → ℝ) : interior (brick a b) = openBrick a b := by
  apply le_antisymm
  · intro x hx k
    have hxk := (interior_subset hx : ∀ j, x j ∈ Icc (a j) (b j)) k
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (IsOpen.mem_nhds isOpen_interior hx)
    have hb : ‖basis k‖ = 1 := (EuclideanSpace.basisFun Axis ℝ).orthonormal.norm_eq_one k
    have hp (t : ℝ) (ht : |t| < r) : x + t • basis k ∈ brick a b := by
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hb, mul_one,
        Real.norm_eq_abs]
      exact ht
    have hpos := (hp (r / 2) (by rw [abs_of_pos (by positivity)]; linarith)) k
    have hneg := (hp (-(r / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)) k
    simp [PiLp.add_apply, PiLp.smul_apply, basis_apply] at hpos hneg
    exact ⟨by linarith [hneg.1], by linarith [hpos.2]⟩
  · apply (open_openBrick a b).subset_interior_iff.mpr
    intro x hx k
    exact ⟨(hx k).1.le, (hx k).2.le⟩

private theorem convex_brick (a b : Axis → ℝ) : Convex ℝ (brick a b) := by
  have h : brick a b = ⋂ k, coord k ⁻¹' Icc (a k) (b k) := by
    ext x; simp [brick, coord]
  rw [h]
  exact convex_iInter fun k => (convex_Icc _ _).linear_preimage (coord k).toLinearMap

private def tile (F : Motion) (s : ℝ) : Set Point := F '' axisAlignedCube s

private theorem tile_mem {F : Motion} {s : ℝ} {x : Point} :
    x ∈ tile F s ↔ ∀ j, F.symm x j ∈ Icc 0 s := by
  change x ∈ F '' axisAlignedCube s ↔ F.symm x ∈ axisAlignedCube s
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨F.symm x, h, F.apply_symm_apply x⟩

private theorem tile_interior {F : Motion} {s : ℝ} {x : Point} :
    x ∈ interior (tile F s) ↔ ∀ j, F.symm x j ∈ Ioo 0 s := by
  change x ∈ interior (F.toHomeomorph '' brick (fun _ => 0) (fun _ => s)) ↔ _
  rw [← F.toHomeomorph.image_interior, interior_brick]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [openBrick, AffineIsometryEquiv.toHomeomorph] using hy
  · intro h
    exact ⟨F.symm x, h, F.apply_symm_apply x⟩

private theorem tile_closed (F : Motion) (s : ℝ) : IsClosed (tile F s) := by
  change IsClosed (F.toHomeomorph '' brick (fun _ => 0) (fun _ => s))
  exact F.toHomeomorph.isClosedMap _ (closed_brick _ _)

private theorem tile_convex (F : Motion) (s : ℝ) : Convex ℝ (tile F s) := by
  change Convex ℝ (F.toAffineEquiv.toAffineMap '' brick (fun _ => 0) (fun _ => s))
  exact (convex_brick _ _).affine_image _

private theorem tile_closure (F : Motion) {s : ℝ} (hs : 0 < s) :
    closure (interior (tile F s)) = tile F s := by
  rw [(tile_convex F s).closure_interior_eq_closure_of_nonempty_interior,
    (tile_closed F s).closure_eq]
  refine ⟨F (WithLp.toLp 2 (fun _ : Axis => s / 2)), tile_interior.mpr ?_⟩
  intro j
  simp only [F.symm_apply_apply]
  change 0 < s / 2 ∧ s / 2 < s
  constructor <;> linarith

private def row (F : Motion) (k j : Axis) : ℝ :=
  F.symm.linearIsometryEquiv (basis k) j

private theorem row_apply (F : Motion) (k : Axis) (x : Point) :
    F x k = F 0 k + ∑ j : Axis, row F k j * x j := by
  have ha : F x = F.linearIsometryEquiv x + F 0 := by
    simpa using F.map_vadd (0 : Point) x
  rw [ha, PiLp.add_apply, add_comm]
  congr 1
  change _ = ∑ j : Axis, _ * _
  rw [← EuclideanSpace.inner_basisFun_real, ← F.symm.linearIsometryEquiv.inner_map_map]
  have hlin : F.symm.linearIsometryEquiv (F.linearIsometryEquiv x) = x := by
    change F.symm.linear (F.linear x) = x
    simp
  rw [hlin, PiLp.inner_apply]
  simp [row, basis, mul_comm]

private theorem inv_move (F : Motion) (k j : Axis) (x : Point) (t : ℝ) :
    F.symm (x + t • basis k) j = F.symm x j + t * row F k j := by
  have h := F.symm.map_vadd x (t • basis k)
  change F.symm (t • basis k + x) = _ + _ at h
  rw [add_comm x, h, map_smul, PiLp.add_apply, PiLp.smul_apply, add_comm]
  rfl

private theorem row_nonzero (F : Motion) (k : Axis) : ∃ j, row F k j ≠ 0 := by
  by_contra! h
  have he : F.symm.linearIsometryEquiv (basis k) = 0 := by
    ext j
    exact h j
  have hz : basis k = 0 := F.symm.linearIsometryEquiv.injective (by simpa using he)
  have := congrArg (fun x : Point => x k) hz
  simp [basis_apply] at this

private theorem row_sq_sum (F : Motion) (k : Axis) : ∑ j, (row F k j)^2 = 1 := by
  have h := F.symm.linearIsometryEquiv.inner_map_map (basis k) (basis k)
  have hb : inner ℝ (basis k) (basis k) = 1 :=
    by
      rw [real_inner_self_eq_norm_sq]
      have hb' : ‖basis k‖ = 1 := (EuclideanSpace.basisFun Axis ℝ).orthonormal.norm_eq_one k
      rw [hb', one_pow]
  rw [hb, PiLp.inner_apply] at h
  simpa [row, pow_two] using h

private def lowerVertex (F : Motion) (s : ℝ) (k : Axis) : Point :=
  WithLp.toLp 2 (fun j => if row F k j < 0 then s else 0)

private def upperVertex (F : Motion) (s : ℝ) (k : Axis) : Point :=
  WithLp.toLp 2 (fun j => if row F k j < 0 then 0 else s)

private def low (F : Motion) (s : ℝ) (k : Axis) := F (lowerVertex F s k) k
private def high (F : Motion) (s : ℝ) (k : Axis) := F (upperVertex F s k) k

private theorem lowerVertex_mem (F : Motion) {s : ℝ} (hs : 0 ≤ s) (k : Axis) :
    lowerVertex F s k ∈ axisAlignedCube s := by
  intro j
  change (if row F k j < 0 then s else 0) ∈ Icc 0 s
  split <;> simp [hs]

private theorem upperVertex_mem (F : Motion) {s : ℝ} (hs : 0 ≤ s) (k : Axis) :
    upperVertex F s k ∈ axisAlignedCube s := by
  intro j
  change (if row F k j < 0 then 0 else s) ∈ Icc 0 s
  split <;> simp [hs]

private theorem low_term {F : Motion} {s : ℝ} {k j : Axis} {x : Point}
    (hx : x j ∈ Icc 0 s) :
    row F k j * lowerVertex F s k j ≤ row F k j * x j := by
  change _ * (if _ then _ else _) ≤ _
  split_ifs with h
  · exact mul_le_mul_of_nonpos_left hx.2 h.le
  · exact mul_le_mul_of_nonneg_left hx.1 (le_of_not_gt h)

private theorem high_term {F : Motion} {s : ℝ} {k j : Axis} {x : Point}
    (hx : x j ∈ Icc 0 s) :
    row F k j * x j ≤ row F k j * upperVertex F s k j := by
  change _ ≤ _ * (if _ then _ else _)
  split_ifs with h
  · exact mul_le_mul_of_nonpos_left hx.1 h.le
  · exact mul_le_mul_of_nonneg_left hx.2 (le_of_not_gt h)

private theorem coordinate_bounds {F : Motion} {s : ℝ} {x : Point}
    (hx : x ∈ tile F s) (k : Axis) : x k ∈ Icc (low F s k) (high F s k) := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hy' : ∀ j, y j ∈ Icc 0 s := hy
  constructor
  · rw [low, row_apply F k (lowerVertex F s k), row_apply F k y]
    exact add_le_add_right (Finset.sum_le_sum fun j _ => low_term (hy' j)) _
  · rw [high, row_apply F k (upperVertex F s k), row_apply F k y]
    exact add_le_add_right (Finset.sum_le_sum fun j _ => high_term (hy' j)) _

private theorem low_eq_vertex {F : Motion} {s : ℝ} {x : Point} {k j : Axis}
    (hx : x ∈ tile F s) (he : x k = low F s k) (hj : row F k j ≠ 0) :
    F.symm x j = lowerVertex F s k j := by
  have hz : (∑ l, row F k l * F.symm x l) =
      ∑ l, row F k l * lowerVertex F s k l := by
    have hh := row_apply F k (F.symm x)
    rw [F.apply_symm_apply] at hh
    rw [hh, low, row_apply F k (lowerVertex F s k), add_right_inj] at he
    exact he
  have heq : ∀ l : Axis, row F k l * lowerVertex F s k l = row F k l * F.symm x l :=
    fun l => (Finset.sum_eq_sum_iff_of_le (fun l _ => low_term (tile_mem.mp hx l))).mp
      hz.symm l (Finset.mem_univ _)
  exact (mul_left_cancel₀ hj (heq j)).symm

private def aligned (F : Motion) (k : Axis) : Prop :=
  ∃ j, row F k j ≠ 0 ∧ ∀ l, l ≠ j → row F k l = 0

private theorem aligned_row {F : Motion} {k : Axis} (h : aligned F k) :
    ∃ j, (row F k j = 1 ∨ row F k j = -1) ∧
      ∀ l, l ≠ j → row F k l = 0 := by
  obtain ⟨j, hj, hz⟩ := h
  have hsum : ∑ l, (row F k l)^2 = (row F k j)^2 :=
    Finset.sum_eq_single j (fun l _ hl => by simp [hz l hl]) (by simp)
  have hsq := row_sq_sum F k
  rw [hsum] at hsq
  exact ⟨j, by rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (one_pow 2).symm) with h | h <;> simp [h], hz⟩

private theorem aligned_move {F : Motion} {s : ℝ} {k : Axis} {x : Point} {t : ℝ}
    (ha : aligned F k) (hx : x ∈ tile F s)
    (ht : x k + t ∈ Icc (low F s k) (high F s k)) :
    x + t • basis k ∈ tile F s := by
  obtain ⟨j, hj, hz⟩ := aligned_row ha
  have form (y : Point) : F y k = F 0 k + row F k j * y j := by
    rw [row_apply, Finset.sum_eq_single j (fun l _ hl => by simp [hz l hl]) (by simp)]
  have he := form (F.symm (x + t • basis k))
  simp [PiLp.add_apply, PiLp.smul_apply, basis_apply] at he
  have hlow : low F s k = F 0 k + row F k j * lowerVertex F s k j := form _
  have hhigh : high F s k = F 0 k + row F k j * upperVertex F s k j := form _
  apply tile_mem.mpr
  intro l
  rcases eq_or_ne l j with rfl | hl
  · rw [hlow, hhigh, he] at ht
    change _ + _ * (if _ then _ else _) ≤ _ ∧ _ ≤ _ + _ * (if _ then _ else _) at ht
    rcases hj with hj | hj
    · norm_num [hj] at ht
      exact ht
    · norm_num [hj] at ht
      constructor <;> linarith [ht.1, ht.2]
  · simpa [inv_move, hz l hl] using tile_mem.mp hx l


/-- The lines through the lowest face of a cube with an oblique axis miss a dense open set. -/
private theorem avoid_low_face (F : Motion) (s : ℝ) (k : Axis) (h : ¬ aligned F k) :
    ∃ U : Set Point, IsOpen U ∧ Dense U ∧
      ∀ x ∈ U, ∀ t : ℝ, x + t • basis k ∈ tile F s →
        (x + t • basis k) k ≠ low F s k := by
  obtain ⟨a, ha⟩ := row_nonzero F k
  have hb' : ¬ ∀ b, b ≠ a → row F k b = 0 := fun hb => h ⟨a, ha, hb⟩
  push Not at hb'
  obtain ⟨b, hba, hb⟩ := hb'
  let L : Point →L[ℝ] ℝ := row F k b • coord a - row F k a • coord b
  have eval (y : Point) : L y = row F k b * y a - row F k a * y b := rfl
  have surj : Function.Surjective L := by
    intro z
    refine ⟨(z / row F k b) • basis a, ?_⟩
    rw [eval]
    simp [PiLp.smul_apply, basis_apply, hba]
    field_simp
  let c := L (lowerVertex F s k)
  let U := (fun x => L (F.symm x)) ⁻¹' ({c}ᶜ : Set ℝ)
  have hopen : IsOpenMap (fun x => L (F.symm x)) :=
    (L.isOpenMap surj).comp F.symm.toHomeomorph.isOpenMap
  have hd : Dense ({c}ᶜ : Set ℝ) := dense_compl_singleton c
  refine ⟨U, isClosed_singleton.isOpen_compl.preimage (L.continuous.comp F.symm.continuous),
    hd.preimage hopen, ?_⟩
  intro x hx t ht he
  have hx' : L (F.symm x) ≠ c := hx
  apply hx'
  calc
    L (F.symm x) = L (F.symm (x + t • basis k)) := by
      rw [eval, eval, inv_move F k a, inv_move F k b]
      ring
    _ = c := by rw [eval, low_eq_vertex ht he ha, low_eq_vertex ht he hb]; rfl

private theorem move_apply (x : Point) (t : ℝ) (k j : Axis) :
    (x + t • basis k) j = x j + t * (if j = k then 1 else 0) := by
  simp [PiLp.add_apply, PiLp.smul_apply, basis_apply]

private theorem interior_misses_other {A B : Set Point} (h : Disjoint (interior A) (interior B))
    (hB : closure (interior B) = B) : Disjoint (interior A) B := by
  rw [← hB]
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨y, hyA, hyB⟩ := (mem_closure_iff.mp hy) _ isOpen_interior hx
  exact Set.disjoint_left.mp h hyA hyB

/-- At the lowest height attained by a misaligned tile, the aligned tiles have constant
horizontal section in the open slab up to their next endpoint. -/
private theorem all_aligned {ι : Type} [Finite ι] (F : ι → Motion) (s : ι → ℝ)
    (hs : ∀ i, 0 < s i)
    (cover : (⋃ i, tile (F i) (s i)) = axisAlignedCube 1)
    (disj : Pairwise fun i j => Disjoint (interior (tile (F i) (s i)))
      (interior (tile (F j) (s j)))) (k : Axis) : ∀ i, aligned (F i) k := by
  classical
  by_contra! h
  let Bad := {i | ¬ aligned (F i) k}
  let l i := low (F i) (s i) k
  let u i := high (F i) (s i) k
  obtain ⟨i₀, hi₀, hmin⟩ := Bad.exists_min_image l (Set.toFinite _) h
  let a := l i₀
  have hlo i (hi : i ∈ Bad) : a ≤ l i := hmin i hi
  have sub i : tile (F i) (s i) ⊆ axisAlignedCube 1 :=
    cover ▸ subset_iUnion (fun i => tile (F i) (s i)) i
  have pt : F i₀ (lowerVertex (F i₀) (s i₀) k) ∈ tile (F i₀) (s i₀) :=
    mem_image_of_mem _ (lowerVertex_mem _ (hs _).le _)
  have ha0 : 0 ≤ a := (sub i₀ pt k).1
  have hi_int : (interior (tile (F i₀) (s i₀))).Nonempty := by
    refine ⟨F i₀ (WithLp.toLp 2 (fun _ : Axis => s i₀ / 2)), tile_interior.mpr ?_⟩
    intro j
    rw [(F i₀).symm_apply_apply]
    change 0 < s i₀ / 2 ∧ s i₀ / 2 < s i₀
    constructor <;> linarith [hs i₀]
  have ha1 : a < 1 := by
    obtain ⟨x, hx⟩ := hi_int
    have hu := interior_mono (sub i₀) hx
    change x ∈ interior (brick (fun _ => 0) (fun _ => 1)) at hu
    rw [interior_brick] at hu
    exact (coordinate_bounds (interior_subset hx) k).1.trans_lt (hu k).2
  let endpoints := (range l ∪ range u ∪ {1}) ∩ Ioi a
  have hfin : endpoints.Finite :=
    (((Set.finite_range l).union (Set.finite_range u)).union (Set.finite_singleton _)).inter_of_left _
  obtain ⟨d, hd, hdmin⟩ := endpoints.exists_min_image id hfin
    ⟨1, Or.inr (mem_singleton _), ha1⟩
  have had : a < d := hd.2
  have hd1 : d ≤ 1 := hdmin 1 ⟨Or.inr (mem_singleton _), ha1⟩
  have next (z : ℝ) (hz : z ∈ range l ∪ range u) (haz : a < z) : d ≤ z :=
    hdmin z ⟨Or.inl hz, haz⟩
  choose U hUo hUd hU using fun j : Bad => avoid_low_face (F j) (s j) k j.2
  let V := interior (tile (F i₀) (s i₀)) ∩ {x : Point | x k < d}
  have hVo : IsOpen V := isOpen_interior.inter (isOpen_lt (continuous_coord k) continuous_const)
  have hVn : V.Nonempty := by
    have hp : F i₀ (lowerVertex (F i₀) (s i₀) k) ∈ closure (interior (tile (F i₀) (s i₀))) := by
      rw [tile_closure _ (hs _)]
      exact pt
    have hopen : IsOpen {x : Point | x k < d} := isOpen_lt (continuous_coord k) continuous_const
    have hp' := (mem_closure_iff.mp hp) _ hopen had
    obtain ⟨p, hp₁, hp₂⟩ := hp'
    exact ⟨p, hp₂, hp₁⟩
  obtain ⟨x, hxU, hxV⟩ := (dense_iInter_of_isOpen hUo hUd).exists_mem_open hVo hVn
  have hxa : a ≤ x k := (coordinate_bounds (interior_subset hxV.1) k).1
  let line (z : ℝ) := x + (z - x k) • basis k
  have hline : Continuous line := continuous_const.add
    ((continuous_id.sub continuous_const).smul continuous_const)
  have linek (z : ℝ) : line z k = z := by simp [line, basis_apply]
  have lineother (z : ℝ) (j : Axis) (hj : j ≠ k) : line z j = x j := by
    simp [line, basis_apply, hj]
  let B := ⋃ j : Bad, tile (F j) (s j)
  have hB : IsClosed B := isClosed_iUnion_of_finite fun j : Bad => tile_closed (F j) (s j)
  have hseg : Ioo a d ⊆ line ⁻¹' B := by
    intro z hz
    have hp : line z ∈ axisAlignedCube 1 := by
      intro j
      rcases eq_or_ne j k with rfl | hj
      · rw [linek]
        exact ⟨ha0.trans hz.1.le, hz.2.le.trans hd1⟩
      · rw [lineother z j hj]
        exact sub i₀ (interior_subset hxV.1) j
    rw [← cover, mem_iUnion] at hp
    obtain ⟨j, hj⟩ := hp
    by_cases hjbad : j ∈ Bad
    · exact mem_iUnion.mpr ⟨⟨j, hjbad⟩, hj⟩
    have hjgood : aligned (F j) k := not_not.mp hjbad
    have hzj := coordinate_bounds hj k
    rw [linek] at hzj
    have hlj : l j ≤ a := by
      by_contra! hh
      exact (not_le_of_gt hz.2) ((next _ (Or.inl ⟨j, rfl⟩) hh).trans hzj.1)
    have huj : d ≤ u j := next _ (Or.inr ⟨j, rfl⟩) (hz.1.trans_le hzj.2)
    have hm : line z + (x k - z) • basis k = x := by
      ext q
      simp only [move_apply, line]
      split <;> ring
    have hxj : x ∈ tile (F j) (s j) := by
      rw [← hm]
      apply aligned_move hjgood hj
      rw [linek]
      simp only [add_sub_cancel]
      exact ⟨hlj.trans hxa, hxV.2.le.trans huj⟩
    have hij : i₀ ≠ j := by
      rintro rfl
      exact hjbad hi₀
    exact (Set.disjoint_left.mp (interior_misses_other (disj hij) (tile_closure _ (hs _)))
      hxV.1 hxj).elim
  have hlimit := closure_minimal hseg (hB.preimage hline)
  rw [closure_Ioo had.ne] at hlimit
  have hp : line a ∈ B := hlimit (left_mem_Icc.mpr had.le)
  obtain ⟨j, hj⟩ := mem_iUnion.mp hp
  have hlj := (coordinate_bounds hj k).1
  rw [linek] at hlj
  exact hU j x (mem_iInter.mp hxU j) (a - x k) hj
    ((linek a).trans (le_antisymm hlj (hlo j j.2)).symm)


private theorem aligned_interval (F : Motion) (s : ℝ) (k : Axis) (ha : aligned F k) :
    ∃ j, (∀ l, l ≠ j → row F k l = 0) ∧
      (∀ y : Point, F y k ∈ Icc (low F s k) (low F s k + s) ↔ y j ∈ Icc 0 s) := by
  obtain ⟨j, hj, hz⟩ := aligned_row ha
  have form (y : Point) : F y k = F 0 k + row F k j * y j := by
    rw [row_apply, Finset.sum_eq_single j (fun l _ hl => by simp [hz l hl]) (by simp)]
  refine ⟨j, hz, fun y => ?_⟩
  have hl : low F s k = F 0 k + row F k j * lowerVertex F s k j := form _
  rw [hl]
  change ((F 0 k + row F k j * lowerVertex F s k j ≤ F y k) ∧
      (F y k ≤ F 0 k + row F k j * lowerVertex F s k j + s)) ↔ (0 ≤ y j ∧ y j ≤ s)
  rw [form y]
  change (_ + _ * (if _ then _ else _) ≤ _ ∧ _ ≤ _ + _ * (if _ then _ else _) + _) ↔ _
  rcases hj with hj | hj
  · norm_num [hj]
  · norm_num [hj]
    constructor <;> (rintro ⟨h₁, h₂⟩; constructor <;> linarith)

private theorem tile_eq_brick (F : Motion) (s : ℝ) (ha : ∀ k, aligned F k) :
    tile F s = brick (low F s) (fun k => low F s k + s) := by
  classical
  choose j hj hform using fun k => aligned_interval F s k (ha k)
  have hsurj : Function.Surjective j := by
    intro l
    by_contra! h
    have H (k : Axis) : row F k l = 0 := hj k l (Ne.symm (h k))
    have he : F (basis l) = F 0 := by
      ext k
      rw [row_apply F k (basis l)]
      simp [basis_apply, H]
    have hn := congrArg (fun x : Point => x l) (F.injective he)
    simp [basis_apply] at hn
  ext x
  rw [tile_mem]
  change (∀ l, F.symm x l ∈ Icc 0 s) ↔
    ∀ k, x k ∈ Icc (low F s k) (low F s k + s)
  have eq (k : Axis) := hform k (F.symm x)
  simp only [F.apply_symm_apply] at eq
  constructor
  · exact fun h k => (eq k).mpr (h _)
  · intro h l
    obtain ⟨k, rfl⟩ := hsurj l
    exact (eq k).mp (h k)

/-- Lower faces are included and upper faces are excluded in a half-open brick. -/
private def halfBrick (a b : Axis → ℝ) : Set (Axis → ℝ) :=
  {x | ∀ k, x k ∈ Ico (a k) (b k)}

private theorem to_half_open {ι : Type} [Finite ι] (a b : ι → Axis → ℝ)
    (bounds : ∀ i k, 0 ≤ a i k ∧ b i k ≤ 1)
    (cover : (⋃ i, brick (a i) (b i)) = axisAlignedCube 1)
    (hd : Pairwise fun i j => Disjoint (interior (brick (a i) (b i)))
      (interior (brick (a j) (b j)))) :
    (⋃ i, halfBrick (a i) (b i)) = halfBrick (fun _ => 0) (fun _ => 1) ∧
      Pairwise (fun i j => Disjoint (halfBrick (a i) (b i)) (halfBrick (a j) (b j))) := by
  constructor
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩ k
      exact ⟨(bounds i k).1.trans (hi k).1, (hi k).2.trans_le (bounds i k).2⟩
    · intro hx
      let S := {i | ∀ k, x k < b i k}
      let U := ⋃ i : S, brick (a i) (b i)
      have hU : IsClosed U := isClosed_iUnion_of_finite fun i : S => closed_brick (a i) (b i)
      let line (t : ℝ) : Point := WithLp.toLp 2 x + t • WithLp.toLp 2 (fun _ : Axis => 1)
      have line_apply (t : ℝ) (k : Axis) : line t k = x k + t := by
        simp [line]
      have hline : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
      obtain ⟨k₀, -, hmin⟩ := (Set.univ : Set Axis).exists_min_image
        (fun k => 1 - x k) (Set.toFinite _) ⟨0, mem_univ _⟩
      let d := 1 - x k₀
      have hd : 0 < d := sub_pos.mpr (hx k₀).2
      have hstep : Ioo 0 d ⊆ line ⁻¹' U := by
        intro t ht
        have hx1 : line t ∈ axisAlignedCube 1 := by
          intro k
          rw [line_apply]
          have hk := hmin k (mem_univ k)
          exact ⟨by linarith [(hx k).1, ht.1], by linarith [ht.2]⟩
        rw [← cover, mem_iUnion] at hx1
        obtain ⟨i, hi⟩ := hx1
        refine mem_iUnion.mpr ⟨⟨i, fun k => ?_⟩, hi⟩
        have hh := (hi k).2
        rw [line_apply] at hh
        linarith [ht.1]
      have hy := closure_minimal hstep (hU.preimage hline)
      rw [closure_Ioo hd.ne] at hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp (show line 0 ∈ U from hy ⟨le_rfl, hd.le⟩)
      refine ⟨i, fun k => ⟨?_, i.2 k⟩⟩
      have hh := (hi k).1
      simpa [line_apply] using hh
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    let y : Point := WithLp.toLp 2 (fun k => (x k + min (b i k) (b j k)) / 2)
    have hiy : y ∈ openBrick (a i) (b i) := by
      intro k
      have hlt : x k < min (b i k) (b j k) := lt_min (hxi k).2 (hxj k).2
      change a i k < (x k + min (b i k) (b j k)) / 2 ∧
        (x k + min (b i k) (b j k)) / 2 < b i k
      constructor <;> linarith [(hxi k).1, min_le_left (b i k) (b j k)]
    have hjy : y ∈ openBrick (a j) (b j) := by
      intro k
      have hlt : x k < min (b i k) (b j k) := lt_min (hxi k).2 (hxj k).2
      change a j k < (x k + min (b i k) (b j k)) / 2 ∧
        (x k + min (b i k) (b j k)) / 2 < b j k
      constructor <;> linarith [(hxj k).1, min_le_right (b i k) (b j k)]
    exact Set.disjoint_left.mp (hd hij) ((interior_brick _ _).symm ▸ hiy)
      ((interior_brick _ _).symm ▸ hjy)


private abbrev Horizontal := Fin 2 → ℝ

private def square (a : Horizontal) (w : ℝ) : Set Horizontal :=
  {p | ∀ k, p k ∈ Ico (a k) (a k + w)}

private theorem square_corner {a : Horizontal} {w : ℝ} (hw : 0 < w) : a ∈ square a w :=
  fun _ => ⟨le_rfl, lt_add_of_pos_right _ hw⟩

private theorem square_update {a : Horizontal} {w : ℝ} {p : Horizontal} {k : Fin 2}
    {x : ℝ} (hp : p ∈ square a w) (hx : x ∈ Ico (a k) (a k + w)) :
    Function.update p k x ∈ square a w := by
  intro l
  rcases eq_or_ne l k with rfl | hl
  · simpa only [Function.update_self] using hx
  · simpa only [Function.update_of_ne hl] using hp l

private theorem square_bounds {a b : Horizontal} {w v : ℝ} (hw : 0 < w)
    (h : square a w ⊆ square b v) (k : Fin 2) : b k ≤ a k ∧ a k + w ≤ b k + v := by
  apply (Ico_subset_Ico_iff (lt_add_of_pos_right _ hw)).mp
  intro x hx
  have hh := h (square_update (square_corner hw) hx) k
  simpa only [Function.update_self] using hh

private structure Packing {ι : Type} (a : ι → Axis → ℝ) (s : ι → ℝ) : Prop where
  pos : ∀ i, 0 < s i
  small : ∀ i, s i < 1
  bounds : ∀ i k, 0 ≤ a i k ∧ a i k + s i ≤ 1
  cover : (⋃ i, halfBrick (a i) (fun k => a i k + s i)) =
    halfBrick (fun _ => 0) (fun _ => 1)
  disj : Pairwise fun i j => Disjoint (halfBrick (a i) (fun k => a i k + s i))
    (halfBrick (a j) (fun k => a j k + s j))

section Descent

variable {ι : Type} {a : ι → Axis → ℝ} {s : ι → ℝ}

private def foot (a : ι → Axis → ℝ) (s : ι → ℝ) (i : ι) : Set Horizontal :=
  square (fun k => a i k.succ) (s i)

private theorem halfBrick_cons {i : ι} {z : ℝ} {p : Horizontal} :
    (@Fin.cons 2 (fun _ => ℝ) z p) ∈ halfBrick (a i) (fun k => a i k + s i) ↔
      z ∈ Ico (a i 0) (a i 0 + s i) ∧ p ∈ foot a s i := by
  change (∀ k : Axis, (@Fin.cons 2 (fun _ => ℝ) z p) k ∈ Ico (a i k) (a i k + s i)) ↔ _
  rw [Fin.forall_iff_succ]
  rfl

private theorem no_overlap (P : Packing a s) {i j : ι} (hij : i ≠ j)
    {z : ℝ} {p : Horizontal} (hi : z ∈ Ico (a i 0) (a i 0 + s i))
    (hj : z ∈ Ico (a j 0) (a j 0 + s j)) (hpi : p ∈ foot a s i)
    (hpj : p ∈ foot a s j) : False :=
  Set.disjoint_left.mp (P.disj hij) (halfBrick_cons.mpr ⟨hi, hpi⟩)
    (halfBrick_cons.mpr ⟨hj, hpj⟩)

private theorem floor_disj (P : Packing a s) {i j : ι} (hij : i ≠ j)
    (hz : a i 0 = a j 0) {p : Horizontal} (hi : p ∈ foot a s i) (hj : p ∈ foot a s j) :
    False := by
  apply no_overlap P hij (z := a i 0) _ _ hi hj
  · exact ⟨le_rfl, lt_add_of_pos_right _ (P.pos i)⟩
  · rw [hz]
    exact ⟨le_rfl, lt_add_of_pos_right _ (P.pos j)⟩

/-- At the floor of a valley, every cube meeting its square footprint is contained horizontally. -/
private structure Valley (a : ι → Axis → ℝ) (s : ι → ℝ)
    (z : ℝ) (b : Horizontal) (w : ℝ) : Prop where
  pos : 0 < w
  cover : ∀ p ∈ square b w, ∃ i, a i 0 = z ∧ p ∈ foot a s i
  contained : ∀ i, a i 0 = z → ∀ p ∈ square b w, p ∈ foot a s i →
    foot a s i ⊆ square b w
  narrow : ∀ i, a i 0 = z → foot a s i ⊆ square b w → s i < w

private def baseTiles (a : ι → Axis → ℝ) (s : ι → ℝ)
    (z : ℝ) (b : Horizontal) (w : ℝ) : Set ι :=
  {i | a i 0 = z ∧ foot a s i ⊆ square b w}

private theorem locate {z w : ℝ} {b : Horizontal} (V : Valley a s z b w)
    {p : Horizontal} (hp : p ∈ square b w) :
    ∃ i ∈ baseTiles a s z b w, p ∈ foot a s i := by
  obtain ⟨i, hi, hpi⟩ := V.cover p hp
  exact ⟨i, ⟨hi, V.contained i hi p hp hpi⟩, hpi⟩

private theorem first_valley (P : Packing a s) : Valley a s 0 (fun _ => 0) 1 := by
  refine ⟨zero_lt_one, ?_, ?_, fun i _ _ => P.small i⟩
  · intro p hp
    have hu : (@Fin.cons 2 (fun _ => ℝ) 0 p) ∈ halfBrick (fun _ => 0) (fun _ => 1) := by
      change ∀ k : Axis, (@Fin.cons 2 (fun _ => ℝ) 0 p) k ∈ Ico 0 1
      rw [Fin.forall_iff_succ]
      exact ⟨⟨le_rfl, zero_lt_one⟩, fun k => by simpa [square] using hp k⟩
    rw [← P.cover, mem_iUnion] at hu
    obtain ⟨i, hi⟩ := hu
    obtain ⟨hi₀, hip⟩ := halfBrick_cons.mp hi
    exact ⟨i, le_antisymm hi₀.1 (P.bounds i 0).1, hip⟩
  · intro i _ _ _ _ q hp k
    have hk := hp k
    exact ⟨(P.bounds i k.succ).1.trans hk.1, hk.2.trans_le (by simpa using (P.bounds i k.succ).2)⟩

private theorem other_on_base {z w : ℝ} {b : Horizontal}
    (V : Valley a s z b w) {i : ι} (hi : i ∈ baseTiles a s z b w) :
    ∃ j ∈ baseTiles a s z b w, j ≠ i := by
  let k : Fin 2 := 0
  obtain ⟨⟨x, hx, hxi⟩⟩ := nonempty_Ico_sdiff (x := b k) (y := a i k.succ)
    (V.narrow i hi.1 hi.2) V.pos
  obtain ⟨j, hj, hqj⟩ := locate V (square_update (square_corner V.pos) hx)
  refine ⟨j, hj, ?_⟩
  rintro rfl
  apply hxi
  have hk := hqj k
  simpa only [Function.update_self] using hk

/-- A strictly smallest square in a square dissection is interior to the enclosing square. -/
private theorem minimum_interior [Finite ι] (P : Packing a s) {z w : ℝ} {b : Horizontal}
    (V : Valley a s z b w) {i : ι} (hi : i ∈ baseTiles a s z b w)
    (hmin : ∀ j ∈ baseTiles a s z b w, j ≠ i → s i < s j) (k : Fin 2) :
    b k < a i k.succ ∧ a i k.succ + s i < b k + w := by
  classical
  have hb (j : ι) (hj : j ∈ baseTiles a s z b w) (l : Fin 2) :
      b l ≤ a j l.succ ∧ a j l.succ + s j ≤ b l + w :=
    square_bounds (P.pos j) hj.2 l
  have hbi := hb i hi k
  by_contra! h
  have hedge : b k = a i k.succ ∨ a i k.succ + s i = b k + w := by
    by_cases hl : b k < a i k.succ
    · exact Or.inr (le_antisymm hbi.2 (h hl))
    · exact Or.inl (le_antisymm hbi.1 (le_of_not_gt hl))
  let c (l : Fin 2) := a i l.succ
  have hc : c ∈ foot a s i := square_corner (P.pos i)
  have hxdata : ∃ x ∈ Ico (b k) (b k + w), x ∉ Ico (c k) (c k + s i) ∧
      ∀ j ∈ baseTiles a s z b w, j ≠ i →
        c k ∈ Ico (a j k.succ) (a j k.succ + s j) →
        x ∈ Ico (a j k.succ) (a j k.succ + s j) := by
    rcases hedge with hl | hr
    · refine ⟨c k + s i, ⟨?_, ?_⟩, fun hbad => lt_irrefl _ hbad.2, ?_⟩
      · change b k ≤ a i k.succ + s i
        linarith [P.pos i]
      · change a i k.succ + s i < b k + w
        linarith [V.narrow i hi.1 hi.2]
      · intro j hj hji hjk
        have hleft := (hb j hj k).1
        have hl' : a j k.succ ≤ a i k.succ := hjk.1
        change a i k.succ + s i ∈ Ico (a j k.succ) (a j k.succ + s j)
        exact ⟨by linarith [P.pos i, hl'], by linarith [hmin j hj hji]⟩
    · let T := baseTiles a s z b w \ {i}
      obtain ⟨j, hj, hjmin⟩ := T.exists_min_image s (Set.toFinite _) (by
        obtain ⟨j, hj, hj'⟩ := other_on_base V hi
        exact ⟨j, hj, hj'⟩)
      let x := b k + w - s j
      have hjne : j ≠ i := hj.2
      have hx : x < c k := by
        change b k + w - s j < a i k.succ
        linarith [hmin j hj.1 hjne]
      refine ⟨x, ⟨?_, ?_⟩, fun hh => (not_le_of_gt hx) hh.1, ?_⟩
      · dsimp [x]
        linarith [V.narrow j hj.1.1 hj.1.2]
      · dsimp [x]
        linarith [P.pos j]
      · intro l hl hli hlk
        have hsl := hjmin l ⟨hl, hli⟩
        have hupper := (hb l hl k).2
        exact ⟨by dsimp [x]; linarith, hx.trans hlk.2⟩
  obtain ⟨x, hx, hxi, hmeet⟩ := hxdata
  let p := Function.update c k x
  obtain ⟨j, hj, hpj⟩ := locate V (square_update (hi.2 hc) hx)
  have hji : j ≠ i := by
    rintro rfl
    apply hxi
    simpa [p] using hpj k
  obtain ⟨l, hl⟩ := exists_ne k
  obtain ⟨⟨y, hyj, hyi⟩⟩ := nonempty_Ico_sdiff (x := a j l.succ) (y := c l)
    (hmin j hj hji) (P.pos j)
  let q := Function.update c l y
  have hysq : y ∈ Ico (b l) (b l + w) := by
    have hh := hb j hj l
    exact ⟨hh.1.trans hyj.1, hyj.2.trans_le hh.2⟩
  obtain ⟨j', hj', hqj'⟩ := locate V (square_update (hi.2 hc) hysq)
  have hj'i : j' ≠ i := by
    rintro rfl
    apply hyi
    simpa [q] using hqj' l
  have hjj' : j ≠ j' := by
    rintro rfl
    apply floor_disj P hji (hj.1.trans hi.1.symm) _ hc
    intro r
    by_cases hr : r = k
    · subst r
      simpa [q, hl.symm] using hqj' k
    · simpa [p, hr] using hpj r
  let r := Function.update p l y
  refine floor_disj P hjj' (hj.1.trans hj'.1.symm) (p := r) ?_ ?_
  · exact square_update hpj hyj
  · intro m
    by_cases hm : m = k
    · subst m
      have hck : c k ∈ Ico (a j' k.succ) (a j' k.succ + s j') := by
        simpa [q, hl.symm] using hqj' k
      simpa [r, p, hl.symm] using hmeet j' hj' hj'i hck
    · by_cases hm' : m = l
      · subst m
        simpa [q, r] using hqj' l
      · simpa [q, r, p, hm, hm'] using hqj' m


private theorem square_crossing {b c e : Horizontal} {w u v : ℝ}
    (inside : ∀ k, b k < c k ∧ c k + u < b k + w)
    (hsub : square c u ⊆ square b w) {p : Horizontal}
    (hp : p ∈ square c u) (hpe : p ∈ square e v)
    (hne : ¬ square e v ⊆ square c u) :
    ∃ q ∈ square e v, q ∈ square b w ∧ q ∉ square c u := by
  classical
  obtain ⟨q, hqe, hqc⟩ := not_subset.mp hne
  have he : ¬ ∀ k, q k ∈ Ico (c k) (c k + u) := hqc
  push Not at he
  obtain ⟨k, hk⟩ := he
  have hl := inside k
  have hpₖ := hp k
  have heₖ := hpe k
  have hqₖ := hqe k
  have hx : ∃ x ∈ Ico (e k) (e k + v), x ∈ Ico (b k) (b k + w) ∧
      x ∉ Ico (c k) (c k + u) := by
    by_cases h : q k < c k
    · let x := max (q k) (b k)
      have hxc : x < c k := max_lt h hl.1
      refine ⟨x, ⟨hqₖ.1.trans (le_max_left _ _), hxc.trans (hpₖ.1.trans_lt heₖ.2)⟩,
        ⟨le_max_right _ _, hxc.trans (hpₖ.1.trans_lt ((hsub hp k).2))⟩,
        fun hh => (not_le_of_gt hxc) hh.1⟩
    · have hq : c k + u ≤ q k := le_of_not_gt fun hq => hk ⟨le_of_not_gt h, hq⟩
      exact ⟨c k + u, ⟨heₖ.1.trans hpₖ.2.le, hq.trans_lt hqₖ.2⟩,
        ⟨hl.1.le.trans (hpₖ.1.trans hpₖ.2.le), hl.2⟩, fun hh => lt_irrefl _ hh.2⟩
  obtain ⟨x, hxe, hxb, hxc⟩ := hx
  refine ⟨Function.update p k x, square_update hpe hxe, square_update (hsub hp) hxb, ?_⟩
  intro hh
  apply hxc
  simpa only [Function.update_self] using hh k

private theorem top_cover (P : Packing a s) {i : ι} (htop : a i 0 + s i < 1)
    {p : Horizontal} (hp : p ∈ foot a s i) :
    ∃ j, a j 0 = a i 0 + s i ∧ p ∈ foot a s j := by
  let z := a i 0 + s i
  have hu : (@Fin.cons 2 (fun _ => ℝ) z p) ∈ halfBrick (fun _ => 0) (fun _ => 1) := by
    change ∀ k : Axis, (@Fin.cons 2 (fun _ => ℝ) z p) k ∈ Ico 0 1
    rw [Fin.forall_iff_succ]
    refine ⟨⟨by change 0 ≤ a i 0 + s i; linarith [(P.bounds i 0).1, P.pos i], htop⟩, fun k => ?_⟩
    exact ⟨(P.bounds i k.succ).1.trans (hp k).1,
      (hp k).2.trans_le (P.bounds i k.succ).2⟩
  rw [← P.cover, mem_iUnion] at hu
  obtain ⟨j, hj⟩ := hu
  obtain ⟨hjz, hjp⟩ := halfBrick_cons.mp hj
  have hij : i ≠ j := by
    rintro rfl
    exact lt_irrefl _ hjz.2
  have hd : Disjoint (Ico (a i 0) (a i 0 + s i)) (Ico (a j 0) (a j 0 + s j)) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => no_overlap P hij h₁ h₂ hp hjp
  exact ⟨j, eq_of_Ico_disjoint hd (lt_add_of_pos_right _ (P.pos i)) hjz, hjp⟩

private theorem top_contained (P : Packing a s) {z w : ℝ} {b : Horizontal}
    (V : Valley a s z b w) {i : ι} (hi : i ∈ baseTiles a s z b w)
    (hmin : ∀ j ∈ baseTiles a s z b w, j ≠ i → s i < s j)
    (inside : ∀ k : Fin 2, b k < a i k.succ ∧ a i k.succ + s i < b k + w)
    {j : ι} (hj : a j 0 = a i 0 + s i)
    {p : Horizontal} (hp : p ∈ foot a s i) (hpj : p ∈ foot a s j) :
    foot a s j ⊆ foot a s i := by
  by_contra hn
  obtain ⟨q, hqj, hqb, hqi⟩ := square_crossing inside hi.2 hp hpj hn
  obtain ⟨l, hl, hql⟩ := locate V hqb
  have hli : l ≠ i := fun h => hqi (h ▸ hql)
  have hlz : a l 0 = a i 0 := hl.1.trans hi.1.symm
  have hlj : l ≠ j := by
    intro h
    rw [h] at hlz
    linarith [P.pos i]
  refine no_overlap P hlj (z := a i 0 + s i) ?_ ?_ hql hqj
  · rw [hlz]
    exact ⟨le_add_of_nonneg_right (P.pos i).le, add_lt_add_right (hmin l hl hli) _⟩
  · rw [← hj]
    exact ⟨le_rfl, lt_add_of_pos_right _ (P.pos j)⟩

/-- If all widths at each height are distinct, the descent stops only at a congruent stack. -/
private theorem find_stack [Finite ι] (P : Packing a s)
    (distinct : ∀ i j, i ≠ j → a i 0 = a j 0 → s i ≠ s j) :
    ∃ i j b w, a j 0 = a i 0 + s i ∧ s j = s i ∧
      Fin.tail (a j) = Fin.tail (a i) ∧
      (∀ k : Fin 2, b k < a i k.succ ∧ a i k.succ + s i < b k + w) ∧
      ∀ p ∈ square b w, p ∉ foot a s i →
        ∃ l, a l 0 = a i 0 ∧ s i < s l ∧ p ∈ foot a s l := by
  classical
  let W := {w | w ∈ range s ∪ {1} ∧ ∃ z b, Valley a s z b w}
  have hW : W.Finite :=
    ((Set.finite_range s).union (Set.finite_singleton _)).subset fun _ hw => hw.1
  obtain ⟨w, hw, hleast⟩ := W.exists_min_image id hW
    ⟨1, Or.inr (mem_singleton _), 0, fun _ => 0, first_valley P⟩
  obtain ⟨z, b, V⟩ := hw.2
  let T := baseTiles a s z b w
  have hT : T.Nonempty := by
    obtain ⟨i, hi, -⟩ := locate V (square_corner V.pos)
    exact ⟨i, hi⟩
  obtain ⟨i, hi, hmin⟩ := T.exists_min_image s (Set.toFinite _) hT
  have hiV : i ∈ baseTiles a s z b w := hi
  have hstrict : ∀ j ∈ baseTiles a s z b w, j ≠ i → s i < s j := by
    intro j hj hji
    exact (hmin j hj).lt_of_ne (distinct i j hji.symm (hiV.1.trans hj.1.symm))
  have inside := minimum_interior P V hiV hstrict
  have ht : a i 0 + s i < 1 := by
    obtain ⟨j, hj, hji⟩ := other_on_base V hiV
    have hh := P.bounds j 0
    have hz : a i 0 = a j 0 := hiV.1.trans hj.1.symm
    rw [hz]
    exact (add_lt_add_right (hstrict j hj hji) _).trans_le hh.2
  have found :
      ∃ j, a j 0 = a i 0 + s i ∧ foot a s j ⊆ foot a s i ∧ s i ≤ s j := by
    by_contra! h
    have V' : Valley a s (a i 0 + s i) (fun k => a i k.succ) (s i) := by
      exact ⟨P.pos i, fun _ hp => top_cover P ht hp,
        fun _ hj _ hp hpj => top_contained P V hiV hstrict inside hj hp hpj, h⟩
    have hmem : s i ∈ W := ⟨Or.inl ⟨i, rfl⟩, _, _, V'⟩
    exact (not_le_of_gt (V.narrow i hiV.1 hiV.2)) (hleast _ hmem)
  obtain ⟨j, hj, hji, hsji⟩ := found
  have hb (k : Fin 2) : a i k.succ ≤ a j k.succ ∧ a j k.succ + s j ≤ a i k.succ + s i :=
    square_bounds (P.pos j) hji k
  have hs : s j = s i := le_antisymm (by linarith [(hb 0).1, (hb 0).2]) hsji
  have hv : Fin.tail (a j) = Fin.tail (a i) := by
    funext k
    change a j k.succ = a i k.succ
    linarith [(hb k).1, (hb k).2]
  refine ⟨i, j, b, w, hj, hs, hv, inside, ?_⟩
  intro p hp hpi
  obtain ⟨l, hl, hpl⟩ := locate V hp
  have hli : l ≠ i := fun e => hpi (e ▸ hpl)
  exact ⟨l, hl.1.trans hiV.1.symm, hstrict l hl hli, hpl⟩

end Descent


private structure ClosedPacking {ι : Type} (a : ι → Axis → ℝ) (s : ι → ℝ) : Prop where
  pos : ∀ i, 0 < s i
  small : ∀ i, s i < 1
  bounds : ∀ i k, 0 ≤ a i k ∧ a i k + s i ≤ 1
  cover : (⋃ i, brick (a i) (fun k => a i k + s i)) = axisAlignedCube 1
  disj : Pairwise fun i j => Disjoint (interior (brick (a i) (fun k => a i k + s i)))
    (interior (brick (a j) (fun k => a j k + s j)))

private def orient {ι : Type} (a : ι → Axis → ℝ) (s : ι → ℝ) (e : Axis ≃ Axis)
    (rev : Bool) (i : ι) (k : Axis) : ℝ :=
  if rev = true ∧ k = 0 then 1 - (a i (e k) + s i) else a i (e k)

private def orientPoint (e : Axis ≃ Axis) (rev : Bool) (x : Point) : Point :=
  WithLp.toLp 2 (fun k => if rev = true ∧ k = 0 then 1 - x (e k) else x (e k))

private theorem orientPoint_surj (e : Axis ≃ Axis) (rev : Bool) :
    Function.Surjective (orientPoint e rev) := by
  intro y
  refine ⟨WithLp.toLp 2 (fun k => if rev = true ∧ e.symm k = 0 then
    1 - y (e.symm k) else y (e.symm k)), ?_⟩
  ext k
  change (if rev = true ∧ k = 0 then 1 -
    (if rev = true ∧ e.symm (e k) = 0 then 1 - y (e.symm (e k)) else y (e.symm (e k)))
    else if rev = true ∧ e.symm (e k) = 0 then 1 - y (e.symm (e k)) else y (e.symm (e k))) = y k
  simp only [e.symm_apply_apply]
  split <;> simp_all

private theorem orientPoint_unit (e : Axis ≃ Axis) (rev : Bool) (x : Point) :
    orientPoint e rev x ∈ axisAlignedCube 1 ↔ x ∈ axisAlignedCube 1 := by
  have h (k : Axis) : orientPoint e rev x k ∈ Icc 0 1 ↔ x (e k) ∈ Icc 0 1 := by
    change (if rev = true ∧ k = 0 then 1 - x (e k) else x (e k)) ∈ Icc 0 1 ↔ _
    split
    · simp only [mem_Icc]
      constructor <;> (rintro ⟨h₁, h₂⟩; constructor <;> linarith)
    · rfl
  constructor
  · intro hx k
    simpa only [e.apply_symm_apply] using (h (e.symm k)).mp (hx (e.symm k))
  · exact fun hx k => (h k).mpr (hx (e k))

private theorem orientPoint_closed {ι : Type} (a : ι → Axis → ℝ) (s : ι → ℝ)
    (e : Axis ≃ Axis) (rev : Bool) (i : ι) (x : Point) :
    orientPoint e rev x ∈ brick (orient a s e rev i) (fun k => orient a s e rev i k + s i) ↔
      x ∈ brick (a i) (fun k => a i k + s i) := by
  have h (k : Axis) :
      orientPoint e rev x k ∈ Icc (orient a s e rev i k) (orient a s e rev i k + s i) ↔
      x (e k) ∈ Icc (a i (e k)) (a i (e k) + s i) := by
    change (if rev = true ∧ k = 0 then 1 - x (e k) else x (e k)) ∈ Icc _ _ ↔ _
    by_cases hk : rev = true ∧ k = 0
    · simp only [orient, if_pos hk, mem_Icc]
      constructor <;> (rintro ⟨h₁, h₂⟩; constructor <;> linarith)
    · simp [orient, hk]
  constructor
  · intro hx k
    simpa only [e.apply_symm_apply] using (h (e.symm k)).mp (hx (e.symm k))
  · exact fun hx k => (h k).mpr (hx (e k))

private theorem orientPoint_open {ι : Type} (a : ι → Axis → ℝ) (s : ι → ℝ)
    (e : Axis ≃ Axis) (rev : Bool) (i : ι) (x : Point) :
    orientPoint e rev x ∈ openBrick (orient a s e rev i) (fun k => orient a s e rev i k + s i) ↔
      x ∈ openBrick (a i) (fun k => a i k + s i) := by
  have h (k : Axis) :
      orientPoint e rev x k ∈ Ioo (orient a s e rev i k) (orient a s e rev i k + s i) ↔
      x (e k) ∈ Ioo (a i (e k)) (a i (e k) + s i) := by
    change (if rev = true ∧ k = 0 then 1 - x (e k) else x (e k)) ∈ Ioo _ _ ↔ _
    by_cases hk : rev = true ∧ k = 0
    · simp only [orient, if_pos hk, mem_Ioo]
      constructor <;> (rintro ⟨h₁, h₂⟩; constructor <;> linarith)
    · simp [orient, hk]
  constructor
  · intro hx k
    simpa only [e.apply_symm_apply] using (h (e.symm k)).mp (hx (e.symm k))
  · exact fun hx k => (h k).mpr (hx (e k))

private theorem oriented_packing {ι : Type} [Finite ι] {a : ι → Axis → ℝ} {s : ι → ℝ}
    (P : ClosedPacking a s) (e : Axis ≃ Axis) (rev : Bool) :
    Packing (orient a s e rev) s := by
  let b := orient a s e rev
  have hbounds (i : ι) (k : Axis) : 0 ≤ b i k ∧ b i k + s i ≤ 1 := by
    dsimp [b, orient]
    split
    · constructor <;> linarith [(P.bounds i (e k)).1, (P.bounds i (e k)).2]
    · exact P.bounds i (e k)
  have hc : (⋃ i, brick (b i) (fun k => b i k + s i)) = axisAlignedCube 1 := by
    ext y
    obtain ⟨x, rfl⟩ := orientPoint_surj e rev y
    rw [orientPoint_unit, ← P.cover, mem_iUnion, mem_iUnion]
    exact exists_congr fun i => orientPoint_closed a s e rev i x
  have hd : Pairwise fun i j => Disjoint (interior (brick (b i) (fun k => b i k + s i)))
      (interior (brick (b j) (fun k => b j k + s j))) := by
    intro i j hij
    rw [interior_brick, interior_brick]
    apply Set.disjoint_left.mpr
    intro y hyi hyj
    obtain ⟨x, rfl⟩ := orientPoint_surj e rev y
    have hh := P.disj hij
    simp only [interior_brick] at hh
    exact Set.disjoint_left.mp hh ((orientPoint_open a s e rev i x).mp hyi)
      ((orientPoint_open a s e rev j x).mp hyj)
  have hh := to_half_open b (fun i k => b i k + s i) hbounds hc hd
  exact ⟨P.pos, P.small, hbounds, hh.1, hh.2⟩

private theorem closed_packing_of_dissection {ι : Type} [Finite ι] (F : ι → Motion) (s : ι → ℝ)
    (hs : ∀ i, 0 < s i ∧ s i < 1)
    (cover : (⋃ i, tile (F i) (s i)) = axisAlignedCube 1)
    (disj : Pairwise fun i j => Disjoint (interior (tile (F i) (s i)))
      (interior (tile (F j) (s j)))) :
    ClosedPacking (fun i => low (F i) (s i)) s := by
  let b i := low (F i) (s i)
  have eq (i : ι) : tile (F i) (s i) = brick (b i) (fun k => b i k + s i) :=
    tile_eq_brick _ _ fun k => all_aligned F s (fun j => (hs j).1) cover disj k i
  have hc : (⋃ i, brick (b i) (fun k => b i k + s i)) = axisAlignedCube 1 := by
    simpa only [← eq] using cover
  refine ⟨fun i => (hs i).1, fun i => (hs i).2, ?_, hc, ?_⟩
  · intro i k
    have sub : brick (b i) (fun k => b i k + s i) ⊆ axisAlignedCube 1 :=
      hc ▸ subset_iUnion (fun i => brick (b i) (fun k => b i k + s i)) i
    have h₁ : WithLp.toLp 2 (b i) ∈ brick (b i) (fun k => b i k + s i) :=
      fun j => ⟨le_rfl, le_add_of_nonneg_right (hs i).1.le⟩
    have h₂ : WithLp.toLp 2 (fun k => b i k + s i) ∈ brick (b i) (fun k => b i k + s i) :=
      fun j => ⟨le_add_of_nonneg_right (hs i).1.le, le_rfl⟩
    exact ⟨(sub h₁ k).1, (sub h₂ k).2⟩
  · intro i j hij
    change Disjoint (interior (brick (b i) (fun k => b i k + s i)))
      (interior (brick (b j) (fun k => b j k + s j)))
    rw [← eq i, ← eq j]
    exact disj hij


/-- The walls of the upward and downward valleys agree beside a congruent stack. -/
private theorem common_wall {ι : Type} {a d : ι → Axis → ℝ} {s : ι → ℝ}
    (P : Packing a s) (vert : ∀ l, d l 0 = 1 - (a l 0 + s l))
    (horiz : ∀ l, foot d s l = foot a s l)
    {i j : ι} (hj : a j 0 = a i 0 + s i) (hs : s j = s i)
    {p : Horizontal} (hup : ∃ l, a l 0 = a i 0 ∧ s i < s l ∧ p ∈ foot a s l)
    (hdn : ∃ l, d l 0 = d j 0 ∧ s j < s l ∧ p ∈ foot d s l) :
    ∃ l, a l 0 = a i 0 ∧ s l = 2 * s i ∧ p ∈ foot a s l := by
  obtain ⟨l, hlz, hls, hlp⟩ := hup
  obtain ⟨m, hmz, hms, hmp⟩ := hdn
  rw [horiz] at hmp
  have hmend : a m 0 + s m = a j 0 + s j := by
    rw [vert, vert] at hmz
    linarith
  have hlm : l = m := by
    by_contra hne
    refine no_overlap P hne (z := a j 0) ?_ ?_ hlp hmp
    · exact ⟨by linarith [P.pos i], by linarith⟩
    · exact ⟨by linarith, by linarith [P.pos j]⟩
  subst m
  exact ⟨l, hlz, by linarith, hlp⟩

private theorem no_single_pair {ι : Type} [Finite ι] {base : ι → Axis → ℝ} {s : ι → ℝ}
    (P : ClosedPacking base s) {i₀ j₀ : ι} (hij₀ : i₀ ≠ j₀) (hs₀ : s i₀ = s j₀)
    (unique : ∀ i j, i ≠ j → s i = s j →
      (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀)) : False := by
  classical
  have sep : ∃ k, base i₀ k ≠ base j₀ k := by
    by_contra! h
    let x : Point := WithLp.toLp 2 (fun k => base i₀ k + s i₀ / 2)
    have hxi : x ∈ openBrick (base i₀) (fun k => base i₀ k + s i₀) := by
      intro k
      change base i₀ k < base i₀ k + s i₀ / 2 ∧ base i₀ k + s i₀ / 2 < base i₀ k + s i₀
      constructor <;> linarith [P.pos i₀]
    have hxj : x ∈ openBrick (base j₀) (fun k => base j₀ k + s j₀) := by
      intro k
      change x k ∈ Ioo (base j₀ k) (base j₀ k + s j₀)
      rw [← h k, ← hs₀]
      exact hxi k
    have hh := P.disj hij₀
    simp only [interior_brick] at hh
    exact Set.disjoint_left.mp hh hxi hxj
  obtain ⟨k, hk⟩ := sep
  let e := Equiv.swap (0 : Axis) k
  let a := orient base s e false
  let d := orient base s e true
  have up : Packing a s := oriented_packing P e false
  have dn : Packing d s := oriented_packing P e true
  have ha (l : ι) : a l 0 = base l k := by simp [a, orient, e]
  have vert (l : ι) : d l 0 = 1 - (a l 0 + s l) := by simp [a, d, orient]
  have horiz (l : ι) (q : Fin 2) : d l q.succ = a l q.succ := by
    simp [a, d, orient, Fin.succ_ne_zero]
  have hfoot (l : ι) : foot d s l = foot a s l := by
    simp only [foot, horiz]
  have hsep : ∀ i j, i ≠ j → s i = s j → a i 0 ≠ a j 0 := by
    intro i j hij hs
    rcases unique i j hij hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [ha] using hk
    · simpa only [ha] using hk.symm
  have hdup : ∀ i j, i ≠ j → a i 0 = a j 0 → s i ≠ s j :=
    fun i j hne hheight hs => hsep i j hne hs hheight
  have hddn : ∀ i j, i ≠ j → d i 0 = d j 0 → s i ≠ s j := by
    intro i j hne hheight hs
    apply hsep i j hne hs
    rw [vert, vert] at hheight
    linarith
  obtain ⟨i, j, b, w, hj, hs, ht, hinside, hwall⟩ := find_stack up hdup
  obtain ⟨i', j', b', w', hj', hs', _, hinside', hwall'⟩ := find_stack dn hddn
  have hij : i ≠ j := by
    rintro rfl
    linarith [P.pos i]
  have hij' : i' ≠ j' := by
    rintro rfl
    linarith [P.pos i']
  have same : (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) := by
    rcases unique i j hij hs.symm with ⟨hi, hj₁⟩ | ⟨hi, hj₁⟩ <;>
      rcases unique i' j' hij' hs'.symm with ⟨hi', hj₁'⟩ | ⟨hi', hj₁'⟩
    · exact Or.inl ⟨hi'.trans hi.symm, hj₁'.trans hj₁.symm⟩
    · exact Or.inr ⟨hi'.trans hj₁.symm, hj₁'.trans hi.symm⟩
    · exact Or.inr ⟨hi'.trans hj₁.symm, hj₁'.trans hi.symm⟩
    · exact Or.inl ⟨hi'.trans hi.symm, hj₁'.trans hj₁.symm⟩
  have swap : i' = j ∧ j' = i := by
    rcases same with ⟨hi', hj₁'⟩ | h
    · rw [hi', hj₁', vert, vert] at hj'
      exfalso
      linarith [P.pos i]
    · exact h
  obtain ⟨hei, hej⟩ := swap
  subst i'
  subst j'
  have hor (q : Fin 2) : a j q.succ = a i q.succ := congrFun ht q
  have inside' (q : Fin 2) : b' q < a i q.succ ∧ a i q.succ + s i < b' q + w' := by
    simpa only [horiz, hor, hs] using hinside' q
  have feet : foot d s j = foot a s i := by
    rw [hfoot]
    simp only [foot, hor, hs]
  have wall (p : Horizontal) (hp : p ∈ square b w) (hp' : p ∈ square b' w')
      (hpi : p ∉ foot a s i) :
      ∃ l, a l 0 = a i 0 ∧ s l = 2 * s i ∧ p ∈ foot a s l :=
    common_wall up vert hfoot hj hs (hwall p hp hpi) (hwall' p hp' (feet.symm ▸ hpi))
  let q : Fin 2 := 0
  let c (r : Fin 2) := a i r.succ
  let left := max (b q) (b' q)
  let right := c q + s i
  have hc : c ∈ foot a s i := square_corner (P.pos i)
  have hc₁ : c ∈ square b w := by
    intro r
    exact ⟨(hinside r).1.le, (lt_add_of_pos_right _ (P.pos i)).trans (hinside r).2⟩
  have hc₂ : c ∈ square b' w' := by
    intro r
    exact ⟨(inside' r).1.le, (lt_add_of_pos_right _ (P.pos i)).trans (inside' r).2⟩
  have hleft : left < c q := max_lt (hinside q).1 (inside' q).1
  have hright : c q < right := lt_add_of_pos_right _ (P.pos i)
  let pl := Function.update c q left
  let pr := Function.update c q right
  have hpl : pl ∉ foot a s i := by
    intro hh
    have h := (hh q).1
    simp only [pl, Function.update_self] at h
    exact (not_le_of_gt hleft) h
  have hpr : pr ∉ foot a s i := by
    intro hh
    have h := (hh q).2
    simp only [pr, Function.update_self] at h
    exact lt_irrefl right h
  obtain ⟨l, hlz, hls, hlp⟩ := wall pl
    (square_update hc₁ ⟨le_max_left _ _, hleft.trans (hc₁ q).2⟩)
    (square_update hc₂ ⟨le_max_right _ _, hleft.trans (hc₂ q).2⟩) hpl
  obtain ⟨m, hmz, hms, hmp⟩ := wall pr
    (square_update hc₁ ⟨(hc₁ q).1.trans hright.le, (hinside q).2⟩)
    (square_update hc₂ ⟨(hc₂ q).1.trans hright.le, (inside' q).2⟩) hpr
  have hli : l ≠ i := by
    intro h
    rw [h] at hls
    linarith [P.pos i]
  have hlj : l ≠ j := by
    intro h
    rw [h] at hls
    linarith [P.pos i]
  have hlm : l ≠ m := by
    rintro rfl
    refine floor_disj up hli hlz (p := c) ?_ hc
    intro r
    rcases eq_or_ne r q with rfl | hr
    · have h₁ := (hlp q).1
      have h₂ := (hmp q).2
      simp only [pl, pr, Function.update_self] at h₁ h₂
      exact ⟨h₁.trans hleft.le, hright.trans h₂⟩
    · simpa only [pl, Function.update_of_ne hr] using hlp r
  rcases unique l m hlm (hls.trans hms.symm) with ⟨hl, hm⟩ | ⟨hl, hm⟩ <;>
    rcases unique i j hij hs.symm with ⟨hi, hj₁⟩ | ⟨hi, hj₁⟩
  · exact hli (hl.trans hi.symm)
  · exact hlj (hl.trans hj₁.symm)
  · exact hlj (hl.trans hj₁.symm)
  · exact hli (hl.trans hi.symm)

end

end OMA.CubeDissection

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469655.main) := by
  rintro ⟨n, hn, _⟩
  change AdmitsDissection n at hn
  obtain ⟨s, F, hs, hc, hd, i, j, hij, hu⟩ := hn
  have hsij : s i = s j := (hu i j hij).mpr ⟨rfl, rfl⟩
  apply OMA.CubeDissection.no_single_pair
    (OMA.CubeDissection.closed_packing_of_dissection F s hs hc hd) hij.ne hsij
  intro l m hlm he
  rcases lt_or_gt_of_ne hlm with h | h
  · exact Or.inl ((hu l m h).mp he)
  · obtain ⟨hm, hl⟩ := (hu m l h).mp he.symm
    exact Or.inr ⟨hl, hm⟩
