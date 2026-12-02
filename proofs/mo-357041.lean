import OMAStatements.S_mo_357041
import Mathlib

open OMA.S_mo_357041
open Set MeasureTheory Module
open scoped Matrix

namespace OMA.S_mo_357041

private abbrev Plane := ℝ × ℝ

private def square : Set Plane := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
private def simplex : Set Plane := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

private noncomputable def basisMap (u v : Plane) : Plane →ₗ[ℝ] Plane :=
  Matrix.toLin (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ) !![u.1, v.1; u.2, v.2]

private def det₂ (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

private theorem basisMap_det (u v : Plane) : LinearMap.det (basisMap u v) = det₂ u v := by
  rw [basisMap, LinearMap.det_toLin]
  simp [det₂, Matrix.det_fin_two_of, mul_comm]

private noncomputable def coordinates (p u v : Plane) : Plane →ᵃ[ℝ] Plane where
  toFun q := p + basisMap u v q
  linear := basisMap u v
  map_vadd' q w := by simp [vadd_eq_add, add_left_comm]

private theorem coordinates_apply (p u v q : Plane) :
    coordinates p u v q = p + q.1 • u + q.2 • v := by
  apply Prod.ext <;>
    simp [coordinates, basisMap, smul_eq_mul, mul_comm, add_assoc]

private theorem volume_coordinates (p u v : Plane) (s : Set Plane) :
    volume (coordinates p u v '' s) = ENNReal.ofReal |det₂ u v| * volume s := by
  let e : Plane ≃ᵐ Plane := (Homeomorph.addLeft p).toMeasurableEquiv
  have he : MeasurePreserving e volume volume := measurePreserving_add_left volume p
  change volume ((fun q => e (basisMap u v q)) '' s) = _
  rw [← Set.image_image]
  have h := he.measure_preimage_equiv (e '' (basisMap u v '' s))
  rw [e.preimage_image] at h
  rw [← h, Measure.addHaar_image_linearMap, basisMap_det]

private theorem square_volume : volume square = 1 := by
  change ((volume : Measure ℝ).prod volume) (_ ×ˢ _) = 1
  rw [Measure.prod_prod]
  norm_num [Real.volume_Icc]

private theorem parallelogram_image (p u v : Plane) :
    coordinates p u v '' square = parallelogram p u v := by
  ext q
  constructor
  · rintro ⟨⟨s,t⟩, ⟨hs,ht⟩, rfl⟩
    exact ⟨s,t,hs.1,hs.2,ht.1,ht.2,coordinates_apply _ _ _ _⟩
  · rintro ⟨s,t,hs₀,hs₁,ht₀,ht₁,rfl⟩
    exact ⟨(s,t), ⟨⟨hs₀,hs₁⟩,⟨ht₀,ht₁⟩⟩, coordinates_apply _ _ _ _⟩

private theorem parallelogram_volume (p u v : Plane) :
    volume (parallelogram p u v) = ENNReal.ofReal |det₂ u v| := by
  rw [← parallelogram_image, volume_coordinates, square_volume, mul_one]

private theorem convex_ineq (A B C : ℝ) :
    Convex ℝ {q : Plane | A * q.1 + B * q.2 ≤ C} := by
  intro x hx y hy s t hs ht hst
  change A * x.1 + B * x.2 ≤ C at hx
  change A * y.1 + B * y.2 ≤ C at hy
  change A * (s * x.1 + t * y.1) + B * (s * x.2 + t * y.2) ≤ C
  calc
    _ = s * (A * x.1 + B * x.2) + t * (A * y.1 + B * y.2) := by ring
    _ ≤ s * C + t * C := by gcongr
    _ = C := by rw [← add_mul, hst, one_mul]

private theorem null_line (A B C : ℝ) (h : A ≠ 0 ∨ B ≠ 0) :
    volume {q : Plane | A * q.1 + B * q.2 = C} = 0 := by
  have hm : MeasurableSet {q : Plane | A * q.1 + B * q.2 = C} :=
    (isClosed_eq ((continuous_const.mul continuous_fst).add
      (continuous_const.mul continuous_snd)) continuous_const).measurableSet
  change ((volume : Measure ℝ).prod volume) _ = _
  rcases eq_or_ne B 0 with rfl | hB
  · have hA := h.resolve_right (by simp)
    rw [Measure.prod_apply_symm hm]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [] with y
    apply measure_mono_null (t := {(C / A : ℝ)}) _ (measure_singleton _)
    intro x hx
    apply Set.mem_singleton_iff.mpr
    change A * x + 0 * y = C at hx
    exact (eq_div_iff hA).2 (by linarith)
  · rw [Measure.prod_apply hm]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [] with x
    apply measure_mono_null (t := {((C - A * x) / B : ℝ)}) _ (measure_singleton _)
    intro y hy
    apply Set.mem_singleton_iff.mpr
    change A * x + B * y = C at hy
    exact (eq_div_iff hB).2 (by linarith)

-- adapted from `triangle_base` in proofs/mo-133777.lean
private theorem simplex_triangle :
    triangle (0,0) (1,0) (0,1) = simplex := by
  apply Set.Subset.antisymm
  · apply convexHull_min
    · intro q hq
      simp only [mem_insert_iff, mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num [simplex]
    · have h1 := convex_ineq (-1) 0 0
      have h2 := convex_ineq 0 (-1) 0
      have h3 := convex_ineq 1 1 1
      simpa [simplex, ← Set.ofPred_and] using h1.inter (h2.inter h3)
  · intro q hq
    obtain ⟨hx, hy, hsum⟩ := hq
    let w : Fin 3 → ℝ := ![1-q.1-q.2,q.1,q.2]
    let v : Fin 3 → Plane := ![(0,0),(1,0),(0,1)]
    apply mem_convexHull_of_exists_fintype w v
    · intro j
      fin_cases j <;> simp [w] <;> linarith
    · simp [w, Fin.sum_univ_three]
      ring
    · intro j
      fin_cases j <;> simp [v]
    · apply Prod.ext <;> simp [w,v,Fin.sum_univ_three,smul_eq_mul]

private theorem affine_triangle (f : Plane →ᵃ[ℝ] Plane) (a b c : Plane) :
    f '' triangle a b c = triangle (f a) (f b) (f c) := by
  rw [triangle, triangle, AffineMap.image_convexHull, image_insert_eq, image_insert_eq, image_singleton]

private theorem triangle_image (a b c : Plane) :
    coordinates a (b-a) (c-a) '' simplex = triangle a b c := by
  rw [← simplex_triangle, affine_triangle]
  simp [coordinates_apply]

private theorem triangle_mem {a b c q : Plane} :
    q ∈ triangle a b c ↔
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧
        q = a + s • (b-a) + t • (c-a) := by
  rw [← triangle_image]
  constructor
  · rintro ⟨⟨s,t⟩, ⟨hs,ht,hst⟩, rfl⟩
    exact ⟨s,t,hs,ht,hst,coordinates_apply _ _ _ _⟩
  · rintro ⟨s,t,hs,ht,hst,rfl⟩
    exact ⟨(s,t), ⟨hs,ht,hst⟩, coordinates_apply _ _ _ _⟩

private theorem triangle_compact (a b c : Plane) : IsCompact (triangle a b c) := by
  apply Set.Finite.isCompact_convexHull
  simp

-- adapted from `volume_triangle` in proofs/mo-390499.lean
private theorem simplex_volume : volume simplex = ENNReal.ofReal (1 / 2) := by
  have hm : MeasurableSet simplex := simplex_triangle ▸
    (triangle_compact (0,0) (1,0) (0,1)).isClosed.measurableSet
  change ((volume : Measure ℝ).prod volume) simplex = _
  rw [Measure.prod_apply hm]
  have hfiber (x : ℝ) : volume (Prod.mk x ⁻¹' simplex) =
      (Icc (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal (1 - y)) x := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have heq : Prod.mk x ⁻¹' simplex = Icc 0 (1 - x) := by
        ext y
        change (0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1) ↔ 0 ≤ y ∧ y ≤ 1 - x
        constructor
        · exact fun h => ⟨h.2.1, by linarith [h.2.2]⟩
        · exact fun h => ⟨hx.1, h.1, by linarith [h.2]⟩
      rw [heq, Real.volume_Icc, sub_zero, indicator_of_mem hx]
    · have heq : Prod.mk x ⁻¹' simplex = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro y hy
        obtain ⟨h₀,h₁,h₂⟩ := (show (x,y) ∈ simplex from hy)
        exact hx ⟨h₀, by linarith⟩
      rw [heq, measure_empty, indicator_of_notMem hx]
  simp_rw [hfiber]
  rw [lintegral_indicator measurableSet_Icc]
  have hc : Continuous (fun x : ℝ => 1 - x) := continuous_const.sub continuous_id
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hc.continuousOn.integrableOn_compact isCompact_Icc)
    ((ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun _ hx => sub_nonneg.mpr hx.2))]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hsub := intervalIntegral.integral_sub
    (μ := (volume : Measure ℝ)) (a := 0) (b := 1)
    (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x)
    (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)
  rw [hsub, intervalIntegral.integral_const, integral_id]
  norm_num

-- adapted from `triangle_volume` in proofs/mo-133777.lean
private theorem triangle_volume (a b c : Plane) :
    volume (triangle a b c) = ENNReal.ofReal (|det₂ (b-a) (c-a)| / 2) := by
  rw [← triangle_image, volume_coordinates, simplex_volume,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring

private theorem triangle_subset_convex {K : Set Plane} (hK : Convex ℝ K) {a b c : Plane}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) : triangle a b c ⊆ K :=
  convexHull_min (by
    rw [insert_subset_iff, insert_subset_iff, singleton_subset_iff]
    exact ⟨ha, hb, hc⟩) hK

private theorem normalized_compact (a b c : Plane) :
    IsCompact (convexHull ℝ (square ∪ triangle a b c)) := by
  have hI : convexHull ℝ ({0,1} : Set ℝ) = Icc 0 1 := by
    rw [convexHull_pair, segment_eq_Icc (by norm_num)]
  have hS : square = convexHull ℝ (({0,1} : Set ℝ) ×ˢ ({0,1} : Set ℝ)) := by
    rw [convexHull_prod, hI]
    rfl
  rw [hS, triangle, convexHull_convexHull_union_left, convexHull_convexHull_union_right]
  apply Set.Finite.isCompact_convexHull
  exact (Set.Finite.prod (by simp) (by simp)).union (by simp)

private theorem extrema {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    (f : Plane → ℝ) (hf : Continuous f) :
    ∃ l r, l ∈ K ∧ r ∈ K ∧ ∀ q ∈ K, f l ≤ f q ∧ f q ≤ f r := by
  have hcomp := hK.image hf
  obtain ⟨_, ⟨l, hl, rfl⟩, hL⟩ := hcomp.exists_isLeast (hne.image f)
  obtain ⟨_, ⟨r, hr, rfl⟩, hR⟩ := hcomp.exists_isGreatest (hne.image f)
  exact ⟨l, r, hl, hr, fun q hq => ⟨hL (mem_image_of_mem f hq), hR (mem_image_of_mem f hq)⟩⟩

private def triDet (a b c : Plane) : ℝ := det₂ (b-a) (c-a)

-- adapted from `det_cyclic` in proofs/mo-133777.lean
private theorem triDet_cyclic (a b c : Plane) : triDet b c a = triDet a b c := by
  simp [triDet, det₂]
  ring

-- adapted from `det_flip` in proofs/mo-133777.lean
private theorem triDet_flip (a b c : Plane) : triDet a c b = -triDet a b c := by
  simp [triDet, det₂]
  ring

private theorem triangle_box_bound {L R B T : ℝ} (hH : 0 ≤ T-B)
    {a b c : Plane} (ha : a ∈ Icc L R ×ˢ Icc B T)
    (hb : b ∈ Icc L R ×ˢ Icc B T) (hc : c ∈ Icc L R ×ˢ Icc B T) :
    |triDet a b c| ≤ (R-L) * (T-B) := by
  have h (x y z : Plane) (hx : x ∈ Icc L R ×ˢ Icc B T)
      (hy : y ∈ Icc L R ×ˢ Icc B T) (hz : z ∈ Icc L R ×ˢ Icc B T)
      (hxy : x.1 ≤ y.1) (hyz : y.1 ≤ z.1) :
      |triDet x y z| ≤ (R-L) * (T-B) := by
    have hyz' : |z.2-y.2| ≤ T-B := abs_le.mpr
      ⟨by linarith [hz.2.1, hy.2.2], by linarith [hz.2.2, hy.2.1]⟩
    have hxy' : |x.2-y.2| ≤ T-B := abs_le.mpr
      ⟨by linarith [hx.2.1, hy.2.2], by linarith [hx.2.2, hy.2.1]⟩
    calc
      |triDet x y z| = |(y.1-x.1)*(z.2-y.2) + (z.1-y.1)*(x.2-y.2)| := by
        apply congrArg abs
        simp [triDet, det₂]
        ring
      _ ≤ |(y.1-x.1)*(z.2-y.2)| + |(z.1-y.1)*(x.2-y.2)| := abs_add_le _ _
      _ ≤ (y.1-x.1)*(T-B) + (z.1-y.1)*(T-B) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy),
          abs_of_nonneg (sub_nonneg.mpr hyz)]
        gcongr
      _ ≤ (R-L)*(T-B) := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith [hx.1.1, hz.1.2]) hH
  rcases le_total a.1 b.1 with hab | hba
  · rcases le_total b.1 c.1 with hbc | hcb
    · exact h a b c ha hb hc hab hbc
    · rcases le_total a.1 c.1 with hac | hca
      · simpa only [triDet_flip a b c, abs_neg] using h a c b ha hc hb hac hcb
      · simpa only [triDet_cyclic a b c, triDet_cyclic b c a] using h c a b hc ha hb hca hab
  · rcases le_total a.1 c.1 with hac | hca
    · simpa only [triDet_cyclic a c b, triDet_cyclic c b a, triDet_flip a b c, abs_neg]
        using h b a c hb ha hc hba hac
    · rcases le_total b.1 c.1 with hbc | hcb
      · simpa only [triDet_cyclic a b c] using h b c a hb hc ha hbc hca
      · simpa only [triDet_cyclic a c b, triDet_flip a b c, abs_neg] using h c b a hc hb ha hcb hba

private theorem area_pieces {ι : Type*} [Fintype ι] {K : Set Plane} {S : ι → Set Plane}
    (hK : IsCompact K) (hSK : ∀ i, S i ⊆ K) (hc : ∀ i, IsCompact (S i))
    (d : ι → Plane) (c : ι → ℝ) (hd : Function.Injective d)
    (hmax : ∀ i j q, q ∈ S i →
      (d j).1 * q.1 + (d j).2 * q.2 - c j ≤ (d i).1 * q.1 + (d i).2 * q.2 - c i) :
    (∑ i, volume.real (S i)) ≤ volume.real K := by
  classical
  have hdis : (↑(Finset.univ : Finset ι) : Set ι).Pairwise
      (Function.onFun (AEDisjoint volume) S) := by
    intro i _ j _ hij
    have hdij : d i ≠ d j := fun h => hij (hd h)
    have hn : (d i).1 - (d j).1 ≠ 0 ∨ (d i).2 - (d j).2 ≠ 0 := by
      by_contra! hh
      exact hdij (Prod.ext (sub_eq_zero.mp hh.1) (sub_eq_zero.mp hh.2))
    refine measure_mono_null (t := {q : Plane |
      ((d i).1 - (d j).1) * q.1 + ((d i).2 - (d j).2) * q.2 = c i - c j}) ?_
        (null_line _ _ _ hn)
    intro q hq
    change ((d i).1 - (d j).1) * q.1 + ((d i).2 - (d j).2) * q.2 = c i - c j
    linarith [hmax i j q hq.1, hmax j i q hq.2]
  rw [← measureReal_biUnion_finset₀ hdis
    (fun i _ => (hc i).isClosed.measurableSet.nullMeasurableSet)
    (fun i _ => (hc i).measure_lt_top.ne)]
  exact measureReal_mono (iUnion₂_subset fun i _ => hSK i) hK.measure_lt_top.ne

private def normal : Fin 5 → Plane := ![(0,0),(-1,0),(1,0),(0,-1),(0,1)]
private def offset : Fin 5 → ℝ := ![0,0,1,0,1]
private def baseA : Fin 5 → Plane := ![(0,0),(0,0),(1,1),(1,0),(0,1)]
private def baseB : Fin 5 → Plane := ![(0,0),(0,1),(1,0),(0,0),(1,1)]

private def excess (i : Fin 5) (q : Plane) : ℝ :=
  (normal i).1 * q.1 + (normal i).2 * q.2 - offset i

private theorem convex_score (d e : Plane) (c k : ℝ) :
    Convex ℝ {q : Plane | d.1 * q.1 + d.2 * q.2 - c ≤ e.1 * q.1 + e.2 * q.2 - k} := by
  convert convex_ineq (d.1-e.1) (d.2-e.2) (c-k) using 1
  ext q
  change (d.1 * q.1 + d.2 * q.2 - c ≤ e.1 * q.1 + e.2 * q.2 - k) ↔
    (d.1-e.1) * q.1 + (d.2-e.2) * q.2 ≤ c-k
  constructor <;> intro h <;> linarith only [h]

/-- The square and the triangles from its four sides to the corresponding extremal points
have disjoint interiors, giving a lower bound by the mean of the two widths. -/
private theorem width_area_bound {K : Set Plane} (hKc : IsCompact K) (hK : Convex ℝ K)
    (hS : square ⊆ K) {l r b t : Plane} (hl : l ∈ K) (hr : r ∈ K) (hb : b ∈ K) (ht : t ∈ K)
    (hx : ∀ q ∈ K, l.1 ≤ q.1 ∧ q.1 ≤ r.1)
    (hy : ∀ q ∈ K, b.2 ≤ q.2 ∧ q.2 ≤ t.2) :
    ((r.1-l.1) + (t.2-b.2)) / 2 ≤ volume.real K := by
  let tip : Fin 5 → Plane := ![(0,0),l,r,b,t]
  let height : Fin 5 → ℝ := fun i => excess i (tip i)
  let m : Fin 5 → ℝ := fun i => if height i = 0 then 1 else (height i)⁻¹
  let d : Fin 5 → Plane := fun i => m i • normal i
  let c : Fin 5 → ℝ := fun i => m i * offset i
  let P : Fin 5 → Set Plane := fun i =>
    if i = 0 then square else if height i = 0 then ∅ else triangle (baseA i) (baseB i) (tip i)
  have htip (i : Fin 5) : tip i ∈ K := by
    have hzero : (0,0) ∈ K := hS (by norm_num [square])
    fin_cases i <;> simpa [tip]
  have hbaseA (i : Fin 5) : baseA i ∈ square := by
    fin_cases i <;> norm_num [baseA, square]
  have hbaseB (i : Fin 5) : baseB i ∈ square := by
    fin_cases i <;> norm_num [baseB, square]
  have hbaseAe (i : Fin 5) : excess i (baseA i) = 0 := by
    fin_cases i <;> norm_num [excess, normal, offset, baseA]
  have hbaseBe (i : Fin 5) : excess i (baseB i) = 0 := by
    fin_cases i <;> norm_num [excess, normal, offset, baseB]
  have hsq (i : Fin 5) (q : Plane) (hq : q ∈ square) : excess i q ≤ 0 := by
    obtain ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩⟩ := hq
    fin_cases i <;> simp [excess, normal, offset] <;> linarith
  have h0 (q : Plane) : excess 0 q = 0 := by norm_num [excess, normal, offset]
  have hex (i : Fin 5) (q : Plane) (hq : q ∈ K) : excess i q ≤ height i := by
    obtain ⟨hxl,hxr⟩ := hx q hq
    obtain ⟨hyb,hyt⟩ := hy q hq
    fin_cases i <;> simp [height, excess, normal, offset, tip] <;> linarith
  have hn (i : Fin 5) : 0 ≤ height i := by
    simpa only [hbaseAe] using hex i (baseA i) (hS (hbaseA i))
  have hm (i : Fin 5) : 0 < m i := by
    by_cases hi : height i = 0
    · simp [m, hi]
    · simpa [m, hi] using inv_pos.mpr ((hn i).lt_of_ne' hi)
  have hmheight (i : Fin 5) (hi : height i ≠ 0) : m i * height i = 1 := by
    simp [m, hi]
  have hscore (i : Fin 5) (q : Plane) :
      (d i).1*q.1 + (d i).2*q.2 - c i = m i * excess i q := by
    simp [d, c, excess, smul_eq_mul]
    ring
  have hdi : Function.Injective d := by
    intro i j hij
    have hmi := hm i
    have hmj := hm j
    fin_cases i <;> fin_cases j <;>
      norm_num [d, normal, Prod.ext_iff, smul_eq_mul] at hij ⊢ <;>
      simp only [] at hmi hmj <;> linarith! only [hmi, hmj, hij]
  have hSscore (i : Fin 5) (q : Plane) (hq : q ∈ square) :
      (d i).1*q.1 + (d i).2*q.2 - c i ≤ 0 := by
    rw [hscore]
    exact mul_nonpos_of_nonneg_of_nonpos (hm i).le (hsq i q hq)
  have htscore (i : Fin 5) (q : Plane) (hq : q ∈ K) :
      (d i).1*q.1 + (d i).2*q.2 - c i ≤ 1 := by
    rw [hscore]
    have hle := mul_le_mul_of_nonneg_left (hex i q hq) (hm i).le
    by_cases hi : height i = 0
    · simpa [hi] using hle.trans (show m i * height i ≤ 1 by simp [hi])
    · rwa [hmheight i hi] at hle
  have hP (i : Fin 5) : P i ⊆ K := by
    unfold P
    split
    · exact hS
    · split
      · exact empty_subset _
      · exact triangle_subset_convex hK (hS (hbaseA i)) (hS (hbaseB i)) (htip i)
  have hPc (i : Fin 5) : IsCompact (P i) := by
    unfold P
    split
    · exact isCompact_Icc.prod isCompact_Icc
    · split
      · exact isCompact_empty
      · exact triangle_compact _ _ _
  have hmax (i j : Fin 5) (q : Plane) (hq : q ∈ P i) :
      (d j).1*q.1 + (d j).2*q.2 - c j ≤ (d i).1*q.1 + (d i).2*q.2 - c i := by
    by_cases hi : i = 0
    · subst i
      have hq' : q ∈ square := by simpa only [P, if_pos rfl] using hq
      simpa only [hscore 0, h0, mul_zero] using hSscore j q hq'
    by_cases hzi : height i = 0
    · simp [P, hi, hzi] at hq
    have hq' : q ∈ triangle (baseA i) (baseB i) (tip i) := by
      simpa only [P, if_neg hi, if_neg hzi] using hq
    exact triangle_subset_convex (convex_score (d j) (d i) (c j) (c i))
      (by simpa only [mem_ofPred, hscore i, hbaseAe, mul_zero] using hSscore j _ (hbaseA i))
      (by simpa only [mem_ofPred, hscore i, hbaseBe, mul_zero] using hSscore j _ (hbaseB i))
      (by simpa only [mem_ofPred, hscore i, ← show height i = excess i (tip i) from rfl,
          hmheight i hzi] using htscore j _ (htip i))
      hq'
  have hdet (i : Fin 5) : det₂ (baseB i-baseA i) (tip i-baseA i) = height i := by
    fin_cases i <;> norm_num [det₂, baseA, baseB, tip, height, excess, normal, offset]
  have hvol (i : Fin 5) (hi : i ≠ 0) : volume.real (P i) = height i / 2 := by
    by_cases hzi : height i = 0
    · simp [P, hi, hzi]
    · simp only [P, if_neg hi, if_neg hzi, measureReal_def, triangle_volume, hdet,
        abs_of_nonneg (hn i)]
      exact ENNReal.toReal_ofReal (div_nonneg (hn i) (by norm_num))
  have hvol0 : volume.real (P 0) = 1 := by
    simp [P, measureReal_def, square_volume]
  have h := area_pieces hKc hP hPc d c hdi hmax
  rw [Fin.sum_univ_succ, Fin.sum_univ_four] at h
  change volume.real (P 0) + (volume.real (P 1) + volume.real (P 2) +
    volume.real (P 3) + volume.real (P 4)) ≤ volume.real K at h
  rw [hvol0, hvol 1 (by decide), hvol 2 (by decide), hvol 3 (by decide), hvol 4 (by decide)] at h
  simp [height, excess, normal, offset, tip] at h
  linarith

private theorem square_lower_bound (a b c : Plane) (hT : volume (triangle a b c) = 1) :
    Real.sqrt 2 ≤ volume.real (convexHull ℝ (square ∪ triangle a b c)) := by
  let K := convexHull ℝ (square ∪ triangle a b c)
  have hKc : IsCompact K := normalized_compact a b c
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have hS : square ⊆ K := subset_union_left.trans (subset_convexHull ℝ _)
  have hTsub : triangle a b c ⊆ K := subset_union_right.trans (subset_convexHull ℝ _)
  have hne : K.Nonempty := ⟨(0,0), hS (by norm_num [square])⟩
  obtain ⟨l, r, hl, hr, hx⟩ := extrema hKc hne Prod.fst continuous_fst
  obtain ⟨d, t, hd, ht, hy⟩ := extrema hKc hne Prod.snd continuous_snd
  have hbox (q : Plane) (hq : q ∈ K) : q ∈ Icc l.1 r.1 ×ˢ Icc d.2 t.2 :=
    ⟨hx q hq, hy q hq⟩
  have hW : 0 ≤ r.1-l.1 := sub_nonneg.mpr (hx l hl).2
  have hH : 0 ≤ t.2-d.2 := sub_nonneg.mpr (hy d hd).2
  have habs : |triDet a b c| = 2 := by
    have hval := congrArg ENNReal.toReal hT
    rw [triangle_volume, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at hval
    change |triDet a b c| / 2 = 1 at hval
    linarith
  have htri := triangle_box_bound hH
    (hbox a (hTsub (subset_convexHull ℝ _ (by simp))))
    (hbox b (hTsub (subset_convexHull ℝ _ (by simp))))
    (hbox c (hTsub (subset_convexHull ℝ _ (by simp))))
  rw [habs] at htri
  have hsquare : (2 * Real.sqrt 2)^2 ≤ ((r.1-l.1)+(t.2-d.2))^2 := by
    nlinarith [sq_nonneg ((r.1-l.1)-(t.2-d.2)), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hmean : 2 * Real.sqrt 2 ≤ (r.1-l.1)+(t.2-d.2) :=
    (sq_le_sq₀ (by positivity) (add_nonneg hW hH)).mp hsquare
  exact (show Real.sqrt 2 ≤ ((r.1-l.1)+(t.2-d.2))/2 by linarith).trans
    (width_area_bound hKc hK hS hl hr hd ht hx hy)

private theorem lower_bound (p u v a b c : Plane)
    (hP : volume (parallelogram p u v) = 1) (hT : volume (triangle a b c) = 1) :
    Real.sqrt 2 ≤ (volume (convexHull ℝ (parallelogram p u v ∪ triangle a b c))).toReal := by
  have hv : ENNReal.ofReal |det₂ u v| = 1 := (parallelogram_volume p u v).symm.trans hP
  have hn : LinearMap.det (basisMap u v) ≠ 0 := by
    rw [basisMap_det]
    intro h
    simp [h] at hv
  let e := LinearMap.equivOfDetNeZero (basisMap u v) hn
  let inv : Plane → Plane := fun q => e.symm (q-p)
  have hInv (q : Plane) : coordinates p u v (inv q) = q := by
    change p + e (e.symm (q-p)) = q
    rw [e.apply_symm_apply]
    abel
  have hp (S : Set Plane) : volume (coordinates p u v '' S) = volume S := by
    rw [volume_coordinates, hv, one_mul]
  have hiT : coordinates p u v '' triangle (inv a) (inv b) (inv c) = triangle a b c := by
    rw [affine_triangle, hInv, hInv, hInv]
  have hnT : volume (triangle (inv a) (inv b) (inv c)) = 1 := by
    rw [← hp, hiT, hT]
  have hiK : coordinates p u v '' (convexHull ℝ (square ∪ triangle (inv a) (inv b) (inv c))) =
      convexHull ℝ (parallelogram p u v ∪ triangle a b c) := by
    rw [AffineMap.image_convexHull, image_union, parallelogram_image, hiT]
  rw [← hiK, hp]
  exact square_lower_bound _ _ _ hnT

private theorem attained :
    ∃ (p u v a b c : Plane),
      volume (parallelogram p u v) = 1 ∧ volume (triangle a b c) = 1 ∧
      Real.sqrt 2 =
        (volume (convexHull ℝ (parallelogram p u v ∪ triangle a b c))).toReal := by
  let r := Real.sqrt 2
  have hr₂ : r^2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr₁ : 1 ≤ r := by nlinarith
  have hp : volume (parallelogram (0,0) (1,0) (0,1)) = 1 := by
    rw [parallelogram_volume]
    norm_num [det₂]
  have ht : volume (triangle (0,0) (r,0) (0,r)) = 1 := by
    rw [triangle_volume]
    have hh : det₂ ((r,0)-(0,0)) ((0,r)-(0,0)) = 2 := by
      simpa [det₂, pow_two] using hr₂
    rw [hh]
    norm_num
  refine ⟨(0,0), (1,0), (0,1), (0,0), (r,0), (0,r), hp, ht, le_antisymm ?_ ?_⟩
  · exact lower_bound _ _ _ _ _ _ hp ht
  have hSq : parallelogram (0,0) (1,0) (0,1) = square := by
    rw [← parallelogram_image]
    have hId : (coordinates (0,0) (1,0) (0,1) : Plane → Plane) = id := by
      funext q
      rcases q with ⟨x,y⟩
      simp [coordinates_apply, smul_eq_mul]
    rw [hId, image_id]
  rw [hSq]
  let Q : Set Plane := { q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧
    q.1 + (r-1)*q.2 ≤ r ∧ (r-1)*q.1 + q.2 ≤ r }
  have hQ : Convex ℝ Q := by
    simpa [Q, ← Set.ofPred_and] using
      (convex_ineq (-1) 0 0).inter ((convex_ineq 0 (-1) 0).inter
        ((convex_ineq 1 (r-1) r).inter (convex_ineq (r-1) 1 r)))
  have hsQ : square ⊆ Q := by
    rintro q ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩⟩
    change 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1+(r-1)*q.2 ≤ r ∧ (r-1)*q.1+q.2 ≤ r
    have hn : 0 ≤ r-1 := by linarith
    exact ⟨hx₀, hy₀,
      by linarith [mul_le_mul_of_nonneg_left hy₁ hn],
      by linarith [mul_le_mul_of_nonneg_left hx₁ hn]⟩
  have htQ : triangle (0,0) (r,0) (0,r) ⊆ Q := by
    apply triangle_subset_convex hQ
    · simp [Q, hr.le]
    · simp [Q, hr.le]
      nlinarith
    · simp [Q, hr.le]
      nlinarith
  have hKQ : convexHull ℝ (square ∪ triangle (0,0) (r,0) (0,r)) ⊆ Q :=
    convexHull_min (union_subset hsQ htQ) hQ
  let T₁ := triangle (0,0) (r,0) (1,1)
  let T₂ := triangle (0,0) (0,r) (1,1)
  have hQT : Q ⊆ T₁ ∪ T₂ := by
    rintro q ⟨hx,hy,hx',hy'⟩
    rcases le_total q.2 q.1 with h | h
    · left
      apply triangle_mem.mpr
      refine ⟨(q.1-q.2)/r,q.2,div_nonneg (sub_nonneg.mpr h) hr.le,hy,?_,?_⟩
      · rw [← le_sub_iff_add_le, div_le_iff₀ hr]
        nlinarith only [hx']
      · apply Prod.ext <;> simp [smul_eq_mul, div_mul_cancel₀ _ hr.ne']
    · right
      apply triangle_mem.mpr
      refine ⟨(q.2-q.1)/r,q.1,div_nonneg (sub_nonneg.mpr h) hr.le,hx,?_,?_⟩
      · rw [← le_sub_iff_add_le, div_le_iff₀ hr]
        nlinarith only [hy']
      · apply Prod.ext <;> simp [smul_eq_mul, div_mul_cancel₀ _ hr.ne']
  have hvol₁ : volume T₁ = ENNReal.ofReal (r/2) := by
    rw [triangle_volume]
    simp [det₂, abs_of_nonneg hr.le]
  have hvol₂ : volume T₂ = ENNReal.ofReal (r/2) := by
    rw [triangle_volume]
    simp [det₂, abs_of_nonneg hr.le]
  have hbound : volume (convexHull ℝ (square ∪ triangle (0,0) (r,0) (0,r))) ≤ ENNReal.ofReal r := by
    refine (measure_mono (hKQ.trans hQT)).trans ((measure_union_le _ _).trans_eq ?_)
    rw [hvol₁, hvol₂, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal hr.le)

end OMA.S_mo_357041

theorem OMA.solution : type_of% @OMA.S_mo_357041.main := by
  constructor
  · exact OMA.S_mo_357041.attained
  · rintro r ⟨p,u,v,a,b,c,hP,hT,rfl⟩
    exact OMA.S_mo_357041.lower_bound p u v a b c hP hT
