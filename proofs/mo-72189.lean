import OMAStatements.S_mo_72189

namespace OMA.Mo72189

open OMA.S_mo_72189
open Set
open scoped BigOperators Matrix

private abbrev Vertex := Fin 13
private abbrev Face := Fin 18
private abbrev Edge := Vertex × Vertex

/- The Wu–Deng triangulation (arXiv:2609.02424) at t = 1/5, scaled by 440. -/
private def coordinates : Fin 13 → ℤ × ℤ := ![
   (-1320, 0), (-330, 440), (192, 224), (1320, 0),
   (192, -224), (-330, -440), (88, 0), (0, 1760),
   (-2640, 1760), (-2640, -1760), (0, -1760), (2640, -1760),
   (2640, 1760)]

private def corners : Fin 18 → Fin 3 → Fin 13 := ![
   ![0, 1, 5], ![1, 2, 6], ![2, 4, 6], ![2, 3, 4], ![4, 5, 6], ![5, 1, 6],
   ![7, 0, 1], ![7, 1, 2], ![7, 2, 3], ![10, 3, 4], ![10, 4, 5], ![10, 5, 0],
   ![0, 7, 8], ![0, 8, 9], ![0, 9, 10], ![3, 10, 11], ![3, 11, 12], ![3, 12, 7]]

private def separatingLines : Fin 18 → Array (ℤ × ℤ × ℤ) := ![
  #[(-2, -1, -220), (-1, 0, -121), (-1, 0, -69), (-2, 1, -220),
    (-1, 0, -330), (4, -9, 5280), (-2, -1, -220), (-1, 0, -165),
    (-1, 0, -165), (-1, 1, 110), (4, 9, 5280), (1, -1, 1320),
    (1, 0, 1320), (1, 2, 1320), (-1, 0, -165), (-1, 0, 495),
    (-1, 0, -165)],
  #[(-28, 13, 2464), (-3, 1, 352), (0, 1, 0), (20, 19, -1760),
    (1, -1, 770), (-12, -29, 8800), (-2, -1, 608), (-1, 1, 252),
    (0, 1, 112), (1, 2, 561), (1, -1, 1045), (1, 0, 825),
    (1, 2, 616), (-1, 1, 704), (-1, 0, 756), (-2, -1, 1184)],
  #[(-1, 0, 192), (28, 13, -2464), (1, 0, -88), (1, 0, -44),
    (0, -1, 224), (-2, -1, 608), (-1, 1, 416), (0, 1, 224),
    (1, 0, -44), (1, 0, -44), (1, 0, 616), (1, 0, -44),
    (-1, 1, 868), (-1, 0, 756), (-2, -1, 1184)],
  #[(3, 1, -352), (1, 0, -140), (1, 0, -96), (0, -1, 224),
    (-28, -141, 36960), (-28, 141, 36960), (0, 1, 224), (1, 0, -96),
    (1, 0, -96), (1, 0, 564), (1, 0, -96), (-1, 1, 1320),
    (-1, 0, 1320), (-1, -2, 1320)],
  #[(20, -19, -1760), (1, -1, 341), (0, -1, 112), (-2, -1, 392),
    (-1, 1, 416), (-12, 29, 8800), (1, 2, 1210), (1, -1, 616),
    (1, 0, 825), (1, 2, 1265), (-1, 1, 868), (-1, 0, 756),
    (-2, -1, 968)],
  #[(1, -1, 770), (-1, -2, 550), (-2, -1, 392), (-1, 1, 263),
    (-1, 1, 110), (1, 2, 1210), (1, -1, 1045), (1, 0, 825),
    (1, 2, 1265), (-1, 1, 715), (-1, 0, 704), (-2, -1, 968)],
  #[(-4, 1, -1760), (-1, 0, 0), (-1, 1, -177), (0, 1, 112),
    (0, 1, 0), (4, -3, 5280), (1, 0, 1320), (0, 1, 0),
    (-1, 1, 275), (-1, 0, 660), (-1, 0, 0)],
  #[(-8, -1, 1760), (0, 1, -112), (0, 1, 0), (0, 1, -112),
    (2, -1, 1760), (1, 0, 825), (0, 1, -112), (0, 1, -112),
    (-1, 0, 756), (-2, -1, 1760)],
  #[(0, 1, 0), (0, 1, 112), (1, 2, 285), (1, 0, 0),
    (1, 0, 660), (1, 2, 340), (0, 1, 0), (-1, 0, 1320),
    (-4, -3, 5280)],
  #[(8, -1, -1760), (1, 0, 0), (1, -1, 452), (1, 0, 660),
    (1, 0, 0), (-4, 3, 5280), (-1, 0, 1320), (0, -1, 0)],
  #[(4, 1, 1760), (0, -1, -112), (1, 0, 825), (2, 1, 1760),
    (-2, 1, 1760), (-1, 0, 756), (0, -1, -112)],
  #[(0, -1, 0), (1, 0, 1320), (4, 3, 5280), (-1, 0, 0), (-1, 0, 660), (-2, -1, 330)],
  #[(4, 3, 5280), (0, 1, 0), (-1, 1, 0), (-1, 0, 660), (-1, 0, 0)],
  #[(-4, 3, -5280), (-1, 0, -660), (-1, 0, 0), (-1, 0, -660)],
  #[(-1, 0, 0), (-1, 0, 660), (-2, -1, 0)],
  #[(-4, -3, 5280), (0, -1, 0)],
  #[(4, -3, -5280)],
  #[]]


private def cut : Fin 8 → ℤ := ![
   -2640, -1320, -330, 0, 88, 192, 1320, 2640]

private def strip : Fin 7 → List Edge := ![
   [(9, 10), (9, 0), (8, 0), (8, 7)],
   [(9, 10), (0, 10), (0, 5), (0, 1), (0, 7), (8, 7)],
   [(9, 10), (0, 10), (5, 10), (5, 4), (5, 6), (1, 6), (1, 2), (1, 7), (0, 7), (8, 7)],
   [(10, 11), (10, 3), (10, 4), (5, 4), (5, 6), (1, 6), (1, 2), (7, 2), (7, 3), (7, 12)],
   [(10, 11), (10, 3), (10, 4), (5, 4), (6, 4), (6, 2), (1, 2), (7, 2), (7, 3), (7, 12)],
   [(10, 11), (10, 3), (4, 3), (2, 3), (7, 3), (7, 12)],
   [(10, 11), (3, 11), (3, 12), (7, 12)]]

private def contains (i : Face) (v : Vertex) : Prop := ∃ k, corners i k = v

private instance (i : Face) (v : Vertex) : Decidable (contains i v) :=
  inferInstanceAs (Decidable (∃ k, corners i k = v))

private def shared (i j : Face) : Finset Vertex :=
  Finset.univ.filter fun v => contains i v ∧ contains j v

private theorem mem_shared {i j : Face} {v : Vertex} :
    v ∈ shared i j ↔ contains i v ∧ contains j v := by
  simp [shared]

private def point (x y : ℝ) : P := WithLp.toLp 2 ![x, y]

@[local simp] private theorem point_x (x y : ℝ) : point x y 0 = x := rfl
@[local simp] private theorem point_y (x y : ℝ) : point x y 1 = y := rfl

private theorem point_ext {p q : P} (hx : p 0 = q 0) (hy : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

private def vertex (v : Vertex) : P := point (coordinates v).1 (coordinates v).2

private def mesh (i : Face) (k : Fin 3) : P := vertex (corners i k)

private theorem vertex_injective : Function.Injective vertex := by
  have hc : ∀ u v : Vertex, coordinates u = coordinates v → u = v := by decide
  intro u v huv
  apply hc
  apply Prod.ext
  · have h := congrArg (fun p : P => p 0) huv
    change ((coordinates u).1 : ℝ) = (coordinates v).1 at h
    exact_mod_cast h
  · have h := congrArg (fun p : P => p 1) huv
    change ((coordinates u).2 : ℝ) = (coordinates v).2 at h
    exact_mod_cast h

private theorem vertex_mem {i : Face} {v : Vertex} (h : contains i v) :
    vertex v ∈ tri (mesh i) := by
  obtain ⟨k, rfl⟩ := h
  exact subset_convexHull ℝ _ ⟨k, rfl⟩

private def detAt {R : Type*} [Ring R] (a b c : R × R) : R :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private theorem det_collinear {a b c p d : P} {r s t : ℝ}
    (ha : a = r • d +ᵥ p) (hb : b = s • d +ᵥ p) (hc : c = t • d +ᵥ p) :
    detAt (a 0, a 1) (b 0, b 1) (c 0, c 1) = 0 := by
  rw [ha, hb, hc]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, detAt]
  ring

private theorem vertex_det {a b c : Vertex} :
    detAt ((vertex a) 0, (vertex a) 1) ((vertex b) 0, (vertex b) 1)
      ((vertex c) 0, (vertex c) 1) = (detAt (coordinates a) (coordinates b) (coordinates c) : ℤ) := by
  simp only [vertex, point_x, point_y, detAt, Int.cast_sub, Int.cast_mul]

private theorem mesh_independent (i : Face) : AffineIndependent ℝ (mesh i) := by
  have hn : ∀ i : Face, detAt (coordinates (corners i 0)) (coordinates (corners i 1))
      (coordinates (corners i 2)) ≠ 0 := by decide
  rw [affineIndependent_iff_not_collinear, collinear_iff_exists_forall_eq_smul_vadd]
  rintro ⟨p, d, h⟩
  obtain ⟨r, hr⟩ := h (mesh i 0) ⟨0, rfl⟩
  obtain ⟨s, hs⟩ := h (mesh i 1) ⟨1, rfl⟩
  obtain ⟨t, ht⟩ := h (mesh i 2) ⟨2, rfl⟩
  have hz := det_collinear hr hs ht
  change detAt ((vertex _) 0, (vertex _) 1) ((vertex _) 0, (vertex _) 1)
    ((vertex _) 0, (vertex _) 1) = 0 at hz
  rw [vertex_det] at hz
  exact hn i (Int.cast_eq_zero.mp hz)

private def separator (i j : Face) : ℤ × ℤ × ℤ :=
  (separatingLines i)[j.val - (i.val + 1)]?.getD (0, 0, 0)

private def lineValue {R : Type*} [Ring R] (l : R × R × R) (x y : R) : R :=
  l.1 * x + l.2.1 * y + l.2.2

private def lineInt (i j : Face) (v : Vertex) : ℤ :=
  lineValue (separator i j) (coordinates v).1 (coordinates v).2

/- Each separating line vanishes on the common vertices, with the other
vertices of the two faces strictly on opposite sides. -/
set_option maxHeartbeats 0 in
private theorem separator_signs : ∀ i j : Face, i < j →
    (∀ a : Fin 3, if contains j (corners i a) then lineInt i j (corners i a) = 0
      else 0 < lineInt i j (corners i a)) ∧
    (∀ a : Fin 3, if contains i (corners j a) then lineInt i j (corners j a) = 0
      else lineInt i j (corners j a) < 0) := by
  intro i
  fin_cases i <;> decide

private def faceLine (i j : Face) (x : P) : ℝ :=
  lineValue (↑(separator i j).1, ↑(separator i j).2.1, ↑(separator i j).2.2) (x 0) (x 1)

private theorem faceLine_vertex (i j : Face) (v : Vertex) :
    faceLine i j (vertex v) = (lineInt i j v : ℝ) := by
  simp only [faceLine, vertex, point_x, point_y, lineInt, lineValue, Int.cast_add, Int.cast_mul]

private theorem faceLine_combination (i j : Face) (v : Fin 3 → P) (w : Fin 3 → ℝ)
    (hw : ∑ a, w a = 1) :
    faceLine i j (∑ a, w a • v a) = ∑ a, w a * faceLine i j (v a) := by
  simp only [faceLine, lineValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Fin.sum_univ_three] at hw ⊢
  linear_combination -(↑(separator i j).2.2 : ℝ) * hw

private theorem triangle_weights {v : Fin 3 → P} {x : P} (hx : x ∈ tri v) :
    ∃ w : Fin 3 → ℝ, (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = 1 ∧ ∑ a, w a • v a = x := by
  change x ∈ convexHull ℝ (range v) at hx
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, h₀, h₁, heq⟩ := hx
  let w' a := if a ∈ s then w a else 0
  refine ⟨w', fun a => by by_cases ha : a ∈ s <;> simp [w', ha, h₀], ?_, ?_⟩
  · calc
      ∑ a, w' a = ∑ a ∈ s, w' a :=
        (Finset.sum_subset (Finset.subset_univ s) (by simp +contextual [w'])).symm
      _ = ∑ a ∈ s, w a := Finset.sum_congr rfl (by simp +contextual [w'])
      _ = 1 := h₁
  · calc
      ∑ a, w' a • v a = ∑ a ∈ s, w' a • v a :=
        (Finset.sum_subset (Finset.subset_univ s) (by simp +contextual [w'])).symm
      _ = ∑ a ∈ s, w a • v a := Finset.sum_congr rfl (by simp +contextual [w'])
      _ = x := by rwa [Finset.affineCombination_eq_linear_combination _ _ _ h₁] at heq

private theorem overlap (i j : Face) (hij : i < j) :
    tri (mesh i) ∩ tri (mesh j) = convexHull ℝ (vertex '' (shared i j : Set Vertex)) := by
  classical
  have hline := separator_signs i j hij
  have hleft (a : Fin 3) :
      0 ≤ faceLine i j (mesh i a) ∧
      (faceLine i j (mesh i a) = 0 → contains j (corners i a)) := by
    change 0 ≤ faceLine i j (vertex _) ∧ _
    simp only [mesh, faceLine_vertex]
    have h := hline.1 a
    by_cases ha : contains j (corners i a)
    · simp [ha] at h
      simp [ha, h]
    · simp [ha] at h
      exact ⟨by exact_mod_cast h.le, fun hz => (h.ne' (by exact_mod_cast hz)).elim⟩
  have hright (a : Fin 3) : faceLine i j (mesh j a) ≤ 0 := by
    simp only [mesh, faceLine_vertex]
    have h := hline.2 a
    by_cases ha : contains i (corners j a)
    · simp [ha] at h
      simp [h]
    · simp [ha] at h
      exact_mod_cast h.le
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx, hy⟩
    obtain ⟨w, hw₀, hw₁, hsum⟩ := triangle_weights hx
    obtain ⟨z, hz₀, hz₁, hsum'⟩ := triangle_weights hy
    have hne (a : Fin 3) : 0 ≤ w a * faceLine i j (mesh i a) :=
      mul_nonneg (hw₀ a) (hleft a).1
    have hle : faceLine i j x ≤ 0 := by
      rw [← hsum', faceLine_combination i j _ z hz₁]
      exact Finset.sum_nonpos fun a _ => mul_nonpos_of_nonneg_of_nonpos (hz₀ a) (hright a)
    rw [← hsum, faceLine_combination i j _ w hw₁] at hle
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hne a)).mp
      (hle.antisymm (Finset.sum_nonneg fun a _ => hne a))
    let s := Finset.univ.filter fun a => contains j (corners i a)
    have hvanish (a : Fin 3) (ha : a ∉ s) : w a = 0 := by
      rcases mul_eq_zero.mp (hzero a (Finset.mem_univ _)) with h | h
      · exact h
      · exact (ha (by simpa [s] using (hleft a).2 h)).elim
    have h₁ : ∑ a ∈ s, w a = 1 :=
      (Finset.sum_subset (Finset.subset_univ s) (fun a _ => hvanish a)).trans hw₁
    have heq : ∑ a ∈ s, w a • mesh i a = x :=
      (Finset.sum_subset (Finset.subset_univ s)
        (fun a _ ha => by rw [hvanish a ha, zero_smul])).trans hsum
    rw [← heq, ← Finset.centerMass_eq_of_sum_1 _ _ h₁]
    refine s.centerMass_mem_convexHull (fun a _ => hw₀ a) (h₁.symm ▸ zero_lt_one) ?_
    intro a ha
    exact ⟨corners i a, mem_shared.mpr ⟨⟨a, rfl⟩, by simpa [s] using ha⟩, rfl⟩
  · refine convexHull_min ?_ ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hi, hj⟩ := mem_shared.mp hv
    exact ⟨vertex_mem hi, vertex_mem hj⟩

private def blend (a b : P) (s : ℝ) : P := (1 - s) • a + s • b

@[local simp] private theorem blend_coord (a b : P) (s : ℝ) (k : Fin 2) :
    blend a b s k = (1 - s) * a k + s * b k := rfl

private theorem vertical_segment {x a b y : ℝ} (ha : a ≤ y) (hb : y ≤ b) :
    point x y ∈ segment ℝ (point x a) (point x b) := by
  rcases eq_or_lt_of_le (ha.trans hb) with hab | hab
  · have hy : y = a := hb.trans_eq hab.symm |>.antisymm ha
    rw [hy]
    exact left_mem_segment ℝ _ _
  · let t := (y - a) / (b - a)
    have hpos : 0 < b - a := sub_pos.mpr hab
    rw [segment_eq_image]
    refine ⟨t, ⟨div_nonneg (sub_nonneg.mpr ha) hpos.le, (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
    change blend _ _ t = _
    apply point_ext
    · simp
      ring
    · simp only [blend_coord, point_y]
      dsimp [t]
      field_simp
      ring

private def xcoord (v : Vertex) : ℤ := (coordinates v).1
private def ycoord (v : Vertex) : ℤ := (coordinates v).2

private noncomputable def height (e : Edge) (x : ℝ) : ℝ :=
  let t := (x - xcoord e.1) / ((xcoord e.2 : ℝ) - xcoord e.1)
  (1 - t) * ycoord e.1 + t * ycoord e.2

private theorem cross_edge (e : Edge) (x : ℝ) (hpos : xcoord e.1 < xcoord e.2)
    (hlo : (xcoord e.1 : ℝ) ≤ x) (hhi : x ≤ xcoord e.2) :
    point x (height e x) ∈ segment ℝ (vertex e.1) (vertex e.2) := by
  let t := (x - xcoord e.1) / ((xcoord e.2 : ℝ) - xcoord e.1)
  have hpos' : 0 < (xcoord e.2 : ℝ) - xcoord e.1 := sub_pos.mpr (by exact_mod_cast hpos)
  rw [segment_eq_image]
  refine ⟨t, ⟨div_nonneg (sub_nonneg.mpr hlo) hpos'.le, (div_le_one hpos').mpr (by linarith)⟩, ?_⟩
  change blend _ _ t = _
  apply point_ext
  · change (1 - t) * xcoord e.1 + t * xcoord e.2 = x
    dsimp [t]
    field_simp
    ring
  · rfl

private theorem height_horizontal (e : Edge) (x : ℝ) (y : ℤ)
    (ha : ycoord e.1 = y) (hb : ycoord e.2 = y) : height e x = y := by
  simp only [height, ha, hb]
  ring

private def containsEdge (i : Face) (e : Edge) : Prop := contains i e.1 ∧ contains i e.2

private instance (i : Face) (e : Edge) : Decidable (containsEdge i e) :=
  inferInstanceAs (Decidable (contains i e.1 ∧ contains i e.2))

private def edgeWalk (e : Edge) : List Edge → Bool
  | [] => decide (∃ i : Face, containsEdge i e)
  | f :: l => decide (∃ i : Face, containsEdge i e ∧ containsEdge i f) && edgeWalk f l

/- The edges meeting a vertical strip, in order from its bottom to its top.
Two consecutive crossings belong to a common triangle. -/
private theorem cover_walk (x y : ℝ) (e : Edge) (l : List Edge) (hw : edgeWalk e l = true)
    (hs : ∀ f ∈ e :: l, xcoord f.1 < xcoord f.2 ∧ (xcoord f.1 : ℝ) ≤ x ∧ x ≤ xcoord f.2)
    (ha : height e x ≤ y) (hb : y ≤ height (l.getLastD e) x) :
    point x y ∈ dom mesh := by
  have on_face (i : Face) (f : Edge) (hf : containsEdge i f)
      (hx : xcoord f.1 < xcoord f.2 ∧ (xcoord f.1 : ℝ) ≤ x ∧ x ≤ xcoord f.2) :
      point x (height f x) ∈ tri (mesh i) :=
    (convex_convexHull ℝ _).segment_subset (vertex_mem hf.1) (vertex_mem hf.2)
      (cross_edge f x hx.1 hx.2.1 hx.2.2)
  induction l generalizing e with
  | nil =>
    obtain ⟨i, hi⟩ : ∃ i : Face, containsEdge i e := of_decide_eq_true hw
    have hy : y = height e x := hb.antisymm ha
    exact mem_iUnion.mpr ⟨i, hy ▸ on_face i e hi (hs e (by simp))⟩
  | cons f l ih =>
    obtain ⟨hw₁, hw₂⟩ : _ ∧ _ := Bool.and_eq_true_iff.mp hw
    by_cases h : y ≤ height f x
    · obtain ⟨i, hie, hif⟩ : ∃ i : Face, containsEdge i e ∧ containsEdge i f :=
        of_decide_eq_true hw₁
      exact mem_iUnion.mpr ⟨i, (convex_convexHull ℝ _).segment_subset
        (on_face i e hie (hs e (by simp))) (on_face i f hif (hs f (by simp)))
        (vertical_segment ha h)⟩
    · exact ih f hw₂ (fun g hg => hs g (by simp [hg])) (le_of_not_ge h)
        (by simpa only [List.getLastD_cons] using hb)

private def firstEdge (s : Fin 7) : Edge := (strip s).headD (0, 0)
private def lastEdge (s : Fin 7) : Edge := (strip s).getLastD (0, 0)

private def spansStrip (s : Fin 7) (e : Edge) : Bool :=
  decide (xcoord e.1 < xcoord e.2 ∧ xcoord e.1 ≤ cut s.castSucc ∧ cut s.succ ≤ xcoord e.2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000 in
private theorem strip_data (s : Fin 7) :
    strip s = firstEdge s :: (strip s).tail ∧
    (strip s).tail.getLastD (firstEdge s) = lastEdge s ∧
    edgeWalk (firstEdge s) (strip s).tail = true ∧
    (strip s).all (spansStrip s) = true ∧
    ycoord (firstEdge s).1 = -1760 ∧ ycoord (firstEdge s).2 = -1760 ∧
    ycoord (lastEdge s).1 = 1760 ∧ ycoord (lastEdge s).2 = 1760 := by
  fin_cases s <;> decide

private def realCut : Fin 8 → ℝ := ![-2640, -1320, -330, 0, 88, 192, 1320, 2640]

private theorem realCut_eq (s : Fin 8) : realCut s = cut s := by
  fin_cases s <;> norm_num [realCut, cut]

private theorem strip_exists (x : ℝ) (ha : -2640 ≤ x) (hb : x ≤ 2640) :
    ∃ s : Fin 7, realCut s.castSucc ≤ x ∧ x ≤ realCut s.succ := by
  by_cases h₀ : x ≤ -1320
  · exact ⟨0, ha, h₀⟩
  by_cases h₁ : x ≤ -330
  · exact ⟨1, le_of_not_ge h₀, h₁⟩
  by_cases h₂ : x ≤ 0
  · exact ⟨2, le_of_not_ge h₁, h₂⟩
  by_cases h₃ : x ≤ 88
  · exact ⟨3, le_of_not_ge h₂, h₃⟩
  by_cases h₄ : x ≤ 192
  · exact ⟨4, le_of_not_ge h₃, h₄⟩
  by_cases h₅ : x ≤ 1320
  · exact ⟨5, le_of_not_ge h₄, h₅⟩
  exact ⟨6, le_of_not_ge h₅, hb⟩

private def side (k : Fin 2) : ℝ := ![2640, 1760] k

private def rectangle : Set P :=
  PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ) ⁻¹' (univ.pi fun k => Icc (-side k) (side k))

private theorem rectangle_mem (p : P) :
    p ∈ rectangle ↔ (-2640 ≤ p 0 ∧ p 0 ≤ 2640) ∧ (-1760 ≤ p 1 ∧ p 1 ≤ 1760) := by
  change (∀ k : Fin 2, k ∈ (univ : Set (Fin 2)) → p k ∈ Icc (-side k) (side k)) ↔ _
  simp [Fin.forall_fin_two, side]

private theorem rectangle_convex : Convex ℝ rectangle :=
  (convex_pi (fun _ _ => convex_Icc _ _)).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap

private theorem rectangle_compact : IsCompact rectangle := by
  unfold rectangle
  rw [← Homeomorph.image_symm]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image
    (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.continuous

private theorem rectangle_interior (p : P) :
    p ∈ interior rectangle ↔
      (-2640 < p 0 ∧ p 0 < 2640) ∧ (-1760 < p 1 ∧ p 1 < 1760) := by
  rw [rectangle, ← Homeomorph.preimage_interior, interior_pi_set Set.finite_univ]
  simp only [interior_Icc]
  change (∀ k : Fin 2, k ∈ (univ : Set (Fin 2)) → p k ∈ Ioo (-side k) (side k)) ↔ _
  simp [Fin.forall_fin_two, side]

private theorem domain_eq : dom mesh = rectangle := by
  refine Subset.antisymm ?_ ?_
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    refine convexHull_min ?_ rectangle_convex hi
    have h : ∀ v : Vertex, (-2640 ≤ xcoord v ∧ xcoord v ≤ 2640) ∧
        (-1760 ≤ ycoord v ∧ ycoord v ≤ 1760) := by decide
    rintro _ ⟨k, rfl⟩
    rw [rectangle_mem]
    obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := h (corners i k)
    change (-2640 ≤ (xcoord (corners i k) : ℝ) ∧ (xcoord (corners i k) : ℝ) ≤ 2640) ∧
      (-1760 ≤ (ycoord (corners i k) : ℝ) ∧ (ycoord (corners i k) : ℝ) ≤ 1760)
    exact ⟨⟨by exact_mod_cast h₀, by exact_mod_cast h₁⟩,
      by exact_mod_cast h₂, by exact_mod_cast h₃⟩
  · intro p hp
    obtain ⟨⟨hx₀, hx₁⟩, hy₀, hy₁⟩ := (rectangle_mem p).mp hp
    obtain ⟨s, hlo, hhi⟩ := strip_exists (p 0) hx₀ hx₁
    rw [realCut_eq] at hlo hhi
    obtain ⟨hs, he, hw, hsp, hb₀, hb₁, ht₀, ht₁⟩ := strip_data s
    have hpoint : point (p 0) (p 1) = p := point_ext rfl rfl
    rw [← hpoint]
    refine cover_walk (p 0) (p 1) (firstEdge s) (strip s).tail hw ?_ ?_ ?_
    · intro f hf
      rw [← hs] at hf
      obtain ⟨hf₀, hf₁, hf₂⟩ : xcoord f.1 < xcoord f.2 ∧
          xcoord f.1 ≤ cut s.castSucc ∧ cut s.succ ≤ xcoord f.2 :=
        of_decide_eq_true (List.all_eq_true.mp hsp f hf)
      exact ⟨hf₀, (by exact_mod_cast hf₁ : (xcoord f.1 : ℝ) ≤ cut s.castSucc).trans hlo,
        hhi.trans (by exact_mod_cast hf₂)⟩
    · rw [height_horizontal _ _ _ hb₀ hb₁]
      simpa only [Int.cast_neg, Int.cast_ofNat] using hy₀
    · rw [he, height_horizontal _ _ _ ht₀ ht₁]
      exact hy₁

private theorem domain_disk : Nonempty ((dom mesh) ≃ₜ Metric.closedBall (0 : P) 1) := by
  have hne : (interior rectangle).Nonempty :=
    ⟨point 0 0, (rectangle_interior _).mpr (by simp)⟩
  obtain ⟨e, _, he, _⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall rectangle_convex
      hne rectangle_compact.isBounded
  rw [rectangle_compact.isClosed.closure_eq] at he
  exact ⟨(Homeomorph.setCongr domain_eq).trans ((e.image rectangle).trans (Homeomorph.setCongr he))⟩

private def exponents : Fin 10 → ℕ × ℕ := ![
   (0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (1, 1), (2, 1), (0, 2), (1, 2), (0, 3)]

private def vertexTests : Fin 41 → Face × Face × Vertex := ![
   (6, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (1, 0, 1),
   (5, 0, 1), (6, 0, 1), (7, 0, 1), (2, 1, 2), (3, 1, 2), (7, 1, 2),
   (8, 1, 2), (8, 3, 3), (9, 3, 3), (15, 3, 3), (16, 3, 3), (17, 3, 3),
   (3, 2, 4), (4, 2, 4), (9, 2, 4), (10, 2, 4), (4, 0, 5), (5, 0, 5),
   (10, 0, 5), (11, 0, 5), (2, 1, 6), (4, 1, 6), (5, 1, 6), (7, 6, 7),
   (8, 6, 7), (12, 6, 7), (17, 6, 7), (13, 12, 8), (14, 13, 9), (10, 9, 10),
   (11, 9, 10), (14, 9, 10), (15, 9, 10), (16, 15, 11), (17, 16, 12)]

private def edgeTests : Fin 24 → Face × Face × Edge := ![
   (0, 6, 0, 1), (0, 11, 0, 5), (6, 12, 0, 7), (12, 13, 0, 8), (13, 14, 0, 9),
   (11, 14, 0, 10), (1, 7, 1, 2), (0, 5, 1, 5), (1, 5, 1, 6), (6, 7, 1, 7),
   (3, 8, 2, 3), (2, 3, 2, 4), (1, 2, 2, 6), (7, 8, 2, 7), (3, 9, 3, 4),
   (8, 17, 3, 7), (9, 15, 3, 10), (15, 16, 3, 11), (16, 17, 3, 12), (4, 10, 4, 5),
   (2, 4, 4, 6), (9, 10, 4, 10), (4, 5, 5, 6), (10, 11, 5, 10)]

private def jetWeights : Fin 41 → Fin 3 → ℤ := ![
  ![-3354372, -983949120, -1967898240], ![3354372, 983949120, -1967898240],
  ![0, 1967898240, 0], ![0, 0, -1311932160],
  ![0, -1967898240, 0], ![1124760000, 168043075200, 110684851200],
  ![-1215466560, -169355007360, 0], ![-53669952, -13775287680, -26238643200],
  ![126486528, 20990914560, -84446208000], ![4689778500, -162578988000, 0],
  ![357918000, 134577168000, 0], ![659834175, -63136735200, 829382400],
  ![-720309975, 101219210400, -288625075200], ![-15902208, 5830809600, -23323238400],
  ![15902208, -5830809600, -23323238400], ![0, 10203916800, 0],
  ![0, 0, -6802611200], ![0, -10203916800, 0],
  ![-357918000, -134577168000, 0], ![4987220700, 10080655200, 287795692800],
  ![720309975, -101219210400, -288625075200], ![-659834175, 63136735200, 829382400],
  ![-1124760000, -168043075200, 110684851200], ![1215466560, 169355007360, 0],
  ![-126486528, -20990914560, -84446208000], ![53669952, 13775287680, -26238643200],
  ![0, 0, 700340256000], ![-3862460700, -830858212800, -171901699200],
  ![0, 0, -356536857600], ![-786320703, -42801786720, 208597213440],
  ![736212183, 52240409760, -194165959680], ![-1118124, 491974560, 0],
  ![-5797680, -2550979200, 0], ![-1118124, -491974560, 0],
  ![-1118124, -491974560, 0], ![786320703, 42801786720, 208597213440],
  ![-57024324, 7379618400, -14431253760], ![1118124, -491974560, 0],
  ![5797680, 2550979200, 0], ![5797680, -2550979200, 0],
  ![5797680, -2550979200, 0]]

private def edgeWeights : Fin 24 → ℤ := ![
   -10495457280, -10495457280, -2623864320, -2623864320, 2623864320, -2623864320,
   -291942604800, 0, -713073715200, -41981829120, -106898176000, 0,
   1400680512000, 721562688000, -106898176000, -13605222400, -13605222400, -13605222400,
   13605222400, -291942604800, -1400680512000, -721562688000, -713073715200, 41981829120]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000 in
private theorem shared_cases : ∀ i j : Face, i < j →
    shared i j = ∅ ∨ (∃ v : Vertex, shared i j = {v}) ∨
    (∃ e : Fin 24, (edgeTests e).1 = i ∧ (edgeTests e).2.1 = j ∧
      (edgeTests e).2.2.1 ≠ (edgeTests e).2.2.2 ∧
      shared i j = {(edgeTests e).2.2.1, (edgeTests e).2.2.2}) := by
  intro i
  fin_cases i <;> decide

private theorem hull_vertex_pair (u v : Vertex) :
    convexHull ℝ (vertex '' (({u, v} : Finset Vertex) : Set Vertex)) =
      segment ℝ (vertex u) (vertex v) := by
  rw [Finset.coe_insert, Finset.coe_singleton, image_insert_eq, image_singleton, convexHull_pair]

private theorem intersection_cases (i j : Face) (hne : i ≠ j) :
    tri (mesh i) ∩ tri (mesh j) = ∅ ∨
    (∃ v : Vertex, contains i v ∧ contains j v ∧ tri (mesh i) ∩ tri (mesh j) = {vertex v}) ∨
    (∃ u v : Vertex, u ≠ v ∧ containsEdge i (u, v) ∧ containsEdge j (u, v) ∧
      tri (mesh i) ∩ tri (mesh j) = segment ℝ (vertex u) (vertex v)) := by
  wlog hij : i < j generalizing i j
  · rcases this j i hne.symm (lt_of_le_of_ne (le_of_not_gt hij) hne.symm) with h | h | h
    · exact Or.inl (by rwa [inter_comm])
    · obtain ⟨v, hj, hi, h⟩ := h
      exact Or.inr (Or.inl ⟨v, hi, hj, by rwa [inter_comm]⟩)
    · obtain ⟨u, v, huv, hj, hi, h⟩ := h
      exact Or.inr (Or.inr ⟨u, v, huv, hi, hj, by rwa [inter_comm]⟩)
  rcases shared_cases i j hij with h | ⟨v, h⟩ | ⟨e, _, _, huv, h⟩
  · exact Or.inl (by simp [overlap i j hij, h])
  · have hm : v ∈ shared i j := by simp [h]
    exact Or.inr (Or.inl ⟨v, (mem_shared.mp hm).1, (mem_shared.mp hm).2,
      by simp [overlap i j hij, h]⟩)
  · let u := (edgeTests e).2.2.1
    let v := (edgeTests e).2.2.2
    have hu : u ∈ shared i j := by simp [u, h]
    have hv : v ∈ shared i j := by simp [v, h]
    have hi := mem_shared.mp hu
    have hj := mem_shared.mp hv
    exact Or.inr (Or.inr ⟨u, v, huv, ⟨hi.1, hj.1⟩, ⟨hi.2, hj.2⟩,
      by rw [overlap i j hij, h, hull_vertex_pair]⟩)

private theorem mesh_triangulates : IsTriangulation mesh := by
  refine ⟨mesh_independent, ?_, domain_disk⟩
  intro i j hne
  rcases intersection_cases i j hne with h | ⟨v, ⟨a, ha⟩, ⟨b, hb⟩, h⟩ |
    ⟨u, v, huv, ⟨⟨a, ha⟩, ⟨a', ha'⟩⟩, ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨a, b, by simp [mesh, ha, hb], by simpa [mesh, ha] using h⟩)
  · refine Or.inr (Or.inr ⟨a, a', b, b', ?_, by simp [mesh, ha, hb],
      by simp [mesh, ha', hb'], by simpa [mesh, ha, ha'] using h⟩)
    intro h
    exact huv (ha.symm.trans (h ▸ ha'))

private theorem all_vertices : verts mesh = range vertex := by
  have hc : ∀ v : Vertex, ∃ i : Face, contains i v := by decide
  ext p
  constructor
  · intro hp
    obtain ⟨i, k, hk⟩ := mem_iUnion.mp hp
    exact ⟨corners i k, hk⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨i, k, hk⟩ := hc v
    exact mem_iUnion.mpr ⟨i, k, congrArg vertex hk⟩

private theorem inside_vertex (v : Vertex) : vertex v ∈ interior (dom mesh) ↔ v.val < 7 := by
  have hc : ∀ v : Vertex,
      ((-2640 < xcoord v ∧ xcoord v < 2640) ∧ (-1760 < ycoord v ∧ ycoord v < 1760)) ↔
        v.val < 7 := by decide
  rw [domain_eq, rectangle_interior]
  change ((-2640 < (xcoord v : ℝ) ∧ (xcoord v : ℝ) < 2640) ∧
    (-1760 < (ycoord v : ℝ) ∧ (ycoord v : ℝ) < 1760)) ↔ v.val < 7
  exact_mod_cast hc v

private theorem vertex_counts :
    (boundaryVerts mesh).ncard = 6 ∧ (interiorVerts mesh).ncard = 7 := by
  let inner := Finset.univ.filter fun v : Vertex => v.val < 7
  let outer := Finset.univ.filter fun v : Vertex => ¬ v.val < 7
  have hi : interiorVerts mesh = vertex '' (inner : Set Vertex) := by
    rw [interiorVerts, all_vertices]
    ext p
    constructor
    · rintro ⟨⟨v, rfl⟩, hv⟩
      exact ⟨v, by simpa [inner] using (inside_vertex v).mp hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨mem_range_self v, (inside_vertex v).mpr (by simpa [inner] using hv)⟩
  have hb : boundaryVerts mesh = vertex '' (outer : Set Vertex) := by
    rw [boundaryVerts, all_vertices]
    ext p
    constructor
    · rintro ⟨⟨v, rfl⟩, hv⟩
      exact ⟨v, by simpa [outer, inside_vertex] using hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨mem_range_self v, by simpa [outer, inside_vertex] using hv⟩
  rw [hb, hi, ncard_image_of_injective _ vertex_injective, ncard_image_of_injective _ vertex_injective,
    ncard_coe_finset, ncard_coe_finset]
  decide

private def linked (u v : Vertex) : Prop := u ≠ v ∧ ∃ i : Face, containsEdge i (u, v)

private instance (u v : Vertex) : Decidable (linked u v) :=
  inferInstanceAs (Decidable (u ≠ v ∧ ∃ i : Face, containsEdge i (u, v)))

private def neighbors (v : Vertex) : Finset Vertex := Finset.univ.filter (linked v)

private theorem neighbors_eq (v : Vertex) :
    {w | IsEdge mesh (vertex v) w} = vertex '' (neighbors v : Set Vertex) := by
  ext p
  constructor
  · rintro ⟨hne, i, a, b, ha, hb⟩
    have ha' : corners i a = v := vertex_injective ha
    refine ⟨corners i b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hb⟩
    refine ⟨fun h => hne (by simpa [mesh, ← h] using hb), i, ⟨a, ha'⟩, ⟨b, rfl⟩⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hne, i, ⟨a, ha⟩, ⟨b, hb⟩⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
    exact ⟨fun h => hne (vertex_injective h), i, a, b, congrArg vertex ha, congrArg vertex hb⟩

private theorem no_singular : singularVerts mesh = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro p ⟨⟨hp, hin⟩, hval, hop⟩
  rw [all_vertices] at hp
  obtain ⟨v, rfl⟩ := hp
  have hval' : (neighbors v).card = 4 := by
    rwa [neighbors_eq, ncard_image_of_injective _ vertex_injective, ncard_coe_finset] at hval
  have hc : ∀ v : Vertex, v.val < 7 → (neighbors v).card = 4 → v = 6 := by decide
  obtain rfl := hc v ((inside_vertex v).mp hin) hval'
  have hone : vertex 1 ∈ {w | IsEdge mesh (vertex 6) w} := by
    rw [neighbors_eq]
    exact ⟨1, by decide, rfl⟩
  obtain ⟨w, hw, hs⟩ := hop (vertex 1) hone
  have hw' : w ∈ {w | IsEdge mesh (vertex 6) w} := hw
  rw [neighbors_eq] at hw'
  obtain ⟨z, hz, rfl⟩ := hw'
  by_cases he : z = 1
  · subst z
    rw [openSegment_same, mem_singleton_iff] at hs
    exact (by decide : (6 : Vertex) ≠ 1) (vertex_injective hs)
  rw [openSegment_eq_image] at hs
  obtain ⟨s, _, hs⟩ := hs
  have h₀ : vertex 6 = s • (vertex z - vertex 1) +ᵥ vertex 1 := by
    rw [← hs]
    change (1 - s) • vertex 1 + s • vertex z = s • (vertex z - vertex 1) + vertex 1
    module
  have h₁ : vertex 1 = (0 : ℝ) • (vertex z - vertex 1) +ᵥ vertex 1 := by simp
  have h₂ : vertex z = (1 : ℝ) • (vertex z - vertex 1) +ᵥ vertex 1 := by simp
  have hd := det_collinear h₀ h₁ h₂
  rw [vertex_det] at hd
  have hn : ∀ z : Vertex, z ∈ neighbors 6 → z ≠ 1 →
      detAt (coordinates 6) (coordinates 1) (coordinates z) ≠ 0 := by decide
  exact hn z hz he (Int.cast_eq_zero.mp hd)

private abbrev Column := Face × Fin 10
private abbrev Row := (Fin 41 × Fin 3) ⊕ Fin 24

private def midpointInt (e : Edge) : ℤ × ℤ :=
  ((xcoord e.1 + xcoord e.2) / 2, (ycoord e.1 + ycoord e.2) / 2)

private def transverse (e : Edge) : Fin 3 := if xcoord e.1 = xcoord e.2 then 1 else 2

private structure Comparison where
  left : Face
  right : Face
  location : ℤ × ℤ
  component : Fin 3

private def comparison : Row → Comparison
  | .inl (v, k) =>
    let (i, j, u) := vertexTests v
    ⟨i, j, coordinates u, k⟩
  | .inr v =>
    let (i, j, e) := edgeTests v
    ⟨i, j, midpointInt e, transverse e⟩

private def term {R : Type*} [CommRing R] (k : Fin 3) (n : Fin 10) (x y : R) : R :=
  let (a, b) := exponents n
  if k = 0 then x ^ a * y ^ b
  else if k = 1 then (a : R) * x ^ (a - 1) * y ^ b
  else (b : R) * x ^ a * y ^ (b - 1)

private def entry (r : Row) (z : Column) : ℤ :=
  let q := comparison r
  ((if z.1 = q.left then 1 else 0) - (if z.1 = q.right then 1 else 0)) *
    term q.component z.2 q.location.1 q.location.2

private def weight : Row → ℤ
  | .inl (v, k) => jetWeights v k
  | .inr v => edgeWeights v

/- The nonzero row dependence is an integer identity in every column. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000 in
private theorem weight_annihilates_int (z : Column) :
    ∑ r : Row, weight r * entry r z = 0 := by
  rcases z with ⟨i, n⟩
  fin_cases i <;> fin_cases n <;> decide

private noncomputable def testMatrix : Matrix Row Column ℝ :=
  fun r z => (entry r z : ℝ)

private noncomputable def tests : (Column → ℝ) →ₗ[ℝ] Row → ℝ := testMatrix.mulVecLin

private noncomputable def weightMap : (Row → ℝ) →ₗ[ℝ] ℝ where
  toFun y := (fun r => (weight r : ℝ)) ⬝ᵥ y
  map_add' y z := by simp [dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' a y := by
    change (∑ r : Row, (weight r : ℝ) * (a * y r)) = a * ∑ r : Row, (weight r : ℝ) * y r
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem weight_annihilates :
    tests.range ≤ weightMap.ker := by
  rw [LinearMap.range_le_ker_iff]
  apply LinearMap.ext
  intro c
  change (fun r => (weight r : ℝ)) ⬝ᵥ (testMatrix *ᵥ c) = 0
  rw [Matrix.dotProduct_mulVec]
  have hzero : (fun r => (weight r : ℝ)) ᵥ* testMatrix = 0 := by
    ext z
    change (∑ r : Row, (weight r : ℝ) * (entry r z : ℝ)) = 0
    exact_mod_cast weight_annihilates_int z
  rw [hzero, zero_dotProduct]

private theorem weightMap_ne_zero : weightMap ≠ 0 := by
  intro h
  have he := DFunLike.congr_fun h (Pi.single (Sum.inr 0 : Row) (1 : ℝ))
  change (fun r => (weight r : ℝ)) ⬝ᵥ Pi.single (Sum.inr 0 : Row) 1 = 0 at he
  rw [dotProduct_single_one] at he
  exact (by decide : weight (Sum.inr 0) ≠ 0) (Int.cast_eq_zero.mp he)

private theorem test_nullity : 34 ≤ Module.finrank ℝ tests.ker := by
  have hw := weightMap.finrank_range_add_finrank_ker
  have hd := tests.finrank_range_add_finrank_ker
  have hp : 0 < Module.finrank ℝ weightMap.range := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact weightMap_ne_zero (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz))
  have hr := Submodule.finrank_mono weight_annihilates
  have hrow : Module.finrank ℝ (Row → ℝ) = 147 := by
    simp [Row]
  have hcol : Module.finrank ℝ (Column → ℝ) = 180 := by
    simp [Column, Face]
  omega

private noncomputable def jet (c : Column → ℝ) (i : Face) (k : Fin 3) (p : P) : ℝ :=
  ∑ n, c (i, n) * term k n (p 0) (p 1)

private theorem cast_term (k : Fin 3) (n : Fin 10) (x y : ℤ) :
    (↑(term k n x y) : ℝ) = term k n (x : ℝ) (y : ℝ) := by
  fin_cases k <;> norm_num [term, Int.cast_mul, Int.cast_pow]

private theorem test_apply (r : Row) (c : Column → ℝ) :
    let q := comparison r
    let p := point q.location.1 q.location.2
    tests c r = jet c q.left q.component p - jet c q.right q.component p := by
  let q := comparison r
  let p := point q.location.1 q.location.2
  change ∑ z : Column, ((entry r z : ℤ) : ℝ) * c z = _
  simp only [entry, Int.cast_mul, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, cast_term]
  rw [Fintype.sum_prod_type]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq']
  simp [jet, mul_comm]

private theorem vertex_test (c : tests.ker) (v : Fin 41) (k : Fin 3) :
    let (i, j, u) := vertexTests v
    jet c i k (vertex u) = jet c j k (vertex u) := by
  have h := congrFun (LinearMap.mem_ker.mp c.property) (Sum.inl (v, k))
  rw [test_apply] at h
  exact sub_eq_zero.mp h

private def anchor : Vertex → Face := ![0, 0, 1, 3, 2, 0, 1, 6, 12, 13, 9, 15, 16]

set_option maxHeartbeats 0 in
private theorem vertex_test_covers : ∀ (i : Face) (v : Vertex), contains i v →
    i = anchor v ∨ ∃ e : Fin 41, vertexTests e = (i, anchor v, v) := by
  intro i
  fin_cases i <;> decide

private theorem jet_on_vertex (c : tests.ker) {i j : Face} {v : Vertex}
    (hi : contains i v) (hj : contains j v) (k : Fin 3) :
    jet c i k (vertex v) = jet c j k (vertex v) := by
  have to_anchor (f : Face) (hf : contains f v) :
      jet c f k (vertex v) = jet c (anchor v) k (vertex v) := by
    rcases vertex_test_covers f v hf with rfl | ⟨e, he⟩
    · rfl
    · simpa only [he] using vertex_test c e k
  exact (to_anchor i hi).trans (to_anchor j hj).symm

private theorem midpoint_eq (e : Edge) :
    point (midpointInt e).1 (midpointInt e).2 = blend (vertex e.1) (vertex e.2) (1 / 2) := by
  have hc : ∀ u v : Vertex, 2 * (midpointInt (u, v)).1 = xcoord u + xcoord v ∧
      2 * (midpointInt (u, v)).2 = ycoord u + ycoord v := by decide
  obtain ⟨h₀, h₁⟩ := hc e.1 e.2
  apply point_ext
  · have h : (2 : ℝ) * (midpointInt e).1 = (xcoord e.1 : ℝ) + xcoord e.2 := by
      exact_mod_cast h₀
    change ((midpointInt e).1 : ℝ) = (1 - 1 / 2) * xcoord e.1 + 1 / 2 * xcoord e.2
    linarith
  · have h : (2 : ℝ) * (midpointInt e).2 = (ycoord e.1 : ℝ) + ycoord e.2 := by
      exact_mod_cast h₁
    change ((midpointInt e).2 : ℝ) = (1 - 1 / 2) * ycoord e.1 + 1 / 2 * ycoord e.2
    linarith

private theorem midpoint_test (c : tests.ker) (v : Fin 24) :
    let q := edgeTests v
    let e := q.2.2
    let p := blend (vertex e.1) (vertex e.2) (1 / 2)
    jet c q.1 (transverse e) p = jet c q.2.1 (transverse e) p := by
  have h := congrFun (LinearMap.mem_ker.mp c.property) (Sum.inr v)
  rw [test_apply] at h
  rcases he : edgeTests v with ⟨i, j, e⟩
  simp only [comparison, he, Pi.zero_apply] at h
  change jet c i (transverse e) (point (midpointInt e).1 (midpointInt e).2) -
    jet c j (transverse e) (point (midpointInt e).1 (midpointInt e).2) = 0 at h
  rw [midpoint_eq] at h
  exact sub_eq_zero.mp h

private noncomputable def tangentJet (c : Column → ℝ) (i : Face) (a b p : P) : ℝ :=
  (b 0 - a 0) * jet c i 1 p + (b 1 - a 1) * jet c i 2 p

/- Cubic Hermite interpolation of the restriction to an edge. -/
set_option maxHeartbeats 0 in
private theorem value_along (c : Column → ℝ) (i : Face) (a b : P) (s : ℝ) :
    jet c i 0 (blend a b s) =
      (1 - 3 * s ^ 2 + 2 * s ^ 3) * jet c i 0 a +
      (3 * s ^ 2 - 2 * s ^ 3) * jet c i 0 b +
      (s - 2 * s ^ 2 + s ^ 3) * tangentJet c i a b a +
      (s ^ 3 - s ^ 2) * tangentJet c i a b b := by
  norm_num [jet, tangentJet, Fin.sum_univ_succ, term, exponents, Fin.ext_iff]
  ring

set_option maxHeartbeats 0 in
private theorem tangent_midpoint (c : Column → ℝ) (i : Face) (a b : P) :
    tangentJet c i a b (blend a b (1 / 2)) =
      (3 / 2) * (jet c i 0 b - jet c i 0 a) -
      (1 / 4) * (tangentJet c i a b a + tangentJet c i a b b) := by
  norm_num [jet, tangentJet, Fin.sum_univ_succ, term, exponents, Fin.ext_iff]
  ring

/- Each component of the gradient has a quadratic restriction to the edge. -/
set_option maxHeartbeats 0 in
private theorem gradient_along (c : Column → ℝ) (i : Face) (a b : P) (s : ℝ) (k : Fin 2) :
    jet c i k.succ (blend a b s) =
      ((1 - s) * (1 - 2 * s)) * jet c i k.succ a +
      (s * (2 * s - 1)) * jet c i k.succ b +
      (4 * s * (1 - s)) * jet c i k.succ (blend a b (1 / 2)) := by
  fin_cases k <;> norm_num [jet, Fin.sum_univ_succ, term, exponents, Fin.ext_iff] <;> ring

private theorem edge_agreement (c : Column → ℝ) (i j : Face) (e : Edge) (hne : e.1 ≠ e.2)
    (ha : ∀ k, jet c i k (vertex e.1) = jet c j k (vertex e.1))
    (hb : ∀ k, jet c i k (vertex e.2) = jet c j k (vertex e.2))
    (hm : jet c i (transverse e) (blend (vertex e.1) (vertex e.2) (1 / 2)) =
      jet c j (transverse e) (blend (vertex e.1) (vertex e.2) (1 / 2))) (s : ℝ) :
    let p := blend (vertex e.1) (vertex e.2) s
    jet c i 0 p = jet c j 0 p ∧ ∀ k : Fin 2, jet c i k.succ p = jet c j k.succ p := by
  let a := vertex e.1
  let b := vertex e.2
  let m := blend a b (1 / 2)
  have ha' (k : Fin 3) : jet c i k a = jet c j k a := ha k
  have hb' (k : Fin 3) : jet c i k b = jet c j k b := hb k
  have hta : tangentJet c i a b a = tangentJet c j a b a := by
    simp only [tangentJet, ha']
  have htb : tangentJet c i a b b = tangentJet c j a b b := by
    simp only [tangentJet, hb']
  have htm : tangentJet c i a b m = tangentJet c j a b m := by
    change tangentJet c i a b (blend a b (1 / 2)) = tangentJet c j a b (blend a b (1 / 2))
    rw [tangent_midpoint, tangent_midpoint, hta, htb, ha 0, hb 0]
  have hm' : ∀ k : Fin 2, jet c i k.succ m = jet c j k.succ m := by
    by_cases h : xcoord e.1 = xcoord e.2
    · have hx : a 0 = b 0 := by
        change ((xcoord e.1 : ℤ) : ℝ) = xcoord e.2
        rw [h]
      have hy : b 1 - a 1 ≠ 0 := by
        intro hz
        exact hne (vertex_injective (point_ext hx (sub_eq_zero.mp hz).symm))
      have h₁ : jet c i 1 m = jet c j 1 m := by
        simpa [transverse, h, m, a, b] using hm
      have h₂ : jet c i 2 m = jet c j 2 m := by
        apply mul_left_cancel₀ hy
        simpa [tangentJet, ← hx] using htm
      intro k
      fin_cases k
      · exact h₁
      · exact h₂
    · have hx : b 0 - a 0 ≠ 0 := by
        intro hz
        apply h
        have hc := (sub_eq_zero.mp hz).symm
        change ((xcoord e.1 : ℤ) : ℝ) = xcoord e.2 at hc
        exact_mod_cast hc
      have h₂ : jet c i 2 m = jet c j 2 m := by
        simpa [transverse, h, m, a, b] using hm
      have h₁ : jet c i 1 m = jet c j 1 m := by
        apply mul_left_cancel₀ hx
        apply add_right_cancel (b := (b 1 - a 1) * jet c j 2 m)
        simpa only [tangentJet, h₂] using htm
      intro k
      fin_cases k
      · exact h₁
      · exact h₂
  dsimp only
  constructor
  · rw [value_along, value_along, ha 0, hb 0, hta, htb]
  · intro k
    rw [gradient_along c i a b s k, gradient_along c j a b s k, ha' k.succ, hb' k.succ, hm' k]

open MvPolynomial

private noncomputable def degrees (n : Fin 10) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![(exponents n).1, (exponents n).2]

@[local simp] private theorem degrees_zero (n : Fin 10) : degrees n 0 = (exponents n).1 := by
  simp [degrees]

@[local simp] private theorem degrees_one (n : Fin 10) : degrees n 1 = (exponents n).2 := by
  simp [degrees]

private theorem degrees_injective : Function.Injective degrees := by
  have hc : ∀ u v : Fin 10, exponents u = exponents v → u = v := by decide
  intro u v huv
  apply hc
  apply Prod.ext
  · simpa using congrArg (fun w : Fin 2 →₀ ℕ => w 0) huv
  · simpa using congrArg (fun w : Fin 2 →₀ ℕ => w 1) huv

private noncomputable def patches : (Column → ℝ) →ₗ[ℝ] Face → MvPolynomial (Fin 2) ℝ where
  toFun c i := ∑ n, monomial (degrees n) (c (i, n))
  map_add' c d := by
    funext i
    change (∑ n, monomial (degrees n) (c (i, n) + d (i, n))) = _
    simp only [map_add, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' a c := by
    funext i
    change (∑ n, monomial (degrees n) (a • c (i, n))) = _
    simp only [← smul_monomial, ← Finset.smul_sum, Pi.smul_apply, RingHom.id_apply]

private theorem patches_injective : Function.Injective patches := by
  intro c d h
  funext z
  obtain ⟨i, n⟩ := z
  have he := congrArg (fun p : Face → MvPolynomial (Fin 2) ℝ => coeff (degrees n) (p i)) h
  simpa [patches, coeff_sum, coeff_monomial, degrees_injective.eq_iff] using he

private theorem degree_patch (c : Column → ℝ) (i : Face) : (patches c i).totalDegree ≤ 3 := by
  have hd : ∀ n : Fin 10, (exponents n).1 + (exponents n).2 ≤ 3 := by decide
  change (∑ n, monomial (degrees n) (c (i, n))).totalDegree ≤ 3
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro n _
  by_cases hn : c (i, n) = 0
  · simp [hn]
  · rw [totalDegree_monomial _ hn, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two,
      degrees_zero, degrees_one]
    exact hd n

private theorem eval_patch (c : Column → ℝ) (i : Face) (p : P) :
    ev (patches c i) p = jet c i 0 p := by
  change MvPolynomial.eval (fun k => p k) (∑ n, monomial (degrees n) (c (i, n))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp [eval_monomial, Fin.prod_univ_two, term]

private theorem eval_pderiv_patch (c : Column → ℝ) (i : Face) (p : P) (k : Fin 2) :
    ev (pderiv k (patches c i)) p = jet c i k.succ p := by
  change MvPolynomial.eval (fun k => p k)
    (pderiv k (∑ n, monomial (degrees n) (c (i, n)))) = _
  rw [map_sum (pderiv k), map_sum]
  apply Finset.sum_congr rfl
  intro n _
  fin_cases k <;> simp [pderiv_monomial, eval_monomial, Fin.prod_univ_two,
    Finsupp.single_apply, term, mul_assoc]

private theorem match_patches_lt (c : tests.ker) {i j : Face} (hij : i < j)
    {p : P} (hp : p ∈ tri (mesh i) ∩ tri (mesh j)) :
    ev (patches c i) p = ev (patches c j) p ∧
      ∀ k, ev (pderiv k (patches c i)) p = ev (pderiv k (patches c j)) p := by
  simp only [eval_patch, eval_pderiv_patch]
  rcases shared_cases i j hij with h | ⟨v, h⟩ | ⟨e, hi, hj, hne, h⟩
  · simp [overlap i j hij, h] at hp
  · have hmem : v ∈ shared i j := by simp [h]
    have heq : p = vertex v := by
      simpa [overlap i j hij, h] using hp
    subst p
    have hv := mem_shared.mp hmem
    exact ⟨jet_on_vertex c hv.1 hv.2 0, fun k => jet_on_vertex c hv.1 hv.2 k.succ⟩
  · let edge := (edgeTests e).2.2
    have hau : edge.1 ∈ shared i j := by simp [edge, h]
    have hav : edge.2 ∈ shared i j := by simp [edge, h]
    have heq : tri (mesh i) ∩ tri (mesh j) = segment ℝ (vertex edge.1) (vertex edge.2) := by
      rw [overlap i j hij, h, hull_vertex_pair]
    have hm := midpoint_test c e
    dsimp only at hm
    rw [hi, hj] at hm
    rw [heq, segment_eq_image] at hp
    obtain ⟨s, _, rfl⟩ := hp
    exact edge_agreement c i j edge hne
      (jet_on_vertex c (mem_shared.mp hau).1 (mem_shared.mp hau).2)
      (jet_on_vertex c (mem_shared.mp hav).1 (mem_shared.mp hav).2) hm s

private theorem patches_spline (c : tests.ker) : patches c ∈ splineSet mesh := by
  refine ⟨degree_patch c, ?_⟩
  intro i j p hp
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact match_patches_lt c hij hp
  · exact ⟨rfl, fun _ => rfl⟩
  · obtain ⟨hv, hg⟩ := match_patches_lt c hji ⟨hp.2, hp.1⟩
    exact ⟨hv.symm, fun k => (hg k).symm⟩

end OMA.Mo72189

open OMA.S_mo_72189 OMA.Mo72189 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72189.main) := by
  intro h
  have hrank := h 18 mesh mesh_triangulates
  rw [vertex_counts.1, vertex_counts.2, no_singular, Set.ncard_empty] at hrank
  change Module.finrank ℝ (Submodule.span ℝ (splineSet mesh)) = 33 at hrank
  have : Module.Finite ℝ (Submodule.span ℝ (splineSet mesh)) :=
    Module.finite_of_finrank_pos (by rw [hrank]; decide)
  let embed : tests.ker →ₗ[ℝ] Submodule.span ℝ (splineSet mesh) :=
    (patches.comp tests.ker.subtype).codRestrict _ fun c =>
      Submodule.subset_span (patches_spline c)
  have hembed : Function.Injective embed := by
    intro c d hcd
    apply Subtype.ext
    apply patches_injective
    exact congrArg Subtype.val hcd
  have hle := LinearMap.finrank_le_finrank_of_injective hembed
  exact (by decide : ¬ 34 ≤ 33) (hrank ▸ test_nullity.trans hle)
