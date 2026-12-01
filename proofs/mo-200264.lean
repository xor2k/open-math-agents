import OMAStatements.S_mo_200264

namespace OMA.P_mo_200264

open S_mo_200264

/-- The vertices of a triangular bipyramid followed by the vertices stacked on its six faces. -/
private def coordinates : Fin 11 → Fin 3 → ℤ :=
  ![![0, 0, 0], ![48, 0, 0], ![0, 48, 0], ![12, 12, 48], ![12, 12, -48],
    ![20, 4, 17], ![4, 20, 17], ![20, 20, 17], ![20, 4, -17], ![4, 20, -17], ![20, 20, -17]]

private def points (i : Fin 11) (k : Fin 3) : ℝ := coordinates i k

/-- The three facets incident with a stacked vertex are consecutive in this listing. -/
private def corners : Fin 18 → Fin 3 → Fin 11 :=
  ![![0, 1, 5], ![0, 3, 5], ![1, 3, 5],
    ![0, 2, 6], ![0, 3, 6], ![2, 3, 6],
    ![1, 2, 7], ![1, 3, 7], ![2, 3, 7],
    ![0, 1, 8], ![0, 4, 8], ![1, 4, 8],
    ![0, 2, 9], ![0, 4, 9], ![2, 4, 9],
    ![1, 2, 10], ![1, 4, 10], ![2, 4, 10]]

private def tri (a : Fin 18) : Finset (Fin 11) := {corners a 0, corners a 1, corners a 2}

private def dot {R : Type*} [CommRing R] (u v : Fin 3 → R) : R :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private def cross {R : Type*} [CommRing R] (u v : Fin 3 → R) : Fin 3 → R :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private def volume (i j k l : Fin 11) : ℤ :=
  dot (cross (coordinates j - coordinates i) (coordinates k - coordinates i))
    (coordinates l - coordinates i)

private abbrev positive (i j k : Fin 11) : Prop :=
  ∀ l, l ∉ ({i, j, k} : Finset (Fin 11)) → 0 < volume i j k l

private abbrev negative (i j k : Fin 11) : Prop :=
  ∀ l, l ∉ ({i, j, k} : Finset (Fin 11)) → volume i j k l < 0

private abbrev mixed (i j k : Fin 11) : Prop :=
  (∃ l, 0 < volume i j k l) ∧ (∃ l, volume i j k l < 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem triple_test : ∀ i j k : Fin 11, i < j → j < k →
    ((positive i j k ∨ negative i j k) ∧
      ∃ a : Fin 18, tri a = {i, j, k}) ∨ mixed i j k := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem tri_sign : ∀ a : Fin 18,
    positive (corners a 0) (corners a 1) (corners a 2) ∨
    negative (corners a 0) (corners a 1) (corners a 2) := by
  decide +kernel

private theorem tri_card : ∀ a, (tri a).card = 3 := by decide +kernel

private theorem tri_injective : Function.Injective tri := by
  show ∀ a b, tri a = tri b → a = b
  decide +kernel

private theorem dot_sum {R : Type*} [CommRing R] (u v : Fin 3 → R) :
    (∑ k, u k * v k) = dot u v := by
  simp [dot, Fin.sum_univ_succ, add_assoc]

private theorem dot_sub (c u v : Fin 3 → ℝ) : dot c (u - v) = dot c u - dot c v := by
  simp only [dot, Pi.sub_apply]
  ring

private theorem dot_neg (c u : Fin 3 → ℝ) : dot (-c) u = -dot c u := by
  simp only [dot, Pi.neg_apply]
  ring

private theorem volume_cast (i j k l : Fin 11) :
    (volume i j k l : ℝ) =
      dot (cross (points j - points i) (points k - points i)) (points l - points i) := by
  simp [volume, cross, dot, points, Pi.sub_apply]

private theorem determinant_identity (c u v w z : Fin 3 → ℝ)
    (hu : dot c u = 0) (hv : dot c v = 0) :
    dot (cross u v) w * dot c z = dot (cross u v) z * dot c w := by
  calc
    _ = dot (cross u v) z * dot c w +
        dot (cross v w) z * dot c u - dot (cross u w) z * dot c v := by
      simp [dot, cross]
      ring
    _ = _ := by rw [hu, hv]; ring

private theorem supporting_identity (c : Fin 3 → ℝ) (i j k : Fin 11)
    (hj : dot c (points j) = dot c (points i))
    (hk : dot c (points k) = dot c (points i)) (l m : Fin 11) :
    (volume i j k l : ℝ) * dot c (points m - points i) =
      (volume i j k m : ℝ) * dot c (points l - points i) := by
  rw [volume_cast, volume_cast]
  exact determinant_identity c _ _ _ _ (by simp [dot_sub, hj]) (by simp [dot_sub, hk])

private theorem volume_on_triangle (i j k l : Fin 11) (hl : l ∈ ({i,j,k} : Finset _)) :
    volume i j k l = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl <;> simp [volume, cross, dot, Pi.sub_apply] <;> ring

private theorem face_of_negative_normal {i j k : Fin 11} (c : Fin 3 → ℝ)
    (hzero : ∀ l ∈ ({i,j,k} : Finset _), dot c (points l - points i) = 0)
    (hneg : ∀ l ∉ ({i,j,k} : Finset _), dot c (points l - points i) < 0) :
    IsFace points {i,j,k} := by
  refine ⟨c, dot c (points i), ?_, ?_⟩
  · intro l
    rw [dot_sum, ← sub_nonpos, ← dot_sub]
    by_cases h : l ∈ ({i,j,k} : Finset _)
    · exact (hzero l h).le
    · exact (hneg l h).le
  · intro l
    rw [dot_sum, ← sub_eq_zero, ← dot_sub]
    exact ⟨fun hl => by_contradiction fun h => (hneg l h).ne hl, hzero l⟩

private theorem tri_isFace (a : Fin 18) : IsFace points (tri a) := by
  let i := corners a 0
  let j := corners a 1
  let k := corners a 2
  let c := cross (points j - points i) (points k - points i)
  change IsFace points {i,j,k}
  have hc (l : Fin 11) : dot c (points l - points i) = (volume i j k l : ℝ) :=
    (volume_cast i j k l).symm
  rcases tri_sign a with hp | hn
  · apply face_of_negative_normal (-c)
    · intro l hl
      rw [dot_neg, hc, volume_on_triangle i j k l hl]
      norm_num
    · intro l hl
      rw [dot_neg, hc, neg_lt_zero]
      exact_mod_cast hp l hl
  · apply face_of_negative_normal c
    · intro l hl
      rw [hc, volume_on_triangle i j k l hl]
      norm_num
    · intro l hl
      rw [hc]
      exact_mod_cast hn l hl

private theorem face_inter {n : ℕ} {P : Fin n → Fin 3 → ℝ} {A B : Finset (Fin n)}
    (hA : IsFace P A) (hB : IsFace P B) : IsFace P (A ∩ B) := by
  obtain ⟨c, b, hle, heq⟩ := hA
  obtain ⟨d, e, hle', heq'⟩ := hB
  refine ⟨c + d, b + e, ?_, ?_⟩
  · intro i
    simpa only [Pi.add_apply, add_mul, Finset.sum_add_distrib] using add_le_add (hle i) (hle' i)
  · intro i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Finset.mem_inter, ← heq, ← heq']
    constructor
    · intro h
      have h₁ := hle i
      have h₂ := hle' i
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h₁, h₂⟩
      rw [h₁, h₂]

private def vertexFacets : Fin 11 → Fin 3 → Fin 18 :=
  ![![0, 1, 3], ![0, 2, 6], ![3, 5, 6], ![1, 2, 4], ![10, 11, 13],
    ![0, 1, 2], ![3, 4, 5], ![6, 7, 8], ![9, 10, 11], ![12, 13, 14], ![15, 16, 17]]

private theorem vertex_intersections : ∀ i,
    tri (vertexFacets i 0) ∩ tri (vertexFacets i 1) ∩ tri (vertexFacets i 2) = {i} := by
  decide +kernel

private theorem points_injective : Function.Injective points := by
  have h : ∀ i j, (∀ k, coordinates i k = coordinates j k) → i = j := by decide +kernel
  intro i j hij
  apply h
  intro k
  have hh := congrFun hij k
  change (coordinates i k : ℝ) = (coordinates j k : ℝ) at hh
  exact_mod_cast hh

private theorem full_dimensional (c : Fin 3 → ℝ) (b : ℝ)
    (h : ∀ i, ∑ k, c k * points i k = b) : c = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [dot_sum, dot] at h0 h1 h2 h3
  change c 0 * (↑(0 : ℤ) : ℝ) + c 1 * (↑(0 : ℤ) : ℝ) + c 2 * (↑(0 : ℤ) : ℝ) = b at h0
  change c 0 * (↑(48 : ℤ) : ℝ) + c 1 * (↑(0 : ℤ) : ℝ) + c 2 * (↑(0 : ℤ) : ℝ) = b at h1
  change c 0 * (↑(0 : ℤ) : ℝ) + c 1 * (↑(48 : ℤ) : ℝ) + c 2 * (↑(0 : ℤ) : ℝ) = b at h2
  change c 0 * (↑(12 : ℤ) : ℝ) + c 1 * (↑(12 : ℤ) : ℝ) + c 2 * (↑(48 : ℤ) : ℝ) = b at h3
  norm_num at h0 h1 h2 h3
  funext k
  fin_cases k
  · change c 0 = 0
    linarith
  · change c 1 = 0
    linarith
  · change c 2 = 0
    linarith

private theorem proper_face_of_three {F : Finset (Fin 11)} (hF : IsFace points F)
    (hproper : F ≠ Finset.univ) (i j k : Fin 11) (hij : i < j) (hjk : j < k)
    (hi : i ∈ F) (hj : j ∈ F) (hk : k ∈ F) :
    ∃ a : Fin 18, F = tri a := by
  obtain ⟨c, b, hle, heq⟩ := hF
  simp only [dot_sum] at hle heq
  have hi' := (heq i).mpr hi
  have hj' := (heq j).mpr hj
  have hk' := (heq k).mpr hk
  have hs (l : Fin 11) : dot c (points l - points i) ≤ 0 := by
    rw [dot_sub, hi', sub_nonpos]
    exact hle l
  have hz (l : Fin 11) : dot c (points l - points i) = 0 ↔ l ∈ F := by
    rw [dot_sub, hi', sub_eq_zero]
    exact heq l
  have hid := supporting_identity c i j k (hj'.trans hi'.symm) (hk'.trans hi'.symm)
  rcases triple_test i j k hij hjk with ⟨hsgn, a, ha⟩ | ⟨⟨u, hu⟩, v, hv⟩
  · have hsub : ({i,j,k} : Finset _) ⊆ F := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, hi, hj, hk, and_self]
    obtain ⟨m, hm⟩ : ∃ m : Fin 11, m ∉ F := by
      by_contra! h
      exact hproper (Finset.eq_univ_of_forall h)
    refine ⟨a, ?_⟩
    rw [ha]
    apply Finset.Subset.antisymm ?_ hsub
    intro l hl
    by_contra hnot
    have hvol : (volume i j k l : ℝ) ≠ 0 := by
      rcases hsgn with hp | hn
      · exact ne_of_gt (by exact_mod_cast hp l hnot)
      · exact ne_of_lt (by exact_mod_cast hn l hnot)
    have h := hid l m
    rw [(hz l).mpr hl, mul_zero, mul_eq_zero] at h
    exact hm ((hz m).mp (h.resolve_left hvol))
  · have hu' : 0 < (volume i j k u : ℝ) := by exact_mod_cast hu
    have hv' : (volume i j k v : ℝ) < 0 := by exact_mod_cast hv
    have hleft : (volume i j k u : ℝ) * dot c (points v - points i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hu'.le (hs v)
    have hright : 0 ≤ (volume i j k v : ℝ) * dot c (points u - points i) :=
      mul_nonneg_of_nonpos_of_nonpos hv'.le (hs u)
    have hu0 : dot c (points u - points i) = 0 := by
      have h := le_antisymm ((hid u v) ▸ hleft) hright
      exact (mul_eq_zero.mp h).resolve_left hv'.ne
    exfalso
    apply hproper
    apply Finset.eq_univ_of_forall
    intro l
    have h := hid u l
    rw [hu0, mul_zero, mul_eq_zero] at h
    exact (hz l).mp (h.resolve_left hu'.ne')

private theorem contains_three (F : Finset (Fin 11)) (h : 3 ≤ F.card) :
    ∃ i j k : Fin 11, i < j ∧ j < k ∧ i ∈ F ∧ j ∈ F ∧ k ∈ F := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < F.card)
  rcases lt_or_gt_of_ne hab with hab' | hba
  · rcases lt_or_gt_of_ne hbc with hbc' | hcb
    · exact ⟨a, b, c, hab', hbc', ha, hb, hc⟩
    · rcases lt_or_gt_of_ne hac with hac' | hca
      · exact ⟨a, c, b, hac', hcb, ha, hc, hb⟩
      · exact ⟨c, a, b, hca, hab', hc, ha, hb⟩
  · rcases lt_or_gt_of_ne hac with hac' | hca
    · exact ⟨b, a, c, hba, hac', hb, ha, hc⟩
    · rcases lt_or_gt_of_ne hbc with hbc' | hcb
      · exact ⟨b, c, a, hbc', hca, hb, hc, ha⟩
      · exact ⟨c, b, a, hcb, hba, hc, hb, ha⟩

private theorem polytope : IsSimplicial3Polytope points := by
  refine ⟨points_injective, ?_, full_dimensional, ?_⟩
  · intro i
    rw [← vertex_intersections i]
    exact face_inter (face_inter (tri_isFace _) (tri_isFace _)) (tri_isFace _)
  · intro F hF hf
    by_contra! h
    obtain ⟨i, j, k, hij, hjk, hi, hj, hk⟩ := contains_three F (by omega)
    obtain ⟨a, rfl⟩ := proper_face_of_three hF hf i j k hij hjk hi hj hk
    simp [tri_card] at h

private theorem facets (F : Finset (Fin 11)) :
    IsFacet points F ↔ ∃ a : Fin 18, F = tri a := by
  constructor
  · rintro ⟨hF, hc⟩
    have hp : F ≠ Finset.univ := by
      intro h
      rw [h] at hc
      simp at hc
    obtain ⟨i, j, k, hij, hjk, hi, hj, hk⟩ := contains_three F hc.ge
    exact proper_face_of_three hF hp i j k hij hjk hi hj hk
  · rintro ⟨a, rfl⟩
    exact ⟨tri_isFace a, tri_card a⟩

private def neighbors (a : Fin 18) : Finset (Fin 18) :=
  Finset.univ.filter (fun b => b ≠ a ∧ (tri a ∩ tri b).card = 2)

private theorem mem_neighbors {a b : Fin 18} :
    b ∈ neighbors a ↔ b ≠ a ∧ (tri a ∩ tri b).card = 2 := by
  simp [neighbors]

private theorem neighbor_symm {a b : Fin 18} (h : b ∈ neighbors a) : a ∈ neighbors b := by
  rw [mem_neighbors] at h ⊢
  exact ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩

private theorem neighbor_card : ∀ a, (neighbors a).card = 3 := by decide +kernel

private theorem edge_of_neighbor : ∀ a b, b ∈ neighbors a →
    ∃ v ∈ tri a, (tri a).erase v ⊆ tri b := by
  decide +kernel

private theorem neighbor_of_edge : ∀ (a b : Fin 18) (v : Fin 11),
    b ≠ a → v ∈ tri a → (tri a).erase v ⊆ tri b → b ∈ neighbors a := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem edge_once : ∀ (a : Fin 18) (v : Fin 11), v ∈ tri a →
    (Finset.univ.filter (fun b => b ≠ a ∧ (tri a).erase v ⊆ tri b)).card = 1 := by
  decide +kernel

/-- adapted from `inter_card` in proofs/mo-433443.lean -/
private theorem codimension_one_union {V : Type} [DecidableEq V] {A B C : Finset V}
    (hA : A ⊆ C) (hB : B ⊆ C) (hAc : A.card + 1 = C.card)
    (hBc : B.card + 1 = C.card) (hne : A ≠ B) : A ∪ B = C := by
  have hnot : ¬ A ⊆ B := fun h =>
    hne (Finset.eq_of_subset_of_card_le h (by omega))
  have hlt : B.card < (A ∪ B).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, by
      intro h
      exact hnot (h ▸ Finset.subset_union_left)⟩)
  exact Finset.eq_of_subset_of_card_le (Finset.union_subset hA hB) (by omega)

private theorem erase_vertex_unique {a b : Fin 18} {u v : Fin 11} (hab : b ≠ a)
    (hu : u ∈ tri a) (hv : v ∈ tri a) (hu' : (tri a).erase u ⊆ tri b)
    (hv' : (tri a).erase v ⊆ tri b) : u = v := by
  by_contra hne
  have hd : (tri a).erase u ≠ (tri a).erase v := by
    intro h
    exact (Finset.notMem_erase u (tri a)) (h ▸ Finset.mem_erase.mpr ⟨hne, hu⟩)
  have hc {x : Fin 11} (hx : x ∈ tri a) : ((tri a).erase x).card + 1 = (tri a).card := by
    rw [Finset.card_erase_of_mem hx, tri_card]
  have hunion := codimension_one_union (Finset.erase_subset u _) (Finset.erase_subset v _)
    (hc hu) (hc hv) hd
  have hsub : tri a ⊆ tri b := hunion ▸ Finset.union_subset hu' hv'
  exact hab (tri_injective (Finset.eq_of_subset_of_card_le hsub (by simp [tri_card]))).symm

private theorem get_order {N : ℕ} {s : Fin N → Finset (Fin 11)} (hs : IsShelling points s) :
    ∃ r : Fin 18 ≃ Fin N, ∀ a, s (r a) = tri a := by
  have hx (a : Fin 18) : ∃ j, s j = tri a :=
    hs.2.2.1 _ ((facets _).mpr ⟨a, rfl⟩)
  choose r hr using hx
  have hinj : Function.Injective r := by
    intro a b h
    exact tri_injective ((hr a).symm.trans ((congrArg s h).trans (hr b)))
  have hsurj : Function.Surjective r := by
    intro j
    obtain ⟨a, ha⟩ := (facets _).mp (hs.2.1 j)
    exact ⟨a, hs.1 ((hr a).trans ha.symm)⟩
  exact ⟨Equiv.ofBijective r ⟨hinj, hsurj⟩, hr⟩

private def previous {N : ℕ} (r : Fin 18 ≃ Fin N) (a : Fin 18) : Finset (Fin 18) :=
  (neighbors a).filter (fun b => r b < r a)

private theorem restriction_eq_previous {N : ℕ} {s : Fin N → Finset (Fin 11)}
    (r : Fin 18 ≃ Fin N) (hr : ∀ a, s (r a) = tri a) (a : Fin 18) :
    (restriction s (r a)).card = (previous r a).card := by
  have hm (v : Fin 11) : v ∈ restriction s (r a) ↔
      v ∈ tri a ∧ ∃ b ∈ previous r a, (tri a).erase v ⊆ tri b := by
    simp only [restriction, Finset.mem_filter, hr a, previous]
    refine and_congr_right fun hv => ⟨?_, ?_⟩
    · rintro ⟨i, hi, hs⟩
      obtain ⟨b, rfl⟩ := r.surjective i
      rw [hr b] at hs
      have hne : b ≠ a := fun h => (ne_of_lt hi) (congrArg r h)
      exact ⟨b, ⟨neighbor_of_edge a b v hne hv hs, hi⟩, hs⟩
    · rintro ⟨b, ⟨_, hb⟩, h⟩
      exact ⟨r b, hb, (hr b).symm ▸ h⟩
  have hx (v : Fin 11) (hv : v ∈ restriction s (r a)) :
      ∃ b ∈ previous r a, (tri a).erase v ⊆ tri b := (hm v |>.mp hv).2
  choose f hf hfe using hx
  refine Finset.card_bij f hf ?_ ?_
  · intro u hu v hv h
    have hb := (mem_neighbors.mp (Finset.mem_filter.mp (hf u hu)).1).1
    exact erase_vertex_unique hb ((hm u).mp hu).1 ((hm v).mp hv).1 (hfe u hu)
      (h ▸ hfe v hv)
  · intro b hb
    have hadj := (Finset.mem_filter.mp hb).1
    obtain ⟨v, hv, he⟩ := edge_of_neighbor a b hadj
    have hvr := (hm v).mpr ⟨hv, b, hb, he⟩
    refine ⟨v, hvr, ?_⟩
    let E := Finset.univ.filter (fun b => b ≠ a ∧ (tri a).erase v ⊆ tri b)
    have hE : E.card = 1 := edge_once a v hv
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hE
    have hbE : b ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_neighbors.mp hadj).1, he⟩
    have hfE : f v hvr ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_neighbors.mp (Finset.mem_filter.mp (hf v hvr)).1).1, hfe v hvr⟩
    rw [hw] at hbE hfE
    exact (Finset.mem_singleton.mp hfE).trans (Finset.mem_singleton.mp hbE).symm

private theorem restriction_nonempty {N : ℕ} {s : Fin N → Finset (Fin 11)}
    (hs : IsShelling points s) {i j : Fin N} (hij : i < j) :
    (restriction s j).Nonempty := by
  obtain ⟨k, hk, v, hv, _, he⟩ := hs.2.2.2 i j hij
  exact ⟨v, Finset.mem_filter.mpr ⟨hv, k, hk, he⟩⟩

/-- A facet with a single restriction vertex introduces that vertex. -/
private theorem new_vertex_of_one {N : ℕ} {s : Fin N → Finset (Fin 11)}
    (hs : IsShelling points s) {j : Fin N} (hj : (restriction s j).card = 1) :
    ∃ v ∈ s j, ∀ i < j, v ∉ s i := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hj
  have hvr : v ∈ restriction s j := by rw [hv]; exact Finset.mem_singleton_self _
  refine ⟨v, (Finset.mem_filter.mp hvr).1, ?_⟩
  intro i hi hvi
  obtain ⟨k, hk, w, hw, hsub, he⟩ := hs.2.2.2 i j hi
  have hwr : w ∈ restriction s j := Finset.mem_filter.mpr ⟨hw, k, hk, he⟩
  rw [hv] at hwr
  have h := hsub (Finset.mem_inter.mpr ⟨hvi, (Finset.mem_filter.mp hvr).1⟩)
  exact (Finset.mem_erase.mp h).1 (Finset.mem_singleton.mp hwr).symm

private theorem restriction_of_new_vertex {N : ℕ} {s : Fin N → Finset (Fin 11)}
    {j : Fin N} {v : Fin 11} (hv : v ∈ s j) (hnew : ∀ i < j, v ∉ s i) :
    (restriction s j).card ≤ 1 := by
  have hsub : restriction s j ⊆ {v} := by
    intro w hw
    obtain ⟨_, i, hi, he⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_singleton.mpr ?_
    by_contra hne
    exact hnew i hi (he (Finset.mem_erase.mpr ⟨fun h => hne h.symm, hv⟩))
  simpa using Finset.card_le_card hsub

private def group (a : Fin 18) : Fin 6 := ⟨a.val / 3, by omega⟩

private def block (g : Fin 6) : Finset (Fin 18) :=
  Finset.univ.filter (fun a => group a = g)

private def tip (g : Fin 6) : Fin 11 := ⟨g.val + 5, by omega⟩

private theorem mem_block {a : Fin 18} {g : Fin 6} : a ∈ block g ↔ group a = g := by
  simp [block]

private theorem block_card : ∀ g, (block g).card = 3 := by decide +kernel

private theorem tip_mem : ∀ a g, tip g ∈ tri a ↔ group a = g := by decide +kernel

private theorem block_neighbors : ∀ a b, group a = group b → a ≠ b → b ∈ neighbors a := by
  decide +kernel

private def low {N : ℕ} (r : Fin 18 ≃ Fin N) : Finset (Fin 18) :=
  Finset.univ.filter (fun a => (previous r a).card ≤ 1)

private theorem mem_low {N : ℕ} {r : Fin 18 ≃ Fin N} {a : Fin 18} :
    a ∈ low r ↔ (previous r a).card ≤ 1 := by simp [low]

/-- Among the faces at a stacked vertex, the first introduces that vertex and the last has
two earlier neighbors. -/
private theorem block_mixed {N : ℕ} {s : Fin N → Finset (Fin 11)}
    (r : Fin 18 ≃ Fin N) (hr : ∀ a, s (r a) = tri a) (g : Fin 6) :
    (∃ a ∈ block g, a ∈ low r) ∧ (∃ b ∈ block g, b ∉ low r) := by
  have hne : (block g).Nonempty := Finset.card_pos.mp (by rw [block_card]; decide)
  obtain ⟨a, ha, ha_min⟩ := Finset.exists_min_image (block g) r hne
  obtain ⟨b, hb, hb_max⟩ := Finset.exists_max_image (block g) r hne
  refine ⟨⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩
  · rw [mem_low, ← restriction_eq_previous r hr]
    apply restriction_of_new_vertex
    · rw [hr a]
      exact (tip_mem a g).mpr (mem_block.mp ha)
    · intro i hi hv
      obtain ⟨c, rfl⟩ := r.surjective i
      rw [hr c] at hv
      exact (not_lt_of_ge (ha_min c (mem_block.mpr ((tip_mem c g).mp hv)))) hi
  · have hin : (block g).erase b ⊆ previous r b := by
      intro a ha
      obtain ⟨hab, hag⟩ := Finset.mem_erase.mp ha
      have hadj := block_neighbors b a ((mem_block.mp hb).trans (mem_block.mp hag).symm) hab.symm
      exact Finset.mem_filter.mpr ⟨hadj, lt_of_le_of_ne (hb_max a hag) (fun h => hab (r.injective h))⟩
    have h := Finset.card_le_card hin
    rw [Finset.card_erase_of_mem hb, block_card] at h
    rw [mem_low]
    omega

private theorem low_card_bound {N : ℕ} {s : Fin N → Finset (Fin 11)}
    (hs : IsShelling points s) (r : Fin 18 ≃ Fin N) (hr : ∀ a, s (r a) = tri a)
    (first : Fin 18) (hfirst : ∀ a, r first ≤ r a) (hfirst_low : first ∈ low r)
    (hone : ∀ a ∈ (low r).erase first, (previous r a).card = 1) :
    (low r).card ≤ 9 := by
  have hnew (a : Fin 18) : ∃ v : Fin 11, a ∈ (low r).erase first →
      v ∈ tri a ∧ ∀ i < r a, v ∉ s i := by
    by_cases ha : a ∈ (low r).erase first
    · have hc := hone a ha
      rw [← restriction_eq_previous r hr] at hc
      obtain ⟨v, hv, hvn⟩ := new_vertex_of_one hs hc
      exact ⟨v, fun _ => ⟨hr a ▸ hv, hvn⟩⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose new hn using hnew
  have hcard := Finset.card_le_card_of_injOn (s := (low r).erase first)
    (t := Finset.univ \ tri first) new (by
      intro a ha
      have ha' := (Finset.mem_erase.mp ha).1
      have hlt : r first < r a := lt_of_le_of_ne (hfirst a) (fun h => ha' (r.injective h).symm)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (hn a ha).2 _ hlt ((hr first).symm ▸ h)⟩)
    (by
      intro a ha b hb he
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (r.injective h)) with hab | hba
      · exact (hn b hb).2 (r a) hab ((hr a).symm ▸ he ▸ (hn a ha).1)
      · exact (hn a ha).2 (r b) hba ((hr b).symm ▸ he.symm ▸ (hn b hb).1))
  rw [Finset.card_erase_of_mem hfirst_low, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, tri_card] at hcard
  omega

private def pairs (U : Finset (Fin 18)) (B : Fin 18 → Finset (Fin 18)) :
    Finset (Fin 18 × Fin 18) :=
  (U.sigma B).map (Equiv.sigmaEquivProd _ _).toEmbedding

private theorem mem_pairs {U : Finset (Fin 18)} {B : Fin 18 → Finset (Fin 18)}
    {p : Fin 18 × Fin 18} : p ∈ pairs U B ↔ p.1 ∈ U ∧ p.2 ∈ B p.1 := by
  let e := (Equiv.sigmaEquivProd (Fin 18) (Fin 18)).toEmbedding
  change e ⟨p.1, p.2⟩ ∈ (U.sigma B).map e ↔ _
  rw [Finset.mem_map' e, Finset.mem_sigma]

private theorem card_pairs (U : Finset (Fin 18)) (B : Fin 18 → Finset (Fin 18)) :
    (pairs U B).card = ∑ a ∈ U, (B a).card := by
  rw [pairs, Finset.card_map, Finset.card_sigma]

private def cut (U : Finset (Fin 18)) : Finset (Fin 18 × Fin 18) :=
  (pairs U neighbors).filter (fun p => p.2 ∉ U)

private theorem mem_cut {U : Finset (Fin 18)} {p : Fin 18 × Fin 18} :
    p ∈ cut U ↔ p.1 ∈ U ∧ p.2 ∈ neighbors p.1 ∧ p.2 ∉ U := by
  simp only [cut, Finset.mem_filter, mem_pairs, and_assoc]

/-- A prefix with one earlier neighbor at each facet after the first has two oriented
internal adjacencies for each facet after the first. -/
private theorem cut_card {N : ℕ} (r : Fin 18 ≃ Fin N) (U : Finset (Fin 18))
    (first : Fin 18) (hf : first ∈ U)
    (hprefix : ∀ a ∈ U, ∀ b, r b < r a → b ∈ U)
    (hzero : (previous r first).card = 0)
    (hone : ∀ a ∈ U.erase first, (previous r a).card = 1) :
    (cut U).card = U.card + 2 := by
  let inner := (pairs U neighbors).filter (fun p => p.2 ∈ U)
  let earlier (p : Fin 18 × Fin 18) := r p.2 < r p.1
  have hinner (p : Fin 18 × Fin 18) :
      p ∈ inner ↔ p.1 ∈ U ∧ p.2 ∈ neighbors p.1 ∧ p.2 ∈ U := by
    simp only [inner, Finset.mem_filter, mem_pairs, and_assoc]
  have harcs : (pairs U neighbors).card = U.card * 3 := by
    rw [card_pairs]
    exact Finset.sum_const_nat (fun a _ => neighbor_card a)
  have hbefore : inner.filter earlier = pairs U (previous r) := by
    ext p
    simp only [Finset.mem_filter, hinner, mem_pairs, previous, earlier]
    exact ⟨fun ⟨⟨ha, hn, _⟩, hlt⟩ => ⟨ha, hn, hlt⟩,
      fun ⟨ha, hn, hlt⟩ => ⟨⟨ha, hn, hprefix _ ha _ hlt⟩, hlt⟩⟩
  have hreverse : (inner.filter earlier).card = (inner.filter fun p => ¬ earlier p).card := by
    apply Finset.card_bijective Prod.swap Prod.swap_bijective
    rintro ⟨a, b⟩
    simp only [Finset.mem_filter, hinner, earlier, Prod.swap]
    constructor
    · rintro ⟨⟨ha, hn, hb⟩, hlt⟩
      exact ⟨⟨hb, neighbor_symm hn, ha⟩, not_lt_of_ge hlt.le⟩
    · rintro ⟨⟨hb, hn, ha⟩, hnlt⟩
      exact ⟨⟨ha, neighbor_symm hn, hb⟩, lt_of_le_of_ne (le_of_not_gt hnlt)
        (fun he => (mem_neighbors.mp hn).1 (r.injective he).symm)⟩
  have hback_card : (inner.filter earlier).card = U.card - 1 := by
    rw [hbefore, card_pairs, ← Finset.sum_erase_add U (fun a => (previous r a).card) hf,
      hzero, add_zero, Finset.sum_const_nat hone, Nat.mul_one, Finset.card_erase_of_mem hf]
  have hinner_card := Finset.card_filter_add_card_filter_not (s := inner) earlier
  have hpart : inner.card + (cut U).card = (pairs U neighbors).card :=
    Finset.card_filter_add_card_filter_not (fun p : Fin 18 × Fin 18 => p.2 ∈ U)
  have hU := Finset.card_pos.mpr ⟨first, hf⟩
  omega

/-- Each of the six triples of facets contributes two cut edges between its own facets. -/
private theorem cut_lower (U : Finset (Fin 18))
    (hmixed : ∀ g, (∃ a ∈ block g, a ∈ U) ∧ (∃ b ∈ block g, b ∉ U)) :
    12 ≤ (cut U).card := by
  let fiber (g : Fin 6) := (cut U).filter (fun p => group p.1 = g)
  have hmem {g : Fin 6} {a b : Fin 18}
      (hag : a ∈ block g) (hbg : b ∈ block g) (ha : a ∈ U) (hb : b ∉ U) :
      (a, b) ∈ fiber g := by
    have hne : a ≠ b := fun h => hb (h ▸ ha)
    have heq := (mem_block.mp hag).trans (mem_block.mp hbg).symm
    exact Finset.mem_filter.mpr
      ⟨mem_cut.mpr ⟨ha, block_neighbors a b heq hne, hb⟩, mem_block.mp hag⟩
  have hfiber (g : Fin 6) : 2 ≤ (fiber g).card := by
    obtain ⟨⟨a, hag, ha⟩, b, hbg, hb⟩ := hmixed g
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    have hsmall : ({a,b} : Finset (Fin 18)).card < (block g).card := by
      simp [hab, block_card]
    obtain ⟨c, hcg, hcn⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
    have hca : c ≠ a := fun h => hcn (by simp [h])
    have hcb : c ≠ b := fun h => hcn (by simp [h])
    apply Finset.one_lt_card.mpr
    by_cases hc : c ∈ U
    · exact ⟨(a,b), hmem hag hbg ha hb, (c,b), hmem hcg hbg hc hb,
        fun h => hca (congrArg Prod.fst h).symm⟩
    · exact ⟨(a,b), hmem hag hbg ha hb, (a,c), hmem hag hcg ha hc,
        fun h => hcb (congrArg Prod.snd h).symm⟩
  calc
    12 = ∑ _g : Fin 6, 2 := by simp
    _ ≤ ∑ g : Fin 6, (fiber g).card := Finset.sum_le_sum (fun g _ => hfiber g)
    _ = (cut U).card :=
      (Finset.card_eq_sum_card_fiberwise (s := cut U) (f := fun p => group p.1)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm

private theorem no_monotone {N : ℕ} (s : Fin N → Finset (Fin 11))
    (hs : IsShelling points s) : ¬ Monotone (fun j => (restriction s j).card) := by
  intro hmon
  obtain ⟨r, hr⟩ := get_order hs
  obtain ⟨first, _, hfirst⟩ :=
    Finset.exists_min_image Finset.univ r ⟨0, Finset.mem_univ _⟩
  have hmin (a : Fin 18) : r first ≤ r a := hfirst a (Finset.mem_univ _)
  have hzero : (previous r first).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact (not_lt_of_ge (hmin a)) (Finset.mem_filter.mp ha).2
  have hf : first ∈ low r := mem_low.mpr (by rw [hzero]; decide)
  have hone (a : Fin 18) (ha : a ∈ (low r).erase first) : (previous r a).card = 1 := by
    obtain ⟨hne, hlow⟩ := Finset.mem_erase.mp ha
    have hlt : r first < r a := lt_of_le_of_ne (hmin a) (fun h => hne (r.injective h).symm)
    have hle := mem_low.mp hlow
    have hpos := Finset.card_pos.mpr (restriction_nonempty hs hlt)
    rw [restriction_eq_previous r hr] at hpos
    omega
  have hprefix (a : Fin 18) (ha : a ∈ low r) (b : Fin 18) (hb : r b < r a) : b ∈ low r := by
    have h : (restriction s (r b)).card ≤ (restriction s (r a)).card := hmon hb.le
    rw [restriction_eq_previous r hr, restriction_eq_previous r hr] at h
    exact mem_low.mpr (h.trans (mem_low.mp ha))
  have h₁ := low_card_bound hs r hr first hmin hf hone
  have h₂ := cut_card r (low r) first hf hprefix hzero hone
  have h₃ := cut_lower (low r) (block_mixed r hr)
  omega

end OMA.P_mo_200264

theorem OMA.solution : type_of% @OMA.S_mo_200264.main :=
  ⟨11, OMA.P_mo_200264.points, OMA.P_mo_200264.polytope, fun _ => OMA.P_mo_200264.no_monotone⟩
