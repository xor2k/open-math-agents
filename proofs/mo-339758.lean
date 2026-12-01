import OMAStatements.S_mo_339758

open Set
open OMA.S_mo_339758

namespace OMA_mo_339758

-- The closed convex set of hit parameters is either empty or a closed interval.
private theorem hit_interval (a b c : Plane) (r : ℝ) :
    ∃ l u : ℝ, l ∈ Icc (0 : ℝ) 1 ∧ u ∈ Icc (0 : ℝ) 1 ∧
      ∀ t, hit a b c r t ↔ t ∈ Icc l u := by
  let S := Icc (0 : ℝ) 1 ∩ AffineMap.lineMap a b ⁻¹' Metric.closedBall c r
  have hsub : S ⊆ Icc (0 : ℝ) 1 := inter_subset_left
  have hcompact : IsCompact S :=
    isCompact_Icc.inter_right (Metric.isClosed_closedBall.preimage AffineMap.lineMap_continuous)
  by_cases h : S.Nonempty
  · have hconvex : Convex ℝ S :=
      (convex_Icc 0 1).inter ((convex_closedBall c r).affine_preimage _)
    have heq := eq_Icc_of_connected_compact ⟨h, hconvex.isPreconnected⟩ hcompact
    exact ⟨sInf S, sSup S, hsub (hcompact.sInf_mem h), hsub (hcompact.sSup_mem h),
      fun t => Iff.of_eq (congrArg (t ∈ ·) heq)⟩
  · refine ⟨1, 0, right_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one, fun t => ?_⟩
    change t ∈ S ↔ t ∈ Icc (1 : ℝ) 0
    rw [Set.not_nonempty_iff_eq_empty.mp h, Icc_eq_empty (by norm_num : ¬ (1 : ℝ) ≤ 0)]

private noncomputable def nextEndpoint (E : Finset ℝ) (h1 : 1 ∈ E) (x : ℝ) : ℝ :=
  if hx : x < 1 then
    (E.filter (x < ·)).min' ⟨1, Finset.mem_filter.mpr ⟨h1, hx⟩⟩
  else 1

private theorem nextEndpoint_spec {E : Finset ℝ} (h1 : 1 ∈ E) {x : ℝ} (hx : x < 1) :
    nextEndpoint E h1 x ∈ E ∧
      x < nextEndpoint E h1 x ∧
      ∀ z ∈ E, x < z → nextEndpoint E h1 x ≤ z := by
  rw [nextEndpoint, dif_pos hx]
  have h := Finset.mem_filter.mp
    (Finset.min'_mem (E.filter (x < ·)) ⟨1, Finset.mem_filter.mpr ⟨h1, hx⟩⟩)
  exact ⟨h.1, h.2, fun z hz hxz => Finset.min'_le _ z (Finset.mem_filter.mpr ⟨hz, hxz⟩)⟩

-- Interval membership is constant between consecutive endpoints.
private theorem mem_Icc_iff_of_gap {E : Finset ℝ} {x y t s l u : ℝ}
    (hgap : ∀ z ∈ E, z ≤ x ∨ y ≤ z) (ht : t ∈ Ioo x y) (hs : s ∈ Ioo x y)
    (hl : l ∈ E) (hu : u ∈ E) : t ∈ Icc l u ↔ s ∈ Icc l u := by
  rcases ht with ⟨hxt, hty⟩
  rcases hs with ⟨hxs, hsy⟩
  rcases hgap l hl with hL | hL <;> rcases hgap u hu with hU | hU <;>
    constructor <;> rintro ⟨hlo, hhi⟩ <;> constructor <;> linarith

-- Take every endpoint and the midpoint of each gap.
private theorem exists_samples {m : ℕ} (l u : Fin m → ℝ)
    (hl : ∀ j, l j ∈ Icc (0 : ℝ) 1) (hu : ∀ j, u j ∈ Icc (0 : ℝ) 1) :
    ∃ S : Finset ℝ, S.card ≤ 4 * m + 3 ∧ (∀ t ∈ S, t ∈ Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ S, ∀ j, t ∈ Icc (l j) (u j) ↔ s ∈ Icc (l j) (u j) := by
  let L := Finset.univ.image l
  let U := Finset.univ.image u
  let E := insert 0 (insert 1 (L ∪ U))
  have h0 : 0 ∈ E := by simp [E]
  have h1 : 1 ∈ E := by simp [E]
  have hEl (j : Fin m) : l j ∈ E := by simp [E, L]
  have hEu (j : Fin m) : u j ∈ E := by simp [E, U]
  have hE (z : ℝ) (hz : z ∈ E) : z ∈ Icc (0 : ℝ) 1 := by
    simp only [E, L, U, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hz
    rcases hz with rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact left_mem_Icc.mpr zero_le_one
    · exact right_mem_Icc.mpr zero_le_one
    · exact hl j
    · exact hu j
  let mid (x : ℝ) := (x + nextEndpoint E h1 x) / 2
  let M := (E.erase 1).image mid
  refine ⟨E ∪ M, ?_, ?_, ?_⟩
  · have hL : L.card ≤ m := Finset.card_image_le.trans_eq (Finset.card_fin m)
    have hU : U.card ≤ m := Finset.card_image_le.trans_eq (Finset.card_fin m)
    have hEcard : E.card ≤ 2 * m + 2 := by
      have h := Finset.card_insert_le (0 : ℝ) (insert 1 (L ∪ U))
      have h' := Finset.card_insert_le (1 : ℝ) (L ∪ U)
      have h'' := Finset.card_union_le L U
      change E.card ≤ _ at h
      omega
    have hM : M.card ≤ E.card - 1 :=
      Finset.card_image_le.trans_eq (Finset.card_erase_of_mem h1)
    exact (Finset.card_union_le E M).trans (by omega)
  · intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact hE s hs
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨hx1, hxE⟩ := Finset.mem_erase.mp hx
      obtain ⟨hx0, hxle⟩ := hE x hxE
      have hyE := (nextEndpoint_spec h1 (lt_of_le_of_ne hxle hx1)).1
      obtain ⟨hy0, hy1⟩ := hE _ hyE
      change mid x ∈ Icc (0 : ℝ) 1
      exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  · intro t ht
    by_cases htE : t ∈ E
    · exact ⟨t, Finset.mem_union_left _ htE, fun _ => Iff.rfl⟩
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun e => htE (e ▸ h0))
    let lower := E.filter (· < t)
    have hn : lower.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0, ht0⟩⟩
    let x := lower.max' hn
    obtain ⟨hxE, hxt⟩ := Finset.mem_filter.mp (Finset.max'_mem lower hn)
    have hx1 : x < 1 := hxt.trans_le ht.2
    let y := nextEndpoint E h1 x
    obtain ⟨hyE, hxy, hymin⟩ := nextEndpoint_spec h1 hx1
    have hty : t < y := by
      by_contra! hyt
      have hne : y ≠ t := fun e => htE (e ▸ hyE)
      have hyle : y ≤ x := Finset.le_max' lower y
        (Finset.mem_filter.mpr ⟨hyE, lt_of_le_of_ne hyt hne⟩)
      exact (not_le_of_gt hxy) hyle
    have hgap (z : ℝ) (hz : z ∈ E) : z ≤ x ∨ y ≤ z :=
      (le_or_gt z x).imp_right (hymin z hz)
    have hmid : mid x ∈ Ioo x y := by
      change (x + y) / 2 ∈ Ioo x y
      exact ⟨by linarith, by linarith⟩
    have hmem : mid x ∈ M :=
      Finset.mem_image_of_mem mid (Finset.mem_erase.mpr ⟨hx1.ne, hxE⟩)
    exact ⟨mid x, Finset.mem_union_right _ hmem,
      fun j => mem_Icc_iff_of_gap hgap ⟨hxt, hty⟩ hmid (hEl j) (hEu j)⟩

end OMA_mo_339758

theorem OMA.solution : type_of% @OMA.S_mo_339758.main := by
  classical
  intro k m a b center r
  choose l u hl hu hinterval using
    (fun (i : Fin k) (j : Fin m) => OMA_mo_339758.hit_interval (a i) (b i) (center j) (r j))
  choose sample hcard hbounds hsample using
    (fun i : Fin k => OMA_mo_339758.exists_samples (l i) (u i) (hl i) (hu i))
  have hequiv (chosen : Finset (Fin m)) :
      preserves a b center r chosen ↔ passes a b center r sample chosen := by
    constructor
    · intro h i t _ ht
      exact h i t ht
    · intro h i t ht
      obtain ⟨j, hj⟩ := ht
      obtain ⟨s, hs, hsame⟩ := hsample i t hj.1
      have hhit (d : Fin m) :
          hit (a i) (b i) (center d) (r d) t ↔ hit (a i) (b i) (center d) (r d) s :=
        (hinterval i d t).trans ((hsame d).trans (hinterval i d s).symm)
      obtain ⟨d, hd, hds⟩ := h i s hs ⟨j, (hhit j).mp hj⟩
      exact ⟨d, hd, (hhit d).mpr hds⟩
  let admissible := (Finset.univ : Finset (Finset (Fin m))).filter (preserves a b center r)
  have huniv : (Finset.univ : Finset (Fin m)) ∈ admissible := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro i t ⟨j, hj⟩
    exact ⟨j, Finset.mem_univ _, hj⟩
  obtain ⟨chosen, hchosen, hmin⟩ :=
    Finset.exists_min_image admissible Finset.card ⟨Finset.univ, huniv⟩
  refine ⟨sample, fun i => ⟨hcard i, hbounds i⟩, hequiv, chosen,
    (hequiv chosen).mp (Finset.mem_filter.mp hchosen).2, ?_⟩
  intro other hother
  exact hmin other (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hother⟩)
