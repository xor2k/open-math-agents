import OMAStatements.S_mo_447391

namespace MO447391Proof

open OMA.S_mo_447391 Set Metric
open scoped NNReal

noncomputable section

private def box (c : Plane) (r : ℝ) : Set Plane :=
  {x | ∀ i, c i - r ≤ x i ∧ x i ≤ c i + r}

private theorem compact_box (c : Plane) (r : ℝ) : IsCompact (box c r) := by
  let S : Set (Fin 2 → ℝ) := Set.pi univ (fun i => Icc (c i - r) (c i + r))
  have hS : IsCompact S := isCompact_univ_pi (fun _ => isCompact_Icc)
  have heq : WithLp.toLp 2 '' S = box c r := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i (mem_univ i)
    · intro hx
      exact ⟨WithLp.ofLp x, fun i _ => hx i, rfl⟩
  rw [← heq]
  exact hS.image (PiLp.continuous_toLp 2 _)

private theorem closedBall_subset_box (c : Plane) (r : ℝ) :
    closedBall c r ⊆ box c r := by
  intro x hx i
  have hd := (PiLp.dist_apply_le x c i).trans (mem_closedBall.mp hx)
  rw [Real.dist_eq, abs_le] at hd
  exact ⟨by linarith [hd.1], by linarith [hd.2]⟩

private theorem interior_box_nonempty {c : Plane} {r : ℝ} (hr : 0 < r) :
    (interior (box c r)).Nonempty :=
  ⟨c, interior_maximal (ball_subset_closedBall.trans (closedBall_subset_box c r))
    isOpen_ball (mem_ball_self hr)⟩

private def clip (c : Plane) (r : ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 (fun i => max (c i - r) (min (c i + r) (x i)))

private theorem clip_mem (c : Plane) {r : ℝ} (hr : 0 ≤ r) (x : Plane) :
    clip c r x ∈ box c r := by
  intro i
  change _ ≤ max _ (min _ _) ∧ max _ (min _ _) ≤ _
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_eq {c x : Plane} {r : ℝ} (hx : x ∈ box c r) :
    clip c r x = x := by
  apply PiLp.ext
  intro i
  change max (c i - r) (min (c i + r) (x i)) = x i
  rw [min_eq_right (hx i).2, max_eq_right (hx i).1]

private theorem clip_lipschitz (c : Plane) (r : ℝ) : LipschitzWith 1 (clip c r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) dist_nonneg
  rw [PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  have h : LipschitzWith 1 (fun t : ℝ => max (c i - r) (min (c i + r) t)) :=
    (LipschitzWith.id.const_min _).const_max _
  apply pow_le_pow_left₀ dist_nonneg
  simpa only [clip, PiLp.toLp_apply, NNReal.coe_one, one_mul] using h.dist_le_mul (x i) (y i)

private theorem box_dist {c d x y : Plane} {r : ℝ}
    (hcd : 6 * r ≤ dist (c 0) (d 0)) (hx : x ∈ box c r) (hy : y ∈ box d r) :
    4 * r ≤ dist x y := by
  have hc : dist (c 0) (x 0) ≤ r := by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [(hx 0).2], by linarith [(hx 0).1]⟩
  have hd : dist (y 0) (d 0) ≤ r := by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [(hy 0).1], by linarith [(hy 0).2]⟩
  linarith [dist_triangle4 (c 0) (x 0) (y 0) (d 0), PiLp.dist_apply_le x y 0]

private theorem box_disjoint {c d : Plane} {r : ℝ} (hr : 0 < r)
    (hcd : 6 * r ≤ dist (c 0) (d 0)) : Disjoint (box c r) (box d r) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h := box_dist hcd hx hy
  rw [dist_self] at h
  linarith


private def tileCoord (c d : Plane) (r : ℝ) (s : Fin 2 → Bool) (x : Plane) (i : Fin 2) :
    ℝ :=
  c i + (x i - d i + (if s i then r else -r)) / 2

private theorem tileCoord_mem {c d x : Plane} {r : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ box d r) (s : Fin 2 → Bool) (i : Fin 2) :
    c i - r ≤ tileCoord c d r s x i ∧ tileCoord c d r s x i ≤ c i + r := by
  obtain ⟨hl, hu⟩ := hx i
  unfold tileCoord
  split <;> constructor <;> linarith

private theorem tile_cover {c d y : Plane} {r : ℝ} (hy : y ∈ box c r) :
    ∃ (s : Fin 2 → Bool) (x : Plane), x ∈ box d r ∧ ∀ i, tileCoord c d r s x i = y i := by
  let s : Fin 2 → Bool := fun i => decide (c i ≤ y i)
  let x : Plane := WithLp.toLp 2 (fun i => d i + 2 * (y i - c i) - (if s i then r else -r))
  refine ⟨s, x, ?_, ?_⟩
  · intro i
    obtain ⟨hl, hu⟩ := hy i
    change d i - r ≤ d i + 2 * (y i - c i) - (if s i then r else -r) ∧
      d i + 2 * (y i - c i) - (if s i then r else -r) ≤ d i + r
    by_cases h : c i ≤ y i
    · simp only [s, h, decide_true, if_true]
      constructor <;> linarith
    · simp only [s, h, decide_false, Bool.false_eq_true, if_false]
      constructor <;> linarith
  · intro i
    unfold tileCoord
    change c i + (d i + 2 * (y i - c i) - (if s i then r else -r) - d i +
      (if s i then r else -r)) / 2 = y i
    ring

/-- A map on the two boxes extends to a contraction by extending its coordinates. -/
private theorem exists_tile_map {c d a : Plane} {r : ℝ} (hr : 0 < r)
    (hcd : 6 * r ≤ dist (c 0) (d 0)) (ha : a ∈ box c r) (s : Fin 2 → Bool) :
    ∃ g : Plane → Plane, ContractingWith (3 / 4) g ∧
      (∀ x, g x ∈ box c r) ∧ (∀ x ∈ box c r, g x = a) ∧
      (∀ x ∈ box d r, ∀ i, g x i = tileCoord c d r s x i) := by
  classical
  let u (i : Fin 2) (x : Plane) : ℝ :=
    if x ∈ box c r then a i else tileCoord c d r s x i
  have hd (x : Plane) (hx : x ∈ box d r) : x ∉ box c r :=
    fun hc => Set.disjoint_left.mp (box_disjoint hr hcd) hc hx
  have hmix (i : Fin 2) {x y : Plane} (hx : x ∈ box c r) (hy : y ∈ box d r) :
      dist (a i) (tileCoord c d r s y i) ≤ (1 / 2 : ℝ) * dist x y := by
    have hxy := box_dist hcd hx hy
    obtain ⟨hal, hau⟩ := ha i
    obtain ⟨hyl, hyu⟩ := tileCoord_mem (c := c) hr.le hy s i
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have hu (i : Fin 2) : LipschitzOnWith (1 / 2) (u i) (box c r ∪ box d r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hC : (↑(1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hC]
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · simp only [u, if_pos hx, if_pos hy, dist_self]
      positivity
    · simpa only [u, if_pos hx, if_neg (hd y hy)] using hmix i hx hy
    · rw [dist_comm x y, dist_comm (u i x) (u i y)]
      simpa only [u, if_pos hy, if_neg (hd x hx)] using hmix i hy hx
    · simp only [u, if_neg (hd x hx), if_neg (hd y hy)]
      have hsub : tileCoord c d r s x i - tileCoord c d r s y i = (x i - y i) / 2 := by
        unfold tileCoord
        ring
      rw [Real.dist_eq, hsub, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h := PiLp.dist_apply_le x y i
      rw [Real.dist_eq] at h
      linarith
  choose v hv hex using fun i => (hu i).extend_real
  let w (x : Plane) : Plane := WithLp.toLp 2 (fun i => v i x)
  have hw : LipschitzWith (3 / 4) w := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hC : (↑(3 / 4 : ℝ≥0) : ℝ) = 3 / 4 := by norm_num
    rw [hC]
    have hi (i : Fin 2) : dist (w x i) (w y i) ^ 2 ≤ ((1 / 2 : ℝ) * dist x y) ^ 2 := by
      apply pow_le_pow_left₀ dist_nonneg
      have hC' : (↑(1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      simpa only [w, PiLp.toLp_apply, hC'] using (hv i).dist_le_mul x y
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
    rw [← PiLp.dist_sq_eq_of_L2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hs
    have hnonneg : 0 ≤ (3 / 4 : ℝ) * dist x y := by positivity
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hnonneg
    norm_num at hs
    nlinarith [sq_nonneg (dist x y)]
  refine ⟨clip c r ∘ w, ⟨by norm_num, ?_⟩, fun x => clip_mem c hr.le _, ?_, ?_⟩
  · simpa only [one_mul] using (clip_lipschitz c r).comp hw
  · intro x hx
    have he : w x = a := by
      apply PiLp.ext
      intro i
      have h := (hex i (Or.inl hx : x ∈ box c r ∪ box d r)).symm
      simpa only [u, if_pos hx, w, PiLp.toLp_apply] using h
    change clip c r (w x) = a
    rw [he, clip_eq ha]
  · intro x hx i
    have he (j : Fin 2) : w x j = tileCoord c d r s x j := by
      have h := (hex j (Or.inr hx : x ∈ box c r ∪ box d r)).symm
      simpa only [u, if_neg (hd x hx), w, PiLp.toLp_apply] using h
    have hm : w x ∈ box c r := fun j => by
      have hj := tileCoord_mem (c := c) hr.le hx s j
      rw [← he j] at hj
      exact hj
    change clip c r (w x) i = _
    rw [clip_eq hm, he i]

/-- Clipping the original maps and adding the tile maps gives exactly one box at the
first stage on the union of the two boxes. -/
private theorem exists_box_system {A : Set Plane} (hA : Attractor A) {c d : Plane}
    {r : ℝ} (hr : 0 < r) (hcd : 6 * r ≤ dist (c 0) (d 0)) (hAc : A ⊆ box c r) :
    ∃ F : Family, FiniteIFS F ∧ stage F A = A ∧ stage F (box c r ∪ box d r) = box c r := by
  obtain ⟨H, hH, hHA⟩ := hA.2.2
  obtain ⟨a, ha⟩ := hA.2.1.nonempty
  choose g hgK hgmem hga hgtile using fun s => exists_tile_map hr hcd (hAc ha) s
  let F : Family := (fun f : Plane → Plane => clip c r ∘ f) '' H ∪ range g
  have hmaps {f : Plane → Plane} (hf : f ∈ H) {x : Plane} (hx : x ∈ A) :
      f x ∈ A := by
    rw [← hHA]
    exact ⟨f, hf, x, hx, rfl⟩
  have hF : FiniteIFS F := by
    refine ⟨(hH.1.image _).union (finite_range g), ?_⟩
    rintro f (⟨f, hf, rfl⟩ | ⟨s, rfl⟩)
    · obtain ⟨K, hK⟩ := hH.2 f hf
      refine ⟨K, hK.1, ?_⟩
      simpa only [one_mul] using (clip_lipschitz c r).comp hK.2
    · exact ⟨3 / 4, hgK s⟩
  refine ⟨F, hF, Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨f, ⟨f, hf, rfl⟩ | ⟨s, rfl⟩, x, hx, rfl⟩
    · change clip c r (f x) ∈ A
      rw [clip_eq (hAc (hmaps hf hx))]
      exact hmaps hf hx
    · rwa [hga s x (hAc hx)]
  · intro y hy
    obtain ⟨f, hf, x, hx, rfl⟩ : y ∈ stage H A := hHA.symm ▸ hy
    exact ⟨clip c r ∘ f, Or.inl ⟨f, hf, rfl⟩, x, hx, clip_eq (hAc (hmaps hf hx))⟩
  · rintro y ⟨f, ⟨f, _, rfl⟩ | ⟨s, rfl⟩, x, _, rfl⟩
    · exact clip_mem c hr.le _
    · exact hgmem s x
  · intro y hy
    obtain ⟨s, x, hx, he⟩ := tile_cover (d := d) hy
    refine ⟨g s, Or.inr ⟨s, rfl⟩, x, Or.inr hx, ?_⟩
    apply PiLp.ext
    intro i
    exact (hgtile s x hx i).trans (he i)

private theorem complement_of_boxes {A B : Fractal} {c d : Plane} {r : ℝ} (hr : 0 < r)
    (hcd : 6 * r ≤ dist (c 0) (d 0)) (hA : A.val ⊆ box c r) (hB : B.val ⊆ box d r) :
    Complement A.val B.val := by
  have hdc : 6 * r ≤ dist (d 0) (c 0) := by rwa [dist_comm]
  obtain ⟨F, hF, hFA, hFX⟩ := exists_box_system A.property hr hcd hA
  obtain ⟨G, hG, hGB, hGX⟩ := exists_box_system B.property hr hdc hB
  rw [union_comm (box d r)] at hGX
  refine ⟨F, G, hF, hG, hFA, hGB, box c r ∪ box d r, (compact_box c r).union (compact_box d r),
    (interior_box_nonempty hr).mono (interior_mono subset_union_left), ?_, ?_⟩
  · rw [hFX, hGX]
  · rw [hFX, hGX, Set.disjoint_iff_inter_eq_empty.mp (box_disjoint hr hcd), interior_empty]

private theorem complement_symm {A B : Set Plane} (h : Complement A B) : Complement B A := by
  obtain ⟨F, G, hF, hG, hFA, hGB, X, hc, hi, hu, he⟩ := h
  exact ⟨G, F, hG, hF, hGB, hFA, X, hc, hi,
    by rwa [union_comm], by rwa [inter_comm]⟩

private theorem pair_attractor {a b : Plane} (hab : a ≠ b) : Attractor ({a, b} : Set Plane) := by
  let S : Set Plane := {a, b}
  let F : Family := (fun z : Plane => fun _ : Plane => z) '' S
  have hS : S.Finite := (finite_singleton b).insert a
  refine ⟨hS.isCompact, ⟨a, by simp, b, by simp, hab⟩, F, ⟨hS.image _, ?_⟩, ?_⟩
  · rintro f ⟨z, _, rfl⟩
    exact ⟨0, by norm_num, LipschitzWith.const _⟩
  · ext y
    constructor
    · rintro ⟨f, ⟨z, hz, rfl⟩, x, _, rfl⟩
      exact hz
    · intro hy
      exact ⟨fun _ => y, ⟨y, hy, rfl⟩, a, by simp, rfl⟩

private def point (t : ℝ) : Plane := WithLp.toLp 2 (fun _ => t)

private theorem point_dist {a b : ℝ} (hab : a ≤ b) :
    dist (point a 0) (point b 0) = b - a := by
  change dist a b = b - a
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)]

private def seed (t r : ℝ) (hr : 0 < r) : Fractal :=
  ⟨{point t, point (t + r)}, pair_attractor (fun h => by
    have he := congrArg (fun x : Plane => x 0) h
    change t = t + r at he
    linarith)⟩

private theorem seed_subset (t : ℝ) {r : ℝ} (hr : 0 < r) :
    (seed t r hr).val ⊆ box (point t) r := by
  intro x hx
  change x ∈ ({point t, point (t + r)} : Set Plane) at hx
  rcases mem_insert_iff.mp hx with rfl | hx
  · intro i
    change t - r ≤ t ∧ t ≤ t + r
    constructor <;> linarith
  · rw [mem_singleton_iff.mp hx]
    intro i
    change t - r ≤ t + r ∧ t + r ≤ t + r
    constructor <;> linarith

private theorem chains (A B : Fractal) : Chain A 2 B ∧ Chain A 3 B := by
  have hcompact := A.property.1.union B.property.1
  obtain ⟨r, hr, hR⟩ := hcompact.isBounded.subset_closedBall_lt 0 (point 0)
  have hbox : A.val ∪ B.val ⊆ box (point 0) r := hR.trans (closedBall_subset_box _ _)
  let C := seed (6 * r) r hr
  let D := seed (12 * r) r hr
  have hC : C.val ⊆ box (point (6 * r)) r := seed_subset _ hr
  have hD : D.val ⊆ box (point (12 * r)) r := seed_subset _ hr
  have h0C : 6 * r ≤ dist (point 0 0) (point (6 * r) 0) := by
    rw [point_dist (by positivity)]
    linarith
  have h0D : 6 * r ≤ dist (point 0 0) (point (12 * r) 0) := by
    rw [point_dist (by positivity)]
    linarith
  have hCD : 6 * r ≤ dist (point (6 * r) 0) (point (12 * r) 0) := by
    rw [point_dist (by linarith)]
    linarith
  have hAC : Complement A.val C.val :=
    complement_of_boxes hr h0C (subset_union_left.trans hbox) hC
  have hBC : Complement B.val C.val :=
    complement_of_boxes hr h0C (subset_union_right.trans hbox) hC
  have hBD : Complement B.val D.val :=
    complement_of_boxes hr h0D (subset_union_right.trans hbox) hD
  have hCD' : Complement C.val D.val := complement_of_boxes hr hCD hC hD
  exact ⟨(Chain.start.step hAC).step (complement_symm hBC),
    ((Chain.start.step hAC).step hCD').step (complement_symm hBD)⟩

end

end MO447391Proof

open OMA.S_mo_447391 Set

theorem OMA.solution : type_of% @OMA.S_mo_447391.main := by
  have hall (A : Fractal) : {B : Fractal | Plementary A B} = univ := by
    ext B
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨1, (MO447391Proof.chains A B).2⟩
  refine ⟨?_, MO447391Proof.chains⟩
  ext S
  constructor
  · rintro ⟨A, rfl⟩
    exact mem_singleton_iff.mpr (hall A)
  · intro hS
    rw [mem_singleton_iff.mp hS]
    exact ⟨MO447391Proof.seed 0 1 zero_lt_one, hall _⟩

