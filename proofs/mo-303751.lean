import OMAStatements.S_mo_303751

/-!
A nonzero point of a convex hull symmetric about the origin is in its relative
interior exactly when its ray extends past it in the hull. Carathéodory's theorem
bounds the size of the resulting forbidden family. A fixed family is a union of
cycles, so inclusion–exclusion and Burnside's lemma give the two counts.
-/

namespace OMA.CountingSymmetricSubsets

open OMA.S_mo_303751
open scoped BigOperators

variable {n : ℕ} {r : ℝ}

private theorem mem_ball_iff (hr : 0 ≤ r) (x : LatticePoint n) :
    x ∈ latticeBall n r ↔ (∑ i, realPoint x i ^ 2) ≤ r ^ 2 := by
  classical
  simp only [latticeBall, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, realPoint,
    and_iff_right_iff_imp]
  intro hx i
  have hi : ((x i : ℤ) : ℝ) ^ 2 ≤ r ^ 2 :=
    (Finset.single_le_sum (f := fun j => ((x j : ℤ) : ℝ) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hx
  have hlo : -r ≤ ((x i : ℤ) : ℝ) := by
    by_contra! h
    nlinarith
  have hhi : ((x i : ℤ) : ℝ) ≤ r := by
    by_contra! h
    nlinarith
  refine ⟨?_, Int.le_floor.mpr hhi⟩
  rw [neg_le]
  apply Int.le_floor.mpr
  push_cast
  linarith

private theorem realPoint_injective : Function.Injective (@realPoint n) := by
  intro x y h
  funext i
  have hi : ((x i : ℤ) : ℝ) = ((y i : ℤ) : ℝ) := congrFun h i
  exact_mod_cast hi

@[simp] private theorem realPoint_zero : realPoint (0 : LatticePoint n) = 0 := by
  ext i
  simp [realPoint]

@[simp] private theorem realPoint_neg (x : LatticePoint n) : realPoint (-x) = -realPoint x := by
  ext i
  simp [realPoint]

private theorem zero_mem_ball (hr : 0 ≤ r) : (0 : LatticePoint n) ∈ latticeBall n r := by
  rw [mem_ball_iff hr]
  simpa using sq_nonneg r

private theorem neg_mem_ball (hr : 0 ≤ r) {x : LatticePoint n}
    (hx : x ∈ latticeBall n r) : -x ∈ latticeBall n r := by
  rw [mem_ball_iff hr] at hx ⊢
  simpa using hx

private theorem hull_le_sq (hr : 0 ≤ r) {S : Finset (LatticePoint n)}
    (hS : S ⊆ latticeBall n r) {y : Fin n → ℝ}
    (hy : y ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n)))) :
    (∑ i, y i ^ 2) ≤ r ^ 2 := by
  let B : Set (Fin n → ℝ) := {v | (∑ i, v i ^ 2) ≤ r ^ 2}
  have hB : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    have hx' : (∑ i, x i ^ 2) ≤ r ^ 2 := hx
    have hy' : (∑ i, y i ^ 2) ≤ r ^ 2 := hy
    change (∑ i, (a * x i + b * y i)^2) ≤ r^2
    calc
      _ ≤ ∑ i, (a * (x i)^2 + b * (y i)^2) := by
        gcongr with i
        calc
          (a * x i + b * y i)^2 =
              (a + b) * (a * (x i)^2 + b * (y i)^2) - a * b * (x i - y i)^2 := by ring
          _ ≤ _ := by rw [hab, one_mul]; exact sub_le_self _ (by positivity)
      _ = a * (∑ i, x i ^ 2) + b * (∑ i, y i ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a * r^2 + b * r^2 := by gcongr
      _ = r^2 := by rw [← add_mul, hab, one_mul]
  apply convexHull_min (s := realPoint '' (S : Set (LatticePoint n))) (t := B) ?_ hB hy
  rintro _ ⟨x, hx, rfl⟩
  exact (mem_ball_iff hr x).mp (hS hx)

private theorem hull_neg_closed {S : Finset (LatticePoint n)}
    (hs : ∀ x ∈ S, -x ∈ S) {y : Fin n → ℝ}
    (hy : y ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n)))) :
    -y ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n))) := by
  let K := convexHull ℝ (realPoint '' (S : Set (LatticePoint n)))
  change -y ∈ K
  have hc : Convex ℝ ((-LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ⁻¹' K) :=
    (convex_convexHull ℝ _).linear_preimage _
  refine convexHull_min ?_ hc hy
  rintro _ ⟨x, hx, rfl⟩
  exact subset_convexHull ℝ _ ⟨-x, hs x hx, realPoint_neg x⟩

private theorem intrinsicInterior_iff_ray {K : Set (Fin n → ℝ)} (hK : Convex ℝ K)
    (h0 : 0 ∈ K) (hneg : ∀ x ∈ K, -x ∈ K) (z : Fin n → ℝ) :
    z ∈ intrinsicInterior ℝ K ↔ ∃ a : ℝ, 1 < a ∧ a • z ∈ K := by
  let L := (affineSpan ℝ K).direction
  have hL : L.toAffineSubspace = affineSpan ℝ K :=
    AffineSubspace.direction_eq_self_iff_zero_mem.mpr (subset_affineSpan ℝ K h0)
  let T : Set L := L.subtype ⁻¹' K
  have hT : Convex ℝ T := hK.linear_preimage L.subtype
  have hInt : intrinsicInterior ℝ K = (fun x : L => (x : Fin n → ℝ)) '' interior T := by
    unfold intrinsicInterior
    rw [← hL]
    rfl
  rw [hInt]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hcont : Continuous (fun a : ℝ => a • y) := continuous_id.smul continuous_const
    have he : ∀ᶠ a : ℝ in nhds 1, a • y ∈ T := by
      apply (hcont.continuousAt (x := 1)).eventually_mem
      simpa using mem_interior_iff_mem_nhds.mp hy
    obtain ⟨a, ha, haT⟩ := he.exists_gt
    exact ⟨a, ha, haT⟩
  · rintro ⟨a, ha, haz⟩
    obtain ⟨w, hw⟩ := Set.Nonempty.intrinsicInterior hK ⟨0, h0⟩
    rw [hInt] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    have hyn : -y ∈ T := hneg _ (interior_subset (s := T) hy)
    have h_mid : (0 : L) ∈ interior T := by
      have h := hT.combo_interior_self_mem_interior hy hyn
        (a := (1/2 : ℝ)) (b := (1/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      simpa [smul_neg] using h
    have ht : a • z ∈ L := by
      change a • z ∈ L.toAffineSubspace
      rw [hL]
      exact subset_affineSpan ℝ K haz
    let v : L := ⟨a • z, ht⟩
    have hv : v ∈ T := haz
    have ha0 : 0 < a := lt_trans zero_lt_one ha
    have hc := hT.combo_interior_self_mem_interior h_mid hv (a := 1 - a⁻¹) (b := a⁻¹)
      (sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)) (inv_nonneg.mpr ha0.le) (sub_add_cancel _ _)
    rw [smul_zero, zero_add] at hc
    refine ⟨a⁻¹ • v, hc, ?_⟩
    change a⁻¹ • (a • z) = z
    rw [smul_smul, inv_mul_cancel₀ ha0.ne', one_smul]


/- Carathéodory's theorem bounds the number of points needed by the affine dimension plus one.
The minimal-cardinality argument is from Ico-NLE's
DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H1.lean. -/
private theorem exists_small_hull {S : Finset (LatticePoint n)} {y : Fin n → ℝ}
    (hy : y ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n)))) :
    ∃ T : Finset (LatticePoint n), T ⊆ S ∧ T.card ≤ n + 1 ∧
      y ∈ convexHull ℝ (realPoint '' (T : Set (LatticePoint n))) := by
  classical
  let U := Caratheodory.minCardFinsetOfMemConvexHull hy
  have hU := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hy
  let T := S.filter fun x => realPoint x ∈ U
  have hTU : T.image realPoint = U := by
    ext v
    simp only [T, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩
      exact hx
    · intro hv
      obtain ⟨x, hx, h⟩ := hU hv
      exact ⟨x, ⟨hx, h ▸ hv⟩, h⟩
  refine ⟨T, Finset.filter_subset _ _, ?_, ?_⟩
  · rw [← Finset.card_image_of_injective T realPoint_injective, hTU]
    simpa [U, Module.finrank_pi] using
      (Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hy).card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  · rw [← Finset.coe_image, hTU]
    exact Caratheodory.mem_minCardFinsetOfMemConvexHull hy

private noncomputable def pair (x : LatticePoint n) : OppositePair n := by
  classical
  exact {x, -x}

private noncomputable def pairs (S : Finset (LatticePoint n)) : Finset (OppositePair n) := by
  classical
  exact (S.erase 0).image pair

private noncomputable def points (A : Finset (OppositePair n)) : Finset (LatticePoint n) := by
  classical
  exact insert 0 (A.biUnion id)

private theorem mem_pair {x y : LatticePoint n} : y ∈ pair x ↔ y = x ∨ y = -x := by
  classical
  simp [pair]

private theorem pair_neg (x : LatticePoint n) : pair (-x) = pair x := by
  ext y
  simp only [mem_pair, neg_neg, or_comm]

private theorem pair_eq_of_mem {x y : LatticePoint n} (hy : y ∈ pair x) : pair y = pair x := by
  rcases mem_pair.mp hy with rfl | rfl
  · rfl
  · exact pair_neg _

private theorem mem_pairs {P : OppositePair n} {S : Finset (LatticePoint n)} :
    P ∈ pairs S ↔ ∃ x ∈ S, x ≠ 0 ∧ pair x = P := by
  classical
  simp only [pairs, Finset.mem_image, Finset.mem_erase]
  tauto

private theorem mem_points {x : LatticePoint n} {A : Finset (OppositePair n)} :
    x ∈ points A ↔ x = 0 ∨ ∃ P ∈ A, x ∈ P := by
  classical
  simp [points]

private theorem pairs_mono {S T : Finset (LatticePoint n)} (h : S ⊆ T) :
    pairs S ⊆ pairs T := by
  intro P hP
  obtain ⟨x, hx, hne, rfl⟩ := mem_pairs.mp hP
  exact mem_pairs.mpr ⟨x, h hx, hne, rfl⟩

private theorem points_mono {A B : Finset (OppositePair n)} (h : A ⊆ B) :
    points A ⊆ points B := by
  intro x hx
  rcases mem_points.mp hx with rfl | ⟨P, hP, hxP⟩
  · exact mem_points.mpr (Or.inl rfl)
  · exact mem_points.mpr (Or.inr ⟨P, h hP, hxP⟩)

private theorem subset_points_pairs (S : Finset (LatticePoint n)) : S ⊆ points (pairs S) := by
  intro x hx
  by_cases h : x = 0
  · exact mem_points.mpr (Or.inl h)
  · exact mem_points.mpr (Or.inr ⟨pair x, mem_pairs.mpr ⟨x, hx, h, rfl⟩,
      mem_pair.mpr (Or.inl rfl)⟩)

private theorem points_pairs {S : Finset (LatticePoint n)} (h0 : 0 ∈ S)
    (hneg : ∀ x ∈ S, -x ∈ S) : points (pairs S) = S := by
  apply Finset.Subset.antisymm _ (subset_points_pairs S)
  intro x hx
  rcases mem_points.mp hx with rfl | ⟨P, hP, hxP⟩
  · exact h0
  · obtain ⟨y, hy, _, rfl⟩ := mem_pairs.mp hP
    rcases mem_pair.mp hxP with rfl | rfl
    · exact hy
    · exact hneg _ hy

private theorem pairs_points {A : Finset (OppositePair n)} (hA : A ⊆ oppositePairs n r) :
    pairs (points A) = A := by
  ext P
  constructor
  · intro hP
    obtain ⟨x, hx, hne, rfl⟩ := mem_pairs.mp hP
    obtain ⟨Q, hQ, hxQ⟩ := (mem_points.mp hx).resolve_left hne
    obtain ⟨y, _, _, rfl⟩ := mem_pairs.mp (hA hQ)
    rwa [pair_eq_of_mem hxQ]
  · intro hP
    obtain ⟨x, _, hne, rfl⟩ := mem_pairs.mp (hA hP)
    exact mem_pairs.mpr ⟨x, mem_points.mpr (Or.inr ⟨pair x, hP, mem_pair.mpr (Or.inl rfl)⟩),
      hne, rfl⟩

private theorem zero_mem_points (A : Finset (OppositePair n)) : 0 ∈ points A :=
  mem_points.mpr (Or.inl rfl)

private theorem points_neg_closed {A : Finset (OppositePair n)} (hA : A ⊆ oppositePairs n r) :
    ∀ x ∈ points A, -x ∈ points A := by
  intro x hx
  rcases mem_points.mp hx with rfl | ⟨P, hP, hxP⟩
  · simpa using zero_mem_points A
  · obtain ⟨y, _, _, rfl⟩ := mem_pairs.mp (hA hP)
    refine mem_points.mpr (Or.inr ⟨_, hP, ?_⟩)
    rcases mem_pair.mp hxP with rfl | rfl <;> simp [mem_pair]

private theorem points_subset_ball (hr : 0 ≤ r) {A : Finset (OppositePair n)}
    (hA : A ⊆ oppositePairs n r) : points A ⊆ latticeBall n r := by
  intro x hx
  rcases mem_points.mp hx with rfl | ⟨P, hP, hxP⟩
  · exact zero_mem_ball hr
  · obtain ⟨y, hy, _, rfl⟩ := mem_pairs.mp (hA hP)
    rcases mem_pair.mp hxP with rfl | rfl
    · exact hy
    · exact neg_mem_ball hr hy

private theorem mem_admissible {S : Finset (LatticePoint n)} :
    S ∈ admissible n r ↔ S ⊆ latticeBall n r ∧ 0 ∈ S ∧ (∀ x ∈ S, -x ∈ S) ∧
      ∀ z : LatticePoint n,
        realPoint z ∈ intrinsicInterior ℝ (convexHull ℝ (realPoint '' (S : Set _))) → z = 0 := by
  classical
  simp only [admissible, Finset.mem_filter, Finset.mem_powerset]

private theorem mem_forbidden {B : Finset (OppositePair n)} :
    B ∈ forbiddenFamilies n r ↔ B ⊆ oppositePairs n r ∧ B.card ≤ n + 1 ∧
      ∃ z ∈ latticeBall n r, z ≠ 0 ∧ ∃ a : ℝ, 1 < a ∧
        a • realPoint z ∈ convexHull ℝ (realPoint '' (points B : Set _)) := by
  classical
  simp only [forbiddenFamilies, points, Finset.mem_filter, Finset.mem_powerset]

private theorem admissible_points_iff (hr : 0 ≤ r) {A : Finset (OppositePair n)}
    (hA : A ⊆ oppositePairs n r) :
    points A ∈ admissible n r ↔ ∀ B ∈ forbiddenFamilies n r, ¬ B ⊆ A := by
  have h0 : (0 : Fin n → ℝ) ∈ convexHull ℝ (realPoint '' (points A : Set _)) :=
    subset_convexHull ℝ _ ⟨0, zero_mem_points A, realPoint_zero⟩
  have hneg := points_neg_closed hA
  have hray := intrinsicInterior_iff_ray (convex_convexHull ℝ _) h0
    (fun _ => hull_neg_closed hneg)
  constructor
  · intro h B hB hBA
    obtain ⟨_, _, z, _, hz, a, ha, haz⟩ := mem_forbidden.mp hB
    apply hz
    apply (mem_admissible.mp h).2.2.2
    exact (hray (realPoint z)).mpr ⟨a, ha, convexHull_mono (𝕜 := ℝ)
      (Set.image_mono (Finset.coe_subset.mpr (points_mono hBA))) haz⟩
  · intro h
    have hball := points_subset_ball hr hA
    refine mem_admissible.mpr ⟨hball, zero_mem_points A, hneg, fun z hz => ?_⟩
    by_contra hne
    have hzball := (mem_ball_iff hr z).mpr (hull_le_sq hr hball (intrinsicInterior_subset hz))
    obtain ⟨a, ha, haz⟩ := (hray (realPoint z)).mp hz
    obtain ⟨T, hT, hcard, hThull⟩ := exists_small_hull haz
    have hTA : pairs T ⊆ A := by
      simpa only [pairs_points hA] using pairs_mono hT
    exact h (pairs T) (mem_forbidden.mpr ⟨hTA.trans hA,
      (Finset.card_image_le.trans (Finset.card_le_card (Finset.erase_subset _ _))).trans hcard,
      z, hzball, hne, a, ha, convexHull_mono (𝕜 := ℝ) (Set.image_mono
        (Finset.coe_subset.mpr (subset_points_pairs T))) hThull⟩) hTA


section Permutations

open scoped Classical

private def permuteCoords {R : Type*} (σ : Equiv.Perm (Fin n)) (x : Fin n → R) : Fin n → R :=
  fun i => x (σ.symm i)

@[simp] private theorem permuteCoords_one {R : Type*} (x : Fin n → R) :
    permuteCoords 1 x = x := rfl

private theorem permuteCoords_mul {R : Type*} (σ τ : Equiv.Perm (Fin n)) (x : Fin n → R) :
    permuteCoords (σ * τ) x = permuteCoords σ (permuteCoords τ x) := rfl

private theorem permuteCoords_injective {R : Type*} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (permuteCoords (R := R) σ) := by
  intro x y h
  funext i
  simpa [permuteCoords] using congrFun h (σ i)

private theorem permutePoints_image (σ : Equiv.Perm (Fin n)) (S : Finset (LatticePoint n)) :
    permutePoints σ S = S.image (permuteCoords σ) := rfl

@[simp] private theorem permutePoints_one (S : Finset (LatticePoint n)) :
    permutePoints 1 S = S := by
  rw [permutePoints_image]
  change S.image (fun x => x) = S
  simp

private theorem permutePoints_mul (σ τ : Equiv.Perm (Fin n)) (S : Finset (LatticePoint n)) :
    permutePoints (σ * τ) S = permutePoints σ (permutePoints τ S) := by
  simp only [permutePoints_image, Finset.image_image]
  rfl

private theorem permutePoints_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (permutePoints σ) := by
  intro S T h
  have h' := congrArg (permutePoints σ.symm) h
  have hinv : σ.symm * σ = 1 := inv_mul_cancel σ
  simpa only [← permutePoints_mul, hinv, permutePoints_one] using h'

private theorem permuteCoords_mem_ball (hr : 0 ≤ r) (σ : Equiv.Perm (Fin n)) (x : LatticePoint n) :
    permuteCoords σ x ∈ latticeBall n r ↔ x ∈ latticeBall n r := by
  rw [mem_ball_iff hr, mem_ball_iff hr]
  change (∑ i, realPoint x (σ.symm i) ^ 2) ≤ r ^ 2 ↔ _
  rw [σ.symm.sum_comp (fun i => realPoint x i ^ 2)]

private theorem permutePoints_pair (σ : Equiv.Perm (Fin n)) (x : LatticePoint n) :
    permutePoints σ (pair x) = pair (permuteCoords σ x) := by
  simp only [permutePoints_image, pair, Finset.image_insert, Finset.image_singleton]
  rfl

private theorem permutePoints_mem_pairs (hr : 0 ≤ r) (σ : Equiv.Perm (Fin n))
    {P : OppositePair n} (hP : P ∈ oppositePairs n r) :
    permutePoints σ P ∈ oppositePairs n r := by
  obtain ⟨x, hx, hne, rfl⟩ := mem_pairs.mp hP
  rw [permutePoints_pair]
  exact mem_pairs.mpr ⟨_, (permuteCoords_mem_ball hr σ x).mpr hx,
    fun h => hne (permuteCoords_injective σ h), rfl⟩

private theorem points_image (σ : Equiv.Perm (Fin n)) (A : Finset (OppositePair n)) :
    points (A.image (permutePoints σ)) = permutePoints σ (points A) := by
  simp only [points, Finset.image_biUnion, id, permutePoints_image, Finset.image_insert,
    Finset.biUnion_image]
  rfl

private theorem permutePoints_mem_admissible (hr : 0 ≤ r) (σ : Equiv.Perm (Fin n))
    {S : Finset (LatticePoint n)} (hS : S ∈ admissible n r) :
    permutePoints σ S ∈ admissible n r := by
  obtain ⟨hball, h0, hneg, hinterior⟩ := mem_admissible.mp hS
  apply mem_admissible.mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (permutePoints_image σ S ▸ hy)
    exact (permuteCoords_mem_ball hr σ x).mpr (hball hx)
  · rw [permutePoints_image]
    exact Finset.mem_image.mpr ⟨0, h0, rfl⟩
  · intro y hy
    rw [permutePoints_image] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨-x, hneg x hx, rfl⟩
  · intro z hz
    let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ σ.symm
    have himage : realPoint '' (permutePoints σ S : Set (LatticePoint n)) =
        e '' (realPoint '' (S : Set (LatticePoint n))) := by
      rw [permutePoints_image, Finset.coe_image, Set.image_image, Set.image_image]
      rfl
    have hri : intrinsicInterior ℝ (convexHull ℝ (realPoint '' (permutePoints σ S : Set _))) =
        e '' intrinsicInterior ℝ (convexHull ℝ (realPoint '' (S : Set _))) := by
      rw [himage]
      change intrinsicInterior ℝ
        (convexHull ℝ (e.toLinearMap '' (realPoint '' (S : Set _)))) = _
      rw [← e.toLinearMap.image_convexHull]
      exact e.toAffineEquiv.intrinsicInterior_image _
    rw [hri] at hz
    obtain ⟨p, hp, he⟩ := hz
    have hep : p = realPoint (permuteCoords σ.symm z) := by
      apply e.injective
      rw [he]
      change realPoint z = permuteCoords σ (permuteCoords σ.symm (realPoint z))
      have hinv : σ * σ.symm = 1 := mul_inv_cancel σ
      rw [← permuteCoords_mul, hinv, permuteCoords_one]
    have hz0 := hinterior _ (hep ▸ hp)
    exact permuteCoords_injective σ.symm hz0

private noncomputable def fixedSets (n : ℕ) (r : ℝ) (σ : Equiv.Perm (Fin n)) :
    Finset (Finset (LatticePoint n)) :=
  (admissible n r).filter fun S => permutePoints σ S = S

private noncomputable def fixedFamilies (n : ℕ) (r : ℝ) (σ : Equiv.Perm (Fin n)) :
    Finset (Finset (OppositePair n)) :=
  (oppositePairs n r).powerset.filter fun A => A.image (permutePoints σ) = A

private theorem mem_fixedFamilies {σ : Equiv.Perm (Fin n)} {A : Finset (OppositePair n)} :
    A ∈ fixedFamilies n r σ ↔ A ⊆ oppositePairs n r ∧ A.image (permutePoints σ) = A := by
  simp only [fixedFamilies, Finset.mem_filter, Finset.mem_powerset]

private theorem card_fixedSets (hr : 0 ≤ r) (σ : Equiv.Perm (Fin n)) :
    (fixedSets n r σ).card =
      ((fixedFamilies n r σ).filter fun A => ∀ B ∈ forbiddenFamilies n r, ¬ B ⊆ A).card := by
  classical
  apply Finset.card_nbij' pairs points
  · intro S hS
    obtain ⟨hS, hfix⟩ := Finset.mem_filter.mp hS
    obtain ⟨hball, h0, hneg, _⟩ := mem_admissible.mp hS
    have hA : pairs S ⊆ oppositePairs n r := pairs_mono hball
    have hA' : (pairs S).image (permutePoints σ) ⊆ oppositePairs n r := by
      intro P hP
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
      exact permutePoints_mem_pairs hr σ (hA hQ)
    have hEq : points ((pairs S).image (permutePoints σ)) = points (pairs S) := by
      rw [points_image, points_pairs h0 hneg, hfix]
    have hEq' := congrArg pairs hEq
    rw [pairs_points hA', pairs_points hA] at hEq'
    exact Finset.mem_filter.mpr ⟨mem_fixedFamilies.mpr ⟨hA, hEq'⟩,
      (admissible_points_iff hr hA).mp (by rwa [points_pairs h0 hneg])⟩
  · intro A hA
    obtain ⟨hA, hgood⟩ := Finset.mem_filter.mp hA
    obtain ⟨hball, hfix⟩ := mem_fixedFamilies.mp hA
    exact Finset.mem_filter.mpr ⟨(admissible_points_iff hr hball).mpr hgood,
      by rw [← points_image, hfix]⟩
  · intro S hS
    obtain ⟨_, h0, hneg, _⟩ := mem_admissible.mp (Finset.mem_filter.mp hS).1
    exact points_pairs h0 hneg
  · intro A hA
    exact pairs_points (mem_fixedFamilies.mp (Finset.mem_filter.mp hA).1).1

end Permutations

section Cycles

open scoped Classical

private noncomputable def pairCycle (σ : Equiv.Perm (Fin n)) (P : OppositePair n) :
    Finset (OppositePair n) :=
  (Finset.range (orderOf σ)).image fun j => permutePoints (σ ^ j) P

private theorem mem_pairCycle {σ : Equiv.Perm (Fin n)} {P Q : OppositePair n} :
    Q ∈ pairCycle σ P ↔ ∃ j : ℕ, permutePoints (σ ^ j) P = Q := by
  simp only [pairCycle, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, _, h⟩
    exact ⟨j, h⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j % orderOf σ, Nat.mod_lt _ (isOfFinOrder_of_finite σ).orderOf_pos, by
      rw [pow_mod_orderOf]⟩

private theorem mem_own_pairCycle (σ : Equiv.Perm (Fin n)) (P : OppositePair n) :
    P ∈ pairCycle σ P :=
  mem_pairCycle.mpr ⟨0, by rw [pow_zero, permutePoints_one]⟩

private theorem pairCycle_subset_of_mem {σ : Equiv.Perm (Fin n)} {P Q : OppositePair n}
    (hQ : Q ∈ pairCycle σ P) : pairCycle σ Q ⊆ pairCycle σ P := by
  obtain ⟨j, rfl⟩ := mem_pairCycle.mp hQ
  intro R hR
  obtain ⟨k, rfl⟩ := mem_pairCycle.mp hR
  exact mem_pairCycle.mpr ⟨k + j, by rw [pow_add, permutePoints_mul]⟩

private theorem pairCycle_eq_of_mem {σ : Equiv.Perm (Fin n)} {P Q : OppositePair n}
    (hQ : Q ∈ pairCycle σ P) : pairCycle σ Q = pairCycle σ P := by
  refine Finset.Subset.antisymm (pairCycle_subset_of_mem hQ) ?_
  apply pairCycle_subset_of_mem
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hQ
  exact mem_pairCycle.mpr ⟨orderOf σ - j, by
    rw [← permutePoints_mul, ← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hj).le,
      pow_orderOf_eq_one, permutePoints_one]⟩

private theorem cycles_spec (hr : 0 ≤ r) {σ : Equiv.Perm (Fin n)} {C : Finset (OppositePair n)}
    (hC : C ∈ cyclesOfPairs r σ) :
    C.Nonempty ∧ C ⊆ oppositePairs n r ∧ ∀ P ∈ C, pairCycle σ P = C := by
  change C ∈ (oppositePairs n r).image (pairCycle σ) at hC
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hC
  refine ⟨⟨P, mem_own_pairCycle σ P⟩, ?_, fun Q hQ => pairCycle_eq_of_mem hQ⟩
  intro Q hQ
  obtain ⟨j, rfl⟩ := mem_pairCycle.mp hQ
  exact permutePoints_mem_pairs hr (σ ^ j) hP

private theorem union_cycleImage {σ : Equiv.Perm (Fin n)} {A : Finset (OppositePair n)}
    (hA : A.image (permutePoints σ) = A) :
    (A.image (pairCycle σ)).biUnion id = A := by
  have hpow (P : OppositePair n) (hP : P ∈ A) (j : ℕ) : permutePoints (σ ^ j) P ∈ A := by
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [pow_succ', permutePoints_mul, ← hA]
      exact Finset.mem_image_of_mem _ ih
  ext Q
  constructor
  · intro hQ
    obtain ⟨C, hC, hQC⟩ := Finset.mem_biUnion.mp hQ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨j, rfl⟩ := mem_pairCycle.mp hQC
    exact hpow P hP j
  · intro hQ
    exact Finset.mem_biUnion.mpr ⟨pairCycle σ Q, Finset.mem_image_of_mem _ hQ,
      mem_own_pairCycle σ Q⟩

private theorem cycleImage_union (hr : 0 ≤ r) {σ : Equiv.Perm (Fin n)}
    {D : Finset (Finset (OppositePair n))} (hD : D ⊆ cyclesOfPairs r σ) :
    (D.biUnion id).image (pairCycle σ) = D := by
  ext C
  constructor
  · intro hC
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨C, hC, hPC⟩ := Finset.mem_biUnion.mp hP
    rw [(cycles_spec hr (hD hC)).2.2 P hPC]
    exact hC
  · intro hC
    obtain ⟨hCne, _, he⟩ := cycles_spec hr (hD hC)
    obtain ⟨P, hP⟩ := hCne
    exact Finset.mem_image.mpr ⟨P, Finset.mem_biUnion.mpr ⟨C, hC, hP⟩, he P hP⟩

private theorem union_mem_fixedFamilies (hr : 0 ≤ r) {σ : Equiv.Perm (Fin n)}
    {D : Finset (Finset (OppositePair n))} (hD : D ⊆ cyclesOfPairs r σ) :
    D.biUnion id ∈ fixedFamilies n r σ := by
  apply mem_fixedFamilies.mpr
  refine ⟨Finset.biUnion_subset.mpr (fun C hC => (cycles_spec hr (hD hC)).2.1), ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro Q hQ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨C, hC, hPC⟩ := Finset.mem_biUnion.mp hP
    refine Finset.mem_biUnion.mpr ⟨C, hC, ?_⟩
    change permutePoints σ P ∈ C
    rw [← (cycles_spec hr (hD hC)).2.2 P hPC]
    exact mem_pairCycle.mpr ⟨1, by rw [pow_one]⟩
  · rw [Finset.card_image_of_injective _ (permutePoints_injective σ)]

private theorem cycleImage_subset_iff (hr : 0 ≤ r) {σ : Equiv.Perm (Fin n)}
    {D : Finset (Finset (OppositePair n))} (hD : D ⊆ cyclesOfPairs r σ)
    (U : Finset (OppositePair n)) :
    U.image (pairCycle σ) ⊆ D ↔ U ⊆ D.biUnion id := by
  constructor
  · intro h P hP
    exact Finset.mem_biUnion.mpr ⟨pairCycle σ P, h (Finset.mem_image_of_mem _ hP),
      mem_own_pairCycle σ P⟩
  · intro h
    have h' := Finset.image_mono (pairCycle σ) h
    rwa [cycleImage_union hr hD] at h'

private theorem card_filter_supersets {α : Type*} [DecidableEq α] {s t : Finset α}
    (ht : t ⊆ s) :
    (s.powerset.filter fun X => t ⊆ X).card = 2 ^ (s \ t).card := by
  rw [← Finset.card_powerset]
  apply Finset.card_nbij' (fun X => X \ t) (fun Y => Y ∪ t)
  · intro X hX
    obtain ⟨hX, _⟩ := Finset.mem_filter.mp hX
    exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff_left t (Finset.mem_powerset.mp hX))
  · intro Y hY
    have hY' := Finset.mem_powerset.mp hY
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset (hY'.trans Finset.sdiff_subset) ht), Finset.subset_union_right⟩
  · intro X hX
    exact Finset.sdiff_union_of_subset (Finset.mem_filter.mp hX).2
  · intro Y hY
    have hY' := Finset.mem_powerset.mp hY
    change (Y ∪ t) \ t = Y
    rw [Finset.union_sdiff_right]
    exact Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.mpr
      fun _ hy ht => (Finset.mem_sdiff.mp (hY' hy)).2 ht)

private theorem card_fixedFamilies_containing (hr : 0 ≤ r) (σ : Equiv.Perm (Fin n))
    {U : Finset (OppositePair n)} (hU : U ⊆ oppositePairs n r) :
    ((fixedFamilies n r σ).filter fun A => U ⊆ A).card =
      2 ^ ((cyclesOfPairs r σ).filter fun C => Disjoint C U).card := by
  classical
  let D := cyclesOfPairs r σ
  let R := U.image (pairCycle σ)
  have hR : R ⊆ D := Finset.image_mono (pairCycle σ) hU
  have hc : ((fixedFamilies n r σ).filter fun A => U ⊆ A).card =
      (D.powerset.filter fun E => R ⊆ E).card := by
    apply Finset.card_nbij' (fun A => A.image (pairCycle σ)) (fun E => E.biUnion id)
    · intro A hA
      obtain ⟨hA, hUA⟩ := Finset.mem_filter.mp hA
      have hsub := (mem_fixedFamilies.mp hA).1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.image_mono (pairCycle σ) hsub), Finset.image_mono (pairCycle σ) hUA⟩
    · intro E hE
      obtain ⟨hE, hRE⟩ := Finset.mem_filter.mp hE
      have hsub := Finset.mem_powerset.mp hE
      exact Finset.mem_filter.mpr
        ⟨union_mem_fixedFamilies hr hsub, (cycleImage_subset_iff hr hsub U).mp hRE⟩
    · intro A hA
      exact union_cycleImage (mem_fixedFamilies.mp (Finset.mem_filter.mp hA).1).2
    · intro E hE
      exact cycleImage_union hr (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1)
  rw [hc, card_filter_supersets hR]
  congr 2
  ext C
  simp only [Finset.mem_sdiff, Finset.mem_filter]
  by_cases hC : C ∈ D
  · have hCR : C ∈ R ↔ ∃ P ∈ U, P ∈ C := by
      constructor
      · intro h
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp h
        exact ⟨P, hP, mem_own_pairCycle σ P⟩
      · rintro ⟨P, hP, hPC⟩
        exact Finset.mem_image.mpr ⟨P, hP, (cycles_spec hr hC).2.2 P hPC⟩
    change (C ∈ D ∧ C ∉ R) ↔ C ∈ D ∧ Disjoint C U
    rw [hCR, Finset.disjoint_left]
    exact ⟨fun ⟨hD, h⟩ => ⟨hD, fun {P} hPC hPU => h ⟨P, hPU, hPC⟩⟩,
      fun ⟨hD, h⟩ => ⟨hD, fun ⟨_, hPU, hPC⟩ => h hPC hPU⟩⟩
  · change (C ∈ D ∧ C ∉ R) ↔ C ∈ D ∧ Disjoint C U
    simp [hC]

end Cycles

section InclusionExclusion

open scoped Classical

/- The alternating powerset sum adapts Alewawa's disjointness lemma in
Erdos835.erdos_835.variants.johnson.R1.H2.lean. -/
private theorem card_filter_avoiding {α β : Type*} (s : Finset α) (B : Finset β)
    (p : α → β → Prop) [∀ x b, Decidable (p x b)] :
    ((s.filter fun x => ∀ b ∈ B, ¬ p x b).card : ℤ) =
      ∑ F ∈ B.powerset, (-1 : ℤ) ^ F.card * ((s.filter fun x => ∀ b ∈ F, p x b).card : ℤ) := by
  simp_rw [← Finset.sum_boole, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  let J := B.filter (p x)
  have hfilter : (B.powerset.filter fun F => ∀ b ∈ F, p x b) = J.powerset := by
    ext F
    simp only [J, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨hs, hp⟩ b hb => Finset.mem_filter.mpr ⟨hs hb, hp b hb⟩,
      fun hf => ⟨fun b hb => (Finset.mem_filter.mp (hf hb)).1,
        fun b hb => (Finset.mem_filter.mp (hf hb)).2⟩⟩
  have hnone : J = ∅ ↔ ∀ b ∈ B, ¬ p x b := Finset.filter_eq_empty_iff
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, hfilter, Finset.sum_powerset_neg_one_pow_card]
  simp only [hnone]

private theorem fixedSets_formula (hr : 0 ≤ r) (σ : Equiv.Perm (Fin n)) :
    ((fixedSets n r σ).card : ℤ) = fixedCountFormula r σ := by
  rw [card_fixedSets hr, card_filter_avoiding (fixedFamilies n r σ) (forbiddenFamilies n r)
    (fun A B => B ⊆ A)]
  unfold fixedCountFormula
  apply Finset.sum_congr rfl
  intro F hF
  have hU : F.biUnion id ⊆ oppositePairs n r :=
    Finset.biUnion_subset.mpr fun B hB => (mem_forbidden.mp (Finset.mem_powerset.mp hF hB)).1
  have hfilter : ((fixedFamilies n r σ).filter fun A => ∀ B ∈ F, B ⊆ A) =
      (fixedFamilies n r σ).filter fun A => F.biUnion id ⊆ A := by
    ext A
    simp only [Finset.mem_filter, Finset.biUnion_subset, id]
  rw [hfilter, card_fixedFamilies_containing hr σ hU]
  norm_cast

end InclusionExclusion

section Orbits

open scoped Classical

private noncomputable abbrev admissibleAction (hr : 0 ≤ r) :
    MulAction (Equiv.Perm (Fin n)) ↥(admissible n r) where
  smul σ S := ⟨permutePoints σ S, permutePoints_mem_admissible hr σ S.property⟩
  one_smul S := by
    apply Subtype.ext
    change permutePoints 1 S.val = S.val
    exact permutePoints_one _
  mul_smul σ τ S := by
    apply Subtype.ext
    change permutePoints (σ * τ) S.val = permutePoints σ (permutePoints τ S.val)
    exact permutePoints_mul _ _ _

private noncomputable def orbitFinset (S : Finset (LatticePoint n)) :
    Finset (Finset (LatticePoint n)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).image fun σ => permutePoints σ S

private theorem mem_orbitFinset {S T : Finset (LatticePoint n)} :
    T ∈ orbitFinset S ↔ ∃ σ, permutePoints σ S = T := by
  simp only [orbitFinset, Finset.mem_image, Finset.mem_univ, true_and]

private theorem orbitFinset_eq_iff {S T : Finset (LatticePoint n)} :
    orbitFinset S = orbitFinset T ↔ ∃ σ, permutePoints σ T = S := by
  constructor
  · intro h
    apply mem_orbitFinset.mp
    rw [← h]
    exact mem_orbitFinset.mpr ⟨1, permutePoints_one S⟩
  · rintro ⟨σ, rfl⟩
    ext U
    simp only [mem_orbitFinset]
    constructor
    · rintro ⟨τ, hτ⟩
      exact ⟨τ * σ, (permutePoints_mul τ σ T).trans hτ⟩
    · rintro ⟨τ, hτ⟩
      refine ⟨τ * σ⁻¹, ?_⟩
      rw [← permutePoints_mul, mul_assoc, inv_mul_cancel, mul_one, hτ]

private theorem count_fixedSets_eq (hr : 0 ≤ r) :
    n.factorial * orbitCount n r =
      ∑ σ : Equiv.Perm (Fin n), (fixedSets n r σ).card := by
  classical
  let G := Equiv.Perm (Fin n)
  let X := ↥(admissible n r)
  let : MulAction G X := admissibleAction hr
  let Ω := Quotient (MulAction.orbitRel G X)
  let O := (admissible n r).image orbitFinset
  let : Fintype Ω := Fintype.ofFinite Ω
  let (σ : G) : Fintype ↥(MulAction.fixedBy X σ) := Fintype.ofFinite _
  have hsmul (σ : G) (S : X) :
      ((σ • S : X) : Finset (LatticePoint n)) = permutePoints σ S := rfl
  have heq (σ : G) (S T : X) : σ • S = T ↔ permutePoints σ (S : Finset _) = T := by
    exact ⟨fun h => (hsmul σ S).symm.trans (congrArg Subtype.val h),
      fun h => Subtype.ext ((hsmul σ S).trans h)⟩
  have horbit (S T : X) : orbitFinset (S : Finset (LatticePoint n)) = orbitFinset T ↔
      (MulAction.orbitRel G X) S T := by
    rw [orbitFinset_eq_iff, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨σ, hσ⟩
      exact ⟨σ, (heq σ T S).mpr hσ⟩
    · rintro ⟨σ, hσ⟩
      exact ⟨σ, (heq σ T S).mp hσ⟩
  let f : Ω → ↥O := Quotient.lift
    (fun S : X => ⟨orbitFinset S, Finset.mem_image_of_mem _ S.property⟩)
    (fun S T h => Subtype.ext ((horbit S T).mpr h))
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      obtain ⟨S, rfl⟩ := Quotient.exists_rep a
      obtain ⟨T, rfl⟩ := Quotient.exists_rep b
      exact Quotient.sound ((horbit S T).mp (congrArg Subtype.val h))
    · intro C
      obtain ⟨S, hS, hC⟩ := Finset.mem_image.mp C.property
      exact ⟨Quotient.mk _ (⟨S, hS⟩ : X), Subtype.ext hC⟩
  have hOrbits : Fintype.card Ω = orbitCount n r := by
    rw [Fintype.card_congr (Equiv.ofBijective f hf), Fintype.card_coe]
    rfl
  have hFixed (σ : G) : Fintype.card ↥(MulAction.fixedBy X σ) = (fixedSets n r σ).card := by
    let e : ↥(MulAction.fixedBy X σ) ≃ ↥(fixedSets n r σ) :=
      { toFun := fun S => ⟨S.val.val, Finset.mem_filter.mpr
          ⟨S.val.property, (heq σ S.val S.val).mp (MulAction.mem_fixedBy.mp S.property)⟩⟩
        invFun := fun S => ⟨⟨S.val, (Finset.mem_filter.mp S.property).1⟩,
          MulAction.mem_fixedBy.mpr ((heq σ _ _).mpr (Finset.mem_filter.mp S.property).2)⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
    rw [Fintype.card_congr e, Fintype.card_coe]
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  change (∑ σ : G, Fintype.card ↥(MulAction.fixedBy X σ)) = Fintype.card Ω * Fintype.card G at h
  simp_rw [hFixed, hOrbits] at h
  have hG : Fintype.card G = n.factorial := by simp [G, Fintype.card_perm]
  rw [hG, mul_comm] at h
  exact h.symm

end Orbits

end OMA.CountingSymmetricSubsets

open OMA.CountingSymmetricSubsets OMA.S_mo_303751 in
theorem OMA.solution : type_of% @OMA.S_mo_303751.main := by
  intro n _ r hr
  constructor
  · simpa [fixedSets, permutePoints_one] using
      fixedSets_formula hr.le (1 : Equiv.Perm (Fin n))
  · calc
      _ = ∑ σ : Equiv.Perm (Fin n), ((fixedSets n r σ).card : ℤ) := by
        exact_mod_cast count_fixedSets_eq (n := n) hr.le
      _ = _ := Finset.sum_congr rfl fun σ _ => fixedSets_formula hr.le σ
