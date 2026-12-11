import OMAStatements.S_mo_130823

namespace OMA.S_mo_130823_sol

open OMA.S_mo_130823

private lemma latticePoint_add {r : ℕ} (z₁ z₂ : Lattice r) :
    latticePoint (z₁ + z₂) = latticePoint z₁ + latticePoint z₂ := by
  ext i
  simp [latticePoint]

private lemma latticePoint_neg {r : ℕ} (z : Lattice r) :
    latticePoint (-z) = -latticePoint z := by
  ext i
  simp [latticePoint]

private lemma latticePoint_zero {r : ℕ} :
    latticePoint (0 : Lattice r) = 0 := by
  ext i
  simp [latticePoint]

private lemma height_nonneg {r : ℕ} {B : Form r} (hB : PositiveSymmetric B) (x : Space r) :
    0 ≤ height B x := by
  by_cases hx : x = 0
  · subst hx
    simp [height]
  · exact (hB.2 x hx).le

private lemma height_add {r : ℕ} {B : Form r} (hB : PositiveSymmetric B) (x y : Space r) :
    height B (x + y) = height B x + 2 * B x y + height B y := by
  simp only [height, map_add, LinearMap.add_apply]
  rw [hB.1 y x]
  ring

private lemma height_neg {r : ℕ} (B : Form r) (x : Space r) :
    height B (-x) = height B x := by
  simp [height]

private lemma height_smul {r : ℕ} (B : Form r) (c : ℝ) (x : Space r) :
    height B (c • x) = c ^ 2 * height B x := by
  simp only [height, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

private lemma space_eq_sum_unitVector {r : ℕ} (x : Space r) :
    x = ∑ i : Fin r, x i • unitVector i := by
  ext j
  simp [unitVector, Finset.sum_apply, Pi.single_apply]

private lemma height_eq_sum {r : ℕ} (B : Form r) (x : Space r) :
    height B x = ∑ i : Fin r, ∑ j : Fin r, x i * x j * B (unitVector i) (unitVector j) := by
  calc
    height B x = (∑ i : Fin r, x i • B (unitVector i)) x := by
      simp only [← map_smul, ← map_sum]
      exact congrArg (fun y => B y x) (space_eq_sum_unitVector x)
    _ = _ := by
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := congrArg (B (unitVector i)) (space_eq_sum_unitVector x)
      simp only [map_sum, map_smul, smul_eq_mul] at hi
      simp only [LinearMap.smul_apply, smul_eq_mul, hi, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

private lemma continuous_height {r : ℕ} (B : Form r) : Continuous (height B) := by
  have h : height B = fun x : Space r =>
      ∑ i : Fin r, ∑ j : Fin r, x i * x j * B (unitVector i) (unitVector j) := by
    funext x
    exact height_eq_sum B x
  rw [h]
  fun_prop

private lemma exists_coercivity_and_radius {r : ℕ} {B : Form r} (hB : PositiveSymmetric B) :
    ∃ (m : ℝ) (R : ℕ),
      0 < m ∧
      (∀ (i : Fin r) (x : Space r), m * (x i) ^ 2 ≤ height B x) ∧
      1 ≤ R ∧
      (∑ i : Fin r, height B (unitVector i)) ≤ m * R := by
  by_cases hr : r = 0
  · subst hr
    refine ⟨1, 1, one_pos, fun i => i.elim0, le_rfl, by simp⟩
  · have hpos : 0 < r := Nat.pos_of_ne_zero hr
    let i0 : Fin r := ⟨0, hpos⟩
    have hmem : unitVector i0 ∈ Metric.sphere (0 : Space r) 1 := by
      simp [unitVector, Pi.norm_single]
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      (isCompact_sphere (0 : Space r) 1).exists_isMinOn ⟨unitVector i0, hmem⟩
        (continuous_height B).continuousOn
    have hx₀_norm : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx₀_mem
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      simp [h0] at hx₀_norm
    set m : ℝ := height B x₀
    have hm : 0 < m := hB.2 x₀ hx₀_ne
    have hcoerc : ∀ (i : Fin r) (x : Space r), m * (x i) ^ 2 ≤ height B x := by
      intro i x
      by_cases hx : x = 0
      · subst hx
        simp [height]
      · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        set y : Space r := ‖x‖⁻¹ • x
        have hy_mem : y ∈ Metric.sphere (0 : Space r) 1 := by
          simp [y, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
        have hmy : m ≤ height B y := hx₀_min hy_mem
        have hmy' : m * ‖x‖ ^ 2 ≤ height B x := by
          rw [height_smul] at hmy
          have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnorm_pos
          calc
            m * ‖x‖ ^ 2 ≤ ((‖x‖⁻¹) ^ 2 * height B x) * ‖x‖ ^ 2 := by gcongr
            _ = height B x := by field_simp [hnorm_pos.ne']
        have hxi : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
          have hle : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
          exact sq_le_sq.mpr (by simpa [abs_of_nonneg hnorm_pos.le] using hle)
        calc
          m * (x i) ^ 2 ≤ m * ‖x‖ ^ 2 := by gcongr
          _ ≤ height B x := hmy'
    obtain ⟨R, hR⟩ := exists_nat_ge (max 1 ((∑ i : Fin r, height B (unitVector i)) / m))
    have hR1 : 1 ≤ R := by
      have : (1 : ℝ) ≤ R := (le_max_left _ _).trans hR
      exact_mod_cast this
    have hRsum : ∑ i : Fin r, height B (unitVector i) ≤ m * R := by
      have hle : (∑ i : Fin r, height B (unitVector i)) / m ≤ R := (le_max_right _ _).trans hR
      exact (div_le_iff₀' hm).mp hle
    exact ⟨m, R, hm, hcoerc, hR1, hRsum⟩

private lemma zero_mem_latticeBox {r R : ℕ} : (0 : Lattice r) ∈ latticeBox r R := by
  simp [latticeBox, Fintype.mem_piFinset]

private lemma single_mem_latticeBox {r R : ℕ} (hR : 1 ≤ R) (i : Fin r) :
    Pi.single i (1 : ℤ) ∈ latticeBox r R := by
  simp only [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc]
  intro j
  rw [Pi.single_apply]
  split_ifs <;> omega

private lemma neg_single_mem_latticeBox {r R : ℕ} (hR : 1 ≤ R) (i : Fin r) :
    -(Pi.single i (1 : ℤ)) ∈ latticeBox r R := by
  simp only [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply]
  intro j
  rw [Pi.single_apply]
  split_ifs <;> omega

private lemma latticePoint_single {r : ℕ} (i : Fin r) :
    latticePoint (Pi.single i (1 : ℤ)) = unitVector i := by
  ext j
  simp [latticePoint, unitVector, Pi.single_apply]

private lemma box_bound_of_le {r R : ℕ} {B : Form r} {m : ℝ}
    (hm : 0 < m)
    (hcoerc : ∀ (i : Fin r) (x : Space r), m * (x i) ^ 2 ≤ height B x)
    (hR : 1 ≤ R) (hsum : (∑ i : Fin r, height B (unitVector i)) ≤ m * R)
    {a : Space r →ₗ[ℝ] ℝ}
    (ha : ∀ z ∈ latticeBox r R, a (latticePoint z) ≤ height B (latticePoint z)) :
    (∀ z : Lattice r, a (latticePoint z) ≤ height B (latticePoint z)) ∧
    (∀ z : Lattice r, z ∉ latticeBox r R → a (latticePoint z) < height B (latticePoint z)) := by
  have hunit : ∀ i : Fin r, |a (unitVector i)| ≤ height B (unitVector i) := by
    intro i
    have h1 : a (unitVector i) ≤ height B (unitVector i) := by
      simpa [latticePoint_single] using ha _ (single_mem_latticeBox hR i)
    have h2 : -a (unitVector i) ≤ height B (unitVector i) := by
      have := ha _ (neg_single_mem_latticeBox hR i)
      rwa [latticePoint_neg, latticePoint_single, map_neg, height_neg] at this
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hstrict : ∀ z : Lattice r, z ∉ latticeBox r R →
      a (latticePoint z) < height B (latticePoint z) := by
    intro z hz
    simp only [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc, not_forall, not_and,
      not_le] at hz
    obtain ⟨j, hj⟩ := hz
    have hjR : (R : ℤ) + 1 ≤ |z j| := by
      by_cases hneg : z j < -(R : ℤ)
      · rw [abs_of_neg (by omega)]; omega
      · have hpos := hj (not_lt.mp hneg)
        rw [abs_of_nonneg (by omega)]; omega
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_max_image Finset.univ (fun i : Fin r => |(z i : ℝ)|) ⟨j, Finset.mem_univ j⟩
    set M : ℝ := |(z i₀ : ℝ)|
    have hjR_real : (R : ℝ) + 1 ≤ |(z j : ℝ)| := by
      have : ((R : ℤ) + 1 : ℝ) ≤ (|z j| : ℝ) := by exact_mod_cast hjR
      simpa using this
    have hMR : (R : ℝ) < M := by
      have h1 : |(z j : ℝ)| ≤ M := hi₀ j (Finset.mem_univ j)
      linarith
    have hMpos : 0 < M := by
      have : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
      linarith
    have hax : a (latticePoint z) ≤ M * ∑ i : Fin r, height B (unitVector i) := by
      have hlz : latticePoint z = ∑ i : Fin r, (z i : ℝ) • unitVector i := by
        simpa [latticePoint] using space_eq_sum_unitVector (latticePoint z)
      rw [hlz, map_sum]
      calc
        ∑ i : Fin r, a ((z i : ℝ) • unitVector i)
            = ∑ i : Fin r, (z i : ℝ) * a (unitVector i) := by
              simp [map_smul, smul_eq_mul]
        _ ≤ ∑ i : Fin r, |(z i : ℝ)| * |a (unitVector i)| := by
              refine Finset.sum_le_sum fun i _ => ?_
              simpa [abs_mul] using le_abs_self ((z i : ℝ) * a (unitVector i))
        _ ≤ ∑ i : Fin r, M * height B (unitVector i) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hiM : |(z i : ℝ)| ≤ M := hi₀ i (Finset.mem_univ i)
              exact mul_le_mul hiM (hunit i) (abs_nonneg _) hMpos.le
        _ = M * ∑ i : Fin r, height B (unitVector i) := by rw [← Finset.mul_sum]
    have hMsq : M ^ 2 = (latticePoint z i₀) ^ 2 := by
      simp [M, latticePoint, sq_abs]
    calc
      a (latticePoint z) ≤ M * ∑ i : Fin r, height B (unitVector i) := hax
      _ ≤ M * (m * R) := by gcongr
      _ < M * (m * M) := by gcongr
      _ = m * M ^ 2 := by ring
      _ = m * (latticePoint z i₀) ^ 2 := by rw [hMsq]
      _ ≤ height B (latticePoint z) := hcoerc i₀ (latticePoint z)
  refine ⟨fun z => ?_, hstrict⟩
  by_cases hz : z ∈ latticeBox r R
  · exact ha z hz
  · exact (hstrict z hz).le

private lemma liftedHull_le_of_lattice_le {r : ℕ} {B : Form r}
    {a : Space r →ₗ[ℝ] ℝ} {b : ℝ}
    (ha : ∀ z : Lattice r, a (latticePoint z) + b ≤ height B (latticePoint z)) :
    ∀ p ∈ liftedHull B, a p.1 + b ≤ p.2 := by
  have hconv : Convex ℝ {p : Space r × ℝ | a p.1 + b ≤ p.2} := by
    intro p hp q hq u v hu hv huv
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      map_add, map_smul, smul_eq_mul] at hp hq ⊢
    have hb : u * b + v * b = b := by rw [← add_mul, huv, one_mul]
    linarith only [mul_le_mul_of_nonneg_left hp hu, mul_le_mul_of_nonneg_left hq hv, hb]
  refine convexHull_min ?_ hconv
  rintro p ⟨z, rfl⟩
  exact ha z

private lemma liftedHull_face_eq_convexHull {r : ℕ} {B : Form r}
    {a : Space r →ₗ[ℝ] ℝ} {b : ℝ}
    (ha : ∀ z : Lattice r, a (latticePoint z) + b ≤ height B (latticePoint z)) :
    Prod.fst '' {p ∈ liftedHull B | a p.1 + b = p.2} =
      convexHull ℝ (latticePoint '' {z : Lattice r | a (latticePoint z) + b = height B (latticePoint z)}) := by
  classical
  let S : Set (Lattice r) := {z : Lattice r | a (latticePoint z) + b = height B (latticePoint z)}
  apply Set.Subset.antisymm
  · rintro x ⟨p, ⟨hp_hull, hp_eq⟩, rfl⟩
    obtain ⟨ι, _, w, q, hw₀, hw₁, hq_mem, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hp_hull
    choose z hz using hq_mem
    have hp_val : ∀ k, q k = (latticePoint (z k), height B (latticePoint (z k))) := fun k => (hz k).symm
    have hsum_zero : ∑ k, w k * (height B (latticePoint (z k)) - (a (latticePoint (z k)) + b)) = 0 := by
      have h1 : (∑ k, w k • q k).2 - (a (∑ k, w k • q k).1 + b) = 0 := by
        linarith [hp_eq]
      simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
        map_sum, map_smul, hp_val] at h1
      calc
        ∑ k, w k * (height B (latticePoint (z k)) - (a (latticePoint (z k)) + b))
            = (∑ k, w k * height B (latticePoint (z k))) -
              (∑ k, w k * a (latticePoint (z k)) + ∑ k, w k * b) := by
              simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = (∑ k, w k * height B (latticePoint (z k))) -
              (∑ k, w k * a (latticePoint (z k)) + b) := by
              rw [← Finset.sum_mul, hw₁, one_mul]
        _ = 0 := h1
    have hterm_nonneg : ∀ k ∈ Finset.univ,
        0 ≤ w k * (height B (latticePoint (z k)) - (a (latticePoint (z k)) + b)) := by
      intro k _
      exact mul_nonneg (hw₀ k) (sub_nonneg.mpr (ha (z k)))
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
    let t : Finset ι := Finset.univ.filter (fun k => w k ≠ 0)
    have hwt : ∑ k ∈ t, w k = 1 := by
      rw [← hw₁]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro k _ hk
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
      exact hk
    have hmem_S : ∀ k ∈ t, latticePoint (z k) ∈ latticePoint '' S := by
      intro k hk
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hzk := hterm_zero k (Finset.mem_univ k)
      rcases mul_eq_zero.mp hzk with hw0 | hdiff
      · exact (hk hw0).elim
      · refine ⟨z k, ?_, rfl⟩
        exact (sub_eq_zero.mp hdiff).symm
    have hcenter : (∑ k, w k • q k).1 = t.centerMass w (fun k => latticePoint (z k)) := by
      rw [Finset.centerMass, hwt, inv_one, one_smul]
      simp only [Prod.fst_sum, Prod.smul_fst, hp_val]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro k _ hk
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
      simp [hk]
    rw [hcenter]
    exact t.centerMass_mem_convexHull (fun k _ => hw₀ k) (by rw [hwt]; exact zero_lt_one) hmem_S
  · have hgraph : Convex ℝ {p : Space r × ℝ | a p.1 + b = p.2} := by
      intro p hp q hq u v _ _ huv
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        map_add, map_smul, smul_eq_mul] at hp hq ⊢
      linear_combination u * hp + v * hq - b * huv
    have hconv_face : Convex ℝ {p ∈ liftedHull B | a p.1 + b = p.2} :=
      (convex_convexHull ℝ _).inter hgraph
    have hconv_img : Convex ℝ (Prod.fst '' {p ∈ liftedHull B | a p.1 + b = p.2}) :=
      hconv_face.linear_image (LinearMap.fst ℝ (Space r) ℝ)
    refine convexHull_min ?_ hconv_img
    rintro x ⟨z, hz, rfl⟩
    refine ⟨(latticePoint z, height B (latticePoint z)), ⟨?_, hz⟩, rfl⟩
    exact subset_convexHull ℝ _ ⟨z, rfl⟩

private lemma boxCells_eq_anchored_lowerCells {r R : ℕ} {B : Form r} {m : ℝ}
    (hB : PositiveSymmetric B) (hm : 0 < m)
    (hcoerc : ∀ (i : Fin r) (x : Space r), m * (x i) ^ 2 ≤ height B x)
    (hR : 1 ≤ R) (hsum : (∑ i : Fin r, height B (unitVector i)) ≤ m * R) :
    boxCells B R = anchored (lowerCells B) := by
  have contacts (a : Space r →ₗ[ℝ] ℝ)
      (ha : ∀ z ∈ latticeBox r R, a (latticePoint z) ≤ height B (latticePoint z)) :
      Prod.fst '' {p ∈ liftedHull B | a p.1 + 0 = p.2} =
        convexHull ℝ (latticePoint '' {z : Lattice r |
          z ∈ latticeBox r R ∧ a (latticePoint z) = height B (latticePoint z)}) := by
    obtain ⟨hall, hstrict⟩ := box_bound_of_le hm hcoerc hR hsum ha
    rw [liftedHull_face_eq_convexHull (by simpa using hall)]
    have hs :
        {z : Lattice r | a (latticePoint z) + 0 = height B (latticePoint z)} =
          {z : Lattice r | z ∈ latticeBox r R ∧ a (latticePoint z) = height B (latticePoint z)} := by
      ext z
      simp only [Set.mem_ofPred_eq, add_zero]
      exact ⟨fun hz => ⟨by
        by_contra hn
        exact (hstrict z hn).ne hz, hz⟩, And.right⟩
    rw [hs]
  ext P
  constructor
  · rintro ⟨a, ha_box, rfl⟩
    obtain ⟨ha_all, _⟩ := box_bound_of_le hm hcoerc hR hsum ha_box
    have h0_mem : (0 : Space r) ∈ convexHull ℝ (latticePoint ''
        {z | z ∈ latticeBox r R ∧ a (latticePoint z) = height B (latticePoint z)}) := by
      refine subset_convexHull ℝ _ ⟨0, ⟨zero_mem_latticeBox, ?_⟩, latticePoint_zero⟩
      simp [latticePoint_zero, height]
    exact ⟨⟨⟨0, h0_mem⟩, a, 0, liftedHull_le_of_lattice_le (by simpa using ha_all),
      (contacts a ha_box).symm⟩, h0_mem⟩
  · rintro ⟨⟨_, a, b, hle, rfl⟩, h0⟩
    obtain ⟨p, ⟨hp_hull, hp_eq⟩, hp_fst⟩ := h0
    have hb_le : b ≤ 0 := by
      have h00 : ((0 : Space r), (0 : ℝ)) ∈ liftedHull B := by
        refine subset_convexHull ℝ _ ⟨0, ?_⟩
        simp [latticePoint_zero, height]
      simpa using hle _ h00
    have hb_ge : 0 ≤ b := by
      have h0p : 0 ≤ p.2 := by
        simpa using liftedHull_le_of_lattice_le (a := 0) (b := 0)
          (fun z => by simpa using height_nonneg hB (latticePoint z)) p hp_hull
      rw [← hp_eq, hp_fst, map_zero, zero_add] at h0p
      exact h0p
    have hb0 : b = 0 := le_antisymm hb_le hb_ge
    subst b
    have ha_box : ∀ z ∈ latticeBox r R, a (latticePoint z) ≤ height B (latticePoint z) := by
      intro z _
      have hz : (latticePoint z, height B (latticePoint z)) ∈ liftedHull B :=
        subset_convexHull ℝ _ ⟨z, rfl⟩
      simpa using hle _ hz
    exact ⟨a, ha_box, contacts a ha_box⟩

private lemma lowerCells_translate {r : ℕ} {B : Form r} (hB : PositiveSymmetric B)
    (z₀ : Lattice r) {P : Set (Space r)} (hP : P ∈ lowerCells B) :
    (fun x => x + latticePoint z₀) '' P ∈ lowerCells B := by
  obtain ⟨hPne, a, b, hle, rfl⟩ := hP
  have ha_all : ∀ z : Lattice r, a (latticePoint z) + b ≤ height B (latticePoint z) := by
    intro z
    exact hle _ (subset_convexHull ℝ _ ⟨z, rfl⟩)
  let a' : Space r →ₗ[ℝ] ℝ := a + (2 : ℝ) • B (latticePoint z₀)
  let b' : ℝ := b - a (latticePoint z₀) - height B (latticePoint z₀)
  have hshift : ∀ z : Lattice r,
      height B (latticePoint (z + z₀)) - (a' (latticePoint (z + z₀)) + b') =
        height B (latticePoint z) - (a (latticePoint z) + b) := by
    intro z
    rw [latticePoint_add, height_add hB]
    simp only [a', b', LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_add]
    rw [hB.1 (latticePoint z₀) (latticePoint z)]
    unfold height
    ring
  have ha'_all : ∀ z : Lattice r, a' (latticePoint z) + b' ≤ height B (latticePoint z) := by
    intro z
    have h1 := ha_all (z - z₀)
    have h2 := hshift (z - z₀)
    rw [sub_add_cancel] at h2
    linarith
  have hne' : ((fun x => x + latticePoint z₀) ''
      Prod.fst '' {p ∈ liftedHull B | a p.1 + b = p.2}).Nonempty := by
    obtain ⟨x, hx⟩ := hPne
    exact ⟨x + latticePoint z₀, x, hx, rfl⟩
  refine ⟨hne', a', b', liftedHull_le_of_lattice_le ha'_all, ?_⟩
  rw [liftedHull_face_eq_convexHull ha_all, liftedHull_face_eq_convexHull ha'_all]
  let f : Space r →ᵃ[ℝ] Space r := (AffineEquiv.constVAdd ℝ (Space r) (latticePoint z₀)).toAffineMap
  have hf : ∀ x : Space r, f x = x + latticePoint z₀ := by
    intro x
    simp [f, vadd_eq_add, add_comm]
  have himg : (fun x => x + latticePoint z₀) ''
      convexHull ℝ (latticePoint '' {z : Lattice r | a (latticePoint z) + b = height B (latticePoint z)}) =
      convexHull ℝ ((fun x => x + latticePoint z₀) ''
        (latticePoint '' {z : Lattice r | a (latticePoint z) + b = height B (latticePoint z)})) := by
    have := f.image_convexHull
      (latticePoint '' {z : Lattice r | a (latticePoint z) + b = height B (latticePoint z)})
    simpa only [hf] using this
  rw [himg]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨z + z₀, ?_, latticePoint_add z z₀⟩
    have h2 := hshift z
    have hz' : height B (latticePoint z) - (a (latticePoint z) + b) = 0 := sub_eq_zero.mpr hz.symm
    change a' (latticePoint (z + z₀)) + b' = height B (latticePoint (z + z₀))
    linarith only [h2, hz']
  · rintro ⟨z, hz, rfl⟩
    refine ⟨latticePoint (z - z₀), ⟨z - z₀, ?_, rfl⟩, ?_⟩
    · have h2 := hshift (z - z₀)
      rw [sub_add_cancel] at h2
      have hz' : height B (latticePoint z) - (a' (latticePoint z) + b') = 0 := sub_eq_zero.mpr hz.symm
      change a (latticePoint (z - z₀)) + b = height B (latticePoint (z - z₀))
      linarith only [h2, hz']
    · change latticePoint (z - z₀) + latticePoint z₀ = latticePoint z
      rw [← latticePoint_add, sub_add_cancel]

private lemma lowerCells_contains_latticePoint {r : ℕ} {B : Form r}
    {P : Set (Space r)} (hP : P ∈ lowerCells B) :
    ∃ z : Lattice r, latticePoint z ∈ P := by
  obtain ⟨hPne, a, b, hle, rfl⟩ := hP
  have ha_all : ∀ z : Lattice r, a (latticePoint z) + b ≤ height B (latticePoint z) :=
    fun z => hle _ (subset_convexHull ℝ _ ⟨z, rfl⟩)
  rw [liftedHull_face_eq_convexHull ha_all] at hPne ⊢
  by_contra hno
  have hS_empty : (latticePoint '' {z : Lattice r | a (latticePoint z) + b = height B (latticePoint z)}) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨z, hz, rfl⟩
    exact hno ⟨z, subset_convexHull ℝ _ ⟨z, hz, rfl⟩⟩
  rw [hS_empty, convexHull_empty] at hPne
  exact Set.not_nonempty_empty hPne

private lemma translate_back {r : ℕ} (z : Lattice r) (P : Set (Space r)) :
    (fun x => x + latticePoint z) '' ((fun x => x + latticePoint (-z)) '' P) = P := by
  rw [Set.image_image]
  simp [latticePoint_neg, add_assoc]

end OMA.S_mo_130823_sol

open OMA.S_mo_130823 OMA.S_mo_130823_sol in
theorem OMA.solution : type_of% @OMA.S_mo_130823.main := by
  intro r paving hint htrans
  constructor
  · rintro ⟨B, hB, hpav⟩
    obtain ⟨m, R, hm, hcoerc, hR1, hRsum⟩ := exists_coercivity_and_radius hB
    refine ⟨B, m, R, hB, hm, hcoerc, hR1, hRsum, ?_⟩
    rw [boxCells_eq_anchored_lowerCells hB hm hcoerc hR1 hRsum]
    ext P
    change (P ∈ paving ∧ 0 ∈ P) ↔ (P ∈ lowerCells B ∧ 0 ∈ P)
    constructor
    · rintro ⟨hPpav, h0⟩
      have hPne : P ≠ ∅ := by
        rintro rfl
        exact h0
      have hPlow : P ∈ lowerCells B := by
        rw [← hpav]
        exact ⟨hPpav, fun h => hPne (Set.mem_singleton_iff.mp h)⟩
      exact ⟨hPlow, h0⟩
    · rintro ⟨hPlow, h0⟩
      rw [← hpav] at hPlow
      exact ⟨hPlow.1, h0⟩
  · rintro ⟨B, m, R, hB, hm, hcoerc, hR1, hRsum, hbox⟩
    refine ⟨B, hB, ?_⟩
    have hanc : anchored paving = anchored (lowerCells B) :=
      hbox.trans (boxCells_eq_anchored_lowerCells hB hm hcoerc hR1 hRsum)
    have hmem (P : Set (Space r)) (z : Lattice r) (hz : latticePoint z ∈ P) :
        P ∈ paving ↔ P ∈ lowerCells B := by
      let Q := (fun x => x + latticePoint (-z)) '' P
      have h0Q : (0 : Space r) ∈ Q := by
        refine ⟨latticePoint z, hz, ?_⟩
        change latticePoint z + latticePoint (-z) = 0
        simp [latticePoint_neg]
      have hp : Q ∈ paving ↔ P ∈ paving := htrans (-z) P
      have hl : Q ∈ lowerCells B ↔ P ∈ lowerCells B := by
        refine ⟨fun h => ?_, lowerCells_translate hB (-z)⟩
        have h' := lowerCells_translate hB z h
        change (fun x => x + latticePoint z) '' ((fun x => x + latticePoint (-z)) '' P) ∈
          lowerCells B at h'
        rwa [translate_back] at h'
      have hq : Q ∈ paving ↔ Q ∈ lowerCells B := by
        constructor
        · intro h
          have ha : Q ∈ anchored paving := ⟨h, h0Q⟩
          rw [hanc] at ha
          exact ha.1
        · intro h
          have ha : Q ∈ anchored (lowerCells B) := ⟨h, h0Q⟩
          rw [← hanc] at ha
          exact ha.1
      exact hp.symm.trans (hq.trans hl)
    ext P
    constructor
    · rintro ⟨hPpav, hPne⟩
      obtain ⟨V, hV⟩ := hint P hPpav
      have hVne : V.Nonempty := by
        by_contra hVe
        rw [Finset.not_nonempty_iff_eq_empty] at hVe
        simp [hVe] at hV
        exact hPne (Set.mem_singleton_iff.mpr hV)
      obtain ⟨z, hz⟩ := hVne
      have hzP : latticePoint z ∈ P := by
        rw [hV]
        exact subset_convexHull ℝ _ ⟨z, hz, rfl⟩
      exact (hmem P z hzP).mp hPpav
    · intro hPlow
      obtain ⟨z, hz⟩ := lowerCells_contains_latticePoint hPlow
      refine ⟨(hmem P z hz).mpr hPlow, ?_⟩
      intro h
      rw [Set.mem_singleton_iff.mp h] at hz
      exact hz
