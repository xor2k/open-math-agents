import OMAStatements.S_mo_380310

open Set Filter
open scoped Topology

namespace OMA.S_mo_380310

private theorem kernel_bound {X : Type*} [MetricSpace X] (o x w : X) :
    |kernel o x w| ≤ dist w o :=
  abs_dist_sub_le w o x

private theorem compact_tail_closure {X : Type*} [MetricSpace X] (o : X) (n : ℕ) :
    IsCompact (closure (tails o n)) := by
  let bounds : Set (X → ℝ) := {h | ∀ w, h w ∈ Icc (-dist w o) (dist w o)}
  have hc : IsCompact bounds := isCompact_pi_infinite fun _ => isCompact_Icc
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  rintro _ ⟨x, _, rfl⟩
  exact fun w => abs_le.mp (kernel_bound o x w)

private theorem closed_boundary {X : Type*} [MetricSpace X] (o : X) :
    IsClosed (Horoboundary o) :=
  isClosed_iInter fun _ => isClosed_closure

private theorem compact_boundary {X : Type*} [MetricSpace X] (o : X) :
    IsCompact (Horoboundary o) :=
  (compact_tail_closure o 0).of_isClosed_subset (closed_boundary o) (iInter_subset _ 0)

private def restrictAlong {X G : Type*} (orbit : G → X) (h : X → ℝ) (g : G) : ℝ :=
  h (orbit g)

private theorem continuous_restrictAlong {X G : Type*} (orbit : G → X) :
    Continuous (restrictAlong orbit) :=
  continuous_pi fun g => continuous_apply (orbit g)

-- Each closed tail has a compact fiber over the given orbit horofunction.
private theorem lift_boundary {X G : Type*} [MetricSpace X] [MetricSpace G] [One G]
    (orbit : G → X) (hi : Isometry orbit) (k : Horoboundary (1 : G)) :
    ∃ h : Horoboundary (orbit 1), restrictAlong orbit h.val = k.val := by
  let fiber := (restrictAlong orbit) ⁻¹' {k.val}
  have hfiber : IsClosed fiber := isClosed_singleton.preimage (continuous_restrictAlong orbit)
  let C := fun n => closure (tails (orbit 1) n) ∩ fiber
  have hCclosed (n : ℕ) : IsClosed (C n) := isClosed_closure.inter hfiber
  have hCcompact (n : ℕ) : IsCompact (C n) :=
    (compact_tail_closure (orbit 1) n).of_isClosed_subset (hCclosed n) inter_subset_left
  have hCnonempty (n : ℕ) : (C n).Nonempty := by
    have hclosed : IsClosed (restrictAlong orbit '' closure (tails (orbit 1) n)) :=
      ((compact_tail_closure (orbit 1) n).image (continuous_restrictAlong orbit)).isClosed
    have hsub : tails (1 : G) n ⊆ restrictAlong orbit '' closure (tails (orbit 1) n) := by
      rintro _ ⟨g, hg, rfl⟩
      refine ⟨kernel (orbit 1) (orbit g), subset_closure ⟨orbit g, ?_, rfl⟩, ?_⟩
      · change (n : ℝ) ≤ dist (orbit 1) (orbit g)
        rwa [hi.dist_eq]
      · funext j
        simp [restrictAlong, kernel, hi.dist_eq]
    obtain ⟨h, hh, heq⟩ := closure_minimal hsub hclosed (mem_iInter.mp k.property n)
    exact ⟨h, hh, heq⟩
  have hCmono (n : ℕ) : C (n + 1) ⊆ C n := by
    apply inter_subset_inter_left _ (closure_mono (image_mono ?_))
    intro x hx
    exact show (n : ℝ) ≤ dist (orbit 1) x from
      le_trans (by exact_mod_cast Nat.le_succ n) hx
  obtain ⟨h, hh⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    hCmono hCnonempty (hCcompact 0) hCclosed
  exact ⟨⟨h, mem_iInter.mpr fun n => (mem_iInter.mp hh n).1⟩, (mem_iInter.mp hh 0).2⟩

private theorem ray_dist_base {X : Type*} [MetricSpace X] {o : X} {r : ℝ → X}
    (hr : UnitRay o r) {t : ℝ} (ht : 0 ≤ t) : dist o (r t) = t := by
  rw [← hr.1, hr.2 0 t le_rfl ht, zero_sub, abs_neg, abs_of_nonneg ht]

-- Factor the squared-distance increments to compare normalized distance functions.
private theorem close_kernel_bound {X : Type*} [MetricSpace X] {o : X}
    (data : CAT0RayData X o) {R : ℝ} (hR : 0 ≤ R) {x y : X} (hxy : dist x y ≤ R)
    (w : X) :
    dist o x * |kernel o y w - kernel o x w| ≤ 4 * dist w o * R := by
  let b := kernel o y w
  let d := dist w o
  let A := dist w x + dist o x
  let B := dist w y + dist o y
  let Q := dist w y ^ 2 - dist o y ^ 2 - (dist w x ^ 2 - dist o x ^ 2)
  have ho : |dist o x - dist o y| ≤ R := by
    simpa only [dist_comm o] using (abs_dist_sub_le x y o).trans hxy
  have hw : |dist w x - dist w y| ≤ R := by
    simpa only [dist_comm w] using (abs_dist_sub_le x y w).trans hxy
  have hAB : |A - B| ≤ 2 * R := by
    calc
      _ = |(dist w x - dist w y) + (dist o x - dist o y)| := by
        congr 1
        dsimp [A, B]
        ring
      _ ≤ |dist w x - dist w y| + |dist o x - dist o y| := abs_add_le ..
      _ ≤ 2 * R := by linarith only [hw, ho]
  have hq : |Q| ≤ 2 * d * R :=
    (data.quadrilateral w y x).trans
      (mul_le_mul_of_nonneg_left ((dist_comm y x).trans_le hxy) (by positivity))
  have hprod : |(A - B) * b| ≤ 2 * R * d := by
    rw [abs_mul]
    exact mul_le_mul hAB (kernel_bound o y w) (abs_nonneg _) (by positivity)
  calc
    _ ≤ A * |b - kernel o x w| :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left dist_nonneg) (abs_nonneg _)
    _ = |A * (b - kernel o x w)| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ A)]
    _ = |Q + (A - B) * b| := by
      congr 1
      dsimp [A, B, Q, b, kernel]
      ring
    _ ≤ |Q| + |(A - B) * b| := abs_add_le ..
    _ ≤ 2 * d * R + 2 * R * d := add_le_add hq hprod
    _ = 4 * d * R := by ring

private theorem restrict_boundary {X G : Type*} [MetricSpace X] [MetricSpace G] [One G]
    (orbit : G → X) (hi : Isometry orbit) (data : CAT0RayData X (orbit 1))
    {R : ℝ} (hR : 0 ≤ R) (cover : ∀ x : X, ∃ g : G, dist x (orbit g) ≤ R)
    (h : Horoboundary (orbit 1)) : restrictAlong orbit h.val ∈ Horoboundary (1 : G) := by
  obtain ⟨r, hr, hlim⟩ := data.ray_representation h.val h.property
  choose a ha using fun t : ℝ => cover (r t)
  have happrox : Tendsto (fun t => kernel (1 : G) (a t)) atTop
      (𝓝 (restrictAlong orbit h.val)) := by
    apply tendsto_pi_nhds.mpr
    intro g
    let d := dist (orbit g) (orbit 1)
    have herr : Tendsto (fun t : ℝ =>
        kernel (orbit 1) (orbit (a t)) (orbit g) - (dist (orbit g) (r t) - t)) atTop (𝓝 0) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simp only [Real.dist_eq, sub_zero]
      have hzero : Tendsto (fun t : ℝ => 4 * d * R / t) atTop (𝓝 0) :=
        tendsto_id.const_div_atTop _
      refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hzero
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht' : 0 < t := zero_lt_one.trans_le ht
      have hb := close_kernel_bound data hR (ha t) (orbit g)
      rw [ray_dist_base hr ht'.le] at hb
      exact (le_div_iff₀ ht').mpr (by
        simpa only [kernel, ray_dist_base hr ht'.le, mul_comm t] using hb)
    have ht := herr.add (hlim (orbit g))
    simpa only [restrictAlong, sub_add_cancel, zero_add, kernel, hi.dist_eq] using ht
  refine mem_iInter.mpr fun n => mem_closure_of_tendsto happrox ?_
  filter_upwards [eventually_ge_atTop ((n : ℝ) + R)] with t ht
  have ht0 : 0 ≤ t := (add_nonneg (Nat.cast_nonneg n) hR).trans ht
  have htriangle := dist_triangle (orbit 1) (orbit (a t)) (r t)
  rw [ray_dist_base hr ht0, hi.dist_eq, dist_comm (orbit (a t))] at htriangle
  exact ⟨a t, show (n : ℝ) ≤ dist 1 (a t) by linarith [ha t], rfl⟩

private theorem ray_limit_lipschitz {X : Type*} [MetricSpace X] {r : ℝ → X} {h : X → ℝ}
    (hlim : ∀ w, Tendsto (fun t : ℝ => dist w (r t) - t) atTop (𝓝 (h w))) (x y : X) :
    |h x - h y| ≤ dist x y := by
  refine le_of_tendsto (((hlim x).sub (hlim y)).abs) (Eventually.of_forall fun t => ?_)
  have heq : dist x (r t) - t - (dist y (r t) - t) = dist x (r t) - dist y (r t) := by ring
  simpa only [heq] using abs_dist_sub_le x y (r t)

private theorem ray_limit_eval {X : Type*} [MetricSpace X] {o : X} {r : ℝ → X} {h : X → ℝ}
    (hr : UnitRay o r)
    (hlim : ∀ w, Tendsto (fun t : ℝ => dist w (r t) - t) atTop (𝓝 (h w)))
    {s : ℝ} (hs : 0 ≤ s) : h (r s) = -s := by
  refine tendsto_nhds_unique_of_eventuallyEq (hlim (r s)) tendsto_const_nhds ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [hr.2 s t hs (hs.trans ht), abs_of_nonpos (sub_nonpos.mpr ht)]
  ring

private theorem quadratic_limit {X : Type*} [MetricSpace X] {o : X} {r : ℝ → X} {h : X → ℝ}
    (data : CAT0RayData X o) (hr : UnitRay o r)
    (hlim : ∀ w, Tendsto (fun t : ℝ => dist w (r t) - t) atTop (𝓝 (h w)))
    (w : X) {s : ℝ} (hs : 0 ≤ s) :
    dist w (r s) ^ 2 ≤ dist w o ^ 2 + 2 * s * h w + s ^ 2 := by
  let f := fun t : ℝ => dist w (r t) - t
  have hst : Tendsto (fun t : ℝ => s / t) atTop (𝓝 0) := tendsto_id.const_div_atTop _
  have hlim' : Tendsto (fun t => (1 - s / t) * dist w o ^ 2 + 2 * s * f t +
      (s / t) * (f t) ^ 2 + s ^ 2) atTop (𝓝 (dist w o ^ 2 + 2 * s * h w + s ^ 2)) := by
    have hbase := ((tendsto_const_nhds (x := (1 : ℝ))).sub hst).mul_const (dist w o ^ 2)
    have hlinear := (hlim w).const_mul (2 * s)
    have hquadratic := hst.mul ((hlim w).pow 2)
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using
      ((hbase.add hlinear).add hquadratic).add_const (s ^ 2)
  refine ge_of_tendsto hlim' ?_
  filter_upwards [eventually_ge_atTop (max 1 s)] with t ht
  have hpos : 0 < t := zero_lt_one.trans_le ((le_max_left 1 s).trans ht)
  have hle : s ≤ t := (le_max_right 1 s).trans ht
  calc
    dist w (r s) ^ 2 ≤ (1 - s / t) * dist w o ^ 2 + (s / t) * dist w (r t) ^ 2 -
        (s / t) * (1 - s / t) * t ^ 2 := data.quadratic r hr w s t hs hle hpos
    _ = _ := by
      field_simp [f]
      ring

private theorem boundary_restrict_injective {X G : Type*} [MetricSpace X] [One G]
    (orbit : G → X) (data : CAT0RayData X (orbit 1)) {R : ℝ}
    (cover : ∀ x : X, ∃ g : G, dist x (orbit g) ≤ R)
    {h k : Horoboundary (orbit 1)} (heq : restrictAlong orbit h.val = restrictAlong orbit k.val) :
    h = k := by
  obtain ⟨r, hr, hlim⟩ := data.ray_representation h.val h.property
  obtain ⟨q, hq, klim⟩ := data.ray_representation k.val k.property
  have hsep (t : ℝ) (ht : 0 ≤ t) : dist (r t) (q t) ^ 2 ≤ 4 * t * R := by
    obtain ⟨g, hg⟩ := cover (r t)
    have he : h.val (orbit g) = k.val (orbit g) := congrFun heq g
    have hx := (abs_le.mp (ray_limit_lipschitz hlim (r t) (orbit g))).1
    have hy := (abs_le.mp (ray_limit_lipschitz klim (r t) (orbit g))).2
    have hval : k.val (r t) ≤ -t + 2 * R := by
      rw [ray_limit_eval hr hlim ht] at hx
      linarith only [hx, hy, he, hg]
    have hb := quadratic_limit data hq klim (r t) ht
    rw [dist_comm (r t) (orbit 1), ray_dist_base hr ht] at hb
    nlinarith only [hb, mul_le_mul_of_nonneg_left hval ht]
  -- Radial comparison turns the sublinear separation into equality at each fixed time.
  have hsame (s : ℝ) (hs : 0 ≤ s) : r s = q s := by
    have hz : Tendsto (fun t : ℝ => 4 * s ^ 2 * R / t) atTop (𝓝 0) :=
      tendsto_id.const_div_atTop _
    have hzero : dist (r s) (q s) ^ 2 ≤ 0 := by
      refine ge_of_tendsto hz ?_
      filter_upwards [eventually_ge_atTop (max 1 s)] with t ht
      have hpos : 0 < t := zero_lt_one.trans_le ((le_max_left 1 s).trans ht)
      have hle : s ≤ t := (le_max_right 1 s).trans ht
      calc
        dist (r s) (q s) ^ 2 ≤ ((s / t) * dist (r t) (q t)) ^ 2 :=
          (sq_le_sq₀ dist_nonneg (by positivity)).2 (data.radial r q hr hq s t hs hle hpos)
        _ = (s / t) ^ 2 * dist (r t) (q t) ^ 2 := mul_pow ..
        _ ≤ (s / t) ^ 2 * (4 * t * R) := mul_le_mul_of_nonneg_left (hsep t hpos.le) (sq_nonneg _)
        _ = 4 * s ^ 2 * R / t := by field_simp
    exact dist_eq_zero.mp (le_antisymm (by nlinarith [dist_nonneg (x := r s) (y := q s)]) dist_nonneg)
  apply Subtype.ext
  funext w
  refine tendsto_nhds_unique_of_eventuallyEq (hlim w) (klim w) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [hsame t ht]

end OMA.S_mo_380310

open OMA.S_mo_380310

theorem OMA.solution : type_of% @OMA.S_mo_380310.main := by
  intro X G _ _ _ _ orbit hi data hdense
  obtain ⟨R, hR, cover⟩ := hdense
  let F : Horoboundary (orbit 1) → Horoboundary (1 : G) :=
    fun h => ⟨restrictAlong orbit h.val, restrict_boundary orbit hi data hR cover h⟩
  have hF : Continuous F :=
    ((continuous_restrictAlong orbit).comp continuous_subtype_val).subtype_mk _
  have hbij : Function.Bijective F := by
    constructor
    · intro h k heq
      exact boundary_restrict_injective orbit data cover (congrArg Subtype.val heq)
    · intro k
      obtain ⟨h, hh⟩ := lift_boundary orbit hi k
      exact ⟨h, Subtype.ext hh⟩
  let _ : CompactSpace (Horoboundary (orbit 1)) := isCompact_iff_compactSpace.mp (compact_boundary _)
  let E := (Equiv.ofBijective F hbij).toHomeomorphOfContinuousClosed hF hF.isClosedMap
  exact ⟨E, fun h g => rfl, fun h g => rfl⟩
