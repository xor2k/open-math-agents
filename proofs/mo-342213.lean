import OMAStatements.S_mo_342213
import Mathlib

/-!
The Heisenberg group with dyadic solenoid center has a compatible left-invariant metric.
Along a path, the displacement in the solenoid lifts uniquely to a real displacement.
A uniform product with a compact factor would preserve this displacement up to a bounded
error on the center. The commutator of two horizontal segments of length `r` then yields
a displacement of order `r^2`, although uniform continuity bounds it by a linear function of `r`.
-/

namespace OMA.Mo342213

open Set Function Topology Filter
open scoped unitInterval

noncomputable section

private abbrev Circle := AddCircle (1 : ℝ)
private abbrev circle (t : ℝ) : Circle := t

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MetricSpace (ℕ → Circle) := PiCountable.metricSpace

private def spiral : ℝ →+ (ℕ → Circle) where
  toFun t n := circle (t / (2 : ℝ)^n)
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp [add_div]

private theorem continuous_spiral : Continuous spiral :=
  continuous_pi fun _ => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_id.div_const _)

/-- The dyadic solenoid is the closure of the real one-parameter subgroup. -/
private def S : AddSubgroup (ℕ → Circle) :=
  spiral.range.topologicalClosure

private def line : ℝ →+ S :=
  spiral.codRestrict S fun t => subset_closure (show spiral t ∈ spiral.range from ⟨t, rfl⟩)

private theorem continuous_line : Continuous line := continuous_spiral.subtype_mk _

private instance : CompactSpace S := isCompact_iff_compactSpace.mp spiral.range.isClosed_topologicalClosure.isCompact

private instance : ConnectedSpace S := by
  apply isConnected_iff_connectedSpace.mp
  rw [S, AddSubgroup.topologicalClosure_coe]
  exact (isConnected_range continuous_spiral).closure

private theorem coord (n : ℕ) (s : S) : (2^n : ℕ) • s.val n = s.val 0 := by
  have hc : IsClosed {x : ℕ → Circle | (2^n : ℕ) • x n = x 0} :=
    isClosed_eq ((continuous_nsmul (2^n : ℕ)).comp (continuous_apply n)) (continuous_apply 0)
  apply closure_minimal _ hc s.property
  rintro _ ⟨t, rfl⟩
  change (2^n : ℕ) • circle (t / (2 : ℝ)^n) = circle (t / (2 : ℝ)^0)
  rw [← AddCircle.coe_nsmul]
  congr 1
  simp only [nsmul_eq_mul, Nat.cast_pow, pow_zero, div_one]
  field_simp
  push_cast
  ring

private theorem sdist_add (a b c : S) : dist (a + c) (b + c) = dist a b := by
  change dist (a.val + c.val) (b.val + c.val) = dist a.val b.val
  simp only [PiCountable.dist_eq_tsum, Pi.add_apply, dist_add_right]

private def H := ℝ × ℝ × S

private def coords : H ≃ ℝ × ℝ × S := Equiv.refl _

private instance : TopologicalSpace H := inferInstanceAs (TopologicalSpace (ℝ × ℝ × S))
private instance : ConnectedSpace H := inferInstanceAs (ConnectedSpace (ℝ × ℝ × S))
private instance : LocallyCompactSpace H := inferInstanceAs (LocallyCompactSpace (ℝ × ℝ × S))

private def hx (p : H) := (coords p).1
private def hy (p : H) := (coords p).2.1
private def hz (p : H) := (coords p).2.2
private def pt (x y : ℝ) (z : S) : H := (x, y, z)

@[simp] private theorem hx_pt (x y : ℝ) (z : S) : hx (pt x y z) = x := rfl
@[simp] private theorem hy_pt (x y : ℝ) (z : S) : hy (pt x y z) = y := rfl
@[simp] private theorem hz_pt (x y : ℝ) (z : S) : hz (pt x y z) = z := rfl
private theorem H_ext {p q : H} (hx' : hx p = hx q) (hy' : hy p = hy q) (hz' : hz p = hz q) :
    p = q := Prod.ext hx' (Prod.ext hy' hz')

private def cross (p q : H) : ℝ := (hx p * hy q - hy p * hx q) / 2

private def mulH (p q : H) : H :=
  pt (hx p + hx q) (hy p + hy q) (hz p + hz q + line (cross p q))

private def eH : H := pt 0 0 0
private def invH (p : H) : H := pt (-hx p) (-hy p) (-hz p)

private instance : Group H where
  mul := mulH
  one := eH
  inv := invH
  mul_assoc p q r := by
    change mulH (mulH p q) r = mulH p (mulH q r)
    apply H_ext
    · simp [mulH, add_assoc]
    · simp [mulH, add_assoc]
    · simp only [mulH, hz_pt]
      have h : cross p q + cross (mulH p q) r = cross q r + cross p (mulH q r) := by
        simp [cross, mulH]
        ring
      calc
        hz p + hz q + line (cross p q) + hz r + line (cross (mulH p q) r) =
          hz p + hz q + hz r + line (cross p q + cross (mulH p q) r) := by rw [map_add]; abel
        _ = _ := by rw [h, map_add]; abel
  one_mul p := by
    change mulH eH p = p
    apply H_ext <;> simp [mulH, eH, cross]
  mul_one p := by
    change mulH p eH = p
    apply H_ext <;> simp [mulH, eH, cross]
  inv_mul_cancel p := by
    change mulH (invH p) p = eH
    apply H_ext <;> simp [mulH, eH, invH, cross, mul_comm (hy p) (hx p)]

private theorem continuous_hx : Continuous hx := continuous_fst
private theorem continuous_hy : Continuous hy := continuous_fst.comp continuous_snd
private theorem continuous_hz : Continuous hz := continuous_snd.comp continuous_snd

private theorem continuous_pt {T : Type*} [TopologicalSpace T] {x y : T → ℝ} {z : T → S}
    (a : Continuous x) (b : Continuous y) (c : Continuous z) :
    Continuous (fun t => pt (x t) (y t) (z t)) :=
  a.prodMk (b.prodMk c)

private instance : IsTopologicalGroup H where
  continuous_mul := by
    change Continuous (fun p : H × H => mulH p.1 p.2)
    apply continuous_pt
    · exact (continuous_hx.comp continuous_fst).add (continuous_hx.comp continuous_snd)
    · exact (continuous_hy.comp continuous_fst).add (continuous_hy.comp continuous_snd)
    · exact ((continuous_hz.comp continuous_fst).add (continuous_hz.comp continuous_snd)).add
        (continuous_line.comp ((((continuous_hx.comp continuous_fst).mul
          (continuous_hy.comp continuous_snd)).sub ((continuous_hy.comp continuous_fst).mul
          (continuous_hx.comp continuous_snd))).div_const 2))
  continuous_inv := continuous_pt continuous_hx.neg continuous_hy.neg continuous_hz.neg

private theorem line_dist (t : ℝ) : dist (line t) 0 ≤ 2 * |t| := by
  change dist (spiral t) (0 : ℕ → Circle) ≤ _
  rw [PiCountable.dist_eq_tsum]
  have hs : Summable (fun n : ℕ => |t| * (1 / 2 : ℝ)^n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc
    _ ≤ ∑' n : ℕ, |t| * (1 / 2 : ℝ)^n := by
      apply (PiCountable.dist_summable _ _).tsum_le_tsum _ hs
      intro n
      refine (min_le_right _ _).trans ?_
      change dist (circle (t / 2^n)) 0 ≤ _
      rw [dist_zero_right]
      calc
        ‖circle (t / (2 : ℝ)^n)‖ ≤ ‖t / (2 : ℝ)^n‖ :=
          QuotientAddGroup.norm_mk_le_norm
        _ = _ := by
          rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^n),
            one_div, inv_pow, div_eq_mul_inv]
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring_nf

private def hor (p : H) : ℝ := |hx p| + |hy p|

/-- The square root in the central coordinate accounts for the bilinear group law. -/
private def gauge (p : H) : ℝ := max (hor p) (Real.sqrt (dist (hz p) 0))

private theorem gauge_nonneg (p : H) : 0 ≤ gauge p :=
  (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (le_max_left ..)

private theorem vert_le (p : H) : dist (hz p) 0 ≤ gauge p ^ 2 :=
  (Real.sqrt_le_iff.mp (le_max_right (hor p) _)).2

private theorem gauge_mul (p q : H) : gauge (p * q) ≤ gauge p + gauge q := by
  apply max_le
  · change |hx p + hx q| + |hy p + hy q| ≤ _
    have hp : hor p ≤ gauge p := le_max_left ..
    have hq : hor q ≤ gauge q := le_max_left ..
    unfold hor at hp hq
    linarith [abs_add_le (hx p) (hx q), abs_add_le (hy p) (hy q)]
  · apply (Real.sqrt_le_iff).2
    refine ⟨add_nonneg (gauge_nonneg p) (gauge_nonneg q), ?_⟩
    change dist (hz p + hz q + line (cross p q)) 0 ≤ _
    have hAdd (x y : S) : dist (x + y) 0 ≤ dist x 0 + dist y 0 := by
      have := dist_triangle (x + y) y 0
      have he : dist (x + y) y = dist x 0 := by
        simpa only [zero_add] using sdist_add x 0 y
      rwa [he] at this
    have hc : 2 * |cross p q| ≤ gauge p * gauge q := by
      calc
        _ = |hx p * hy q - hy p * hx q| := by rw [cross, abs_div, abs_two]; ring
        _ ≤ |hx p| * |hy q| + |hy p| * |hx q| := by
          simpa only [sub_zero, zero_sub, abs_neg, abs_mul] using abs_sub_le (hx p * hy q) 0 (hy p * hx q)
        _ ≤ hor p * hor q := by
          unfold hor
          nlinarith [abs_nonneg (hx p), abs_nonneg (hy p),
            abs_nonneg (hx q), abs_nonneg (hy q)]
        _ ≤ gauge p * gauge q := by
          exact mul_le_mul (le_max_left ..) (le_max_left ..) (by unfold hor; positivity)
            (gauge_nonneg p)
    have h1 := hAdd (hz p + hz q) (line (cross p q))
    have h2 := hAdd (hz p) (hz q)
    nlinarith [vert_le p, vert_le q, line_dist (cross p q), hc,
      mul_nonneg (gauge_nonneg p) (gauge_nonneg q)]

@[simp] private theorem gauge_one : gauge 1 = 0 := by
  change gauge (pt 0 0 0) = 0
  simp [gauge, hor]

private theorem gauge_inv (p : H) : gauge p⁻¹ = gauge p := by
  change gauge (invH p) = gauge p
  have hn : dist (-hz p) 0 = dist (hz p) 0 := by
    calc
      _ = dist (-hz p + hz p) (0 + hz p) := (sdist_add ..).symm
      _ = _ := by simpa using dist_comm (0 : S) (hz p)
  simp [gauge, hor, invH, hn]

private theorem gauge_eq_zero {p : H} (h : gauge p = 0) : p = 1 := by
  have ha : hor p ≤ 0 := h ▸ le_max_left (hor p) (Real.sqrt (dist (hz p) 0))
  unfold hor at ha
  have hb : dist (hz p) 0 ≤ 0 := by simpa [h] using vert_le p
  apply H_ext
  · change hx p = 0
    exact abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (hy p)]) (abs_nonneg _))
  · change hy p = 0
    exact abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (hx p)]) (abs_nonneg _))
  · exact dist_le_zero.mp hb

private theorem continuous_gauge : Continuous gauge :=
  (continuous_hx.abs.add continuous_hy.abs).max (continuous_hz.dist continuous_const).sqrt

private def hd (p q : H) := gauge (p⁻¹ * q)

private theorem hd_open (s : Set H) :
    IsOpen s ↔ ∀ p ∈ s, ∃ ε > 0, ∀ q, hd p q < ε → q ∈ s := by
  constructor
  · intro hs p hp
    have ht : IsOpen {w : ℝ × ℝ × S | p * coords.symm w ∈ s} :=
      hs.preimage (continuous_const.mul (show Continuous coords.symm from continuous_id))
    have hzero : (0, 0, (0 : S)) ∈ {w : ℝ × ℝ × S | p * coords.symm w ∈ s} := by
      change p * 1 ∈ s
      simpa using hp
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ht _ hzero
    refine ⟨min r 1, lt_min hr zero_lt_one, fun q hq => ?_⟩
    have hhor : hor (p⁻¹ * q) < min r 1 := (le_max_left ..).trans_lt hq
    have hvert := vert_le (p⁻¹ * q)
    have hnon := gauge_nonneg (p⁻¹ * q)
    have hsmall : gauge (p⁻¹ * q) < 1 := hq.trans_le (min_le_right ..)
    have hsq : gauge (p⁻¹ * q) ^ 2 ≤ gauge (p⁻¹ * q) := by
      nlinarith [mul_nonneg hnon (sub_nonneg.mpr hsmall.le)]
    have horR := hhor.trans_le (min_le_left r 1)
    have vertR : dist (hz (p⁻¹ * q)) 0 < r :=
      (hvert.trans hsq).trans_lt (hq.trans_le (min_le_left r 1))
    have hb : coords (p⁻¹ * q) ∈ Metric.ball (0, 0, (0 : S)) r := by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
      change dist (hx (p⁻¹ * q)) 0 < r ∧ dist (hy (p⁻¹ * q)) 0 < r ∧ _
      rw [dist_zero_right, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs]
      unfold hor at horR
      exact ⟨by linarith [abs_nonneg (hy (p⁻¹ * q))],
        by linarith [abs_nonneg (hx (p⁻¹ * q))], vertR⟩
    have := hball hb
    change p * (p⁻¹ * q) ∈ s at this
    simpa using this
  · intro hs
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨r, hr, hball⟩ := hs p hp
    have hc : Continuous (hd p) := continuous_gauge.comp (continuous_const.mul continuous_id)
    apply Filter.mem_of_superset ((isOpen_lt hc continuous_const).mem_nhds _)
      (fun q hq => hball q hq)
    change gauge (p⁻¹ * p) < r
    simpa using hr

private instance : MetricSpace H :=
  MetricSpace.ofDistTopology hd (fun p => by simp [hd])
    (fun p q => by rw [hd, hd, ← gauge_inv (p⁻¹ * q)]; simp)
    (fun p q r => by
      have he : p⁻¹ * q * (q⁻¹ * r) = p⁻¹ * r := by group
      simpa only [hd, he] using gauge_mul (p⁻¹ * q) (q⁻¹ * r))
    hd_open (fun p q h => by
      have he := gauge_eq_zero h
      simpa using (congrArg (p * ·) he).symm)

private theorem H_homogeneous : OMA.S_mo_342213.IsHomogeneousMetric H := by
  intro a b
  refine ⟨Equiv.mulLeft (b * a⁻¹), fun p q => ?_, ?_⟩
  · change gauge (((b * a⁻¹) * p)⁻¹ * ((b * a⁻¹) * q)) = gauge (p⁻¹ * q)
    congr 1
    group
  · change b * a⁻¹ * a = b
    group

private theorem line_injective : Injective line := by
  apply (injective_iff_map_eq_zero line).mpr
  intro t ht
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * |t|) (by norm_num : (1 : ℝ) < 2)
  have he : circle (t / (2 : ℝ)^n) = 0 := congrArg (fun s : S => s.val n) ht
  have ha : |t / (2 : ℝ)^n| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_div, abs_one, abs_of_pos (by positivity : 0 < (2 : ℝ)^n), div_le_iff₀ (by positivity)]
    linarith
  have hz := (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 ha
  change ‖circle (t / (2 : ℝ)^n)‖ = _ at hz
  rw [he, norm_zero] at hz
  exact (div_eq_zero_iff.mp (abs_eq_zero.mp hz.symm)).resolve_right (by positivity)

private def ev (n : ℕ) (s : S) : Circle := s.val n

private theorem continuous_ev (n : ℕ) : Continuous (ev n) :=
  (continuous_apply n).comp continuous_subtype_val

private theorem cover : IsCoveringMap circle :=
  AddCircle.isCoveringMap_coe (1 : ℝ)

private theorem continuous_circle : Continuous circle := cover.continuous

private theorem ev_line (n : ℕ) (r : ℝ) : ev n (line r) = circle (r / (2 : ℝ)^n) := rfl

private theorem ev_line_zero (r : ℝ) : ev 0 (line r) = circle r := by
  rw [ev_line, pow_zero, div_one]

private theorem circle_nsmul (n : ℕ) (r : ℝ) :
    circle ((n : ℝ) * r) = n • circle r := by
  simpa only [nsmul_eq_mul] using (AddCircle.coe_nsmul (1 : ℝ) (n := n) (x := r))

/-- Each path in the solenoid lifts to the real line after subtracting its starting point. -/
private theorem solenoid_lift (γ : C(I, S)) :
    ∃ L : C(I, ℝ), L 0 = 0 ∧ ∀ t, line (L t) = γ t - γ 0 := by
  let f (n : ℕ) : C(I, Circle) :=
    ⟨fun t => ev n (γ t - γ 0), (continuous_ev n).comp (γ.continuous.sub continuous_const)⟩
  have h0 (n : ℕ) : f n 0 = circle 0 := by change ev n (γ 0 - γ 0) = _; simp [ev]
  let L (n : ℕ) := cover.liftPath (f n) 0 (h0 n)
  have L0 (n : ℕ) : L n 0 = 0 := cover.liftPath_zero ..
  have Lf (n : ℕ) (t : I) : circle (L n t) = ev n (γ t - γ 0) :=
    congr_fun (cover.liftPath_lifts (f n) 0 (h0 n)) t
  refine ⟨L 0, L0 0, ?_⟩
  intro t
  apply Subtype.ext
  funext n
  have hL : (fun t => ((2 : ℝ)^n) * L n t) = (L 0 : I → ℝ) := by
    refine cover.eq_of_comp_eq (continuous_const.mul (L n).continuous) (L 0).continuous ?_ 0 ?_
    · funext u
      change circle ((2 : ℝ)^n * L n u) = circle (L 0 u)
      rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow, circle_nsmul, Lf, Lf]
      exact coord n (γ u - γ 0)
    · simp [L0]
  change ev n (line (L 0 t)) = ev n (γ t - γ 0)
  rw [ev_line, ← Lf, ← congr_fun hL t, mul_comm ((2 : ℝ)^n), mul_div_cancel_right₀ _ (by positivity)]

private theorem small_lift {f : I → ℝ} (hf : Continuous f) (h0 : f 0 = 0)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2)
    (hsmall : ∀ t, ‖circle (f t)‖ < r) (t : I) : |f t| < r := by
  by_contra! h
  have him := (isPreconnected_range hf.abs).ordConnected
  have hmem : r ∈ range (fun u => |f u|) := by
    apply him.out (show (0 : ℝ) ∈ range (fun u => |f u|) from ⟨0, by simp [h0]⟩)
      (mem_range_self t)
    exact ⟨hr.le, h⟩
  obtain ⟨u, hu⟩ := hmem
  change |f u| = r at hu
  have he : ‖circle (f u)‖ = |f u| :=
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa [hu] using hr')
  exact (lt_irrefl _ (he.trans hu ▸ hsmall u))

private theorem ev_sub (n : ℕ) (u v : S) : ev n (u - v) = ev n u - ev n v := rfl

private theorem manifold_locallyPathConnected (n : ℕ) {M : Type*} [TopologicalSpace M]
    (hM : OMA.S_mo_342213.IsTopManifold n M) : LocallyPathConnectedSpace M := by
  apply locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr
  intro m W hW hm
  obtain ⟨U, V, hU, hmU, hV, e, he, he'⟩ := hM m
  let E : U ≃ₜ V := ⟨e, he, he'⟩
  let : LocallyPathConnectedSpace V := hV.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace U := E.isOpenEmbedding.locallyPathConnectedSpace
  let q : U := ⟨m, hmU⟩
  have hpre : (Subtype.val ⁻¹' W : Set U) ∈ 𝓝 q :=
    (hW.preimage continuous_subtype_val).mem_nhds hm
  obtain ⟨A, ⟨hA, hqA, hAp⟩, hAW⟩ := (isOpen_isPathConnected_basis q).mem_iff.mp hpre
  have hpath := hAp.image (f := Subtype.val) continuous_subtype_val
  apply Filter.mem_of_superset ((hU.isOpenEmbedding_subtypeVal.isOpenMap _ hA).mem_nhds
    (show m ∈ Subtype.val '' A from ⟨q, hqA, rfl⟩))
  exact hpath.subset_pathComponentIn ⟨q, hqA, rfl⟩ (fun _ ⟨a, ha, heq⟩ => heq ▸ hAW ha)

private theorem path_displacement (γ : C(I, S)) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2)
    (hγ : ∀ t, ‖ev 0 (γ t - γ 0)‖ < r) :
    ∃ b : ℝ, line b = γ 1 - γ 0 ∧ |b| < r := by
  obtain ⟨L, hL0, hL⟩ := solenoid_lift γ
  refine ⟨L 1, hL 1, small_lift L.continuous hL0 hr hr' (fun t => ?_) 1⟩
  rw [← ev_line_zero, hL]
  exact hγ t

/-- The real displacement in the solenoid along a path in the first factor is continuous
in both factors. -/
private theorem product_displacement {M K : Type*} [TopologicalSpace M] [TopologicalSpace K]
    [LocallyPathConnectedSpace M] [PathConnectedSpace M]
    (h : C(M × K, S)) (m₀ : M) :
    ∃ D : C(M × K, ℝ), ∀ p, line (D p) = h p - h (m₀, p.2) := by
  have hex (p : M × K) : ∃ t, line t = h p - h (m₀, p.2) := by
    let γ := PathConnectedSpace.somePath m₀ p.1
    let f : C(I, S) := h.comp ⟨fun t => (γ t, p.2), γ.continuous.prodMk continuous_const⟩
    obtain ⟨L, -, hL⟩ := solenoid_lift f
    exact ⟨L 1, by simpa [f, γ] using hL 1⟩
  choose D hD using hex
  refine ⟨⟨D, ?_⟩, hD⟩
  have hfix (m : M) : Continuous (fun k => D (m, k)) := by
    let γ := PathConnectedSpace.somePath m₀ m
    let f : C(I × K, Circle) := ⟨fun p => ev 0 (h (γ p.1, p.2) - h (m₀, p.2)),
      (continuous_ev 0).comp
        ((h.continuous.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)).sub
          (h.continuous.comp (continuous_const.prodMk continuous_snd)))⟩
    have hf0 : ∀ k, f (0, k) = circle 0 := by
      intro k
      change ev 0 (h (γ 0, k) - h (m₀, k)) = _
      simp [ev]
    let L := cover.liftHomotopy f (ContinuousMap.const K 0) hf0
    suffices he : (fun k => D (m, k)) = fun k => L (1, k) by
      rw [he]
      exact L.continuous.comp (continuous_const.prodMk continuous_id)
    funext k
    let p : C(I, S) := h.comp ⟨fun t => (γ t, k), γ.continuous.prodMk continuous_const⟩
    obtain ⟨R, hR0, hR⟩ := solenoid_lift p
    have he : (R : I → ℝ) = fun t => L (t, k) := by
      refine cover.eq_of_comp_eq R.continuous
        (L.continuous.comp (continuous_id.prodMk continuous_const)) ?_ 0 ?_
      · funext t
        change circle (R t) = circle (L (t, k))
        rw [← ev_line_zero, hR]
        have hl := congr_fun (cover.liftHomotopy_lifts f (ContinuousMap.const K 0) hf0) (t, k)
        change circle (L (t, k)) = f (t, k) at hl
        rw [hl]
        simp [f, p]
      · exact hR0.trans (cover.liftHomotopy_zero f (ContinuousMap.const K 0) hf0 k).symm
    rw [← congr_fun he 1]
    apply line_injective
    rw [hD, hR]
    simp [p]
  rw [continuous_iff_continuousAt]
  rintro ⟨m, k⟩
  apply Metric.continuousAt_iff'.2
  intro ε hε
  let r : ℝ := min (ε / 2) (1 / 4)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hr' : r ≤ 1 / 2 := (min_le_right ..).trans (by norm_num)
  let f : M × K → Circle := fun p => ev 0 (h p - h (m, p.2))
  have hf : Continuous f :=
    (continuous_ev 0).comp (h.continuous.sub
      (h.continuous.comp (continuous_const.prodMk continuous_snd)))
  have hf0 : f (m, k) = 0 := by simp [f, ev]
  have hne : {p | ‖f p‖ < r} ∈ 𝓝 (m, k) :=
    (isOpen_lt hf.norm continuous_const).mem_nhds (by simpa [hf0] using hr)
  obtain ⟨U, hU, V, hV, huv⟩ := mem_nhds_prod_iff.mp hne
  obtain ⟨W, ⟨hW, hmW, hWp⟩, hwU⟩ := (isOpen_isPathConnected_basis m).mem_iff.mp hU
  have hnear : {k' | dist (D (m, k')) (D (m, k)) < ε / 2} ∈ 𝓝 k :=
    (isOpen_lt ((hfix m).dist continuous_const) continuous_const).mem_nhds (by simpa using half_pos hε)
  apply Filter.mem_of_superset (prod_mem_nhds (hW.mem_nhds hmW) (inter_mem hV hnear))
  rintro ⟨m', k'⟩ ⟨hm', hk', hDnear⟩
  have hjoin := hWp.joinedIn m hmW m' hm'
  let γ := hjoin.somePath
  let g : C(I, S) := h.comp ⟨fun t => (γ t, k'), γ.continuous.prodMk continuous_const⟩
  obtain ⟨b, hb, hb'⟩ := path_displacement g hr hr' fun t => by
    have ht := huv (a := (γ t, k')) ⟨hwU (hjoin.somePath_mem t), hk'⟩
    change ‖f (γ t, k')‖ < r at ht
    simpa [f, g] using ht
  have hsub : D (m', k') - D (m, k') = b := by
    apply line_injective
    rw [map_sub, hD, hD, hb]
    have h0 : g 0 = h (m, k') := by simp [g]
    have h1 : g 1 = h (m', k') := by simp [g]
    rw [h0, h1]
    abel
  have hdist : dist (D (m', k')) (D (m, k')) < ε / 2 := by
    rw [Real.dist_eq, hsub]
    exact hb'.trans_le (min_le_left ..)
  change dist (D (m, k')) (D (m, k)) < ε / 2 at hDnear
  exact (dist_triangle _ (D (m, k')) _).trans_lt (by linarith)

private def horX (t : ℝ) : H := pt t 0 0
private def horY (t : ℝ) : H := pt 0 t 0
private def center (z : S) : H := pt 0 0 z

private theorem horX_add (s t : ℝ) : horX (s + t) = horX s * horX t := by
  change _ = mulH _ _
  apply H_ext <;> simp [horX, mulH, cross]

private theorem horY_add (s t : ℝ) : horY (s + t) = horY s * horY t := by
  change _ = mulH _ _
  apply H_ext <;> simp [horY, mulH, cross]

private theorem horX_dist (p : H) (t : ℝ) : dist (p * horX t) p = |t| := by
  rw [dist_comm]
  change gauge (p⁻¹ * (p * horX t)) = _
  rw [inv_mul_cancel_left]
  simp [horX, gauge, hor]

private theorem horY_dist (p : H) (t : ℝ) : dist (p * horY t) p = |t| := by
  rw [dist_comm]
  change gauge (p⁻¹ * (p * horY t)) = _
  rw [inv_mul_cancel_left]
  simp [horY, gauge, hor]

private theorem square (r : ℝ) :
    horX r * horY r * horX (-r) * horY (-r) = center (line (r ^ 2)) := by
  change mulH (mulH (mulH (horX r) (horY r)) (horX (-r))) (horY (-r)) = _
  apply H_ext
  · simp [mulH, horX, horY, center]
  · simp [mulH, horX, horY, center]
  · simp [mulH, horX, horY, center, cross, ← map_add]
    congr 1
    ring

/-- Subdividing a horizontal segment bounds its real displacement by the number of pieces. -/
private theorem horizontal_increment (F : H → S) (hF : Continuous F)
    {δ : ℝ} (hsmall : ∀ p q : H, dist p q < δ → ‖ev 0 (F p - F q)‖ < 1 / 4)
    (u : ℝ → H) (hu : Continuous u) (h0 : u 0 = 1)
    (hadd : ∀ s t, u (s + t) = u s * u t)
    (hdu : ∀ p t, dist (p * u t) p = |t|)
    (a : ℝ) (ha : |a| < δ) (p : H) (n : ℕ) :
    ∃ b : ℝ, line b = F (p * u (n * a)) - F p ∧ |b| ≤ n := by
  induction n with
  | zero =>
    exact ⟨0, by simp [h0], by simp⟩
  | succ n ih =>
    obtain ⟨b, hb, hb'⟩ := ih
    let q := p * u (n * a)
    let γ : C(I, S) := ⟨fun t => F (q * u (t.val * a)),
      hF.comp (continuous_const.mul (hu.comp (continuous_subtype_val.mul continuous_const)))⟩
    have hg0 : γ 0 = F q := by change F (q * u (0 * a)) = _; simp [h0]
    have hg1 : γ 1 = F (q * u a) := by change F (q * u (1 * a)) = _; simp
    obtain ⟨c, hc, hc'⟩ := path_displacement γ (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num) fun t => by
      rw [hg0]
      apply hsmall
      rw [hdu, abs_mul, abs_of_nonneg t.property.1]
      exact (mul_le_of_le_one_left (abs_nonneg a) t.property.2).trans_lt ha
    refine ⟨b + c, ?_, ?_⟩
    · rw [map_add, hb, hc, hg0, hg1, Nat.cast_succ, add_mul, one_mul, hadd, ← mul_assoc]
      change F q - F p + (F (q * u a) - F q) = F (q * u a) - F p
      abel
    · exact (abs_add_le b c).trans (by push_cast; linarith)

private theorem commutator_increment (F : H → S) (hF : Continuous F)
    {δ : ℝ} (hsmall : ∀ p q : H, dist p q < δ → ‖ev 0 (F p - F q)‖ < 1 / 4)
    (a : ℝ) (ha : |a| < δ) (n : ℕ) :
    ∃ b : ℝ, line b = F (center (line ((n * a) ^ 2))) - F 1 ∧ |b| ≤ 4 * n := by
  have BX := horizontal_increment F hF hsmall horX
    (continuous_pt continuous_id continuous_const continuous_const) rfl horX_add horX_dist
  have BY := horizontal_increment F hF hsmall horY
    (continuous_pt continuous_const continuous_id continuous_const) rfl horY_add horY_dist
  let r : ℝ := n * a
  obtain ⟨b₁, hb₁, hn₁⟩ := BX a ha 1 n
  obtain ⟨b₂, hb₂, hn₂⟩ := BY a ha (horX r) n
  obtain ⟨b₃, hb₃, hn₃⟩ := BX (-a) (by rwa [abs_neg]) (horX r * horY r) n
  obtain ⟨b₄, hb₄, hn₄⟩ := BY (-a) (by rwa [abs_neg]) (horX r * horY r * horX (-r)) n
  refine ⟨b₁ + b₂ + b₃ + b₄, ?_, ?_⟩
  · change line _ = F (center (line (r ^ 2))) - F 1
    rw [← square, map_add, map_add, map_add, hb₁, hb₂, hb₃, hb₄, one_mul, mul_neg]
    change F (horX r) - F 1 + (F (horX r * horY r) - F (horX r)) +
      (F (horX r * horY r * horX (-r)) - F (horX r * horY r)) +
      (F (horX r * horY r * horX (-r) * horY (-r)) - F (horX r * horY r * horX (-r))) = _
    abel
  · linarith [abs_add_le b₁ b₂, abs_add_le (b₁ + b₂) b₃, abs_add_le (b₁ + b₂ + b₃) b₄]

private theorem no_product {n : ℕ} {M K : Type} [MetricSpace M] [MetricSpace K]
    [ConnectedSpace M] [CompactSpace K] (hM : OMA.S_mo_342213.IsTopManifold n M)
    (g : M × K ≃ H) (hg : UniformContinuous g) (hg' : UniformContinuous g.symm) : False := by
  let : LocallyPathConnectedSpace M := manifold_locallyPathConnected n hM
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let m₀ : M := (g.symm 1).1
  let h : C(M × K, S) := ⟨hz ∘ g, continuous_hz.comp hg.continuous⟩
  obtain ⟨D, hD⟩ := product_displacement h m₀
  let F : H → S := fun p => h (m₀, (g.symm p).2)
  have hk : Continuous (fun k => ev 0 (h (m₀, k))) :=
    (continuous_ev 0).comp (h.continuous.comp (continuous_const.prodMk continuous_id))
  have hU : UniformContinuous (fun p => ev 0 (F p)) :=
    (CompactSpace.uniformContinuous_of_continuous hk).comp (uniformContinuous_snd.comp hg')
  have hF : Continuous F :=
    h.continuous.comp (continuous_const.prodMk (continuous_snd.comp hg'.continuous))
  obtain ⟨δ, hδ, hsmall⟩ := Metric.uniformContinuous_iff.mp hU (1 / 4) (by norm_num)
  have hsmall' (p q : H) (hpq : dist p q < δ) : ‖ev 0 (F p - F q)‖ < 1 / 4 := by
    rw [ev_sub, ← dist_eq_norm]
    exact hsmall hpq
  -- Compactness of the center bounds the displacement from a fixed manifold slice.
  let B : C(S, ℝ) := ⟨fun s => D (g.symm (center s)),
    D.continuous.comp (hg'.continuous.comp (continuous_pt continuous_const continuous_const
      continuous_id))⟩
  have hB (s : S) : line (B s) = s - F (center s) := by
    change line (D (g.symm (center s))) = _
    rw [hD]
    change hz (g (g.symm (center s))) - F (center s) = _
    simp [center]
  obtain ⟨C, hC⟩ := (isCompact_univ.bddAbove_image B.continuous.abs.continuousOn : BddAbove
    ((fun s : S => |B s|) '' univ))
  have hCb (s : S) : |B s| ≤ C := hC ⟨s, mem_univ _, rfl⟩
  have hC0 : 0 ≤ C := (abs_nonneg (B 0)).trans (hCb 0)
  let a : ℝ := δ / 2
  have ha : 0 < a := half_pos hδ
  have ha' : |a| < δ := by rw [abs_of_pos ha]; exact half_lt_self hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 + (4 + 2 * C) / a ^ 2)
  have hN1 : (1 : ℝ) ≤ N := by
    have : 0 ≤ (4 + 2 * C) / a ^ 2 := by positivity
    linarith
  obtain ⟨b, hb, hbn⟩ := commutator_increment F hF hsmall' a ha' N
  let t : ℝ := ((N : ℝ) * a)^2
  have hreal : b = t - B (line t) + B 0 := by
    apply line_injective
    rw [map_add, map_sub, hB, hB]
    change _ = line t - (line t - F (center (line t))) + (0 - F 1)
    rw [hb]
    abel
  have ht : t ≤ 4 * (N : ℝ) + 2 * C := by
    linarith [le_abs_self b, neg_abs_le (B 0), le_abs_self (B (line t)), hCb (line t), hCb 0]
  have hbig : 4 + 2 * C < (N : ℝ) * a ^ 2 := by
    apply (div_lt_iff₀ (by positivity : 0 < a ^ 2)).mp
    linarith
  have hbig' : 4 * (N : ℝ) + 2 * C < t := by
    have hmul := mul_lt_mul_of_pos_left hbig (by linarith : 0 < (N : ℝ))
    have hCmul := mul_nonneg hC0 (sub_nonneg.mpr hN1)
    dsimp [t]
    nlinarith
  exact (not_lt_of_ge ht) hbig'

end

end OMA.Mo342213

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342213.main) := by
  intro h
  obtain ⟨n, M, K, mM, mK, hM, hchart, hK, _, g, hg, hg'⟩ :=
    h OMA.Mo342213.H OMA.Mo342213.H_homogeneous
  exact OMA.Mo342213.no_product hchart g hg hg'
