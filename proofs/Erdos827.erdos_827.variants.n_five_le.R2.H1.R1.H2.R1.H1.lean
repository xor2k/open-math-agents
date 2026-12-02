import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1
import Mathlib

/-!
For each extreme point, choose the outgoing supporting edge. Distinct extreme points yield
distinct edges. Each equal-radius pair through a supporting edge has an obtuse completion,
and a completion can belong to at most one such pair. Each interior point sees at most
three selected edges at obtuse angles, and each extreme point sees at most one.
-/

/-
adapted from `OMA.HullLemma.cr` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.dt` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.dist_sq` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.ext2` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.sub0` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.sub1` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.sq_eq_of_dist` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.obtuse_real` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.one_obtuse` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.coord_eq` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.collinear_of_cr` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.hull_edge` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.inS` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.four_dir` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.two_dirs` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.sector_half` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.sector_disjoint` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.sep_coords` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.cr_swap` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.cr_at` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.obtuse_count` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.decomp` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.ord_le` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.HullLemma.hull_bound` in Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H1.lean
adapted from `OMA.CircumradiusFanPacking.centers_sum` in Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.lean
adapted from `OMA.CircumradiusFanPacking.no_center_four` in Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.lean
adapted from `OMA.CircumradiusOverlap.radius_coloring` in Erdos827.erdos_827.variants.n_five_le.R2.lean
adapted from `OMA.CircumradiusOverlap.edge_fiber` in Erdos827.erdos_827.variants.n_five_le.R2.lean
adapted from `OMA.CircumradiusOverlap.exchange` in Erdos827.erdos_827.variants.n_five_le.R2.lean
-/

open Erdos827 EuclideanGeometry Finset

namespace OMA.HullDeficit

/-- Planar cross product. -/
private noncomputable def cr (p q : ℝ²) : ℝ := p 0 * q 1 - p 1 * q 0

/-- Planar dot product. -/
private noncomputable def dt (p q : ℝ²) : ℝ := p 0 * q 0 + p 1 * q 1

private lemma dist_sq (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

private lemma ext2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma sub0 (p q : ℝ²) : (p - q) 0 = p 0 - q 0 := rfl
private lemma sub1 (p q : ℝ²) : (p - q) 1 = p 1 - q 1 := rfl

private lemma sq_eq_of_dist {p q : ℝ²} {r : ℝ} (h : dist p q = r) :
    (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = r ^ 2 := by
  rw [← dist_sq, h]

/-- The algebraic core of `one_obtuse`, in coordinates. Here `(o0, o1)` is the centre of the
first circle and the second centre is `v + w - o`. -/
private theorem obtuse_real (v0 v1 w0 w1 z0 z1 y0 y1 o0 o1 : ℝ)
    (hvw : (w0 - v0) ^ 2 + (w1 - v1) ^ 2 ≠ 0)
    (hoo : ¬ (o0 = (v0 + w0) / 2 ∧ o1 = (v1 + w1) / 2))
    (e1 : (z0 - o0) ^ 2 + (z1 - o1) ^ 2 = (v0 - o0) ^ 2 + (v1 - o1) ^ 2)
    (e2 : (w0 - o0) ^ 2 + (w1 - o1) ^ 2 = (v0 - o0) ^ 2 + (v1 - o1) ^ 2)
    (e1' : (y0 - (v0 + w0 - o0)) ^ 2 + (y1 - (v1 + w1 - o1)) ^ 2 =
      (v0 - (v0 + w0 - o0)) ^ 2 + (v1 - (v1 + w1 - o1)) ^ 2)
    (sz : 0 < (w0 - v0) * (z1 - v1) - (w1 - v1) * (z0 - v0))
    (sy : 0 < (w0 - v0) * (y1 - v1) - (w1 - v1) * (y0 - v0)) :
    (v0 - z0) * (w0 - z0) + (v1 - z1) * (w1 - z1) < 0 ∨
    (v0 - y0) * (w0 - y0) + (v1 - y1) * (w1 - y1) < 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p1, p2⟩ := hcon
  have Apos : 0 < (w0 - v0) ^ 2 + (w1 - v1) ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm hvw)
  have k1 : ((v0 - z0) * (w0 - z0) + (v1 - z1) * (w1 - z1)) * ((w0 - v0) ^ 2 + (w1 - v1) ^ 2) =
      2 * ((w0 - v0) * (z1 - v1) - (w1 - v1) * (z0 - v0)) *
        ((w0 - v0) * (o1 - (v1 + w1) / 2) - (w1 - v1) * (o0 - (v0 + w0) / 2)) := by
    linear_combination ((w0 - v0) ^ 2 + (w1 - v1) ^ 2) * e1 -
      ((z0 - (v0 + w0) / 2) * (w0 - v0) + (z1 - (v1 + w1) / 2) * (w1 - v1) +
        ((w0 - v0) ^ 2 + (w1 - v1) ^ 2) / 2) * e2
  have e2' : (w0 - (v0 + w0 - o0)) ^ 2 + (w1 - (v1 + w1 - o1)) ^ 2 =
      (v0 - (v0 + w0 - o0)) ^ 2 + (v1 - (v1 + w1 - o1)) ^ 2 := by linear_combination (-1 : ℝ) * e2
  have k2 : ((v0 - y0) * (w0 - y0) + (v1 - y1) * (w1 - y1)) * ((w0 - v0) ^ 2 + (w1 - v1) ^ 2) =
      -2 * ((w0 - v0) * (y1 - v1) - (w1 - v1) * (y0 - v0)) *
        ((w0 - v0) * (o1 - (v1 + w1) / 2) - (w1 - v1) * (o0 - (v0 + w0) / 2)) := by
    linear_combination ((w0 - v0) ^ 2 + (w1 - v1) ^ 2) * e1' -
      ((y0 - (v0 + w0) / 2) * (w0 - v0) + (y1 - (v1 + w1) / 2) * (w1 - v1) +
        ((w0 - v0) ^ 2 + (w1 - v1) ^ 2) / 2) * e2'
  set T := (w0 - v0) * (o1 - (v1 + w1) / 2) - (w1 - v1) * (o0 - (v0 + w0) / 2) with hT
  set A := (w0 - v0) ^ 2 + (w1 - v1) ^ 2 with hA
  set C := (w0 - v0) * (z1 - v1) - (w1 - v1) * (z0 - v0) with hC
  set C' := (w0 - v0) * (y1 - v1) - (w1 - v1) * (y0 - v0) with hC'
  have L1 : 0 ≤ ((v0 - z0) * (w0 - z0) + (v1 - z1) * (w1 - z1)) * A := mul_nonneg p1 Apos.le
  have L2 : 0 ≤ ((v0 - y0) * (w0 - y0) + (v1 - y1) * (w1 - y1)) * A := mul_nonneg p2 Apos.le
  have Tnn : 0 ≤ T := by
    by_contra h; push Not at h
    have : 2 * C * T < 0 := mul_neg_of_pos_of_neg (by linarith) h
    linarith
  have Tnp : T ≤ 0 := by
    by_contra h; push Not at h
    have : -2 * C' * T < 0 := mul_neg_of_neg_of_pos (by linarith) h
    linarith
  have T0 : T = 0 := le_antisymm Tnp Tnn
  have N0 : (w0 - v0) * (o0 - (v0 + w0) / 2) + (w1 - v1) * (o1 - (v1 + w1) / 2) = 0 := by
    linear_combination (-1/2 : ℝ) * e2
  have lag : A * ((o0 - (v0 + w0) / 2) ^ 2 + (o1 - (v1 + w1) / 2) ^ 2) =
      ((w0 - v0) * (o0 - (v0 + w0) / 2) + (w1 - v1) * (o1 - (v1 + w1) / 2)) ^ 2 + T ^ 2 := by
    rw [hA, hT]; ring
  rw [N0, T0] at lag
  have lag' : A * ((o0 - (v0 + w0) / 2) ^ 2 + (o1 - (v1 + w1) / 2) ^ 2) = 0 := by
    rw [lag]; ring
  have n0 : (o0 - (v0 + w0) / 2) ^ 2 + (o1 - (v1 + w1) / 2) ^ 2 = 0 := by
    rcases mul_eq_zero.mp lag' with h | h
    · linarith
    · exact h
  have q0 := sq_nonneg (o0 - (v0 + w0) / 2)
  have q1 := sq_nonneg (o1 - (v1 + w1) / 2)
  apply hoo
  constructor
  · have : (o0 - (v0 + w0) / 2) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · have : (o1 - (v1 + w1) / 2) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith

/-- On a chord `vw` with both third points strictly on the same side, two triangles of the same
circumradius on different circles: one of the two angles opposite the chord is obtuse. -/
private theorem one_obtuse {v w z z' o o' : ℝ²} {r : ℝ} (hvw : v ≠ w) (hoo : o ≠ o')
    (hz : dist z o = r) (hv : dist v o = r) (hw : dist w o = r)
    (hz' : dist z' o' = r) (hv' : dist v o' = r) (hw' : dist w o' = r)
    (sz : 0 < cr (w - v) (z - v)) (sz' : 0 < cr (w - v) (z' - v)) :
    dt (v - z) (w - z) < 0 ∨ dt (v - z') (w - z') < 0 := by
  have cs := (OMA.CircumradiusFanPacking.centers_sum hvw hoo
    ((dist_comm o v).trans hv) ((dist_comm o w).trans hw)
    ((dist_comm o' v).trans hv') ((dist_comm o' w).trans hw')).symm
  have c0 : o' 0 = v 0 + w 0 - o 0 := by
    have := congrArg (fun p : ℝ² => p 0) cs; simp only [PiLp.add_apply] at this; linarith
  have c1 : o' 1 = v 1 + w 1 - o 1 := by
    have := congrArg (fun p : ℝ² => p 1) cs; simp only [PiLp.add_apply] at this; linarith
  have e1 := (sq_eq_of_dist hz).trans (sq_eq_of_dist hv).symm
  have e2 := (sq_eq_of_dist hw).trans (sq_eq_of_dist hv).symm
  have e1' := (sq_eq_of_dist hz').trans (sq_eq_of_dist hv').symm
  rw [c0, c1] at e1'
  simp only [cr, dt, sub0, sub1] at sz sz' ⊢
  refine obtuse_real (v 0) (v 1) (w 0) (w 1) (z 0) (z 1) (z' 0) (z' 1) (o 0) (o 1) ?_ ?_ e1 e2 e1' sz sz'
  · intro h
    apply hvw
    have q0 := sq_nonneg (w 0 - v 0)
    have q1 := sq_nonneg (w 1 - v 1)
    have h0 : (w 0 - v 0) ^ 2 = 0 := by linarith
    have h1 : (w 1 - v 1) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    exact ext2 (by linarith) (by linarith)
  · rintro ⟨h0, h1⟩
    exact hoo (ext2 (by rw [c0]; linarith) (by rw [c1]; linarith))

private lemma coord_eq (f : StrongDual ℝ ℝ²) (p : ℝ²) :
    f p = f (EuclideanSpace.single 0 1) * p 0 + f (EuclideanSpace.single 1 1) * p 1 := by
  have hp : p = p 0 • EuclideanSpace.single 0 (1 : ℝ) + p 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    apply ext2 <;> simp
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (p 0), mul_comm (p 1)]

private lemma collinear_of_cr {v w x : ℝ²} (hvw : v ≠ w) (h : cr (w - v) (x - v) = 0) :
    Collinear ℝ ({v, w, x} : Set ℝ²) := by
  rw [collinear_iff_of_mem (p₀ := v) (by simp)]
  refine ⟨w - v, ?_⟩
  simp only [cr, sub0, sub1] at h
  have A : 0 < (w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2 := by
    rcases eq_or_ne (w 0 - v 0) 0 with h0 | h0
    · have h1 : w 1 - v 1 ≠ 0 := fun h1 => hvw (ext2 (by linarith) (by linarith)).symm
      positivity
    · positivity
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · set N := (p 0 - v 0) * (w 0 - v 0) + (p 1 - v 1) * (w 1 - v 1) with hN
    set A' := (w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2 with hA'
    have key0 : (p 0 - v 0) * A' = N * (w 0 - v 0) := by
      rw [hN, hA']; linear_combination (-(w 1 - v 1)) * h
    have key1 : (p 1 - v 1) * A' = N * (w 1 - v 1) := by
      rw [hN, hA']; linear_combination (w 0 - v 0) * h
    refine ⟨N / A', ?_⟩
    apply ext2
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sub0]
      have : N / A' * (w 0 - v 0) = p 0 - v 0 := by
        rw [div_mul_eq_mul_div, div_eq_iff A.ne']; linarith [key0]
      linarith
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sub1]
      have : N / A' * (w 1 - v 1) = p 1 - v 1 := by
        rw [div_mul_eq_mul_div, div_eq_iff A.ne']; linarith [key1]
      linarith

/-- Every extreme point starts a hull edge: all other points lie strictly to its left. -/
private theorem hull_edge {X : Finset ℝ²} (hX : NonTrilinear (X : Set ℝ²)) {v : ℝ²} (hv : v ∈ X)
    (ext : v ∉ convexHull ℝ ((X.erase v : Finset ℝ²) : Set ℝ²)) (ne : (X.erase v).Nonempty) :
    ∃ w ∈ X.erase v, ∀ x ∈ X, x ≠ v → x ≠ w → 0 < cr (w - v) (x - v) := by
  obtain ⟨f, u, hfu, huv⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (Set.Finite.isClosed_convexHull ℝ (Finset.finite_toSet _)) ext
  set F0 := f (EuclideanSpace.single 0 1)
  set F1 := f (EuclideanSpace.single 1 1)
  have neg : ∀ x ∈ X.erase v, F0 * (x 0 - v 0) + F1 * (x 1 - v 1) < 0 := by
    intro x hx
    have h1 := hfu x (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx))
    rw [coord_eq f x] at h1
    rw [coord_eq f v] at huv
    linarith
  let d (x : ℝ²) : ℝ := -(F0 * (x 0 - v 0) + F1 * (x 1 - v 1))
  let g (x : ℝ²) : ℝ := F0 * (x 1 - v 1) - F1 * (x 0 - v 0)
  obtain ⟨w, hw, wmax⟩ := Finset.exists_max_image (X.erase v) (fun x => g x / d x) ne
  refine ⟨w, hw, ?_⟩
  intro x hx xv xw
  have hx' : x ∈ X.erase v := mem_erase.mpr ⟨xv, hx⟩
  have dx : 0 < d x := by simp only [d]; linarith [neg x hx']
  have dw : 0 < d w := by simp only [d]; linarith [neg w hw]
  have le := wmax x hx'
  rw [div_le_div_iff₀ dx dw] at le
  have Fpos : 0 < F0 ^ 2 + F1 ^ 2 := by
    rcases eq_or_ne F0 0 with h0 | h0
    · have : F1 ≠ 0 := by
        intro h1; have := neg w hw; rw [h0, h1] at this; linarith
      positivity
    · positivity
  have iden : cr (w - v) (x - v) * (F0 ^ 2 + F1 ^ 2) = g w * d x - d w * g x := by
    simp only [cr, sub0, sub1, d, g]; ring
  have nn : 0 ≤ cr (w - v) (x - v) := by
    by_contra h; push Not at h
    have : cr (w - v) (x - v) * (F0 ^ 2 + F1 ^ 2) < 0 := mul_neg_of_neg_of_pos h Fpos
    linarith
  rcases nn.lt_or_eq with h | h
  · exact h
  · exfalso
    have wv : w ≠ v := (mem_erase.mp hw).1
    have col := collinear_of_cr (Ne.symm wv) h.symm
    exact hX (show v ∈ (X : Set ℝ²) from hv) (show w ∈ (X : Set ℝ²) from (mem_erase.mp hw).2)
      (show x ∈ (X : Set ℝ²) from hx) (Ne.symm wv) (Ne.symm xw) (Ne.symm xv) col

/-- Open sector at the origin from `a` counterclockwise to `b` (for `cr a b > 0`). -/
private def inS (a b : ℝ²) (x : ℝ × ℝ) : Prop :=
  0 < a 0 * x.2 - a 1 * x.1 ∧ 0 < x.1 * b 1 - x.2 * b 0

/-- A sector with an obtuse opening contains one of the four directions `±x`, `±Jx`. -/
private lemma four_dir (a b : ℝ²) (h : dt a b < 0) (x : ℝ × ℝ) (hx : 0 < x.1 ^ 2 + x.2 ^ 2) :
    inS a b x ∨ inS a b (-x.1, -x.2) ∨ inS a b (-x.2, x.1) ∨ inS a b (x.2, -x.1) := by
  simp only [dt] at h
  simp only [inS]
  have iden : (a 0 * b 0 + a 1 * b 1) * (x.1 ^ 2 + x.2 ^ 2) =
      -((a 0 * x.2 - a 1 * x.1) * (x.1 * b 1 - x.2 * b 0) +
        (a 0 * x.1 - a 1 * (-x.2)) * ((-x.2) * b 1 - x.1 * b 0)) := by ring
  have neg : (a 0 * b 0 + a 1 * b 1) * (x.1 ^ 2 + x.2 ^ 2) < 0 := mul_neg_of_neg_of_pos h hx
  have sum : 0 < (a 0 * x.2 - a 1 * x.1) * (x.1 * b 1 - x.2 * b 0) +
      (a 0 * x.1 - a 1 * (-x.2)) * ((-x.2) * b 1 - x.1 * b 0) := by linarith
  by_cases s1 : 0 < (a 0 * x.2 - a 1 * x.1) * (x.1 * b 1 - x.2 * b 0)
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos s1 with ⟨p, q⟩ | ⟨p, q⟩
    · exact Or.inl ⟨p, q⟩
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · have s2 : 0 < (a 0 * x.1 - a 1 * (-x.2)) * ((-x.2) * b 1 - x.1 * b 0) := by linarith
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos s2 with ⟨p, q⟩ | ⟨p, q⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))

/-- An obtuse sector contains a direction `d` together with its quarter turn `Jd`. -/
private lemma two_dirs (a b : ℝ²) (h1 : 0 < cr a b) (h2 : dt a b < 0) :
    ∃ d : ℝ × ℝ, 0 < d.1 ^ 2 + d.2 ^ 2 ∧ inS a b d ∧ inS a b (-d.2, d.1) := by
  simp only [cr, dt] at h1 h2
  set D := a 0 * b 1 - a 1 * b 0 with hD
  set P := a 0 * b 0 + a 1 * b 1 with hP
  have an : 0 < a 0 ^ 2 + a 1 ^ 2 := by
    rcases eq_or_ne (a 0) 0 with h | h
    · have : a 1 ≠ 0 := by intro h'; rw [hD, h, h'] at h1; simp at h1
      positivity
    · positivity
  refine ⟨(2 * D * a 0 + P * a 1, 2 * D * a 1 - P * a 0), ?_, ?_, ?_⟩
  · have : (2 * D * a 0 + P * a 1) ^ 2 + (2 * D * a 1 - P * a 0) ^ 2 =
        (4 * D ^ 2 + P ^ 2) * (a 0 ^ 2 + a 1 ^ 2) := by ring
    rw [this]; positivity
  · simp only [inS]
    constructor
    · have : a 0 * (2 * D * a 1 - P * a 0) - a 1 * (2 * D * a 0 + P * a 1) =
          -P * (a 0 ^ 2 + a 1 ^ 2) := by ring
      rw [this]; exact mul_pos (by linarith) an
    · have : (2 * D * a 0 + P * a 1) * b 1 - (2 * D * a 1 - P * a 0) * b 0 = 2 * D ^ 2 + P ^ 2 := by
        rw [hD, hP]; ring
      rw [this]; positivity
  · simp only [inS]
    constructor
    · have : a 0 * (2 * D * a 0 + P * a 1) - a 1 * (-(2 * D * a 1 - P * a 0)) =
          2 * D * (a 0 ^ 2 + a 1 ^ 2) := by ring
      rw [this]; positivity
    · have : (-(2 * D * a 1 - P * a 0)) * b 1 - (2 * D * a 0 + P * a 1) * b 0 = -P * D := by
        rw [hD, hP]; ring
      rw [this]; exact mul_pos (by linarith) h1

/-- Directions in a sector spanned by two vectors of an open half-plane stay in it. -/
private lemma sector_half (a b : ℝ²) (F0 F1 : ℝ) (h : 0 < cr a b) (ha : F0 * a 0 + F1 * a 1 < 0)
    (hb : F0 * b 0 + F1 * b 1 < 0) (x : ℝ × ℝ) (hx : inS a b x) : F0 * x.1 + F1 * x.2 < 0 := by
  simp only [cr] at h
  obtain ⟨p, q⟩ := hx
  have cram : (a 0 * b 1 - a 1 * b 0) * (F0 * x.1 + F1 * x.2) =
      (x.1 * b 1 - x.2 * b 0) * (F0 * a 0 + F1 * a 1) +
        (a 0 * x.2 - a 1 * x.1) * (F0 * b 0 + F1 * b 1) := by ring
  have : (x.1 * b 1 - x.2 * b 0) * (F0 * a 0 + F1 * a 1) +
      (a 0 * x.2 - a 1 * x.1) * (F0 * b 0 + F1 * b 1) < 0 := by
    have := mul_neg_of_pos_of_neg q ha
    have := mul_neg_of_pos_of_neg p hb
    linarith
  by_contra hc; push Not at hc
  have := mul_nonneg h.le hc
  linarith

/-- Sectors of two hull edges seen from a common point `z` cannot overlap unless both edge
lines pass through all four endpoints. -/
private lemma sector_disjoint {v w v' w' z : ℝ²} (x : ℝ × ℝ)
    (Lv' : 0 ≤ cr (w - v) (v' - v)) (Lw' : 0 ≤ cr (w - v) (w' - v))
    (Lv : 0 ≤ cr (w' - v') (v - v')) (Lw : 0 ≤ cr (w' - v') (w - v'))
    (h1 : inS (v - z) (w - z) x) (h2 : inS (v' - z) (w' - z) x) :
    cr (w - v) (v' - v) = 0 ∧ cr (w - v) (w' - v) = 0 := by
  simp only [inS, cr, sub0, sub1] at *
  obtain ⟨p1, q1⟩ := h1
  obtain ⟨p2, q2⟩ := h2
  set α := x.1 * (w 1 - z 1) - x.2 * (w 0 - z 0)
  set β := (v 0 - z 0) * x.2 - (v 1 - z 1) * x.1
  set α' := x.1 * (w' 1 - z 1) - x.2 * (w' 0 - z 0)
  set β' := (v' 0 - z 0) * x.2 - (v' 1 - z 1) * x.1
  have I : α' * ((w 0 - v 0) * (v' 1 - v 1) - (w 1 - v 1) * (v' 0 - v 0)) +
      β' * ((w 0 - v 0) * (w' 1 - v 1) - (w 1 - v 1) * (w' 0 - v 0)) +
      α * ((w' 0 - v' 0) * (v 1 - v' 1) - (w' 1 - v' 1) * (v 0 - v' 0)) +
      β * ((w' 0 - v' 0) * (w 1 - v' 1) - (w' 1 - v' 1) * (w 0 - v' 0)) = 0 := by
    ring
  have t1 := mul_nonneg q2.le Lv'
  have t2 := mul_nonneg p2.le Lw'
  have t3 := mul_nonneg q1.le Lv
  have t4 := mul_nonneg p1.le Lw
  have z1 : α' * ((w 0 - v 0) * (v' 1 - v 1) - (w 1 - v 1) * (v' 0 - v 0)) = 0 := by linarith
  have z2 : β' * ((w 0 - v 0) * (w' 1 - v 1) - (w 1 - v 1) * (w' 0 - v 0)) = 0 := by linarith
  exact ⟨(mul_eq_zero.mp z1).resolve_left q2.ne', (mul_eq_zero.mp z2).resolve_left p2.ne'⟩

private lemma sep_coords {X : Finset ℝ²} {v : ℝ²}
    (ext : v ∉ convexHull ℝ ((X.erase v : Finset ℝ²) : Set ℝ²)) :
    ∃ F0 F1 : ℝ, ∀ y ∈ X.erase v, F0 * (y 0 - v 0) + F1 * (y 1 - v 1) < 0 := by
  obtain ⟨f, u, hfu, huv⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (Set.Finite.isClosed_convexHull ℝ (Finset.finite_toSet _)) ext
  refine ⟨f (EuclideanSpace.single 0 1), f (EuclideanSpace.single 1 1), ?_⟩
  intro y hy
  have h1 := hfu y (subset_convexHull ℝ _ (Finset.mem_coe.mpr hy))
  rw [coord_eq f y] at h1
  rw [coord_eq f v] at huv
  linarith

private lemma cr_swap (v w z : ℝ²) : cr (v - w) (z - w) = -cr (w - v) (z - v) := by
  simp only [cr, sub0, sub1]; ring

private lemma cr_at (v w z : ℝ²) : cr (w - v) (z - v) = cr (v - z) (w - z) := by
  simp only [cr, sub0, sub1]; ring

open scoped Classical in
/-- A point sees at most three hull edges at an obtuse angle, and at most one if it is itself
an extreme point. -/
private theorem obtuse_count {X E : Finset ℝ²} (w : ℝ² → ℝ²)
    (hw : ∀ v ∈ E, w v ∈ X ∧ w v ≠ v ∧ v ∈ X ∧
      ∀ y ∈ X, y ≠ v → y ≠ w v → 0 < cr (w v - v) (y - v))
    {z : ℝ²} (hz : z ∈ X) :
    (E.filter (fun v => z ≠ v ∧ z ≠ w v ∧ dt (v - z) (w v - z) < 0)).card ≤
      (if (∃ F0 F1 : ℝ, ∀ y ∈ X.erase z, F0 * (y 0 - z 0) + F1 * (y 1 - z 1) < 0) then 1 else 3) := by
  set V := E.filter (fun v => z ≠ v ∧ z ≠ w v ∧ dt (v - z) (w v - z) < 0) with hV
  have Dpos : ∀ v ∈ V, 0 < cr (v - z) (w v - z) := by
    intro v hv
    obtain ⟨hvE, zv, zw, -⟩ := mem_filter.mp hv
    rw [← cr_at]; exact (hw v hvE).2.2.2 z hz zv zw
  have Lnn : ∀ v ∈ E, ∀ y ∈ X, 0 ≤ cr (w v - v) (y - v) := by
    intro v hv y hy
    by_cases h1 : y = v
    · rw [h1, sub_self]; simp [cr]
    by_cases h2 : y = w v
    · rw [h2]; simp only [cr, sub0, sub1]; nlinarith
    exact ((hw v hv).2.2.2 y hy h1 h2).le
  have disj : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → ∀ x, inS (v - z) (w v - z) x →
      ¬ inS (v' - z) (w v' - z) x := by
    intro v hv v' hv' ne x h1 h2
    have hvE := (mem_filter.mp hv).1
    have hv'E := (mem_filter.mp hv').1
    obtain ⟨wX, wv, vX, strict⟩ := hw v hvE
    obtain ⟨wX', wv', vX', strict'⟩ := hw v' hv'E
    obtain ⟨e1, e2⟩ := sector_disjoint x (Lnn v hvE v' vX') (Lnn v hvE (w v') wX')
      (Lnn v' hv'E v vX) (Lnn v' hv'E (w v) wX) h1 h2
    have a1 : v' = w v := by
      by_contra h; exact (strict v' vX' (Ne.symm ne) h).ne' e1
    have a2 : w v' = v := by
      by_contra h
      have : w v' ≠ w v := by rw [← a1]; exact wv'
      exact (strict (w v') wX' h this).ne' e2
    have zpos := Dpos v hv
    have zpos' := Dpos v' hv'
    rw [a2, a1, ← cr_at, cr_swap, cr_at] at zpos'
    linarith
  split_ifs with hext
  · obtain ⟨F0, F1, hF⟩ := hext
    by_contra hc; push Not at hc
    obtain ⟨v1, h1, v2, h2, ne12⟩ := one_lt_card.mp hc
    have hv1E := (mem_filter.mp h1).1
    have hv2E := (mem_filter.mp h2).1
    obtain ⟨-, -, obt1⟩ := (mem_filter.mp h1).2
    obtain ⟨d, dpos, dS, JdS⟩ := two_dirs (v1 - z) (w v1 - z) (Dpos v1 h1) obt1
    have half : ∀ v ∈ V, ∀ x, inS (v - z) (w v - z) x → F0 * x.1 + F1 * x.2 < 0 := by
      intro v hv x hx
      obtain ⟨hvE, zv, zw, -⟩ := mem_filter.mp hv
      obtain ⟨wX, -, vX, -⟩ := hw v hvE
      have ha := hF v (mem_erase.mpr ⟨Ne.symm zv, vX⟩)
      have hb := hF (w v) (mem_erase.mpr ⟨Ne.symm zw, wX⟩)
      exact sector_half (v - z) (w v - z) F0 F1 (Dpos v hv) (by simpa [sub0, sub1] using ha)
        (by simpa [sub0, sub1] using hb) x hx
    have fd := half v1 h1 d dS
    have fJd := half v1 h1 _ JdS
    obtain ⟨-, -, obt2⟩ := (mem_filter.mp h2).2
    rcases four_dir (v2 - z) (w v2 - z) obt2 d dpos with h | h | h | h
    · exact disj v1 h1 v2 h2 ne12 d dS h
    · have := half v2 h2 _ h; simp only at this; linarith
    · exact disj v1 h1 v2 h2 ne12 _ JdS h
    · have := half v2 h2 _ h; simp only at this; linarith
  · rcases V.eq_empty_or_nonempty with he | ⟨v1, h1⟩
    · rw [he]; simp
    obtain ⟨-, -, obt1⟩ := (mem_filter.mp h1).2
    obtain ⟨d, dpos, dS, JdS⟩ := two_dirs (v1 - z) (w v1 - z) (Dpos v1 h1) obt1
    let dir (v : ℝ²) : ℝ × ℝ :=
      if inS (v - z) (w v - z) (-d.1, -d.2) then (-d.1, -d.2) else (d.2, -d.1)
    have dirS : ∀ v ∈ V.erase v1, inS (v - z) (w v - z) (dir v) := by
      intro v hv
      obtain ⟨ne, hvV⟩ := mem_erase.mp hv
      obtain ⟨-, -, obt⟩ := (mem_filter.mp hvV).2
      simp only [dir]
      split_ifs with hh
      · exact hh
      · rcases four_dir (v - z) (w v - z) obt d dpos with h | h | h | h
        · exact absurd h (disj v1 h1 v hvV (Ne.symm ne) d dS)
        · exact absurd h hh
        · exact absurd h (disj v1 h1 v hvV (Ne.symm ne) _ JdS)
        · exact h
    have le2 : (V.erase v1).card ≤ 2 := by
      have sub : (V.erase v1).image dir ⊆ {(-d.1, -d.2), (d.2, -d.1)} := by
        intro x hx
        obtain ⟨v, -, rfl⟩ := mem_image.mp hx
        simp only [dir]
        split_ifs <;> simp
      have inj : Set.InjOn dir (V.erase v1 : Set ℝ²) := by
        intro v hv v' hv' e
        by_contra ne
        have h1' := dirS v hv
        have h2' := dirS v' hv'
        rw [e] at h1'
        exact disj v (mem_of_mem_erase hv) v' (mem_of_mem_erase hv') ne _ h1' h2'
      rw [← card_image_of_injOn inj]
      exact (card_le_card sub).trans (card_le_two)
    have := card_erase_add_one h1
    omega

private lemma decomp {X e T : Finset ℝ²} (he : e.card = 2) (hT : T ∈ X.powersetCard 3) (heT : e ⊆ T) :
    ∃ z ∈ X, z ∉ e ∧ T = insert z e := by
  obtain ⟨TX, T3⟩ := mem_powersetCard.mp hT
  have c1 : (T \ e).card = 1 := by rw [card_sdiff_of_subset heT, T3, he]
  obtain ⟨z, hz⟩ := card_eq_one.mp c1
  have zT : z ∈ T \ e := by rw [hz]; exact mem_singleton_self z
  refine ⟨z, TX (mem_sdiff.mp zT).1, (mem_sdiff.mp zT).2, ?_⟩
  rw [← singleton_union, ← hz, sdiff_union_of_subset heT]

open scoped Classical in
/-- On a hull edge, the ordered equal-radius pairs of triangles number at most twice the
obtuse completions. -/
private theorem ord_le {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {v w : ℝ²}
    (vX : v ∈ X) (wX : w ∈ X) (vw : v ≠ w)
    (strict : ∀ y ∈ X, y ≠ v → y ≠ w → 0 < cr (w - v) (y - v)) :
    ((((X.powersetCard 3).filter (({v, w} : Finset ℝ²) ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (({v, w} : Finset ℝ²) ⊆ ·))).filter
        (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card ≤
      2 * (X.filter (fun z => z ≠ v ∧ z ≠ w ∧ dt (v - z) (w - z) < 0)).card := by
  obtain ⟨c, track, cap⟩ := OMA.CircumradiusOverlap.radius_coloring X gp
  set e : Finset ℝ² := {v, w} with he
  have e2 : e.card = 2 := card_pair vw
  have eX : e ⊆ X := by
    intro x hx; rcases mem_insert.mp hx with rfl | hx
    · exact vX
    · rw [mem_singleton.mp hx]; exact wX
  set S := (X.powersetCard 3).filter (e ⊆ ·) with hS
  set P := (S ×ˢ S).filter
    (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r) with hP
  let obt (T : Finset ℝ²) : Prop := ∀ z ∈ T, z ≠ v → z ≠ w → dt (v - z) (w - z) < 0
  set O := S.filter obt with hO
  have col : ∀ x ∈ P, c x.1 = c x.2 := by
    intro x hx
    obtain ⟨hx, -, r, h1, h2⟩ := mem_filter.mp hx
    obtain ⟨s1, s2⟩ := mem_product.mp hx
    obtain ⟨t1, t1c⟩ := mem_powersetCard.mp (mem_filter.mp s1).1
    obtain ⟨t2, t2c⟩ := mem_powersetCard.mp (mem_filter.mp s2).1
    exact ((track _ t1 t1c r).mpr h1).trans ((track _ t2 t2c r).mpr h2).symm
  have uniq : ∀ T ∈ S, ∀ U ∈ S, ∀ U2 ∈ S, U ≠ T → U2 ≠ T → c U = c T → c U2 = c T →
      U = U2 := by
    intro T hT U hU U2 hU2 ne1 ne2 c1 c2
    by_contra ne3
    have fib := OMA.CircumradiusOverlap.edge_fiber X e c (c T) e2 (cap e eX e2 (c T))
    have sub : ({T, U, U2} : Finset (Finset ℝ²)) ⊆
        ((X.powersetCard 3).filter (e ⊆ ·)).filter (fun T3 => c T3 = c T) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨hT, rfl⟩
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨hU, c1⟩
      · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨hU2, c2⟩
    have c3 : ({T, U, U2} : Finset (Finset ℝ²)).card = 3 :=
      card_eq_three.mpr ⟨_, _, _, Ne.symm ne1, Ne.symm ne2, ne3, rfl⟩
    have := card_le_card sub
    omega
  have geo : ∀ x ∈ P, ¬ obt x.1 → obt x.2 := by
    intro x hx nob
    obtain ⟨hxx, ne, r, h1, h2⟩ := mem_filter.mp hx
    obtain ⟨s1, s2⟩ := mem_product.mp hxx
    obtain ⟨z, zX, ze, hT⟩ := decomp e2 (mem_filter.mp s1).1 (mem_filter.mp s1).2
    obtain ⟨y2, zX2, ze2, hU⟩ := decomp e2 (mem_filter.mp s2).1 (mem_filter.mp s2).2
    have zv : z ≠ v := fun h => ze (by rw [h]; simp [he])
    have zw : z ≠ w := fun h => ze (by rw [h]; simp [he])
    have zv2 : y2 ≠ v := fun h => ze2 (by rw [h]; simp [he])
    have zw2 : y2 ≠ w := fun h => ze2 (by rw [h]; simp [he])
    have zz : z ≠ y2 := by intro h; apply ne; rw [hT, hU, h]
    have nobz : ¬ dt (v - z) (w - z) < 0 := by
      intro hlt; apply nob
      intro y hy yv yw
      rw [hT] at hy
      rcases mem_insert.mp hy with rfl | hy
      · exact hlt
      · exfalso; rcases mem_insert.mp hy with rfl | hy
        · exact yv rfl
        · exact yw (mem_singleton.mp hy)
    intro y hy yv yw
    have yz : y = y2 := by
      rw [hU] at hy
      rcases mem_insert.mp hy with rfl | hy
      · rfl
      · exfalso; rcases mem_insert.mp hy with rfl | hy
        · exact yv rfl
        · exact yw (mem_singleton.mp hy)
    rw [yz]
    obtain ⟨o, ho⟩ := h1
    obtain ⟨o2, ho2⟩ := h2
    have mT : ∀ p, p = v ∨ p = w ∨ p = z → p ∈ x.1 := by
      intro p hp; rw [hT]; rcases hp with rfl | rfl | rfl <;> simp [he]
    have mU : ∀ p, p = v ∨ p = w ∨ p = y2 → p ∈ x.2 := by
      intro p hp; rw [hU]; rcases hp with rfl | rfl | rfl <;> simp [he]
    have hoo : o ≠ o2 := by
      intro heq
      exact OMA.CircumradiusFanPacking.no_center_four gp vX wX zX zX2 vw
        zv.symm zv2.symm zw.symm zw2.symm zz
        (ho _ (mT _ (Or.inl rfl))) (ho _ (mT _ (Or.inr (Or.inl rfl))))
        (ho _ (mT _ (Or.inr (Or.inr rfl))))
        (heq ▸ ho2 _ (mU _ (Or.inr (Or.inr rfl))))
    rcases one_obtuse vw hoo (ho z (mT _ (Or.inr (Or.inr rfl)))) (ho v (mT _ (Or.inl rfl)))
        (ho w (mT _ (Or.inr (Or.inl rfl)))) (ho2 y2 (mU _ (Or.inr (Or.inr rfl))))
        (ho2 v (mU _ (Or.inl rfl))) (ho2 w (mU _ (Or.inr (Or.inl rfl))))
        (strict z zX zv zw) (strict y2 zX2 zv2 zw2) with h | h
    · exact absurd h nobz
    · exact h
  have split := card_filter_add_card_filter_not (s := P) (fun x => obt x.1)
  have A : (P.filter (fun x => obt x.1)).card ≤ O.card := by
    apply card_le_card_of_injOn (fun x => x.1)
    · intro x hx
      obtain ⟨hxP, ob⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hxP).1).1, ob⟩
    · intro x hx y hy exy
      obtain ⟨hxP, -⟩ := mem_filter.mp hx
      obtain ⟨hyP, -⟩ := mem_filter.mp hy
      have hx2 := (mem_product.mp (mem_filter.mp hxP).1)
      have hy2 := (mem_product.mp (mem_filter.mp hyP).1)
      simp only at exy
      have cx := col x hxP
      have cy := col y hyP
      have e2' : x.2 = y.2 := by
        apply uniq x.1 hx2.1 x.2 hx2.2 y.2 hy2.2 (mem_filter.mp hxP).2.1
          (by rw [exy]; exact (mem_filter.mp hyP).2.1) cx.symm (by rw [exy]; exact cy.symm)
      exact Prod.ext exy e2'
  have B : (P.filter (fun x => ¬ obt x.1)).card ≤ O.card := by
    apply card_le_card_of_injOn (fun x => x.2)
    · intro x hx
      obtain ⟨hxP, nob⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hxP).1).2, geo x hxP nob⟩
    · intro x hx y hy exy
      obtain ⟨hxP, -⟩ := mem_filter.mp hx
      obtain ⟨hyP, -⟩ := mem_filter.mp hy
      have hx2 := (mem_product.mp (mem_filter.mp hxP).1)
      have hy2 := (mem_product.mp (mem_filter.mp hyP).1)
      simp only at exy
      have cx := col x hxP
      have cy := col y hyP
      have e1' : x.1 = y.1 := by
        apply uniq x.2 hx2.2 x.1 hx2.1 y.1 hy2.1 (Ne.symm (mem_filter.mp hxP).2.1)
          (by rw [exy]; exact Ne.symm (mem_filter.mp hyP).2.1) cx (by rw [exy]; exact cy)
      exact Prod.ext e1' exy
  have C : O.card ≤ (X.filter (fun z => z ≠ v ∧ z ≠ w ∧ dt (v - z) (w - z) < 0)).card := by
    have sub : O ⊆ (X.filter (fun z => z ≠ v ∧ z ≠ w ∧ dt (v - z) (w - z) < 0)).image
        (fun z => insert z e) := by
      intro T hT
      obtain ⟨hTS, ob⟩ := mem_filter.mp hT
      obtain ⟨z, zX, ze, hTz⟩ := decomp e2 (mem_filter.mp hTS).1 (mem_filter.mp hTS).2
      have zv : z ≠ v := fun h => ze (by rw [h]; simp [he])
      have zw : z ≠ w := fun h => ze (by rw [h]; simp [he])
      exact mem_image.mpr ⟨z, mem_filter.mpr ⟨zX, zv, zw,
        ob z (by rw [hTz]; exact mem_insert_self z e) zv zw⟩, hTz.symm⟩
    exact (card_le_card sub).trans card_image_le
  omega


open scoped Classical in
/-- A hull with `k` vertices forces twice the pair deficit plus 222 to be at least `38 * k`. -/
private theorem hull_bound (X : Finset ℝ²) (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²)) :
    38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
    222 + ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) := by
  set E := X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²)) with hE
  have hvE : ∀ v ∈ E, v ∈ X ∧ v ∉ convexHull ℝ ((X.erase v : Finset ℝ²) : Set ℝ²) :=
    fun v hv => mem_filter.mp hv
  have ne : ∀ v ∈ X, (X.erase v).Nonempty := by
    intro v hv
    apply card_pos.mp
    rw [card_erase_of_mem hv, size]; norm_num
  have exw : ∀ v ∈ E, ∃ w ∈ X.erase v, ∀ x ∈ X, x ≠ v → x ≠ w → 0 < cr (w - v) (x - v) :=
    fun v hv => hull_edge gp.1 (hvE v hv).1 (hvE v hv).2 (ne v (hvE v hv).1)
  choose! w hw hstrict using exw
  have hw' : ∀ v ∈ E, w v ∈ X ∧ w v ≠ v ∧ v ∈ X ∧
      ∀ y ∈ X, y ≠ v → y ≠ w v → 0 < cr (w v - v) (y - v) :=
    fun v hv => ⟨(mem_erase.mp (hw v hv)).2, (mem_erase.mp (hw v hv)).1, (hvE v hv).1,
      hstrict v hv⟩
  -- the edges are distinct pairs
  have inj : ∀ v ∈ E, ∀ v' ∈ E, ({v, w v} : Finset ℝ²) = {v', w v'} → v = v' := by
    intro v hv v' hv' h
    by_contra nev
    obtain ⟨wX, wv, vX, st⟩ := hw' v hv
    obtain ⟨wX', wv', vX', st'⟩ := hw' v' hv'
    have a1 : v' = w v := by
      have : v' ∈ ({v, w v} : Finset ℝ²) := by rw [h]; simp
      rcases mem_insert.mp this with h1 | h1
      · exact absurd h1.symm nev
      · exact mem_singleton.mp h1
    have a2 : w v' = v := by
      have : w v' ∈ ({v, w v} : Finset ℝ²) := by rw [h]; simp
      rcases mem_insert.mp this with h1 | h1
      · exact h1
      · exact absurd ((mem_singleton.mp h1).trans a1.symm) wv'
    obtain ⟨y, hy⟩ : ((X.erase v).erase (w v)).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem (mem_erase.mpr ⟨wv, wX⟩), card_erase_of_mem vX, size]; norm_num
    obtain ⟨yw, hy⟩ := mem_erase.mp hy
    obtain ⟨yv, yX⟩ := mem_erase.mp hy
    have p1 := st y yX yv yw
    have p2 := st' y yX (by rw [a1]; exact yw) (by rw [a2]; exact yv)
    rw [a2, a1, cr_swap] at p2
    linarith
  let orderedPairs (B : Finset ℝ²) :=
    let triangles := (X.powersetCard 3).filter (B ⊆ ·)
    ((triangles ×ˢ triangles).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card
  let deficit (B : Finset ℝ²) := 34 - orderedPairs B
  let edge (v : ℝ²) : Finset ℝ² := {v, w v}
  let seesObtuse (v z : ℝ²) := z ≠ v ∧ z ≠ w v ∧ dt (v - z) (w v - z) < 0
  change 38 * E.card ≤ 222 + ∑ B ∈ X.powersetCard 2, deficit B

  have hullDeficit_le :
      ∑ v ∈ E, deficit (edge v) ≤ ∑ B ∈ X.powersetCard 2, deficit B := by
    rw [← sum_image (s := E) (g := edge) (f := deficit) inj]
    apply sum_le_sum_of_subset
    intro B hB
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hB
    obtain ⟨wX, wv, vX, -⟩ := hw' v hv
    exact mem_powersetCard.mpr
      ⟨insert_subset vX (singleton_subset_iff.mpr wX), card_pair wv.symm⟩

  have edgeDeficit (v : ℝ²) (hv : v ∈ E) :
      34 ≤ deficit (edge v) + 2 * (X.filter (seesObtuse v)).card := by
    obtain ⟨wX, wv, vX, st⟩ := hw' v hv
    have count : orderedPairs (edge v) ≤ 2 * (X.filter (seesObtuse v)).card :=
      ord_le gp vX wX wv.symm st
    dsimp only [deficit]
    omega
  have vertexIncidences (z : ℝ²) (hz : z ∈ X) :
      (E.filter (fun v => seesObtuse v z)).card + 2 * (if z ∈ E then 1 else 0) ≤ 3 := by
    have count := obtuse_count w hw' hz
    change (E.filter (fun v => seesObtuse v z)).card ≤ _ at count
    by_cases hzE : z ∈ E
    · rw [if_pos hzE]
      rw [if_pos (sep_coords (hvE z hzE).2)] at count
      omega
    · rw [if_neg hzE]
      split_ifs at count <;> omega
  have hEX : X.filter (fun z => z ∈ E) = E := by
    ext z
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(hvE z h).1, h⟩⟩
  have totalIncidences := sum_le_sum vertexIncidences
  rw [sum_add_distrib, ← mul_sum, sum_const, size, smul_eq_mul, ← card_filter, hEX]
    at totalIncidences
  have totalDeficit := sum_le_sum edgeDeficit
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum,
    OMA.CircumradiusOverlap.exchange E X seesObtuse] at totalDeficit
  omega

end OMA.HullDeficit

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1.H1 := by
  exact OMA.HullDeficit.hull_bound
