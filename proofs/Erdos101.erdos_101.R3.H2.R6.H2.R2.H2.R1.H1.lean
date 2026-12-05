import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1
open AffineSubspace

namespace OMA.Erdos101AffineChart

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

lemma point_zero (x y : ℝ) : (point x y).ofLp 0 = x := rfl

lemma point_one (x y : ℝ) : (point x y).ofLp 1 = y := rfl

lemma eq_of_coords {a b : Plane} (h0 : a.ofLp 0 = b.ofLp 0)
    (h1 : a.ofLp 1 = b.ofLp 1) : a = b := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact h0
  · exact h1

def area (a b x : Plane) : ℝ :=
  (b.ofLp 0 - a.ofLp 0) * (x.ofLp 1 - a.ofLp 1) -
    (b.ofLp 1 - a.ofLp 1) * (x.ofLp 0 - a.ofLp 0)

lemma lineMap_coord (a b : Plane) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b t).ofLp i =
      t * (b.ofLp i - a.ofLp i) + a.ofLp i := by
  rw [AffineMap.lineMap_apply_module'] <;> rfl

lemma mem_line_same {a x : Plane} : x ∈ line[ℝ,a,a] ↔ a = x := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, ht⟩
    simpa only [AffineMap.lineMap_same_apply] using ht
  · intro h
    exact ⟨0, by simpa only [AffineMap.lineMap_same_apply] using h⟩

lemma mem_line_iff_area_eq_zero {a b x : Plane} (hab : a ≠ b) :
    x ∈ line[ℝ,a,b] ↔ area a b x = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [area, lineMap_coord]
    ring
  · intro h
    unfold area at h
    by_cases h0 : b.ofLp 0 - a.ofLp 0 = 0
    · have h1 : b.ofLp 1 - a.ofLp 1 ≠ 0 := by
        intro h1
        exact hab (eq_of_coords (sub_eq_zero.mp h0).symm (sub_eq_zero.mp h1).symm)
      have hprod : (b.ofLp 1 - a.ofLp 1) * (x.ofLp 0 - a.ofLp 0) = 0 := by
        simpa only [h0, zero_mul, zero_sub, neg_eq_zero] using h
      have hx0 : x.ofLp 0 = a.ofLp 0 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left h1)
      refine ⟨(x.ofLp 1 - a.ofLp 1) / (b.ofLp 1 - a.ofLp 1), eq_of_coords ?_ ?_⟩
      · rw [lineMap_coord, h0, mul_zero, zero_add]
        exact hx0.symm
      · rw [lineMap_coord, div_mul_cancel₀ _ h1, sub_add_cancel]
    · refine ⟨(x.ofLp 0 - a.ofLp 0) / (b.ofLp 0 - a.ofLp 0), eq_of_coords ?_ ?_⟩
      · rw [lineMap_coord, div_mul_cancel₀ _ h0, sub_add_cancel]
      · have ht : (x.ofLp 0 - a.ofLp 0) / (b.ofLp 0 - a.ofLp 0) *
            (b.ofLp 1 - a.ofLp 1) = x.ofLp 1 - a.ofLp 1 := by
          rw [div_mul_eq_mul_div, div_eq_iff h0]
          linear_combination -h
        rw [lineMap_coord, ht, sub_add_cancel]

set_option maxHeartbeats 1000000 in
lemma area_of_ratios (ua va ub vb ux vx s : ℝ)
    (ha : va ≠ 0) (hb : vb ≠ 0) (hx : vx ≠ 0) :
    area (point (ua / va) ((ua - s) / va))
        (point (ub / vb) ((ub - s) / vb))
        (point (ux / vx) ((ux - s) / vx)) * (va * vb * vx) =
      s * ((ub - ua) * (vx - va) - (vb - va) * (ux - ua)) := by
  simp only [area, point_zero, point_one]
  field_simp [ha, hb, hx] <;> ring

end OMA.Erdos101AffineChart

open OMA.Erdos101AffineChart in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1.H1 := by
  classical
  unfold H1
  intro p q hpq D
  let d0 : ℝ := q.ofLp 0 - p.ofLp 0
  let d1 : ℝ := q.ofLp 1 - p.ofLp 1
  let s : ℝ := d0 * d0 + d1 * d1
  let u (x : Plane) : ℝ :=
    d0 * (x.ofLp 0 - p.ofLp 0) + d1 * (x.ofLp 1 - p.ofLp 1)
  let v (x : Plane) : ℝ :=
    d0 * (x.ofLp 1 - p.ofLp 1) - d1 * (x.ofLp 0 - p.ofLp 0)
  let f (x : Plane) : Plane := point (u x / v x) ((u x - s) / v x)
  have hs : s ≠ 0 := by
    intro hz
    change d0 * d0 + d1 * d1 = 0 at hz
    obtain ⟨h0, h1⟩ := mul_self_add_mul_self_eq_zero.mp hz
    exact hpq (eq_of_coords (sub_eq_zero.mp h0).symm (sub_eq_zero.mp h1).symm)
  have hv {x : Plane} (hx : x ∈ D) : v x ≠ 0 := by
    intro hz
    exact hx ((mem_line_iff_area_eq_zero hpq).mpr hz)
  have harea (a b x : Plane) :
      (u b - u a) * (v x - v a) - (v b - v a) * (u x - u a) =
        s * area a b x := by
    dsimp only [u, v, s, area]
    ring
  have hinj : Set.InjOn f D := by
    intro x hx y hy hxy
    have h0 : u x * v y = u y * v x :=
      (div_eq_div_iff (hv hx) (hv hy)).mp
        (congrArg (fun z : Plane => z.ofLp 0) hxy)
    have h1 : (u x - s) * v y = (u y - s) * v x :=
      (div_eq_div_iff (hv hx) (hv hy)).mp
        (congrArg (fun z : Plane => z.ofLp 1) hxy)
    have hvEq : v x = v y := by
      have h : s * (v x - v y) = 0 := by
        linear_combination h1 - h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hs)
    have huEq : u x = u y := by
      rw [← hvEq] at h0
      exact mul_right_cancel₀ (hv hx) h0
    have hcoord0 : s * (x.ofLp 0 - y.ofLp 0) = 0 := by
      dsimp only [s, u, v] at huEq hvEq ⊢
      linear_combination d0 * huEq - d1 * hvEq
    have hcoord1 : s * (x.ofLp 1 - y.ofLp 1) = 0 := by
      dsimp only [s, u, v] at huEq hvEq ⊢
      linear_combination d1 * huEq + d0 * hvEq
    exact eq_of_coords
      (sub_eq_zero.mp ((mul_eq_zero.mp hcoord0).resolve_left hs))
      (sub_eq_zero.mp ((mul_eq_zero.mp hcoord1).resolve_left hs))
  have hpencil (r : Plane) (hr : r ∈ line[ℝ,p,q]) (hrv : v r = 0)
      {x y : Plane} (hx : x ∈ D) (hy : y ∈ D) :
      (u y - u r) / v y = (u x - u r) / v x ↔ y ∈ line[ℝ,r,x] := by
    have hrx : r ≠ x := by
      intro h
      exact hx (h ▸ hr)
    rw [mem_line_iff_area_eq_zero hrx, div_eq_div_iff (hv hy) (hv hx)]
    have h := harea r x y
    simp only [hrv, sub_zero] at h
    constructor
    · intro he
      have hz : s * area r x y = 0 := by
        linear_combination -h - he
      exact (mul_eq_zero.mp hz).resolve_left hs
    · intro he
      simp only [he, mul_zero] at h
      linear_combination -h
  refine ⟨f, hinj, ?_, ?_⟩
  · intro a ha b hb x hx
    by_cases hab : a = b
    · subst b
      rw [mem_line_same, mem_line_same]
      exact ⟨fun h => hinj ha hx h, fun h => congrArg f h⟩
    · have hfab : f a ≠ f b := fun h => hab (hinj ha hb h)
      rw [mem_line_iff_area_eq_zero hfab, mem_line_iff_area_eq_zero hab]
      have hscale :
          area (f a) (f b) (f x) * (v a * v b * v x) =
            s * (s * area a b x) := by
        calc
          _ = s * ((u b - u a) * (v x - v a) - (v b - v a) * (u x - u a)) :=
            area_of_ratios (u a) (v a) (u b) (v b) (u x) (v x) s (hv ha) (hv hb) (hv hx)
          _ = _ := congrArg (fun t : ℝ => s * t) (harea a b x)
      have hden : v a * v b * v x ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hv ha) (hv hb)) (hv hx)
      constructor
      · intro h
        simp only [h, zero_mul] at hscale
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hscale.symm).resolve_left hs)).resolve_left hs
      · intro h
        simp only [h, mul_zero] at hscale
        exact (mul_eq_zero.mp hscale).resolve_right hden
  · intro i x hx y hy
    have hi : i = 0 ∨ i = 1 := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hi with rfl | rfl
    · rw [if_pos (show (0 : Fin 2) = 0 from rfl)]
      change u y / v y = u x / v x ↔ y ∈ line[ℝ,p,x]
      have hup : u p = 0 := by simp only [u, sub_self, mul_zero, add_zero]
      have hvp : v p = 0 := by simp only [v, sub_self, mul_zero]
      simpa only [hup, sub_zero] using
        hpencil p (left_mem_affineSpan_pair ℝ p q) hvp hx hy
    · rw [if_neg (show (1 : Fin 2) ≠ 0 by decide)]
      change (u y - s) / v y = (u x - s) / v x ↔ y ∈ line[ℝ,q,x]
      have huq : u q = s := rfl
      have hvq : v q = 0 := by
        change d0 * d1 - d1 * d0 = 0
        ring
      simpa only [huq] using hpencil q (right_mem_affineSpan_pair ℝ p q) hvq hx hy
