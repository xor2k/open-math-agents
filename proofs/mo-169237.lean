import OMAStatements.S_mo_169237
import Mathlib

open OMA.S_mo_169237
open Set Filter
open scoped Topology BigOperators

namespace MO169237Proof

abbrev Plane := Fin 2 → ℝ

noncomputable def center (n : ℕ) : ℝ :=
  (((Encodable.decode n).getD (0 : ℚ) : ℚ) : ℝ)

lemma center_in_open {W : Set ℝ} (hW : IsOpen W) {x : ℝ} (hx : x ∈ W) :
    ∃ n : ℕ, center n ∈ W := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW x hx
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show x - ε < x + ε by linarith)
  refine ⟨Encodable.encode q, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, center, Encodable.encodek]
  change |(q : ℝ) - x| < ε
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

noncomputable def weight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

lemma weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

lemma weight_sum : HasSum weight 2 := hasSum_geometric_two

noncomputable def piece (x : ℝ) (n : ℕ) : ℝ :=
  weight n * (|x - center n| - |center n|)

lemma piece_zero (n : ℕ) : piece 0 n = 0 := by
  simp [piece]

lemma piece_lip (x y : ℝ) (n : ℕ) :
    |piece x n - piece y n| ≤ weight n * |x - y| := by
  have h := abs_abs_sub_abs_le_abs_sub (x - center n) (y - center n)
  rw [show (x - center n) - (y - center n) = x - y by ring] at h
  have he : piece x n - piece y n =
      weight n * (|x - center n| - |y - center n|) := by
    unfold piece
    ring
  rw [he, abs_mul, abs_of_pos (weight_pos n)]
  exact mul_le_mul_of_nonneg_left h (weight_pos n).le

noncomputable def height (x : ℝ) : ℝ := ∑' n, piece x n

lemma height_sum (x : ℝ) : HasSum (piece x) (height x) := by
  have hs : Summable (piece x) :=
    (weight_sum.summable.mul_right (|x|)).of_norm_bounded (fun n => by
      simpa only [Real.norm_eq_abs, piece_zero, sub_zero] using piece_lip x 0 n)
  exact hs.hasSum

lemma height_zero : height 0 = 0 := by
  simp [height, piece_zero]

lemma height_lip (x y : ℝ) : |height x - height y| ≤ 2 * |x - y| := by
  have h := ((height_sum x).sub (height_sum y)).norm_le_of_bounded
    (weight_sum.mul_right (|x - y|)) (fun n => by
      simpa only [Real.norm_eq_abs] using piece_lip x y n)
  simpa only [Real.norm_eq_abs] using h

lemma height_abs (x : ℝ) : |height x| ≤ 2 * |x| := by
  simpa only [height_zero, sub_zero] using height_lip x 0

lemma continuous_height : Continuous height := by
  refine Metric.continuous_iff.mpr ?_
  intro x ε hε
  refine ⟨ε / 2, by positivity, ?_⟩
  intro y hy
  rw [Real.dist_eq] at hy ⊢
  exact (height_lip y x).trans_lt (by linarith)

lemma piece_convex (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (n : ℕ) :
    piece (a * x + b * y) n ≤ a * piece x n + b * piece y n := by
  have he : a * x + b * y - center n =
      a * (x - center n) + b * (y - center n) := by
    linear_combination center n * hab
  have h : |a * x + b * y - center n| ≤
      a * |x - center n| + b * |y - center n| := by
    rw [he]
    simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * (x - center n)) (b * (y - center n))
  unfold piece
  calc
    _ ≤ weight n * (a * |x - center n| + b * |y - center n| - |center n|) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right h _) (weight_pos n).le
    _ = weight n *
        (a * |x - center n| + b * |y - center n| - (a + b) * |center n|) := by
      rw [hab, one_mul]
    _ = _ := by ring

lemma height_convex (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    height (a * x + b * y) ≤ a * height x + b * height y := by
  exact hasSum_le (piece_convex x y a b ha hb hab) (height_sum _)
    (((height_sum x).mul_left a).add ((height_sum y).mul_left b))

lemma height_gap (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    2 * weight n * t ≤
      height (center n + t) + height (center n - t) -
        (height (center n) + height (center n)) := by
  let c := center n
  let d : ℕ → ℝ := fun k =>
    piece (c + t) k + piece (c - t) k - (piece c k + piece c k)
  have hd : HasSum d (height (c + t) + height (c - t) - (height c + height c)) :=
    ((height_sum (c + t)).add (height_sum (c - t))).sub
      ((height_sum c).add (height_sum c))
  have hnonneg (k : ℕ) : 0 ≤ d k := by
    have h := piece_convex (c + t) (c - t) (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) k
    rw [show (1 / 2 : ℝ) * (c + t) + (1 / 2) * (c - t) = c by ring] at h
    change 0 ≤ piece (c + t) k + piece (c - t) k - (piece c k + piece c k)
    linarith only [h]
  have hterm : d n = 2 * weight n * t := by
    dsimp only [d, c, piece]
    simp only [show center n + t - center n = t by ring,
      show center n - t - center n = -t by ring, sub_self, abs_neg, abs_zero,
      abs_of_nonneg ht]
    ring
  calc
    2 * weight n * t = d n := hterm.symm
    _ ≤ ∑' k, d k := hd.summable.le_tsum n (fun k _ => hnonneg k)
    _ = _ := hd.tsum_eq

lemma two_indices (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

def point (x y : ℝ) : Plane := fun i => if i = 0 then x else y

lemma point_zero (x y : ℝ) : point x y 0 = x := rfl
lemma point_one (x y : ℝ) : point x y 1 = y := rfl

lemma continuous_point {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => point (f x) (g x)) := by
  apply continuous_pi
  intro i
  rcases two_indices i with rfl | rfl
  · simpa only [point_zero] using hf
  · simpa only [point_one] using hg

noncomputable def curve (x : ℝ) : Plane := point x (height x)

lemma curve_zero (x : ℝ) : curve x 0 = x := rfl
lemma curve_one (x : ℝ) : curve x 1 = height x := rfl

lemma continuous_curve : Continuous curve :=
  continuous_point continuous_id continuous_height

lemma curve_sub_norm (x y : ℝ) : ‖curve x - curve y‖ ≤ 2 * |x - y| := by
  refine (pi_norm_le_iff_of_nonneg (show 0 ≤ 2 * |x - y| by positivity)).mpr ?_
  intro i
  rcases two_indices i with rfl | rfl
  · simp only [Pi.sub_apply, curve_zero, Real.norm_eq_abs]
    linarith only [abs_nonneg (x - y)]
  · simpa only [Pi.sub_apply, curve_one, Real.norm_eq_abs] using height_lip x y

lemma linear_coordinates (L : Plane →L[ℝ] ℝ) (v : Plane) :
    L v = v 0 * L (point 1 0) + v 1 * L (point 0 1) := by
  have hv : v 0 • point 1 0 + v 1 • point 0 1 = v := by
    funext i
    rcases two_indices i with rfl | rfl <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, point_zero, point_one,
        mul_one, mul_zero, add_zero, zero_add]
  calc
    L v = L (v 0 • point 1 0 + v 1 • point 0 1) := congrArg (fun w : Plane => L w) hv.symm
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]

set_option maxHeartbeats 1500000 in
lemma derivative_zero_at_corner (n : ℕ) {g : Plane → ℝ} {L : Plane →L[ℝ] ℝ}
    (hd : HasFDerivAt g L (curve (center n)))
    (hg : g (curve (center n)) = 0)
    (hnear : ∀ᶠ x in 𝓝 (center n), g (curve x) = 0) : L = 0 := by
  let c := center n
  let A := L (point 1 0)
  let B := L (point 0 1)
  have hsmall (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ x : ℝ, |x - c| < δ →
        |(x - c) * A + (height x - height c) * B| ≤ 2 * ε * |x - c| := by
    have hrem : ∀ᶠ x in 𝓝 c,
        ‖g (curve x) - g (curve c) - L (curve x - curve c)‖ ≤
          ε * ‖curve x - curve c‖ :=
      (continuous_curve.tendsto c).eventually (hd.isLittleO.def hε)
    have hest : ∀ᶠ x in 𝓝 c,
        |(x - c) * A + (height x - height c) * B| ≤ 2 * ε * |x - c| := by
      filter_upwards [hrem, hnear] with x hx hxzero
      have hlinear : L (curve x - curve c) =
          (x - c) * A + (height x - height c) * B := by
        simpa only [Pi.sub_apply, curve_zero, curve_one, A, B] using
          linear_coordinates L (curve x - curve c)
      have hgc : g (curve c) = 0 := hg
      have hb : |L (curve x - curve c)| ≤ ε * ‖curve x - curve c‖ := by
        simpa only [hxzero, hgc, sub_zero, zero_sub, norm_neg, Real.norm_eq_abs] using hx
      rw [← hlinear]
      calc
        _ ≤ ε * ‖curve x - curve c‖ := hb
        _ ≤ ε * (2 * |x - c|) :=
          mul_le_mul_of_nonneg_left (curve_sub_norm x c) hε.le
        _ = _ := by ring
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hest
    refine ⟨δ, hδ, fun x hx => h ?_⟩
    simpa only [Real.dist_eq] using hx
  have hB : B = 0 := by
    by_contra hb
    let ε := |B| * weight n / 4
    have hε : 0 < ε := div_pos (mul_pos (abs_pos.mpr hb) (weight_pos n)) (by norm_num)
    obtain ⟨δ, hδ, h⟩ := hsmall ε hε
    let t : ℝ := δ / 2
    have ht : 0 < t := by dsimp [t]; positivity
    have htδ : t < δ := by dsimp [t]; linarith
    have hp := h (c + t) (by
      simpa only [show c + t - c = t by ring, abs_of_pos ht] using htδ)
    have hm := h (c - t) (by
      simpa only [show c - t - c = -t by ring, abs_neg, abs_of_pos ht] using htδ)
    let u := (c + t - c) * A + (height (c + t) - height c) * B
    let v := (c - t - c) * A + (height (c - t) - height c) * B
    let d := height (c + t) + height (c - t) - (height c + height c)
    have hu : |u| ≤ 2 * ε * t := by
      simpa only [u, show c + t - c = t by ring, abs_of_pos ht] using hp
    have hv : |v| ≤ 2 * ε * t := by
      simpa only [v, show c - t - c = -t by ring, abs_neg, abs_of_pos ht] using hm
    have huv : u + v = d * B := by
      dsimp only [u, v, d]
      ring
    have hupper : |d * B| ≤ 4 * ε * t := by
      rw [← huv]
      exact (abs_add_le u v).trans (by linarith only [hu, hv])
    have hgap : 2 * weight n * t ≤ d := height_gap n t ht.le
    have hd0 : 0 ≤ d :=
      (mul_nonneg (mul_nonneg (by norm_num) (weight_pos n).le) ht.le).trans hgap
    rw [abs_mul, abs_of_nonneg hd0] at hupper
    have he : 4 * ε * t = weight n * t * |B| := by
      dsimp only [ε]
      ring
    have htwice : 2 * (weight n * t * |B|) ≤ weight n * t * |B| := calc
      _ = (2 * weight n * t) * |B| := by ring
      _ ≤ d * |B| := mul_le_mul_of_nonneg_right hgap (abs_nonneg B)
      _ ≤ _ := hupper.trans_eq he
    have hpos : 0 < weight n * t * |B| :=
      mul_pos (mul_pos (weight_pos n) ht) (abs_pos.mpr hb)
    linarith only [htwice, hpos]
  have hA : A = 0 := by
    by_contra ha
    let ε := |A| / 4
    have hε : 0 < ε := div_pos (abs_pos.mpr ha) (by norm_num)
    obtain ⟨δ, hδ, h⟩ := hsmall ε hε
    let t : ℝ := δ / 2
    have ht : 0 < t := by dsimp [t]; positivity
    have htδ : t < δ := by dsimp [t]; linarith
    have hp := h (c + t) (by
      simpa only [show c + t - c = t by ring, abs_of_pos ht] using htδ)
    have hle : t * |A| ≤ 2 * ε * t := by
      simpa only [hB, mul_zero, add_zero, show c + t - c = t by ring,
        abs_mul, abs_of_pos ht] using hp
    have he : 2 * ε * t = (t * |A|) / 2 := by
      dsimp only [ε]
      ring
    rw [he] at hle
    have hpos : 0 < t * |A| := mul_pos ht (abs_pos.mpr ha)
    linarith only [hle, hpos]
  apply ContinuousLinearMap.ext
  intro v
  change L v = 0
  rw [linear_coordinates]
  change v 0 * A + v 1 * B = 0
  simp only [hA, hB, mul_zero, add_zero]

def region : Set Plane :=
  {p | p 0 ∈ Ioo (-1 : ℝ) 1 ∧ height (p 0) < p 1 ∧ p 1 < 3}

lemma region_open : IsOpen region := by
  have h₀ : Continuous (fun p : Plane => p 0) := continuous_apply 0
  have h₁ : Continuous (fun p : Plane => p 1) := continuous_apply 1
  have hleft : IsOpen ((fun p : Plane => p 0) ⁻¹' Ioo (-1 : ℝ) 1) :=
    isOpen_Ioo.preimage h₀
  have habove : IsOpen {p : Plane | height (p 0) < p 1} :=
    isOpen_lt (continuous_height.comp h₀) h₁
  have hbelow : IsOpen {p : Plane | p 1 < 3} := isOpen_lt h₁ continuous_const
  exact hleft.inter (habove.inter hbelow)

lemma region_bounded : Bornology.IsBounded region := by
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 3)).subset ?_
  intro p hp
  change p 0 ∈ Ioo (-1 : ℝ) 1 ∧ height (p 0) < p 1 ∧ p 1 < 3 at hp
  obtain ⟨hx, hy, htop⟩ := hp
  have h₀ : |p 0| < 1 := abs_lt.mpr hx
  have h₁ : -3 < p 1 := by
    linarith only [h₀, height_abs (p 0), neg_abs_le (height (p 0)), hy]
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
  refine (pi_norm_le_iff_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)).mpr ?_
  intro i
  rcases two_indices i with rfl | rfl
  · rw [Real.norm_eq_abs]
    linarith only [h₀]
  · rw [Real.norm_eq_abs]
    exact (abs_lt.mpr ⟨h₁, htop⟩).le

lemma region_convex : Convex ℝ region := by
  intro p hp q hq a b ha hb hab
  change p 0 ∈ Ioo (-1 : ℝ) 1 ∧ height (p 0) < p 1 ∧ p 1 < 3 at hp
  change q 0 ∈ Ioo (-1 : ℝ) 1 ∧ height (q 0) < q 1 ∧ q 1 < 3 at hq
  obtain ⟨hpx, hpy, hp₃⟩ := hp
  obtain ⟨hqx, hqy, hq₃⟩ := hq
  have hmix {r s u v : ℝ} (hru : r < u) (hsv : s < v) :
      a * r + b * s < a * u + b * v := by
    rcases eq_or_lt_of_le ha with h | h
    · have ha₀ : a = 0 := h.symm
      have hb₀ : 0 < b := by linarith
      simpa only [ha₀, zero_mul, zero_add] using mul_lt_mul_of_pos_left hsv hb₀
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hru h)
        (mul_le_mul_of_nonneg_left hsv.le hb)
  change a * p 0 + b * q 0 ∈ Ioo (-1 : ℝ) 1 ∧
    height (a * p 0 + b * q 0) < a * p 1 + b * q 1 ∧ a * p 1 + b * q 1 < 3
  refine ⟨(convex_Ioo (-1 : ℝ) 1) hpx hqx ha hb hab, ?_, ?_⟩
  · exact (height_convex (p 0) (q 0) a b ha hb hab).trans_lt (hmix hpy hqy)
  · calc
      _ < a * 3 + b * 3 := hmix hp₃ hq₃
      _ = (a + b) * 3 := by ring
      _ = 3 := by rw [hab, one_mul]

lemma curve_frontier (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    curve x ∈ frontier region := by
  have h₁ : |x| < 1 := abs_lt.mpr hx
  have htop : height x < 3 := by
    linarith only [h₁, height_abs x, le_abs_self (height x)]
  let F : ℝ → Plane := fun y => point x y
  have hF : Continuous F :=
    continuous_point (continuous_const : Continuous (fun _ : ℝ => x)) continuous_id
  have hcl : height x ∈ closure (Ioo (height x) 3) := by
    rw [closure_Ioo htop.ne]
    exact ⟨le_rfl, htop.le⟩
  have himg : F '' Ioo (height x) 3 ⊆ region := by
    rintro z ⟨y, hy, rfl⟩
    change point x y 0 ∈ Ioo (-1 : ℝ) 1 ∧
      height (point x y 0) < point x y 1 ∧ point x y 1 < 3
    simpa only [point_zero, point_one] using
      (show x ∈ Ioo (-1 : ℝ) 1 ∧ height x < y ∧ y < 3 from ⟨hx, hy.1, hy.2⟩)
  have hc : curve x ∈ closure region :=
    closure_mono himg (mem_closure_image hF.continuousAt hcl)
  rw [region_open.frontier_eq]
  refine ⟨hc, ?_⟩
  intro hz
  change curve x 0 ∈ Ioo (-1 : ℝ) 1 ∧ height (curve x 0) < curve x 1 ∧
    curve x 1 < 3 at hz
  exact (lt_irrefl (height x)) hz.2.1

lemma pullback_nowhere_dense (M : Set Plane)
    (hM : ∀ p : Plane, p ∈ M →
      ∃ (V : Set Plane) (g : Plane → ℝ),
        IsOpen V ∧ p ∈ V ∧ ContDiffOn ℝ 1 g V ∧
        (∀ z ∈ V, fderiv ℝ g z ≠ 0) ∧ (∀ z ∈ V, z ∈ M ↔ g z = 0)) :
    IsNowhereDense (curve ⁻¹' M) := by
  let S : Set ℝ := curve ⁻¹' M
  change interior (closure S) = ∅
  apply Set.eq_empty_of_subset_empty
  intro x hx
  exfalso
  obtain ⟨y, hy⟩ := (mem_closure_iff.mp (interior_subset hx))
    (interior (closure S)) isOpen_interior hx
  obtain ⟨V, g, hV, hyV, hgd, hreg, heq⟩ := hM (curve y) hy.2
  let D : Set ℝ := curve ⁻¹' V
  have hD : IsOpen D := hV.preimage continuous_curve
  have hcont : ContinuousOn (fun z : ℝ => g (curve z)) D :=
    hgd.continuousOn.comp' continuous_curve.continuousOn (fun _ hz => hz)
  let E : Set ℝ := D ∩ (fun z : ℝ => g (curve z)) ⁻¹' ({0} : Set ℝ)ᶜ
  have hE : IsOpen E :=
    hcont.isOpen_inter_preimage hD isClosed_singleton.isOpen_compl
  have hzero (z : ℝ) (hz : z ∈ closure S) (hzD : z ∈ D) : g (curve z) = 0 := by
    by_contra hn
    have hzE : z ∈ E := ⟨hzD, by
      simpa only [mem_preimage, mem_compl_iff, mem_singleton_iff] using hn⟩
    obtain ⟨q, hq⟩ := (mem_closure_iff.mp hz) E hE hzE
    have hqzero : g (curve q) = 0 := (heq (curve q) hq.1.1).mp hq.2
    have hqne : g (curve q) ≠ 0 := by
      simpa only [mem_preimage, mem_compl_iff, mem_singleton_iff] using hq.1.2
    exact hqne hqzero
  let W : Set ℝ := interior (closure S) ∩ D
  have hW : IsOpen W := isOpen_interior.inter hD
  have hyW : y ∈ W := ⟨hy.1, hyV⟩
  obtain ⟨n, hn⟩ := center_in_open hW hyW
  have hdOn : DifferentiableOn ℝ g V := hgd.differentiableOn one_ne_zero
  have hdAt : DifferentiableAt ℝ g (curve (center n)) :=
    (hdOn _ hn.2).differentiableAt (hV.mem_nhds hn.2)
  have hnear : ∀ᶠ z in 𝓝 (center n), g (curve z) = 0 := by
    filter_upwards [hW.mem_nhds hn] with z hz
    exact hzero z (interior_subset hz.1) hz.2
  exact (hreg _ hn.2) (derivative_zero_at_corner n hdAt.hasFDerivAt
    (hzero _ (interior_subset hn.1) hn.2) hnear)

end MO169237Proof

open MO169237Proof

theorem OMA.solution : type_of% @OMA.S_mo_169237.main := by
  classical
  intro H
  obtain ⟨M, hM, hcover⟩ := H 2 region region_open region_bounded region_convex
  let C : ℕ → Set ℝ := fun i => closure (curve ⁻¹' M i)
  have hdense : Dense (⋂ i, (C i)ᶜ) := by
    refine dense_iInter_of_isOpen_nat (f := fun i => (C i)ᶜ)
      (fun i => isClosed_closure.isOpen_compl) ?_
    intro i x
    have hi : interior (C i) = ∅ := pullback_nowhere_dense (M i) (hM i)
    simp only [closure_compl, hi, compl_empty, mem_univ]
  have hinterval : (Ioo (-1 : ℝ) 1).Nonempty :=
    ⟨0, by norm_num [Set.mem_Ioo]⟩
  obtain ⟨x, hx, hxC⟩ := hdense.inter_open_nonempty _ isOpen_Ioo hinterval
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (curve_frontier x hx))
  have hiC : x ∈ C i := subset_closure (show x ∈ curve ⁻¹' M i from hi)
  have hnot : x ∉ C i := mem_iInter.mp hxC i
  exact hnot hiC
