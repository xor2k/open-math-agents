import OMAStatements.S_mo_90966
import Mathlib

/-!
Counterexample in dimension 3: D = {x > 0, x^2 + y^2 < 2 x (1 - z^2)}.
The frontier is the surface {x^2 + y^2 = 2 x (1 - z^2), |z| < 1} together with
the two tips (0, 0, 1) and (0, 0, -1). The surface contains the vertical segment
from (0, 0, -1/2) to (0, 0, 1/2). Charts of the surface: (y, z, F) and (x, z, F).
-/

open scoped ContDiff
open Set

namespace OMA.P_mo_90966
open OMA.S_mo_90966

def mk (a b c : ℝ) : Space 3 := !₂[a, b, c]

lemma mk0 (a b c : ℝ) : mk a b c 0 = a := rfl
lemma mk1 (a b c : ℝ) : mk a b c 1 = b := rfl
lemma mk2 (a b c : ℝ) : mk a b c 2 = c := rfl

lemma ext3 {p q : Space 3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

def F (p : Space 3) : ℝ := (p 0) ^ 2 + (p 1) ^ 2 - 2 * p 0 * (1 - (p 2) ^ 2)
def D : Set (Space 3) := {p | 0 < p 0 ∧ F p < 0}
def C : Set (Space 3) := {p | 0 ≤ p 0 ∧ |p 2| ≤ 1 ∧ F p ≤ 0}
def M : Set (Space 3) := {p | F p = 0 ∧ |p 2| < 1}

lemma hc {n : ℕ} (i : Fin n) : ContDiff ℝ ω (fun p : Space n => p i) :=
  contDiff_euclidean.mp contDiff_id i

lemma hF : ContDiff ℝ ω F := by
  have h0 := hc (n := 3) 0
  have h1 := hc (n := 3) 1
  have h2 := hc (n := 3) 2
  unfold F
  exact ((h0.pow 2).add (h1.pow 2)).sub
    ((contDiff_const.mul h0).mul (contDiff_const.sub (h2.pow 2)))

lemma mk_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b c : E → ℝ}
    {s : Set E} (ha : ContDiffOn ℝ ω a s) (hb : ContDiffOn ℝ ω b s) (hcc : ContDiffOn ℝ ω c s) :
    ContDiffOn ℝ ω (fun x => mk (a x) (b x) (c x)) s := by
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hcc

lemma cs2 (q : Space 3) : q ∈ coordinateSubspace 3 2 ↔ q 2 = 0 := by
  constructor
  · intro h
    exact h 2 (le_refl _)
  · intro h i hi
    fin_cases i
    · simp at hi
    · simp at hi
    · exact h

lemma chart_of (f g : Space 3 → Space 3) (U V : Set (Space 3)) (hU : IsOpen U) (hV : IsOpen V)
    (hfU : MapsTo f U V) (hgV : MapsTo g V U) (hl : ∀ p ∈ U, g (f p) = p)
    (hr : ∀ q ∈ V, f (g q) = q) (hf : ContDiffOn ℝ ω f U) (hg : ContDiffOn ℝ ω g V)
    (hz : ∀ p ∈ U, |p 2| < 1) (hFf : ∀ p, (f p) 2 = F p) :
    ∃ e : OpenPartialHomeomorph (Space 3) (Space 3), e.source = U ∧
      ContDiffOn ℝ ω e e.source ∧ ContDiffOn ℝ ω e.symm e.target ∧
      e '' (M ∩ e.source) = e.target ∩ coordinateSubspace 3 2 := by
  refine ⟨{ toFun := f, invFun := g, source := U, target := V, map_source' := hfU,
            map_target' := hgV, left_inv' := hl, right_inv' := hr, open_source := hU,
            open_target := hV, continuousOn_toFun := hf.continuousOn,
            continuousOn_invFun := hg.continuousOn }, rfl, hf, hg, ?_⟩
  show f '' (M ∩ U) = V ∩ coordinateSubspace 3 2
  ext q
  constructor
  · rintro ⟨p, ⟨hpM, hpU⟩, rfl⟩
    exact ⟨hfU hpU, (cs2 _).mpr (by rw [hFf]; exact hpM.1)⟩
  · rintro ⟨hqV, hq⟩
    refine ⟨g q, ⟨⟨?_, hz _ (hgV hqV)⟩, hgV hqV⟩, hr q hqV⟩
    rw [← hFf, hr q hqV]
    exact (cs2 _).mp hq

lemma abs2_cont : Continuous (fun p : Space 3 => |p 2|) := (hc (n := 3) 2).continuous.abs

/-- Chart solving for the first coordinate. -/
lemma chartA (σ : ℝ) (hσ : σ * σ = 1) :
    ∃ e : OpenPartialHomeomorph (Space 3) (Space 3),
      e.source = {p : Space 3 | |p 2| < 1 ∧ 0 < σ * (p 0 - (1 - (p 2) ^ 2))} ∧
      ContDiffOn ℝ ω e e.source ∧ ContDiffOn ℝ ω e.symm e.target ∧
      e '' (M ∩ e.source) = e.target ∩ coordinateSubspace 3 2 := by
  have h0 := hc (n := 3) 0
  have h1 := hc (n := 3) 1
  have h2 := hc (n := 3) 2
  have hT : ContDiff ℝ ω (fun q : Space 3 => q 2 + (1 - (q 1) ^ 2) ^ 2 - (q 0) ^ 2) :=
    (h2.add ((contDiff_const.sub (h1.pow 2)).pow 2)).sub (h0.pow 2)
  have hS : ContDiff ℝ ω (fun p : Space 3 => σ * (p 0 - (1 - (p 2) ^ 2))) :=
    contDiff_const.mul (h0.sub (contDiff_const.sub (h2.pow 2)))
  refine chart_of (fun p => mk (p 1) (p 2) (F p))
    (fun q => mk (1 - (q 1) ^ 2 + σ * √(q 2 + (1 - (q 1) ^ 2) ^ 2 - (q 0) ^ 2)) (q 0) (q 1))
    {p : Space 3 | |p 2| < 1 ∧ 0 < σ * (p 0 - (1 - (p 2) ^ 2))}
    {q : Space 3 | |q 1| < 1 ∧ 0 < q 2 + (1 - (q 1) ^ 2) ^ 2 - (q 0) ^ 2}
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (isOpen_lt abs2_cont continuous_const).inter (isOpen_lt continuous_const hS.continuous)
  · exact (isOpen_lt h1.continuous.abs continuous_const).inter
      (isOpen_lt continuous_const hT.continuous)
  · rintro p ⟨hp1, hp2⟩
    refine ⟨hp1, ?_⟩
    show 0 < F p + (1 - (p 2) ^ 2) ^ 2 - (p 1) ^ 2
    have h : F p + (1 - (p 2) ^ 2) ^ 2 - (p 1) ^ 2 = (σ * (p 0 - (1 - (p 2) ^ 2))) ^ 2 := by
      unfold F
      linear_combination (-(p 0 - (1 - (p 2) ^ 2)) ^ 2) * hσ
    rw [h]
    exact pow_pos hp2 2
  · rintro q ⟨hq1, hq2⟩
    refine ⟨hq1, ?_⟩
    show 0 < σ * (1 - (q 1) ^ 2 + σ * √(q 2 + (1 - (q 1) ^ 2) ^ 2 - (q 0) ^ 2) - (1 - (q 1) ^ 2))
    have h : σ * (1 - (q 1) ^ 2 + σ * √(q 2 + (1 - (q 1) ^ 2) ^ 2 - (q 0) ^ 2) - (1 - (q 1) ^ 2))
        = √(q 2 + (1 - (q 1) ^ 2) ^ 2 - (q 0) ^ 2) := by
      linear_combination √(q 2 + (1 - (q 1) ^ 2) ^ 2 - (q 0) ^ 2) * hσ
    rw [h]
    exact Real.sqrt_pos.mpr hq2
  · rintro p ⟨hp1, hp2⟩
    have hs : √(F p + (1 - (p 2) ^ 2) ^ 2 - (p 1) ^ 2) = σ * (p 0 - (1 - (p 2) ^ 2)) := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos hp2]
      unfold F
      linear_combination ((p 0 - (1 - (p 2) ^ 2)) ^ 2) * hσ
    apply ext3
    · show 1 - (p 2) ^ 2 + σ * √(F p + (1 - (p 2) ^ 2) ^ 2 - (p 1) ^ 2) = p 0
      rw [hs]
      linear_combination (p 0 - (1 - (p 2) ^ 2)) * hσ
    · rfl
    · rfl
  · rintro q ⟨hq1, hq2⟩
    have hsq := Real.sq_sqrt hq2.le
    apply ext3
    · rfl
    · rfl
    · show F (mk (1 - (q 1) ^ 2 + σ * √(q 2 + (1 - (q 1) ^ 2) ^ 2 - (q 0) ^ 2)) (q 0) (q 1)) = q 2
      unfold F
      rw [mk0, mk1, mk2]
      linear_combination hsq + (√(q 2 + (1 - (q 1) ^ 2) ^ 2 - (q 0) ^ 2)) ^ 2 * hσ
  · exact mk_contDiffOn h1.contDiffOn h2.contDiffOn hF.contDiffOn
  · refine mk_contDiffOn ?_ h0.contDiffOn h1.contDiffOn
    exact (contDiff_const.sub (h1.pow 2)).contDiffOn.add
      (contDiffOn_const.mul (hT.contDiffOn.sqrt (fun q hq => hq.2.ne')))
  · exact fun p hp => hp.1
  · exact fun p => rfl

/-- Chart solving for the second coordinate. -/
lemma chartB (σ : ℝ) (hσ : σ * σ = 1) :
    ∃ e : OpenPartialHomeomorph (Space 3) (Space 3),
      e.source = {p : Space 3 | |p 2| < 1 ∧ 0 < σ * p 1} ∧
      ContDiffOn ℝ ω e e.source ∧ ContDiffOn ℝ ω e.symm e.target ∧
      e '' (M ∩ e.source) = e.target ∩ coordinateSubspace 3 2 := by
  have h0 := hc (n := 3) 0
  have h1 := hc (n := 3) 1
  have h2 := hc (n := 3) 2
  have hT : ContDiff ℝ ω (fun q : Space 3 =>
      q 2 + (1 - (q 1) ^ 2) ^ 2 - (q 0 - (1 - (q 1) ^ 2)) ^ 2) :=
    (h2.add ((contDiff_const.sub (h1.pow 2)).pow 2)).sub
      ((h0.sub (contDiff_const.sub (h1.pow 2))).pow 2)
  have hS : ContDiff ℝ ω (fun p : Space 3 => σ * p 1) := contDiff_const.mul h1
  refine chart_of (fun p => mk (p 0) (p 2) (F p))
    (fun q => mk (q 0) (σ * √(q 2 + (1 - (q 1) ^ 2) ^ 2 - (q 0 - (1 - (q 1) ^ 2)) ^ 2)) (q 1))
    {p : Space 3 | |p 2| < 1 ∧ 0 < σ * p 1}
    {q : Space 3 | |q 1| < 1 ∧ 0 < q 2 + (1 - (q 1) ^ 2) ^ 2 - (q 0 - (1 - (q 1) ^ 2)) ^ 2}
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (isOpen_lt abs2_cont continuous_const).inter (isOpen_lt continuous_const hS.continuous)
  · exact (isOpen_lt h1.continuous.abs continuous_const).inter
      (isOpen_lt continuous_const hT.continuous)
  · rintro p ⟨hp1, hp2⟩
    refine ⟨hp1, ?_⟩
    show 0 < F p + (1 - (p 2) ^ 2) ^ 2 - (p 0 - (1 - (p 2) ^ 2)) ^ 2
    have h : F p + (1 - (p 2) ^ 2) ^ 2 - (p 0 - (1 - (p 2) ^ 2)) ^ 2 = (σ * p 1) ^ 2 := by
      unfold F
      linear_combination (-(p 1) ^ 2) * hσ
    rw [h]
    exact pow_pos hp2 2
  · rintro q ⟨hq1, hq2⟩
    refine ⟨hq1, ?_⟩
    show 0 < σ * (σ * √(q 2 + (1 - (q 1) ^ 2) ^ 2 - (q 0 - (1 - (q 1) ^ 2)) ^ 2))
    have h : σ * (σ * √(q 2 + (1 - (q 1) ^ 2) ^ 2 - (q 0 - (1 - (q 1) ^ 2)) ^ 2))
        = √(q 2 + (1 - (q 1) ^ 2) ^ 2 - (q 0 - (1 - (q 1) ^ 2)) ^ 2) := by
      linear_combination √(q 2 + (1 - (q 1) ^ 2) ^ 2 - (q 0 - (1 - (q 1) ^ 2)) ^ 2) * hσ
    rw [h]
    exact Real.sqrt_pos.mpr hq2
  · rintro p ⟨hp1, hp2⟩
    have hs : √(F p + (1 - (p 2) ^ 2) ^ 2 - (p 0 - (1 - (p 2) ^ 2)) ^ 2) = σ * p 1 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos hp2]
      unfold F
      linear_combination ((p 1) ^ 2) * hσ
    apply ext3
    · rfl
    · show σ * √(F p + (1 - (p 2) ^ 2) ^ 2 - (p 0 - (1 - (p 2) ^ 2)) ^ 2) = p 1
      rw [hs]
      linear_combination (p 1) * hσ
    · rfl
  · rintro q ⟨hq1, hq2⟩
    have hsq := Real.sq_sqrt hq2.le
    apply ext3
    · rfl
    · rfl
    · show F (mk (q 0) (σ * √(q 2 + (1 - (q 1) ^ 2) ^ 2 - (q 0 - (1 - (q 1) ^ 2)) ^ 2)) (q 1))
        = q 2
      unfold F
      rw [mk0, mk1, mk2]
      linear_combination hsq
        + (√(q 2 + (1 - (q 1) ^ 2) ^ 2 - (q 0 - (1 - (q 1) ^ 2)) ^ 2)) ^ 2 * hσ
  · exact mk_contDiffOn h0.contDiffOn h2.contDiffOn hF.contDiffOn
  · refine mk_contDiffOn h0.contDiffOn ?_ h1.contDiffOn
    exact contDiffOn_const.mul (hT.contDiffOn.sqrt (fun q hq => hq.2.ne'))
  · exact fun p hp => hp.1
  · exact fun p => rfl

/-- The parametrization by a disk (or circle) of directions and the height. -/
def φ (q : Space 2 × ℝ) : Space 3 :=
  mk ((1 - q.2 ^ 2) * (1 + q.1 0)) ((1 - q.2 ^ 2) * q.1 1) q.2

lemma φ_cont : Continuous φ := by
  have h0 : ContDiff ℝ ω (fun q : Space 2 × ℝ => q.1 0) := (hc (n := 2) 0).comp contDiff_fst
  have h1 : ContDiff ℝ ω (fun q : Space 2 × ℝ => q.1 1) := (hc (n := 2) 1).comp contDiff_fst
  have h2 : ContDiff ℝ ω (fun q : Space 2 × ℝ => q.2) := contDiff_snd
  have h := mk_contDiffOn (s := univ) (a := fun q : Space 2 × ℝ => (1 - q.2 ^ 2) * (1 + q.1 0))
    (b := fun q : Space 2 × ℝ => (1 - q.2 ^ 2) * q.1 1) (c := fun q : Space 2 × ℝ => q.2)
    ((contDiff_const.sub (h2.pow 2)).mul (contDiff_const.add h0)).contDiffOn
    ((contDiff_const.sub (h2.pow 2)).mul h1).contDiffOn h2.contDiffOn
  exact (contDiffOn_univ.mp h).continuous

lemma nsq (w : Space 2) : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

lemma F_φ (q : Space 2 × ℝ) : F (φ q) = (1 - q.2 ^ 2) ^ 2 * (‖q.1‖ ^ 2 - 1) := by
  rw [nsq]
  unfold F φ
  rw [mk0, mk1, mk2]
  ring

lemma zsq {z : ℝ} (hz : |z| < 1) : 0 < 1 - z ^ 2 := by
  have := abs_lt.mp hz
  nlinarith

lemma φ_surj (p : Space 3) (hz : |p 2| < 1) :
    ∃ w : Space 2, φ (w, p 2) = p ∧ ‖w‖ ^ 2 = 1 + F p / (1 - (p 2) ^ 2) ^ 2 := by
  have hr := zsq hz
  have hr' := hr.ne'
  refine ⟨!₂[p 0 / (1 - (p 2) ^ 2) - 1, p 1 / (1 - (p 2) ^ 2)], ?_, ?_⟩
  · apply ext3
    · show (1 - (p 2) ^ 2) * (1 + (p 0 / (1 - (p 2) ^ 2) - 1)) = p 0
      field_simp
      ring
    · show (1 - (p 2) ^ 2) * (p 1 / (1 - (p 2) ^ 2)) = p 1
      field_simp
    · rfl
  · rw [nsq]
    show (p 0 / (1 - (p 2) ^ 2) - 1) ^ 2 + (p 1 / (1 - (p 2) ^ 2)) ^ 2 = _
    unfold F
    field_simp
    ring

lemma D_eq : D = φ '' (Metric.ball (0 : Space 2) 1 ×ˢ Ioo (-1 : ℝ) 1) := by
  ext p
  constructor
  · rintro ⟨hx, hFp⟩
    have hr : 0 < 1 - (p 2) ^ 2 := by
      unfold F at hFp
      nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have hz : |p 2| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith
    obtain ⟨w, hw, hn⟩ := φ_surj p hz
    refine ⟨(w, p 2), ⟨?_, abs_lt.mp hz⟩, hw⟩
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg w), hn]
    have : F p / (1 - (p 2) ^ 2) ^ 2 < 0 := div_neg_of_neg_of_pos hFp (pow_pos hr 2)
    linarith
  · rintro ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
    have hz' : |z| < 1 := abs_lt.mpr hz
    have hr := zsq hz'
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg w)] at hw
    constructor
    · show 0 < (1 - z ^ 2) * (1 + w 0)
      rw [nsq] at hw
      have : 0 < 1 + w 0 := by nlinarith [sq_nonneg (w 1)]
      exact mul_pos hr this
    · rw [F_φ]
      exact mul_neg_of_pos_of_neg (pow_pos hr 2) (by linarith)

lemma M_eq : M = φ '' (Metric.sphere (0 : Space 2) 1 ×ˢ Ioo (-1 : ℝ) 1) := by
  ext p
  constructor
  · rintro ⟨hFp, hz⟩
    obtain ⟨w, hw, hn⟩ := φ_surj p hz
    refine ⟨(w, p 2), ⟨?_, abs_lt.mp hz⟩, hw⟩
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero, hn, hFp]
    simp
  · rintro ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
    have hz' : |z| < 1 := abs_lt.mpr hz
    rw [mem_sphere_zero_iff_norm] at hw
    refine ⟨?_, hz'⟩
    rw [F_φ]
    show (1 - z ^ 2) ^ 2 * (‖w‖ ^ 2 - 1) = 0
    rw [hw]
    ring

lemma Ioo_conn : IsConnected (Ioo (-1 : ℝ) 1) :=
  (convex_Ioo (-1 : ℝ) 1).isConnected ⟨0, by norm_num⟩

lemma D_conn : IsConnected D := by
  rw [D_eq]
  refine IsConnected.image ?_ _ φ_cont.continuousOn
  exact ((convex_ball (0 : Space 2) 1).isConnected ⟨0, by simp⟩).prod Ioo_conn

lemma M_conn : IsConnected M := by
  rw [M_eq]
  refine IsConnected.image ?_ _ φ_cont.continuousOn
  refine (isConnected_sphere ?_ (0 : Space 2) zero_le_one).prod Ioo_conn
  apply Module.lt_rank_of_lt_finrank
  rw [finrank_euclideanSpace_fin]
  norm_num

lemma D_open : IsOpen D :=
  (isOpen_lt continuous_const (hc (n := 3) 0).continuous).inter
    (isOpen_lt hF.continuous continuous_const)

lemma C_closed : IsClosed C :=
  (isClosed_le continuous_const (hc (n := 3) 0).continuous).inter
    ((isClosed_le abs2_cont continuous_const).inter (isClosed_le hF.continuous continuous_const))

lemma D_sub_C : D ⊆ C := by
  rintro p ⟨hx, hFp⟩
  have hr : 0 < 1 - (p 2) ^ 2 := by
    unfold F at hFp
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  refine ⟨hx.le, ?_, hFp.le⟩
  rw [abs_le]
  constructor <;> nlinarith

lemma path_closure (γ : ℝ → Space 3) (hγ : Continuous γ) (h : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ D) :
    γ 0 ∈ closure D := by
  refine ContinuousWithinAt.mem_closure (s := Ioo (0 : ℝ) 1) hγ.continuousWithinAt ?_ h
  rw [closure_Ioo (by norm_num)]
  simp

lemma mk_cont {a b c : ℝ → ℝ} (ha : ContDiff ℝ ω a) (hb : ContDiff ℝ ω b) (hcc : ContDiff ℝ ω c) :
    Continuous (fun t => mk (a t) (b t) (c t)) :=
  (contDiffOn_univ.mp (mk_contDiffOn (s := univ) ha.contDiffOn hb.contDiffOn
    hcc.contDiffOn)).continuous

lemma C_sub : C ⊆ closure D := by
  rintro p ⟨hx, hz, hFp⟩
  rcases hx.lt_or_eq with hx | hx
  · have hr : 0 < 1 - (p 2) ^ 2 := by
      unfold F at hFp
      nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have key := path_closure
      (fun t => mk (p 0 + t * ((1 - (p 2) ^ 2) - p 0)) (p 1 - t * p 1) (p 2))
      (mk_cont (contDiff_const.add (contDiff_id.mul contDiff_const))
        (contDiff_const.sub (contDiff_id.mul contDiff_const)) contDiff_const) ?_
    · have e : mk (p 0 + 0 * ((1 - (p 2) ^ 2) - p 0)) (p 1 - 0 * p 1) (p 2) = p := by
        apply ext3
        · show p 0 + 0 * ((1 - (p 2) ^ 2) - p 0) = p 0
          ring
        · show p 1 - 0 * p 1 = p 1
          ring
        · rfl
      rw [← e]
      exact key
    · rintro t ⟨ht0, ht1⟩
      constructor
      · show 0 < p 0 + t * ((1 - (p 2) ^ 2) - p 0)
        nlinarith [mul_pos ht0 hr, mul_pos (sub_pos.mpr ht1) hx]
      · have e : F (mk (p 0 + t * ((1 - (p 2) ^ 2) - p 0)) (p 1 - t * p 1) (p 2))
            = (1 - t) ^ 2 * F p - t * (2 - t) * (1 - (p 2) ^ 2) ^ 2 := by
          unfold F
          rw [mk0, mk1, mk2]
          ring
        rw [e]
        have h1 : (1 - t) ^ 2 * F p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hFp
        have h2 : 0 < t * (2 - t) * (1 - (p 2) ^ 2) ^ 2 :=
          mul_pos (mul_pos ht0 (by linarith)) (pow_pos hr 2)
        linarith
  · have hy : p 1 = 0 := by
      unfold F at hFp
      rw [← hx] at hFp
      nlinarith [sq_nonneg (p 1)]
    have hz2 : (p 2) ^ 2 ≤ 1 := by
      have := abs_le.mp hz
      nlinarith
    have key := path_closure (fun s => mk s 0 (p 2 * (1 - s)))
      (mk_cont contDiff_id contDiff_const (contDiff_const.mul (contDiff_const.sub contDiff_id))) ?_
    · have e : mk 0 0 (p 2 * (1 - 0)) = p := by
        apply ext3
        · exact hx
        · exact hy.symm
        · show p 2 * (1 - 0) = p 2
          ring
      rw [← e]
      exact key
    · rintro s ⟨hs0, hs1⟩
      refine ⟨hs0, ?_⟩
      have e : F (mk s 0 (p 2 * (1 - s))) = s * (s - 2 + 2 * ((p 2) ^ 2 * (1 - s) ^ 2)) := by
        unfold F
        rw [mk0, mk1, mk2]
        ring
      rw [e]
      have h1 : (p 2) ^ 2 * (1 - s) ^ 2 ≤ (1 - s) ^ 2 := by nlinarith [sq_nonneg (1 - s)]
      exact mul_neg_of_pos_of_neg hs0 (by nlinarith)

lemma closure_D : closure D = C :=
  Subset.antisymm (closure_minimal D_sub_C C_closed) C_sub

def tP : Space 3 := mk 0 0 1
def tN : Space 3 := mk 0 0 (-1)

lemma frontier_D : frontier D = M ∪ ({tP} ∪ {tN}) := by
  rw [D_open.frontier_eq, closure_D]
  ext p
  constructor
  · rintro ⟨⟨hx, hz, hFp⟩, hnD⟩
    rcases hx.lt_or_eq with hx | hx
    · have hF0 : F p = 0 := by
        by_contra hne
        exact hnD ⟨hx, lt_of_le_of_ne hFp hne⟩
      left
      refine ⟨hF0, ?_⟩
      unfold F at hF0
      have hpos : 0 < 2 * p 0 * (1 - (p 2) ^ 2) := by nlinarith [pow_pos hx 2, sq_nonneg (p 1)]
      have hr : 0 < 1 - (p 2) ^ 2 :=
        (mul_pos_iff_of_pos_left (by linarith : (0 : ℝ) < 2 * p 0)).mp hpos
      rw [abs_lt]
      constructor <;> nlinarith
    · have hy : p 1 = 0 := by
        unfold F at hFp
        rw [← hx] at hFp
        nlinarith [sq_nonneg (p 1)]
      have hF0 : F p = 0 := by
        unfold F
        rw [← hx, hy]
        ring
      rcases hz.lt_or_eq with hz | hz
      · exact Or.inl ⟨hF0, hz⟩
      · right
        rcases abs_eq (zero_le_one' ℝ) |>.mp hz with h | h
        · left
          exact ext3 hx.symm hy h
        · right
          exact ext3 hx.symm hy h
  · rintro (⟨hF0, hz⟩ | hp | hp)
    · have hr := zsq hz
      refine ⟨⟨?_, hz.le, hF0.le⟩, fun h => ?_⟩
      · unfold F at hF0
        by_contra hneg
        push_neg at hneg
        nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), mul_pos (neg_pos.mpr hneg) hr]
      · exact absurd hF0 h.2.ne
    · rw [mem_singleton_iff] at hp
      subst hp
      refine ⟨⟨le_refl _, ?_, ?_⟩, fun h => ?_⟩
      · show |(1 : ℝ)| ≤ 1
        simp
      · show F (mk 0 0 1) ≤ 0
        unfold F
        rw [mk0, mk1, mk2]
        norm_num
      · exact absurd h.1 (lt_irrefl _)
    · rw [mem_singleton_iff] at hp
      subst hp
      refine ⟨⟨le_refl _, ?_, ?_⟩, fun h => ?_⟩
      · show |(-1 : ℝ)| ≤ 1
        simp
      · show F (mk 0 0 (-1)) ≤ 0
        unfold F
        rw [mk0, mk1, mk2]
        norm_num
      · exact absurd h.1 (lt_irrefl _)

lemma D_bdd : Bornology.IsBounded D := by
  refine (Metric.isBounded_closedBall (x := (0 : Space 3)) (r := 3)).subset ?_
  rintro p ⟨hx, hFp⟩
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  rw [Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  unfold F at hFp
  have hr : 0 < 1 - (p 2) ^ 2 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2), mul_pos hx hr,
    mul_nonneg hx.le (sq_nonneg (p 2))]

lemma piece_point (a : Space 3) : IsAnalyticPiece ({a} : Set (Space 3)) 0 := by
  refine ⟨by norm_num, isConnected_singleton, ?_⟩
  intro x hx
  rw [mem_singleton_iff] at hx
  subst hx
  have hf : ContDiff ℝ ω (fun y : Space 3 => y - x) := contDiff_id.sub contDiff_const
  have hg : ContDiff ℝ ω (fun y : Space 3 => y + x) := contDiff_id.add contDiff_const
  refine ⟨{ toFun := fun y => y - x, invFun := fun y => y + x, source := univ, target := univ,
            map_source' := fun _ _ => mem_univ _, map_target' := fun _ _ => mem_univ _,
            left_inv' := fun y _ => sub_add_cancel y x,
            right_inv' := fun y _ => add_sub_cancel_right y x,
            open_source := isOpen_univ, open_target := isOpen_univ,
            continuousOn_toFun := hf.continuous.continuousOn,
            continuousOn_invFun := hg.continuous.continuousOn },
          mem_univ _, hf.contDiffOn, hg.contDiffOn, ?_⟩
  show (fun y : Space 3 => y - x) '' ({x} ∩ univ) = univ ∩ coordinateSubspace 3 0
  ext q
  constructor
  · rintro ⟨p, ⟨hp, -⟩, rfl⟩
    rw [mem_singleton_iff] at hp
    subst hp
    refine ⟨mem_univ _, fun i _ => ?_⟩
    show (p - p) i = 0
    simp
  · rintro ⟨-, hq⟩
    refine ⟨x, ⟨rfl, mem_univ _⟩, ?_⟩
    show x - x = q
    rw [sub_self]
    ext i
    simp [hq i (Nat.zero_le _)]

lemma piece_M : IsAnalyticPiece M 2 := by
  refine ⟨by norm_num, M_conn, ?_⟩
  rintro p ⟨hF0, hz⟩
  have hr := zsq hz
  have key : ∀ (e : OpenPartialHomeomorph (Space 3) (Space 3)) (U : Set (Space 3)),
      (e.source = U ∧ ContDiffOn ℝ ω e e.source ∧ ContDiffOn ℝ ω e.symm e.target ∧
        e '' (M ∩ e.source) = e.target ∩ coordinateSubspace 3 2) → p ∈ U →
      ∃ e : OpenPartialHomeomorph (Space 3) (Space 3),
        p ∈ e.source ∧ ContDiffOn ℝ ω e e.source ∧ ContDiffOn ℝ ω e.symm e.target ∧
        e '' (M ∩ e.source) = e.target ∩ coordinateSubspace 3 2 := by
    rintro e U ⟨h1, h2, h3, h4⟩ hp
    exact ⟨e, h1 ▸ hp, h2, h3, h4⟩
  rcases lt_trichotomy (p 1) 0 with hy | hy | hy
  · obtain ⟨e, he⟩ := chartB (-1) (by norm_num)
    exact key e _ he ⟨hz, by linarith⟩
  · rcases lt_trichotomy (p 0) (1 - (p 2) ^ 2) with hx | hx | hx
    · obtain ⟨e, he⟩ := chartA (-1) (by norm_num)
      exact key e _ he ⟨hz, by linarith⟩
    · exfalso
      unfold F at hF0
      rw [hy, hx] at hF0
      nlinarith
    · obtain ⟨e, he⟩ := chartA 1 (by norm_num)
      exact key e _ he ⟨hz, by linarith⟩
  · obtain ⟨e, he⟩ := chartB 1 (by norm_num)
    exact key e _ he ⟨hz, by linarith⟩

lemma tP_notin : tP ∉ M := fun h => by
  have : |(1 : ℝ)| < 1 := h.2
  simp at this

lemma tN_notin : tN ∉ M := fun h => by
  have : |(-1 : ℝ)| < 1 := h.2
  simp at this

lemma tP_ne_tN : tP ≠ tN := fun h => by
  have : (1 : ℝ) = -1 := congrArg (fun p : Space 3 => p 2) h
  norm_num at this

lemma seg_sub : segment ℝ (mk 0 0 (-1 / 2)) (mk 0 0 (1 / 2)) ⊆ M := by
  rintro w ⟨a, b, ha, hb, hab, rfl⟩
  have e0 : (a • mk 0 0 (-1 / 2) + b • mk 0 0 (1 / 2)) 0 = 0 := by
    show a * 0 + b * 0 = 0
    ring
  have e1 : (a • mk 0 0 (-1 / 2) + b • mk 0 0 (1 / 2)) 1 = 0 := by
    show a * 0 + b * 0 = 0
    ring
  have e2 : (a • mk 0 0 (-1 / 2) + b • mk 0 0 (1 / 2)) 2 = a * (-1 / 2) + b * (1 / 2) := rfl
  constructor
  · unfold F
    rw [e0, e1]
    ring
  · rw [e2, abs_lt]
    constructor <;> linarith

end OMA.P_mo_90966

open OMA.P_mo_90966 OMA.S_mo_90966 in
theorem OMA.solution : type_of% @OMA.S_mo_90966.main := by
  intro h
  refine h 3 3 D ![M, {tP}, {tN}] ![2, 0, 0] 0 D_open D_conn D_bdd ?_ ?_ ?_ rfl ?_
    (mk 0 0 (-1 / 2)) (mk 0 0 (1 / 2)) ?_ seg_sub
  · rw [frontier_D]
    ext p
    simp [Fin.exists_fin_succ]
    tauto
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [tP_notin, tN_notin, tP_ne_tN, tP_ne_tN.symm] at hij ⊢
  · intro i
    fin_cases i
    · exact piece_M
    · exact piece_point tP
    · exact piece_point tN
  · intro i hi
    fin_cases i
    · rfl
    · simp at hi
    · simp at hi
  · intro h2
    have : (-1 / 2 : ℝ) = 1 / 2 := congrArg (fun p : Space 3 => p 2) h2
    norm_num at this
