import OMAStatements.S_arxiv_2301_06318
import Mathlib

open OMA.S_arxiv_2301_06318

lemma oma_inv_pos {a : ℝ} (ha : 0 < a) : 0 < a⁻¹ := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hinv : a⁻¹ * a = 1 := by simp [ha0]
  rcases lt_trichotomy 0 a⁻¹ with hpos | hzero | hneg
  · exact hpos
  · exfalso
    have h1 : (0 : ℝ) = 1 :=
      calc (0 : ℝ)
          = 0 * a := (zero_mul a).symm
        _ = a⁻¹ * a := congrArg (fun t => t * a) hzero
        _ = 1 := hinv
    linarith
  · exfalso
    have hm : a⁻¹ * a ≤ 0 * a := mul_le_mul_of_nonneg_right (le_of_lt hneg) (le_of_lt ha)
    rw [hinv, zero_mul] at hm
    linarith

lemma oma_le_div {a b c : ℝ} (hc : 0 < c) (h : c * a ≤ b) : a ≤ b / c := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hcinv : c⁻¹ * c = 1 := by simp [hc0]
  have hcpos : 0 < c⁻¹ := oma_inv_pos hc
  calc a
      = 1 * a := (one_mul a).symm
    _ = (c⁻¹ * c) * a := by rw [hcinv]
    _ = c⁻¹ * (c * a) := mul_assoc c⁻¹ c a
    _ ≤ c⁻¹ * b := mul_le_mul_of_nonneg_left h (le_of_lt hcpos)
    _ = b * c⁻¹ := mul_comm c⁻¹ b
    _ = b / c := (div_eq_mul_inv b c).symm

lemma oma_le_iff_inv_mul_le_one {s ζ : ℝ} (hζ : 0 < ζ) : s ≤ ζ ↔ ζ⁻¹ * s ≤ 1 := by
  have hζ0 : ζ ≠ 0 := ne_of_gt hζ
  have hζ_inv : ζ⁻¹ * ζ = 1 := by simp [hζ0]
  have hζ_mul_inv : ζ * ζ⁻¹ = 1 := by simp [hζ0]
  have hζ_inv_pos : 0 < ζ⁻¹ := oma_inv_pos hζ
  constructor
  · intro hs
    calc ζ⁻¹ * s
        ≤ ζ⁻¹ * ζ := mul_le_mul_of_nonneg_left hs (le_of_lt hζ_inv_pos)
      _ = 1 := hζ_inv
  · intro hs'
    calc s
        = 1 * s := (one_mul s).symm
      _ = (ζ * ζ⁻¹) * s := by rw [hζ_mul_inv]
      _ = ζ * (ζ⁻¹ * s) := mul_assoc ζ ζ⁻¹ s
      _ ≤ ζ * 1 := mul_le_mul_of_nonneg_left hs' (le_of_lt hζ)
      _ = ζ := mul_one ζ

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_06318.main := by
  intro V d x _ E ζ β hζ hβ
  refine ⟨?_, ?_⟩
  · intro u v hadj
    rcases hadj with ⟨_, hle⟩
    have hd : 0 ≤ dist (x u) (x v) := dist_nonneg
    have heu : 0 ≤ |E u| := abs_nonneg (E u)
    have hev : 0 ≤ |E v| := abs_nonneg (E v)
    have heuv : 0 ≤ |E u - E v| := abs_nonneg (E u - E v)
    have hrest_u : 0 ≤ β * (|E v| + |E u - E v|) :=
      mul_nonneg (le_of_lt hβ) (add_nonneg hev heuv)
    have hexp_u : β * (|E u| + |E v| + |E u - E v|) = β * |E u| + β * (|E v| + |E u - E v|) := by
      ring
    have hu_mul : β * |E u| ≤ ζ := by linarith
    have hrest_v : 0 ≤ β * (|E u| + |E u - E v|) :=
      mul_nonneg (le_of_lt hβ) (add_nonneg heu heuv)
    have hexp_v : β * (|E u| + |E v| + |E u - E v|) = β * |E v| + β * (|E u| + |E u - E v|) := by
      ring
    have hv_mul : β * |E v| ≤ ζ := by linarith
    exact ⟨oma_le_div hβ hu_mul, oma_le_div hβ hv_mul⟩
  · intro u v _ _
    dsimp only [adjacent]
    have hζ_inv_pos : 0 < ζ⁻¹ := oma_inv_pos hζ
    have hc_pos : 0 < ζ⁻¹ * β := mul_pos hζ_inv_pos hβ
    have habs : ∀ t : ℝ, |(ζ⁻¹ * β) * t| = (ζ⁻¹ * β) * |t| := by
      intro t
      calc |(ζ⁻¹ * β) * t|
          = |ζ⁻¹ * β| * |t| := abs_mul (ζ⁻¹ * β) t
        _ = (ζ⁻¹ * β) * |t| := by rw [abs_of_pos hc_pos]
    have hdist : dist (ζ⁻¹ • x u) (ζ⁻¹ • x v) = ζ⁻¹ * dist (x u) (x v) :=
      calc dist (ζ⁻¹ • x u) (ζ⁻¹ • x v)
          = ‖ζ⁻¹ • x u - ζ⁻¹ • x v‖ := dist_eq_norm _ _
        _ = ‖ζ⁻¹ • (x u - x v)‖ := by rw [smul_sub]
        _ = ‖ζ⁻¹‖ * ‖x u - x v‖ := norm_smul _ _
        _ = |ζ⁻¹| * ‖x u - x v‖ := by rw [Real.norm_eq_abs]
        _ = ζ⁻¹ * ‖x u - x v‖ := by rw [abs_of_pos hζ_inv_pos]
        _ = ζ⁻¹ * dist (x u) (x v) := by rw [dist_eq_norm]
    have he1 : |β * E u / ζ| = (ζ⁻¹ * β) * |E u| := by
      have h : β * E u / ζ = (ζ⁻¹ * β) * E u := by ring
      rw [h]
      exact habs (E u)
    have he2 : |β * E v / ζ| = (ζ⁻¹ * β) * |E v| := by
      have h : β * E v / ζ = (ζ⁻¹ * β) * E v := by ring
      rw [h]
      exact habs (E v)
    have he3 : |β * E u / ζ - β * E v / ζ| = (ζ⁻¹ * β) * |E u - E v| := by
      have h : β * E u / ζ - β * E v / ζ = (ζ⁻¹ * β) * (E u - E v) := by ring
      rw [h]
      exact habs (E u - E v)
    have hsum :
        dist (ζ⁻¹ • x u) (ζ⁻¹ • x v) +
          1 * (|β * E u / ζ| + |β * E v / ζ| + |β * E u / ζ - β * E v / ζ|) =
        ζ⁻¹ * (dist (x u) (x v) + β * (|E u| + |E v| + |E u - E v|)) := by
      rw [hdist, he1, he2, he3]
      ring
    rw [hsum]
    constructor
    · rintro ⟨huv, hs⟩
      exact ⟨huv, (oma_le_iff_inv_mul_le_one hζ).mp hs⟩
    · rintro ⟨huv, hs'⟩
      exact ⟨huv, (oma_le_iff_inv_mul_le_one hζ).mpr hs'⟩
