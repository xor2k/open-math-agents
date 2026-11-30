import OMAStatements.S_mo_437908
import Mathlib

namespace OMA.P_mo_437908

open OMA.S_mo_437908

/-- the quarter turn (x, y) to (-y, x) -/
noncomputable def J : A :=
  (-(ContinuousLinearMap.snd ℂ ℂ ℂ)).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)

lemma J_apply (v : ℂ × ℂ) : J v = (-v.2, v.1) := rfl

/-- the operator x + y J -/
noncomputable def gen (x y : ℂ) : A := x • (1 : A) + y • J

lemma gen_apply (x y : ℂ) (v : ℂ × ℂ) :
    gen x y v = (x * v.1 - y * v.2, x * v.2 + y * v.1) := by
  unfold gen
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, J_apply]
  ext <;> simp <;> ring

lemma gen_mul (x y x' y' : ℂ) :
    gen x y * gen x' y' = gen (x * x' - y * y') (x * y' + y * x') := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.mul_apply, gen_apply, gen_apply, gen_apply]
  ext <;> simp <;> ring

lemma gen_one : gen 1 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [gen_apply]
  ext <;> simp

lemma gen_cont : Continuous (fun p : ℂ × ℂ => gen p.1 p.2) := by
  unfold gen
  fun_prop

/-- the unit x + y J -/
noncomputable def mkU (x y : ℂ) (h : x ^ 2 + y ^ 2 ≠ 0) : Aˣ :=
  ⟨gen x y, gen (x / (x ^ 2 + y ^ 2)) (-y / (x ^ 2 + y ^ 2)), by
    have e1 : x * (x / (x ^ 2 + y ^ 2)) - y * (-y / (x ^ 2 + y ^ 2)) = 1 := by
      have : x * (x / (x ^ 2 + y ^ 2)) - y * (-y / (x ^ 2 + y ^ 2)) =
        (x ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2) := by ring
      rw [this, div_self h]
    have e2 : x * (-y / (x ^ 2 + y ^ 2)) + y * (x / (x ^ 2 + y ^ 2)) = 0 := by ring
    rw [gen_mul, e1, e2, gen_one], by
    have e1 : x / (x ^ 2 + y ^ 2) * x - -y / (x ^ 2 + y ^ 2) * y = 1 := by
      have : x / (x ^ 2 + y ^ 2) * x - -y / (x ^ 2 + y ^ 2) * y =
        (x ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2) := by ring
      rw [this, div_self h]
    have e2 : x / (x ^ 2 + y ^ 2) * y + -y / (x ^ 2 + y ^ 2) * x = 0 := by ring
    rw [gen_mul, e1, e2, gen_one]⟩

lemma mkU_val (x y : ℂ) (h : x ^ 2 + y ^ 2 ≠ 0) : ((mkU x y h : Aˣ) : A) = gen x y := rfl

lemma mkU_inv (x y : ℂ) (h : x ^ 2 + y ^ 2 ≠ 0) :
    ((↑((mkU x y h)⁻¹ : Aˣ)) : A) = gen (x / (x ^ 2 + y ^ 2)) (-y / (x ^ 2 + y ^ 2)) := rfl

/-- the invariant that separates diagonal from antidiagonal -/
noncomputable def Phi (u : Aˣ) : ℝ :=
  ‖((↑(u⁻¹) : A) ((1 : ℂ), (0 : ℂ))).1‖ * ‖((↑(u⁻¹) : A) ((0 : ℂ), (1 : ℂ))).2‖ -
    ‖((↑(u⁻¹) : A) ((0 : ℂ), (1 : ℂ))).1‖ * ‖((↑(u⁻¹) : A) ((1 : ℂ), (0 : ℂ))).2‖

lemma Phi_cont : Continuous Phi := by
  have h : Continuous (fun u : Aˣ => ((↑(u⁻¹) : A))) := Units.continuous_val.comp continuous_inv
  have hv : ∀ v : ℂ × ℂ, Continuous (fun u : Aˣ => (↑(u⁻¹) : A) v) := fun v =>
    (ContinuousLinearMap.apply ℂ (ℂ × ℂ) v).continuous.comp h
  exact (((hv _).fst.norm).mul ((hv _).snd.norm)).sub (((hv _).fst.norm).mul ((hv _).snd.norm))

lemma par (a b : ℂ) (l : ℝ) (ha : ‖a‖ = l) (h1 : ‖a + b‖ ≤ l) (h2 : ‖a - b‖ ≤ l) :
    ‖b‖ = 0 := by
  have p := parallelogram_law_with_norm ℂ a b
  have n1 := norm_nonneg (a + b)
  have n2 := norm_nonneg (a - b)
  have n3 := norm_nonneg b
  rw [ha] at p
  have q1 : ‖a + b‖ ^ 2 ≤ l ^ 2 := by nlinarith
  have q2 : ‖a - b‖ ^ 2 ≤ l ^ 2 := by nlinarith
  have : ‖b‖ ^ 2 ≤ 0 := by nlinarith
  nlinarith

lemma key (P Q : ℂ × ℂ) (l : ℝ) (hl : 0 < l) (h1 : ‖P‖ = l) (h2 : ‖Q‖ = l)
    (h3 : ‖P + Q‖ = l) (h4 : ‖P - Q‖ = l) :
    ‖P.1‖ * ‖Q.2‖ - ‖Q.1‖ * ‖P.2‖ ≠ 0 := by
  rw [Prod.norm_def] at h1 h2 h3 h4
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h3 h4
  have a1 : ‖P.1 + Q.1‖ ≤ l := h3 ▸ le_max_left _ _
  have a2 : ‖P.2 + Q.2‖ ≤ l := h3 ▸ le_max_right _ _
  have a3 : ‖P.1 - Q.1‖ ≤ l := h4 ▸ le_max_left _ _
  have a4 : ‖P.2 - Q.2‖ ≤ l := h4 ▸ le_max_right _ _
  rcases max_choice ‖P.1‖ ‖P.2‖ with hc | hc
  · have hP1 : ‖P.1‖ = l := by rw [← hc]; exact h1
    have hQ1 : ‖Q.1‖ = 0 := par P.1 Q.1 l hP1 a1 a3
    have hQ2 : ‖Q.2‖ = l := by
      rcases max_choice ‖Q.1‖ ‖Q.2‖ with hd | hd
      · rw [hd, hQ1] at h2
        linarith
      · rw [← hd]; exact h2
    have hP2 : ‖P.2‖ = 0 := by
      apply par Q.2 P.2 l hQ2
      · rw [add_comm]; exact a2
      · rw [norm_sub_rev]; exact a4
    rw [hP1, hQ2, hQ1, hP2]
    nlinarith
  · have hP2 : ‖P.2‖ = l := by rw [← hc]; exact h1
    have hQ2 : ‖Q.2‖ = 0 := par P.2 Q.2 l hP2 a2 a4
    have hQ1 : ‖Q.1‖ = l := by
      rcases max_choice ‖Q.1‖ ‖Q.2‖ with hd | hd
      · rw [← hd]; exact h2
      · rw [hd, hQ2] at h2
        linarith
    have hP1 : ‖P.1‖ = 0 := by
      apply par Q.1 P.1 l hQ1
      · rw [add_comm]; exact a1
      · rw [norm_sub_rev]; exact a3
    rw [hP1, hQ2, hQ1, hP2]
    nlinarith

lemma qg_scale (u : Aˣ) (hu : u ∈ quasiUnitary) :
    ∃ l : ℝ, 0 < l ∧ ∀ v : ℂ × ℂ, ‖(↑(u⁻¹) : A) v‖ = l * ‖v‖ := by
  have hiso : Isometry (fun a : A => (↑(u⁻¹) : A) * a * (↑u : A)) := hu
  have hn : ∀ a : A, ‖(↑(u⁻¹) : A) * a * (↑u : A)‖ = ‖a‖ := by
    intro a
    have := hiso.dist_eq a 0
    simpa [dist_eq_norm] using this
  have hr : ∀ v : ℂ × ℂ, ‖(ContinuousLinearMap.fst ℂ ℂ ℂ).comp (↑u : A)‖ * ‖(↑(u⁻¹) : A) v‖ =
      ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ * ‖v‖ := by
    intro v
    have e : (↑(u⁻¹) : A) * ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight v) * (↑u : A) =
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (↑u : A)).smulRight ((↑(u⁻¹) : A) v) := by
      apply ContinuousLinearMap.ext
      intro x
      simp [ContinuousLinearMap.mul_apply]
    have := hn ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight v)
    rw [e, ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply]
      at this
    exact this
  have hφ : 0 < ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ := by
    rw [norm_pos_iff]
    intro h
    have := congrArg (fun f : (ℂ × ℂ) →L[ℂ] ℂ => f ((1 : ℂ), (0 : ℂ))) h
    simp at this
  have h10 := hr ((1 : ℂ), (0 : ℂ))
  have hone : ‖((1 : ℂ), (0 : ℂ))‖ = 1 := by simp [Prod.norm_def]
  rw [hone] at h10
  have hc : 0 < ‖(ContinuousLinearMap.fst ℂ ℂ ℂ).comp (↑u : A)‖ := by
    by_contra hc
    have h0 : ‖(ContinuousLinearMap.fst ℂ ℂ ℂ).comp (↑u : A)‖ = 0 :=
      le_antisymm (not_lt.mp hc) (norm_nonneg _)
    rw [h0, zero_mul] at h10
    linarith
  refine ⟨‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ / ‖(ContinuousLinearMap.fst ℂ ℂ ℂ).comp (↑u : A)‖,
    div_pos hφ hc, fun v => ?_⟩
  have := hr v
  rw [div_mul_eq_mul_div, eq_div_iff hc.ne']
  linarith

lemma qg_of_norm (u : Aˣ) (h1 : ‖(↑u : A)‖ ≤ 1) (h2 : ‖(↑(u⁻¹) : A)‖ ≤ 1) :
    u ∈ quasiUnitary := by
  show Isometry (fun a : A => (↑(u⁻¹) : A) * a * (↑u : A))
  apply Isometry.of_dist_eq
  intro a b
  rw [dist_eq_norm, dist_eq_norm, ← sub_mul, ← mul_sub]
  generalize a - b = c
  have n0 := norm_nonneg c
  have n1 := norm_nonneg (↑u : A)
  have n2 := norm_nonneg (↑(u⁻¹) : A)
  have n3 := norm_nonneg ((↑(u⁻¹) : A) * c * (↑u : A))
  apply le_antisymm
  · calc ‖(↑(u⁻¹) : A) * c * (↑u : A)‖ ≤ ‖(↑(u⁻¹) : A) * c‖ * ‖(↑u : A)‖ := norm_mul_le _ _
      _ ≤ ‖(↑(u⁻¹) : A)‖ * ‖c‖ * ‖(↑u : A)‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) n1
      _ ≤ 1 * ‖c‖ * 1 := by gcongr
      _ = ‖c‖ := by ring
  · have e : c = (↑u : A) * ((↑(u⁻¹) : A) * c * (↑u : A)) * (↑(u⁻¹) : A) := by
      rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
    calc ‖c‖ = ‖(↑u : A) * ((↑(u⁻¹) : A) * c * (↑u : A)) * (↑(u⁻¹) : A)‖ := by rw [← e]
      _ ≤ ‖(↑u : A) * ((↑(u⁻¹) : A) * c * (↑u : A))‖ * ‖(↑(u⁻¹) : A)‖ := norm_mul_le _ _
      _ ≤ ‖(↑u : A)‖ * ‖(↑(u⁻¹) : A) * c * (↑u : A)‖ * ‖(↑(u⁻¹) : A)‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) n2
      _ ≤ 1 * ‖(↑(u⁻¹) : A) * c * (↑u : A)‖ * 1 := by gcongr
      _ = ‖(↑(u⁻¹) : A) * c * (↑u : A)‖ := by ring

lemma gen_norm (y : ℂ) (hy : ‖y‖ = 1) : ‖gen 0 y‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [gen_apply, Prod.norm_def, Prod.norm_def]
  have e1 : ‖0 * v.1 - y * v.2‖ = ‖v.2‖ := by simp [hy]
  have e2 : ‖0 * v.2 + y * v.1‖ = ‖v.1‖ := by simp [hy]
  show max ‖0 * v.1 - y * v.2‖ ‖0 * v.2 + y * v.1‖ ≤ 1 * max ‖v.1‖ ‖v.2‖
  rw [e1, e2, one_mul, max_comm]

lemma hδ (t : ℝ) : ((1 : ℂ) - (t : ℂ)) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
  have h : ((1 : ℝ) - t) ^ 2 + t ^ 2 ≠ 0 := by nlinarith [sq_nonneg (2 * t - 1)]
  exact_mod_cast h

/-- the path of units from the identity to the quarter turn -/
noncomputable def Mp (t : ℝ) : Aˣ := mkU ((1 : ℂ) - (t : ℂ)) (t : ℂ) (hδ t)

lemma Mp_cont : Continuous Mp := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous (fun t : ℝ => gen ((1 : ℂ) - (t : ℂ)) (t : ℂ))
    exact gen_cont.comp (Continuous.prodMk (by fun_prop) Complex.continuous_ofReal)
  · show Continuous (fun t : ℝ =>
      gen (((1 : ℂ) - (t : ℂ)) / (((1 : ℂ) - (t : ℂ)) ^ 2 + (t : ℂ) ^ 2))
        (-(t : ℂ) / (((1 : ℂ) - (t : ℂ)) ^ 2 + (t : ℂ) ^ 2)))
    exact gen_cont.comp (Continuous.prodMk
      (Continuous.div (by fun_prop) (by fun_prop) hδ)
      (Continuous.div (by fun_prop) (by fun_prop) hδ))

lemma Mp_zero : Mp 0 = 1 := by
  apply Units.ext
  show gen ((1 : ℂ) - ((0 : ℝ) : ℂ)) ((0 : ℝ) : ℂ) = 1
  rw [← gen_one]
  congr 1 <;> simp

lemma Mp_one_val : ((Mp 1 : Aˣ) : A) = gen 0 1 := by
  show gen ((1 : ℂ) - ((1 : ℝ) : ℂ)) ((1 : ℝ) : ℂ) = gen 0 1
  congr 1 <;> simp

lemma Mp_one_inv : ((↑((Mp 1)⁻¹ : Aˣ)) : A) = gen 0 (-1) := by
  show gen (((1 : ℂ) - ((1 : ℝ) : ℂ)) / (((1 : ℂ) - ((1 : ℝ) : ℂ)) ^ 2 + ((1 : ℝ) : ℂ) ^ 2))
    (-((1 : ℝ) : ℂ) / (((1 : ℂ) - ((1 : ℝ) : ℂ)) ^ 2 + ((1 : ℝ) : ℂ) ^ 2)) = gen 0 (-1)
  congr 1 <;> simp

lemma Mp_one_mem : Mp 1 ∈ quasiUnitary := by
  apply qg_of_norm
  · rw [Mp_one_val]
    exact gen_norm 1 (by simp)
  · rw [Mp_one_inv]
    exact gen_norm (-1) (by simp)

lemma one_mem : (1 : Aˣ) ∈ quasiUnitary := by
  apply qg_of_norm
  · exact ContinuousLinearMap.norm_id_le
  · rw [inv_one]
    exact ContinuousLinearMap.norm_id_le

lemma Phi_one : Phi 1 = 1 := by
  unfold Phi
  simp

lemma Phi_Mp_one : Phi (Mp 1) = -1 := by
  unfold Phi
  rw [Mp_one_inv]
  simp [gen_apply]

end OMA.P_mo_437908

open OMA.P_mo_437908 OMA.S_mo_437908 in
theorem OMA.solution : type_of% @OMA.S_mo_437908.main := by
  rintro ⟨H, h0, h1, h2⟩
  have hγ : Continuous (fun t : ℝ => Phi (H (1, Mp t))) :=
    Phi_cont.comp (H.continuous.comp (Continuous.prodMk continuous_const Mp_cont))
  have g0 : Phi (H (1, Mp 0)) = 1 := by
    rw [Mp_zero, h2 1 1 one_mem, Phi_one]
  have g1 : Phi (H (1, Mp 1)) = -1 := by
    rw [h2 1 (Mp 1) Mp_one_mem, Phi_Mp_one]
  have hmem : (0 : ℝ) ∈ Set.Icc (Phi (H (1, Mp 1))) (Phi (H (1, Mp 0))) := by
    rw [g0, g1]
    constructor <;> norm_num
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hγ.continuousOn hmem
  obtain ⟨l, hl, hs⟩ := qg_scale _ (h1 (Mp t))
  have e10 : ‖((1 : ℂ), (0 : ℂ))‖ = 1 := by simp [Prod.norm_def]
  have e01 : ‖((0 : ℂ), (1 : ℂ))‖ = 1 := by simp [Prod.norm_def]
  have e11 : ‖((1 : ℂ), (0 : ℂ)) + ((0 : ℂ), (1 : ℂ))‖ = 1 := by simp [Prod.norm_def]
  have e1m : ‖((1 : ℂ), (0 : ℂ)) - ((0 : ℂ), (1 : ℂ))‖ = 1 := by simp [Prod.norm_def]
  refine key _ _ l hl ?_ ?_ ?_ ?_ ht
  · rw [hs, e10, mul_one]
  · rw [hs, e01, mul_one]
  · rw [← map_add, hs, e11, mul_one]
  · rw [← map_sub, hs, e1m, mul_one]
