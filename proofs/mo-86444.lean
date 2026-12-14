import OMAStatements.S_mo_86444
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

open OMA.S_mo_86444 Matrix Filter
open scoped RealInnerProductSpace Topology

namespace OMA.CyclicBounds

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T : E →ₗ[ℝ] E} {u : E} {q : ℝ}

private lemma polar (hs : T.IsSymmetric)
    (hb : ∀ v, ⟪u, v⟫ = 0 → |⟪v, T v⟫| ≤ 2 * Real.sqrt q * ‖v‖ ^ 2)
    {a b : E} (ha : ⟪u, a⟫ = 0) (hb' : ⟪u, b⟫ = 0) :
    ⟪a, T b⟫ ≤ 2 * Real.sqrt q * ‖a‖ * ‖b‖ := by
  by_cases za : a = 0
  · simp [za]
  by_cases zb : b = 0
  · simp [zb]
  have h₁ := (abs_le.mp (hb (‖b‖ • a + ‖a‖ • b) (by
    simp [inner_add_right, real_inner_smul_right, ha, hb']))).2
  have h₂ := (abs_le.mp (hb (‖b‖ • a - ‖a‖ • b) (by
    simp [inner_sub_right, real_inner_smul_right, ha, hb']))).1
  have he : ⟪b, T a⟫ = ⟪a, T b⟫ := (real_inner_comm _ _).trans (hs a b)
  simp only [← real_inner_self_eq_norm_sq, map_add, map_sub, map_smul,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, he] at h₁ h₂
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h₁ h₂
  apply le_of_mul_le_mul_left _ (mul_pos (norm_pos_iff.mpr za) (norm_pos_iff.mpr zb))
  linarith only [h₁, h₂]

private def energy (T : E →ₗ[ℝ] E) (q : ℝ) (a b : E) :=
  ‖a‖ ^ 2 + q * ‖b‖ ^ 2 - ⟪a, T b⟫

private lemma energy_step (T : E →ₗ[ℝ] E) (q c : ℝ) (a b : E) :
    energy T q (T a - c • b) a =
      q * ‖a‖ ^ 2 + c ^ 2 * ‖b‖ ^ 2 - c * ⟪b, T a⟫ := by
  simp only [energy, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm b (T a)]
  ring

private lemma growth (hq : 1 ≤ q) (hs : T.IsSymmetric) (hu : T u = (q + 1) • u)
    (hb : ∀ v, ⟪u, v⟫ = 0 → |⟪v, T v⟫| ≤ 2 * Real.sqrt q * ‖v‖ ^ 2)
    (y : ℕ → E) (hy : ⟪u, y 0⟫ = 0) (h1 : y 1 = T (y 0))
    (h2 : y 2 = T (y 1) - (q + 1) • y 0)
    (hr : ∀ n : ℕ, y (n + 3) = T (y (n + 2)) - q • y (n + 1)) :
    ∀ k : ℕ, 1 ≤ k → ‖y k‖ ≤ 2 * (k : ℝ) * Real.sqrt q ^ k * ‖y 0‖ := by
  have hq0 : 0 ≤ q := by linarith
  have sqr := Real.sq_sqrt hq0
  have ort : ∀ n, ⟪u, y n⟫ = 0 := by
    refine Nat.twoStepInduction hy ?_ ?_
    · rw [h1, ← hs, hu, real_inner_smul_left, hy, mul_zero]
    · intro n hn hm
      cases n with
      | zero => rw [h2, inner_sub_right, ← hs, hu, real_inner_smul_left,
          real_inner_smul_right, hn, hm]; ring
      | succ n => rw [hr, inner_sub_right, ← hs, hu, real_inner_smul_left,
          real_inner_smul_right, hn, hm]; ring
  have bound : ∀ n : ℕ, energy T q (y (n + 1)) (y n) ≤
      (2 * Real.sqrt q ^ (n + 1) * ‖y 0‖) ^ 2 := by
    intro n
    induction n with
    | zero =>
      simp only [energy, h1, real_inner_self_eq_norm_sq, zero_add, pow_one, mul_pow, sqr]
      nlinarith [mul_nonneg hq0 (sq_nonneg ‖y 0‖)]
    | succ n ih =>
      cases n with
      | zero =>
        rw [h2, energy_step, h1, ← hs, real_inner_self_eq_norm_sq]
        change _ ≤ (2 * Real.sqrt q ^ 2 * ‖y 0‖) ^ 2
        rw [sqr]
        have hle : (q + 1) ^ 2 ≤ (2 * q) ^ 2 := by gcongr; linarith
        nlinarith only [mul_le_mul_of_nonneg_right hle (sq_nonneg ‖y 0‖),
          sq_nonneg ‖T (y 0)‖]
      | succ n =>
        rw [hr, energy_step]
        refine le_trans (b := q * energy T q (y (n + 2)) (y (n + 1))) (le_of_eq ?_) ?_
        · unfold energy
          rw [← hs, real_inner_comm (y (n + 2))]
          ring
        · apply (mul_le_mul_of_nonneg_left ih hq0).trans_eq
          rw [pow_succ (Real.sqrt q) (n + 2)]
          simp only [mul_pow, sqr]
          ring
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  induction n with
  | zero =>
    have H := polar hs hb (ort 1) (ort 0)
    rw [← h1, real_inner_self_eq_norm_sq] at H
    simp only [Nat.succ_eq_add_one, zero_add, Nat.cast_one, mul_one, pow_one]
    by_cases hz : y 1 = 0
    · rw [hz, norm_zero]; positivity
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
    nlinarith only [H]
  | succ n ih =>
    have e : (‖y (n + 2)‖ - Real.sqrt q * ‖y (n + 1)‖) ^ 2 ≤
        (2 * Real.sqrt q ^ (n + 2) * ‖y 0‖) ^ 2 := by
      apply le_trans _ (bound (n + 1))
      unfold energy
      rw [sub_sq, mul_pow, sqr]
      linarith only [polar hs hb (ort (n + 2)) (ort (n + 1))]
    have hdiff := le_of_sq_le_sq e (by positivity)
    have hmul := mul_le_mul_of_nonneg_left (ih (by omega)) (Real.sqrt_nonneg q)
    simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at hmul ⊢
    rw [pow_succ (Real.sqrt q) (n + 1)] at hdiff ⊢
    linarith! only [hdiff, hmul]

variable {h l : ℕ} {w : Fin h → ℝ} {A : Matrix (Fin h) (Fin h) ℝ}

private lemma rows (ha : ∀ i, ∑ j, A i j = (l : ℝ) + 1) :
    ∀ k : ℕ, 1 ≤ k → cyclicIsogenyMat l A k *ᵥ (fun _ => (1 : ℝ)) =
      ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)) • (fun _ => (1 : ℝ)) := by
  have H : A *ᵥ (fun _ => (1 : ℝ)) = ((l : ℝ) + 1) • (fun _ => (1 : ℝ)) := by
    ext i
    simp [mulVec, dotProduct, ha]
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | _ | n
    · omega
    · simpa [cyclicIsogenyMat] using H
    · rw [cyclicIsogenyMat, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
        H, mulVec_smul, H]
      ext i
      simp
      ring
    · rw [cyclicIsogenyMat, sub_mulVec, smul_mulVec, ← mulVec_mulVec,
        ih (n + 2) (by omega) (by omega), ih (n + 1) (by omega) (by omega),
        mulVec_smul, H]
      ext i
      simp [pow_succ]
      ring

private def weight (w : Fin h → ℝ) : (Fin h → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin h) where
  toFun x := WithLp.toLp 2 fun i => (Real.sqrt (w i))⁻¹ * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]

private lemma intertwine (hw : ∀ i, 0 < w i) (A : Matrix (Fin h) (Fin h) ℝ)
    (x : Fin h → ℝ) :
    (symmBrandt w A).toEuclideanLin (weight w x) = weight w (A *ᵥ x) := by
  ext i
  change (∑ j, ((Real.sqrt (w i))⁻¹ * A i j * Real.sqrt (w j)) *
    ((Real.sqrt (w j))⁻¹ * x j)) = (Real.sqrt (w i))⁻¹ * ∑ j, A i j * x j
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := (Real.sqrt_pos.mpr (hw j)).ne'
  field_simp

private lemma symmetric (hw : ∀ i, 0 < w i)
    (ha : ∀ i j, (w i)⁻¹ * A i j = (w j)⁻¹ * A j i) :
    (symmBrandt w A).toEuclideanLin.IsSymmetric := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
  ext i j
  simp only [conjTranspose_apply, star_trivial, symmBrandt, of_apply]
  have hi := hw i
  have hj := hw j
  have e := ha j i
  field_simp at e ⊢
  rw [Real.sq_sqrt hi.le, Real.sq_sqrt hj.le]
  linarith

private lemma inner_sum (x y : EuclideanSpace ℝ (Fin h)) :
    ⟪x, y⟫ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

private lemma centered (hw : ∀ i, 0 < w i) (j : Fin h) :
    let u := weight w (fun _ => 1)
    let v := weight w (Pi.single j 1 - eichlerStationary w j • (fun _ => 1))
    ⟪u, v⟫ = 0 ∧ ‖v‖ ≤ (Real.sqrt (w j))⁻¹ := by
  let u := weight w (fun _ => 1)
  let d := weight w (Pi.single j 1)
  let p := eichlerStationary w j
  have hu : ∀ i, u i = (Real.sqrt (w i))⁻¹ := by
    intro i
    change (Real.sqrt (w i))⁻¹ * 1 = _
    rw [mul_one]
  have hsq : ∀ i, u i * u i = (w i)⁻¹ := by
    intro i
    rw [hu, ← mul_inv, Real.mul_self_sqrt (hw i).le]
  have mass : ⟪u, u⟫ = eichlerMass w := by simp only [inner_sum, hsq, eichlerMass]
  have hpos : 0 < eichlerMass w :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (hw i)) ⟨j, Finset.mem_univ _⟩
  have hd : ∀ i, d i = if i = j then u i else 0 := by
    intro i
    change (Real.sqrt (w i))⁻¹ * (Pi.single j (1 : ℝ) : Fin h → ℝ) i = _
    simp [Pi.single_apply, hu]
  have hud : ⟪u, d⟫ = (w j)⁻¹ := by simp [inner_sum, hd, hsq]
  have hdd : ⟪d, d⟫ = u j * u j := by rw [inner_sum]; simp [hd]
  rw [map_sub, map_smul]
  change ⟪u, d - p • u⟫ = 0 ∧ ‖d - p • u‖ ≤ _
  have orth : ⟪u, d - p • u⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hud, mass]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hpos.ne').symm
  refine ⟨orth, le_of_sq_le_sq ?_ (by positivity)⟩
  rw [← hu j, sq (u j), ← hdd, ← real_inner_self_eq_norm_sq]
  have hnon : 0 ≤ ⟪p • u, p • u⟫ := real_inner_self_nonneg
  have he := congrArg (fun t : ℝ => p * t) orth
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm u d] at he hnon ⊢
  linarith only [he, hnon]

private lemma estimate (hl : 2 ≤ l) (hw : ∀ i, 0 < w i)
    (ha : ∀ i, ∑ j, A i j = (l : ℝ) + 1)
    (hbal : ∀ i j, (w i)⁻¹ * A i j = (w j)⁻¹ * A j i)
    (hspec : ∀ v : Fin h → ℝ, (∑ i, (Real.sqrt (w i))⁻¹ * v i = 0) →
      |∑ i, ∑ j, v i * symmBrandt w A i j * v j| ≤
        2 * Real.sqrt (l : ℝ) * ∑ i, (v i) ^ 2)
    (k : ℕ) (hk : 1 ≤ k) (i j : Fin h) :
    |cyclicIsogenyMat l A k i j / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)) -
        eichlerStationary w j| ≤
      Real.sqrt (w i / w j) *
        (2 * (k : ℝ) * Real.sqrt (l : ℝ) ^ k / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1))) := by
  let T := (symmBrandt w A).toEuclideanLin
  let u := weight w (fun _ => 1)
  let x : Fin h → ℝ := Pi.single j 1 - eichlerStationary w j • (fun _ => 1)
  let y (n : ℕ) := weight w (cyclicIsogenyMat l A n *ᵥ x)
  have hy : y 0 = weight w x := by simp [y, cyclicIsogenyMat]
  have hu : T u = ((l : ℝ) + 1) • u := by
    have H := rows ha 1 le_rfl
    simp only [cyclicIsogenyMat, Nat.sub_self, pow_zero, one_mul] at H
    unfold T u
    rw [intertwine hw, H, map_smul]
  have hb : ∀ v, ⟪u, v⟫ = 0 → |⟪v, T v⟫| ≤ 2 * Real.sqrt (l : ℝ) * ‖v‖ ^ 2 := by
    intro v hv
    have hv' : ∑ i, (Real.sqrt (w i))⁻¹ * v i = 0 := by
      simpa [inner_sum, u, weight] using hv
    rw [inner_sum, EuclideanSpace.real_norm_sq_eq]
    change |∑ i, v i * ∑ j, symmBrandt w A i j * v j| ≤ _
    simpa only [Finset.mul_sum, mul_assoc] using hspec v hv'
  have hq : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have hc : ⟪u, weight w x⟫ = 0 ∧ ‖weight w x‖ ≤ (Real.sqrt (w j))⁻¹ := centered hw j
  have H : ‖y k‖ ≤ 2 * (k : ℝ) * Real.sqrt (l : ℝ) ^ k * ‖y 0‖ := by
    refine growth hq (symmetric hw hbal) hu hb y (hy.symm ▸ hc.1) ?_ ?_ ?_ k hk
    · rw [hy]
      exact (intertwine hw A x).symm
    · unfold y
      rw [cyclicIsogenyMat, cyclicIsogenyMat, cyclicIsogenyMat, sub_mulVec,
        smul_mulVec, one_mulVec, ← mulVec_mulVec, map_sub, map_smul, intertwine hw]
    · intro n
      unfold y
      rw [cyclicIsogenyMat, sub_mulVec, smul_mulVec, ← mulVec_mulVec,
        map_sub, map_smul, intertwine hw]
  let D := (l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)
  let B := 2 * (k : ℝ) * Real.sqrt (l : ℝ) ^ k
  have hp : 0 < (l : ℝ) := by linarith
  have hD : 0 < D := by unfold D; positivity
  have hi := Real.sqrt_pos.mpr (hw i)
  have H' : |y k i| ≤ B * (Real.sqrt (w j))⁻¹ := by
    rw [← Real.norm_eq_abs]
    apply (PiLp.norm_apply_le (y k) i).trans
    apply H.trans
    rw [hy]
    exact mul_le_mul_of_nonneg_left hc.2 (by positivity)
  have Hval : y k i = (Real.sqrt (w i))⁻¹ *
      (cyclicIsogenyMat l A k i j - eichlerStationary w j * D) := by
    change (Real.sqrt (w i))⁻¹ * (cyclicIsogenyMat l A k *ᵥ x) i = _
    unfold x
    rw [mulVec_sub, mulVec_single_one, mulVec_smul, rows ha k hk]
    simp [D]
  have e : cyclicIsogenyMat l A k i j / D - eichlerStationary w j =
      Real.sqrt (w i) * y k i / D := by
    rw [Hval, ← mul_assoc, mul_inv_cancel₀ hi.ne', one_mul, sub_div, mul_div_cancel_right₀ _ hD.ne']
  rw [e, abs_div, abs_mul, abs_of_pos hi, abs_of_pos hD, Real.sqrt_div (hw i).le]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H' hi.le) hD.le).trans_eq
  unfold B D
  ring

private lemma decay (hl : 2 ≤ l) :
    Tendsto (fun k : ℕ => 2 * (k : ℝ) * Real.sqrt (l : ℝ) ^ k /
      ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1))) atTop (𝓝 0) := by
  have hl' : 1 < (l : ℝ) := by exact_mod_cast (show 1 < l by omega)
  have hp : 0 < (l : ℝ) := by linarith
  have hr : Real.sqrt (l : ℝ) / l < 1 :=
    (div_lt_one hp).mpr (Real.sqrt_lt_self_iff.mpr hl')
  have H := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (by positivity) hr).const_mul
    (2 * (l : ℝ) / ((l : ℝ) + 1))
  rw [mul_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  simp only [div_pow, Nat.succ_sub_one, pow_succ]
  field_simp

end
end OMA.CyclicBounds

open OMA.CyclicBounds in
theorem OMA.solution : type_of% @OMA.S_mo_86444.main := by
  intro h l hl w hw A ha hbal hspec
  have he := estimate hl hw ha hbal hspec
  refine ⟨?_, he, ?_⟩
  · intro k hk i
    simpa [mulVec, dotProduct] using congrFun (rows ha k hk) i
  · apply eventually_atTop.1
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hm : 0 < eichlerMass w :=
      Finset.sum_pos (fun m _ => inv_pos.mpr (hw m)) ⟨j, Finset.mem_univ _⟩
    have hj : 0 < eichlerStationary w j := div_pos (inv_pos.mpr (hw j)) hm
    have H := (decay hl).const_mul (Real.sqrt (w i / w j))
    rw [mul_zero] at H
    filter_upwards [eventually_ge_atTop 1, H.eventually (gt_mem_nhds hj)] with k hk hb
    have hd := (abs_lt.mp (lt_of_le_of_lt (he k hk i j) hb)).1
    have hp : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
    have hD : 0 < (l : ℝ) ^ (k - 1) * ((l : ℝ) + 1) := by positivity
    apply (div_pos_iff_of_pos_right hD).mp
    linarith only [hd]
