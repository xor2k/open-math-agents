import OMAStatements.S_mo_84679
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_84679

lemma detUY_sq (P Q N α : ℝ) (hP : 0 < P) (hN : 0 < N) : detUY P Q N α =
    Q * (P + N) * (α - P / (P + N)) ^ 2 + P * N * (P + Q + N) / (P + N) := by
  have : P + N ≠ 0 := by positivity
  unfold detUY
  field_simp
  ring

lemma detUY_pos (P Q N α : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hN : 0 < N) : 0 < detUY P Q N α := by
  rw [detUY_sq P Q N α hP hN]
  positivity

lemma rate_eq (P Q N α : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hN : 0 < N) :
    costaRate P Q N α = (1 / 2 : ℝ) * Real.log (P * (P + Q + N) / detUY P Q N α) := by
  have h := detUY_pos P Q N α hP hQ hN
  have h1 : detUS P Q α = P * Q := by unfold detUS; ring
  have h2 : 0 < P + α ^ 2 * Q := by positivity
  unfold costaRate mutualInfoUY mutualInfoUS
  rw [h1, ← mul_sub, ← Real.log_div (by positivity) (by positivity)]
  congr 2
  field_simp

lemma cap_eq (P Q N : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hN : 0 < N) :
    awgnCapacity P N =
      (1 / 2 : ℝ) * Real.log (P * (P + Q + N) / (P * N * (P + Q + N) / (P + N))) := by
  unfold awgnCapacity
  congr 2
  field_simp
  ring

lemma rate_opt (P Q N : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hN : 0 < N) :
    costaRate P Q N (P / (P + N)) = awgnCapacity P N := by
  rw [rate_eq P Q N _ hP hQ hN, cap_eq P Q N hP hQ hN, detUY_sq P Q N _ hP hN]
  simp

lemma rate_lt (P Q N α : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hN : 0 < N) (h : α ≠ P / (P + N)) :
    costaRate P Q N α < awgnCapacity P N := by
  rw [rate_eq P Q N _ hP hQ hN, cap_eq P Q N hP hQ hN]
  have h0 := detUY_pos P Q N α hP hQ hN
  have h1 : 0 < (α - P / (P + N)) ^ 2 := by
    have := sub_ne_zero.mpr h
    positivity
  have h2 : P * N * (P + Q + N) / (P + N) < detUY P Q N α := by
    rw [detUY_sq P Q N α hP hN]
    have : 0 < Q * (P + N) * (α - P / (P + N)) ^ 2 := by positivity
    linarith
  have h3 : P * (P + Q + N) / detUY P Q N α <
      P * (P + Q + N) / (P * N * (P + Q + N) / (P + N)) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) h2
  have := Real.log_lt_log (by positivity) h3
  linarith

lemma part1 (P Q N : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hN : 0 < N) :
      (∀ α : ℝ,
        detUS P Q α = P * Q ∧
        detUY P Q N α = P * Q * (1 - α) ^ 2 + N * (P + α ^ 2 * Q) ∧
        detUY P Q N α =
          Q * (P + N) * (α - P / (P + N)) ^ 2 + P * N * (P + Q + N) / (P + N) ∧
        costaRate P Q N α =
          (1 / 2 : ℝ) * Real.log (P * (P + Q + N) / detUY P Q N α)) ∧
      costaRate P Q N (P / (P + N)) = awgnCapacity P N ∧
      (∀ α : ℝ, costaRate P Q N α ≤ awgnCapacity P N) ∧
      (∀ α : ℝ, costaRate P Q N α = awgnCapacity P N ↔ α = P / (P + N)) ∧
      (costaRate P Q N 0 = (1 / 2 : ℝ) * Real.log (1 + P / (Q + N)) ∧
       costaRate P Q N 0 < awgnCapacity P N) ∧
      (costaRate P Q N 1 = (1 / 2 : ℝ) * Real.log (P * (P + Q + N) / (N * (P + Q))) ∧
       costaRate P Q N 1 < awgnCapacity P N ∧
       (P < N → P ^ 2 / (N - P) < Q → costaRate P Q N 1 < 0)) := by
  have hd1 : detUY P Q N 1 = N * (P + Q) := by unfold detUY; ring
  have hd0 : detUY P Q N 0 = P * (Q + N) := by unfold detUY; ring
  refine ⟨fun α => ⟨by unfold detUS; ring, by unfold detUY; ring, detUY_sq P Q N α hP hN,
    rate_eq P Q N α hP hQ hN⟩, rate_opt P Q N hP hQ hN, fun α => ?_, fun α => ⟨fun h => ?_, ?_⟩,
    ⟨?_, rate_lt P Q N 0 hP hQ hN (by positivity)⟩, ?_, rate_lt P Q N 1 hP hQ hN ?_, ?_⟩
  · by_cases h : α = P / (P + N)
    · rw [h, rate_opt P Q N hP hQ hN]
    · exact (rate_lt P Q N α hP hQ hN h).le
  · by_contra h'
    exact (rate_lt P Q N α hP hQ hN h').ne h
  · rintro rfl
    exact rate_opt P Q N hP hQ hN
  · rw [rate_eq P Q N _ hP hQ hN, hd0]
    congr 2
    field_simp
    ring
  · rw [rate_eq P Q N _ hP hQ hN, hd1]
  · intro h
    rw [eq_div_iff (by positivity)] at h
    linarith
  · intro h1 h2
    rw [div_lt_iff₀ (by linarith)] at h2
    rw [rate_eq P Q N _ hP hQ hN, hd1]
    have : Real.log (P * (P + Q + N) / (N * (P + Q))) < 0 := by
      apply Real.log_neg (by positivity)
      rw [div_lt_one (by positivity)]
      nlinarith
    linarith

lemma part2a (k n : ℕ) (M : Matrix (Fin k) (Fin n) (ZMod 2)) (D : Finset (Fin n)) :
    IsDirtyPaperWritable M D ↔
      ∀ v : Fin k → ZMod 2, (∀ i : Fin n, i ∉ D → M.vecMul v i = 0) → v = 0 := by
  constructor
  · intro h v hv
    funext j
    obtain ⟨y, hy, hm⟩ := h 0 (Pi.single j 1)
    have h1 : v ⬝ᵥ M.mulVec y = v j := by rw [hm]; simp
    rw [← h1, Matrix.dotProduct_mulVec]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ D
    · simp [hy i hi]
    · simp [hv i hi]
  · intro h s m
    let L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
      (Matrix.of fun i j => if j ∈ D then 0 else M i j).mulVecLin
    have hL : ∀ z, L z = M.mulVec (fun j => if j ∈ D then 0 else z j) := by
      intro z
      funext i
      simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    have htop : LinearMap.range L = ⊤ := by
      by_contra hne
      obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
      apply hf
      have hfv : ∀ w, f w = (fun i => f (Pi.single i 1)) ⬝ᵥ w := by
        intro w
        conv_lhs => rw [pi_eq_sum_univ' w]
        simp [dotProduct, mul_comm]
      have hv := h (fun i => f (Pi.single i 1)) (by
        intro i hi
        have h2 : f (L (Pi.single i 1)) = 0 := hle ⟨_, rfl⟩
        have h3 : (fun j => if j ∈ D then 0 else (Pi.single i 1 : Fin n → ZMod 2) j)
            = Pi.single i 1 := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [hi]
          · simp [hj]
        rw [hL, h3, hfv, Matrix.dotProduct_mulVec] at h2
        simpa using h2)
      refine LinearMap.ext fun w => ?_
      rw [hfv, hv]
      simp
    obtain ⟨z, hz⟩ := LinearMap.range_eq_top.mp htop
      (m - M.mulVec (fun j => if j ∈ D then s j else 0))
    rw [hL] at hz
    refine ⟨(fun j => if j ∈ D then 0 else z j) + (fun j => if j ∈ D then s j else 0), ?_, ?_⟩
    · intro i hi
      simp [hi]
    · rw [Matrix.mulVec_add, hz]
      simp

lemma pc (k : ℕ) (y : Fin (k + 1) → ZMod 2) (r : Fin k) :
    (parityCheck1 k).mulVec y r = y r.castSucc + y (Fin.last k) := by
  simp [parityCheck1, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.castSucc_ne_last]

lemma part2b (k : ℕ) (i₀ : Fin (k + 1)) (b : ZMod 2) (m : Fin k → ZMod 2) :
    ∃! y : Fin (k + 1) → ZMod 2, y i₀ = b ∧ (parityCheck1 k).mulVec y = m := by
  have key : ∀ c : ZMod 2, (parityCheck1 k).mulVec
      (Fin.snoc (α := fun _ => ZMod 2) (fun r => m r - c) c) = m := by
    intro c; funext r; rw [pc]; simp
  have uniq : ∀ y : Fin (k + 1) → ZMod 2, (parityCheck1 k).mulVec y = m →
      ∀ r : Fin k, y r.castSucc = m r - y (Fin.last k) := by
    intro y hy r
    rw [← hy, pc]; ring
  induction i₀ using Fin.lastCases with
  | last =>
    refine ⟨_, ⟨?_, key b⟩, ?_⟩
    · simp
    · rintro y ⟨h1, h2⟩
      funext j
      induction j using Fin.lastCases with
      | last => simp [h1]
      | cast r => simp [uniq y h2 r, h1]
  | cast i =>
    refine ⟨_, ⟨?_, key (m i - b)⟩, ?_⟩
    · simp
    · rintro y ⟨h1, h2⟩
      have h3 : y (Fin.last k) = m i - b := by rw [← h1, uniq y h2 i]; ring
      funext j
      induction j using Fin.lastCases with
      | last => simp [h3]
      | cast r => simp [uniq y h2 r, h3]

lemma cm_bd (Δ t : ℝ) (h : 0 < Δ) : -(Δ / 2) ≤ centeredMod Δ t ∧ centeredMod Δ t < Δ / 2 := by
  unfold centeredMod
  have h1 := mul_le_mul_of_nonneg_left (Int.floor_le (t / Δ + 1 / 2)) h.le
  have h2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (t / Δ + 1 / 2)) h
  have h3 : Δ * (t / Δ + 1 / 2) = t + Δ / 2 := by field_simp
  rw [h3] at h1 h2
  constructor <;> linarith

lemma cm_rec (Δ m s : ℝ) (h : 0 < Δ) (h1 : -(Δ / 2) ≤ m) (h2 : m < Δ / 2) :
    centeredMod Δ (centeredMod Δ (m - s) + s) = m := by
  unfold centeredMod
  generalize ⌊(m - s) / Δ + 1 / 2⌋ = q
  have : ⌊(m - s - Δ * (q : ℝ) + s) / Δ + 1 / 2⌋ = -q := by
    have e : (m - s - Δ * (q : ℝ) + s) / Δ + 1 / 2 = (m + Δ / 2) / Δ - q := by
      field_simp
      ring
    rw [e, Int.floor_eq_iff]
    have a : 0 ≤ (m + Δ / 2) / Δ := div_nonneg (by linarith) h.le
    have b : (m + Δ / 2) / Δ < 1 := by rw [div_lt_one h]; linarith
    push_cast
    constructor <;> linarith
  rw [this]
  push_cast
  ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_84679.main := by
  refine ⟨part1, ⟨part2a, part2b⟩, ?_⟩
  intro Δ h m s h1 h2
  obtain ⟨a, b⟩ := cm_bd Δ (m - s) h
  exact ⟨a, b, abs_le.mpr ⟨a, b.le⟩, cm_rec Δ m s h h1 h2⟩
