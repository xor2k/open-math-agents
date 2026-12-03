import OMAStatements.S_arxiv_2604_04026
import Mathlib

namespace OMA.S_arxiv_2604_04026.Proof

lemma quad_le_max_endpoints {k L U c d : ℝ} (hL : L ≤ k) (hU : k ≤ U) :
    k ^ 2 + c * k + d ≤ max (L ^ 2 + c * L + d) (U ^ 2 + c * U + d) := by
  set M := max (L ^ 2 + c * L + d) (U ^ 2 + c * U + d)
  have hML : 0 ≤ M - (L ^ 2 + c * L + d) := sub_nonneg.mpr (le_max_left _ _)
  have hMU : 0 ≤ M - (U ^ 2 + c * U + d) := sub_nonneg.mpr (le_max_right _ _)
  rcases eq_or_lt_of_le (hL.trans hU) with hLU | hLU
  · have hk : k = L := by linarith
    subst hk
    exact le_max_left _ _
  · have h_id : (U - L) * (M - (k ^ 2 + c * k + d)) =
        (U - k) * (M - (L ^ 2 + c * L + d)) +
        (k - L) * (M - (U ^ 2 + c * U + d)) +
        (U - L) * (k - L) * (U - k) := by ring
    have h1 : 0 ≤ (U - k) * (M - (L ^ 2 + c * L + d)) := mul_nonneg (sub_nonneg.mpr hU) hML
    have h2 : 0 ≤ (k - L) * (M - (U ^ 2 + c * U + d)) := mul_nonneg (sub_nonneg.mpr hL) hMU
    have h3 : 0 ≤ (U - L) * (k - L) * (U - k) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hLU.le) (sub_nonneg.mpr hL)) (sub_nonneg.mpr hU)
    have h_pos : 0 < U - L := sub_pos.mpr hLU
    nlinarith

lemma vertex_P12_P13_negQ {σ s a₁ a₂ a₃ b₂ b₃ : ℝ}
    (hs_nonneg : 0 ≤ s) (hs_sq : s ^ 2 = σ)
    (ha₁0 : 0 ≤ a₁) (ha₁s : a₁ ≤ s)
    (ha₂0 : 0 ≤ a₂) (ha₂s : a₂ ≤ s)
    (ha₃0 : 0 ≤ a₃) (ha₃s : a₃ ≤ s)
    (hb₂_sq : b₂ ^ 2 = σ - a₂ ^ 2) (hb₃_sq : b₃ ^ 2 = σ - a₃ ^ 2) :
    ((a₁ + a₂) ^ 2 + (a₁ + a₃) ^ 2 + (b₂ + b₃) ^ 2) ^ 2 -
      4 * (a₁ + a₂) ^ 2 * (a₁ + a₃) ^ 2 ≤ 1024 * σ ^ 2 / 27 := by
  set P12 := (a₁ + a₂) ^ 2
  set P13 := (a₁ + a₃) ^ 2
  set Q := (b₂ + b₃) ^ 2
  set P12' := (s + a₂) ^ 2
  set P13' := (s + a₃) ^ 2
  set Q' := 4 * σ - 2 * (a₂ ^ 2 + a₃ ^ 2)
  have hP12_le : P12 ≤ P12' := by
    dsimp [P12, P12']
    nlinarith
  have hP13_le : P13 ≤ P13' := by
    dsimp [P13, P13']
    nlinarith
  have hdiff_sq : (P12 - P13) ^ 2 ≤ (P12' - P13') ^ 2 := by
    have h1 : P12 - P13 = (a₂ - a₃) * (2 * a₁ + a₂ + a₃) := by dsimp [P12, P13]; ring
    have h2 : P12' - P13' = (a₂ - a₃) * (2 * s + a₂ + a₃) := by dsimp [P12', P13']; ring
    rw [h1, h2, mul_pow, mul_pow]
    have h3 : (2 * a₁ + a₂ + a₃) ^ 2 ≤ (2 * s + a₂ + a₃) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have hQ_nonneg : 0 ≤ Q := sq_nonneg _
  have hQ_le : Q ≤ Q' := by
    dsimp [Q, Q']
    nlinarith [sq_nonneg (b₂ - b₃)]
  have hP'_nonneg : 0 ≤ P12' + P13' := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h_step1 : (P12 + P13 + Q) ^ 2 - 4 * P12 * P13 ≤
      (P12' - P13') ^ 2 + 2 * Q' * (P12' + P13') + Q' ^ 2 := by
    have h_rew : (P12 + P13 + Q) ^ 2 - 4 * P12 * P13 =
        (P12 - P13) ^ 2 + 2 * Q * (P12 + P13) + Q ^ 2 := by ring
    rw [h_rew]
    have h2Q : 2 * Q * (P12 + P13) ≤ 2 * Q' * (P12' + P13') := by
      have hP_sum : P12 + P13 ≤ P12' + P13' := add_le_add hP12_le hP13_le
      have hP_nonneg : 0 ≤ P12 + P13 := add_nonneg (sq_nonneg _) (sq_nonneg _)
      nlinarith
    have hQ2 : Q ^ 2 ≤ Q' ^ 2 := by nlinarith
    linarith
  set u := a₂ + a₃
  set d := a₂ - a₃
  have h_id1 : (P12' - P13') ^ 2 + 2 * Q' * (P12' + P13') + Q' ^ 2 =
      (4 * s ^ 2 - u ^ 2) * (8 * s ^ 2 + 4 * s * u - d ^ 2) := by
    dsimp [P12', P13', Q', u, d]
    rw [← hs_sq]
    ring
  have hu0 : 0 ≤ u := add_nonneg ha₂0 ha₃0
  have hu2s : u ≤ 2 * s := by dsimp [u]; linarith
  have h4s2 : 0 ≤ 4 * s ^ 2 - u ^ 2 := by nlinarith
  have h_step2 : (4 * s ^ 2 - u ^ 2) * (8 * s ^ 2 + 4 * s * u - d ^ 2) ≤
      4 * s * (2 * s - u) * (2 * s + u) ^ 2 := by
    have h_le : 8 * s ^ 2 + 4 * s * u - d ^ 2 ≤ 8 * s ^ 2 + 4 * s * u := by
      linarith [sq_nonneg d]
    have h_mul := mul_le_mul_of_nonneg_left h_le h4s2
    have h_eq : (4 * s ^ 2 - u ^ 2) * (8 * s ^ 2 + 4 * s * u) =
        4 * s * (2 * s - u) * (2 * s + u) ^ 2 := by ring
    linarith
  have h_step3 : 4 * s * (2 * s - u) * (2 * s + u) ^ 2 ≤ 1024 * s ^ 4 / 27 := by
    have h_id2 : 1024 * s ^ 4 / 27 - 4 * s * (2 * s - u) * (2 * s + u) ^ 2 =
        4 / 27 * s * (3 * u - 2 * s) ^ 2 * (3 * u + 10 * s) := by ring
    have h_pos : 0 ≤ 4 / 27 * s * (3 * u - 2 * s) ^ 2 * (3 * u + 10 * s) := by
      positivity
    linarith
  have hs4 : s ^ 4 = σ ^ 2 := by rw [← hs_sq]; ring
  linarith

end OMA.S_arxiv_2604_04026.Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_04026.main := by
  intro σ hσ a₁ a₂ a₃ k₁ k₂ k₃ ⟨ha₁0, ha₁⟩ ⟨ha₂0, ha₂⟩ ⟨ha₃0, ha₃⟩ ⟨hk₁0, hk₁⟩ ⟨hk₂0, hk₂⟩ ⟨hk₃0, hk₃⟩
  set s := √σ
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg σ
  have hs_sq : s ^ 2 = σ := Real.sq_sqrt hσ.le
  have ha₁_sq : a₁ ^ 2 ≤ σ := by nlinarith
  have ha₂_sq : a₂ ^ 2 ≤ σ := by nlinarith
  have ha₃_sq : a₃ ^ 2 ≤ σ := by nlinarith
  set b₂ := √(σ - a₂ ^ 2)
  set b₃ := √(σ - a₃ ^ 2)
  have hb₂_nonneg : 0 ≤ b₂ := Real.sqrt_nonneg _
  have hb₃_nonneg : 0 ≤ b₃ := Real.sqrt_nonneg _
  have hb₂_sq : b₂ ^ 2 = σ - a₂ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr ha₂_sq)
  have hb₃_sq : b₃ ^ 2 = σ - a₃ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr ha₃_sq)
  set P12 := (a₁ + a₂) ^ 2
  set P13 := (a₁ + a₃) ^ 2
  set P23 := (a₂ + a₃) ^ 2
  set Q := (b₂ + b₃) ^ 2
  have hP12_bound : P12 ≤ 4 * σ := by dsimp [P12]; nlinarith
  have hP13_bound : P13 ≤ 4 * σ := by dsimp [P13]; nlinarith
  have hP23_bound : P23 ≤ 4 * σ := by dsimp [P23]; nlinarith
  have hb₂_le_s : b₂ ≤ s := by nlinarith
  have hb₃_le_s : b₃ ≤ s := by nlinarith
  have hQ_bound : Q ≤ 4 * σ := by dsimp [Q]; nlinarith
  have hP12_0 : 0 ≤ P12 := sq_nonneg _
  have hP13_0 : 0 ≤ P13 := sq_nonneg _
  have hP23_0 : 0 ≤ P23 := sq_nonneg _
  have hQ_0 : 0 ≤ Q := sq_nonneg _
  -- Reduce to 8 vertices via convexity in k₃, k₁, k₂
  suffices h_vert : ∀ x₁ ∈ ({0, P12} : Set ℝ), ∀ x₂ ∈ ({0, P13} : Set ℝ),
      ∀ x₃ ∈ ({-Q, P23} : Set ℝ), (x₁ + x₂ - x₃) ^ 2 - 4 * x₁ * x₂ ≤ 1024 * σ ^ 2 / 27 by
    have step_k3 : (k₁ + k₂ - k₃) ^ 2 - 4 * k₁ * k₂ ≤
        max ((k₁ + k₂ - (-Q)) ^ 2 - 4 * k₁ * k₂) ((k₁ + k₂ - P23) ^ 2 - 4 * k₁ * k₂) := by
      have h_eq : ∀ z : ℝ, (k₁ + k₂ - z) ^ 2 - 4 * k₁ * k₂ =
          z ^ 2 + (-2 * (k₁ + k₂)) * z + (k₁ - k₂) ^ 2 := fun z => by ring
      simp_rw [h_eq]
      exact OMA.S_arxiv_2604_04026.Proof.quad_le_max_endpoints hk₃0 hk₃
    have step_k1 : ∀ z : ℝ, (k₁ + k₂ - z) ^ 2 - 4 * k₁ * k₂ ≤
        max ((0 + k₂ - z) ^ 2 - 4 * 0 * k₂) ((P12 + k₂ - z) ^ 2 - 4 * P12 * k₂) := by
      intro z
      have h_eq : ∀ x : ℝ, (x + k₂ - z) ^ 2 - 4 * x * k₂ =
          x ^ 2 + (-2 * (k₂ + z)) * x + (k₂ - z) ^ 2 := fun x => by ring
      simp_rw [h_eq]
      exact OMA.S_arxiv_2604_04026.Proof.quad_le_max_endpoints hk₁0 hk₁
    have step_k2 : ∀ x z : ℝ, (x + k₂ - z) ^ 2 - 4 * x * k₂ ≤
        max ((x + 0 - z) ^ 2 - 4 * x * 0) ((x + P13 - z) ^ 2 - 4 * x * P13) := by
      intro x z
      have h_eq : ∀ y : ℝ, (x + y - z) ^ 2 - 4 * x * y =
          y ^ 2 + (-2 * (x + z)) * y + (x - z) ^ 2 := fun y => by ring
      simp_rw [h_eq]
      exact OMA.S_arxiv_2604_04026.Proof.quad_le_max_endpoints hk₂0 hk₂
    have h_all : ∀ x₁ ∈ ({0, P12} : Set ℝ), ∀ x₃ ∈ ({-Q, P23} : Set ℝ),
        (x₁ + k₂ - x₃) ^ 2 - 4 * x₁ * k₂ ≤ 1024 * σ ^ 2 / 27 := by
      intro x₁ hx₁ x₃ hx₃
      refine (step_k2 x₁ x₃).trans (max_le ?_ ?_)
      · exact h_vert x₁ hx₁ 0 (by simp) x₃ hx₃
      · exact h_vert x₁ hx₁ P13 (by simp) x₃ hx₃
    have h_k1 : ∀ x₃ ∈ ({-Q, P23} : Set ℝ),
        (k₁ + k₂ - x₃) ^ 2 - 4 * k₁ * k₂ ≤ 1024 * σ ^ 2 / 27 := by
      intro x₃ hx₃
      refine (step_k1 x₃).trans (max_le ?_ ?_)
      · exact h_all 0 (by simp) x₃ hx₃
      · exact h_all P12 (by simp) x₃ hx₃
    have h_final : (k₁ + k₂ - k₃) ^ 2 - 4 * k₁ * k₂ ≤ 1024 * σ ^ 2 / 27 := by
      refine step_k3.trans (max_le ?_ ?_)
      · exact h_k1 (-Q) (by simp)
      · exact h_k1 P23 (by simp)
    linarith
  -- Now prove the 8 vertex cases
  rintro x₁ (rfl | rfl) x₂ (rfl | rfl) x₃ (rfl | rfl)
  · -- (0, 0, -Q)
    nlinarith only [hQ_0, hQ_bound, hσ]
  · -- (0, 0, P23)
    nlinarith only [hP23_0, hP23_bound, hσ]
  · -- (0, P13, -Q)
    have hP13_Q : P13 + Q ≤ 6 * σ := by
      dsimp [P13, Q]
      have h1 : (a₁ + a₃) ^ 2 ≤ (s + a₃) ^ 2 := by nlinarith only [ha₁, ha₁0, ha₃0]
      have h2 : (b₂ + b₃) ^ 2 ≤ (s + b₃) ^ 2 := by nlinarith only [hb₂_le_s, hb₂_nonneg, hb₃_nonneg]
      have h3 : (s + a₃) ^ 2 + (s + b₃) ^ 2 = 3 * σ + 2 * s * (a₃ + b₃) := by
        nlinarith only [hs_sq, hb₃_sq]
      have h4 : 2 * s * (a₃ + b₃) ≤ s ^ 2 + (a₃ + b₃) ^ 2 := by
        nlinarith only [sq_nonneg (s - (a₃ + b₃))]
      have h5 : (a₃ + b₃) ^ 2 ≤ 2 * (a₃ ^ 2 + b₃ ^ 2) := by
        nlinarith only [sq_nonneg (a₃ - b₃)]
      linarith
    nlinarith only [hP13_0, hQ_0, hP13_Q, hσ]
  · -- (0, P13, P23)
    nlinarith only [hP13_0, hP13_bound, hP23_0, hP23_bound, hσ]
  · -- (P12, 0, -Q)
    have hP12_Q : P12 + Q ≤ 6 * σ := by
      dsimp [P12, Q]
      have h1 : (a₁ + a₂) ^ 2 ≤ (s + a₂) ^ 2 := by nlinarith only [ha₁, ha₁0, ha₂0]
      have h2 : (b₂ + b₃) ^ 2 ≤ (b₂ + s) ^ 2 := by nlinarith only [hb₃_le_s, hb₂_nonneg, hb₃_nonneg]
      have h3 : (s + a₂) ^ 2 + (b₂ + s) ^ 2 = 3 * σ + 2 * s * (a₂ + b₂) := by
        nlinarith only [hs_sq, hb₂_sq]
      have h4 : 2 * s * (a₂ + b₂) ≤ s ^ 2 + (a₂ + b₂) ^ 2 := by
        nlinarith only [sq_nonneg (s - (a₂ + b₂))]
      have h5 : (a₂ + b₂) ^ 2 ≤ 2 * (a₂ ^ 2 + b₂ ^ 2) := by
        nlinarith only [sq_nonneg (a₂ - b₂)]
      linarith
    nlinarith only [hP12_0, hQ_0, hP12_Q, hσ]
  · -- (P12, 0, P23)
    nlinarith only [hP12_0, hP12_bound, hP23_0, hP23_bound, hσ]
  · -- (P12, P13, -Q)
    simpa [P12, P13, Q] using
      OMA.S_arxiv_2604_04026.Proof.vertex_P12_P13_negQ hs_nonneg hs_sq
        ha₁0 ha₁ ha₂0 ha₂ ha₃0 ha₃ hb₂_sq hb₃_sq
  · -- (P12, P13, P23)
    have h_heron : (P12 + P13 - P23) ^ 2 - 4 * P12 * P13 =
        -16 * a₁ * a₂ * a₃ * (a₁ + a₂ + a₃) := by
      dsimp [P12, P13, P23]; ring
    have h_nonpos : (P12 + P13 - P23) ^ 2 - 4 * P12 * P13 ≤ 0 := by
      rw [h_heron]
      have : 0 ≤ 16 * a₁ * a₂ * a₃ * (a₁ + a₂ + a₃) := by positivity
      linarith
    have : 0 ≤ 1024 * σ ^ 2 / 27 := by positivity
    linarith
