import OMAStatements.S_mo_249566

namespace OMA.mo_249566

open OMA.S_mo_249566

private lemma main_part1 :
    ∀ x y F G : ℝ, 0 < x → 0 < y → 0 < F → 0 < G →
      ((F ^ 2 = x ^ 2 * (2 * F + G) ∧ G ^ 2 = y ^ 2 * G) ↔
        (G = y ^ 2 ∧ F = fSol (x, y))) := by
  intro x y F G hx hy hF hG
  have hG_eq : G ^ 2 = y ^ 2 * G ↔ G = y ^ 2 := by
    constructor
    · intro h
      have : G * (G - y ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · linarith
    · intro h
      subst h
      ring
  rw [hG_eq]
  constructor
  · rintro ⟨hF_eq, rfl⟩
    refine ⟨rfl, ?_⟩
    have hs_nonneg : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    have hsq : (F - x ^ 2) ^ 2 = (x * Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 := by
      calc (F - x ^ 2) ^ 2 = F ^ 2 - 2 * x ^ 2 * F + x ^ 4 := by ring
        _ = x ^ 2 * (x ^ 2 + y ^ 2) := by linarith
        _ = x ^ 2 * (Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 := by rw [Real.sq_sqrt hs_nonneg]
        _ = (x * Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 := by ring
    have h_or := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    rcases h_or with h_pos | h_neg
    · unfold fSol
      dsimp only
      linarith
    · exfalso
      have h_lt : x ^ 2 < x * Real.sqrt (x ^ 2 + y ^ 2) := by
        have h1 : x < Real.sqrt (x ^ 2 + y ^ 2) :=
          Real.lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos hy])
        nlinarith
      linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, rfl⟩
    have hs_nonneg : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    unfold fSol
    dsimp only
    have hsq : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hs_nonneg
    nlinarith [sq_nonneg x, sq_nonneg y]

private lemma main_part2 :
    ¬ QuasiconcaveOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) fSol := by
  intro hqc
  have hconv : Convex ℝ {p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) | (2 : ℝ) ≤ fSol p} :=
    hqc 2
  let p₁ : ℝ × ℝ := (1, 1 / 10)
  let p₂ : ℝ × ℝ := (4 / 5, 3 / 2)
  have hp₁_mem : p₁ ∈ {p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) | (2 : ℝ) ≤ fSol p} := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    unfold fSol
    dsimp only [p₁]
    have h1 : (1 : ℝ) ≤ Real.sqrt ((1 : ℝ) ^ 2 + (1 / 10 : ℝ) ^ 2) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hp₂_mem : p₂ ∈ {p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) | (2 : ℝ) ≤ fSol p} := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    unfold fSol
    dsimp only [p₂]
    have hsq : Real.sqrt ((4 / 5 : ℝ) ^ 2 + (3 / 2 : ℝ) ^ 2) = 17 / 10 := by
      rw [show (4 / 5 : ℝ) ^ 2 + (3 / 2 : ℝ) ^ 2 = (17 / 10 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hsq]
    norm_num
  have hmid := hconv hp₁_mem hp₂_mem (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hmid_val : (2 : ℝ) ≤ fSol ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) := hmid.2
  have hmid_eq : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = (9 / 10, 4 / 5) := by
    ext <;> dsimp [p₁, p₂] <;> norm_num
  rw [hmid_eq] at hmid_val
  unfold fSol at hmid_val
  dsimp only at hmid_val
  have hlt : Real.sqrt ((9 / 10 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2) < 121 / 100 := by
    rw [show (121 / 100 : ℝ) = Real.sqrt ((121 / 100 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end OMA.mo_249566

theorem OMA.solution : type_of% @OMA.S_mo_249566.main :=
  ⟨OMA.mo_249566.main_part1, OMA.mo_249566.main_part2⟩
