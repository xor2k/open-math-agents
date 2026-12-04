import OMAStatements.S_mo_323554
open OMA.S_mo_323554
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323554.main) := by
  intro h
  let a : ℝ → ℝ := fun _ => 1
  let b : ℝ → ℝ := fun x => 1 / (1 + x ^ 2) ^ 2
  have ha : ContDiff ℝ ∞ a := contDiff_const
  have hb : ContDiff ℝ ∞ b := by
    exact contDiff_const.div ((contDiff_const.add (contDiff_id.pow 2)).pow 2)
      (fun x => by positivity)
  have hpos (x : ℝ) : 0 < b x := by
    dsimp [b]
    positivity
  have hb_le (x : ℝ) : b x ≤ 1 := by
    dsimp [b]
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  have hbound : ∃ K : ℝ, ∀ j ≤ (0 : ℕ), ∀ x,
      tensorLength a (j + 2) (tensorDer a 2 j (fun y => a y - b y)) x ≤ K := by
    refine ⟨1, ?_⟩
    intro j hj x
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    simp [tensorDer, tensorLength, a, abs_of_nonneg (sub_nonneg.mpr (hb_le x))]
    linarith [hpos x]
  obtain ⟨C, hC, hpoint, _⟩ :=
    h a b ha hb (fun x => ⟨by norm_num [a], hpos x⟩) 0 hbound
  have hfirst (g : ℝ → ℝ) (x : ℝ) :
      tensorLength g 1 (tensorDer g 0 1 id) x = Real.sqrt (1 / g x) := by
    simp [tensorLength, tensorDer]
  have hx := (hpoint id contDiff_id 1 (by norm_num) (by norm_num) (C + 1)).1
  rw [hfirst, hfirst] at hx
  have hroot (x : ℝ) : Real.sqrt (1 / b x) = 1 + x ^ 2 := by
    have heq : 1 / b x = (1 + x ^ 2) ^ 2 := by
      simp [b, one_div]
    rw [heq, Real.sqrt_sq (by positivity)]
  rw [hroot] at hx
  norm_num [a] at hx
  nlinarith [sq_nonneg C]
