import OMAStatements.S_mo_22687

open OMA.S_mo_22687

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_22687.main) := by
  intro h
  have hderiv (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hlower : ∃ m : ℝ, ∀ x : ℝ, m ≤ x ^ 2 :=
    ⟨0, fun x => sq_nonneg x⟩
  have hlip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ, |2 * x - 2 * y| ≤ L * |x - y| := by
    refine ⟨2, by norm_num, ?_⟩
    intro x y
    rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul]
    norm_num
  have hw :
      StrongWolfe (fun x : ℝ => x ^ 2) (fun x : ℝ => 2 * x)
        (1 / 4) (3 / 4) 1 (-(2 * 1)) (1 / 4) := by
    norm_num [StrongWolfe]
  have hresult :=
    h (fun x : ℝ => x ^ 2) (fun x : ℝ => 2 * x) hderiv hlower hlip
      (1 / 4) (3 / 4) 1 (1 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hw (-(1 / 2))
  dsimp only at hresult
  rcases hresult with hzero | ⟨a, _, hden⟩
  · norm_num at hzero
  · norm_num at hden
