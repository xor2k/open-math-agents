import OMAStatements.S_mo_260570

open OMA.S_mo_260570

private lemma circle_sub_neg_surjective : Function.Surjective (fun x : CircleT => x - (-x)) := by
  intro x
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨((r / 2 : ℝ) : CircleT), ?_⟩
  change ((r / 2 : ℝ) : CircleT) - -((r / 2 : ℝ) : CircleT) = (r : CircleT)
  rw [← AddCircle.coe_neg, ← AddCircle.coe_sub, show r / 2 - -(r / 2) = r by ring]

theorem OMA.solution : type_of% @OMA.S_mo_260570.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    change Quotient.mk orbit x = Quotient.mk orbit y ↔ orbit.r x y
    exact ⟨Quotient.exact, Quotient.sound⟩
  · refine ⟨(((1 / 3 : ℝ) : CircleT), 0), ?_⟩
    intro h
    have h₁ := congrArg Prod.fst h
    change ((1 / 3 : ℝ) : CircleT) = -((1 / 3 : ℝ) : CircleT) at h₁
    have h₂ : (↑((1 / 3 : ℝ) - -(1 / 3 : ℝ)) : CircleT) = 0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_neg]
      exact sub_eq_zero.mpr h₁
    let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
    have hmem : (1 / 3 : ℝ) - -(1 / 3 : ℝ) ∈ Set.Ico 0 1 := by
      norm_num [Set.mem_Ico]
    have hz := (AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp h₂
    norm_num at hz
  · rintro ⟨x, y⟩
    obtain ⟨a, ha⟩ := circle_sub_neg_surjective x
    obtain ⟨b, hb⟩ := circle_sub_neg_surjective y
    exact ⟨(a, b), Prod.ext ha hb⟩
  · rintro ⟨B, hB⟩
    have h := hB (1, 0) (0, 1)
    norm_num [theta] at h
    omega
