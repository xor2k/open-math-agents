import OMAStatements.S_mo_287127

open OMA.S_mo_287127 Metric Set

theorem OMA.solution : type_of% @OMA.S_mo_287127.main := by
  intro hHausdorff
  let q : ℂ ⊕ OnePoint ℂ → GluedLine := Quot.mk DiskIdentification
  let left : ℂ → GluedLine := fun z => q (.inl z)
  let right : ℂ → GluedLine := fun z => q (.inr (z : OnePoint ℂ))
  have hq : Continuous q := continuous_quot_mk
  have hclosed : IsClosed {z | left z = right z} :=
    isClosed_eq (hq.comp continuous_inl) (hq.comp (continuous_inr.comp OnePoint.continuous_coe))
  have hball : ball (0 : ℂ) 1 ⊆ {z | left z = right z} := by
    intro z hz
    exact Quot.sound (.identify z (mem_ball_zero_iff.mp hz))
  have hone : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball 0 one_ne_zero]
    simp
  have heq : left 1 = right 1 := closure_minimal hball hclosed hone
  -- The left copy of 1 is a singleton quotient class.
  let isLeftOne : GluedLine → Prop :=
    Quot.lift (fun x : ℂ ⊕ OnePoint ℂ => x = Sum.inl (1 : ℂ)) (by
      intro a b hab
      cases hab with
      | identify z hz =>
        have hne : z ≠ 1 := by
          rintro rfl
          simp at hz
        simp [hne])
  have hleft : isLeftOne (left 1) := rfl
  have hright : isLeftOne (right 1) := heq ▸ hleft
  exact Sum.inr_ne_inl hright
