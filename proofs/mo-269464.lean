import OMAStatements.S_mo_269464

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_269464.main := by
  constructor
  · intro C D _ _ e
    refine ⟨⟨e.toAdjunction⟩, ?_⟩
    rintro R ⟨adj⟩
    let i := Adjunction.rightAdjointUniq adj e.toAdjunction
    exact ⟨⟨i⟩, ⟨Functor.isoWhiskerLeft e.functor i ≪≫ e.unitIso.symm⟩,
      ⟨Functor.isoWhiskerRight i e.functor ≪≫ e.counitIso⟩⟩
  · intro K X Y _ _ _ E f g
    change (∑ y, (∑ x, E x y * f x) * g y) = ∑ x, f x * ∑ y, E x y * g y
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [mul_assoc, mul_left_comm]
