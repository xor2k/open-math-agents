import OMAStatements.S_mo_320840

open OMA.S_mo_320840

theorem OMA.solution : type_of% @OMA.S_mo_320840.main := by
  intro n A hdiag O horbit i j
  let reflect := simpleReflection A i
  have involutive : Function.Involutive reflect := by
    intro x
    funext k
    simp only [reflect, simpleReflection, hdiag i]
    ring
  have mem_reflect (x) (hx : x ∈ O i) : reflect x ∈ O i := by
    change x ∈ (O i : Set _) at hx
    change reflect x ∈ (O i : Set _)
    rw [horbit i] at hx ⊢
    exact Relation.ReflTransGen.tail hx ⟨i, rfl⟩
  have reindex : (∑ x ∈ O i, reflect x i * reflect x j) = ∑ x ∈ O i, x i * x j :=
    Finset.sum_nbij' reflect reflect mem_reflect mem_reflect
      (fun x _ => involutive x) (fun x _ => involutive x) (fun _ _ => rfl)
  have mixed_moment :
      (∑ x ∈ O i, x i * x j) =
        A i j * (∑ x ∈ O i, (x i)^2) - ∑ x ∈ O i, x i * x j := by
    calc
      _ = ∑ x ∈ O i, reflect x i * reflect x j := reindex.symm
      _ = _ := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x _
        simp only [reflect, simpleReflection, hdiag i]
        ring
  let weight : Fin n → ℚ := Pi.single i 1
  have mem_weight : weight ∈ O i := by
    change weight ∈ (O i : Set _)
    rw [horbit i]
    exact Relation.ReflTransGen.refl
  have pos_denominator : 0 < ∑ x ∈ O i, (x i)^2 :=
    Finset.sum_pos' (fun x _ => sq_nonneg (x i)) ⟨weight, mem_weight, by simp [weight]⟩
  exact (eq_div_iff pos_denominator.ne').2 (by linarith only [mixed_moment])
