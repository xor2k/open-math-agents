import OMAStatements.S_mo_389425
open OMA.S_mo_389425

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389425.main) := by
  classical
  intro H
  obtain ⟨n, f, g, h⟩ := H (fun p => if p.2 = p.1 then 1 else 0)
  let T : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun a i => ∑ k, f k i * a k
      map_add' := by
        intro a b
        funext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c a
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring }
  have hT : Function.Surjective T := by
    intro z
    refine ⟨fun k => ∑ j : Fin (n + 1), g k j * z j, ?_⟩
    funext i
    change (∑ k : Fin n, f k i * ∑ j : Fin (n + 1), g k j * z j) = z i
    have hh (j : Fin (n + 1)) :
        (∑ k : Fin n, f k i * g k j) = if j = i then 1 else 0 := by
      rw [← h i j]
      change (if (j : ℕ) = (i : ℕ) then (1 : ℝ) else 0) = _
      have he : ((j : ℕ) = (i : ℕ)) ↔ j = i :=
        ⟨Fin.ext, fun e => congrArg Fin.val e⟩
      simp only [he]
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hh, ite_mul, one_mul, zero_mul]
    simp
  have hn : n + 1 ≤ n := by
    simpa using LinearMap.finrank_le_finrank_of_surjective hT
  omega
