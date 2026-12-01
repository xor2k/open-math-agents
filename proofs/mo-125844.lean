import OMAStatements.S_mo_125844

/-! A zero exponent makes the word constant when the two coefficients are inverse. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_125844.main) := by
  intro bound
  let u := FreeGroup.of (0 : Fin 2)
  let v := FreeGroup.of (1 : Fin 2)
  let a : Fin 2 → FreeGroup (Fin 2) := fun i => if i = 0 then u else u⁻¹
  have hu : u ≠ 1 := FreeGroup.of_ne_one _
  have hv : (1 : FreeGroup (Fin 2)) ≠ v := (FreeGroup.of_ne_one _).symm
  have hconj : u ≠ v⁻¹ * u * v := by
    intro h
    have hword := congrArg FreeGroup.toWord h
    simp only [u, v, FreeGroup.toWord_mul, FreeGroup.toWord_inv, FreeGroup.toWord_of] at hword
    exact (by decide : _ ≠ _) hword
  classical
  have ha : ∀ i, a i ≠ 1 := by
    intro i
    by_cases hi : i = 0
    · simpa [a, hi] using hu
    · simpa [a, hi] using (inv_ne_one.mpr hu)
  have hsol : ∀ x : FreeGroup (Fin 2), ∃ l : ℤ,
      OMA.S_mo_125844.W 1 a u x (fun _ => 0) = u ^ l := by
    intro x
    refine ⟨0, ?_⟩
    simp [OMA.S_mo_125844.W, List.finRange_succ, a, mul_assoc]
  have hinj : Set.InjOn (fun x => x⁻¹ * u * x)
      (↑({1, v} : Finset (FreeGroup (Fin 2))) : Set (FreeGroup (Fin 2))) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact (hconj (by simpa using hxy)).elim
    · exact (hconj (by simpa using hxy.symm)).elim
    · rfl
  have hcard := bound 2 1 (by decide) (by decide) a u (fun _ => 0) ha hu
    {1, v} (fun x _ => hsol x) hinj
  rw [Finset.card_pair_eq_two_iff.mpr hv] at hcard
  exact (by decide : ¬ 2 ≤ 1) hcard
