import OMAStatements.S_mo_457497

open OMA.S_mo_457497

private lemma card_le_two_of_valid (s : Finset (Fin 2 → Bool)) (hs : valid s) :
    s.card ≤ 2 := by
  have hinj : Set.InjOn (fun u : Fin 2 → Bool => xor (u 0) (u 1)) s := by
    intro u hu v hv huv
    by_contra hne
    have hdist := (hs u hu v hv hne).2
    have h01 : (u 0 == v 0) = (u 1 == v 1) := by
      cases hu0 : u 0 <;> cases hu1 : u 1 <;> cases hv0 : v 0 <;> cases hv1 : v 1 <;>
        simp_all
    have hcard : distance u v = 2 := by
      have h0 : u 0 ≠ v 0 := by
        intro h
        have h1 : u 1 = v 1 := by
          simpa [h] using h01
        apply hne
        ext i
        fin_cases i <;> assumption
      have h1 : u 1 ≠ v 1 := by
        intro h
        have h0' : u 0 = v 0 := by
          simpa [h] using h01
        exact h0 h0'
      have huniv : (Finset.univ.filter fun i : Fin 2 => u i ≠ v i) = Finset.univ := by
        ext i
        fin_cases i <;> simp [h0, h1]
      simp [distance, huniv]
    omega
  calc
    s.card ≤ (Finset.univ : Finset Bool).card :=
      Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
    _ = 2 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_457497.main := by
  refine ⟨card_le_two_of_valid, ?_⟩
  refine ⟨{fun _ => false, fun i => decide (i = 0)}, ?_, ?_⟩
  · intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · have hd : distance (fun _ => false) (fun i => decide (i = 0)) = 1 := by
        decide
      omega
    · have hd : distance (fun i => decide (i = 0)) (fun _ => false) = 1 := by
        decide
      omega
    · exact (huv rfl).elim
  · decide
