import OMAStatements.S_mo_497499
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_497499.main := by
  intro M G I _ _ _ _ a s ha hind hs horb
  classical
  refine ⟨fun i f g => ?_, fun c hc i => ?_⟩
  · have hs' : s i = ({((0 : M), a i), (a i, (0 : M))} : Finset (M × M)) := by
      ext ⟨x, y⟩
      rw [hs]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro h
        rcases hind i x y h with rfl | rfl
        · left; simp_all
        · right; simp_all
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    unfold OMA.S_mo_497499.coeffProd
    rw [hs', Finset.sum_pair]
    intro h
    simp only [Prod.mk.injEq] at h
    exact ha i h.2
  · have h1 := hc (fun x => if ∃ u : G, u • a i = x then 1 else 0) ?_
    · rw [Finset.sum_eq_single i] at h1
      · have : ∃ u : G, u • a i = a i := ⟨1, one_smul _ _⟩
        simpa [this] using h1
      · intro j _ hj
        have : ¬ ∃ u : G, u • a i = a j := fun ⟨u, hu⟩ => hj (horb i j u hu).symm
        simp [this]
      · simp
    · intro u x
      simp only
      congr 1
      apply propext
      constructor
      · rintro ⟨v, hv⟩
        exact ⟨u⁻¹ * v, by rw [mul_smul, hv, inv_smul_smul]⟩
      · rintro ⟨v, hv⟩
        exact ⟨u * v, by rw [mul_smul, hv]⟩
