import OMAStatements.S_arxiv_2407_19999
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_19999.main := by
  intro R M N _ _ _ _ _ _ _ _ _
  ext r
  simp only [OMA.S_arxiv_2407_19999.stableAnnihilator, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, a, b, h⟩
    refine ⟨⟨n, a ∘ₗ LinearMap.inl R M N, LinearMap.fst R M N ∘ₗ b, ?_⟩,
      ⟨n, a ∘ₗ LinearMap.inr R M N, LinearMap.snd R M N ∘ₗ b, ?_⟩⟩
    · intro x
      have := congrArg Prod.fst (h (x, 0))
      simpa using this
    · intro x
      have := congrArg Prod.snd (h (0, x))
      simpa using this
  · rintro ⟨⟨n1, a1, b1, h1⟩, ⟨n2, a2, b2, h2⟩⟩
    let A : M × N →ₗ[R] (Fin (n1 + n2) → R) :=
      { toFun := fun p => Fin.append (a1 p.1) (a2 p.2)
        map_add' := by
          intro p q
          funext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
        map_smul' := by
          intro c p
          funext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp }
    let B : (Fin (n1 + n2) → R) →ₗ[R] M × N :=
      { toFun := fun g => (b1 (fun i => g (Fin.castAdd n2 i)), b2 (fun j => g (Fin.natAdd n1 j)))
        map_add' := fun g g' => Prod.ext (b1.map_add (fun i => g (Fin.castAdd n2 i)) (fun i => g' (Fin.castAdd n2 i))) (b2.map_add (fun j => g (Fin.natAdd n1 j)) (fun j => g' (Fin.natAdd n1 j)))
        map_smul' := fun c g => Prod.ext (b1.map_smul c (fun i => g (Fin.castAdd n2 i))) (b2.map_smul c (fun j => g (Fin.natAdd n1 j))) }
    refine ⟨n1 + n2, A, B, ?_⟩
    intro p
    ext
    · simp [A, B, h1]
    · simp [A, B, h2]
