import OMAStatements.S_mo_404063

open OMA.S_mo_404063

def omaEvenSubgroup : AddSubgroup ℤ where
  carrier := {x | ∃ k : ℤ, x = 2 * k}
  zero_mem' := ⟨0, by ring⟩
  add_mem' := by
    rintro a b ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨k + l, by ring⟩
  neg_mem' := by
    rintro a ⟨k, rfl⟩
    exact ⟨-k, by ring⟩

lemma omaBoundaryEven (X : Sym2) : boundary X ∈ omaEvenSubgroup := by
  have h : X.val 1 0 = X.val 0 1 :=
    congrFun (congrFun X.property (0 : Fin 2)) (1 : Fin 2)
  change ∃ k : ℤ, boundary X = 2 * k
  refine ⟨-X.val 0 1, ?_⟩
  simp [boundary, face, Fin.sum_univ_two, h]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_404063.main := by
  rintro ⟨e⟩
  have hz : (QuotientAddGroup.mk (1 : ℤ) : H1) = 0 :=
    e.injective (Subsingleton.elim _ _)
  have hr : Set.range boundary ⊆ omaEvenSubgroup := by
    rintro _ ⟨X, rfl⟩
    exact omaBoundaryEven X
  have hc : AddSubgroup.closure (Set.range boundary) ≤ omaEvenSubgroup := by
    exact?
  have hm : (1 : ℤ) ∈ AddSubgroup.closure (Set.range boundary) := by
    exact?
  have he : (1 : ℤ) ∈ omaEvenSubgroup := hc hm
  change ∃ k : ℤ, 1 = 2 * k at he
  obtain ⟨k, hk⟩ := he
  omega
