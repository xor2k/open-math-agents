import OMAStatements.S_mo_460966

theorem OMA.solution : type_of% @OMA.S_mo_460966.main := by
  intro k G H V W _ _ _ _ _ _ _ q hq ρV ρW
  constructor
  · intro f
    exact (hq.forall (p := fun h => ∀ v : V, f (ρV h v) = ρW h (f v))).symm
  · intro S
    exact (hq.forall (p := fun h => ∀ v : V, v ∈ S → ρV h v ∈ S)).symm
