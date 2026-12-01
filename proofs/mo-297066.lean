import OMAStatements.S_mo_297066

open Set OMA.S_mo_297066

theorem OMA.solution : type_of% @OMA.S_mo_297066.main := by
  let empty : P₁ := ∅
  let point : P₁ := {()}
  refine ⟨{∅, {point}}, {{empty, point}}, {{empty}, {point}}, ?_, ?_, ?_, ?_⟩
  · simp [faceZeroTwo, faceOneTwo, faceZeroOne, image_insert_eq, empty]
  · simp [faceZeroTwo, faceTwoTwo, faceOneOne, image_insert_eq, empty, point, pair_comm]
  · simp [faceTwoTwo, faceOneOne, image_insert_eq, point]
  · rintro ⟨t, -, hy, hz⟩
    -- The singleton of the empty subset must occur in the third face.
    have h : ({empty} : P₂) ∈ faceThreeThree t := by simp [hz]
    obtain ⟨u, hu, h₂⟩ := h
    have h₁ : faceOneTwo u = ({empty, point} : P₂) := by
      have hm : faceOneTwo u ∈ faceTwoThree t := ⟨u, hu, rfl⟩
      simpa [hy] using hm
    have hp : point ∈ faceOneTwo u := by simp [h₁]
    obtain ⟨e, he, he₀⟩ := hp
    have hunit : () ∈ faceZeroOne e := by simp [he₀, point]
    obtain ⟨a, ha, -⟩ := mem_sUnion.mp hunit
    have hm : faceOneOne e ∈ faceTwoTwo u := ⟨e, he, rfl⟩
    have he₁ : faceOneOne e = empty := by simpa [h₂] using hm
    have hunit' : () ∈ faceOneOne e := ⟨a, ha, rfl⟩
    simp [he₁, empty] at hunit'
