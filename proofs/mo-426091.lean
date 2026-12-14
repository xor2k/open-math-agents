import OMAStatements.S_mo_426091

namespace OMA.S_mo_426091.Disproof

private theorem nonempty_latticeOps {K : Type*} [CommRing K] (r : FieldOrder K) :
    Nonempty (LatticeOps r) := by
  classical
  refine ⟨⟨fun a b => if r.lt a b then a else b,
    fun a b => if r.lt a b then b else a, ?_, ?_⟩⟩
  · intro a b z
    by_cases h : r.lt a b <;> simp only [h, ↓reduceIte, FieldOrder.le]
    · constructor
      · intro hza
        exact ⟨hza, fun hbz => hza (r.trans h hbz)⟩
      · exact And.left
    · constructor
      · intro hzb
        exact ⟨fun haz => (r.cotrans haz b).elim h hzb, hzb⟩
      · exact And.right
  · intro a b z
    by_cases h : r.lt a b <;> simp only [h, ↓reduceIte, FieldOrder.le]
    · constructor
      · intro hbz
        exact ⟨fun hza => hbz (r.trans hza h), hbz⟩
      · exact And.right
    · constructor
      · intro haz
        exact ⟨haz, fun hzb => (r.cotrans hzb a).elim haz h⟩
      · exact And.left

private def ratFieldOrder : FieldOrder ℚ where
  lt := (· < ·)
  irrefl := lt_irrefl
  trans := lt_trans
  cotrans := fun {a b} hab x => (lt_or_ge a x).imp_right fun h => lt_of_le_of_lt h hab
  tight h1 h2 := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
  zero_lt_one := zero_lt_one
  add_pos := add_pos
  mul_pos := mul_pos
  inverse a ha := ⟨a⁻¹, mul_inv_cancel₀ (ha.elim ne_of_lt ne_of_gt)⟩

end OMA.S_mo_426091.Disproof

open OMA.S_mo_426091.Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426091.main) := by
  intro hmain
  obtain ⟨s, _, _, hns⟩ := hmain.1 ℚ ratFieldOrder (nonempty_latticeOps _)
  exact hns (nonempty_latticeOps s)
