import OMAStatements.S_mo_446319

open OMA.S_mo_446319

namespace OMA.Mo446319

inductive Point where
  | bot
  | x
  | v
  | d
  | y
  | top

def rank : Point → ℕ
  | .bot => 0
  | .x => 1
  | .v => 1
  | .d => 2
  | .y => 2
  | .top => 3

def rel (a b : Point) : Prop := a = b ∨ rank a < rank b

instance : PartialOrder Point where
  le := rel
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    rcases hbc with rfl | hbc
    · exact Or.inr hab
    exact Or.inr (Nat.lt_trans hab hbc)
  le_antisymm a b hab hba := by
    rcases hab with hab | hab
    · exact hab
    rcases hba with hba | hba
    · exact hba.symm
    exact (Nat.lt_asymm hab hba).elim

lemma point_le (a b : Point) : a ≤ b ↔ rel a b := Iff.rfl

def reflect : Point → Point
  | .y => .top
  | .top => .top
  | _ => .d

end OMA.Mo446319

open OMA.Mo446319

theorem OMA.solution : type_of% @OMA.S_mo_446319.main := by
  refine ⟨Point, inferInstance, {d | d = Point.d ∨ d = Point.top}, reflect, ?_, ?_⟩
  · intro a
    refine ⟨?_, ?_, ?_⟩
    · change reflect a = Point.d ∨ reflect a = Point.top
      cases a <;> simp [reflect]
    · cases a <;> simp [point_le, rel, rank, reflect]
    · intro d hd h
      change d = Point.d ∨ d = Point.top at hd
      rcases hd with rfl | rfl <;> cases a <;> simp [point_le, rel, rank, reflect] at h ⊢
  · refine ⟨Point.x, Point.y, by simp [point_le, rel, rank], ?_⟩
    rintro ⟨z, hxz, hzy, hL, hlift⟩
    have hz : z = Point.x := by
      cases z <;> simp [point_le, rel, rank, reflect] at hxz hzy hL ⊢
    subst z
    have hvx := hlift Point.bot Point.v
      (by simp [point_le, rel, rank]) rfl
      (by simp [point_le, rel, rank]) (by simp [point_le, rel, rank])
    simpa [point_le, rel, rank] using hvx
