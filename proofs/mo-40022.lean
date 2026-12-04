import OMAStatements.S_mo_40022
open OMA.S_mo_40022

lemma tables_eq_of_operations {n : ℕ} {a b : Tables n}
    (ha : IsDioid a) (hb : IsDioid b) (hadd : a.add = b.add)
    (hmul : a.mul = b.mul) (hone : a.one = b.one) : a = b := by
  have hz : a.zero = b.zero := calc
    a.zero = b.add (b.zero, a.zero) := (hb.2.2.1 a.zero).1.symm
    _ = a.add (b.zero, a.zero) := congrFun hadd.symm _
    _ = a.add (a.zero, b.zero) := ha.2.1 _ _
    _ = b.zero := (ha.2.2.1 b.zero).1
  cases a
  cases b
  cases hadd
  cases hmul
  cases hz
  cases hone
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_40022.main := by
  classical
  intro n
  constructor
  · let f : {t : Tables n // IsDioid t} →
        ((Fin n × Fin n → Fin n) × (Fin n × Fin n → Fin n)) × Fin n :=
      fun t => ((t.val.add, t.val.mul), t.val.one)
    have hf : Function.Injective f := by
      intro a b h
      change ((a.val.add, a.val.mul), a.val.one) =
        ((b.val.add, b.val.mul), b.val.one) at h
      simp only [Prod.mk.injEq] at h
      exact Subtype.ext (tables_eq_of_operations a.property b.property h.1.1 h.1.2 h.2)
    calc
      _ ≤ Nat.card (((Fin n × Fin n → Fin n) × (Fin n × Fin n → Fin n)) × Fin n) :=
        Nat.card_le_card_of_injective f hf
      _ = _ := by
        simp [Nat.card_eq_fintype_card, pow_two]
  · let e : {t : Tables n // IsDioid t ∧ IsMaxAddition t} → Equiv.Perm (Fin n) :=
      fun t => Classical.choose t.property.2
    let f : {t : Tables n // IsDioid t ∧ IsMaxAddition t} →
        (Equiv.Perm (Fin n) × (Fin n × Fin n → Fin n)) × Fin n :=
      fun t => ((e t, t.val.mul), t.val.one)
    have hf : Function.Injective f := by
      intro a b h
      change ((e a, a.val.mul), a.val.one) = ((e b, b.val.mul), b.val.one) at h
      simp only [Prod.mk.injEq] at h
      have hadd : a.val.add = b.val.add := by
        funext p
        obtain ⟨x, y⟩ := p
        have ha : a.val.add (x, y) = e a (max ((e a).symm x) ((e a).symm y)) :=
          Classical.choose_spec a.property.2 x y
        have hb : b.val.add (x, y) = e b (max ((e b).symm x) ((e b).symm y)) :=
          Classical.choose_spec b.property.2 x y
        rw [ha, hb, h.1.1]
      exact Subtype.ext (tables_eq_of_operations a.property.1 b.property.1 hadd h.1.2 h.2)
    calc
      _ ≤ Nat.card ((Equiv.Perm (Fin n) × (Fin n × Fin n → Fin n)) × Fin n) :=
        Nat.card_le_card_of_injective f hf
      _ = _ := by
        simp [Nat.card_eq_fintype_card, Fintype.card_perm]
