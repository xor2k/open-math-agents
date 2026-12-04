import OMAStatements.S_mo_38044

open OMA.S_mo_38044

namespace OMA.S_mo_38044

abbrev Labelings (k n r : ℕ) :=
  Σ p : Partition k n r, Quotient p.val ≃ Fin n

lemma mk_apply_eq_iff {k n : ℕ} {s : Setoid (Fin k)}
    (e : Quotient s ≃ Fin n) (x y : Fin k) :
    e (Quotient.mk s x) = e (Quotient.mk s y) ↔ s.r x y :=
  ⟨fun h => Quotient.exact (e.injective h), fun h => congrArg e (Quotient.sound h)⟩

def labeledAssignment {k n r : ℕ} (a : Labelings k n r) :
    Assignments k n r := by
  let f : Fin k → Fin n := fun x => a.2 (Quotient.mk a.1.val x)
  refine ⟨f, ?_⟩
  intro b
  obtain ⟨x, hx⟩ := Quotient.exists_rep (a.2.symm b)
  have he : f x = b := by
    change a.2 (Quotient.mk a.1.val x) = b
    rw [hx, a.2.apply_symm_apply]
  have hcard : Nat.card {y : Fin k // f y = b} =
      Nat.card {y : Fin k // a.1.val.r y x} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro y
    rw [← he]
    exact mk_apply_eq_iff a.2 y x
  rw [hcard]
  exact a.1.property.2 x

lemma labeledAssignment_injective {k n r : ℕ} :
    Function.Injective (@labeledAssignment k n r) := by
  rintro ⟨p, e⟩ ⟨q, d⟩ h
  have hf : ∀ x : Fin k, e (Quotient.mk p.val x) = d (Quotient.mk q.val x) :=
    fun x => congrFun (congrArg Subtype.val h) x
  have hpq : p = q := by
    apply Subtype.ext
    apply Setoid.ext
    intro x y
    rw [← mk_apply_eq_iff e x y, ← mk_apply_eq_iff d x y, hf x, hf y]
  subst q
  have hed : e = d := by
    apply Equiv.ext
    intro z
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    exact hf x
  subst d
  rfl

lemma assignment_surjective {k n r : ℕ} (hr : 0 < r) (a : Assignments k n r) :
    Function.Surjective a.val := by
  intro b
  have hpos : 0 < Nat.card {x : Fin k // a.val x = b} :=
    lt_of_lt_of_le hr (a.property b)
  have hn : Nonempty {x : Fin k // a.val x = b} := by
    by_contra h
    let : IsEmpty {x : Fin k // a.val x = b} := ⟨fun x => h ⟨x⟩⟩
    simp at hpos
  obtain ⟨x, hx⟩ := hn
  exact ⟨x, hx⟩

lemma labeledAssignment_surjective {k n r : ℕ} (hr : 0 < r) :
    Function.Surjective (@labeledAssignment k n r) := by
  intro a
  let s : Setoid (Fin k) := Setoid.ker a.val
  let g : Quotient s → Fin n := Quotient.lift a.val (fun _ _ h => h)
  have hg : Function.Bijective g := by
    constructor
    · intro u v huv
      obtain ⟨x, rfl⟩ := Quotient.exists_rep u
      obtain ⟨y, rfl⟩ := Quotient.exists_rep v
      exact Quotient.sound huv
    · intro b
      obtain ⟨x, hx⟩ := assignment_surjective hr a b
      exact ⟨Quotient.mk s x, hx⟩
  let e : Quotient s ≃ Fin n := Equiv.ofBijective g hg
  have hp : Nat.card (Quotient s) = n ∧
      ∀ x, r ≤ Nat.card {y : Fin k // s.r y x} := by
    constructor
    · simpa using Nat.card_congr e
    · intro x
      exact a.property (a.val x)
  refine ⟨⟨⟨s, hp⟩, e⟩, ?_⟩
  apply Subtype.ext
  rfl

lemma card_labelings (k n r : ℕ) :
    Nat.card (Labelings k n r) =
      Nat.card (Partition k n r) * Nat.card (Equiv.Perm (Fin n)) := by
  let base (p : Partition k n r) : Quotient p.val ≃ Fin n :=
    Finite.equivFinOfCardEq p.property.1
  let e : Labelings k n r ≃ Partition k n r × Equiv.Perm (Fin n) :=
    { toFun := fun a => (a.1, (base a.1).symm.trans a.2)
      invFun := fun a => ⟨a.1, (base a.1).trans a.2⟩
      left_inv := by
        rintro ⟨p, f⟩
        change (⟨p, (base p).trans ((base p).symm.trans f)⟩ : Labelings k n r) =
          ⟨p, f⟩
        have h : (base p).trans ((base p).symm.trans f) = f := by
          ext x
          simp
        rw [h]
      right_inv := by
        rintro ⟨p, f⟩
        change (p, (base p).symm.trans ((base p).trans f)) = (p, f)
        have h : (base p).symm.trans ((base p).trans f) = f := by
          ext x
          simp
        rw [h] }
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

end OMA.S_mo_38044

theorem OMA.solution : type_of% @OMA.S_mo_38044.main := by
  refine ⟨fun k n r => Nat.card (Partition k n r), ?_⟩
  intro k n r hr
  refine ⟨rfl, ?_⟩
  let e := Equiv.ofBijective (@labeledAssignment k n r)
    ⟨labeledAssignment_injective, labeledAssignment_surjective hr⟩
  have h := (Nat.card_congr e).symm.trans (card_labelings k n r)
  have hperm : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [h, hperm]
  exact (Nat.mul_div_cancel _ (Nat.factorial_pos n)).symm
