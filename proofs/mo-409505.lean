import OMAStatements.S_mo_409505

open OMA.S_mo_409505
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_409505.main := by
  intro C _ t e ht ha he hc
  have hcl (A B : C) : cl A = cl B ↔ Nonempty (A ≅ B) := by
    change Quotient.mk (isoRel C) A = Quotient.mk (isoRel C) B ↔ (isoRel C).r A B
    exact ⟨Quotient.exact, Quotient.sound⟩
  have hrep (q : Quotient (isoRel C)) : ∃ A : C, cl A = q :=
    Quotient.inductionOn q (fun A => ⟨A, rfl⟩)
  let mulQ (a b : Quotient (isoRel C)) : Quotient (isoRel C) :=
    Quotient.liftOn₂ a b (fun A B => cl (t A B)) (by
      intros
      apply Quotient.sound
      exact ht (by assumption) (by assumption))
  let m : CommMonoid (Quotient (isoRel C)) :=
    { mul := mulQ
      one := cl e
      mul_assoc := by
        intro a b d
        obtain ⟨A, rfl⟩ := hrep a
        obtain ⟨B, rfl⟩ := hrep b
        obtain ⟨D, rfl⟩ := hrep d
        change cl (t (t A B) D) = cl (t A (t B D))
        exact (hcl _ _).mpr (ha A B D)
      one_mul := by
        intro a
        obtain ⟨A, rfl⟩ := hrep a
        change cl (t e A) = cl A
        exact (hcl _ _).mpr (he A)
      mul_one := by
        intro a
        obtain ⟨A, rfl⟩ := hrep a
        change cl (t A e) = cl A
        exact ((hcl _ _).mpr (hc A e)).trans ((hcl _ _).mpr (he A))
      mul_comm := by
        intro a b
        obtain ⟨A, rfl⟩ := hrep a
        obtain ⟨B, rfl⟩ := hrep b
        change cl (t A B) = cl (t B A)
        exact (hcl _ _).mpr (hc A B) }
  refine ⟨m, ?_⟩
  let inst : CommMonoid (Quotient (isoRel C)) := m
  have h1 : (1 : Quotient (isoRel C)) = cl e := rfl
  have hm (A B : C) : cl A * cl B = cl (t A B) := rfl
  have hu (A : C) : IsUnit (cl A) ↔ ∃ B, Nonempty (t A B ≅ e) := by
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨B, hB⟩ := hrep (↑(u⁻¹))
      refine ⟨B, (hcl _ _).mp ?_⟩
      rw [← hm, hB, ← hu, ← h1]
      exact u.val_inv
    · rintro ⟨B, hB⟩
      have h : cl A * cl B = 1 := by
        rw [hm, h1]
        exact (hcl _ _).mpr hB
      exact ⟨⟨cl A, cl B, h, (mul_comm _ _).trans h⟩, rfl⟩
  have hd (A D : C) : cl A ∣ cl D ↔ ∃ B, Nonempty (D ≅ t A B) := by
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨B, hB⟩ := hrep b
      exact ⟨B, (hcl _ _).mp (hb.trans ((congrArg (cl A * ·) hB.symm).trans (hm A B)))⟩
    · rintro ⟨B, hB⟩
      exact ⟨cl B, ((hcl _ _).mpr hB).trans (hm A B).symm⟩
  refine ⟨h1, hm, hu, hd, ?_, ?_⟩
  · intro P
    constructor
    · rintro ⟨hn, hi⟩
      refine ⟨fun h => hn ((hu P).mpr h), ?_⟩
      intro A B h
      have hp : cl P = cl A * cl B := ((hcl _ _).mpr h).trans (hm A B).symm
      exact (hi hp).imp (hu A).mp (hu B).mp
    · rintro ⟨hn, hi⟩
      refine ⟨fun h => hn ((hu P).mp h), ?_⟩
      intro a b h
      obtain ⟨A, rfl⟩ := hrep a
      obtain ⟨B, rfl⟩ := hrep b
      exact (hi A B ((hcl _ _).mp (h.trans (hm A B)))).imp (hu A).mpr (hu B).mpr
  · intro P
    constructor
    · rintro ⟨hn, hp⟩
      refine ⟨fun h => hn ((hu P).mpr h), ?_⟩
      intro A B h
      have hab : cl P ∣ cl A * cl B := by
        rw [hm]
        exact (hd P _).mpr h
      exact (hp _ _ hab).imp (hd P A).mp (hd P B).mp
    · rintro ⟨hn, hp⟩
      refine ⟨fun h => hn ((hu P).mp h), ?_⟩
      intro a b h
      obtain ⟨A, rfl⟩ := hrep a
      obtain ⟨B, rfl⟩ := hrep b
      rw [hm] at h
      exact (hp A B ((hd P _).mp h)).imp (hd P A).mpr (hd P B).mpr
