import OMAStatements.S_mo_463049
import Mathlib

namespace OMA.S_mo_463049

section Helpers

private abbrev permAction {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (P : (X → Y) → Prop)
    (hP : ∀ (g : G) (h : H) (f : X → Y), P f → P (relabel g h f)) :
    MulAction (PermImage G X × PermImage H Y) {f : X → Y // P f} where
  smul p f := ⟨fun x => p.2.val (f.val (p.1.val⁻¹ x)), by
    rcases p.1.property with ⟨g, hg⟩
    rcases p.2.property with ⟨h, hh⟩
    have hEq : (fun x => p.2.val (f.val (p.1.val⁻¹ x))) = relabel g h f.val := by
      funext x
      rw [← hg, ← hh]
      rfl
    rw [hEq]
    exact hP g h f.val f.property⟩
  one_smul f := by
    apply Subtype.ext
    funext x
    rfl
  mul_smul p q f := by
    apply Subtype.ext
    funext x
    change (p.2.val * q.2.val) (f.val ((p.1.val * q.1.val)⁻¹ x)) =
      p.2.val (q.2.val (f.val (q.1.val⁻¹ (p.1.val⁻¹ x))))
    rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]

private def fixedByEquiv {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (P : (X → Y) → Prop)
    (hP : ∀ (g : G) (h : H) (f : X → Y), P f → P (relabel g h f))
    (p : PermImage G X × PermImage H Y) :
    letI := permAction P hP
    MulAction.fixedBy {f : X → Y // P f} p ≃
      {f : X → Y // P f ∧ ∀ x, f (p.1.val x) = p.2.val (f x)} where
  toFun f := ⟨f.1.1, f.1.2, fun x => by
    have hfix := congr_fun (congr_arg Subtype.val f.2) (p.1.val x)
    change p.2.val (f.1.1 (p.1.val⁻¹ (p.1.val x))) = f.1.1 (p.1.val x) at hfix
    change f.1.1 (p.1.val x) = p.2.val (f.1.1 x)
    simpa [Equiv.Perm.inv_def] using hfix.symm⟩
  invFun f := ⟨⟨f.1, f.2.1⟩, by
    apply Subtype.ext
    funext x
    change p.2.val (f.1 (p.1.val⁻¹ x)) = f.1 x
    rw [← f.2.2 (p.1.val⁻¹ x)]
    simp [Equiv.Perm.inv_def]⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def orbitsEquiv {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (P : (X → Y) → Prop)
    (hP : ∀ (g : G) (h : H) (f : X → Y), P f → P (relabel g h f)) :
    letI := permAction P hP
    admissibleOrbits P hP ≃
      MulAction.orbitRel.Quotient (PermImage G X × PermImage H Y) {f : X → Y // P f} := by
  letI : MulAction (PermImage G X × PermImage H Y) {f : X → Y // P f} := permAction P hP
  refine Quotient.congr (Equiv.refl {f : X → Y // P f}) fun f₁ f₂ => ?_
  simp only [Equiv.refl_apply, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, h⟩, rfl⟩
    refine ⟨(⟨MulAction.toPermHom G X g, g, rfl⟩, ⟨MulAction.toPermHom H Y h, h, rfl⟩), ?_⟩
    apply Subtype.ext
    funext x
    rfl
  · rintro ⟨⟨⟨σ, g, hg⟩, ⟨τ, h, hh⟩⟩, hq⟩
    refine ⟨(g, h), ?_⟩
    rw [← hq]
    apply Subtype.ext
    funext x
    change relabel g h f₂.val x = τ (f₂.val (σ⁻¹ x))
    rw [← hg, ← hh]
    rfl

end Helpers

end OMA.S_mo_463049

theorem OMA.solution : type_of% @OMA.S_mo_463049.main := by
  intro G H X Y _ _ _ _ _ _ P hP
  classical
  let : MulAction (OMA.S_mo_463049.PermImage G X × OMA.S_mo_463049.PermImage H Y)
    {f : X → Y // P f} := OMA.S_mo_463049.permAction P hP
  let := Fintype.ofFinite (OMA.S_mo_463049.PermImage G X × OMA.S_mo_463049.PermImage H Y)
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (OMA.S_mo_463049.PermImage G X × OMA.S_mo_463049.PermImage H Y) {f : X → Y // P f}
  have hcard_orbits :
      Nat.card (OMA.S_mo_463049.admissibleOrbits P hP) =
        Fintype.card (MulAction.orbitRel.Quotient
          (OMA.S_mo_463049.PermImage G X × OMA.S_mo_463049.PermImage H Y) {f : X → Y // P f}) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (OMA.S_mo_463049.orbitsEquiv P hP)
  have hcard_fixed :
      ∀ p : OMA.S_mo_463049.PermImage G X × OMA.S_mo_463049.PermImage H Y,
        Fintype.card (MulAction.fixedBy {f : X → Y // P f} p) =
          Nat.card {f : X → Y // P f ∧ ∀ x, f (p.1.val x) = p.2.val (f x)} := by
    intro p
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (OMA.S_mo_463049.fixedByEquiv P hP p)
  have hpos : 0 < Nat.card (OMA.S_mo_463049.PermImage G X × OMA.S_mo_463049.PermImage H Y) :=
    Nat.card_pos
  rw [hcard_orbits, OMA.S_mo_463049.orbitCountFormula]
  simp_rw [← hcard_fixed]
  rw [hburn, Nat.card_eq_fintype_card]
  exact (Nat.mul_div_cancel _ (by rwa [← Nat.card_eq_fintype_card])).symm
