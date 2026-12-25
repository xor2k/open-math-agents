import OMAStatements.S_mo_490696
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_490696

variable {R I : Type}

theorem genCol (D : Diagram R I) : D.IsColoring D.gen := by
  intro i
  constructor
  · have h : (PresentedGroup.mk D.rels) (FreeGroup.of (D.overC i).1 * (FreeGroup.of (D.overC i).2)⁻¹) = 1 :=
      PresentedGroup.one_of_mem ⟨i, Or.inl rfl⟩
    rw [map_mul, map_inv] at h
    exact mul_inv_eq_one.mp h
  · have h : (PresentedGroup.mk D.rels) ((FreeGroup.of (D.overC i).1)⁻¹ * FreeGroup.of (D.underC i).1 * FreeGroup.of (D.overC i).1 *
      (FreeGroup.of (D.underC i).2)⁻¹) = 1 :=
      PresentedGroup.one_of_mem ⟨i, Or.inr rfl⟩
    rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h
    exact (mul_inv_eq_one.mp h).symm

theorem relsLift (D : Diagram R I) {G : Type} [Group G] (c : R → G) (h : D.IsColoring c) :
    ∀ w ∈ D.rels, FreeGroup.lift c w = 1 := by
  rintro w ⟨i, rfl | rfl⟩
  · simp [(h i).1]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [(h i).2, mul_inv_cancel]

def lft (D : Diagram R I) {G : Type} [Group G] (c : R → G) (h : D.IsColoring c) : D.Grp →* G :=
  PresentedGroup.toGroup (relsLift D c h)

theorem lft_gen (D : Diagram R I) {G : Type} [Group G] (c : R → G) (h : D.IsColoring c) (r : R) :
    lft D c h (D.gen r) = c r := PresentedGroup.toGroup.of _

theorem homExt (D : Diagram R I) {G : Type} [Group G] {f g : D.Grp →* G}
    (h : ∀ r, f (D.gen r) = g (D.gen r)) : f = g := PresentedGroup.ext h

theorem mapCol (D : Diagram R I) {G H : Type} [Group G] [Group H] (c : R → G)
    (h : D.IsColoring c) (f : G →* H) : D.IsColoring (fun r => f (c r)) := by
  intro i
  refine ⟨congrArg f (h i).1, ?_⟩
  have := congrArg f (h i).2
  simpa only [map_mul, map_inv] using this

theorem constCol (D : Diagram R I) {G : Type} [Group G] (g : G) : D.IsColoring (fun _ => g) := by
  intro i; simp

theorem adjEq (D : Diagram R I) (hD : D.Connected) {X : Type} (f : R → X)
    (h : ∀ i, f (D.overC i).1 = f (D.overC i).2 ∧ f (D.underC i).1 = f (D.underC i).2) (r s : R) :
    f r = f s := by
  induction hD r s with
  | rel x y hxy =>
    obtain ⟨i, hi | hi⟩ := hxy
    · have := (h i).1; rwa [hi] at this
    · have := (h i).2; rwa [hi] at this
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ a b => exact a.trans b

theorem part1a (D : Diagram R I) (hD : D.Connected) (r : R) :
    ∃ φ : Abelianization D.Grp ≃* Multiplicative ℤ,
        ∀ s, φ (Abelianization.of (D.gen s)) = Multiplicative.ofAdd 1 := by
  have hc := mapCol D _ (genCol D) (Abelianization.of (G := D.Grp))
  have he : ∀ s, Abelianization.of (D.gen r) = Abelianization.of (D.gen s) := fun s =>
    adjEq D hD (fun s => Abelianization.of (D.gen s)) (fun i => ⟨(hc i).1, by
      have := (hc i).2
      beta_reduce at this
      rw [this, mul_comm (_)⁻¹, mul_assoc, inv_mul_cancel, mul_one]⟩) r s
  let F : Abelianization D.Grp →* Multiplicative ℤ :=
    Abelianization.lift (lft D _ (constCol D (Multiplicative.ofAdd (1:ℤ))))
  let B : Multiplicative ℤ →* Abelianization D.Grp := zpowersHom _ (Abelianization.of (D.gen r))
  have hF : ∀ s, F (Abelianization.of (D.gen s)) = Multiplicative.ofAdd 1 := fun s => by
    simp only [F, Abelianization.lift_apply_of]
    exact lft_gen D _ _ s
  have hB : B (Multiplicative.ofAdd 1) = Abelianization.of (D.gen r) := by
    simp [B, zpowersHom_apply]
  refine ⟨MonoidHom.toMulEquiv F B ?_ ?_, hF⟩
  · apply Abelianization.hom_ext
    apply homExt
    intro s
    change B (F (Abelianization.of (D.gen s))) = Abelianization.of (D.gen s)
    rw [hF, hB, he]
  · apply MonoidHom.ext_mint
    change F (B (Multiplicative.ofAdd 1)) = _
    rw [hB, hF]; rfl

theorem part1b (D : Diagram R I) (hD : D.Connected) (r : R) :
    Subgroup.normalClosure {D.gen r} = ⊤ := by
  have hc := mapCol D _ (genCol D) (QuotientGroup.mk' (Subgroup.normalClosure {D.gen r}))
  have h1 : (QuotientGroup.mk' (Subgroup.normalClosure {D.gen r})) (D.gen r) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure rfl)
  have he : ∀ s, (QuotientGroup.mk' (Subgroup.normalClosure {D.gen r})) (D.gen s) = 1 := fun s => by
    have := adjEq D hD (fun s => (QuotientGroup.mk' (Subgroup.normalClosure {D.gen r})) (D.gen s) = 1)
      (fun i => ⟨by have := (hc i).1; beta_reduce at this; rw [this], by
        have := (hc i).2
        beta_reduce at this
        rw [this]
        apply propext
        constructor
        · intro h; rw [h]; group
        · intro h
          rw [mul_assoc, inv_mul_eq_one] at h
          exact (mul_eq_right.mp h.symm)⟩) r s
    exact this.mp h1
  have : QuotientGroup.mk' (Subgroup.normalClosure {D.gen r}) = 1 := homExt D he
  rw [← QuotientGroup.ker_mk' (Subgroup.normalClosure {D.gen r}), this, MonoidHom.ker_one]

theorem part2 (D : Diagram R I) (G : Type) [Group G] :
    ∃ e : (D.Grp →* G) ≃ {c : R → G // D.IsColoring c}, ∀ f r, (e f).1 r = f (D.gen r) :=
  ⟨{ toFun := fun f => ⟨fun r => f (D.gen r), mapCol D _ (genCol D) f⟩
     invFun := fun c => lft D c.1 c.2
     left_inv := fun f => homExt D fun r => lft_gen D _ _ r
     right_inv := fun c => Subtype.ext (funext fun r => lft_gen D _ _ r) }, fun _ _ => rfl⟩

theorem part3 (D : Diagram R I) (r s : R) :
    ∃ e : D.Grp ≃* (D.bubble r s).Grp, ∀ t, e (D.gen t) = (D.bubble r s).gen (Sum.inl t) := by
  have hb := genCol (D.bubble r s)
  have h1 : D.IsColoring (fun t => (D.bubble r s).gen (Sum.inl t)) := fun i => hb (some i)
  let c : R ⊕ Bool → D.Grp := Sum.elim D.gen
    (fun b => if b then (D.gen r)⁻¹ * D.gen s * D.gen r else D.gen r)
  have h2 : (D.bubble r s).IsColoring c := by
    rintro (_ | i)
    · exact ⟨rfl, rfl⟩
    · exact genCol D i
  refine ⟨MonoidHom.toMulEquiv (lft D _ h1) (lft _ c h2) ?_ ?_, fun t => lft_gen D _ h1 t⟩
  · apply homExt
    intro t
    change lft _ c h2 (lft D _ h1 (D.gen t)) = D.gen t
    rw [lft_gen, lft_gen]; rfl
  · apply homExt
    intro t
    change lft D _ h1 (lft _ c h2 ((D.bubble r s).gen t)) = (D.bubble r s).gen t
    rw [lft_gen]
    rcases t with t | _ | _
    · exact lft_gen D _ h1 t
    · exact (lft_gen D _ h1 r).trans (hb none).1
    · change lft D _ h1 ((D.gen r)⁻¹ * D.gen s * D.gen r) = _
      rw [map_mul, map_mul, map_inv, lft_gen, lft_gen]
      exact (hb none).2.symm

theorem conn7 (D : Diagram (Fin 7) I) (h : ∀ k : Fin 6, D.Adj k.castSucc k.succ ∨ D.Adj k.succ k.castSucc) :
    D.Connected := by
  have h0 : ∀ r, Relation.EqvGen D.Adj 0 r := by
    intro r
    induction r using Fin.induction with
    | zero => exact .refl _
    | succ k ih =>
      refine .trans _ _ _ ih ?_
      rcases h k with h | h
      · exact .rel _ _ h
      · exact .symm _ _ (.rel _ _ h)
  exact fun r s => .trans _ _ _ (.symm _ _ (h0 r)) (h0 s)

theorem connS : spunTrefoil.Connected := by
  apply conn7; unfold Diagram.Adj; decide

theorem connC : changed.Connected := by
  apply conn7; unfold Diagram.Adj; decide

theorem braidRel : (PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 0 : Braid3) =
    PresentedGroup.of 1 * PresentedGroup.of 0 * PresentedGroup.of 1 := by
  have h : (PresentedGroup.mk ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
    (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2)))) _ = 1 :=
    PresentedGroup.one_of_mem rfl
  rw [map_mul, map_inv] at h
  exact mul_inv_eq_one.mp h

theorem trefCol {G : Type} [Group G] (a b : G) (h : a * b * a = b * a * b) :
    spunTrefoil.IsColoring ![a, a, b, b, a⁻¹ * b * a, a⁻¹ * b * a, a] := by
  intro i
  fin_cases i
  · exact ⟨rfl, rfl⟩
  · refine ⟨rfl, ?_⟩
    change b = (a⁻¹ * b * a)⁻¹ * a * (a⁻¹ * b * a)
    calc b = a⁻¹ * b⁻¹ * (b * a * b) := by group
      _ = _ := by rw [← h]; group
  · refine ⟨rfl, ?_⟩
    change a = b⁻¹ * (a⁻¹ * b * a) * b
    calc a = b⁻¹ * a⁻¹ * (a * b * a) := by group
      _ = _ := by rw [h]; group

theorem trefGen {G : Type} [Group G] (c : Fin 7 → G) (h : spunTrefoil.IsColoring c) :
    c 0 * c 2 * c 0 = c 2 * c 0 * c 2 ∧
    c = ![c 0, c 0, c 2, c 2, (c 0)⁻¹ * c 2 * c 0, (c 0)⁻¹ * c 2 * c 0, c 0] := by
  have a1 : c 0 = c 1 := (h 0).1
  have a2 : c 4 = (c 0)⁻¹ * c 3 * c 0 := (h 0).2
  have a3 : c 4 = c 5 := (h 1).1
  have a4 : c 2 = (c 4)⁻¹ * c 1 * c 4 := (h 1).2
  have a5 : c 2 = c 3 := (h 2).1
  have a6 : c 6 = (c 2)⁻¹ * c 5 * c 2 := (h 2).2
  rw [← a5] at a2
  rw [← a1, a2] at a4
  rw [← a3, a2] at a6
  have hr : c 0 * c 2 * c 0 = c 2 * c 0 * c 2 := by
    calc c 0 * c 2 * c 0 = c 2 * c 0 * (((c 0)⁻¹ * c 2 * c 0)⁻¹ * c 0 * ((c 0)⁻¹ * c 2 * c 0)) := by group
      _ = _ := by rw [← a4]
  have h6 : c 6 = c 0 := by
    rw [a6]
    calc _ = (c 2)⁻¹ * (c 0)⁻¹ * (c 2 * c 0 * c 2) := by group
      _ = _ := by rw [← hr]; group
  refine ⟨hr, ?_⟩
  funext i
  fin_cases i
  exacts [rfl, a1.symm, rfl, a5.symm, a2, a3.symm.trans a2, h6]

theorem part4 : ∃ e : spunTrefoil.Grp ≃* Braid3, e (spunTrefoil.gen 0) = PresentedGroup.of 0 ∧
        e (spunTrefoil.gen 2) = PresentedGroup.of 1 := by
  obtain ⟨hr, hg⟩ := trefGen _ (genCol spunTrefoil)
  have hc := trefCol _ _ braidRel
  let F := lft spunTrefoil _ hc
  let B : Braid3 →* spunTrefoil.Grp :=
    PresentedGroup.toGroup (f := ![spunTrefoil.gen 0, spunTrefoil.gen 2]) (by
      rintro w rfl
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      exact mul_inv_eq_one.mpr hr)
  have F0 : F (spunTrefoil.gen 0) = PresentedGroup.of 0 := lft_gen _ _ hc 0
  have F2 : F (spunTrefoil.gen 2) = PresentedGroup.of 1 := lft_gen _ _ hc 2
  have B0 : B (PresentedGroup.of 0) = spunTrefoil.gen 0 := PresentedGroup.toGroup.of _
  have B1 : B (PresentedGroup.of 1) = spunTrefoil.gen 2 := PresentedGroup.toGroup.of _
  refine ⟨MonoidHom.toMulEquiv F B ?_ ?_, F0, F2⟩
  · apply homExt
    have hx := (trefGen _ (mapCol _ _ (genCol spunTrefoil) (B.comp F))).2
    have e0 : (B.comp F) (spunTrefoil.gen 0) = spunTrefoil.gen 0 := by
      rw [MonoidHom.comp_apply, F0, B0]
    have e2 : (B.comp F) (spunTrefoil.gen 2) = spunTrefoil.gen 2 := by
      rw [MonoidHom.comp_apply, F2, B1]
    simp only [e0, e2] at hx
    exact fun r => congrFun (hx.trans hg.symm) r
  · apply PresentedGroup.ext
    intro x
    fin_cases x
    · change F (B (PresentedGroup.of 0)) = PresentedGroup.of 0
      rw [B0, F0]
    · change F (B (PresentedGroup.of 1)) = PresentedGroup.of 1
      rw [B1, F2]

theorem noncomm : ∃ x y : spunTrefoil.Grp, x * y ≠ y * x := by
  have hc := trefCol (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2) (by decide)
  refine ⟨spunTrefoil.gen 0, spunTrefoil.gen 2, fun h => ?_⟩
  have h' := congrArg (lft spunTrefoil _ hc) h
  rw [map_mul, map_mul, lft_gen, lft_gen] at h'
  revert h'
  change ¬ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 = Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1)
  decide

theorem part5 : ∃ e : changed.Grp ≃* Multiplicative ℤ,
    ∀ r, e (changed.gen r) = Multiplicative.ofAdd 1 := by
  have h := genCol changed
  have a1 : changed.gen 3 = changed.gen 4 := (h 0).1
  have a2 : changed.gen 0 = (changed.gen 3)⁻¹ * changed.gen 1 * changed.gen 3 := (h 0).2
  have a3 : changed.gen 4 = changed.gen 5 := (h 1).1
  have a4 : changed.gen 2 = (changed.gen 4)⁻¹ * changed.gen 1 * changed.gen 4 := (h 1).2
  have a5 : changed.gen 2 = changed.gen 3 := (h 2).1
  have a6 : changed.gen 6 = (changed.gen 2)⁻¹ * changed.gen 5 * changed.gen 2 := (h 2).2
  have b0 : changed.gen 0 = changed.gen 3 := by rw [a2, a1, ← a4, a5, a1]
  have b1 : changed.gen 1 = changed.gen 3 := by
    have := a2.symm.trans b0
    rw [mul_assoc, inv_mul_eq_iff_eq_mul] at this
    exact mul_right_cancel this
  have b6 : changed.gen 6 = changed.gen 3 := by rw [a6, a5, ← a3, ← a1]; group
  have he : ∀ s, changed.gen s = changed.gen 3 := by
    intro s
    fin_cases s
    exacts [b0, b1, a5, rfl, a1.symm, (a1.trans a3).symm, b6]
  have hF := lft_gen changed _ (constCol changed (Multiplicative.ofAdd (1:ℤ)))
  let B : Multiplicative ℤ →* changed.Grp := zpowersHom _ (changed.gen 3)
  have hB : B (Multiplicative.ofAdd 1) = changed.gen 3 := by
    simp [B, zpowersHom_apply]
  refine ⟨MonoidHom.toMulEquiv (lft changed _ (constCol changed (Multiplicative.ofAdd (1:ℤ)))) B ?_ ?_, hF⟩
  · apply homExt
    intro s
    rw [MonoidHom.comp_apply, hF, hB, he s]; rfl
  · apply MonoidHom.ext_mint
    rw [MonoidHom.comp_apply, hB, hF]; rfl

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_490696.main := by
  refine ⟨fun R I D hD r => ⟨part1a D hD r, part1b D hD r⟩, fun R I D G _ => part2 D G,
    fun R I D r s => part3 D r s, ⟨connS, part4, noncomm⟩, connC, ?_, part5⟩
  decide
