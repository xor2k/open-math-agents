import OMAStatements.S_mo_466652
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.CategoryTheory.Functor.OfSequence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace Shift
noncomputable section
variable {C : Type 1} [Category.{0} C]

lemma obstruction {A : C} (s r : A ⟶ A) (sr : s ≫ r = 𝟙 A)
    (rs : r ≫ s ≠ 𝟙 A) :
    ∃ X : Ind C, ∀ Y : C, IsEmpty (Ind.yoneda.obj Y ≅ X) := by
  let D := Functor.ofSequence (X := fun _ => A) (fun _ => s)
  have step (i : ℕ) : D.map (homOfLE (Nat.le_succ i)) = s :=
    Functor.ofSequence_map_homOfLE_succ (X := fun _ => A) (fun _ => s) i
  have mon (i j : ℕ) (f : i ⟶ j) : Mono (D.map f) := by
    have h := leOfHom f
    induction j, h using Nat.le_induction with
    | base =>
      rw [Subsingleton.elim f (𝟙 i), D.map_id]
      infer_instance
    | succ j h ih =>
      rw [Subsingleton.elim f (homOfLE h ≫ homOfLE (Nat.le_succ j)), D.map_comp, step]
      have : Mono s := ⟨fun g k e => by
        simpa [Category.assoc, sr] using congrArg (fun t => t ≫ r) e⟩
      let p : A ⟶ A := D.map (homOfLE h)
      have : Mono p := ih (homOfLE h)
      exact mono_comp p s
  refine ⟨colimit (D ⋙ Ind.yoneda), fun Y => ⟨fun iso => ?_⟩⟩
  let F := D ⋙ yoneda
  let e : yoneda.obj Y ≅ colimit F :=
    (Ind.yonedaCompInclusion.app Y).symm ≪≫
      (Ind.inclusion C).mapIso iso ≪≫
      preservesColimitIso (Ind.inclusion C) (D ⋙ Ind.yoneda) ≪≫
      HasColimit.isoOfNatIso ((Functor.associator _ _ _) ≪≫
        Functor.isoWhiskerLeft D Ind.yonedaCompInclusion)
  let ev (B : C) := (evaluation Cᵒᵖ (Type 0)).obj (op B)
  have hc (B : C) := isColimitOfPreserves (ev B) (colimit.isColimit F)
  obtain ⟨i, x, hx⟩ := Types.jointly_surjective_of_isColimit (hc Y) (yonedaEquiv e.hom)
  change Y ⟶ A at x
  let u (j : ℕ) : yoneda.obj A ⟶ colimit F := colimit.ι F j
  have fac : yoneda.map x ≫ u i = e.hom := by
    apply yonedaEquiv.injective
    change (u i).app (op Y) (𝟙 Y ≫ x) = _
    rw [Category.id_comp]
    exact hx
  let g : A ⟶ Y := yoneda.preimage (u (i+1) ≫ e.inv)
  have hg : yoneda.map g = u (i+1) ≫ e.inv := yoneda.map_preimage _
  have eq : yoneda.map (g ≫ x ≫ s) ≫ u (i+1) = u (i+1) := by
    have w : yoneda.map s ≫ u (i+1) = u i := by
      have hw := colimit.w F (homOfLE (Nat.le_succ i))
      simp only [F, Functor.comp_map, step] at hw
      exact hw
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, w, fac, hg]
    simp
  have eq' := congrArg (fun t => yonedaEquiv t) eq
  change (u (i+1)).app (op A) (𝟙 A ≫ g ≫ x ≫ s) =
    (u (i+1)).app (op A) (𝟙 A) at eq'
  rw [Category.id_comp] at eq'
  obtain ⟨k, a, b, hab⟩ := (Types.FilteredColimit.isColimit_eq_iff (F ⋙ ev A)
    (hc A) (i := i+1) (j := i+1) (xi := g ≫ x ≫ s) (xj := 𝟙 A)).mp eq'
  rw [Subsingleton.elim b a] at hab
  have := mon _ _ a
  have h : (g ≫ x) ≫ s = 𝟙 A := by
    rw [Category.assoc]
    exact (cancel_mono (D.map a)).mp hab
  apply rs
  have hr : g ≫ x = r := by simpa [Category.assoc, sr] using congrArg (fun t => t ≫ r) h
  rwa [← hr]

lemma shifts : ∃ (A : Scheme.{0}) (s r : A ⟶ A), s ≫ r = 𝟙 A ∧ r ≫ s ≠ 𝟙 A := by
  let T := Spec (CommRingCat.of ℤ)
  let f : ℕ → Scheme.{0} := fun _ => T
  let s : ∐ f ⟶ ∐ f := Sigma.desc fun i => Sigma.ι f (i+1)
  let r : ∐ f ⟶ ∐ f := Sigma.desc fun i => Sigma.ι f i.pred
  refine ⟨_, s, r, ?_, ?_⟩
  · apply Sigma.hom_ext
    intro i
    simp [s, r]
  · intro h
    have e := congrArg (fun t => Sigma.ι f 0 ≫ t) h
    simp [r, s] at e
    obtain ⟨x⟩ : Nonempty T := by infer_instance
    have hx : Sigma.ι f 1 x = Sigma.ι f 0 x := by rw [e]
    have he := (sigmaι_eq_iff f 1 0 x x).mp hx
    exact Nat.one_ne_zero (congrArg Sigma.fst he)

end
end Shift

theorem OMA.solution : type_of% @OMA.S_mo_466652.main := by
  obtain ⟨A, s, r, sr, rs⟩ := Shift.shifts
  refine ⟨⟨⟨Ind.yoneda.fullyFaithful⟩, ⟨.ofFullyFaithful _⟩, inferInstance⟩,
    ⟨⟨.ofFullyFaithful _⟩, inferInstance⟩, Shift.obstruction s r sr rs, ?_⟩
  obtain ⟨P, hP⟩ := Shift.obstruction r.op s.op
    (by rw [← op_comp, sr, op_id]) (fun h => rs (Quiver.Hom.op_inj h))
  exact ⟨op P, fun Y => ⟨fun e => (hP (op Y)).false e.unop.symm⟩⟩
