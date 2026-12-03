import OMAStatements.S_mo_230176

open OMA.S_mo_230176

lemma mo230176_transport_module {A B : Type} [AddCommGroup B] [Module ℚ B]
    (e : A ≃ B) :
    Nonempty (@Module ℚ A (inferInstance : Semiring ℚ) (e.addCommGroup).toAddCommMonoid) := by
  letI : AddCommGroup A := e.addCommGroup
  letI : SMul ℚ A := e.smul ℚ
  let g : A →+ B :=
    { toFun := e
      map_zero' := by
        change e (e.symm 0) = 0
        exact e.apply_symm_apply _
      map_add' := by
        intro a b
        change e (e.symm (e a + e b)) = e a + e b
        exact e.apply_symm_apply _ }
  refine ⟨Function.Injective.module ℚ g e.injective ?_⟩
  intro r a
  change e (e.symm (r • e a)) = r • e a
  exact e.apply_symm_apply _

lemma mo230176_real_coordinate (V : Type) [AddCommGroup V] [Module ℚ V]
    (hV : Cardinal.mk V = Cardinal.mk ℝ) :
    ∃ f : ℝ ≃ V, ∀ x y : ℝ, f (x + y) = f x + f y := by
  have h : Cardinal.mk ℚ < Cardinal.mk ℝ := by
    rw [Cardinal.mk_real]
    exact lt_of_le_of_lt Cardinal.mk_le_aleph0 Cardinal.aleph0_lt_continuum
  have hReal := Module.Free.rank_eq_mk_of_infinite_lt ℚ ℝ
    (by simpa only [Cardinal.lift_id] using h)
  have hVector := Module.Free.rank_eq_mk_of_infinite_lt ℚ V
    (by simpa only [Cardinal.lift_id, hV] using h)
  have hRank : Module.rank ℚ ℝ = Module.rank ℚ V :=
    hReal.trans (hV.symm.trans hVector.symm)
  obtain ⟨e⟩ := nonempty_linearEquiv_of_rank_eq hRank
  exact ⟨e.toEquiv, fun x y => e.map_add x y⟩

theorem OMA.solution : type_of% @OMA.S_mo_230176.main := by
  intro U
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.symm.addCommGroup, ?_, mo230176_transport_module f.symm⟩
    intro x y
    change f (f.symm x + f.symm y) = U x y
    simpa only [f.apply_symm_apply] using hf (f.symm x) (f.symm y)
  · rintro ⟨G, hG, ⟨M⟩⟩
    obtain ⟨f, hf⟩ := @mo230176_real_coordinate ℝ G M rfl
    exact ⟨f, fun x y => (hf x y).trans (hG (f x) (f y))⟩
