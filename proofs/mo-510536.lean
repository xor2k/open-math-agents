import OMAStatements.S_mo_510536

open CategoryTheory
open scoped Simplicial

namespace OMAHelper

universe v

noncomputable def B : TopCat.{v} := TopCat.of (ULift Bool)
instance : DiscreteTopology B.{v} := inferInstanceAs (DiscreteTopology (ULift Bool))
noncomputable def X : SSet.{v} := TopCat.toSSet.obj B
noncomputable def tf : X.{v} ⟶ ⊤_ SSet.{v} := Limits.terminal.from X.{v}
noncomputable def ψ (K : SSet.{v}) (c : Bool) : SSet.toTop.obj K ⟶ B :=
  TopCat.ofHom (ContinuousMap.const _ (ULift.up c))

theorem key :
    ¬ ∀ x x' : SSet.toTop.obj (∏ᶜ fun _ : PUnit.{v+1} => X.{v}),
      Joined ((SSet.toTop.map (Limits.Pi.map (f := fun _ : PUnit.{v+1} => X.{v})
        (g := fun _ : PUnit.{v+1} => ⊤_ SSet.{v}) (fun _ => tf.{v}))).hom x)
        ((SSet.toTop.map (Limits.Pi.map (f := fun _ : PUnit.{v+1} => X.{v})
        (g := fun _ : PUnit.{v+1} => ⊤_ SSet.{v}) (fun _ => tf.{v}))).hom x') →
      Joined x x' := by
  intro hinj
  let ι : Bool → ((Δ[0] : SSet.{v}) ⟶ (∏ᶜ fun _ : PUnit.{v+1} => X.{v})) :=
    fun c => Limits.Pi.lift (fun _ => sSetTopAdj.homEquiv _ _ (ψ _ c))
  let π := Limits.Pi.π (fun _ : PUnit.{v+1} => X.{v}) PUnit.unit
  let g := (sSetTopAdj.homEquiv _ _).symm π
  have key : ∀ c, SSet.toTop.map (ι c) ≫ g = ψ _ c := by
    intro c
    calc _ = (sSetTopAdj.homEquiv _ _).symm (ι c ≫ π) :=
          (sSetTopAdj.homEquiv_naturality_left_symm _ _).symm
      _ = (sSetTopAdj.homEquiv _ _).symm (sSetTopAdj.homEquiv _ _ (ψ _ c)) :=
          congrArg _ (Limits.Pi.lift_π _ _)
      _ = _ := Equiv.symm_apply_apply _ _
  let pt : SSet.toTop.obj (Δ[0] : SSet.{v}) :=
    (SimplexCategory.toTopHomeo ⦋0⦌).symm ⟨fun _ => 1, by simp, by simp⟩
  let x := fun c => (SSet.toTop.map (ι c)).hom pt
  have hF : ι true ≫ Limits.Pi.map (fun _ : PUnit.{v+1} => tf.{v}) =
      ι false ≫ Limits.Pi.map (fun _ => tf.{v}) :=
    Limits.Pi.hom_ext _ _ (fun _ => Limits.terminal.hom_ext _ _)
  have hJ := hinj (x true) (x false) (by
    have e : ∀ c, (SSet.toTop.map (Limits.Pi.map (fun _ : PUnit.{v+1} => tf.{v}))).hom (x c) =
        (SSet.toTop.map (ι c ≫ Limits.Pi.map (fun _ => tf.{v}))).hom pt := by
      intro c; simp [x]
    rw [e, e, hF])
  obtain ⟨γ⟩ := hJ.map g.hom.continuous
  have h1 := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  simp only [Path.source, Path.target] at h1
  have k : ∀ c, g.hom (x c) = ULift.up c := by
    intro c
    show (SSet.toTop.map (ι c) ≫ g).hom pt = _
    rw [key c]
    rfl
  rw [k, k] at h1
  exact Bool.noConfusion (congrArg ULift.down h1)

end OMAHelper

open OMAHelper in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_510536.main) := by
  intro h
  obtain ⟨-, hinj, -⟩ := h X (⊤_ _) tf (fun n => ⟨0, fun b =>
    ⟨sSetTopAdj.homEquiv _ _ (ψ _ true),
    Exists.intro 0 (Exists.intro (fun _ => b)
      ⟨le_refl 0, CategoryTheory.Limits.terminal.hom_ext _ _, rfl, fun i => i.elim0⟩)⟩⟩) PUnit
  exact key hinj
