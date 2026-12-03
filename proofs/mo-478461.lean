import OMAStatements.S_mo_478461

open CategoryTheory SimplexCategory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478461.main) := by
  intro hmain
  let K : SimplexCategory := SimplexCategory.mk 0
  let A : SimplexCategory := SimplexCategory.mk 0
  let B : SimplexCategory := SimplexCategory.mk 1
  let N : SimplexCategory := SimplexCategory.mk 1
  let α : K ⟶ A := 𝟙 (SimplexCategory.mk 0)
  let β : K ⟶ B := SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  let φ : A ⟶ N := SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  let ψ : B ⟶ N := SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  have hcomm : α ≫ φ = β ≫ ψ := by
    ext x
    rfl
  have hlen : A.len + B.len = N.len + K.len := rfl
  have hrel : OMA.S_mo_478461.RelativeBicartesian α β φ ψ :=
    (hmain K A B N α β φ ψ hcomm).mp hlen
  have hmono : Mono φ := by
    refine ⟨fun {Z} g₁ g₂ _ => ?_⟩
    ext x
    have h1 := (g₁.toOrderHom x).isLt
    have h2 := (g₂.toOrderHom x).isLt
    dsimp only [A, SimplexCategory.len_mk] at h1 h2
    omega
  let v : B ⟶ A := SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  have hu : 𝟙 A ≫ φ = φ := Category.id_comp φ
  have hv : v ≫ φ = ψ := by
    ext x
    rfl
  have hiso : IsIso φ := hrel.2.2 A φ (𝟙 A) v hmono hu hv
  have hinv := IsIso.inv_hom_id φ
  have hcomp : φ.toOrderHom ((inv φ).toOrderHom 1) = (1 : Fin 2) :=
    congr_arg (fun f : N ⟶ N => f.toOrderHom 1) hinv
  have h0 : φ.toOrderHom ((inv φ).toOrderHom 1) = (0 : Fin 2) := rfl
  rw [h0] at hcomp
  exact absurd hcomp (by decide)
