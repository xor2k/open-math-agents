import OMAStatements.S_arxiv_1809_08921
import Mathlib

open OMA.S_arxiv_1809_08921

lemma isomorphicInD_iff {G H V W : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (τ : H →* (W ≃ₗᵢ[ℝ] W)) :
    IsomorphicInD ρ τ ↔ ∃ (u : G ≃ₜ* H) (f : V ≃ₗᵢ[ℝ] W),
      ∀ g v, f (ρ g v) = τ (u g) (f v) := by
  constructor
  · rintro ⟨f, f', u, u', hf1, hf2, hu1, hu2, hρτ, _⟩
    let u_eq : G ≃ₜ* H :=
      { toFun := u'
        invFun := u
        left_inv := hu1
        right_inv := hu2
        map_mul' := fun x y => map_mul u' x y
        continuous_toFun := by first | exact u'.continuous_toFun | exact map_continuous u'
        continuous_invFun := by first | exact u.continuous_toFun | exact map_continuous u }
    let f_eq : V ≃ₗᵢ[ℝ] W :=
      { toFun := f
        invFun := f'
        left_inv := hf1
        right_inv := hf2
        map_add' := fun x y => map_add f x y
        map_smul' := fun c x => by simp
        norm_map' := fun x => by change ‖f x‖ = ‖x‖; first | exact f.norm_map x | simp }
    refine ⟨u_eq, f_eq, ?_⟩
    intro g v
    change f (ρ g v) = τ (u' g) (f v)
    have h := hρτ (u' g) v
    rw [hu1 g] at h
    exact h
  · rintro ⟨u_eq, f_eq, h⟩
    let f : V →ₗᵢ[ℝ] W :=
      { toFun := f_eq
        map_add' := fun x y => map_add f_eq x y
        map_smul' := fun c x => by simp
        norm_map' := fun x => by change ‖f_eq x‖ = ‖x‖; first | exact f_eq.norm_map x | simp }
    let f' : W →ₗᵢ[ℝ] V :=
      { toFun := f_eq.symm
        map_add' := fun x y => map_add f_eq.symm x y
        map_smul' := fun c x => by simp
        norm_map' := fun x => by
          change ‖f_eq.symm x‖ = ‖x‖
          first | exact f_eq.symm.norm_map x | simp }
    let u : H →ₜ* G :=
      { toFun := u_eq.symm
        map_one' := map_one u_eq.symm
        map_mul' := fun x y => map_mul u_eq.symm x y
        continuous_toFun := by
          first | exact u_eq.symm.continuous_toFun | exact map_continuous u_eq.symm }
    let u' : G →ₜ* H :=
      { toFun := u_eq
        map_one' := map_one u_eq
        map_mul' := fun x y => map_mul u_eq x y
        continuous_toFun := by first | exact u_eq.continuous_toFun | exact map_continuous u_eq }
    refine ⟨f, f', u, u', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      change f_eq.symm (f_eq v) = v
      first | exact f_eq.left_inv v | simp
    · intro w
      change f_eq (f_eq.symm w) = w
      first | exact f_eq.right_inv w | simp
    · intro g
      change u_eq.symm (u_eq g) = g
      first | exact u_eq.left_inv g | simp
    · intro y
      change u_eq (u_eq.symm y) = y
      first | exact u_eq.right_inv y | simp
    · intro y v
      change f_eq (ρ (u_eq.symm y) v) = τ y (f_eq v)
      have h1 := h (u_eq.symm y) v
      have hy : u_eq (u_eq.symm y) = y := by first | exact u_eq.right_inv y | simp
      rw [hy] at h1
      exact h1
    · intro g w
      change f_eq.symm (τ (u_eq g) w) = ρ g (f_eq.symm w)
      have h1 := h g (f_eq.symm w)
      have hw : f_eq (f_eq.symm w) = w := by first | exact f_eq.right_inv w | simp
      rw [hw] at h1
      rw [← h1]
      first | exact f_eq.left_inv (ρ g (f_eq.symm w)) | simp

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08921.main := by
  intros
  exact isomorphicInD_iff _ _
