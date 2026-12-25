import OMAStatements.S_mo_92495

open OMA.S_mo_92495

namespace OMA.P92495

variable {K V : Type} [CommRing K] [AddCommGroup V] [Module K V]

theorem mem_img (γ : V ≃ₗ[K] V) (L : AddSubgroup V) (x : V) : x ∈ img γ L ↔ ∃ y ∈ L, γ y = x := by
  unfold img
  exact AddSubgroup.mem_map

theorem scaled_apply (f : Kˣ) (ψ : V →ₗ[K] V →ₗ[K] K) (x y : V) :
    scaled f ψ x y = (↑f⁻¹ : K) * ψ x y := by
  simp [scaled]

theorem key (R : Subring K) (ψ : V →ₗ[K] V →ₗ[K] K) (γ : V ≃ₗ[K] V) (f : Kˣ) (u : (↥R)ˣ)
    (hγ : ∀ x y, ψ (γ x) (γ y) = (f : K) * ((u : ↥R) : K) * ψ x y) (x y : V) :
    scaled f ψ (γ x) (γ y) = ((u : ↥R) : K) * ψ x y := by
  rw [scaled_apply, hγ, mul_assoc, Units.inv_mul_cancel_left]

theorem unit_cancel (R : Subring K) (u : (↥R)ˣ) (p : K) (h : ((u : ↥R) : K) * p ∈ R) : p ∈ R := by
  have h1 : (((u⁻¹ : (↥R)ˣ) : ↥R) : K) * ((u : ↥R) : K) = 1 := by
    rw [← Subring.coe_mul, Units.inv_mul, Subring.coe_one]
  have h2 : p = (((u⁻¹ : (↥R)ˣ) : ↥R) : K) * (((u : ↥R) : K) * p) := by
    rw [← mul_assoc, h1, one_mul]
  rw [h2]
  exact R.mul_mem (SetLike.coe_mem _) h

theorem dual_img (R : Subring K) (ψ : V →ₗ[K] V →ₗ[K] K) (L : AddSubgroup V) (γ : V ≃ₗ[K] V) (f : Kˣ)
    (u : (↥R)ˣ) (hγ : ∀ x y, ψ (γ x) (γ y) = (f : K) * ((u : ↥R) : K) * ψ x y) :
    dualFor R (scaled f ψ) (img γ L) = img γ (dualFor R ψ L) := by
  ext x
  rw [mem_img]
  constructor
  · intro hx
    refine ⟨γ.symm x, ?_, γ.apply_symm_apply x⟩
    intro y hy
    have h1 : scaled f ψ x (γ y) ∈ R := hx (γ y) ((mem_img γ L _).2 ⟨y, hy, rfl⟩)
    have h2 : scaled f ψ x (γ y) = ((u : ↥R) : K) * ψ (γ.symm x) y := by
      have := key R ψ γ f u hγ (γ.symm x) y
      rwa [γ.apply_symm_apply] at this
    rw [h2] at h1
    exact unit_cancel R u _ h1
  · rintro ⟨z, hz, rfl⟩
    intro y hy
    obtain ⟨b, hb, rfl⟩ := (mem_img γ L y).1 hy
    rw [key R ψ γ f u hγ]
    exact R.mul_mem (SetLike.coe_mem _) (hz b hb)

end OMA.P92495

open OMA.P92495

theorem OMA.solution : type_of% @OMA.S_mo_92495.main := by
  intro K V _ _ _ R ψ L γ f u hγ hLL
  have h3 := dual_img R ψ L γ f u hγ
  refine ⟨?_, key R ψ γ f u hγ, h3, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := (mem_img γ L x).1 hx
    obtain ⟨b, hb, rfl⟩ := (mem_img γ L y).1 hy
    rw [key R ψ γ f u hγ]
    exact R.mul_mem (SetLike.coe_mem _) (hLL a ha b hb)
  · rw [h3]
    exact AddSubgroup.relIndex_map_map_of_injective L (dualFor R ψ L) γ.injective
  · intro h
    rw [h3, h]
  · intro m x
    have e : ∀ y, ((m : K) • scaled f ψ) x y = scaled f ψ (m • x) y := by
      intro y
      simp [nsmul_eq_mul]
    constructor
    · intro h y hy
      have h1 : ((m : K) • scaled f ψ) x y ∈ R := h y hy
      rw [e] at h1
      exact h1
    · intro h y hy
      have h1 : scaled f ψ (m • x) y ∈ R := h y hy
      rw [← e] at h1
      exact h1
  · intro m hsub hm
    refine ⟨fun φ hφ x hx => hφ x (hsub hx), ?_⟩
    intro φ hφ x hx
    have e : (m • φ) x = φ (m • x) := by simp
    rw [e]
    exact hφ _ (hm x hx)
