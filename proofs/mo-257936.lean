import OMAStatements.S_mo_257936

namespace OMA.P257936

open OMA.S_mo_257936
open Filter Set
open scoped Topology

private abbrev e₁ : V := (1, 0)
private abbrev e₂ : V := (0, 1)

private def signedBasis : Set V := {e₁, -e₁, e₂, -e₂}

private def signedGroup : Subgroup (V ≃ₗ[ℂ] V) where
  carrier := {g | MapsTo g signedBasis signedBasis ∧ MapsTo g.symm signedBasis signedBasis}
  one_mem' := ⟨fun _ h ↦ h, fun _ h ↦ h⟩
  mul_mem' ha hb := ⟨ha.1.comp hb.1, hb.2.comp ha.2⟩
  inv_mem' ha := ⟨ha.2, ha.1⟩

private abbrev G := ↥signedGroup

private theorem image_signedBasis (g : G) {x : V} (hx : x ∈ signedBasis) :
    g.1 x ∈ signedBasis :=
  g.2.1 hx

private theorem coordinates (x : V) : x.1 • e₁ + x.2 • e₂ = x := by
  ext <;> simp [e₁, e₂]

private theorem map_coordinates (g : V ≃ₗ[ℂ] V) (x : V) :
    g x = x.1 • g e₁ + x.2 • g e₂ := by
  rw [← map_smul, ← map_smul, ← map_add, coordinates]

private theorem eq_of_basis {g h : V ≃ₗ[ℂ] V}
    (h₁ : g e₁ = h e₁) (h₂ : g e₂ = h e₂) : g = h := by
  apply LinearEquiv.ext
  intro x
  rw [map_coordinates g, map_coordinates h, h₁, h₂]

private instance : Finite G := by
  have : Finite ↥signedBasis := by unfold signedBasis; infer_instance
  let images (g : G) : ↥signedBasis × ↥signedBasis :=
    (⟨g.1 e₁, image_signedBasis g (by simp [signedBasis])⟩,
     ⟨g.1 e₂, image_signedBasis g (by simp [signedBasis])⟩)
  apply Finite.of_injective images
  intro g h heq
  apply Subtype.ext
  exact eq_of_basis (congrArg (fun p ↦ p.1.val) heq) (congrArg (fun p ↦ p.2.val) heq)

private abbrev ρ : G →* V ≃ₗ[ℂ] V := signedGroup.subtype

private def flip : V ≃ₗ[ℂ] V :=
  (LinearEquiv.refl ℂ ℂ).prodCongr (LinearEquiv.neg ℂ)

private def swap : V ≃ₗ[ℂ] V := LinearEquiv.prodComm ℂ ℂ ℂ

private theorem flip_apply (x : V) : flip x = (x.1, -x.2) := rfl
private theorem swap_apply (x : V) : swap x = (x.2, x.1) := rfl

private theorem flip_maps : MapsTo flip signedBasis signedBasis := by
  intro x hx
  simp only [signedBasis, mem_insert_iff, mem_singleton_iff] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl <;> simp [flip_apply, e₁, e₂]

private theorem swap_maps : MapsTo swap signedBasis signedBasis := by
  intro x hx
  simp only [signedBasis, mem_insert_iff, mem_singleton_iff] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl <;> simp [swap_apply, e₁, e₂]

private def flipG : G := ⟨flip, flip_maps, flip_maps⟩
private def swapG : G := ⟨swap, swap_maps, swap_maps⟩

private abbrev R : Subgroup G := Subgroup.zpowers flipG

private theorem fixed_iff (x : V) : (∀ r ∈ R, ρ r x = x) ↔ x.2 = 0 := by
  constructor
  · intro h
    have hn : -x.2 = x.2 := congrArg Prod.snd (h flipG (Subgroup.mem_zpowers flipG))
    linear_combination (-1 / 2 : ℂ) * hn
  · intro hx g hg
    have hflip : flipG ∈ MulAction.stabilizer G x := MulAction.mem_stabilizer_iff.mpr (by
      change flip x = x
      ext <;> simp [flip_apply, hx])
    exact MulAction.mem_stabilizer_iff.mp ((Subgroup.zpowers_le.mpr hflip) hg)

private def axes : Set V := {x | x.1 = 0 ∨ x.2 = 0}

private theorem sat_eq_axes : sat ρ R = axes := by
  ext x
  constructor
  · rintro ⟨g, y, hy, rfl⟩
    have hy' := (fixed_iff y).mp hy
    change g.1 y ∈ axes
    rw [map_coordinates, hy', zero_smul, add_zero]
    have h := image_signedBasis g (x := e₁) (by simp [signedBasis])
    simp only [signedBasis, mem_insert_iff, mem_singleton_iff] at h
    rcases h with h | h | h | h <;> simp [h, axes, e₁, e₂]
  · intro hx
    change x.1 = 0 ∨ x.2 = 0 at hx
    rcases hx with h | h
    · refine ⟨swapG, swap x, (fixed_iff _).mpr h, ?_⟩
      change swap (swap x) = x
      rfl
    · exact ⟨1, x, (fixed_iff _).mpr h, rfl⟩

private noncomputable def freePolynomial : MvPolynomial (Fin 2) ℂ :=
  let X := MvPolynomial.X (R := ℂ) (0 : Fin 2)
  let Y := MvPolynomial.X (R := ℂ) (1 : Fin 2)
  X * Y * (X - Y) * (X + Y)

private theorem eval_freePolynomial (x : V) :
    MvPolynomial.eval ![x.1, x.2] freePolynomial =
      x.1 * x.2 * (x.1 - x.2) * (x.1 + x.2) := by
  simp [freePolynomial]

private theorem genericallyFree :
    ∃ f : MvPolynomial (Fin 2) ℂ, f ≠ 0 ∧
      ∀ x : V, MvPolynomial.eval ![x.1, x.2] f ≠ 0 → ∀ g : G, ρ g x = x → g = 1 := by
  refine ⟨freePolynomial, ?_, ?_⟩
  · intro hz
    have he := eval_freePolynomial ((1, 2) : V)
    rw [hz, map_zero] at he
    norm_num at he
  · intro x hx g hg
    rw [eval_freePolynomial] at hx
    have h₁ : x.1 ≠ 0 := by intro h; exact hx (by simp [h])
    have h₂ : x.2 ≠ 0 := by intro h; exact hx (by simp [h])
    have hd : x.1 ≠ x.2 := by intro h; exact hx (by simp [h])
    have hs : x.1 ≠ -x.2 := by intro h; exact hx (by simp [h])
    have hneg₁ : x.1 ≠ -x.1 := by
      intro h
      exact h₁ (by linear_combination (1 / 2 : ℂ) * h)
    have hneg₂ : x.2 ≠ -x.2 := by
      intro h
      exact h₂ (by linear_combination (1 / 2 : ℂ) * h)
    have hm₁ := image_signedBasis g (x := e₁) (by simp [signedBasis])
    have hm₂ := image_signedBasis g (x := e₂) (by simp [signedBasis])
    simp only [signedBasis, mem_insert_iff, mem_singleton_iff] at hm₁ hm₂
    change g.1 x = x at hg
    rw [map_coordinates] at hg
    have hf := congrArg Prod.fst hg.symm
    have hsnd := congrArg Prod.snd hg.symm
    have hfix : g.1 e₁ = e₁ ∧ g.1 e₂ = e₂ := by
      rcases hm₁ with ha | ha | ha | ha <;>
        rcases hm₂ with hb | hb | hb | hb <;>
        simp [ha, hb, e₁, e₂, Prod.smul_mk, smul_eq_mul] at hf hsnd ⊢ <;>
        contradiction
    exact Subtype.ext (eq_of_basis hfix.1 hfix.2)

private theorem isClosed_axes : IsClosed axes := by
  exact (isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_snd continuous_const)

private theorem axes_smul (t : ℝ) (x : V) (hx : x ∈ axes) : t • x ∈ axes := by
  rcases hx with hx | hx
  · exact Or.inl (by simp [hx])
  · exact Or.inr (by simp [hx])

private theorem axis_velocity (w : V) (hw : w ∈ axes) : velocity axes 0 w := by
  refine ⟨fun t : ℝ ↦ t • w, zero_smul _ _, ?_, Eventually.of_forall ?_⟩
  · simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
  · exact fun t ↦ axes_smul t w hw

private theorem velocity_mem_axes {w : V} (hw : velocity axes 0 w) : w ∈ axes := by
  rcases hw with ⟨c, hc, hderiv, haxes⟩
  have hlim := hderiv.tendsto_slope_zero
  simp only [zero_add, hc, sub_zero] at hlim
  apply isClosed_axes.mem_of_tendsto hlim
  filter_upwards [haxes.filter_mono nhdsWithin_le_nhds] with t ht
  exact axes_smul t⁻¹ (c t) ht

end OMA.P257936

open OMA.S_mo_257936 OMA.P257936 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257936.main) := by
  intro h
  have h0 : (0 : V) ∈ sat ρ R := by rw [sat_eq_axes]; exact Or.inl rfl
  have hu : velocity (sat ρ R) 0 e₁ := by
    rw [sat_eq_axes]
    exact axis_velocity e₁ (Or.inr rfl)
  have hv : velocity (sat ρ R) 0 e₂ := by
    rw [sat_eq_axes]
    exact axis_velocity e₂ (Or.inl rfl)
  have hsum := h G ρ genericallyFree R 0 h0 e₁ e₂ hu hv
  rw [sat_eq_axes] at hsum
  have hm := velocity_mem_axes hsum
  simp [axes, e₁, e₂] at hm
