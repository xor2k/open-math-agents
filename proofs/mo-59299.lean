import OMAStatements.S_mo_59299
open OMA.S_mo_59299

open Representation
open scoped TensorProduct

section
variable {k G V W : Type} [CommRing k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

noncomputable def oma_free (f : G → V →ₗ[k] W) :
    MonoidAlgebra k G →ₗ[k] V →ₗ[k] W :=
  (MonoidAlgebra.basis G k).constr k f

lemma oma_free_single (f : G → V →ₗ[k] W) (g : G) :
    oma_free f (MonoidAlgebra.single g 1) = f g := by
  rw [← MonoidAlgebra.basis_apply, oma_free, Module.Basis.constr_basis]

end

section
variable {k G V W : Type} [CommRing k] [Group G] (H : Subgroup G)
  [AddCommGroup V] [Module k V] (ρ : Representation k H V)
  [AddCommGroup W] [Module k W]

lemma oma_tensor_action (h : H) (g : G) (v : V) :
    (Representation.tprod ((leftRegular k G).comp H.subtype) ρ) h
      (MonoidAlgebra.single g 1 ⊗ₜ[k] v) =
        MonoidAlgebra.single ((h : G) * g) 1 ⊗ₜ[k] (ρ h v) := by
  simp [Representation.tprod_apply, Representation.leftRegular]

lemma oma_mk_rel (h : H) (g : G) (v : V) :
    IndV.mk H.subtype ρ ((h : G) * g) (ρ h v) =
      IndV.mk H.subtype ρ g v := by
  unfold IndV.mk
  change Coinvariants.mk (Representation.tprod ((leftRegular k G).comp H.subtype) ρ)
    (MonoidAlgebra.single ((h : G) * g) (1 : k) ⊗ₜ[k] (ρ h v)) =
    Coinvariants.mk (Representation.tprod ((leftRegular k G).comp H.subtype) ρ)
      (MonoidAlgebra.single g (1 : k) ⊗ₜ[k] v)
  rw [← oma_tensor_action H ρ]
  exact Coinvariants.mk_self_apply _ _ _

noncomputable def oma_lift (f : G → V →ₗ[k] W)
    (hf : ∀ (h : H) (g : G) (v : V), f ((h : G) * g) (ρ h v) = f g v) :
    IndV H.subtype ρ →ₗ[k] W := by
  apply Coinvariants.lift _ (TensorProduct.lift (oma_free f))
  intro h
  apply TensorProduct.ext'
  intro p v
  let T := TensorProduct.mk k (MonoidAlgebra k G) V
  change ((TensorProduct.lift (oma_free f) ∘ₗ
    (Representation.tprod ((leftRegular k G).comp H.subtype) ρ) h) ∘ₗ
    T.flip v) p = (TensorProduct.lift (oma_free f) ∘ₗ T.flip v) p
  congr 1
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro r
  change (TensorProduct.lift (oma_free f))
    ((Representation.tprod ((leftRegular k G).comp H.subtype) ρ) h
      (MonoidAlgebra.single g r ⊗ₜ[k] v)) =
    (TensorProduct.lift (oma_free f)) (MonoidAlgebra.single g r ⊗ₜ[k] v)
  have he (a : G) : MonoidAlgebra.single a r = r • MonoidAlgebra.single a (1 : k) := by
    simp [MonoidAlgebra.smul_single]
  simp only [he g, TensorProduct.smul_tmul, map_smul, oma_tensor_action,
    TensorProduct.lift.tmul, oma_free_single, hf]

lemma oma_lift_mk (f : G → V →ₗ[k] W)
    (hf : ∀ (h : H) (g : G) (v : V), f ((h : G) * g) (ρ h v) = f g v)
    (g : G) (v : V) :
    oma_lift H ρ f hf (IndV.mk H.subtype ρ g v) = f g v := by
  unfold oma_lift IndV.mk
  simp [LinearMap.comp_apply, Coinvariants.lift_mk, TensorProduct.lift.tmul, oma_free_single]

end

section
variable {k G V : Type} [CommRing k] [Group G] (H : Subgroup G)
  [AddCommGroup V] [Module k V] (ρ : Representation k H V)

def oma_coset (g : G) : G ⧸ H := QuotientGroup.mk g⁻¹

noncomputable def oma_rep (i : G ⧸ H) : G := i.out⁻¹

lemma oma_coset_rep (i : G ⧸ H) : oma_coset H (oma_rep H i) = i := by
  simp [oma_coset, oma_rep]

lemma oma_coset_eq (a b : G) :
    oma_coset H a = oma_coset H b ↔ a * b⁻¹ ∈ H := by
  simpa [oma_coset] using (QuotientGroup.eq (s := H) (a := a⁻¹) (b := b⁻¹))

noncomputable def oma_factor (g : G) : H :=
  ⟨oma_rep H (oma_coset H g) * g⁻¹,
    (oma_coset_eq H _ _).mp (oma_coset_rep H _)⟩

lemma oma_coset_mul (h : H) (g : G) : oma_coset H ((h : G) * g) = oma_coset H g := by
  apply (oma_coset_eq H _ _).mpr
  simp [mul_assoc, h.property]

lemma oma_factor_mul (h : H) (g : G) :
    oma_factor H ((h : G) * g) * h = oma_factor H g := by
  apply Subtype.ext
  change (oma_rep H (oma_coset H ((h : G) * g)) * ((h : G) * g)⁻¹) * h =
    oma_rep H (oma_coset H g) * g⁻¹
  simp [oma_coset_mul, mul_assoc]

noncomputable def oma_coord : IndV H.subtype ρ →ₗ[k] (G ⧸ H) →₀ V :=
  oma_lift H ρ (fun g => Finsupp.lsingle (oma_coset H g) ∘ₗ ρ (oma_factor H g)) (by
    intro h g v
    simp only [LinearMap.comp_apply, oma_coset_mul, ← Module.End.mul_apply,
      ← map_mul, oma_factor_mul])

lemma oma_coord_mk (g : G) (v : V) :
    oma_coord H ρ (IndV.mk H.subtype ρ g v) =
      Finsupp.single (oma_coset H g) (ρ (oma_factor H g) v) := by
  unfold oma_coord
  rw [oma_lift_mk]
  rfl

noncomputable def oma_uncoord : ((G ⧸ H) →₀ V) →ₗ[k] IndV H.subtype ρ :=
  Finsupp.lsum k (fun i => IndV.mk H.subtype ρ (oma_rep H i))

lemma oma_coord_injective : Function.Injective (oma_coord H ρ) := by
  have he : oma_uncoord H ρ ∘ₗ oma_coord H ρ = LinearMap.id := by
    apply IndV.hom_ext
    intro g
    apply LinearMap.ext
    intro v
    change oma_uncoord H ρ (oma_coord H ρ (IndV.mk H.subtype ρ g v)) =
      IndV.mk H.subtype ρ g v
    rw [oma_coord_mk, oma_uncoord, Finsupp.lsum_single]
    have hh : (oma_factor H g : G) * g = oma_rep H (oma_coset H g) := by
      simp [oma_factor, mul_assoc]
    rw [← hh]
    exact oma_mk_rel H ρ _ _ _
  have hl : Function.LeftInverse (oma_uncoord H ρ) (oma_coord H ρ) :=
    LinearMap.congr_fun he
  exact hl.injective

end

section
variable {k V I : Type} [CommRing k] [StarRing k] [AddCommGroup V] [Module k V]
  (B : V →ₗ[k] V →ₛₗ[starRingEnd k] k)

noncomputable def oma_sum_form : (I →₀ V) →ₗ[k] (I →₀ V) →ₛₗ[starRingEnd k] k :=
  Finsupp.lsum k (fun i =>
    { toFun := fun v => (B v).comp (Finsupp.lapply i)
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro y
        change B (u + v) (y i) = B u (y i) + B v (y i)
        simp
      map_smul' := by
        intro c v
        apply LinearMap.ext
        intro y
        change B (c • v) (y i) = c • B v (y i)
        simp })

lemma oma_sum_single (i : I) (v : V) (y : I →₀ V) :
    oma_sum_form B (Finsupp.single i v) y = B v (y i) := by
  unfold oma_sum_form
  rw [Finsupp.lsum_single]
  rfl

lemma oma_sum_right_single (i : I) (v : V) (z : I →₀ V) :
    oma_sum_form B z (Finsupp.single i v) = B (z i) v := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simpa only [map_add, LinearMap.add_apply, Finsupp.add_apply] using congrArg₂ (· + ·) hf hg
  | single j w =>
    rw [oma_sum_single]
    by_cases e : j = i
    · subst j
      simp
    · simp [Finsupp.single_eq_of_ne, e, Ne.symm e]

lemma oma_sum_star (hB : ∀ v w, star (B v w) = B w v) (x y : I →₀ V) :
    star (oma_sum_form B x y) = oma_sum_form B y x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simpa only [map_add, LinearMap.add_apply, star_add] using congrArg₂ (· + ·) hf hg
  | single i v => rw [oma_sum_single, oma_sum_right_single, hB]

end

section
variable {k G V : Type} [CommRing k] [StarRing k] [Group G] (H : Subgroup G)
  [AddCommGroup V] [Module k V] (ρ : Representation k H V)
  (B : V →ₗ[k] V →ₛₗ[starRingEnd k] k)

noncomputable def oma_form : IndV H.subtype ρ →ₗ[k] IndV H.subtype ρ →ₛₗ[starRingEnd k] k :=
  { toFun := fun x => (oma_sum_form B (oma_coord H ρ x)).comp (oma_coord H ρ)
    map_add' := by
      intro x y
      apply LinearMap.ext
      intro z
      change oma_sum_form B (oma_coord H ρ (x + y)) (oma_coord H ρ z) =
        oma_sum_form B (oma_coord H ρ x) (oma_coord H ρ z) +
          oma_sum_form B (oma_coord H ρ y) (oma_coord H ρ z)
      simp
    map_smul' := by
      intro c x
      apply LinearMap.ext
      intro z
      change oma_sum_form B (oma_coord H ρ (c • x)) (oma_coord H ρ z) =
        c • oma_sum_form B (oma_coord H ρ x) (oma_coord H ρ z)
      simp }

lemma oma_form_eval (x y : IndV H.subtype ρ) :
    oma_form H ρ B x y = oma_sum_form B (oma_coord H ρ x) (oma_coord H ρ y) := rfl

lemma oma_form_mk_mem
    (hB : ∀ (h : H) (v w : V), B (ρ h v) w = B v (ρ h⁻¹ w))
    (a b : G) (v w : V) (h : a * b⁻¹ ∈ H) :
    oma_form H ρ B (IndV.mk H.subtype ρ a v) (IndV.mk H.subtype ρ b w) =
      B v (ρ ⟨a * b⁻¹, h⟩ w) := by
  classical
  have e := (oma_coset_eq H a b).mpr h
  have ef : (oma_factor H a)⁻¹ * oma_factor H b = ⟨a * b⁻¹, h⟩ := by
    apply Subtype.ext
    change (oma_rep H (oma_coset H a) * a⁻¹)⁻¹ *
      (oma_rep H (oma_coset H b) * b⁻¹) = a * b⁻¹
    rw [e]
    group
  rw [oma_form_eval, oma_coord_mk, oma_coord_mk, oma_sum_single]
  rw [e, Finsupp.single_eq_same, hB, ← Module.End.mul_apply, ← map_mul, ef]

lemma oma_form_mk_not_mem
    (a b : G) (v w : V) (h : a * b⁻¹ ∉ H) :
    oma_form H ρ B (IndV.mk H.subtype ρ a v) (IndV.mk H.subtype ρ b w) = 0 := by
  classical
  have e : oma_coset H a ≠ oma_coset H b := fun he => h ((oma_coset_eq H a b).mp he)
  rw [oma_form_eval, oma_coord_mk, oma_coord_mk, oma_sum_single,
    Finsupp.single_eq_of_ne e]
  simp

end

section
variable {k G V W : Type} [CommRing k] [Group G] (H : Subgroup G)
  [AddCommGroup V] [Module k V] (ρ : Representation k H V)
  [AddCommGroup W] [Module k W]

lemma oma_ind_ext {f g : IndV H.subtype ρ →ₗ[k] W}
    (h : ∀ a v, f (IndV.mk H.subtype ρ a v) = g (IndV.mk H.subtype ρ a v)) :
    f = g := by
  apply IndV.hom_ext
  intro a
  exact LinearMap.ext (h a)

end

theorem OMA.solution : type_of% @OMA.S_mo_59299.main := by
  intro k G V _ _ _ H _ _ ρ B hB hρ
  classical
  let C := oma_form H ρ B
  let A := Representation.ind H.subtype ρ
  let m := IndV.mk H.subtype ρ
  have hs (x y : IndV H.subtype ρ) : star (C x y) = C y x :=
    oma_sum_star B hB _ _
  have hp (g a b : G) (v w : V) :
      C (A g (m a v)) (m b w) = C (m a v) (A g⁻¹ (m b w)) := by
    change oma_form H ρ B (Representation.ind H.subtype ρ g (IndV.mk H.subtype ρ a v))
        (IndV.mk H.subtype ρ b w) =
      oma_form H ρ B (IndV.mk H.subtype ρ a v)
        (Representation.ind H.subtype ρ g⁻¹ (IndV.mk H.subtype ρ b w))
    simp only [Representation.ind_mk]
    have he : (a * g⁻¹) * b⁻¹ = a * (b * (g⁻¹)⁻¹)⁻¹ := by
      simp [mul_assoc]
    by_cases h : (a * g⁻¹) * b⁻¹ ∈ H
    · have h' : a * (b * (g⁻¹)⁻¹)⁻¹ ∈ H := he ▸ h
      rw [oma_form_mk_mem H ρ B hρ _ _ _ _ h, oma_form_mk_mem H ρ B hρ _ _ _ _ h']
      have hh : (⟨_, h⟩ : H) = ⟨_, h'⟩ := Subtype.ext he
      rw [hh]
    · have h' : a * (b * (g⁻¹)⁻¹)⁻¹ ∉ H := he ▸ h
      rw [oma_form_mk_not_mem H ρ B _ _ _ _ h,
        oma_form_mk_not_mem H ρ B _ _ _ _ h']
  have hl (g a : G) (v : V) (y : IndV H.subtype ρ) :
      C (A g (m a v)) y = C (m a v) (A g⁻¹ y) := by
    have hh : C.flip (A g (m a v)) = (C.flip (m a v)).comp (A g⁻¹) := by
      apply oma_ind_ext H ρ
      intro b w
      change C (m b w) (A g (m a v)) = C (A g⁻¹ (m b w)) (m a v)
      simpa only [hs] using congrArg star (hp g a b v w)
    have he : C y (A g (m a v)) = C (A g⁻¹ y) (m a v) :=
      LinearMap.congr_fun hh y
    simpa only [hs] using congrArg star he
  refine ⟨C, hs, ?_, ?_, ?_⟩
  · intro g x y
    have hh : (C.flip y).comp (A g) = C.flip (A g⁻¹ y) := by
      apply oma_ind_ext H ρ
      intro a v
      exact hl g a v y
    exact LinearMap.congr_fun hh x
  · intro v w
    have h : (1 : G) * (1 : G)⁻¹ ∈ H := by simp
    have he : (⟨_, h⟩ : H) = 1 := by
      apply Subtype.ext
      simp
    change oma_form H ρ B (m 1 v) (m 1 w) = B v w
    rw [oma_form_mk_mem H ρ B hρ 1 1 v w h, he]
    simp
  · intro hnd x hx
    apply oma_coord_injective H ρ
    apply Finsupp.ext
    intro i
    rw [map_zero, Finsupp.zero_apply]
    apply hnd
    intro w
    have hq := oma_coset_rep H i
    have hf : oma_factor H (oma_rep H i) = 1 := by
      apply Subtype.ext
      change oma_rep H (oma_coset H (oma_rep H i)) * (oma_rep H i)⁻¹ = 1
      rw [hq, mul_inv_cancel]
    have hh := hx (m (oma_rep H i) w)
    change oma_form H ρ B x (IndV.mk H.subtype ρ (oma_rep H i) w) = 0 at hh
    rw [oma_form_eval, oma_coord_mk, hf, hq] at hh
    simpa [oma_sum_right_single] using hh
