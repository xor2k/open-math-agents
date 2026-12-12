import OMAStatements.S_mo_415269
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open OMA.S_mo_415269
open scoped BigOperators

namespace OMA.SelfDual

variable {G : Type} [Group G] (H : Subgroup G)
variable {k : Type} [Field k] {χ : H →* k}

private abbrev Cosets := Quotient (rightCosetSetoid G H)

private def coset (x : G) : Cosets H := Quotient.mk _ x

private theorem coset_mul (h : H) (x : G) :
    coset H ((h : G) * x) = coset H x :=
  Eq.symm (Quotient.sound (s := rightCosetSetoid G H) ⟨h, rfl⟩)

private theorem coset_out (q : Cosets H) : coset H q.out = q :=
  Quotient.out_eq q

private noncomputable def factor (x : G) : H :=
  ⟨x * (coset H x).out⁻¹, by
    have hex : ∃ h : H, (h : G) * (coset H x).out = x :=
      Quotient.exact (coset_out H (coset H x))
    obtain ⟨h, hh⟩ := hex
    have he : x * (coset H x).out⁻¹ = (h : G) := by
      calc
        x * (coset H x).out⁻¹ = ((h : G) * (coset H x).out) * (coset H x).out⁻¹ :=
          congrArg (fun z => z * (coset H x).out⁻¹) hh.symm
        _ = h := by simp [mul_assoc]
    exact he ▸ h.property⟩

private theorem factor_spec (x : G) : (factor H x : G) * (coset H x).out = x := by
  change (x * (coset H x).out⁻¹) * (coset H x).out = x
  simp [mul_assoc]

private theorem factor_mul (h : H) (x : G) :
    factor H ((h : G) * x) = h * factor H x := by
  apply Subtype.ext
  change ((h : G) * x) * (coset H ((h : G) * x)).out⁻¹ =
    (h : G) * (x * (coset H x).out⁻¹)
  rw [coset_mul, mul_assoc]

private theorem factor_out (q : Cosets H) : factor H q.out = 1 := by
  apply Subtype.ext
  change q.out * (coset H q.out).out⁻¹ = (1 : G)
  rw [coset_out, mul_inv_cancel]

variable {H}

private theorem value_eq (f : IndRep G H k χ) (x : G) :
    f.1 x = χ (factor H x) * f.1 (coset H x).out :=
  (congrArg f.1 (factor_spec H x).symm).trans (f.2 _ _)

private noncomputable def evaluation : IndRep G H k χ →ₗ[k] (Cosets H → k) where
  toFun f q := f.1 q.out
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem eval_injective :
    Function.Injective (evaluation : IndRep G H k χ →ₗ[k] (Cosets H → k)) := by
  intro f₁ f₂ he
  apply Subtype.ext
  funext x
  exact (value_eq f₁ x).trans
    ((congrArg (fun a => χ (factor H x) * a)
      (congrFun he (coset H x))).trans (value_eq f₂ x).symm)

private noncomputable def extend (a : Cosets H → k) : IndRep G H k χ :=
  ⟨fun x => χ (factor H x) * a (coset H x), fun h x => by
    change χ (factor H ((h : G) * x)) * a (coset H ((h : G) * x)) =
      χ h * (χ (factor H x) * a (coset H x))
    rw [factor_mul, coset_mul, map_mul, mul_assoc]⟩

private theorem extend_out (a : Cosets H → k) (q : Cosets H) :
    (extend (χ := χ) a).1 q.out = a q := by
  change χ (factor H q.out) * a (coset H q.out) = a q
  rw [factor_out, coset_out, map_one, one_mul]

private def cosetTranslate (g : G) : Cosets H → Cosets H :=
  Quotient.lift (fun x => coset H (x * g)) (fun x y hxy => by
    obtain ⟨h, hh⟩ := hxy
    exact Quotient.sound ⟨h, by rw [← mul_assoc, hh]⟩)

private def cosetPerm (g : G) : Cosets H ≃ Cosets H where
  toFun := cosetTranslate g
  invFun := cosetTranslate g⁻¹
  left_inv q := Quotient.inductionOn q fun x => by
    change coset H ((x * g) * g⁻¹) = coset H x
    simp [mul_assoc]
  right_inv q := Quotient.inductionOn q fun x => by
    change coset H ((x * g⁻¹) * g) = coset H x
    simp [mul_assoc]

variable [Fintype (Cosets H)]

private noncomputable def pairing : IndRep G H k χ →ₗ[k] (IndRep G H k χ →ₗ[k] k) where
  toFun f :=
    { toFun := fun u => ∑ q : Cosets H, f.1 q.out * u.1 q.out
      map_add' := fun u v => by
        change (∑ q : Cosets H, f.1 q.out * (u.1 q.out + v.1 q.out)) = _
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        change (∑ q : Cosets H, f.1 q.out * (c * u.1 q.out)) =
          c * ∑ q : Cosets H, f.1 q.out * u.1 q.out
        simp only [Finset.mul_sum, mul_left_comm] }
  map_add' f u := by
    apply LinearMap.ext
    intro v
    change (∑ q : Cosets H, (f.1 q.out + u.1 q.out) * v.1 q.out) =
      (∑ q : Cosets H, f.1 q.out * v.1 q.out) + (∑ q : Cosets H, u.1 q.out * v.1 q.out)
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    apply LinearMap.ext
    intro v
    change (∑ q : Cosets H, (c * f.1 q.out) * v.1 q.out) =
      c * ∑ q : Cosets H, f.1 q.out * v.1 q.out
    simp only [Finset.mul_sum, mul_assoc]

private theorem pairing_injective :
    Function.Injective (pairing : IndRep G H k χ →ₗ[k] (IndRep G H k χ →ₗ[k] k)) := by
  classical
  intro f u he
  apply eval_injective
  funext q
  have test (v : IndRep G H k χ) :
      pairing v (extend (Pi.single q (1 : k))) = v.1 q.out := by
    change (∑ r : Cosets H, v.1 r.out * (extend (χ := χ) (Pi.single q (1 : k))).1 r.out) = _
    simp only [extend_out]
    rw [Fintype.sum_eq_single q]
    · simp
    · intro r hr
      simp [Pi.single_eq_of_ne hr]
  exact (test f).symm.trans ((LinearMap.congr_fun he _).trans (test u))

private theorem pairing_translate (hquad : ∀ h : H, χ h * χ h = 1)
    (g : G) (f u : IndRep G H k χ) :
    pairing (rightAct g f) u = pairing f (rightAct g⁻¹ u) := by
  let F (q : Cosets H) : k := f.1 q.out * u.1 (q.out * g⁻¹)
  change (∑ q : Cosets H, f.1 (q.out * g) * u.1 q.out) = ∑ q, F q
  rw [← Equiv.sum_comp (cosetPerm (H := H) g) F]
  apply Finset.sum_congr rfl
  intro q _
  let x := q.out * g
  have hx : x * g⁻¹ = q.out := by simp [x, mul_assoc]
  have hq : cosetPerm g q = coset H x :=
    congrArg (cosetPerm g) (coset_out H q).symm
  rw [hq]
  change f.1 x * u.1 q.out =
    f.1 (coset H x).out * u.1 ((coset H x).out * g⁻¹)
  have hu := u.2 (factor H x) ((coset H x).out * g⁻¹)
  rw [← mul_assoc, factor_spec, hx] at hu
  rw [value_eq f x, hu, mul_mul_mul_comm, hquad, one_mul]

theorem selfDual (hquad : ∀ h : H, χ h * χ h = 1) :
    ∃ e : IndRep G H k χ ≃ₗ[k] (IndRep G H k χ →ₗ[k] k),
      ∀ (g : G) (f u : IndRep G H k χ),
        e (rightAct g f) u = e f (rightAct g⁻¹ u) := by
  let _ : FiniteDimensional k (IndRep G H k χ) :=
    FiniteDimensional.of_injective evaluation eval_injective
  let e := (pairing (χ := χ)).linearEquivOfInjective pairing_injective
    (Subspace.dual_finrank_eq (K := k) (V := IndRep G H k χ)).symm
  refine ⟨e, fun g f u => ?_⟩
  exact pairing_translate hquad g f u

end OMA.SelfDual

theorem OMA.solution : type_of% @OMA.S_mo_415269.main := by
  intro G _ H _ k _ χ hquad
  exact OMA.SelfDual.selfDual hquad
