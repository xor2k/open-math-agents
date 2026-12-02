import OMAStatements.S_mo_100857
import Mathlib

open scoped TensorProduct

namespace Aux
open OMA.S_mo_100857
variable {H : Type} [Ring H] [HopfAlgebra ℂ H]

theorem iso_refl (A : Rep H) : A.Iso A := ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl⟩

theorem iso_symm {A B : Rep H} (h : A.Iso B) : B.Iso A := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun g v => ?_⟩
  apply e.injective
  rw [he]; simp

theorem iso_trans {A B C : Rep H} (h : A.Iso B) (h' : B.Iso C) : A.Iso C := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨e.trans f, fun g v => by simp [he, hf]⟩

theorem tensor_congr {A B C D : Rep H} (h : A.Iso B) (h' : C.Iso D) :
    (A.tensor C).Iso (B.tensor D) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  refine ⟨TensorProduct.congr e f, fun g v => ?_⟩
  have key : ∀ x : H ⊗[ℂ] H,
      (TensorProduct.congr e f).toLinearMap ∘ₗ
        (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
          (Algebra.TensorProduct.map A.ρ C.ρ x)) =
      (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
          (Algebra.TensorProduct.map B.ρ D.ρ x)) ∘ₗ (TensorProduct.congr e f).toLinearMap := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      apply TensorProduct.ext'
      intro v w
      simp [Module.endTensorEndAlgHom_apply, he, hf]
    | add x y hx hy =>
      simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  exact LinearMap.congr_fun (key (Coalgebra.comul g)) v

theorem triv_tensor (U A : Rep H) (φ : U.V ≃ₗ[ℂ] ℂ)
    (hU : ∀ (h : H) (u : U.V), U.ρ h u = (Coalgebra.counit h : ℂ) • u) :
    (U.tensor A).Iso A := by
  refine ⟨(TensorProduct.congr φ (LinearEquiv.refl ℂ A.V)).trans (TensorProduct.lid ℂ A.V),
    fun g v => ?_⟩
  set e := (TensorProduct.congr φ (LinearEquiv.refl ℂ A.V)).trans (TensorProduct.lid ℂ A.V)
  have key : ∀ x : H ⊗[ℂ] H,
      e.toLinearMap ∘ₗ
        (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
          (Algebra.TensorProduct.map U.ρ A.ρ x)) =
      A.ρ (TensorProduct.lid ℂ H (LinearMap.rTensor H (Coalgebra.counit (R := ℂ)) x)) ∘ₗ
        e.toLinearMap := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      apply TensorProduct.ext'
      intro c w
      simp [e, Module.endTensorEndAlgHom_apply, hU, smul_smul]
    | add x y hx hy =>
      simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  have := LinearMap.congr_fun (key (Coalgebra.comul g)) v
  rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at this
  exact this

theorem unit_tensor (A : Rep H) : (Rep.unit.tensor A).Iso A :=
  triv_tensor Rep.unit A (LinearEquiv.refl ℂ ℂ) (fun h u => by
    show algebraMap ℂ (Module.End ℂ ℂ) (Coalgebra.counit h) u = _
    exact Module.algebraMap_end_apply _ _ _ _ _)

def IsChar (A : Rep H) (χ : H →ₐ[ℂ] ℂ) : Prop := ∀ (h : H) (v : A.V), A.ρ h v = χ h • v

theorem exists_char (A : Rep H) (hA : Module.finrank ℂ A.V = 1) : ∃ χ, IsChar A χ := by
  let b : Module.Basis (Fin 1) ℂ A.V := Module.finBasisOfFinrankEq ℂ A.V hA
  have hx : ∀ x : A.V, x = b.coord 0 x • b 0 := by
    intro x
    have := b.sum_repr x
    simpa using this.symm
  have scal : ∀ (f : Module.End ℂ A.V) (x : A.V), f x = b.coord 0 (f (b 0)) • x := by
    intro f x
    conv_lhs => rw [hx x, map_smul, hx (f (b 0)), smul_smul]
    conv_rhs => rw [hx x, smul_smul]
    rw [mul_comm]
  let φ : Module.End ℂ A.V →ₐ[ℂ] ℂ := AlgHom.ofLinearMap
    ((b.coord 0) ∘ₗ LinearMap.applyₗ (b 0)) (by simp)
    (fun f g => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.applyₗ_apply_apply,
        Module.End.mul_apply]
      rw [scal f (g (b 0)), map_smul, smul_eq_mul])
  refine ⟨φ.comp A.ρ, fun h v => ?_⟩
  rw [scal (A.ρ h) v]
  rfl

theorem char_tensor {A B : Rep H} {χ ψ : H →ₐ[ℂ] ℂ} (hA : IsChar A χ) (hB : IsChar B ψ) :
    IsChar (A.tensor B) (WithConv.ofConv (WithConv.toConv χ * WithConv.toConv ψ)) := by
  have key : ∀ x : H ⊗[ℂ] H,
      (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
          (Algebra.TensorProduct.map A.ρ B.ρ x)) =
      (Algebra.TensorProduct.lmul' ℂ (Algebra.TensorProduct.map χ ψ x)) • LinearMap.id := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      apply TensorProduct.ext'
      intro v w
      simp [Module.endTensorEndAlgHom_apply]
      rw [hA a v, hB b w, TensorProduct.smul_tmul_smul]
    | add x y hx hy =>
      simp only [map_add, hx, hy, add_smul]
  intro h v
  have := LinearMap.congr_fun (key (Coalgebra.comul h)) v
  rw [AlgHom.convMul_def]
  exact this

theorem char_unit : IsChar (Rep.unit (H := H)) (WithConv.ofConv 1) := by
  intro h v
  show algebraMap ℂ (Module.End ℂ ℂ) (Coalgebra.counit h) v = _
  exact Module.algebraMap_end_apply _ _ _ _ _

theorem char_eq_of_iso {A B : Rep H} {χ ψ : H →ₐ[ℂ] ℂ} (hA : IsChar A χ) (hB : IsChar B ψ)
    (hd : Module.finrank ℂ A.V = 1) (h : A.Iso B) : χ = ψ := by
  obtain ⟨e, he⟩ := h
  have : Nontrivial A.V := Module.nontrivial_of_finrank_eq_succ hd
  obtain ⟨v, hv⟩ := exists_ne (0 : A.V)
  have hev : e v ≠ 0 := by simpa using hv
  ext g
  have := he g v
  rw [hA, hB, map_smul] at this
  exact smul_left_injective ℂ hev this

theorem iso_of_char {A B : Rep H} {χ : H →ₐ[ℂ] ℂ} (hA : IsChar A χ) (hB : IsChar B χ)
    (hd : Module.finrank ℂ A.V = Module.finrank ℂ B.V) : A.Iso B := by
  obtain e := LinearEquiv.ofFinrankEq A.V B.V hd
  exact ⟨e, fun h v => by rw [hA, hB, map_smul]⟩

theorem conv_comm_of_inv (χ ψ : H →ₐ[ℂ] ℂ)
    (h : WithConv.toConv ψ * WithConv.toConv χ = 1) :
    WithConv.toConv χ * WithConv.toConv ψ = 1 := by
  let y : H →ₐ[ℂ] ℂ := AlgHom.ofLinearMap (χ.toLinearMap ∘ₗ HopfAlgebra.antipode ℂ)
    (by simp) (fun a b => by
      simp [HopfAlgebra.antipode_mul_antidistrib, mul_comm])
  have hy : WithConv.toConv χ * WithConv.toConv y = 1 := by
    apply WithConv.ofConv_injective
    apply AlgHom.toLinearMap_injective
    apply WithConv.toConv_injective
    rw [AlgHom.toLinearMap_convMul, AlgHom.toLinearMap_convOne]
    have e := LinearMap.algHom_comp_convMul_distrib χ (WithConv.toConv LinearMap.id)
      (WithConv.toConv (HopfAlgebra.antipode ℂ (A := H)))
    rw [LinearMap.id_mul_antipode] at e
    apply WithConv.ofConv_injective
    simp only [LinearMap.comp_id] at e
    change (WithConv.toConv χ.toLinearMap * WithConv.toConv (χ.toLinearMap ∘ₗ HopfAlgebra.antipode ℂ)).ofConv = _
    rw [← e]
    ext x
    simp [LinearMap.convOne_apply]
  have hy' : WithConv.toConv y * WithConv.toConv χ = 1 := by
    apply WithConv.ofConv_injective
    apply AlgHom.toLinearMap_injective
    apply WithConv.toConv_injective
    rw [AlgHom.toLinearMap_convMul, AlgHom.toLinearMap_convOne]
    have e := LinearMap.algHom_comp_convMul_distrib χ
      (WithConv.toConv (HopfAlgebra.antipode ℂ (A := H))) (WithConv.toConv LinearMap.id)
    rw [LinearMap.antipode_mul_id] at e
    apply WithConv.ofConv_injective
    simp only [LinearMap.comp_id] at e
    change (WithConv.toConv (χ.toLinearMap ∘ₗ HopfAlgebra.antipode ℂ) * WithConv.toConv χ.toLinearMap).ofConv = _
    rw [← e]
    ext x
    simp [LinearMap.convOne_apply]
  have : WithConv.toConv ψ = WithConv.toConv y := by
    calc WithConv.toConv ψ = WithConv.toConv ψ * (WithConv.toConv χ * WithConv.toConv y) := by
          rw [hy, mul_one]
      _ = WithConv.toConv y := by rw [← mul_assoc, h, one_mul]
  rw [this, hy]

theorem key (X Xs : Rep H) (hX : Module.finrank ℂ X.V = 1) (hXs : Module.finrank ℂ Xs.V = 1)
    (h : (Xs.tensor X).Iso Rep.unit) : (X.tensor Xs).Iso Rep.unit := by
  obtain ⟨χ, hχ⟩ := exists_char X hX
  obtain ⟨ψ, hψ⟩ := exists_char Xs hXs
  have h1 := char_eq_of_iso (char_tensor hψ hχ) char_unit
    (by show Module.finrank ℂ (Xs.V ⊗[ℂ] X.V) = 1
        rw [Module.finrank_tensorProduct, hXs, hX]) h
  have h2 : WithConv.toConv χ * WithConv.toConv ψ = 1 := by
    apply conv_comm_of_inv
    rw [← WithConv.toConv_ofConv (WithConv.toConv ψ * WithConv.toConv χ), h1]
  have h3 := char_tensor hχ hψ
  rw [h2] at h3
  exact iso_of_char h3 char_unit (by
    show Module.finrank ℂ (X.V ⊗[ℂ] Xs.V) = Module.finrank ℂ ℂ
    rw [Module.finrank_tensorProduct, hX, hXs, Module.finrank_self])

end Aux

open OMA.S_mo_100857 Aux in
theorem OMA.solution : type_of% @OMA.S_mo_100857.main := by
  rintro ⟨H, _, _, X, Xs, hX, hXs, -, hiso, hinj⟩
  have h1 : ((X.tpow 1).tensor (Xs.tpow 1)).Iso ((X.tpow 0).tensor (Xs.tpow 0)) := by
    have a : ((X.tpow 1).tensor (Xs.tpow 1)).Iso (X.tensor Xs) :=
      tensor_congr (unit_tensor X) (unit_tensor Xs)
    have b : ((X.tpow 0).tensor (Xs.tpow 0)).Iso Rep.unit := unit_tensor _
    exact iso_trans a (iso_trans (key X Xs hX hXs hiso) (iso_symm b))
  exact absurd (hinj 1 1 0 0 h1).1 (by norm_num)
