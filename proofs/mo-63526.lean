import OMAStatements.S_mo_63526
import Mathlib

namespace OMA_Helpers
open scoped TensorProduct
open OMA.S_mo_63526

lemma sep {k M N ι : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (S : ι → Module.Dual k M) (hS : ∀ m, (∀ i, S i m = 0) → m = 0) (t : M ⊗[k] N)
    (h : ∀ i, TensorProduct.lid k N (LinearMap.rTensor N (S i) t) = 0) : t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k N
  apply (TensorProduct.equivFinsuppOfBasisRight (M := M) b).injective
  rw [map_zero]
  ext j
  apply hS
  intro i
  have key : ∀ t : M ⊗[k] N, S i (TensorProduct.equivFinsuppOfBasisRight (M := M) b t j)
      = b.repr (TensorProduct.lid k N (LinearMap.rTensor N (S i) t)) j := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => simp [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, mul_comm]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  rw [key, h]; simp

section lin
variable {k A B : Type} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

lemma dd_inj : Function.Injective (TensorProduct.dualDistrib k A B) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  refine sep (fun a : A => Module.Dual.eval k A a) (fun m hm => LinearMap.ext hm) t ?_
  intro a
  have key : ∀ (t : Module.Dual k A ⊗[k] Module.Dual k B) (b : B),
      TensorProduct.lid k _ (LinearMap.rTensor _ (Module.Dual.eval k A a) t) b
        = TensorProduct.dualDistrib k A B t (a ⊗ₜ b) := by
    intro t b
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  ext b
  rw [key, ht]; simp

lemma dd_fin (t : Module.Dual k A ⊗[k] Module.Dual k B) :
    ∃ W : Submodule k (Module.Dual k B), FiniteDimensional k W ∧
      ∀ a, TensorProduct.curry (TensorProduct.dualDistrib k A B t) a ∈ W := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨⊥, inferInstance, fun a => by rw [Submodule.mem_bot]; ext b; simp⟩
  | tmul m n =>
    refine ⟨Submodule.span k {n}, inferInstance, fun a => ?_⟩
    rw [Submodule.mem_span_singleton]
    exact ⟨m a, by ext b; simp⟩
  | add x y hx hy =>
    obtain ⟨W, hW, h1⟩ := hx
    obtain ⟨V, hV, h2⟩ := hy
    refine ⟨W ⊔ V, inferInstance, fun a => ?_⟩
    have : TensorProduct.curry (TensorProduct.dualDistrib k A B (x + y)) a
      = TensorProduct.curry (TensorProduct.dualDistrib k A B x) a
        + TensorProduct.curry (TensorProduct.dualDistrib k A B y) a := by
      ext b; simp
    rw [this]
    exact Submodule.add_mem_sup (h1 a) (h2 a)

lemma dd_surj_fin (h : Function.Surjective (TensorProduct.dualDistrib k A B)) :
    FiniteDimensional k A ∨ FiniteDimensional k B := by
  classical
  by_contra hc
  rw [not_or] at hc
  let bA := Module.Basis.ofVectorSpace k A
  let bB := Module.Basis.ofVectorSpace k B
  have iA : Infinite (Module.Basis.ofVectorSpaceIndex k A) := by
    by_contra hn
    rw [not_infinite_iff_finite] at hn
    exact hc.1 (Module.Finite.of_basis bA)
  have iB : Infinite (Module.Basis.ofVectorSpaceIndex k B) := by
    by_contra hn
    rw [not_infinite_iff_finite] at hn
    exact hc.2 (Module.Finite.of_basis bB)
  let i := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex k A)
  let j := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex k B)
  let T : A →ₗ[k] Module.Dual k B :=
    bA.constr k (Function.extend i (fun n => bB.coord (j n)) 0)
  have hT : ∀ n, T (bA (i n)) = bB.coord (j n) := by
    intro n
    simp only [T, Module.Basis.constr_basis]
    exact i.injective.extend_apply _ _ n
  obtain ⟨t, ht⟩ := h (TensorProduct.lift T)
  obtain ⟨W, hW, h1⟩ := dd_fin t
  have hcT : TensorProduct.curry (TensorProduct.lift T) = T := by
    ext a b; simp
  rw [ht, hcT] at h1
  have h2 : ∀ n, bB.coord (j n) ∈ W := fun n => hT n ▸ h1 (bA (i n))
  have li : LinearIndependent k (fun n => bB.coord (j n)) := by
    rw [linearIndependent_iff']
    intro s g hg m hm
    have := congrArg (fun f : Module.Dual k B => f (bB (j m))) hg
    simpa [LinearMap.sum_apply, Finsupp.single_apply, hm] using this
  have li2 : LinearIndependent k (fun n => (⟨bB.coord (j n), h2 n⟩ : W)) :=
    LinearIndependent.of_comp W.subtype li
  have := li2.finite
  exact not_finite ℕ

lemma dd_surj_left [FiniteDimensional k A] :
    Function.Surjective (TensorProduct.dualDistrib k A B) := by
  classical
  intro F
  let b := Module.finBasis k A
  refine ⟨∑ i, b.coord i ⊗ₜ TensorProduct.curry F (b i), ?_⟩
  apply TensorProduct.ext
  apply b.ext
  intro i
  ext y
  simp [LinearMap.sum_apply, Finsupp.single_apply]

lemma dd_surj_right [FiniteDimensional k B] :
    Function.Surjective (TensorProduct.dualDistrib k A B) := by
  classical
  intro F
  let b := Module.finBasis k B
  refine ⟨∑ i, (TensorProduct.curry F).flip (b i) ⊗ₜ b.coord i, ?_⟩
  apply TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply b.ext
  intro i
  simp [LinearMap.sum_apply, Finsupp.single_apply]

lemma dd_bij : Function.Bijective (TensorProduct.dualDistrib k A B) ↔
    FiniteDimensional k A ∨ FiniteDimensional k B := by
  refine ⟨fun h => dd_surj_fin h.2, fun h => ⟨dd_inj, ?_⟩⟩
  rcases h with h | h
  · exact dd_surj_left
  · exact dd_surj_right
end lin

section top
variable {k X Y : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y]

@[simp] lemma box_apply (f : LocallyConstant X k) (g : LocallyConstant Y k) (p : X × Y) :
    box f g p = f p.1 * g p.2 := rfl

noncomputable def E : LocallyConstant X k ⊗[k] LocallyConstant Y k →ₗ[k] LocallyConstant (X × Y) k :=
  TensorProduct.lift (LinearMap.mk₂ k box
    (by intros; ext p; simp [add_mul]) (by intros; ext p; simp [mul_assoc])
    (by intros; ext p; simp [mul_add]) (by intros; ext p; simp [mul_left_comm]))

@[simp] lemma E_tmul (f : LocallyConstant X k) (g : LocallyConstant Y k) :
    E (f ⊗ₜ[k] g) = box f g := by simp [E]

def ev (x : X) : Module.Dual k (LocallyConstant X k) where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma ev_apply (x : X) (f : LocallyConstant X k) : ev x f = f x := rfl

lemma E_inj : Function.Injective (E (k := k) (X := X) (Y := Y)) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  refine sep (fun x : X => ev x) (fun m hm => LocallyConstant.ext hm) t ?_
  intro x
  have key : ∀ (t : LocallyConstant X k ⊗[k] LocallyConstant Y k) (y : Y),
      (TensorProduct.lid k _ (LinearMap.rTensor _ (ev x) t)) y = E t (x, y) := by
    intro t y
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => simp
    | add x y hx hy => simp only [map_add, LocallyConstant.add_apply, hx, hy]
  ext y
  rw [key, ht]; rfl

lemma E_mul (s t : LocallyConstant X k ⊗[k] LocallyConstant Y k) :
    ∃ u, E u = E s * E t := by
  induction s using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by rw [map_add, hu, hv, map_add, add_mul]⟩
  | tmul f g =>
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      exact ⟨u + v, by rw [map_add, hu, hv, map_add, mul_add]⟩
    | tmul f' g' =>
      exact ⟨(f * f') ⊗ₜ (g * g'), by ext p; simp [mul_mul_mul_comm]⟩

lemma E_ind [CompactSpace X] [CompactSpace Y] (W : TopologicalSpace.Clopens (X × Y)) :
    ∃ u, E u = LocallyConstant.charFn k W.isClopen := by
  classical
  obtain ⟨I, rfl⟩ := W.exists_finset_eq_sup_prod
  induction I using Finset.induction_on with
  | empty => exact ⟨0, by ext p; simp [LocallyConstant.coe_charFn]⟩
  | insert a I ha ih =>
    obtain ⟨u, hu⟩ := ih
    let c : LocallyConstant X k ⊗[k] LocallyConstant Y k :=
      LocallyConstant.charFn k a.1.isClopen ⊗ₜ LocallyConstant.charFn k a.2.isClopen
    obtain ⟨v, hv⟩ := E_mul c u
    refine ⟨c + u - v, ?_⟩
    rw [map_sub, map_add, hv, hu]
    ext p
    simp only [c, E_tmul, LocallyConstant.sub_apply, LocallyConstant.add_apply,
      LocallyConstant.mul_apply, box_apply, LocallyConstant.coe_charFn, Finset.sup_insert,
      TopologicalSpace.Clopens.coe_sup, Set.indicator_apply, Set.mem_union, SetLike.mem_coe,
      TopologicalSpace.Clopens.mem_prod, Pi.one_apply]
    by_cases h1 : p.1 ∈ a.1 <;> by_cases h2 : p.2 ∈ a.2 <;>
      by_cases h3 : p ∈ (I.sup fun i => i.1 ×ˢ i.2) <;> simp [h1, h2, h3]

lemma E_surj [CompactSpace X] [CompactSpace Y] :
    Function.Surjective (E (k := k) (X := X) (Y := Y)) := by
  classical
  intro h
  have hex : ∀ c : k, ∃ v : LocallyConstant X k ⊗[k] LocallyConstant Y k,
      E v = LocallyConstant.charFn k (U := {x | h x = c}) (h.isLocallyConstant.isClopen_fiber c) :=
    fun c => E_ind ⟨_, h.isLocallyConstant.isClopen_fiber c⟩
  choose u hu using hex
  let s := h.range_finite.toFinset
  refine ⟨∑ c ∈ s, c • u c, ?_⟩
  rw [map_sum]
  simp only [map_smul, hu]
  ext p
  have : ∀ (s : Finset k) (F : k → LocallyConstant (X × Y) k), (∑ c ∈ s, F c) p = ∑ c ∈ s, F c p :=
    fun s F => map_sum (ev (k := k) p) F s
  rw [this]
  have hp : h p ∈ s := by simp [s]
  simp [LocallyConstant.coe_charFn, Set.indicator_apply, hp]

lemma fin_iff [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] :
    FiniteDimensional k (LocallyConstant X k) ↔ Finite X := by
  classical
  constructor
  · intro h
    have li : LinearIndependent k (fun x : X => ev (k := k) x) := by
      rw [linearIndependent_iff']
      intro s g hg x hx
      have ho : IsOpen (((s.erase x : Finset X) : Set X)ᶜ) :=
        (Finset.finite_toSet _).isClosed.isOpen_compl
      obtain ⟨V, hV, hxV, hVs⟩ := compact_exists_isClopen_in_isOpen ho (x := x) (by simp)
      have h1 := congrArg (fun f : Module.Dual k (LocallyConstant X k) =>
        f (LocallyConstant.charFn k hV)) hg
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at h1
      rw [Finset.sum_eq_single_of_mem x hx] at h1
      · simpa [LocallyConstant.coe_charFn, hxV] using h1
      · intro y hy hyx
        have : y ∉ V := fun hyV => hVs hyV (by simp [hy, hyx])
        simp [LocallyConstant.coe_charFn, this]
    exact li.finite
  · intro h
    let F : LocallyConstant X k →ₗ[k] (X → k) :=
      { toFun := fun f => f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact Module.Finite.of_injective F (fun f g h => LocallyConstant.ext (congrFun h))
end top

end OMA_Helpers

open OMA_Helpers OMA.S_mo_63526 in
theorem OMA.solution : type_of% @OMA.S_mo_63526.main := by
  intro k _
  refine ⟨?_, fun A B _ _ _ _ => ⟨dd_inj, dd_bij⟩⟩
  intro X Y _ _ _ _ _ _ _ _
  let e := LinearEquiv.ofBijective (E (k := k) (X := X) (Y := Y)) ⟨E_inj, E_surj⟩
  have he : ∀ f g, e.symm (box f g) = f ⊗ₜ[k] g := by
    intro f g
    rw [LinearEquiv.symm_apply_eq]
    exact (E_tmul f g).symm
  have hb : Function.Bijective e.symm.dualMap := e.symm.dualMap.bijective
  refine ⟨e.symm.dualMap.toLinearMap ∘ₗ TensorProduct.dualDistrib k _ _, ?_, ?_, ?_, ?_⟩
  · intro μ ν f g
    simp [LinearEquiv.dualMap_apply, he]
  · intro Ψ hΨ
    apply TensorProduct.ext'
    intro μ ν
    apply LinearMap.ext
    intro h
    obtain ⟨t, rfl⟩ := E_surj h
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      rw [E_tmul, hΨ]
      simp [LinearEquiv.dualMap_apply, he]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  · exact hb.1.comp dd_inj
  · rw [← fin_iff (k := k) (X := X), ← fin_iff (k := k) (X := Y), ← dd_bij]
    exact Function.Bijective.of_comp_iff' hb _
