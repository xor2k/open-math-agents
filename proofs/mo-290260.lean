import OMAStatements.S_mo_290260

open scoped TensorProduct DirectSum
open OMA.S_mo_290260

namespace GradedGalois

variable {R : Type} [CommRing R] {G : Type} [AddGroup G] [DecidableEq G]
  {B : Type} [CommRing B] [Algebra R B]
  (𝒜 : G → Submodule R B) [GradedRing 𝒜]

lemma coact_mem {g : G} {x : B} (hx : x ∈ 𝒜 g) :
    coact 𝒜 x = x ⊗ₜ[R] Finsupp.single g (1 : R) := by
  simp only [coact, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hx]
  change (DirectSum.toModule R G (B ⊗[R] (G →₀ R)) _)
    (DirectSum.lof R G (fun i => 𝒜 i) g ⟨x, hx⟩) = _
  simp [DirectSum.toModule_lof]

omit [AddGroup G] in
lemma coords (g : G) (x : B) :
    TensorProduct.finsuppScalarRight R R B G (x ⊗ₜ[R] Finsupp.single g (1 : R)) =
      Finsupp.single g x := by
  ext i
  simp only [TensorProduct.finsuppScalarRight_apply_tmul_apply, Finsupp.single_apply]
  split <;> simp

lemma coinv (b : B) :
    coact 𝒜 b = b ⊗ₜ[R] Finsupp.single (0 : G) (1 : R) ↔ b ∈ 𝒜 0 := by
  refine ⟨fun h => ?_, coact_mem 𝒜⟩
  have hm : TensorProduct.finsuppScalarRight R R B G (coact 𝒜 b) 0 ∈ 𝒜 0 := by
    clear h
    induction b using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous g x =>
      rw [coact_mem 𝒜 x.2, coords, Finsupp.single_apply]
      split
      · subst g
        exact x.2
      · exact (𝒜 0).zero_mem
    | add x y hx hy =>
      rw [map_add, map_add, Finsupp.add_apply]
      exact (𝒜 0).add_mem hx hy
  rwa [h, coords, Finsupp.single_eq_same] at hm

noncomputable def forward : (B ⊗[degZeroSubalgebra 𝒜] B) →+ (G →₀ B) :=
  (TensorProduct.finsuppScalarRight R R B G).toLinearMap.toAddMonoidHom.comp
    (galoisMap 𝒜).toAddMonoidHom

lemma forward_tmul (a : B) {g : G} {b : B} (hb : b ∈ 𝒜 g) :
    forward 𝒜 (a ⊗ₜ[degZeroSubalgebra 𝒜] b) = Finsupp.single g (a * b) := by
  change TensorProduct.finsuppScalarRight R R B G (mulLeftTensor a (coact 𝒜 b)) = _
  rw [coact_mem 𝒜 hb, mulLeftTensor, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, coords]

variable (s : G → Finset (B × B))

noncomputable def backward : (G →₀ B) →+ (B ⊗[degZeroSubalgebra 𝒜] B) :=
  Finsupp.liftAddHom fun g =>
    { toFun := fun a => ∑ p ∈ s g, (a * p.1) ⊗ₜ[degZeroSubalgebra 𝒜] p.2
      map_zero' := by simp
      map_add' := by
        intro a b
        simp [add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib] }

lemma backward_single (g : G) (a : B) :
    backward 𝒜 s (Finsupp.single g a) =
      ∑ p ∈ s g, (a * p.1) ⊗ₜ[degZeroSubalgebra 𝒜] p.2 :=
  Finsupp.liftAddHom_apply_single _ _ _

lemma balance (a b u v : B) (h : b * u ∈ 𝒜 0) :
    (a * b * u) ⊗ₜ[degZeroSubalgebra 𝒜] v =
      a ⊗ₜ[degZeroSubalgebra 𝒜] (b * (u * v)) := by
  let c : degZeroSubalgebra 𝒜 := ⟨b * u, h⟩
  rw [mul_assoc a, mul_comm a, ← mul_assoc b]
  exact TensorProduct.smul_tmul c a v

variable (hs : ∀ g, ∀ p ∈ s g, p.1 ∈ 𝒜 (-g) ∧ p.2 ∈ 𝒜 g)
  (hone : ∀ g, ∑ p ∈ s g, p.1 * p.2 = 1)

include hs hone in
lemma left_inv : Function.LeftInverse (backward 𝒜 s) (forward 𝒜) := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b =>
    induction b using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
    | @homogeneous g b =>
      rw [forward_tmul 𝒜 a b.2, backward_single]
      calc
        _ = ∑ p ∈ s g, a ⊗ₜ[degZeroSubalgebra 𝒜] ((b : B) * (p.1 * p.2)) := by
          refine Finset.sum_congr rfl fun p hp => balance 𝒜 a b p.1 p.2 ?_
          simpa using SetLike.GradedMul.mul_mem b.2 (hs g p hp).1
        _ = _ := by rw [← TensorProduct.tmul_sum, ← Finset.mul_sum, hone g, mul_one]

include hs hone in
lemma right_inv : Function.RightInverse (backward 𝒜 s) (forward 𝒜) := by
  have he : (forward 𝒜).comp (backward 𝒜 s) = AddMonoidHom.id (G →₀ B) := by
    apply Finsupp.addHom_ext
    intro g a
    change forward 𝒜 (backward 𝒜 s (Finsupp.single g a)) = Finsupp.single g a
    rw [backward_single, map_sum]
    calc
      _ = ∑ p ∈ s g, Finsupp.singleAddHom g (a * (p.1 * p.2)) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [forward_tmul 𝒜 _ (hs g p hp).2, mul_assoc]
        rfl
      _ = _ := by rw [← map_sum, ← Finset.mul_sum, hone g, mul_one]; rfl
  exact fun x => DFunLike.congr_fun he x

end GradedGalois

open GradedGalois

theorem OMA.solution : type_of% @OMA.S_mo_290260.main := by
  intro R _ G _ _ B _ _ 𝒜 _
  refine ⟨coinv 𝒜, fun h => ?_⟩
  choose s hs hone using h
  have hl := left_inv 𝒜 s hs hone
  have hr := right_inv 𝒜 s hs hone
  constructor
  · intro x y he
    exact hl.injective (congrArg (TensorProduct.finsuppScalarRight R R B G) he)
  · intro y
    let e := TensorProduct.finsuppScalarRight R R B G
    exact ⟨backward 𝒜 s (e y), e.injective (hr (e y))⟩
