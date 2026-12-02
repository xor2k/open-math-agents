import OMAStatements.S_arxiv_2608_16865

open TensorProduct
open OMA.S_arxiv_2608_16865

namespace OMA
namespace BoxSumProof

variable {V W A B T U : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup T] [Module ℂ T] [AddCommGroup U] [Module ℂ U]

private abbrev inV : V →ₗ[ℂ] V × W := LinearMap.inl ℂ V W
private abbrev inW : W →ₗ[ℂ] V × W := LinearMap.inr ℂ V W

variable (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)

omit [Module ℂ V] [Module ℂ W] in
private lemma prod_zero : ((0, 0) : V × W) = 0 := rfl

private lemma box_left (t : V ⊗[ℂ] V) :
    boxSum R S (TensorProduct.map inV inV t) = TensorProduct.map inV inV (R t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [inV, boxSum, LinearMap.fst_apply, LinearMap.snd_apply, prod_zero]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma box_right (t : W ⊗[ℂ] W) :
    boxSum R S (TensorProduct.map inW inW t) = TensorProduct.map inW inW (S t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [inW, boxSum, LinearMap.fst_apply, LinearMap.snd_apply, prod_zero]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma box_flip_left (x : V) (y : W) :
    boxSum R S (inV x ⊗ₜ[ℂ] inW y) = inW y ⊗ₜ[ℂ] inV x := by
  simp [inV, inW, boxSum, LinearMap.fst_apply, LinearMap.snd_apply, prod_zero]

private lemma box_flip_right (x : W) (y : V) :
    boxSum R S (inW x ⊗ₜ[ℂ] inV y) = inV y ⊗ₜ[ℂ] inW x := by
  simp [inV, inW, boxSum, LinearMap.fst_apply, LinearMap.snd_apply, prod_zero]

private def InSummand (x : V × W) : Prop :=
  (∃ a, x = inV a) ∨ (∃ b, x = inW b)

@[local simp] private lemma inSummand_left (x : V) : InSummand (inV (W := W) x) :=
  Or.inl ⟨x, rfl⟩

@[local simp] private lemma inSummand_right (x : W) : InSummand (inW (V := V) x) :=
  Or.inr ⟨x, rfl⟩

private lemma split_prod (x : V × W) : inV x.1 + inW x.2 = x := by
  simp [inV, inW]

private lemma pair_ext {F G : (V × W) ⊗[ℂ] (V × W) →ₗ[ℂ] U}
    (h : ∀ x y, InSummand x → InSummand y → F (x ⊗ₜ[ℂ] y) = G (x ⊗ₜ[ℂ] y)) :
    F = G := by
  apply TensorProduct.ext'
  intro x y
  rw [← split_prod x, ← split_prod y]
  simp only [add_tmul, tmul_add, map_add, h, inSummand_left, inSummand_right]

private lemma triple_ext {F G : ((V × W) ⊗[ℂ] (V × W)) ⊗[ℂ] (V × W) →ₗ[ℂ] U}
    (h : ∀ x y z, InSummand x → InSummand y → InSummand z →
      F ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) = G ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) : F = G := by
  apply TensorProduct.ext_threefold
  intro x y z
  rw [← split_prod x, ← split_prod y, ← split_prod z]
  simp only [add_tmul, tmul_add, map_add, h, inSummand_left, inSummand_right]

private lemma box_inverse (R' : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V)
    (S' : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W) (hR : Function.LeftInverse R' R)
    (hS : Function.LeftInverse S' S) :
    Function.LeftInverse (boxSum R' S') (boxSum R S) := by
  have h : boxSum R' S' ∘ₗ boxSum R S = LinearMap.id := by
    apply pair_ext
    intro x y hx hy
    rcases hx with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases hy with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · simp only [LinearMap.comp_apply, LinearMap.id_apply, ← TensorProduct.map_tmul inV inV,
        box_left, hR (x ⊗ₜ[ℂ] y)]
    · simp only [LinearMap.comp_apply, LinearMap.id_apply, box_flip_left, box_flip_right]
    · simp only [LinearMap.comp_apply, LinearMap.id_apply, box_flip_left, box_flip_right]
    · simp only [LinearMap.comp_apply, LinearMap.id_apply, ← TensorProduct.map_tmul inW inW,
        box_right, hS (x ⊗ₜ[ℂ] y)]
  intro x
  exact DFunLike.congr_fun h x

private lemma box_bijective (hR : Function.Bijective R) (hS : Function.Bijective S) :
    Function.Bijective (boxSum R S) := by
  let e := LinearEquiv.ofBijective R hR
  let f := LinearEquiv.ofBijective S hS
  let R' := e.symm.toLinearMap
  let S' := f.symm.toLinearMap
  have hleft := box_inverse R S R' S' e.left_inv f.left_inv
  have hright := box_inverse R' S' R S e.right_inv f.right_inv
  exact ⟨hleft.injective, hright.surjective⟩

private lemma R12_tmul (Q : T ⊗[ℂ] T →ₗ[ℂ] T ⊗[ℂ] T) (t : T ⊗[ℂ] T) (z : T) :
    R12 Q (t ⊗ₜ[ℂ] z) = Q t ⊗ₜ[ℂ] z := by
  simp [R12]

private lemma R23_tmul (Q : T ⊗[ℂ] T →ₗ[ℂ] T ⊗[ℂ] T) (x y z : T) :
    R23 Q ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) =
      (TensorProduct.assoc ℂ T T T).symm (x ⊗ₜ[ℂ] Q (y ⊗ₜ[ℂ] z)) := by
  simp [R23]

private lemma braid_pure (P : A ⊗[ℂ] A →ₗ[ℂ] A ⊗[ℂ] A)
    (Q : T ⊗[ℂ] T →ₗ[ℂ] T ⊗[ℂ] T) (i : A →ₗ[ℂ] T)
    (h : ∀ t, Q (TensorProduct.map i i t) = TensorProduct.map i i (P t))
    (hP : IsYB P) (t : (A ⊗[ℂ] A) ⊗[ℂ] A) :
    (R12 Q ∘ₗ R23 Q ∘ₗ R12 Q) (TensorProduct.map (TensorProduct.map i i) i t) =
      (R23 Q ∘ₗ R12 Q ∘ₗ R23 Q) (TensorProduct.map (TensorProduct.map i i) i t) := by
  have hcomp : Q ∘ₗ TensorProduct.map i i = TensorProduct.map i i ∘ₗ P := LinearMap.ext h
  have h12 (u : (A ⊗[ℂ] A) ⊗[ℂ] A) :
      R12 Q (TensorProduct.map (TensorProduct.map i i) i u) =
        TensorProduct.map (TensorProduct.map i i) i (R12 P u) := by
    simp only [R12, map_map, LinearMap.id_comp, LinearMap.comp_id, hcomp]
  have h23 (u : (A ⊗[ℂ] A) ⊗[ℂ] A) :
      R23 Q (TensorProduct.map (TensorProduct.map i i) i u) =
        TensorProduct.map (TensorProduct.map i i) i (R23 P u) := by
    simp only [R23, LinearMap.comp_apply, LinearEquiv.coe_coe, ← map_map_assoc,
      map_map, LinearMap.id_comp, LinearMap.comp_id, hcomp, map_map_assoc_symm]
  simp only [LinearMap.comp_apply, h12, h23]
  exact congrArg (TensorProduct.map (TensorProduct.map i i) i) (DFunLike.congr_fun hP t)

/-- Each mixed word contains a pair of the same type and one factor of the other type. -/
private lemma braid_mixed (P : A ⊗[ℂ] A →ₗ[ℂ] A ⊗[ℂ] A)
    (Q : T ⊗[ℂ] T →ₗ[ℂ] T ⊗[ℂ] T) (i : A →ₗ[ℂ] T) (j : B →ₗ[ℂ] T)
    (h : ∀ x y, Q (i x ⊗ₜ[ℂ] i y) = TensorProduct.map i i (P (x ⊗ₜ[ℂ] y)))
    (hij : ∀ x y, Q (i x ⊗ₜ[ℂ] j y) = j y ⊗ₜ[ℂ] i x)
    (hji : ∀ x y, Q (j x ⊗ₜ[ℂ] i y) = i y ⊗ₜ[ℂ] j x)
    (x y : A) (z : B) :
    (R12 Q ∘ₗ R23 Q ∘ₗ R12 Q) ((i x ⊗ₜ[ℂ] i y) ⊗ₜ[ℂ] j z) =
      (R23 Q ∘ₗ R12 Q ∘ₗ R23 Q) ((i x ⊗ₜ[ℂ] i y) ⊗ₜ[ℂ] j z) ∧
    (R12 Q ∘ₗ R23 Q ∘ₗ R12 Q) ((i x ⊗ₜ[ℂ] j z) ⊗ₜ[ℂ] i y) =
      (R23 Q ∘ₗ R12 Q ∘ₗ R23 Q) ((i x ⊗ₜ[ℂ] j z) ⊗ₜ[ℂ] i y) ∧
    (R12 Q ∘ₗ R23 Q ∘ₗ R12 Q) ((j z ⊗ₜ[ℂ] i x) ⊗ₜ[ℂ] i y) =
      (R23 Q ∘ₗ R12 Q ∘ₗ R23 Q) ((j z ⊗ₜ[ℂ] i x) ⊗ₜ[ℂ] i y) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [LinearMap.comp_apply, R12_tmul, R23_tmul, h, hij, hji, assoc_symm_tmul]
  all_goals
    generalize P (x ⊗ₜ[ℂ] y) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [R12_tmul, R23_tmul, hij, hji]
    | add a b ha hb => simp [map_add, add_tmul, tmul_add, ha, hb]

private lemma box_isYB (hR : IsYB R) (hS : IsYB S) : IsYB (boxSum R S) := by
  have left_pair (x y : V) :=
    show boxSum R S (inV x ⊗ₜ[ℂ] inV y) = TensorProduct.map inV inV (R (x ⊗ₜ[ℂ] y)) by
      simpa only [map_tmul] using box_left R S (x ⊗ₜ[ℂ] y)
  have right_pair (x y : W) :=
    show boxSum R S (inW x ⊗ₜ[ℂ] inW y) = TensorProduct.map inW inW (S (x ⊗ₜ[ℂ] y)) by
      simpa only [map_tmul] using box_right R S (x ⊗ₜ[ℂ] y)
  have mixed_left := braid_mixed R (boxSum R S) inV inW left_pair
    (box_flip_left R S) (box_flip_right R S)
  have mixed_right := braid_mixed S (boxSum R S) inW inV right_pair
    (box_flip_right R S) (box_flip_left R S)
  unfold IsYB
  let Q := boxSum R S
  refine triple_ext (F := R12 Q ∘ₗ R23 Q ∘ₗ R12 Q)
    (G := R23 Q ∘ₗ R12 Q ∘ₗ R23 Q) ?_
  intro x y z hx hy hz
  rcases hx with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases hy with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
    rcases hz with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · simpa only [map_tmul] using
      braid_pure R (boxSum R S) inV (box_left R S) hR ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)
  · exact (mixed_left x y z).1
  · exact (mixed_left x z y).2.1
  · exact (mixed_right y z x).2.2
  · exact (mixed_left y z x).2.2
  · exact (mixed_right x z y).2.1
  · exact (mixed_right x y z).1
  · simpa only [map_tmul] using
      braid_pure S (boxSum R S) inW (box_right R S) hS ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)

end BoxSumProof
end OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_16865.main := by
  intro V W _ _ _ _ R S hR hS
  exact ⟨BoxSumProof.box_isYB R S hR hS, BoxSumProof.box_bijective R S⟩
