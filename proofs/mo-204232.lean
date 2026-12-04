import OMAStatements.S_mo_204232

open OMA.S_mo_204232
open scoped TensorProduct

namespace OMA.Copairing204232

variable {K V W V' W' : Type} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']

lemma flat_apply (t : V ⊗[K] W) (β : Module.Dual K W) :
    flat t β = TensorProduct.rid K V (TensorProduct.map LinearMap.id β t) := rfl

lemma sharp_apply (t : V ⊗[K] W) (α : Module.Dual K V) :
    sharp t α = TensorProduct.lid K W (TensorProduct.map α LinearMap.id t) := rfl

lemma flat_zero_apply (β : Module.Dual K W) :
    flat (0 : V ⊗[K] W) β = 0 := by
  simp only [flat_apply, map_zero]

lemma sharp_zero_apply (α : Module.Dual K V) :
    sharp (0 : V ⊗[K] W) α = 0 := by
  simp only [sharp_apply, map_zero]

lemma flat_add_apply (s t : V ⊗[K] W) (β : Module.Dual K W) :
    flat (s + t) β = flat s β + flat t β := by
  simp only [flat_apply, map_add]

lemma sharp_add_apply (s t : V ⊗[K] W) (α : Module.Dual K V) :
    sharp (s + t) α = sharp s α + sharp t α := by
  simp only [sharp_apply, map_add]

lemma flat_tmul_apply (x : V) (y : W) (β : Module.Dual K W) :
    flat (x ⊗ₜ[K] y) β = β y • x := by
  simp only [flat_apply, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul]

lemma sharp_tmul_apply (x : V) (y : W) (α : Module.Dual K V) :
    sharp (x ⊗ₜ[K] y) α = α x • y := by
  simp only [sharp_apply, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul]

lemma flat_map (t : V ⊗[K] W) (p : V →ₗ[K] V') (q : W →ₗ[K] W')
    (β : Module.Dual K W') :
    flat (TensorProduct.map p q t) β = p (flat t (β.comp q)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, flat_zero_apply]
  | tmul x y =>
    simp only [TensorProduct.map_tmul, flat_tmul_apply, LinearMap.comp_apply, LinearMap.map_smul]
  | add x y hx hy => simp only [map_add, flat_add_apply, hx, hy]

lemma sharp_map (t : V ⊗[K] W) (p : V →ₗ[K] V') (q : W →ₗ[K] W')
    (α : Module.Dual K V') :
    sharp (TensorProduct.map p q t) α = q (sharp t (α.comp p)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, sharp_zero_apply]
  | tmul x y =>
    simp only [TensorProduct.map_tmul, sharp_tmul_apply, LinearMap.comp_apply, LinearMap.map_smul]
  | add x y hx hy => simp only [map_add, sharp_add_apply, hx, hy]

lemma eval_contractions (t : V ⊗[K] W) (α : Module.Dual K V) (β : Module.Dual K W) :
    β (sharp t α) = α (flat t β) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [flat_zero_apply, sharp_zero_apply, map_zero]
  | tmul x y =>
    simpa only [sharp_tmul_apply, flat_tmul_apply, LinearMap.map_smul, smul_eq_mul]
      using (mul_comm (α x) (β y))
  | add x y hx hy => simp only [flat_add_apply, sharp_add_apply, map_add, hx, hy]

lemma flat_injective : Function.Injective (flat : V ⊗[K] W → Module.Dual K W →ₗ[K] V) := by
  classical
  let b := Module.Basis.ofVectorSpace K W
  let e := TensorProduct.equivFinsuppOfBasisRight (M := V) b
  intro s t h
  apply e.injective
  apply Finsupp.ext
  intro i
  have hcoord (z : V ⊗[K] W) : e z i = flat z (b.coord i) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, Finsupp.zero_apply, flat_zero_apply]
    | tmul x y =>
      simp only [e, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, flat_tmul_apply,
        Module.Basis.coord_apply]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, flat_add_apply, hx, hy]
  rw [hcoord s, hcoord t, h]

lemma sharp_injective :
    Function.Injective (sharp : V ⊗[K] W → Module.Dual K V →ₗ[K] W) := by
  classical
  let b := Module.Basis.ofVectorSpace K V
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := W) b
  intro s t h
  apply e.injective
  apply Finsupp.ext
  intro i
  have hcoord (z : V ⊗[K] W) : e z i = sharp z (b.coord i) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, Finsupp.zero_apply, sharp_zero_apply]
    | tmul x y =>
      simp only [e, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, sharp_tmul_apply,
        Module.Basis.coord_apply]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, sharp_add_apply, hx, hy]
  rw [hcoord s, hcoord t, h]

lemma pairing_of_surjective (t : V ⊗[K] W)
    (hf : Function.Surjective (flat t)) (hs : Function.Surjective (sharp t)) :
    ∃ ε : W →ₗ[K] V →ₗ[K] K,
      (∀ a, flat t (ε.flip a) = a) ∧
      (∀ b, sharp t (ε b) = b) ∧
      Function.Bijective ε ∧ Function.Bijective ε.flip := by
  classical
  have hsi : Function.Injective (sharp t) := by
    intro α α' h
    apply LinearMap.ext
    intro a
    obtain ⟨β, hβ⟩ := hf a
    rw [← hβ, ← eval_contractions t α β, ← eval_contractions t α' β, h]
  have hfi : Function.Injective (flat t) := by
    intro β β' h
    apply LinearMap.ext
    intro b
    obtain ⟨α, hα⟩ := hs b
    rw [← hα, eval_contractions t α β, eval_contractions t α β', h]
  let e : Module.Dual K V ≃ₗ[K] W := LinearEquiv.ofBijective (sharp t) ⟨hsi, hs⟩
  let f : Module.Dual K W ≃ₗ[K] V := LinearEquiv.ofBijective (flat t) ⟨hfi, hf⟩
  have he (b : W) : sharp t (e.symm b) = b := e.apply_symm_apply b
  have hf' (a : V) : flat t (f.symm a) = a := f.apply_symm_apply a
  have hflip : e.symm.toLinearMap.flip = f.symm.toLinearMap := by
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    change e.symm b a = f.symm a b
    simpa only [he, hf'] using (eval_contractions t (e.symm b) (f.symm a)).symm
  refine ⟨e.symm.toLinearMap, ?_, he, e.symm.bijective, ?_⟩
  · rw [hflip]
    exact hf'
  · rw [hflip]
    exact f.symm.bijective

end OMA.Copairing204232

open OMA.Copairing204232

theorem OMA.solution : type_of% @OMA.S_mo_204232.main := by
  classical
  intro K V W hK hV mV hW mW c
  let A := LinearMap.range (flat c)
  let B := LinearMap.range (sharp c)
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective A.subtype A.ker_subtype
  obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective B.subtype B.ker_subtype
  have hl : TensorProduct.map (A.subtype.comp p) LinearMap.id c = c := by
    apply flat_injective
    apply LinearMap.ext
    intro β
    rw [flat_map, LinearMap.comp_id, LinearMap.comp_apply]
    let a : A := ⟨flat c β, LinearMap.mem_range_self (flat c) β⟩
    exact congrArg (fun x : A => A.subtype x) (LinearMap.congr_fun hp a)
  have hr : TensorProduct.map LinearMap.id (B.subtype.comp q) c = c := by
    apply sharp_injective
    apply LinearMap.ext
    intro α
    rw [sharp_map, LinearMap.comp_id, LinearMap.comp_apply]
    let b : B := ⟨sharp c α, LinearMap.mem_range_self (sharp c) α⟩
    exact congrArg (fun x : B => B.subtype x) (LinearMap.congr_fun hq b)
  let c' : A ⊗[K] B := TensorProduct.map p q c
  have hc' : TensorProduct.map A.subtype B.subtype c' = c := by
    calc
      TensorProduct.map A.subtype B.subtype c' =
          TensorProduct.map (A.subtype.comp p) LinearMap.id
            (TensorProduct.map LinearMap.id (B.subtype.comp q) c) := by
        change ((TensorProduct.map A.subtype B.subtype).comp (TensorProduct.map p q)) c =
          ((TensorProduct.map (A.subtype.comp p) LinearMap.id).comp
            (TensorProduct.map LinearMap.id (B.subtype.comp q))) c
        simp only [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
      _ = c := by rw [hr, hl]
  have hf : Function.Surjective (flat c') := by
    intro a
    obtain ⟨β, hβ⟩ := LinearMap.mem_range.mp a.property
    refine ⟨β.comp B.subtype, ?_⟩
    apply Subtype.ext
    change A.subtype (flat c' (β.comp B.subtype)) = A.subtype a
    rw [← flat_map c' A.subtype B.subtype β, hc']
    exact hβ
  have hs : Function.Surjective (sharp c') := by
    intro b
    obtain ⟨α, hα⟩ := LinearMap.mem_range.mp b.property
    refine ⟨α.comp A.subtype, ?_⟩
    apply Subtype.ext
    change B.subtype (sharp c' (α.comp A.subtype)) = B.subtype b
    rw [← sharp_map c' A.subtype B.subtype α, hc']
    exact hα
  obtain ⟨ε, h₁, h₂, h₃, h₄⟩ := pairing_of_surjective c' hf hs
  exact ⟨c', ε, hc', h₁, h₂, h₃, h₄⟩
