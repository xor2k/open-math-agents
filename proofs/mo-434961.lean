import OMAStatements.S_mo_434961
import Mathlib.RingTheory.TensorProduct.Pi

open scoped TensorProduct
open OMA.S_mo_434961

namespace OMA.Mo434961

private theorem pair_flip
    (R H M N : Type) [CommRing R] [Ring H] [Algebra R H]
    [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M]
    [AddCommGroup N] [Module R N] [Module H N] [IsScalarTower R H N]
    (z : H ⊗[R] H) (t : M ⊗[R] N) :
    TensorProduct.comm R M N (tensorPairAction R H M N z t) =
      tensorPairAction R H N M (TensorProduct.comm R H H z)
        (TensorProduct.comm R M N t) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m n =>
      simp [tensorPairAction, lsmulLin]
    | add x y hx hy => simp only [map_add, hx, hy]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

private theorem pair_unit
    (R H : Type) [CommRing R] [Ring H] [Algebra R H] (z : H ⊗[R] H) :
    tensorPairAction R H H H z ((1 : H) ⊗ₜ[R] (1 : H)) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [tensorPairAction, lsmulLin, smul_eq_mul]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

private theorem flip_iff (R H : Type) [CommRing R] [Ring H] [Bialgebra R H] :
    IsCocommutative R H ↔
      ∀ (M N : Type) [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M]
        [AddCommGroup N] [Module R N] [Module H N] [IsScalarTower R H N]
        (h : H) (t : TensorProduct R M N),
        TensorProduct.comm R M N (bialgTensorAction R H M N h t) =
          bialgTensorAction R H N M h (TensorProduct.comm R M N t) := by
  constructor
  · intro hc M N _ _ _ _ _ _ _ _ h t
    unfold bialgTensorAction
    simpa only [hc h] using pair_flip R H M N (Coalgebra.comul (R := R) h) t
  · intro hf h
    simpa only [bialgTensorAction, TensorProduct.comm_tmul, pair_unit] using
      hf H H h ((1 : H) ⊗ₜ[R] (1 : H))

private theorem iso_iff (R H₁ H₂ : Type) [CommRing R] [Ring H₁] [Ring H₂]
    (B₁ : Bialgebra R H₁) (B₂ : Bialgebra R H₂)
    (φ : @AlgEquiv R H₁ H₂ _ _ _ B₁.toAlgebra B₂.toAlgebra)
    (hφ : IsBialgIso B₁ B₂ φ) :
    @IsCocommutative R H₁ _ _ B₁ ↔ @IsCocommutative R H₂ _ _ B₂ := by
  let _ : Bialgebra R H₁ := B₁
  let _ : Bialgebra R H₂ := B₂
  change (∀ h : H₁, TensorProduct.comm R H₁ H₁ (Coalgebra.comul (R := R) h) =
      Coalgebra.comul (R := R) h) ↔
    (∀ h : H₂, TensorProduct.comm R H₂ H₂ (Coalgebra.comul (R := R) h) =
      Coalgebra.comul (R := R) h)
  change ∀ h : H₁, TensorProduct.map φ.toLinearMap φ.toLinearMap
    (Coalgebra.comul (R := R) h) = Coalgebra.comul (R := R) (φ h) at hφ
  constructor
  · intro hc h
    obtain ⟨a, rfl⟩ := φ.surjective h
    rw [← hφ a, ← TensorProduct.map_comm, hc a]
  · intro hc h
    apply (TensorProduct.congr φ.toLinearEquiv φ.toLinearEquiv).injective
    change TensorProduct.map φ.toLinearMap φ.toLinearMap
        (TensorProduct.comm R H₁ H₁ (Coalgebra.comul (R := R) h)) =
      TensorProduct.map φ.toLinearMap φ.toLinearMap (Coalgebra.comul (R := R) h)
    rw [TensorProduct.map_comm, hφ h, hc (φ h)]

private abbrev A := Fin 3 → ℚ

private noncomputable def split (S : Type) [CommRing S] [Algebra ℚ S] :
    S ⊗[ℚ] A ≃ₐ[ℚ] (Fin 3 → S) :=
  (Algebra.TensorProduct.piRight ℚ ℚ S (fun _ : Fin 3 => ℚ)).trans
    (AlgEquiv.piCongrRight fun _ =>
      (Algebra.TensorProduct.comm ℚ S ℚ).trans (Algebra.TensorProduct.lid ℚ S))

private theorem split_tmul (S : Type) [CommRing S] [Algebra ℚ S]
    (s : S) (f : A) (j : Fin 3) : split S (s ⊗ₜ[ℚ] f) j = f j • s := by
  simp [split, Algebra.TensorProduct.piRight_tmul, Algebra.TensorProduct.comm_tmul,
    Algebra.TensorProduct.lid_tmul]

private noncomputable def coord (i j : Fin 3) : A ⊗[ℚ] A →ₐ[ℚ] ℚ :=
  (Pi.evalAlgHom ℚ (fun _ : Fin 3 => ℚ) i).comp
    ((Pi.evalAlgHom ℚ (fun _ : Fin 3 => A) j).comp (split A).toAlgHom)

private theorem coord_tmul (i j : Fin 3) (f g : A) :
    coord i j (f ⊗ₜ[ℚ] g) = f i * g j := by
  change split A (f ⊗ₜ[ℚ] g) j i = _
  rw [split_tmul]
  exact mul_comm _ _

private theorem coord_ext {x y : A ⊗[ℚ] A}
    (h : ∀ i j, coord i j x = coord i j y) : x = y :=
  (split A).injective (funext fun j => funext fun i => h i j)

private noncomputable def coord₃ (i j k : Fin 3) :
    A ⊗[ℚ] (A ⊗[ℚ] A) →ₐ[ℚ] ℚ :=
  (coord j k).comp ((Pi.evalAlgHom ℚ (fun _ : Fin 3 => A ⊗[ℚ] A) i).comp
    ((split (A ⊗[ℚ] A)).toAlgHom.comp (Algebra.TensorProduct.comm ℚ _ _).toAlgHom))

private theorem coord₃_tmul (i j k : Fin 3) (f : A) (t : A ⊗[ℚ] A) :
    coord₃ i j k (f ⊗ₜ[ℚ] t) = f i * coord j k t := by
  change coord j k (split (A ⊗[ℚ] A) (Algebra.TensorProduct.comm ℚ _ _ (f ⊗ₜ[ℚ] t)) i) = _
  rw [Algebra.TensorProduct.comm_tmul, split_tmul, map_smul]
  rfl

private theorem coord₃_ext {x y : A ⊗[ℚ] (A ⊗[ℚ] A)}
    (h : ∀ i j k, coord₃ i j k x = coord₃ i j k y) : x = y :=
  (Algebra.TensorProduct.comm ℚ _ _).injective <|
    (split (A ⊗[ℚ] A)).injective (funext fun i => coord_ext (h i))

private noncomputable def delta (op : Fin 3 → Fin 3 → Fin 3) : A →ₐ[ℚ] A ⊗[ℚ] A :=
  (split A).symm.toAlgHom.comp <|
    AlgHom.pi fun j => AlgHom.pi fun i => Pi.evalAlgHom ℚ (fun _ : Fin 3 => ℚ) (op i j)

private theorem coord_delta (op : Fin 3 → Fin 3 → Fin 3) (f : A) (i j : Fin 3) :
    coord i j (delta op f) = f (op i j) := by
  change split A ((split A).symm (fun b a => f (op a b))) j i = _
  rw [AlgEquiv.apply_symm_apply]

private theorem tensor_hom_ext {S T U : Type}
    [CommRing S] [CommRing T] [CommRing U]
    [Algebra ℚ S] [Algebra ℚ T] [Algebra ℚ U]
    {f g : S ⊗[ℚ] T →ₐ[ℚ] U}
    (h : ∀ s t, f (s ⊗ₜ[ℚ] t) = g (s ⊗ₜ[ℚ] t)) : f = g :=
  AlgHom.toLinearMap_injective (TensorProduct.ext' h)

private noncomputable def evalAt (i : Fin 3) : A →ₐ[ℚ] ℚ :=
  Pi.evalAlgHom ℚ (fun _ : Fin 3 => ℚ) i

private theorem coord_flip (i j : Fin 3) (t : A ⊗[ℚ] A) :
    coord i j (TensorProduct.comm ℚ A A t) = coord j i t := by
  have he : (coord i j).comp (Algebra.TensorProduct.comm ℚ A A).toAlgHom = coord j i :=
    tensor_hom_ext fun f g => by
      change coord i j (Algebra.TensorProduct.comm ℚ A A (f ⊗ₜ[ℚ] g)) = _
      rw [Algebra.TensorProduct.comm_tmul, coord_tmul, coord_tmul, mul_comm]
  exact DFunLike.congr_fun he t

private theorem coord_assoc_left (op : Fin 3 → Fin 3 → Fin 3) (i j k : Fin 3)
    (t : A ⊗[ℚ] A) :
    coord₃ i j k (Algebra.TensorProduct.assoc ℚ ℚ ℚ A A A
      (Algebra.TensorProduct.map (delta op) (AlgHom.id ℚ A) t)) =
      coord (op i j) k t := by
  have he : (coord₃ i j k).comp ((Algebra.TensorProduct.assoc ℚ ℚ ℚ A A A).toAlgHom.comp
      (Algebra.TensorProduct.map (delta op) (AlgHom.id ℚ A))) = coord (op i j) k :=
    tensor_hom_ext fun f g => by
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        AlgEquiv.coe_toAlgHom, coord_tmul]
      have ht (s : A ⊗[ℚ] A) :
          coord₃ i j k (Algebra.TensorProduct.assoc ℚ ℚ ℚ A A A (s ⊗ₜ[ℚ] g)) =
            coord i j s * g k := by
        induction s using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          rw [Algebra.TensorProduct.assoc_tmul, coord₃_tmul, coord_tmul, coord_tmul, mul_assoc]
        | add x y hx hy =>
          simp only [TensorProduct.add_tmul, map_add, hx, hy, add_mul]
      rw [ht, coord_delta]
  exact DFunLike.congr_fun he t

private theorem coord_assoc_right (op : Fin 3 → Fin 3 → Fin 3) (i j k : Fin 3)
    (t : A ⊗[ℚ] A) :
    coord₃ i j k (Algebra.TensorProduct.map (AlgHom.id ℚ A) (delta op) t) =
      coord i (op j k) t := by
  have he : (coord₃ i j k).comp (Algebra.TensorProduct.map (AlgHom.id ℚ A) (delta op)) =
      coord i (op j k) :=
    tensor_hom_ext fun f g => by
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        coord₃_tmul, coord_delta, coord_tmul]
  exact DFunLike.congr_fun he t

private theorem coord_counit_left (i : Fin 3) (t : A ⊗[ℚ] A) :
    (Algebra.TensorProduct.lid ℚ A
      (Algebra.TensorProduct.map (evalAt 0) (AlgHom.id ℚ A) t)) i = coord 0 i t := by
  have he : (evalAt i).comp ((Algebra.TensorProduct.lid ℚ A).toAlgHom.comp
      (Algebra.TensorProduct.map (evalAt 0) (AlgHom.id ℚ A))) = coord 0 i :=
    tensor_hom_ext fun f g => by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, Algebra.TensorProduct.lid_tmul, coord_tmul]
      rfl
  exact DFunLike.congr_fun he t

private theorem coord_counit_right (i : Fin 3) (t : A ⊗[ℚ] A) :
    (Algebra.TensorProduct.rid ℚ ℚ A
      (Algebra.TensorProduct.map (AlgHom.id ℚ A) (evalAt 0) t)) i = coord i 0 t := by
  have he : (evalAt i).comp ((Algebra.TensorProduct.rid ℚ ℚ A).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℚ A) (evalAt 0))) = coord i 0 :=
    tensor_hom_ext fun f g => by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, Algebra.TensorProduct.rid_tmul, coord_tmul]
      exact mul_comm _ _
  exact DFunLike.congr_fun he t

private noncomputable abbrev makeBialgebra (op : Fin 3 → Fin 3 → Fin 3)
    (assoc : ∀ i j k, op (op i j) k = op i (op j k))
    (left_id : ∀ i, op 0 i = i) (right_id : ∀ i, op i 0 = i) : Bialgebra ℚ A := by
  refine Bialgebra.ofAlgHom (delta op) (evalAt 0) ?_ ?_ ?_
  · apply AlgHom.ext
    intro f
    apply coord₃_ext
    intro i j k
    change coord₃ i j k (Algebra.TensorProduct.assoc ℚ ℚ ℚ A A A
      (Algebra.TensorProduct.map (delta op) (AlgHom.id ℚ A) (delta op f))) =
      coord₃ i j k (Algebra.TensorProduct.map (AlgHom.id ℚ A) (delta op) (delta op f))
    rw [coord_assoc_left, coord_assoc_right, coord_delta, coord_delta, assoc]
  · apply AlgHom.ext
    intro f
    apply (Algebra.TensorProduct.lid ℚ A).injective
    funext i
    change (Algebra.TensorProduct.lid ℚ A
      (Algebra.TensorProduct.map (evalAt 0) (AlgHom.id ℚ A) (delta op f))) i =
      (Algebra.TensorProduct.lid ℚ A ((Algebra.TensorProduct.lid ℚ A).symm f)) i
    rw [AlgEquiv.apply_symm_apply, coord_counit_left, coord_delta, left_id]
  · apply AlgHom.ext
    intro f
    apply (Algebra.TensorProduct.rid ℚ ℚ A).injective
    funext i
    change (Algebra.TensorProduct.rid ℚ ℚ A
      (Algebra.TensorProduct.map (AlgHom.id ℚ A) (evalAt 0) (delta op f))) i =
      (Algebra.TensorProduct.rid ℚ ℚ A ((Algebra.TensorProduct.rid ℚ ℚ A).symm f)) i
    rw [AlgEquiv.apply_symm_apply, coord_counit_right, coord_delta, right_id]

private def commOp (i j : Fin 3) : Fin 3 :=
  if i = 0 then j else if j = 0 then i else 1

private def leftOp (i j : Fin 3) : Fin 3 :=
  if i = 0 then j else i

private noncomputable abbrev commBialgebra : Bialgebra ℚ A :=
  makeBialgebra commOp (by decide) (by decide) (by decide)

private noncomputable abbrev leftBialgebra : Bialgebra ℚ A :=
  makeBialgebra leftOp (by decide) (by decide) (by decide)

private theorem comm_bialgebra_cocomm : @IsCocommutative ℚ A _ _ commBialgebra := by
  intro f
  change TensorProduct.comm ℚ A A (delta commOp f) = delta commOp f
  apply coord_ext
  intro i j
  rw [coord_flip, coord_delta, coord_delta]
  exact congrArg f ((by decide : ∀ a b, commOp a b = commOp b a) j i)

private theorem left_bialgebra_not_cocomm : ¬ @IsCocommutative ℚ A _ _ leftBialgebra := by
  intro hc
  let f : A := fun i => if i = 1 then 1 else 0
  have he := hc f
  change TensorProduct.comm ℚ A A (delta leftOp f) = delta leftOp f at he
  have he' := congrArg (coord 1 2) he
  rw [coord_flip, coord_delta, coord_delta] at he'
  exact (by decide : f (leftOp 2 1) ≠ f (leftOp 1 2)) he'

end OMA.Mo434961

open OMA.Mo434961

theorem OMA.solution : type_of% @OMA.S_mo_434961.main := by
  refine ⟨?_, flip_iff, iso_iff, ?_⟩
  · intro R H₁ H₂ _ _ _ _ _ φ M N _ _ _ _ f
    constructor
    · intro h a m
      exact h (φ a) m
    · intro h a m
      obtain ⟨b, rfl⟩ := φ.surjective a
      exact h b m
  · refine ⟨commBialgebra, leftBialgebra, comm_bialgebra_cocomm, left_bialgebra_not_cocomm, ?_⟩
    intro φ hφ
    exact left_bialgebra_not_cocomm
      ((iso_iff ℚ A A commBialgebra leftBialgebra φ hφ).mp comm_bialgebra_cocomm)
