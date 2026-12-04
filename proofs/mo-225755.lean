import OMAStatements.S_mo_225755

open OMA.S_mo_225755
open scoped BigOperators TensorProduct

namespace OMA225755

lemma basis_sort {V I : Type} [AddCommGroup V] [Module ℚ V] [LinearOrder I]
    (b : Module.Basis I ℚ V) (s : Finset I) :
    b.ExteriorAlgebra s = ((s.sort (· ≤ ·)).map fun i => ExteriorAlgebra.ι ℚ (b i)).prod := by
  rw [ExteriorAlgebra.basis_apply]
  unfold ExteriorAlgebra.ιMulti_family
  rw [ExteriorAlgebra.ιMulti_apply]
  congr 1
  change List.ofFn ((fun i => ExteriorAlgebra.ι ℚ (b i)) ∘ s.orderEmbOfFin rfl) = _
  rw [← List.map_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    rw [List.getElem_ofFn]
    rfl

lemma sort_disjSum {I J : Type} [LinearOrder I] [LinearOrder J]
    (s : Finset I) (t : Finset J) :
    let u : Finset (I ⊕ₗ J) := s.disjSum t
    u.sort (· ≤ ·) =
      (s.sort (· ≤ ·)).map (fun i => toLex (Sum.inl i)) ++
      (t.sort (· ≤ ·)).map (fun j => toLex (Sum.inr j)) := by
  let u : Finset (I ⊕ₗ J) := s.disjSum t
  let il : I → I ⊕ₗ J := fun i => toLex (Sum.inl i)
  let ir : J → I ⊕ₗ J := fun j => toLex (Sum.inr j)
  let l := (s.sort (· ≤ ·)).map il
  let r := (t.sort (· ≤ ·)).map ir
  change u.sort (· ≤ ·) = l ++ r
  have hil : Function.Injective il := Sum.inl_injective
  have hir : Function.Injective ir := Sum.inr_injective
  have hdis : ∀ a ∈ l, ∀ b ∈ r, a ≠ b := by
    intro a ha b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    exact Sum.inl_ne_inr
  apply List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂ => le_antisymm h₁ h₂)
  · exact Finset.pairwise_sort _ _
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact (Finset.pairwise_sort s (· ≤ ·)).map _ (fun _ => by simp [il])
    · exact (Finset.pairwise_sort t (· ≤ ·)).map _ (fun _ => by simp [ir])
    · intro a ha b hb
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      exact Sum.Lex.inl_le_inr i j
  · apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).mpr
    · intro a
      change a ∈ u.sort (· ≤ ·) ↔ a ∈ l ++ r
      rw [Finset.mem_sort]
      change ofLex a ∈ s.disjSum t ↔ _
      simp only [l, r, il, ir, List.mem_append, List.mem_map, Finset.mem_sort, Finset.mem_disjSum]
      rfl
    · rw [List.nodup_append]
      exact ⟨(Finset.sort_nodup _ _).map hil, (Finset.sort_nodup _ _).map hir,
        hdis⟩

noncomputable def mulTensor {V W E : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] [AddCommGroup E] [Module ℚ E]
    (f : V →ₗ[ℚ] E) (g : W →ₗ[ℚ] E) :
    ExteriorAlgebra ℚ V ⊗[ℚ] ExteriorAlgebra ℚ W →ₗ[ℚ] ExteriorAlgebra ℚ E :=
  (LinearMap.mul' ℚ _).comp
    (TensorProduct.map (ExteriorAlgebra.map f).toLinearMap (ExteriorAlgebra.map g).toLinearMap)

@[simp] lemma mulTensor_tmul {V W E : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] [AddCommGroup E] [Module ℚ E]
    (f : V →ₗ[ℚ] E) (g : W →ₗ[ℚ] E) (x : ExteriorAlgebra ℚ V) (y : ExteriorAlgebra ℚ W) :
    mulTensor f g (x ⊗ₜ[ℚ] y) = ExteriorAlgebra.map f x * ExteriorAlgebra.map g y := by
  simp [mulTensor]

lemma mulTensor_bijective {V W E : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W] [AddCommGroup E] [Module ℚ E]
    (e : (V × W) ≃ₗ[ℚ] E) :
    Function.Bijective (mulTensor (e.toLinearMap.comp (LinearMap.inl ℚ V W))
      (e.toLinearMap.comp (LinearMap.inr ℚ V W))) := by
  classical
  let I := Fin (Module.finrank ℚ V)
  let J := Fin (Module.finrank ℚ W)
  let b : Module.Basis I ℚ V := Module.finBasis ℚ V
  let c : Module.Basis J ℚ W := Module.finBasis ℚ W
  let d : Module.Basis (I ⊕ₗ J) ℚ E := (b.prod c).map e
  let perm : Finset I × Finset J ≃ Finset (I ⊕ₗ J) := Finset.sumEquiv.symm.toEquiv
  let f := e.toLinearMap.comp (LinearMap.inl ℚ V W)
  let g := e.toLinearMap.comp (LinearMap.inr ℚ V W)
  let src := b.ExteriorAlgebra.tensorProduct c.ExteriorAlgebra
  let dst := d.ExteriorAlgebra.reindex perm.symm
  have heq : mulTensor f g = (src.equiv dst (Equiv.refl _)).toLinearMap := by
    apply src.ext
    rintro ⟨s,t⟩
    change mulTensor f g (b.ExteriorAlgebra.tensorProduct c.ExteriorAlgebra (s,t)) = _
    simp only [Module.Basis.tensorProduct_apply, mulTensor_tmul, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply, dst, Module.Basis.reindex_apply, Equiv.symm_symm]
    let u : Finset (I ⊕ₗ J) := s.disjSum t
    change ExteriorAlgebra.map f (b.ExteriorAlgebra s) *
      ExteriorAlgebra.map g (c.ExteriorAlgebra t) = d.ExteriorAlgebra u
    rw [basis_sort b, basis_sort c, basis_sort d u, sort_disjSum s t, List.map_append, List.prod_append]
    simp only [map_list_prod, List.map_map, Function.comp_def]
    congr 3
    · funext i
      simp [ExteriorAlgebra.map]
      change f (b i) = e (b.prod c (Sum.inl i))
      simp [f]
    · funext j
      simp [ExteriorAlgebra.map]
      change g (c j) = e (b.prod c (Sum.inr j))
      simp [g]
  exact heq.symm ▸ (src.equiv dst (Equiv.refl _)).bijective

noncomputable def average (V : Type) [AddCommGroup V] [Module ℚ V] (n : ℕ) :
    (Fin n → V) →ₗ[ℚ] V :=
  (n : ℚ)⁻¹ • ∑ i : Fin n, LinearMap.proj i

lemma average_diag (V : Type) [AddCommGroup V] [Module ℚ V] {n : ℕ} (hn : 1 ≤ n)
    (v : V) : average V n (diagLinearMap V n v) = v := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp [average, diagLinearMap, LinearMap.sum_apply, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_smul, hn']

lemma average_perm (V : Type) [AddCommGroup V] [Module ℚ V] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : Fin n → V) :
    average V n (permLinearMap V σ x) = average V n x := by
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply]
  congr 1
  exact (σ.symm.sum_comp x)

noncomputable def split (V : Type) [AddCommGroup V] [Module ℚ V] {n : ℕ} (hn : 1 ≤ n) :
    (V × (average V n).ker) ≃ₗ[ℚ] (Fin n → V) :=
  LinearEquiv.ofBijective ((diagLinearMap V n).coprod (average V n).ker.subtype) (by
    constructor
    · rintro ⟨v,x⟩ ⟨w,y⟩ h
      change diagLinearMap V n v + x.val = diagLinearMap V n w + y.val at h
      have hx : average V n x.val = 0 := x.property
      have hy : average V n y.val = 0 := y.property
      have hv : v = w := by
        simpa [map_add, average_diag V hn, hx, hy] using congrArg (average V n) h
      subst w
      exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
    · intro x
      refine ⟨(average V n x, ⟨x - diagLinearMap V n (average V n x), ?_⟩), ?_⟩
      · change average V n (x - diagLinearMap V n (average V n x)) = 0
        rw [map_sub, average_diag V hn, sub_self]
      · change diagLinearMap V n (average V n x) +
            (x - diagLinearMap V n (average V n x)) = x
        abel)

lemma split_bijective (V : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    {n : ℕ} (hn : 1 ≤ n) :
    Function.Bijective (mulTensor (diagLinearMap V n) (average V n).ker.subtype) := by
  let W := (average V n).ker
  let e := split V hn
  have hf : e.toLinearMap.comp (LinearMap.inl ℚ V W) = diagLinearMap V n := by
    ext v i
    change v + 0 = v
    simp
  have hg : e.toLinearMap.comp (LinearMap.inr ℚ V W) = (average V n).ker.subtype := by
    ext v i
    change 0 + v.val i = v.val i
    simp
  rw [← hf, ← hg]
  exact mulTensor_bijective e

def fixedSubmodule {B S : Type} [AddCommGroup B] [Module ℚ B] (act : S → B →ₗ[ℚ] B) :
    Submodule ℚ B where
  carrier := {b | ∀ s, act s b = b}
  zero_mem' s := map_zero _
  add_mem' hx hy s := by rw [map_add, hx s, hy s]
  smul_mem' r _ hx s := by rw [map_smul, hx s]

lemma fixed_tensor {A B I S : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [Fintype I] (b : Module.Basis I ℚ A)
    (act : S → B →ₗ[ℚ] B) (t : A ⊗[ℚ] B)
    (ht : ∀ s, TensorProduct.map LinearMap.id (act s) t = t) :
    ∃ z : A ⊗[ℚ] fixedSubmodule act,
      TensorProduct.map LinearMap.id (fixedSubmodule act).subtype z = t := by
  classical
  let coord (i : I) : A ⊗[ℚ] B →ₗ[ℚ] B :=
    (TensorProduct.lid ℚ B).toLinearMap.comp (TensorProduct.map (b.coord i) LinearMap.id)
  have hc (i : I) (x : A) (y : B) : coord i (x ⊗ₜ[ℚ] y) = b.coord i x • y := by
    simp [coord]
  have commute (i : I) (s : S) (u : A ⊗[ℚ] B) :
      coord i (TensorProduct.map LinearMap.id (act s) u) = act s (coord i u) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [hc]
    | add x y hx hy => simp [hx, hy]
  have hmem (i : I) : coord i t ∈ fixedSubmodule act := by
    intro s
    rw [← commute, ht]
  have decomp (u : A ⊗[ℚ] B) : (∑ i : I, b i ⊗ₜ[ℚ] coord i u) = u := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
        simp only [hc, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
        congr 1
        exact b.sum_repr x
    | add x y hx hy =>
        simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]
  refine ⟨∑ i : I, b i ⊗ₜ[ℚ] (⟨coord i t, hmem i⟩ : fixedSubmodule act), ?_⟩
  simpa using decomp t

lemma tensor_subtype_injective {A B : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (U : Submodule ℚ B) :
    Function.Injective (TensorProduct.map (LinearMap.id (M := A)) U.subtype) := by
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property U.subtype Subtype.val_injective
    (LinearMap.id (M := U))
  apply Function.LeftInverse.injective (g := TensorProduct.map LinearMap.id r)
  intro z
  have hr' (u : U) : r (u : B) = u := LinearMap.congr_fun hr u
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [hr']
  | add x y hx hy => simp [hx, hy]

noncomputable def actOnKer (V : Type) [AddCommGroup V] [Module ℚ V] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (average V n).ker →ₗ[ℚ] (average V n).ker :=
  ((permLinearMap V σ).comp (average V n).ker.subtype).codRestrict (average V n).ker (by
    intro x
    change average V n (permLinearMap V σ x.val) = 0
    rw [average_perm]
    exact x.property)

lemma equivariant {V : Type} [AddCommGroup V] [Module ℚ V] {n : ℕ}
    (σ : Equiv.Perm (Fin n))
    (z : ExteriorAlgebra ℚ V ⊗[ℚ] ExteriorAlgebra ℚ (average V n).ker) :
    mulTensor (diagLinearMap V n) (average V n).ker.subtype
        (TensorProduct.map LinearMap.id (ExteriorAlgebra.map (actOnKer V σ)).toLinearMap z) =
      ExteriorAlgebra.map (permLinearMap V σ)
        (mulTensor (diagLinearMap V n) (average V n).ker.subtype z) := by
  have hd : (permLinearMap V σ).comp (diagLinearMap V n) = diagLinearMap V n := by
    ext v i
    rfl
  have hw : (average V n).ker.subtype.comp (actOnKer V σ) =
      (permLinearMap V σ).comp (average V n).ker.subtype := rfl
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
      mulTensor_tmul, map_mul, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hd, hw]
  | add x y hx hy => simp [hx, hy]

end OMA225755

open OMA225755

theorem OMA.solution : type_of% @OMA.S_mo_225755.main := by
  intro V _ _ _ n hn
  classical
  let R := ExteriorAlgebra ℚ V
  let W := (average V n).ker
  let B := ExteriorAlgebra ℚ W
  let E := ExteriorAlgebra ℚ (Fin n → V)
  let act (σ : Equiv.Perm (Fin n)) : B →ₗ[ℚ] B :=
    (ExteriorAlgebra.map (actOnKer V σ)).toLinearMap
  let U := fixedSubmodule act
  let μ : R ⊗[ℚ] B →ₗ[ℚ] E := mulTensor (diagLinearMap V n) W.subtype
  let j : R ⊗[ℚ] U →ₗ[ℚ] R ⊗[ℚ] B := TensorProduct.map LinearMap.id U.subtype
  have hμ : Function.Bijective μ := split_bijective V hn
  have hj : Function.Injective j := tensor_subtype_injective U
  have hact (σ : Equiv.Perm (Fin n)) (z : R ⊗[ℚ] B) :
      μ (TensorProduct.map LinearMap.id (act σ) z) =
        ExteriorAlgebra.map (permLinearMap V σ) (μ z) := equivariant σ z
  have hfix (z : R ⊗[ℚ] U) : μ (j z) ∈ supersymPower V n := by
    intro σ
    rw [← hact σ]
    apply congrArg μ
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
        have hy : act σ (y : B) = y := y.property σ
        simp [j, hy]
    | add x y hx hy => simp [hx, hy]
  let : Module R (supersymPower V n) := supersymModule V n
  let F : R ⊗[ℚ] U →ₗ[R] supersymPower V n :=
    { toFun := fun z => ⟨μ (j z), hfix z⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change μ (j (x + y)) = μ (j x) + μ (j y)
        simp
      map_smul' := by
        intro a z
        apply Subtype.ext
        change μ (j (a • z)) = ExteriorAlgebra.map (diagLinearMap V n) a * μ (j z)
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul x y =>
            change μ (j ((a * x) ⊗ₜ[ℚ] y)) =
              ExteriorAlgebra.map (diagLinearMap V n) a * μ (j (x ⊗ₜ[ℚ] y))
            simp only [j, TensorProduct.map_tmul, LinearMap.id_apply, Submodule.subtype_apply]
            exact (by
              simp [mul_assoc] :
              mulTensor (diagLinearMap V n) W.subtype ((a * x) ⊗ₜ[ℚ] (y : ExteriorAlgebra ℚ W)) =
                ExteriorAlgebra.map (diagLinearMap V n) a *
                  mulTensor (diagLinearMap V n) W.subtype (x ⊗ₜ[ℚ] (y : ExteriorAlgebra ℚ W)))
        | add x y hx hy => simp [smul_add, mul_add, hx, hy] }
  have hF : Function.Bijective F := by
    constructor
    · intro x y h
      exact hj (hμ.injective (congrArg Subtype.val h))
    · intro x
      obtain ⟨t, ht⟩ := hμ.surjective (x : E)
      have htf (σ : Equiv.Perm (Fin n)) : TensorProduct.map LinearMap.id (act σ) t = t := by
        apply hμ.injective
        rw [hact, ht]
        exact x.property σ
      obtain ⟨z, hz⟩ := fixed_tensor (Module.finBasis ℚ V).ExteriorAlgebra act t htf
      refine ⟨z, Subtype.ext ?_⟩
      change μ (j z) = (x : E)
      exact (congrArg μ hz).trans ht
  exact Module.Free.of_equiv (LinearEquiv.ofBijective F hF)
