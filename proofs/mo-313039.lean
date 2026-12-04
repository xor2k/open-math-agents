import OMAStatements.S_mo_313039
open OMA.S_mo_313039
open scoped TensorProduct Cardinal

namespace Mo313039

def Space (k ι : Type) [Zero k] := Option ι →₀ k

section
variable (k : Type) [Field k] (ι : Type)

noncomputable instance : AddCommGroup (Space k ι) :=
  inferInstanceAs (AddCommGroup (Option ι →₀ k))

noncomputable instance : Module k (Space k ι) :=
  inferInstanceAs (Module k (Option ι →₀ k))

noncomputable def basis : Module.Basis (Option ι) k (Space k ι) :=
  Finsupp.basisSingleOne

noncomputable def comul : Space k ι →ₗ[k] Space k ι ⊗[k] Space k ι :=
  (basis k ι).constr k (fun i =>
    match i with
    | none => basis k ι none ⊗ₜ[k] basis k ι none
    | some j => basis k ι none ⊗ₜ[k] basis k ι (some j) +
        basis k ι (some j) ⊗ₜ[k] basis k ι none)

noncomputable def counit : Space k ι →ₗ[k] k :=
  (basis k ι).constr k (fun i => match i with | none => 1 | some _ => 0)

noncomputable instance coalgebra : Coalgebra k (Space k ι) where
  comul := comul k ι
  counit := counit k ι
  coassoc := by
    apply (basis k ι).ext
    intro i
    cases i <;>
      simp [comul, TensorProduct.tmul_add, TensorProduct.add_tmul, add_assoc]
  rTensor_counit_comp_comul := by
    apply (basis k ι).ext
    intro i
    cases i <;> simp [comul, counit]
  lTensor_counit_comp_comul := by
    apply (basis k ι).ext
    intro i
    cases i <;> simp [comul, counit]

@[simp] lemma comul_none :
    Coalgebra.comul (R := k) (basis k ι none) = basis k ι none ⊗ₜ[k] basis k ι none := by
  change comul k ι (basis k ι none) = _
  simp [comul]

@[simp] lemma comul_some (i : ι) :
    Coalgebra.comul (R := k) (basis k ι (some i)) =
      basis k ι none ⊗ₜ[k] basis k ι (some i) +
        basis k ι (some i) ⊗ₜ[k] basis k ι none := by
  change comul k ι (basis k ι (some i)) = _
  simp [comul]

@[simp] lemma counit_none : Coalgebra.counit (R := k) (basis k ι none) = 1 := by
  change counit k ι (basis k ι none) = _
  simp [counit]

@[simp] lemma counit_some (i : ι) : Coalgebra.counit (R := k) (basis k ι (some i)) = 0 := by
  change counit k ι (basis k ι (some i)) = _
  simp [counit]

end

section
variable (k : Type) [Field k] (ι : Type)

abbrev Dual := WithConv (Module.Dual k (Space k ι))

noncomputable def coordinates : Dual k ι ≃ₗ[k] k × (ι → k) :=
  (WithConv.linearEquiv k _).trans (((basis k ι).constr k).symm.trans
    (LinearEquiv.piOptionEquivProd k))

@[simp] lemma coordinates_fst (f : Dual k ι) :
    (coordinates k ι f).1 = f.ofConv (basis k ι none) := by
  change ((basis k ι).constr k).symm f.ofConv none = _
  rw [Module.Basis.constr_symm_apply]

@[simp] lemma coordinates_snd (f : Dual k ι) (i : ι) :
    (coordinates k ι f).2 i = f.ofConv (basis k ι (some i)) := by
  change ((basis k ι).constr k).symm f.ofConv (some i) = _
  rw [Module.Basis.constr_symm_apply]

lemma coordinates_mul (f g : Dual k ι) :
    coordinates k ι (f * g) =
      ((coordinates k ι f).1 * (coordinates k ι g).1,
        (coordinates k ι f).1 • (coordinates k ι g).2 +
        (coordinates k ι g).1 • (coordinates k ι f).2) := by
  apply Prod.ext
  · simp
  · funext i
    simp [mul_comm]

lemma coordinates_one : coordinates k ι 1 = (1, 0) := by
  apply Prod.ext
  · simp
  · funext i
    simp

end

noncomputable def dualEquiv (k ι κ : Type) [Field k] (e : (ι → k) ≃ₗ[k] (κ → k)) :
    Dual k ι ≃ₐ[k] Dual k κ := by
  let L := (coordinates k ι).trans
    ((LinearEquiv.prodCongr (LinearEquiv.refl k k) e).trans (coordinates k κ).symm)
  have hL (f : Dual k ι) :
      coordinates k κ (L f) = ((coordinates k ι f).1, e (coordinates k ι f).2) := by
    exact (coordinates k κ).apply_symm_apply _
  have hone : L 1 = 1 := by
    apply (coordinates k κ).injective
    simp only [hL, coordinates_one, map_zero]
  refine { L with map_mul' := ?_, commutes' := ?_ }
  · intro f g
    change L (f * g) = L f * L g
    apply (coordinates k κ).injective
    rw [hL, coordinates_mul, coordinates_mul, hL, hL]
    simp
  · intro r
    change L (algebraMap k (Dual k ι) r) = algebraMap k (Dual k κ) r
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, hone]

open Cardinal

abbrev S := Set ℕ
abbrev K := FractionRing (MvPolynomial (Set S) (ZMod 2))

lemma sizeS : ℵ₀ ≤ #S := by
  rw [Cardinal.mk_set, Cardinal.mk_nat]
  exact (Cardinal.cantor _).le

lemma sizeK : #K = 2 ^ #S := by
  rw [IsFractionRing.cardinalMk (MvPolynomial (Set S) (ZMod 2)) K,
    MvPolynomial.cardinalMk_eq_max, Cardinal.mk_set]
  have h := sizeS.trans (Cardinal.cantor (#S)).le
  have h' : #(ZMod 2) ≤ 2 ^ #S := by
    exact (Cardinal.lt_aleph0_of_finite (ZMod 2)).le.trans h
  rw [max_eq_right h', max_eq_left h]

lemma functionSize : #(S → K) = #K := by
  rw [← Cardinal.power_def, sizeK, ← Cardinal.power_mul,
    Cardinal.mul_eq_max sizeS sizeS, max_self]

lemma geomIndependent : LinearIndependent K (fun a : Set.univ (α := K) =>
    fun n : ℕ => (a : K) ^ n) := by
  let shift : Module.End K (ℕ → K) :=
    { toFun := fun f n => f (n + 1)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply shift.eigenvectors_linearIndependent Set.univ
  intro a
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  constructor
  · funext n
    change (a : K) ^ (n + 1) = (a : K) * (a : K) ^ n
    rw [pow_succ, mul_comm]
  · intro h
    have hh := congrFun h 0
    simp at hh

lemma rankLower : #K ≤ Module.rank K (ℕ → K) := by
  simpa using geomIndependent.cardinal_le_rank

lemma rankNatSet : Module.rank K (ℕ → K) = Module.rank K (S → K) := by
  let j : ℕ ↪ S := ⟨fun n => {n}, by
    intro m n h
    simpa using h⟩
  let p : S → ℕ := Function.invFun j
  have hp : Function.Surjective p := (Function.leftInverse_invFun j.injective).surjective
  let L : (ℕ → K) →ₗ[K] (S → K) :=
    { toFun := fun f s => f (p s)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hL : Function.Injective L := by
    intro f g h
    funext n
    obtain ⟨s, rfl⟩ := hp n
    exact congrFun h s
  have hm := LinearMap.rank_le_of_injective L hL
  have hu : Module.rank K (S → K) ≤ #K := by
    rw [← functionSize]
    exact rank_le_card _ _
  exact le_antisymm hm (hu.trans rankLower)

end Mo313039
open Mo313039

theorem OMA.solution : type_of% @OMA.S_mo_313039.main := by
  refine ⟨K, inferInstance, ModuleCat.of K (Space K ℕ), ModuleCat.of K (Space K S),
    coalgebra K ℕ, coalgebra K S, ?_, ?_⟩
  · exact ⟨dualEquiv K ℕ S (LinearEquiv.ofRankEq _ _ rankNatSet)⟩
  · constructor
    intro e
    have hr : Module.rank K (Space K ℕ) = Module.rank K (Space K S) :=
      e.toLinearEquiv.rank_eq
    have hN : #(Option ℕ) = Module.rank K (Space K ℕ) := by
      simpa only [Cardinal.lift_id] using (basis K ℕ).mk_eq_rank
    have hS : #(Option S) = Module.rank K (Space K S) := by
      simpa only [Cardinal.lift_id] using (basis K S).mk_eq_rank
    have hn : #(Option ℕ) = ℵ₀ := by
      rw [Cardinal.mk_option, Cardinal.mk_nat]
      exact Cardinal.add_eq_left le_rfl (by simp)
    have hle : #S ≤ #(Option S) :=
      Cardinal.mk_le_of_injective (f := @Option.some S) (fun _ _ h => Option.some.inj h)
    have hlt : ℵ₀ < #S := by
      rw [Cardinal.mk_set, Cardinal.mk_nat]
      exact Cardinal.cantor _
    exact hlt.not_ge (hle.trans (hS.trans (hr.symm.trans (hN.symm.trans hn))).le)
