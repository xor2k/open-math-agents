import OMAStatements.S_mo_510716

namespace OMA.P_mo_510716

open OMA.S_mo_510716 TensorProduct Finset ExteriorAlgebra
open scoped ContDiff

/-! ### Parity -/

section par
variable {n : ℕ}

lemma parity_ι (m : Fin n → ℝ) : parity n (ι ℝ m) = -ι ℝ m := by
  unfold parity; rw [map_apply_ι]; simp

lemma parity_parity (a : Grassmann n) : parity n (parity n a) = a := by
  have : (parity n).comp (parity n) = AlgHom.id ℝ _ := by
    apply ExteriorAlgebra.hom_ext
    ext m
    simp [parity_ι]
  exact AlgHom.congr_fun this a

lemma ι_comm (a : Grassmann n) (m : Fin n → ℝ) : a * ι ℝ m = ι ℝ m * parity n a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | ι x => rw [parity_ι, mul_neg, eq_neg_iff_add_eq_zero, ι_add_mul_swap]
  | mul a b ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]

lemma odd_comm {a : Grassmann n} (ha : IsOdd a) (b : Grassmann n) : a * b = parity n b * a := by
  have ha' : parity n a = -a := ha
  induction b using ExteriorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | ι x => rw [parity_ι, ι_comm, ha', mul_neg, neg_mul]
  | mul b c hb hc => rw [map_mul, ← mul_assoc, hb, mul_assoc, hc, mul_assoc]
  | add b c hb hc => rw [map_add, add_mul, mul_add, hb, hc]

lemma odd_sq {a : Grassmann n} (ha : IsOdd a) : a * a = 0 := by
  have h := odd_comm ha a
  have ha' : parity n a = -a := ha
  rw [ha', neg_mul] at h
  have h2 : (2 : ℝ) • (a * a) = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

lemma odd_sum {N : ℕ} {a : Fin N → Grassmann n} (ha : ∀ i, IsOdd (a i)) (c : Fin N → ℝ) : IsOdd (∑ i, c i • a i) := by
  show parity n _ = _
  rw [map_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have : parity n (a i) = -a i := ha i
  rw [map_smul, this, smul_neg]

end par

section points
variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- The point v_1 ⊗ a_1 + ... + v_N ⊗ a_N. -/
def mkP {n N : ℕ} (v : Fin N → V) (a : Fin N → Grassmann n) (ha : ∀ i, IsOdd (a i)) : OddPoint V n :=
  ⟨∑ i, v i ⊗ₜ[ℝ] a i, by
    rw [map_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : parity n (a i) = -a i := ha i
    rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, this, tmul_neg]⟩

lemma exists_rep {n : ℕ} (x : OddPoint V n) : ∃ (N : ℕ) (v : Fin N → V) (a : Fin N → Grassmann n) (ha : ∀ i, IsOdd (a i)), x = mkP v a ha := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset x
  let e := s.equivFin
  let v : Fin s.card → V := fun i => (e.symm i).1.1
  let b : Fin s.card → Grassmann n := fun i => (e.symm i).1.2
  have hb : x = ∑ i, v i ⊗ₜ[ℝ] b i := by
    rw [hs, ← Finset.sum_coe_sort]
    exact (Equiv.sum_comp e.symm (fun j : s => j.1.1 ⊗ₜ[ℝ] j.1.2)).symm
  have ho : ∀ i, IsOdd ((2⁻¹ : ℝ) • (b i - parity n (b i))) := fun i => by
    show parity n _ = _
    rw [map_smul, map_sub, parity_parity, ← smul_neg, neg_sub]
  refine ⟨s.card, v, fun i => (2⁻¹ : ℝ) • (b i - parity n (b i)), ho, Subtype.ext ?_⟩
  show x = ∑ i, v i ⊗ₜ[ℝ] ((2⁻¹ : ℝ) • (b i - parity n (b i)))
  have h1 : ∑ i, v i ⊗ₜ[ℝ] ((2⁻¹ : ℝ) • (b i - parity n (b i))) = (2⁻¹ : ℝ) • (x - (parity n).toLinearMap.lTensor V x) := by
    rw [hb, map_sum, ← sum_sub_distrib, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, ← tmul_sub, tmul_smul]
  rw [h1, hx, sub_neg_eq_add, ← two_smul ℝ x, smul_smul]; norm_num

/-- The generators of the Grassmann algebra. -/
noncomputable abbrev gen {n : ℕ} (i : Fin n) : Grassmann n := ι ℝ (Pi.single i 1)

lemma gen_odd {n : ℕ} (i : Fin n) : IsOdd (gen i) := parity_ι _

/-- The generic point with vectors v. -/
noncomputable def pt {N : ℕ} (v : Fin N → V) : OddPoint V N := mkP v gen gen_odd

/-- The homomorphism which sends the generators to given odd elements. -/
noncomputable def subst {n N : ℕ} (a : Fin N → Grassmann n) (ha : ∀ i, IsOdd (a i)) : Grassmann N →ₐ[ℝ] Grassmann n :=
  ExteriorAlgebra.lift ℝ ⟨Fintype.linearCombination ℝ a, fun m => by
    rw [Fintype.linearCombination_apply]; exact odd_sq (odd_sum ha m)⟩

lemma subst_ι {n N : ℕ} (a : Fin N → Grassmann n) (ha : ∀ i, IsOdd (a i)) (m : Fin N → ℝ) : subst a ha (ι ℝ m) = ∑ i, m i • a i := by
  unfold subst; rw [lift_ι_apply, Fintype.linearCombination_apply]

lemma subst_gen {n N : ℕ} (a : Fin N → Grassmann n) (ha : ∀ i, IsOdd (a i)) (i : Fin N) : subst a ha (gen i) = a i := by
  rw [subst_ι]; simp [Pi.single_apply, ite_smul]

lemma subst_parity {n N : ℕ} (a : Fin N → Grassmann n) (ha : ∀ i, IsOdd (a i)) (b : Grassmann N) :
    subst a ha (parity N b) = parity n (subst a ha b) := by
  have : (subst a ha).comp (parity N) = (parity n).comp (subst a ha) := by
    apply ExteriorAlgebra.hom_ext
    ext m
    have h := odd_sum ha (Pi.single m 1)
    have h : parity n (∑ i, (Pi.single m 1 : Fin N → ℝ) i • a i) = -∑ i, (Pi.single m 1 : Fin N → ℝ) i • a i := h
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, LinearMap.coe_single, parity_ι,
      map_neg, subst_ι, h]
  exact AlgHom.congr_fun this b

/-- A function is determined by its values at generic points. -/
lemma val_subst (F : Superfunction V) {n N : ℕ} (v : Fin N → V) (a : Fin N → Grassmann n) (ha : ∀ i, IsOdd (a i)) :
    F.toFun n (mkP v a ha) = subst a ha (F.toFun N (pt v)) := by
  refine F.natural (subst a ha) (subst_parity a ha) _ _ ?_
  show ∑ i, v i ⊗ₜ[ℝ] a i = (subst a ha).toLinearMap.lTensor V (∑ i, v i ⊗ₜ[ℝ] gen i)
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, subst_gen]

/-! ### From forms to functions -/

/-- The point in the tensor product of the exterior algebra of V and the Grassmann algebra. -/
noncomputable def J (V : Type) [AddCommGroup V] [Module ℝ V] (n : ℕ) : V ⊗[ℝ] Grassmann n →ₗ[ℝ] ExteriorAlgebra ℝ V ⊗[ℝ] Grassmann n :=
  (ι ℝ).rTensor (Grassmann n)

lemma prod_tmul {n k : ℕ} (v : Fin k → V) (a : Fin k → Grassmann n) :
    (List.ofFn fun j => (ι ℝ (v j)) ⊗ₜ[ℝ] a j).prod = ιMulti ℝ k v ⊗ₜ[ℝ] (List.ofFn a).prod := by
  induction k with
  | zero => simp [Algebra.TensorProduct.one_def]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun j => v j.succ) (fun j => a j.succ), Algebra.TensorProduct.tmul_mul_tmul,
      List.ofFn_succ, List.prod_cons, ιMulti_succ_apply]
    rfl

lemma J_pow {n N : ℕ} (v : Fin N → V) (a : Fin N → Grassmann n) (k : ℕ) :
    J V n (∑ i, v i ⊗ₜ[ℝ] a i) ^ k = ∑ i : Fin k → Fin N, ιMulti ℝ k (v ∘ i) ⊗ₜ[ℝ] (List.ofFn (a ∘ i)).prod := by
  have h1 : J V n (∑ i, v i ⊗ₜ[ℝ] a i) = ∑ i, (ι ℝ (v i)) ⊗ₜ[ℝ] a i := by
    unfold J; rw [map_sum]; rfl
  rw [h1, ← MultilinearMap.mkPiAlgebraFin_apply_const (R := ℝ), MultilinearMap.map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [MultilinearMap.mkPiAlgebraFin_apply]
  exact prod_tmul (v ∘ i) (a ∘ i)

/-- The value of a sequence of forms on the first factor. -/
noncomputable def W (w : Forms V) (n : ℕ) : ExteriorAlgebra ℝ V ⊗[ℝ] Grassmann n →ₗ[ℝ] Grassmann n :=
  (TensorProduct.lid ℝ (Grassmann n)).toLinearMap ∘ₗ (liftAlternating w).rTensor (Grassmann n)

lemma W_tmul (w : Forms V) {n : ℕ} (x : ExteriorAlgebra ℝ V) (a : Grassmann n) : W w n (x ⊗ₜ a) = liftAlternating w x • a := by
  simp [W]

noncomputable def term (w : Forms V) {n : ℕ} (x : V ⊗[ℝ] Grassmann n) (k : ℕ) : Grassmann n := ((k.factorial : ℝ)⁻¹) • W w n (J V n x ^ k)

lemma term_eq (w : Forms V) {n N : ℕ} (v : Fin N → V) (a : Fin N → Grassmann n) (k : ℕ) :
    term w (∑ i, v i ⊗ₜ[ℝ] a i) k = ((k.factorial : ℝ)⁻¹) • ∑ i : Fin k → Fin N, w k (v ∘ i) • (List.ofFn (a ∘ i)).prod := by
  unfold term
  rw [J_pow, map_sum]
  simp only [W_tmul, liftAlternating_apply_ιMulti]

lemma term_zero (w : Forms V) {n N : ℕ} (v : Fin N → V) (a : Fin N → Grassmann n) {k : ℕ} (hk : N < k) :
    term w (∑ i, v i ⊗ₜ[ℝ] a i) k = 0 := by
  rw [term_eq]
  convert smul_zero _
  refine sum_eq_zero fun i _ => ?_
  have hi : ¬ Function.Injective i := fun h => by
    have := Fintype.card_le_of_injective i h
    simp at this; omega
  have : ¬ Function.Injective (v ∘ i) := fun h => hi h.of_comp
  rw [(w k).map_eq_zero_of_not_injective _ this, zero_smul]

lemma finsum_term (w : Forms V) {n N : ℕ} (v : Fin N → V) (a : Fin N → Grassmann n) :
    ∑ᶠ k, term w (∑ i, v i ⊗ₜ[ℝ] a i) k = taylor w v a := by
  rw [finsum_eq_sum_of_support_subset (s := range (N + 1))]
  · exact sum_congr rfl fun k _ => term_eq w v a k
  · intro k hk
    rw [coe_range, Set.mem_Iio]
    by_contra h
    exact hk (term_zero w v a (by omega))

lemma support_finite (w : Forms V) {n : ℕ} (x : OddPoint V n) : (Function.support (term w x.1)).Finite := by
  obtain ⟨N, v, a, ha, rfl⟩ := exists_rep x
  refine (range (N + 1)).finite_toSet.subset fun k hk => ?_
  rw [coe_range, Set.mem_Iio]
  by_contra h
  exact hk (term_zero w v a (by omega))

/-- The function with given coefficients. -/
noncomputable def ofForms (w : Forms V) : Superfunction V where
  toFun n x := ∑ᶠ k, term w x.1 k
  natural {n m} φ _ x y hy := by
    have h1 : ∀ k, term w y.1 k = φ (term w x.1 k) := by
      intro k
      unfold term
      rw [map_smul, hy]
      congr 1
      let Φ : ExteriorAlgebra ℝ V ⊗[ℝ] Grassmann n →ₐ[ℝ] ExteriorAlgebra ℝ V ⊗[ℝ] Grassmann m := Algebra.TensorProduct.map (AlgHom.id ℝ _) φ
      have h2 : ∀ z, J V m (φ.toLinearMap.lTensor V z) = Φ (J V n z) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul u b => rfl
        | add z z' hz hz' => simp only [map_add, hz, hz']
      have h3 : ∀ z, W w m (Φ z) = φ (W w n z) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul u b =>
          show W w m (u ⊗ₜ φ b) = _
          rw [W_tmul, W_tmul, map_smul]
        | add z z' hz hz' => simp only [map_add, hz, hz']
      rw [h2, ← map_pow, h3]
    simp only [h1]
    exact ((φ : Grassmann n →+ Grassmann m).map_finsum (support_finite w x)).symm

lemma ofForms_has (w : Forms V) : HasCoefficients (ofForms w) w := by
  intro n N v a _ x hx
  show ∑ᶠ k, term w x.1 k = _
  rw [hx, finsum_term]

/-! ### From functions to forms -/

/-- The coefficient of the product of all generators. -/
noncomputable def top (k : ℕ) : Grassmann k →ₗ[ℝ] ℝ := liftAlternating (Pi.single k Matrix.detRowAlternating)

/-- The coefficient after a linear substitution. -/
noncomputable def D {k n : ℕ} (A : Fin k → Fin n → ℝ) : Grassmann n →ₗ[ℝ] ℝ :=
  top k ∘ₗ (ExteriorAlgebra.map (Matrix.mulVecLin (Matrix.of A))).toLinearMap

lemma D_same {k n : ℕ} (A : Fin k → Fin n → ℝ) (m : Fin k → Fin n → ℝ) :
    D A (ιMulti ℝ k m) = Matrix.det (Matrix.of fun l p => A p ⬝ᵥ m l) := by
  show top k (ExteriorAlgebra.map _ (ιMulti ℝ k m)) = _
  rw [map_apply_ιMulti, top, liftAlternating_apply_ιMulti, Pi.single_eq_same]
  rfl

lemma D_ne {k n j : ℕ} (h : j ≠ k) (A : Fin k → Fin n → ℝ) (m : Fin j → Fin n → ℝ) : D A (ιMulti ℝ j m) = 0 := by
  show top k (ExteriorAlgebra.map _ (ιMulti ℝ j m)) = _
  rw [map_apply_ιMulti, top, liftAlternating_apply_ιMulti, Pi.single_eq_of_ne h]
  rfl

lemma D_ext {k n : ℕ} {f : Grassmann n →ₗ[ℝ] ℝ} {A : Fin k → Fin n → ℝ} (h1 : ∀ m, f (ιMulti ℝ k m) = D A (ιMulti ℝ k m))
    (h2 : ∀ j, j ≠ k → ∀ m, f (ιMulti ℝ j m) = 0) : f = D A := by
  apply ExteriorAlgebra.lhom_ext
  intro j
  ext m
  show f (ιMulti ℝ j m) = D A (ιMulti ℝ j m)
  by_cases h : j = k
  · subst h; exact h1 m
  · rw [h2 j h, D_ne h]

lemma mat_update {k n : ℕ} (A : Fin k → Fin n → ℝ) (i : Fin k) (r : Fin n → ℝ) (m : Fin k → Fin n → ℝ) :
    (Matrix.of fun l p => Function.update A i r p ⬝ᵥ m l) = (Matrix.of fun l p => A p ⬝ᵥ m l).updateCol i (fun l => r ⬝ᵥ m l) := by
  ext l p
  by_cases h : p = i
  · subst h; simp
  · simp [h]

lemma D_add {k n : ℕ} (A : Fin k → Fin n → ℝ) (i : Fin k) (r s : Fin n → ℝ) :
    D (Function.update A i r) + D (Function.update A i s) = D (Function.update A i (r + s)) := by
  apply D_ext
  · intro m
    show D _ _ + D _ _ = _
    rw [D_same, D_same, D_same, mat_update, mat_update, mat_update, ← Matrix.det_updateCol_add]
    congr 2; funext l; exact (add_dotProduct _ _ _).symm
  · intro j h m
    show D _ _ + D _ _ = _
    rw [D_ne h, D_ne h, add_zero]

lemma D_smul {k n : ℕ} (A : Fin k → Fin n → ℝ) (i : Fin k) (c : ℝ) (r : Fin n → ℝ) :
    c • D (Function.update A i r) = D (Function.update A i (c • r)) := by
  apply D_ext
  · intro m
    show c * D _ _ = _
    rw [D_same, D_same, mat_update, mat_update, ← Matrix.det_updateCol_smul]
    congr 2; funext l; exact (smul_dotProduct c r (m l)).symm
  · intro j h m
    show c * D _ _ = _
    rw [D_ne h, mul_zero]

lemma D_alt {k n : ℕ} (A : Fin k → Fin n → ℝ) {p q : Fin k} (hpq : p ≠ q) (h : A p = A q) : (0 : Grassmann n →ₗ[ℝ] ℝ) = D A := by
  apply D_ext
  · intro m
    rw [D_same]
    exact (Matrix.det_zero_of_column_eq hpq fun l => by simp [h]).symm
  · intro j _ m; rfl

/-- The coefficients of a function: the top coefficient of the value at a generic point. -/
noncomputable def co (F : Superfunction V) (k : ℕ) (v : Fin k → V) : ℝ := top k (F.toFun k (pt v))

lemma co_eq (F : Superfunction V) {k n : ℕ} (A : Fin k → Fin n → ℝ) (u : Fin n → V) :
    co F k (fun i => ∑ j, A i j • u j) = D A (F.toFun n (pt u)) := by
  show top k _ = top k (ExteriorAlgebra.map _ _)
  congr 1
  refine F.natural (ExteriorAlgebra.map (Matrix.mulVecLin (Matrix.of A))) ?_ _ _ ?_
  · intro a
    have : (ExteriorAlgebra.map (Matrix.mulVecLin (Matrix.of A))).comp (parity n) =
        (parity k).comp (ExteriorAlgebra.map (Matrix.mulVecLin (Matrix.of A))) := by
      unfold parity
      rw [map_comp_map, map_comp_map]
      congr 1; ext; simp
    exact AlgHom.congr_fun this a
  · show ∑ i, (∑ j, A i j • u j) ⊗ₜ[ℝ] (gen i : Grassmann k) = (ExteriorAlgebra.map _).toLinearMap.lTensor V (∑ j, u j ⊗ₜ[ℝ] gen j)
    have h1 : ∀ j, ExteriorAlgebra.map (Matrix.mulVecLin (Matrix.of A)) (gen j) = ∑ i, A i j • (gen i : Grassmann k) := by
      intro j
      rw [map_apply_ι]
      have : Matrix.mulVecLin (Matrix.of A) (Pi.single j 1) = ∑ i, A i j • (Pi.single i 1 : Fin k → ℝ) := by
        funext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [this, map_sum]
      simp only [map_smul]
    rw [map_sum]
    simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, h1, tmul_sum, sum_tmul, tmul_smul, ← smul_tmul']
    exact sum_comm

/-- The matrix which selects vectors from v and two more vectors. -/
noncomputable def sel {k : ℕ} (i : Fin k) (r : Fin (k + 2) → ℝ) : Fin k → Fin (k + 2) → ℝ :=
  Function.update (fun p => Pi.single (Fin.castAdd 2 p) 1) i r

lemma sel_sum {k : ℕ} (v : Fin k → V) (i : Fin k) (x y : V) (r : Fin (k + 2) → ℝ) :
    (fun p => ∑ j, sel i r p j • (Fin.append v ![x, y]) j) = Function.update v i (∑ j, r j • (Fin.append v ![x, y]) j) := by
  funext p
  by_cases h : p = i
  · subst h; simp [sel]
  · simp [sel, h, Pi.single_apply, ite_smul]

noncomputable def coAlt (F : Superfunction V) : Forms V := fun k =>
  { toFun := co F k
    map_update_add' := by
      intro inst v i x y
      have e : inst = instDecidableEqFin k := Subsingleton.elim _ _
      subst e
      let u := Fin.append v ![x, y]
      have hx : ∑ j, (Pi.single (Fin.natAdd k 0) 1 : Fin (k + 2) → ℝ) j • u j = x := by simp [Pi.single_apply, ite_smul, u]
      have hy : ∑ j, (Pi.single (Fin.natAdd k 1) 1 : Fin (k + 2) → ℝ) j • u j = y := by simp [Pi.single_apply, ite_smul, u]
      have h1 := sel_sum v i x y (Pi.single (Fin.natAdd k 0) 1)
      have h2 := sel_sum v i x y (Pi.single (Fin.natAdd k 1) 1)
      have h3 := sel_sum v i x y (Pi.single (Fin.natAdd k 0) 1 + Pi.single (Fin.natAdd k 1) 1)
      rw [hx] at h1
      rw [hy] at h2
      have h4 : ∑ j, (Pi.single (Fin.natAdd k 0) 1 + Pi.single (Fin.natAdd k 1) 1 : Fin (k + 2) → ℝ) j • u j = x + y := by
        simp only [Pi.add_apply, add_smul, sum_add_distrib]; rw [hx, hy]
      rw [h4] at h3
      rw [← h1, ← h2, ← h3, co_eq, co_eq, co_eq]
      exact (LinearMap.congr_fun (D_add _ i _ _) _).symm
    map_update_smul' := by
      intro inst v i c x
      have e : inst = instDecidableEqFin k := Subsingleton.elim _ _
      subst e
      let u := Fin.append v ![x, x]
      have hx : ∑ j, (Pi.single (Fin.natAdd k 0) 1 : Fin (k + 2) → ℝ) j • u j = x := by simp [Pi.single_apply, ite_smul, u]
      have h1 := sel_sum v i x x (Pi.single (Fin.natAdd k 0) 1)
      have h3 := sel_sum v i x x (c • Pi.single (Fin.natAdd k 0) 1)
      rw [hx] at h1
      have h4 : ∑ j, (c • Pi.single (Fin.natAdd k 0) 1 : Fin (k + 2) → ℝ) j • u j = c • x := by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum]; rw [hx]
      rw [h4] at h3
      rw [← h1, ← h3, co_eq, co_eq]
      exact (LinearMap.congr_fun (D_smul _ i c _) _).symm
    map_eq_zero_of_eq' := by
      intro v p q h hpq
      let A : Fin k → Fin k → ℝ := fun i => if i = q then Pi.single p 1 else Pi.single i 1
      have h1 : (fun i => ∑ j, A i j • v j) = v := by
        funext i
        by_cases hi : i = q
        · subst hi; simp [A, Pi.single_apply, ite_smul, h]
        · simp [A, hi, Pi.single_apply, ite_smul]
      rw [← h1, co_eq, ← D_alt A hpq (by simp [A, hpq])]
      rfl }

/-- The coefficients of the function with given coefficients. -/
lemma unique_forms {F : Superfunction V} {w : Forms V} (h : HasCoefficients F w) : w = coAlt F := by
  funext k
  ext v
  show w k v = co F k v
  have h1 := h k k v gen gen_odd (pt v) rfl
  unfold co
  rw [h1]
  unfold taylor
  rw [map_sum, sum_eq_single_of_mem k (by simp)]
  · have h2 : ∀ i : Fin k → Fin k, (List.ofFn ((gen : Fin k → Grassmann k) ∘ i)).prod = ιMulti ℝ k (fun j => Pi.single (i j) 1) := fun i => rfl
    simp only [h2, map_smul, map_sum]
    have h3 : ∀ i : Fin k → Fin k, top k (ιMulti ℝ k (fun j => Pi.single (i j) (1 : ℝ))) = Matrix.det (Matrix.of fun j => (Pi.single (i j) 1 : Fin k → ℝ)) := by
      intro i; rw [top, liftAlternating_apply_ιMulti, Pi.single_eq_same]; rfl
    simp only [h3]
    have h4 : ∀ i : Fin k → Fin k, w k (v ∘ i) • Matrix.det (Matrix.of fun j => (Pi.single (i j) 1 : Fin k → ℝ)) =
        if Function.Bijective i then w k v else 0 := by
      intro i
      split_ifs with hi
      · let σ := Equiv.ofBijective i hi
        have e1 : w k (v ∘ i) = Equiv.Perm.sign σ • w k v := (w k).map_perm v σ
        have e2 : (Matrix.of fun j => (Pi.single (i j) 1 : Fin k → ℝ)) = (1 : Matrix (Fin k) (Fin k) ℝ).submatrix σ id := by
          ext a b
          have : σ a = i a := rfl
          simp [Matrix.one_apply, Pi.single_apply, this, eq_comm]
        rw [e1, e2, Matrix.det_permute, Matrix.det_one, mul_one]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      · have : ¬ Function.Injective (v ∘ i) := fun h => hi (Finite.injective_iff_bijective.1 h.of_comp)
        rw [(w k).map_eq_zero_of_not_injective _ this, zero_smul]
    simp only [h4]
    rw [← sum_filter, sum_const]
    have h5 : (univ.filter fun i : Fin k → Fin k => Function.Bijective i).card = k.factorial := by
      rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.ofBijective (fun σ : Equiv.Perm (Fin k) =>
        (⟨σ, σ.bijective⟩ : {i : Fin k → Fin k // Function.Bijective i})) ⟨fun a b h => Equiv.ext fun x => congrFun (congrArg Subtype.val h) x,
          fun i => ⟨Equiv.ofBijective i.1 i.2, rfl⟩⟩).symm, Fintype.card_perm, Fintype.card_fin]
    rw [h5, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  · intro j _ hj
    have h2 : ∀ i : Fin j → Fin k, (List.ofFn ((gen : Fin k → Grassmann k) ∘ i)).prod = ιMulti ℝ j (fun l => Pi.single (i l) 1) := fun i => rfl
    simp only [h2, map_smul, map_sum]
    convert smul_zero _
    refine sum_eq_zero fun i _ => ?_
    rw [top, liftAlternating_apply_ιMulti, Pi.single_eq_of_ne hj]
    exact smul_zero _

/-! ### Separation -/

/-- An alternating map on the coordinate space in terms of determinants. -/
lemma alt_det {n k : ℕ} (T : (Fin n → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ) (m : Fin k → Fin n → ℝ) :
    ∑ s : Fin k → Fin n, Matrix.det (Matrix.of fun l p => m l (s p)) * T (fun p => Pi.single (s p) 1) = k.factorial * T m := by
  have h1 : T m = ∑ s : Fin k → Fin n, (∏ l, m l (s l)) * T (fun p => Pi.single (s p) 1) := by
    have : m = fun l => ∑ j, m l j • (Pi.single j 1 : Fin n → ℝ) := by
      funext l; exact (pi_eq_sum_univ' (m l)).trans (by simp [Pi.single_apply, eq_comm, funext_iff])
    conv_lhs => rw [this]
    have h2 := T.toMultilinearMap.map_sum (fun l j => m l j • (Pi.single j 1 : Fin n → ℝ))
    refine h2.trans (sum_congr rfl fun s _ => ?_)
    exact T.toMultilinearMap.map_smul_univ (fun l => m l (s l)) (fun l => Pi.single (s l) 1)
  have h3 : ∀ s : Fin k → Fin n, Matrix.det (Matrix.of fun l p => m l (s p)) * T (fun p => Pi.single (s p) 1) =
      ∑ σ : Equiv.Perm (Fin k), (∏ p, m (σ p) (s p)) * T (fun p => Pi.single (s (σ.symm p)) 1) := by
    intro s
    rw [Matrix.det_apply, sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    have h4 : T (fun p => Pi.single (s (σ.symm p)) 1) = Equiv.Perm.sign σ • T (fun p => Pi.single (s p) 1) := by
      have := T.map_perm (fun p => Pi.single (s p) 1) σ.symm
      rw [Equiv.Perm.sign_symm] at this
      exact this
    rw [h4]
    simp only [Matrix.of_apply]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [h3]
  rw [sum_comm]
  have h5 : ∀ σ : Equiv.Perm (Fin k), ∑ s : Fin k → Fin n, (∏ p, m (σ p) (s p)) * T (fun p => Pi.single (s (σ.symm p)) 1) = T m := by
    intro σ
    rw [h1]
    refine (Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))) _).symm.trans (sum_congr rfl fun s _ => ?_)
    have e1 : ∀ p, (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))) s p = s (σ p) := fun p => rfl
    simp only [e1, Equiv.apply_symm_apply]
    rw [Equiv.prod_comp σ (fun l => m l (s l))]
  simp only [h5, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

lemma separate {n : ℕ} (a : Grassmann n) (h : ∀ (k : ℕ) (A : Fin k → Fin n → ℝ), D A a = 0) : a = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro l
  -- the functional l is a combination of the functionals D A
  let c : ℕ → (Grassmann n →ₗ[ℝ] ℝ) := fun k => ((k.factorial : ℝ)⁻¹) • ∑ s : Fin k → Fin n,
    l (ιMulti ℝ k fun p => Pi.single (s p) 1) • D (fun p => (Pi.single (s p) 1 : Fin n → ℝ))
  have hc : ∀ k (m : Fin k → Fin n → ℝ), c k (ιMulti ℝ k m) = l (ιMulti ℝ k m) := by
    intro k m
    have h1 := alt_det (l.compAlternatingMap (ιMulti ℝ k)) m
    simp only [c, LinearMap.smul_apply, LinearMap.sum_apply, D_same, smul_eq_mul, single_one_dotProduct]
    have h2 : ∑ s : Fin k → Fin n, l (ιMulti ℝ k fun p => Pi.single (s p) 1) * Matrix.det (Matrix.of fun l p => m l (s p))
        = k.factorial * l (ιMulti ℝ k m) := by
      refine Eq.trans (sum_congr rfl fun s _ => mul_comm _ _) h1
    rw [h2, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hc' : ∀ k j (m : Fin j → Fin n → ℝ), j ≠ k → c k (ιMulti ℝ j m) = 0 := by
    intro k j m hj
    simp only [c, LinearMap.smul_apply, LinearMap.sum_apply, D_ne hj, smul_zero, sum_const_zero]
  have hl : l = ∑ k ∈ range (n + 1), c k := by
    apply ExteriorAlgebra.lhom_ext
    intro j
    ext m
    show l (ιMulti ℝ j m) = (∑ k ∈ range (n + 1), c k) (ιMulti ℝ j m)
    rw [LinearMap.sum_apply]
    by_cases hj : j ∈ range (n + 1)
    · rw [sum_eq_single_of_mem j hj fun k _ hk => hc' k j m hk.symm, hc]
    · rw [sum_eq_zero fun k hk => hc' k j m (by rintro rfl; exact hj hk), ← hc]
      simp only [c, LinearMap.smul_apply, LinearMap.sum_apply]
      convert smul_zero _
      refine sum_eq_zero fun s _ => ?_
      have hs : ¬ Function.Injective s := fun h => by
        have := Fintype.card_le_of_injective s h
        simp at this hj; omega
      rw [ιMulti_eq_zero_of_not_inj fun h' => hs fun a b hab => h' (by simp only [hab]), map_zero, zero_smul]
  rw [hl, LinearMap.sum_apply]
  refine sum_eq_zero fun k _ => ?_
  simp only [c, LinearMap.smul_apply, LinearMap.sum_apply, h, smul_zero, sum_const_zero]

lemma eq_of_co {F G : Superfunction V} (h : ∀ k v, co F k v = co G k v) : F = G := by
  have h1 : ∀ (N : ℕ) (v : Fin N → V), F.toFun N (pt v) = G.toFun N (pt v) := by
    intro N v
    rw [← sub_eq_zero]
    apply separate
    intro k A
    rw [map_sub, ← co_eq, ← co_eq, h, sub_self]
  have h2 : F.toFun = G.toFun := by
    funext n x
    obtain ⟨N, v, a, ha, rfl⟩ := exists_rep x
    rw [val_subst, val_subst, h1]
  cases F; cases G; congr

lemma bij1 (F : Superfunction V) : ∃! w : Forms V, HasCoefficients F w := by
  have h1 : F = ofForms (coAlt F) := by
    apply eq_of_co
    intro k v
    have := congrArg (fun w : Forms V => w k v) (unique_forms (ofForms_has (coAlt F)))
    exact this
  refine ⟨coAlt F, ?_, fun w hw => unique_forms hw⟩
  have := ofForms_has (coAlt F)
  rwa [← h1] at this

lemma bij2 (w : Forms V) : ∃! F : Superfunction V, HasCoefficients F w := by
  refine ⟨ofForms w, ofForms_has w, fun F hF => eq_of_co fun k v => ?_⟩
  have e1 := unique_forms hF
  have e2 := unique_forms (ofForms_has w)
  exact congrArg (fun w : Forms V => w k v) (e1.symm.trans e2)

lemma cont [TopologicalSpace V] (F : Superfunction V) (w : Forms V) (h : HasCoefficients F w) :
    ContinuousInVectors F ↔ ∀ k, Continuous (w k) := by
  constructor
  · intro hc k
    have h1 := hc k k gen gen_odd (top k) (fun v => pt v) (fun v => rfl)
    rw [unique_forms h]
    exact h1
  · intro hc n N a ha l x hx
    have h1 : ∀ v, l (F.toFun n (x v)) = ∑ k ∈ range (N + 1), ((k.factorial : ℝ)⁻¹) * ∑ i : Fin k → Fin N, w k (v ∘ i) * l (List.ofFn (a ∘ i)).prod := by
      intro v
      rw [h n N v a ha (x v) (hx v)]
      unfold taylor
      simp only [map_sum, map_smul, smul_eq_mul]
    simp only [h1]
    refine continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
    exact ((hc k).comp (continuous_pi fun j => continuous_apply (i j))).mul continuous_const

end points

/-! ### Loops -/

section loops

lemma ld (f : Loops) : Differentiable ℝ f.1 := f.2.1.differentiable (by simp)
lemma lc (f : Loops) : Continuous f.1 := f.2.1.continuous
lemma ldc (f : Loops) : Continuous (deriv f.1) := f.2.1.continuous_deriv (by simp)

lemma ii (f g : Loops) : IntervalIntegrable (fun t => f.1 t * deriv g.1 t) MeasureTheory.volume 0 1 :=
  ((lc f).mul (ldc g)).intervalIntegrable _ _

noncomputable def B (f g : Loops) : ℝ := ∫ t in (0 : ℝ)..1, f.1 t * deriv g.1 t

lemma B_skew (f g : Loops) : B f g = -B g f := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1) (u := f.1) (v := g.1) (u' := deriv f.1) (v' := deriv g.1)
    (fun t _ => (ld f t).hasDerivAt) (fun t _ => (ld g t).hasDerivAt) ((ldc f).intervalIntegrable _ _) ((ldc g).intervalIntegrable _ _)
  have h1 : f.1 1 = f.1 0 := by have := f.2.2 0; rwa [zero_add] at this
  have h2 : g.1 1 = g.1 0 := by have := g.2.2 0; rwa [zero_add] at this
  rw [h1, h2, sub_self, zero_sub] at h
  unfold B
  rw [h]; congr 1
  exact intervalIntegral.integral_congr fun t _ => mul_comm _ _

lemma B_add (f f' g : Loops) : B (f + f') g = B f g + B f' g := by
  unfold B
  rw [← intervalIntegral.integral_add (ii f g) (ii f' g)]
  exact intervalIntegral.integral_congr fun t _ => add_mul _ _ _

lemma B_smul (c : ℝ) (f g : Loops) : B (c • f) g = c * B f g := by
  unfold B
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ => mul_assoc _ _ _

lemma B_add' (f g g' : Loops) : B f (g + g') = B f g + B f g' := by
  rw [B_skew, B_add, B_skew g f, B_skew g' f]; ring
lemma B_smul' (c : ℝ) (f g : Loops) : B f (c • g) = c * B f g := by
  rw [B_skew, B_smul, B_skew g f]; ring
lemma B_self (f : Loops) : B f f = 0 := by have := B_skew f f; linarith

noncomputable def Bw : Loops [⋀^Fin 2]→ₗ[ℝ] ℝ where
  toFun v := B (v 0) (v 1)
  map_update_add' := by
    intro inst v i x y
    have e : inst = instDecidableEqFin 2 := Subsingleton.elim _ _
    subst e
    fin_cases i
    · simp [B_add]
    · simp [B_add']
  map_update_smul' := by
    intro inst v i c x
    have e : inst = instDecidableEqFin 2 := Subsingleton.elim _ _
    subst e
    fin_cases i
    · simp [B_smul]
    · simp [B_smul']
  map_eq_zero_of_eq' := by
    intro v i j h hij
    have : v 0 = v 1 := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h
      · exact h.symm
      · exact absurd rfl hij
    show B (v 0) (v 1) = 0
    rw [this, B_self]

/-- The derivative of a loop. -/
noncomputable def dl (f : Loops) : Loops := ⟨deriv f.1, (contDiff_infty_iff_deriv.1 f.2.1).2, fun t => by
  have h : (fun s => f.1 (s + 1)) = f.1 := funext f.2.2
  have := deriv_comp_add_const f.1 1 t
  rw [h] at this; exact this.symm⟩

lemma const_of (f : Loops) (h : ∀ g, B g f = 0) : ∀ t, f.1 t = f.1 0 := by
  have h1 := h (dl f)
  have h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv f.1 t = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨c, hc, hc'⟩ := hne
    have : 0 < ∫ t in (0 : ℝ)..1, deriv f.1 t * deriv f.1 t :=
      intervalIntegral.integral_pos one_pos ((ldc f).mul (ldc f)).continuousOn (fun t _ => mul_self_nonneg _) ⟨c, hc, mul_self_pos.2 hc'⟩
    exact this.ne' h1
  have h3 : ∀ t, deriv f.1 t = 0 := by
    intro t
    have hp : Function.Periodic (deriv f.1) 1 := (dl f).2.2
    rw [← hp.sub_int_mul_eq ⌊t⌋]
    apply h2
    simp only [mul_one]
    exact ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
  exact fun t => is_const_of_deriv_eq_zero (ld f) h3 t 0

/-- The powers of the sine. -/
noncomputable def sn (n : ℕ) : Loops := ⟨fun t => Real.sin (2 * Real.pi * t) ^ n, by fun_prop, fun t => by
  show Real.sin (2 * Real.pi * (t + 1)) ^ n = _
  rw [mul_add, mul_one, Real.sin_add_two_pi]⟩

lemma sn_indep : LinearIndependent ℝ sn := by
  rw [linearIndependent_iff']
  intro s c h
  let p : Polynomial ℝ := ∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ i
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.Icc_infinite (show (-1 : ℝ) < 1 by norm_num)).mono fun y hy => ?_
    obtain ⟨t, ht⟩ : ∃ t, Real.sin (2 * Real.pi * t) = y := ⟨Real.arcsin y / (2 * Real.pi), by
      rw [mul_div_cancel₀ _ (by positivity), Real.sin_arcsin hy.1 hy.2]⟩
    have h1 := congrFun (congrArg Subtype.val h) t
    have h2 : (∑ i ∈ s, c i • sn i : Loops).1 t = ∑ i ∈ s, c i * y ^ i := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      exact sum_congr rfl fun i _ => by rw [← ht]; rfl
    rw [h2] at h1
    show Polynomial.eval y p = 0
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact h1
  intro i hi
  have := congrArg (fun q => Polynomial.coeff q i) hp
  simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hi] using this

lemma loops_infinite : ¬ Module.Finite ℝ Loops := by
  intro h
  exact not_finite_iff_infinite.2 (inferInstance : Infinite ℕ) sn_indep.finite

lemma not_finite_rank : ¬ ∃ (m : ℕ) (α β : Fin m → Loops →ₗ[ℝ] ℝ), ∀ f g : Loops, Bw ![f, g] = ∑ i, (α i f * β i g - α i g * β i f) := by
  rintro ⟨m, α, β, h⟩
  let ev : Loops →ₗ[ℝ] ℝ := { toFun := fun f => f.1 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let L : Loops →ₗ[ℝ] (Fin m → ℝ) × (Fin m → ℝ) × ℝ := (LinearMap.pi α).prod ((LinearMap.pi β).prod ev)
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h1 : ∀ i, α i f = 0 := fun i => congrFun (congrArg Prod.fst hf) i
    have h2 : ∀ i, β i f = 0 := fun i => congrFun (congrArg (fun z => z.2.1) hf) i
    have h3 : f.1 0 = 0 := congrArg (fun z => z.2.2) hf
    have h4 := const_of f (fun g => by
      have := h g f
      simp only [h1, h2, mul_zero, zero_mul, sub_self, sum_const_zero] at this
      exact this)
    exact Subtype.ext (funext fun t => (h4 t).trans h3)
  exact loops_infinite (Module.Finite.of_injective L hL)

end loops

end OMA.P_mo_510716

theorem OMA.solution : type_of% @OMA.S_mo_510716.main :=
  ⟨fun _ _ _ => ⟨OMA.P_mo_510716.bij1, OMA.P_mo_510716.bij2⟩, fun _ _ _ _ F w h => OMA.P_mo_510716.cont F w h,
    OMA.P_mo_510716.Bw, fun _ _ => rfl, OMA.P_mo_510716.not_finite_rank⟩
