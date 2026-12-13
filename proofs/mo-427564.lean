import OMAStatements.S_mo_427564
import Mathlib

open scoped BigOperators

namespace OMA.CubeProof

open OMA.S_mo_427564

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private def raiseCoord {n : ℕ} (i : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  ⟨if j.val < i.val then j.val else j.val + 1, by split_ifs <;> omega⟩

private def lowerCoord {n : ℕ} (i j : Fin (n + 1)) (h : j ≠ i) : Fin n :=
  ⟨if j.val < i.val then j.val else j.val - 1, by
    have hn : j.val ≠ i.val := fun e => h (Fin.ext e)
    split_ifs <;> omega⟩

private theorem raise_ne {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    raiseCoord i j ≠ i := by
  intro h
  have he := congrArg Fin.val h
  simp only [raiseCoord, Fin.val_mk] at he
  split_ifs at he <;> omega

private theorem lower_raise {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    lowerCoord i (raiseCoord i j) (raise_ne i j) = j := by
  apply Fin.ext
  simp only [raiseCoord, lowerCoord, Fin.val_mk]
  split_ifs <;> omega

private theorem raise_lower {n : ℕ} (i j : Fin (n + 1)) (h : j ≠ i) :
    raiseCoord i (lowerCoord i j h) = j := by
  have hn : j.val ≠ i.val := fun e => h (Fin.ext e)
  apply Fin.ext
  simp only [raiseCoord, lowerCoord, Fin.val_mk]
  split_ifs <;> omega

private theorem lower_inj {n : ℕ} {i j k : Fin (n + 1)} {hj : j ≠ i} {hk : k ≠ i}
    (h : lowerCoord i j hj = lowerCoord i k hk) : j = k := by
  rw [← raise_lower i j hj, ← raise_lower i k hk, h]

private theorem insert_same {n : ℕ} (i : Fin (n + 1)) (b : unitInterval)
    (t : Fin n → unitInterval) : insertCoord i b t i = b := by
  simp [insertCoord]

private theorem insert_other {n : ℕ} (i j : Fin (n + 1)) (h : j ≠ i)
    (b : unitInterval) (t : Fin n → unitInterval) :
    insertCoord i b t j = t (lowerCoord i j h) := by
  by_cases hlt : j.val < i.val <;> simp [insertCoord, lowerCoord, h, hlt]

private theorem insert_raise {n : ℕ} (i : Fin (n + 1)) (j : Fin n)
    (b : unitInterval) (t : Fin n → unitInterval) :
    insertCoord i b t (raiseCoord i j) = t j := by
  rw [insert_other _ _ (raise_ne i j), lower_raise]

private theorem insert_swap {n : ℕ} (i k : Fin (n + 2)) (h : k ≠ i)
    (a b : unitInterval) (t : Fin n → unitInterval) :
    insertCoord i a (insertCoord (lowerCoord i k h) b t) =
      insertCoord k b (insertCoord (lowerCoord k i (Ne.symm h)) a t) := by
  funext x
  by_cases hi : x = i
  · subst x
    rw [insert_same, insert_other k i (Ne.symm h), insert_same]
  by_cases hk : x = k
  · subst x
    rw [insert_same, insert_other i k h, insert_same]
  have h₁ : lowerCoord i x hi ≠ lowerCoord i k h := fun e => hk (lower_inj e)
  have h₂ : lowerCoord k x hk ≠ lowerCoord k i (Ne.symm h) := fun e => hi (lower_inj e)
  rw [insert_other i x hi, insert_other k x hk, insert_other _ _ h₁, insert_other _ _ h₂]
  congr 1
  apply Fin.ext
  have hi' : x.val ≠ i.val := fun e => hi (Fin.ext e)
  have hk' : x.val ≠ k.val := fun e => hk (Fin.ext e)
  have h' : k.val ≠ i.val := fun e => h (Fin.ext e)
  simp only [lowerCoord, Fin.val_mk]
  split_ifs <;> omega

private noncomputable def gen {n : ℕ} (σ : SingularCube X n) : CubicalChain X n :=
  Finsupp.single σ 1

private noncomputable def delta {n : ℕ} (i : Fin (n + 1)) (σ : SingularCube X (n + 1)) :
    CubicalChain X n := gen (faceCube i 0 σ) - gen (faceCube i 1 σ)

private theorem boundary_gen {n : ℕ} (σ : SingularCube X (n + 1)) :
    cubicalBoundary (gen σ) = ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • delta i σ := by
  classical
  change (Finsupp.single σ (1 : ℤ)).sum (fun τ k =>
    k • ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • delta i τ) = _
  rw [Finsupp.sum_single_index] <;> simp

private theorem hom_ext {α M : Type*} [AddCommGroup M] {f g : (α →₀ ℤ) →+ M}
    (h : ∀ a, f (Finsupp.single a 1) = g (Finsupp.single a 1)) : f = g := by
  apply Finsupp.addHom_ext
  intro a k
  change f (Finsupp.single a k) = g (Finsupp.single a k)
  have e : Finsupp.single a k = k • Finsupp.single a (1 : ℤ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e, map_zsmul, map_zsmul, h]

private theorem on_generators {α M : Type*} [AddCommGroup M]
    (f g : (α →₀ ℤ) →+ M)
    (h : ∀ a, f (Finsupp.single a 1) = g (Finsupp.single a 1)) (c : α →₀ ℤ) :
    f c = g c := DFunLike.congr_fun (hom_ext h) c

private theorem face_swap {n : ℕ} (σ : SingularCube X (n + 2))
    (i k : Fin (n + 2)) (h : k ≠ i) (a b : unitInterval) :
    faceCube (lowerCoord i k h) b (faceCube i a σ) =
      faceCube (lowerCoord k i (Ne.symm h)) a (faceCube k b σ) := by
  apply Subtype.ext
  funext t
  exact congrArg σ.val (insert_swap i k h a b t)

private theorem sign_swap {n : ℕ} (i k : Fin (n + 1)) (h : k ≠ i) :
    (-1 : ℤ) ^ i.val * (-1 : ℤ) ^ (lowerCoord i k h).val =
      -((-1 : ℤ) ^ k.val * (-1 : ℤ) ^ (lowerCoord k i (Ne.symm h)).val) := by
  rw [← pow_add, ← pow_add]
  have hn : k.val ≠ i.val := fun e => h (Fin.ext e)
  by_cases hk : k.val < i.val
  · have hi : ¬ i.val < k.val := by omega
    simp only [lowerCoord, Fin.val_mk, if_pos hk, if_neg hi]
    rw [show i.val + k.val = k.val + (i.val - 1) + 1 by omega, pow_succ]
    ring
  · have hi : i.val < k.val := by omega
    simp only [lowerCoord, Fin.val_mk, if_neg hk, if_pos hi]
    rw [show k.val + i.val = i.val + (k.val - 1) + 1 by omega, pow_succ]
    ring

private def swapPair {n : ℕ} (p : Fin (n + 2) × Fin (n + 1)) :
    Fin (n + 2) × Fin (n + 1) :=
  (raiseCoord p.1 p.2, lowerCoord (raiseCoord p.1 p.2) p.1 (raise_ne p.1 p.2).symm)

private theorem swap_involutive (n : ℕ) : Function.Involutive (@swapPair n) := by
  rintro ⟨i, j⟩
  let k := raiseCoord i j
  let l := lowerCoord k i (raise_ne i j).symm
  have hi : raiseCoord k l = i := raise_lower _ _ _
  apply Prod.ext
  · exact hi
  · change lowerCoord (raiseCoord k l) k (raise_ne k l).symm = j
    have e : raiseCoord i (lowerCoord (raiseCoord k l) k (raise_ne k l).symm) = k := by
      conv_lhs => arg 1; rw [← hi]
      exact raise_lower _ _ _
    have h₁ : ∀ (a : Fin (n + 1)), raiseCoord i a = k → a = j := by
      intro a ha
      have hh : lowerCoord i (raiseCoord i a) (raise_ne i a) = lowerCoord i k (raise_ne i j) :=
        by congr
      simpa only [k, lower_raise] using hh
    exact h₁ _ e

private noncomputable def doubleTerm {n : ℕ} (σ : SingularCube X (n + 2))
    (p : Fin (n + 2) × Fin (n + 1)) : CubicalChain X n :=
  ((-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.2.val) •
    (delta p.2 (faceCube p.1 0 σ) - delta p.2 (faceCube p.1 1 σ))

private theorem double_swap {n : ℕ} (σ : SingularCube X (n + 2))
    (p : Fin (n + 2) × Fin (n + 1)) :
    doubleTerm σ p = -doubleTerm σ (swapPair p) := by
  rcases p with ⟨i, j⟩
  let k := raiseCoord i j
  have hk : k ≠ i := raise_ne i j
  have hj : lowerCoord i k hk = j := lower_raise i j
  change ((-1 : ℤ) ^ i.val * (-1 : ℤ) ^ j.val) •
      (delta j (faceCube i 0 σ) - delta j (faceCube i 1 σ)) =
    -(((-1 : ℤ) ^ k.val * (-1 : ℤ) ^ (lowerCoord k i hk.symm).val) •
      (delta (lowerCoord k i hk.symm) (faceCube k 0 σ) -
        delta (lowerCoord k i hk.symm) (faceCube k 1 σ)))
  rw [← hj, sign_swap i k hk, neg_smul]
  congr 1
  congr 1
  simp only [delta, face_swap σ i k hk]
  abel

private theorem boundary_squared (n : ℕ) (c : CubicalChain X (n + 2)) :
    cubicalBoundary (cubicalBoundary c) = 0 := by
  refine on_generators (cubicalBoundary.comp cubicalBoundary) 0 (fun σ => ?_) c
  change cubicalBoundary (cubicalBoundary (gen σ)) = 0
  have hd : cubicalBoundary (cubicalBoundary (gen σ)) =
      ∑ p : Fin (n + 2) × Fin (n + 1), doubleTerm σ p := by
    simp only [boundary_gen, map_sum, map_zsmul, delta, map_sub]
    simp only [← Finset.sum_sub_distrib, Finset.smul_sum, ← smul_sub, smul_smul,
      Fintype.sum_prod_type, doubleTerm, delta]
  rw [hd]
  let e := Function.Involutive.toPerm _ (swap_involutive n)
  have he := Equiv.sum_comp e (doubleTerm σ)
  change (∑ p, doubleTerm σ (swapPair p)) = ∑ p, doubleTerm σ p at he
  simp_rw [← neg_eq_iff_eq_neg.mpr (double_swap σ _), Finset.sum_neg_distrib] at he
  ext τ
  have hτ := congrArg (fun a : CubicalChain X n => a τ) he
  simp only [Finsupp.neg_apply] at hτ
  simp only [Finsupp.zero_apply]
  omega

private theorem raise_eq_succAbove {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    raiseCoord i j = i.succAbove j := by
  by_cases h : j.val < i.val
  · rw [Fin.succAbove_of_castSucc_lt i j h]
    exact Fin.ext (if_pos h)
  · rw [Fin.succAbove_of_le_castSucc i j (Nat.le_of_not_gt h)]
    exact Fin.ext (if_neg h)

private theorem face_same_of_deg {n : ℕ} (σ : SingularCube X (n + 1))
    (i : Fin (n + 1)) (hi : ∀ t s : Fin (n + 1) → unitInterval,
      (∀ j ≠ i, t j = s j) → σ.val t = σ.val s) :
    faceCube i 0 σ = faceCube i 1 σ := by
  apply Subtype.ext
  funext t
  apply hi
  intro j hj
  rw [insert_other i j hj, insert_other i j hj]

private theorem face_deg {n : ℕ} (σ : SingularCube X (n + 1))
    (i k : Fin (n + 1)) (hk : k ≠ i) (b : unitInterval)
    (hi : ∀ t s : Fin (n + 1) → unitInterval,
      (∀ j ≠ i, t j = s j) → σ.val t = σ.val s) :
    IsDegenerate (faceCube k b σ) := by
  refine ⟨lowerCoord k i hk.symm, fun t s h => hi _ _ ?_⟩
  intro j hj
  by_cases e : j = k
  · subst j
    rw [insert_same, insert_same]
  rw [insert_other k j e, insert_other k j e]
  exact h _ (fun he => hj (lower_inj he))

private theorem deg_gen_mem {n : ℕ} {σ : SingularCube X n} (h : IsDegenerate σ) :
    gen σ ∈ DegenerateSubgroup X n :=
  AddSubgroup.subset_closure ⟨σ, h, rfl⟩

private theorem boundary_degenerate (n : ℕ) (c : CubicalChain X (n + 1))
    (hc : c ∈ DegenerateSubgroup X (n + 1)) : cubicalBoundary c ∈ DegenerateSubgroup X n := by
  change c ∈ (DegenerateSubgroup X n).comap cubicalBoundary
  refine ((AddSubgroup.closure_le _).mpr ?_) hc
  rintro _ ⟨σ, ⟨i, hi⟩, rfl⟩
  change cubicalBoundary (gen σ) ∈ DegenerateSubgroup X n
  rw [boundary_gen, Fin.sum_univ_succAbove _ i]
  simp only [delta, face_same_of_deg σ i hi, sub_self, smul_zero, zero_add]
  apply AddSubgroup.sum_mem
  intro j _
  rw [← raise_eq_succAbove]
  apply AddSubgroup.zsmul_mem
  exact AddSubgroup.sub_mem _ (deg_gen_mem (face_deg σ i _ (raise_ne i j) 0 hi))
    (deg_gen_mem (face_deg σ i _ (raise_ne i j) 1 hi))

private instance pointSubsingleton (n : ℕ) : Subsingleton (SingularCube PUnit n) :=
  ⟨fun _σ _τ => Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩

private def pointCube (n : ℕ) : SingularCube PUnit n :=
  ⟨fun _ => PUnit.unit, continuous_const⟩

private theorem point_boundary (n : ℕ) (c : CubicalChain PUnit (n + 1)) :
    cubicalBoundary c = 0 := by
  refine on_generators cubicalBoundary 0 (fun σ => ?_) c
  change cubicalBoundary (gen σ) = 0
  rw [boundary_gen]
  apply Finset.sum_eq_zero
  intro i _
  simp [delta, show faceCube i 0 σ = faceCube i 1 σ from Subsingleton.elim _ _]

private theorem point_deg (n : ℕ) : DegenerateSubgroup PUnit (n + 1) = ⊤ := by
  apply eq_top_iff.mpr
  intro c _
  let σ := pointCube (n + 1)
  have hc : c = c σ • gen σ := by
    ext τ
    have e : τ = σ := Subsingleton.elim _ _
    subst τ
    simp [gen]
  rw [hc]
  exact AddSubgroup.zsmul_mem _ (deg_gen_mem (σ := σ) ⟨0, fun _ _ _ => Subsingleton.elim _ _⟩) _

private theorem zero_deg : DegenerateSubgroup PUnit 0 = ⊥ := by
  apply le_antisymm ((AddSubgroup.closure_le _).mpr ?_) bot_le
  rintro _ ⟨σ, ⟨i, _⟩, _⟩
  exact Fin.elim0 i

private def mapped {n : ℕ} (f : ContinuousMap X Y) (σ : SingularCube X n) :
    SingularCube Y n :=
  ⟨f ∘ σ.val, f.continuous.comp σ.property⟩

private def prismed {n : ℕ} (H : ContinuousMap (unitInterval × X) Y) (σ : SingularCube X n) :
    SingularCube Y (n + 1) :=
  ⟨fun t => H (t 0, σ.val (t ∘ Fin.succ)),
    H.continuous.comp
      ((continuous_apply 0).prodMk (σ.property.comp (continuous_pi fun j => continuous_apply j.succ)))⟩

private def extended {n : ℕ} (σ : SingularCube X n) : SingularCube X (n + 1) :=
  ⟨fun t => σ.val (t ∘ Fin.castSucc),
    σ.property.comp (continuous_pi fun j => continuous_apply j.castSucc)⟩

private def endpoint (H : ContinuousMap (unitInterval × X) Y) (b : unitInterval) :
    ContinuousMap X Y :=
  ⟨fun x => H (b, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩

private theorem map_gen {n : ℕ} (f : ContinuousMap X Y) (σ : SingularCube X n) :
    cubicalMap f (gen σ) = gen (mapped f σ) := by
  change (Finsupp.single σ (1 : ℤ)).sum (fun τ k => Finsupp.single (mapped f τ) k) = _
  rw [Finsupp.sum_single_index] <;> simp [gen]

private theorem prism_gen {n : ℕ} (H : ContinuousMap (unitInterval × X) Y) (σ : SingularCube X n) :
    cubicalPrism H (gen σ) = gen (prismed H σ) := by
  change (Finsupp.single σ (1 : ℤ)).sum (fun τ k => Finsupp.single (prismed H τ) k) = _
  rw [Finsupp.sum_single_index] <;> simp [gen]

private theorem last_gen {n : ℕ} (σ : SingularCube X n) :
    sLast (gen σ) = gen (extended σ) := by
  change (Finsupp.single σ (1 : ℤ)).sum (fun τ k => Finsupp.single (extended τ) k) = _
  rw [Finsupp.sum_single_index] <;> simp [gen]

private theorem insert_zero_succ {n : ℕ} (b : unitInterval) (t : Fin n → unitInterval)
    (j : Fin n) : insertCoord 0 b t j.succ = t j := by
  have h := insert_raise (0 : Fin (n + 1)) j b t
  rwa [raise_eq_succAbove, Fin.succAbove_zero] at h

private theorem insert_last_cast {n : ℕ} (b : unitInterval) (t : Fin n → unitInterval)
    (j : Fin n) : insertCoord (Fin.last n) b t j.castSucc = t j := by
  have h := insert_raise (Fin.last n) j b t
  rwa [raise_eq_succAbove, Fin.succAbove_last] at h

private theorem insert_succ_succ {n : ℕ} (i : Fin (n + 1)) (b : unitInterval)
    (t : Fin (n + 1) → unitInterval) (j : Fin (n + 1)) :
    insertCoord i.succ b t j.succ = insertCoord i b (t ∘ Fin.succ) j := by
  by_cases h : j = i
  · subst j
    rw [insert_same, insert_same]
  have hs : j.succ ≠ i.succ := fun e => h (Fin.succ_injective _ e)
  rw [insert_other _ _ hs, insert_other _ _ h]
  change t (lowerCoord i.succ j.succ hs) = t (lowerCoord i j h).succ
  congr 1
  apply Fin.ext
  have hn : j.val ≠ i.val := fun e => h (Fin.ext e)
  simp only [lowerCoord, Fin.val_mk, Fin.val_succ]
  split_ifs <;> omega

private theorem insert_cast_cast {n : ℕ} (i : Fin (n + 1)) (b : unitInterval)
    (t : Fin (n + 1) → unitInterval) (j : Fin (n + 1)) :
    insertCoord i.castSucc b t j.castSucc = insertCoord i b (t ∘ Fin.castSucc) j := by
  by_cases h : j = i
  · subst j
    rw [insert_same, insert_same]
  have hs : j.castSucc ≠ i.castSucc := fun e => h (Fin.castSucc_injective _ e)
  rw [insert_other _ _ hs, insert_other _ _ h]
  change t (lowerCoord i.castSucc j.castSucc hs) = t (lowerCoord i j h).castSucc
  congr 1

private theorem face_mapped {n : ℕ} (f : ContinuousMap X Y) (σ : SingularCube X (n + 1))
    (i : Fin (n + 1)) (b : unitInterval) :
    faceCube i b (mapped f σ) = mapped f (faceCube i b σ) := rfl

private theorem face_prism_zero {n : ℕ} (H : ContinuousMap (unitInterval × X) Y)
    (σ : SingularCube X n) (b : unitInterval) :
    faceCube 0 b (prismed H σ) = mapped (endpoint H b) σ := by
  apply Subtype.ext
  funext t
  change H (insertCoord 0 b t 0, σ.val (insertCoord 0 b t ∘ Fin.succ)) = H (b, σ.val t)
  rw [insert_same, show insertCoord 0 b t ∘ Fin.succ = t from funext (insert_zero_succ b t)]

private theorem face_prism_succ {n : ℕ} (H : ContinuousMap (unitInterval × X) Y)
    (σ : SingularCube X (n + 1)) (i : Fin (n + 1)) (b : unitInterval) :
    faceCube i.succ b (prismed H σ) = prismed H (faceCube i b σ) := by
  apply Subtype.ext
  funext t
  change H (insertCoord i.succ b t 0, σ.val (insertCoord i.succ b t ∘ Fin.succ)) =
    H (t 0, σ.val (insertCoord i b (t ∘ Fin.succ)))
  have hz : raiseCoord i.succ 0 = 0 := by
    apply Fin.ext
    simp [raiseCoord]
  rw [← hz, insert_raise]
  rw [show insertCoord i.succ b t ∘ Fin.succ = insertCoord i b (t ∘ Fin.succ) from
    funext (insert_succ_succ i b t)]

private theorem face_extended_last {n : ℕ} (σ : SingularCube X n) (b : unitInterval) :
    faceCube (Fin.last n) b (extended σ) = σ := by
  apply Subtype.ext
  funext t
  change σ.val (insertCoord (Fin.last n) b t ∘ Fin.castSucc) = σ.val t
  rw [show insertCoord (Fin.last n) b t ∘ Fin.castSucc = t from funext (insert_last_cast b t)]

private theorem face_extended_cast {n : ℕ} (σ : SingularCube X (n + 1)) (i : Fin (n + 1))
    (b : unitInterval) :
    faceCube i.castSucc b (extended σ) = extended (faceCube i b σ) := by
  apply Subtype.ext
  funext t
  exact congrArg σ.val (funext (insert_cast_cast i b t))

private theorem map_boundary (f : ContinuousMap X Y) (n : ℕ) (c : CubicalChain X (n + 1)) :
    cubicalBoundary (cubicalMap f c) = cubicalMap f (cubicalBoundary c) := by
  refine on_generators (cubicalBoundary.comp (cubicalMap f)) ((cubicalMap f).comp cubicalBoundary)
    (fun σ => ?_) c
  change cubicalBoundary (cubicalMap f (gen σ)) = cubicalMap f (cubicalBoundary (gen σ))
  simp only [map_gen, boundary_gen, map_sum, map_zsmul, delta, map_sub, face_mapped]

private theorem prism_zero (H : ContinuousMap (unitInterval × X) Y) (c : CubicalChain X 0) :
    cubicalBoundary (cubicalPrism H c) = cubicalMap (endpoint H 0) c - cubicalMap (endpoint H 1) c := by
  refine on_generators (cubicalBoundary.comp (cubicalPrism H))
    (cubicalMap (endpoint H 0) - cubicalMap (endpoint H 1)) (fun σ => ?_) c
  change cubicalBoundary (cubicalPrism H (gen σ)) =
    cubicalMap (endpoint H 0) (gen σ) - cubicalMap (endpoint H 1) (gen σ)
  rw [prism_gen, boundary_gen, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, delta, face_prism_zero, map_gen]

private theorem prism_boundary (H : ContinuousMap (unitInterval × X) Y) (n : ℕ)
    (c : CubicalChain X (n + 1)) :
    cubicalBoundary (cubicalPrism H c) + cubicalPrism H (cubicalBoundary c) =
      cubicalMap (endpoint H 0) c - cubicalMap (endpoint H 1) c := by
  refine on_generators ((cubicalBoundary.comp (cubicalPrism H)) + (cubicalPrism H).comp cubicalBoundary)
    (cubicalMap (endpoint H 0) - cubicalMap (endpoint H 1)) (fun σ => ?_) c
  change cubicalBoundary (cubicalPrism H (gen σ)) + cubicalPrism H (cubicalBoundary (gen σ)) =
    cubicalMap (endpoint H 0) (gen σ) - cubicalMap (endpoint H 1) (gen σ)
  rw [prism_gen, boundary_gen, Fin.sum_univ_succ, boundary_gen]
  simp only [map_sum, map_zsmul, delta, face_prism_zero, face_prism_succ, map_sub,
    prism_gen, map_gen, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ,
    mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib]
  rw [add_assoc, neg_add_cancel, add_zero]

private theorem map_inj (A : Set X) (n : ℕ) :
    Function.Injective (cubicalMap (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap A X) (n := n)) := by
  let f : ContinuousMap A X := ⟨Subtype.val, continuous_subtype_val⟩
  change Function.Injective (Finsupp.mapDomain (mapped (n := n) f) : CubicalChain A n → CubicalChain X n)
  apply Finsupp.mapDomain_injective
  intro σ τ h
  apply Subtype.ext
  funext t
  apply Subtype.ext
  exact congrFun (congrArg Subtype.val h) t

private theorem last_zero (c : CubicalChain X 0) : cubicalBoundary (sLast c) = 0 := by
  refine on_generators (cubicalBoundary.comp sLast) 0 (fun σ => ?_) c
  change cubicalBoundary (sLast (gen σ)) = 0
  rw [last_gen, boundary_gen, Fin.sum_univ_castSucc]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, delta, face_extended_last,
    sub_self, smul_zero]

private theorem last_boundary (n : ℕ) (c : CubicalChain X (n + 1)) :
    cubicalBoundary (sLast c) = sLast (cubicalBoundary c) := by
  refine on_generators (cubicalBoundary.comp sLast) (sLast.comp cubicalBoundary) (fun σ => ?_) c
  change cubicalBoundary (sLast (gen σ)) = sLast (cubicalBoundary (gen σ))
  rw [last_gen, boundary_gen, Fin.sum_univ_castSucc, boundary_gen]
  simp only [delta, face_extended_last, face_extended_cast, sub_self, smul_zero,
    add_zero, Fin.val_castSucc, map_sum, map_zsmul, map_sub, last_gen]

private theorem last_inj (n : ℕ) : Function.Injective (sLast (X := X) (n := n)) := by
  change Function.Injective (Finsupp.mapDomain (@extended X _ n) : CubicalChain X n → CubicalChain X (n + 1))
  apply Finsupp.mapDomain_injective
  intro σ τ h
  simpa only [face_extended_last] using congrArg (faceCube (Fin.last n) 0) h

end OMA.CubeProof

open OMA.CubeProof in
theorem OMA.solution : type_of% @OMA.S_mo_427564.main := by
  refine ⟨fun X _ n c => boundary_squared n c,
    fun n => ⟨point_boundary n, ⟨Finsupp.uniqueAddEquiv (pointCube n)⟩⟩,
    ⟨fun X _ n c => boundary_degenerate n c, point_deg, zero_deg⟩,
    ⟨fun X Y _ _ f n c => map_boundary f n c, ?_, fun X _ A n => map_inj A n⟩,
    ⟨fun X _ c => last_zero c, fun X _ n c => last_boundary n c, fun X _ n => last_inj n⟩⟩
  intro X Y _ _ H
  exact ⟨prism_zero H, prism_boundary H⟩
