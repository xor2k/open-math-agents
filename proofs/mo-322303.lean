import OMAStatements.S_mo_322303
import Mathlib

namespace OMA_Helpers
open Matrix OMA.S_mo_322303

lemma Jsq (m : ℕ) : Jc m * Jc m = -1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst h
      fin_cases a <;> fin_cases b <;> simp [Jc, Fin.sum_univ_two, Matrix.one_apply]
    · simp [Jc, h, Matrix.one_apply]
  · intro x _ hx
    simp [Jc, Ne.symm hx]
  · simp

lemma lie_mem (m : ℕ) (k : Idx m → ℤ) (X : Idx m → ℂ) : lie m k X ∈ Def m := by
  change lie m k X * Jc m + Jc m * lie m k X = 0
  unfold lie
  generalize vecMulVec X (fun i => (k i : ℂ)) = V
  have h : (Jc m * V - V * Jc m) * Jc m + Jc m * (Jc m * V - V * Jc m) = 0 := by
    rw [sub_mul, mul_sub, mul_assoc V (Jc m) (Jc m), ← mul_assoc (Jc m) (Jc m) V, Jsq,
      mul_assoc (Jc m) V (Jc m), mul_neg, neg_mul, mul_one, one_mul]
    abel
  rw [smul_mul_assoc, mul_smul_comm, ← smul_add, h, smul_zero]

def lieL (m : ℕ) (k : Idx m → ℤ) : (Idx m → ℂ) →ₗ[ℂ] Def m where
  toFun X := ⟨lie m k X, lie_mem m k X⟩
  map_add' X Y := by
    apply Subtype.ext
    simp only [lie, Submodule.coe_add, Matrix.add_vecMulVec, mul_add, add_mul, ← smul_add]
    congr 1
    abel
  map_smul' c X := by
    apply Subtype.ext
    simp only [lie, Submodule.coe_smul, Matrix.smul_vecMulVec, mul_smul_comm, smul_mul_assoc,
      ← smul_sub, RingHom.id_apply]
    rw [smul_comm]

noncomputable def L (m : ℕ) : ((Idx m → ℤ) →₀ (Idx m → ℂ)) →ₗ[ℂ] ((Idx m → ℤ) →₀ Def m) :=
  Finsupp.lsum ℂ (fun k => (Finsupp.lsingle k).comp (lieL m k))

lemma L_apply (m : ℕ) (X : (Idx m → ℤ) →₀ (Idx m → ℂ)) (k : Idx m → ℤ) :
    L m X k = lieL m k (X k) := by
  classical
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single a b =>
    by_cases h : a = k
    · subst h; simp [L]
    · simp [L, Finsupp.single_apply, h]

/-- frequency supported at the first coordinate -/
def fr (m : ℕ) (n : ℤ) : Idx (m + 2) → ℤ := fun p => if p = (0, 0) then n else 0

lemma lie_entry (m : ℕ) (n : ℤ) (X : Idx (m + 2) → ℂ) :
    lie (m + 2) (fr m n) X (0, 0) (1, 0) = 0 := by
  have h1 : (Jc (m + 2) * vecMulVec X (fun i => (fr m n i : ℂ))) (0, 0) (1, 0) = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro x _
    simp [vecMulVec_apply, fr]
  have h2 : (vecMulVec X (fun i => (fr m n i : ℂ)) * Jc (m + 2)) (0, 0) (1, 0) = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    rintro ⟨i, a⟩ _
    by_cases h : i = 1
    · subst h; simp [vecMulVec_apply, fr]
    · simp [Jc, h]
  simp only [lie, Matrix.smul_apply, Matrix.sub_apply, h1, h2, sub_zero, smul_zero]

def A0 (m : ℕ) : Matrix (Idx (m + 2)) (Idx (m + 2)) ℂ := fun p q =>
  if p.1 = 0 ∧ q.1 = 1 then (if p.2 = q.2 then (if p.2 = 0 then 1 else -1) else 0) else 0

lemma A0_mem (m : ℕ) : A0 m ∈ Def (m + 2) := by
  change A0 m * Jc (m + 2) + Jc (m + 2) * A0 m = 0
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.sum_eq_single j, Finset.sum_eq_single i]
  · by_cases h : i = 0 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := h
      fin_cases a <;> fin_cases b <;> simp [Jc, A0, Fin.sum_univ_two]
    · simp [A0, h]
  · intro x _ hx
    simp [Jc, Ne.symm hx]
  · simp
  · intro x _ hx
    simp [Jc, hx]
  · simp

def ev (m : ℕ) (n : ℤ) : ((Idx (m + 2) → ℤ) →₀ Def (m + 2)) →ₗ[ℂ] ℂ where
  toFun F := (F (fr m n) : Matrix (Idx (m + 2)) (Idx (m + 2)) ℂ) (0, 0) (1, 0)
  map_add' F G := by simp
  map_smul' c F := by simp

lemma ev_apply (m : ℕ) (n : ℤ) (F : (Idx (m + 2) → ℤ) →₀ Def (m + 2)) :
    ev m n F = (F (fr m n) : Matrix (Idx (m + 2)) (Idx (m + 2)) ℂ) (0, 0) (1, 0) := rfl

lemma fr_inj (m : ℕ) : Function.Injective (fr m) := by
  intro a b h
  simpa [fr] using congrFun h (0, 0)

end OMA_Helpers

open OMA_Helpers OMA.S_mo_322303 in
theorem OMA.solution : type_of% @OMA.S_mo_322303.main := by
  classical
  intro m hm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  refine ⟨L (m + 2), fun X k => by rw [L_apply]; rfl, ?_⟩
  rintro ⟨s, hs⟩
  obtain ⟨k, ⟨n, rfl⟩, hn⟩ := (Set.infinite_range_of_injective (fr_inj m)).exists_notMem_finset
    (s.biUnion Finsupp.support)
  have hle : Submodule.span ℂ (s : Set ((Idx (m + 2) → ℤ) →₀ Def (m + 2))) ⊔
      LinearMap.range (L (m + 2)) ≤ LinearMap.ker (ev m n) := by
    refine sup_le (Submodule.span_le.2 ?_) ?_
    · intro F hF
      have h0 : F (fr m n) = 0 := by
        by_contra h
        exact hn (Finset.mem_biUnion.2 ⟨F, hF, Finsupp.mem_support_iff.2 h⟩)
      rw [SetLike.mem_coe, LinearMap.mem_ker, ev_apply, h0]
      rfl
    · rintro _ ⟨X, rfl⟩
      rw [LinearMap.mem_ker, ev_apply, L_apply]
      exact lie_entry m n _
  rw [hs] at hle
  have h1 := hle (Submodule.mem_top (x := Finsupp.single (fr m n) ⟨A0 m, A0_mem m⟩))
  rw [LinearMap.mem_ker, ev_apply, Finsupp.single_eq_same] at h1
  simp [A0] at h1
