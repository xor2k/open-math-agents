import OMAStatements.S_mo_423396
import Mathlib.Data.Fin.Tuple.Sort

open Matrix Equiv

namespace Binet
variable {k n m ℓ : ℕ}

def indexMap (p : (Fin ℓ ↪o Fin n) × Perm (Fin ℓ)) : Fin ℓ → Fin n :=
  p.1 ∘ p.2

lemma sorted (K : Fin ℓ ↪o Fin n) (σ : Perm (Fin ℓ)) :
    (K ∘ σ) ∘ Tuple.sort (K ∘ σ) = K := by
  rw [Tuple.comp_perm_comp_sort_eq_comp_sort,
    Tuple.sort_eq_refl_iff_monotone.mpr K.monotone]
  rfl

lemma indexMap_injective : Function.Injective (indexMap (ℓ := ℓ) (n := n)) := by
  rintro ⟨K, σ⟩ ⟨L, τ⟩ h
  change K ∘ σ = L ∘ τ at h
  have he : K = L := by
    have e := sorted K σ
    rw [h, sorted L τ] at e
    exact DFunLike.coe_injective e.symm
  subst L
  have hp : σ = τ := Equiv.ext fun i => K.injective (congrFun h i)
  rw [hp]

lemma in_range {f : Fin ℓ → Fin n} (hf : Function.Injective f) :
    f ∈ Set.range indexMap := by
  have h := (Tuple.monotone_sort f).strictMono_of_injective
    (hf.comp (Tuple.sort f).injective)
  refine ⟨(OrderEmbedding.ofStrictMono _ h, (Tuple.sort f).symm), ?_⟩
  funext i
  change f (Tuple.sort f ((Tuple.sort f).symm i)) = f i
  rw [Equiv.apply_symm_apply]

variable (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (I : Fin ℓ ↪o Fin k) (J : Fin ℓ ↪o Fin m)

lemma expand_rows :
    ((A * B).submatrix I J).det =
      ∑ f : Fin ℓ → Fin n, (∏ i, A (I i) (f i)) * (B.submatrix f J).det := by
  let D : MultilinearMap ℝ (fun _ : Fin ℓ => Fin ℓ → ℝ) ℝ :=
    detRowAlternating.toMultilinearMap
  let v (b : Fin n) : Fin ℓ → ℝ := fun j => B b (J j)
  have he : (A * B).submatrix I J = of (fun i => ∑ b, A (I i) b • v b) := by
    ext i j
    simp [mul_apply, Finset.sum_apply, v]
  rw [he]
  change D (fun i => ∑ b, A (I i) b • v b) = _
  rw [D.map_sum (α := fun _ => Fin n) (fun i b => A (I i) b • v b)]
  refine Finset.sum_congr rfl fun f _ => ?_
  exact D.map_smul_univ (fun i => A (I i) (f i)) (fun i => v (f i))

lemma formula :
    ((A * B).submatrix I J).det =
      ∑ K : Fin ℓ ↪o Fin n, (A.submatrix I K).det * (B.submatrix K J).det := by
  let g (f : Fin ℓ → Fin n) := (∏ i, A (I i) (f i)) * (B.submatrix f J).det
  have hz : ∀ f ∉ Set.range indexMap, g f = 0 := by
    intro f hf
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp (mt in_range hf)
    have hd : (B.submatrix f J).det = 0 := by
      apply det_zero_of_row_eq hne
      funext a
      simp only [submatrix_apply, hij]
    exact mul_eq_zero_of_right _ hd
  rw [expand_rows, ← Fintype.sum_of_injective indexMap indexMap_injective
    (fun p => g (indexMap p)) g hz (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [← det_transpose (A.submatrix I K), det_apply', Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change (∏ i, A (I i) (K (σ i))) * ((B.submatrix K J).submatrix σ id).det =
    (_ * ∏ i, A (I i) (K (σ i))) * (B.submatrix K J).det
  rw [det_permute, ← mul_assoc, mul_comm (∏ i, A (I i) (K (σ i)))]

end Binet

theorem OMA.solution : type_of% @OMA.S_mo_423396.main := by
  refine ⟨fun A B I J => Binet.formula A B I J, ?_⟩
  intro k n m A B hA hB ℓ I J
  rw [Binet.formula]
  exact Finset.sum_nonneg fun K _ => mul_nonneg (hA ℓ I K) (hB ℓ K J)
