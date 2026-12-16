import OMAStatements.S_mo_451006
open Finset
namespace OMA.S_mo_451006

lemma alt_sort {n : ℕ} (x : Fin n → ℂ) (e : Fin n → ℕ) :
    alternant x e = ((Equiv.Perm.sign (Tuple.sort e) : ℤ) : ℂ) * alternant x (ordered e) := by
  have h := Matrix.det_permute' (Tuple.sort e) (Matrix.of fun i j => x i ^ e j)
  unfold alternant ordered
  rw [show (Matrix.of fun i j => x i ^ (e ∘ Tuple.sort e) j) = (Matrix.of fun i j => x i ^ e j).submatrix id (Tuple.sort e) by ext; simp, h]
  rw [← mul_assoc]
  have : ((Equiv.Perm.sign (Tuple.sort e) : ℤ) : ℂ) * ((Equiv.Perm.sign (Tuple.sort e) : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  rw [this, one_mul]

lemma expand {n : ℕ} (x : Fin n → ℂ) (t : ℕ → ℂ) (d : Fin n → ℕ) :
    factorialDet x t d = ∑ s ∈ Fintype.piFinset (fun j => (range (d j)).powerset),
      ((-1) ^ (∑ j, (s j).card) * ∏ j, ∏ k ∈ s j, t k) * alternant x (remainingExp d s) := by
  have hentry : ∀ i j, ∏ k ∈ range (d j), (x i - t k) = ∑ S ∈ (range (d j)).powerset, ((-1)^S.card * ∏ k ∈ S, t k) * x i ^ (range (d j) \ S).card := by
    intro i j
    rw [show (∏ k ∈ range (d j), (x i - t k)) = ∏ k ∈ range (d j), (-t k + x i) by
      refine prod_congr rfl fun _ _ => ?_; ring, Finset.prod_add]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_const, prod_neg]
  unfold factorialDet alternant
  simp only [Matrix.det_apply, Matrix.of_apply, hentry]
  simp only [prod_univ_sum, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  refine sum_congr rfl fun σ _ => ?_
  simp only [remainingExp]
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum]
  ring

lemma expand2 {n : ℕ} (x : Fin n → ℂ) (t : ℕ → ℂ) (d : Fin n → ℕ) :
    factorialDet x t d = ∑ s ∈ terms d, ((coefficient d s : ℤ) : ℂ) * (weight s).character t *
            alternant x (ordered (remainingExp d s)) := by
  rw [expand, terms, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  split_ifs with hinj
  · rw [alt_sort x (remainingExp d s)]
    simp [coefficient, Representation.character, weight]
    ring
  · unfold Function.Injective at hinj
    push_neg at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    have : alternant x (remainingExp d s) = 0 := by
      unfold alternant
      exact Matrix.det_zero_of_column_eq hne (by intro i; simp [hab])
    rw [this, mul_zero]

lemma vdm {n : ℕ} (x : Fin n → ℂ) (t : ℕ → ℂ) :
    factorialDet x t Fin.val = (Matrix.vandermonde x).det := by
  unfold factorialDet
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x (fun j => ∏ k ∈ range j.val, (Polynomial.X - Polynomial.C (t k)))]
  · congr 1; ext i j; simp [Polynomial.eval_prod]
  · intro j; rw [Polynomial.natDegree_prod_of_monic]; simp; intro k _; exact Polynomial.monic_X_sub_C _
  · intro j; exact Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _

end OMA.S_mo_451006

open Finset OMA.S_mo_451006 in
theorem OMA.solution : type_of% @OMA.S_mo_451006.main := by
  intro n lam _ d
  refine ⟨fun s hs => ?_, fun x t => ?_⟩
  · have hinj : Function.Injective (remainingExp d s) := (mem_filter.1 hs).2
    exact (Tuple.monotone_sort _).strictMono_of_injective (hinj.comp (Tuple.sort _).injective)
  · have h1 := vdm x t
    have h2 := expand2 x t d
    refine ⟨h1, h2, fun hx => ?_⟩
    have hne : factorialDet x t Fin.val ≠ 0 := by
      rw [h1]; exact Matrix.det_vandermonde_ne_zero_iff.2 hx
    refine ⟨hne, ?_⟩
    rw [h2, h1, div_eq_mul_inv, Finset.sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [weylChar, div_eq_mul_inv, mul_assoc]
