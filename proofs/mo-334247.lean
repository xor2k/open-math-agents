import OMAStatements.S_mo_334247
import Mathlib

open OMA.S_mo_334247 MvPolynomial

namespace OMA.Aux334247

variable {k : Type} [Field k]

lemma lead_mono (c : k) (hc : c ≠ 0) (s : Fin 2 →₀ ℕ) (A : MvPolynomial (Fin 2) k)
    (hA : A = monomial s c) (d : ℤ) (hd : wdeg s = d) (B : MvPolynomial (Fin 2) k)
    (hB : ∀ t ∈ (B - A).support, wdeg t < d) : IsLead B A d := by
  classical
  subst hA
  refine ⟨?_, ?_, hB⟩
  · simpa [monomial_eq_zero] using hc
  · intro t ht
    rw [support_monomial, if_neg hc] at ht
    simp at ht; subst ht; exact hd

lemma X0 : (X 0 : MvPolynomial (Fin 2) k) = monomial (Finsupp.single 0 1) 1 := by
  simp [X]
lemma X1 : (X 1 : MvPolynomial (Fin 2) k) = monomial (Finsupp.single 1 1) 1 := by
  simp [X]

end OMA.Aux334247

open OMA.Aux334247 in
theorem OMA.solution : type_of% @OMA.S_mo_334247.main := by
  intro k _ _
  classical
  constructor
  · refine ⟨X 0, X 1 - X 0, X 0, -X 0, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_, by ring⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      simp
    · intro h
      have h2 := congrArg Prod.snd h
      have h3 := congrArg (fun P => coeff (Finsupp.single 0 1) P) h2
      simp [coeff_X, coeff_sub, Finsupp.single_apply] at h3
    · apply lead_mono 1 one_ne_zero (Finsupp.single 0 1) _ (X0) 1 (by simp [wdeg])
      simp
    · apply lead_mono (-1) (by simp) (Finsupp.single 0 1) _ (by rw [X0, ← map_neg]) 1 (by simp [wdeg])
      intro t ht
      have : (X 1 - X 0 - -X 0 : MvPolynomial (Fin 2) k) = monomial (Finsupp.single 1 1) 1 := by
        rw [← X1]; ring
      rw [this, support_monomial, if_neg one_ne_zero] at ht
      simp at ht; subst ht; simp [wdeg]
    · exact ⟨Finsupp.single 0 1, 1, one_ne_zero, X0⟩
    · exact ⟨Finsupp.single 0 1, -1, by simp, by rw [X0, ← map_neg]⟩
  · refine ⟨X 0 + 1, X 1, X 0, X 1, 1, -1, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      simp
    · intro h
      have h2 := congrArg Prod.fst h
      have h3 := congrArg (fun P => coeff 0 P) h2
      simp [coeff_X, coeff_one] at h3
    · apply lead_mono 1 one_ne_zero (Finsupp.single 0 1) _ (X0) 1 (by simp [wdeg])
      intro t ht
      have : (X 0 + 1 - X 0 : MvPolynomial (Fin 2) k) = 1 := by ring
      rw [this] at ht
      have : (1 : MvPolynomial (Fin 2) k) = monomial 0 1 := rfl
      rw [this, support_monomial, if_neg one_ne_zero] at ht
      simp at ht; subst ht; simp [wdeg]
    · apply lead_mono 1 one_ne_zero (Finsupp.single 1 1) _ (X1) (-1) (by simp [wdeg])
      simp
    · exact ⟨Finsupp.single 0 1, 1, one_ne_zero, X0⟩
    · exact ⟨Finsupp.single 1 1, 1, one_ne_zero, X1⟩
