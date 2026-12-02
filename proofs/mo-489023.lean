import OMAStatements.S_mo_489023
import Mathlib

open Polynomial

namespace OMA.S_mo_489023.Aux

lemma rm_neg (p : ℂ[X]) (a : ℂ) : (p.comp (-X)).rootMultiplicity a = p.rootMultiplicity (-a) := by
  have h : (-X : ℂ[X]) = C (-1) * X + C 0 := by simp
  rw [h, rootMultiplicity_comp_C_mul_X_add_C _ _ _ _ (by simp)]
  simp

lemma comp_ne (p : ℂ[X]) (hp : p ≠ 0) : p.comp (-X) ≠ 0 := by
  intro h
  have : (p.comp (-X)).comp (-X) = p := by simp [comp_assoc]
  rw [h] at this; simp at this; exact hp this.symm

lemma assoc_of_rm (P Q : ℂ[X]) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : ∀ a, P.rootMultiplicity a = Q.rootMultiplicity a) : ∃ u : ℂ, u ≠ 0 ∧ P = C u * Q := by
  have hr : P.roots = Q.roots := by
    ext a; rw [count_roots, count_roots, h]
  refine ⟨P.leadingCoeff / Q.leadingCoeff, ?_, ?_⟩
  · simp [hP, hQ]
  · have e1 := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) IsAlgClosed.card_roots_eq_natDegree
    have e2 := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := Q) IsAlgClosed.card_roots_eq_natDegree
    rw [hr] at e1
    have hl : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hQ
    generalize (Multiset.map (fun a => X - C a) Q.roots).prod = R at e1 e2
    calc P = C P.leadingCoeff * R := e1.symm
      _ = C (P.leadingCoeff / Q.leadingCoeff) * (C Q.leadingCoeff * R) := by
        rw [← mul_assoc, ← C_mul]; congr 2; field_simp
      _ = _ := by rw [e2]

theorem mainAux :
    ∀ p q : ℂ[X], p ≠ 0 → q ≠ 0 →
      ((∀ a : ℂ, (p.rootMultiplicity a : ℤ) - q.rootMultiplicity a =
          (p.rootMultiplicity (-a) : ℤ) - q.rootMultiplicity (-a)) ↔
        (p.comp (-X) * q = p * q.comp (-X) ∨ p.comp (-X) * q = -(p * q.comp (-X)))) := by
  intro p q hp hq
  have hP : p.comp (-X) * q ≠ 0 := mul_ne_zero (comp_ne p hp) hq
  have hQ : p * q.comp (-X) ≠ 0 := mul_ne_zero hp (comp_ne q hq)
  have mP : ∀ a, (p.comp (-X) * q).rootMultiplicity a = p.rootMultiplicity (-a) + q.rootMultiplicity a := by
    intro a; rw [rootMultiplicity_mul hP, rm_neg]
  have mQ : ∀ a, (p * q.comp (-X)).rootMultiplicity a = p.rootMultiplicity a + q.rootMultiplicity (-a) := by
    intro a; rw [rootMultiplicity_mul hQ, rm_neg]
  constructor
  · intro h
    obtain ⟨u, hu, e⟩ := assoc_of_rm _ _ hP hQ (fun a => by
      rw [mP, mQ]; have := h a; omega)
    have hPQ : (p.comp (-X) * q).comp (-X) = p * q.comp (-X) := by
      simp [mul_comp, comp_assoc]
    have hQP : (p * q.comp (-X)).comp (-X) = p.comp (-X) * q := by
      simp [mul_comp, comp_assoc]
    have e2 : p * q.comp (-X) = C u * (p.comp (-X) * q) := by
      have := congrArg (fun r => r.comp (-X)) e
      rw [hPQ, mul_comp, C_comp, hQP] at this
      exact this
    clear mP mQ hPQ hQP hQ h
    generalize p.comp (-X) * q = P at e e2 hP ⊢
    generalize p * q.comp (-X) = Q at e e2 ⊢
    have e3 : (C (u * u) - 1) * P = 0 := by
      rw [sub_mul, C_mul, mul_assoc, one_mul, ← e2, ← e, sub_self]
    rcases mul_eq_zero.1 e3 with h0 | h0
    · have : u * u = 1 := by
        have := congrArg (fun r => r.coeff 0) h0
        simpa [sub_eq_zero] using this
      rcases mul_self_eq_one_iff.1 this with h1 | h1
      · left; rw [e, h1]; simp
      · right; rw [e, h1]; simp
    · exact absurd h0 hP
  · intro h a
    have : ∀ a, (p.comp (-X) * q).rootMultiplicity a = (p * q.comp (-X)).rootMultiplicity a := by
      intro a
      rcases h with h | h
      · rw [h]
      · rw [h, show -(p * q.comp (-X)) = C (-1) * (p * q.comp (-X)) by simp, rootMultiplicity_mul]
        · simp
        · simpa using hQ
    have := this a
    rw [mP, mQ] at this
    omega
end OMA.S_mo_489023.Aux

theorem OMA.solution : type_of% @OMA.S_mo_489023.main := OMA.S_mo_489023.Aux.mainAux
