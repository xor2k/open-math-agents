import OMAStatements.S_mo_444137
import Mathlib

namespace OMA_Helpers
open Polynomial

lemma nil_coeffs {k : Type} [Field k] (n c : k[X][X]) (N : ℕ)
    (h : n ^ N = (C (X : k[X]) ^ 2 * X ^ 2) * c) :
    n.coeff 0 = 0 ∧ ∀ j, (n.coeff j).coeff 0 = 0 := by
  constructor
  · have h1 := congrArg (Polynomial.evalRingHom (0 : k[X])) h
    simp only [map_pow, map_mul, coe_evalRingHom, eval_X, eval_C] at h1
    have h2 : (eval 0 n) ^ N = 0 := by rw [h1]; ring
    have h3 := eq_zero_of_pow_eq_zero h2
    rwa [← coeff_zero_eq_eval_zero] at h3
  · have h1 := congrArg (Polynomial.mapRingHom (Polynomial.evalRingHom (0 : k))) h
    simp only [map_pow, map_mul, coe_mapRingHom, map_X, map_C, coe_evalRingHom, eval_X, map_zero] at h1
    have h2 : (n.map (evalRingHom (0 : k))) ^ N = 0 := by rw [h1]; ring
    have h3 := eq_zero_of_pow_eq_zero h2
    intro j
    have h4 := congrArg (fun p => coeff p j) h3
    simpa [coeff_map, coeff_zero_eq_eval_zero] using h4

end OMA_Helpers

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_444137.main := by
  intro k _
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ y hy
    have hr : IsReduced (R ⧸ nilradical R) :=
      (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
    have h0 : y = 0 := eq_zero_of_pow_eq_zero hy
    exact ⟨h0, 0, by simp, by simp [h0]⟩
  · let J : Ideal k[X] := Ideal.span {X ^ 3}
    let t : k[X] ⧸ J := Ideal.Quotient.mk J X
    have ht : t ^ 3 = 0 := by
      change Ideal.Quotient.mk J (X ^ 3) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    refine ⟨k[X] ⧸ J, inferInstance, inferInstance, Ideal.span {t ^ 2}, ?_,
      Ideal.Quotient.mk _ t, ?_, ?_⟩
    · rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]
      linear_combination t * ht
    · rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    · rintro ⟨x, hx, hxt⟩
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hxt)
      have hx' : x = t + t ^ 2 * c := by linear_combination hc
      have h2 : t ^ 2 = 0 := by
        rw [hx'] at hx
        linear_combination hx - (2 * c + t * c ^ 2) * ht
      have h3 : (X : k[X]) ^ 2 ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 h2
      have h4 := X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 h3) 2 (by norm_num)
      simp at h4
  · let J : Ideal k[X][X] := Ideal.span {C (X : k[X]) ^ 2 * X ^ 2}
    let u : k[X][X] ⧸ J := Ideal.Quotient.mk J (C X)
    let v : k[X][X] ⧸ J := Ideal.Quotient.mk J X
    refine ⟨k[X][X] ⧸ J, inferInstance, inferInstance,
      Ideal.Quotient.mk _ u, Ideal.Quotient.mk _ v, ?_, ?_⟩
    · rw [← map_mul]
      refine Ideal.Quotient.eq_zero_iff_mem.2 (mem_nilradical.2 ⟨2, ?_⟩)
      change Ideal.Quotient.mk J ((C (X : k[X]) * X) ^ 2) = 0
      rw [mul_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    · rintro ⟨x, y, hxy, hx, hy⟩
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨N, hN⟩ := mem_nilradical.1 (Ideal.Quotient.eq.1 hx)
      obtain ⟨M, hM⟩ := mem_nilradical.1 (Ideal.Quotient.eq.1 hy)
      have hN' : (p - C X) ^ N ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 hN
      have hM' : (q - X) ^ M ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 hM
      have hpq : p * q ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_mul]; exact hxy)
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hN'
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 hM'
      obtain ⟨e, he⟩ := Ideal.mem_span_singleton.1 hpq
      obtain ⟨p0, -⟩ := OMA_Helpers.nil_coeffs _ _ _ hc
      obtain ⟨q0, q1⟩ := OMA_Helpers.nil_coeffs _ _ _ hd
      have q1 := q1 1
      have p0' : p.coeff 0 = X := by simpa [sub_eq_zero] using p0
      have q0' : q.coeff 0 = 0 := by simpa using q0
      have q1' : (q.coeff 1).coeff 0 = 1 := by
        rw [coeff_sub, coeff_X_one, coeff_sub, coeff_one_zero, sub_eq_zero] at q1
        exact q1
      have h1 : (p * q).coeff 1 = 0 := by
        have hd : (X : k[X][X]) ^ 2 ∣ p * q := ⟨C X ^ 2 * e, by rw [he]; ring⟩
        exact X_pow_dvd_iff.1 hd 1 (by norm_num)
      rw [mul_coeff_one, p0', q0', mul_zero, add_zero] at h1
      have h2 := congrArg (fun r => coeff r 1) h1
      simp only [coeff_X_mul, coeff_zero] at h2
      exact one_ne_zero (q1'.symm.trans h2)
