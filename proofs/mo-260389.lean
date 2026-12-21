import OMAStatements.S_mo_260389
import Mathlib

open scoped ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_260389.main := by
  open OMA.S_mo_260389 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c⟩
    simp only [Set.mem_range, cover, Prod.ext_iff]
    constructor
    · rintro ⟨⟨u, v⟩, h1, h2, h3⟩
      rw [← h1, ← h2, ← h3]; ring
    · intro h
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_eq_mul_self a
      obtain ⟨v, hv⟩ := IsAlgClosed.exists_eq_mul_self b
      have : (u * v) ^ 2 = c ^ 2 := by rw [← h, hu, hv]; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h' | h'
      · exact ⟨(u, v), by simp [hu, hv, h', sq]⟩
      · exact ⟨(u, -v), by simp [hu, hv, sq]; linear_combination -h'⟩
  · rintro ⟨u, v⟩ ⟨u', v'⟩
    simp only [cover, Prod.ext_iff, Prod.neg_mk]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with e1 | e1 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with e2 | e2
      · left; exact ⟨e1, e2⟩
      · rw [e1, e2] at h3
        have : u' * v' = 0 := by linear_combination -h3/2
        rcases mul_eq_zero.mp this with h | h <;> simp [e1, e2, h]
      · rw [e1, e2] at h3
        have : u' * v' = 0 := by linear_combination -h3/2
        rcases mul_eq_zero.mp this with h | h <;> simp [e1, e2, h]
      · right; exact ⟨e1, e2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1, h2] <;> refine ⟨?_, ?_, ?_⟩ <;> ring
  · rintro ⟨u, v⟩ hp ⟨a, b, c⟩ ⟨h1, h2⟩
    simp only [disc, conormal] at *
    have e1 : (4 * a * b - c ^ 2) * u = 0 := by linear_combination 2 * b * h1 - c * h2
    have e2 : (4 * a * b - c ^ 2) * v = 0 := by linear_combination 2 * a * h2 - c * h1
    by_contra hne
    apply hp
    simp only [Prod.mk_eq_zero]
    exact ⟨(mul_eq_zero.mp e1).resolve_left hne, (mul_eq_zero.mp e2).resolve_left hne⟩
  · simp [disc, dc]
  · refine ⟨fun p => p.1 - conj p.2, fun z => (z / 2, -conj z / 2),
      fun x => (((1 - x.1 : ℂ) * (x.2.1 + conj x.2.2) + (x.2.1 - conj x.2.2)) / 2,
        conj (((1 - x.1 : ℂ) * (x.2.1 + conj x.2.2) - (x.2.1 - conj x.2.2)) / 2)),
      fun x => Complex.exp ((Real.pi * x.1 : ℝ) * Complex.I) * x.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · fun_prop
    · fun_prop
    · fun_prop
    · fun_prop
    · intro z
      refine ⟨?_, ?_, ?_⟩
      · simp only [inside, Complex.mul_re, Complex.div_re, Complex.div_im, Complex.neg_re,
          Complex.neg_im, Complex.conj_re, Complex.conj_im]
        norm_num
        nlinarith [sq_nonneg z.re, sq_nonneg z.im]
      · simp [map_ofNat]; ring
      · simp only [map_neg, Prod.neg_mk, Prod.mk.injEq]; constructor <;> ring
    · intro p
      refine ⟨?_, ?_, ?_⟩
      · simp; ring
      · simp
      · simp only [Prod.ext_iff]; simp [map_ofNat]; try constructor <;> ring
    · intro t ht p hp
      obtain ⟨u, v⟩ := p
      simp only [inside, size, Set.mem_Icc] at *
      simp only [Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.div_re, Complex.div_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        Complex.normSq_apply, Prod.fst_neg, Prod.snd_neg, Complex.neg_re, Complex.neg_im,
        Prod.neg_mk, Prod.mk.injEq] at *
      norm_num at *
      have hA := add_nonneg (sq_nonneg (u.re + v.re)) (sq_nonneg (u.im - v.im))
      refine ⟨?_, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · nlinarith [mul_nonneg (mul_nonneg ht.1 (by linarith : (0:ℝ) ≤ 2 - t)) hA]
      all_goals try ring
      · nlinarith
      · nlinarith [mul_nonneg (sq_nonneg (1 - t)) hA]
    · intro z
      refine ⟨?_, ?_, ?_⟩
      · simp
      · simp [Complex.exp_pi_mul_I]
      · intro t
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
