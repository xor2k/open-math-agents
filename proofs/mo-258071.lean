import OMAStatements.S_mo_258071
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_258071.main := by
  intro k
  constructor
  · intro h
    have h1 := h (fun x => x.1 ^ k) (fun z x => by simp [mul_pow]) (1, 0)
    by_contra hk
    rw [Nat.not_even_iff_odd] at hk
    simp only [Prod.fst_neg, hk.neg_pow, one_pow] at h1
    norm_num at h1
  · intro hk P hP x
    have h1 := hP (-1) x
    rwa [neg_one_smul, hk.neg_one_pow, one_mul] at h1
