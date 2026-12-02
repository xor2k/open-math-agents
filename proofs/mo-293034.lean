import OMAStatements.S_mo_293034
import Mathlib

open Polynomial

namespace H293034
theorem X1 (a b c : ℂ) (n u v : ℕ) (hn : 0 < n) :
      (X^n + C a).resultant (X^(n*u+1) + C b * X^(n*v) + C c) =
        (b * (-a)^v + c)^n + (-1)^n * a * ((-a)^u)^n := by
  set f : ℂ[X] := X^n + C a
  set g : ℂ[X] := X^(n*u+1) + C b * X^(n*v) + C c
  have hfd : f.natDegree = n := by simp [f]
  have hfm : f.Monic := monic_X_pow_add_C a hn.ne'
  have hs : f.Splits := IsAlgClosed.splits f
  have hcard : Multiset.card f.roots = n := by rw [← hs.natDegree_eq_card_roots, hfd]
  have h1 := resultant_eq_prod_eval f g g.natDegree le_rfl hs
  rw [hfm.leadingCoeff, one_pow, one_mul] at h1
  rw [Polynomial.resultant, hfd] at *
  rw [h1]
  have hev : ∀ α ∈ f.roots, g.eval α = (-a)^u * α + (b * (-a)^v + c) := by
    intro α hα
    rw [mem_roots hfm.ne_zero, IsRoot, eval_add, eval_pow, eval_X, eval_C] at hα
    have : α^n = -a := by linear_combination hα
    simp only [g, eval_add, eval_mul, eval_pow, eval_X, eval_C, pow_succ, pow_mul, this]
    ring
  rw [Multiset.map_congr rfl hev]
  set d := (-a)^u
  set e := b * (-a)^v + c
  by_cases hd : d = 0
  · simp [hd, hcard, zero_pow hn.ne']
  · have hE := hs.eval_eq_prod_roots_of_monic hfm (-e/d)
    have hc : ∀ α ∈ f.roots, d * α + e = d * (-1) * ((-e/d) - α) := by
      intro α _; field_simp; ring
    rw [Multiset.map_congr rfl hc, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      hcard, ← hE]
    simp only [f, eval_add, eval_pow, eval_X, eval_C]
    rw [mul_pow, div_pow]
    field_simp
    rw [neg_pow e, mul_add, ← mul_assoc, ← mul_pow]; norm_num; ring
end H293034

theorem OMA.solution : type_of% @OMA.S_mo_293034.main := by
  intro a b c n u v hn
  exact H293034.X1 a b c n u v hn
