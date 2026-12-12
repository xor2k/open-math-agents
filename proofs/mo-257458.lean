import OMAStatements.S_mo_257458
import Mathlib.Algebra.MonoidAlgebra.Support

open LaurentPolynomial OMA.S_mo_257458
open scoped Pointwise

namespace TruncProof

variable {i j : ℤ} {a b c : ℤ[T;T⁻¹]}

lemma cut (i j : ℤ) (p : ℤ[T;T⁻¹]) (n : ℤ) :
    (degTrunc i j p).coeff n = if i ≤ n ∧ n ≤ j then p.coeff n else 0 := by
  simp only [degTrunc, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp [Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs <;> simp_all

lemma tc (m n : ℤ) : (T m : ℤ[T;T⁻¹]).coeff n = if m = n then 1 else 0 := by
  simp only [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma factors {n : ℤ} (h : (a * b).coeff n ≠ 0) :
    ∃ x y : ℤ, a.coeff x ≠ 0 ∧ b.coeff y ≠ 0 ∧ x + y = n := by
  obtain ⟨x, hx, y, hy, e⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset a b (Finsupp.mem_support_iff.mpr h))
  exact ⟨x, y, Finsupp.mem_support_iff.mp hx, Finsupp.mem_support_iff.mp hy, e⟩

lemma keep (h : InRange i j a) : degTrunc i j a = a := by
  apply LaurentPolynomial.ext
  intro n
  rw [cut]
  by_cases hn : a.coeff n = 0
  · simp [hn]
  · exact if_pos (h n hn)

lemma tr {m : ℤ} (h : i ≤ m ∧ m ≤ j) : InRange i j (T m) := by
  intro n hn
  by_cases e : m = n
  · exact e ▸ h
  · simp [e] at hn

lemma dropT {m : ℤ} (h : ¬ (i ≤ m ∧ m ≤ j)) :
    degTrunc i j (T m) = 0 := by
  apply LaurentPolynomial.ext
  intro n
  rw [cut, tc]
  by_cases e : m = n
  · subst n
    simp [h]
  · simp [e]

lemma absorb (he : (i = 0 ∧ 0 ≤ j) ∨ (i ≤ 0 ∧ j = 0))
    (ha : InRange i j a) (hb : InRange i j b) (hc : InRange i j c) :
    degTrunc i j (degTrunc i j (a * b) * c) = degTrunc i j (a * b * c) := by
  apply LaurentPolynomial.ext
  intro n
  rw [cut, cut]
  split
  · rename_i hn
    by_contra h
    have d : ((degTrunc i j (a * b) - a * b) * c).coeff n ≠ 0 := by
      rw [sub_mul]
      change (degTrunc i j (a * b) * c).coeff n - (a * b * c).coeff n ≠ 0
      exact sub_ne_zero.mpr h
    obtain ⟨x, y, hx, hy, e⟩ := factors d
    change (degTrunc i j (a * b)).coeff x - (a * b).coeff x ≠ 0 at hx
    rw [cut] at hx
    split at hx
    · exact hx (sub_self _)
    · have hxy := hc y hy
      obtain ⟨u, v, hu, hv, f⟩ := factors (a := a) (b := b) (n := x) (by simpa using hx)
      have := ha u hu
      have := hb v hv
      omega
  · rfl

end TruncProof

open TruncProof

theorem OMA.solution : type_of% @OMA.S_mo_257458.main := by
  intro i j hij
  constructor
  · rintro ⟨ass, u, hu, unit⟩
    have h := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff i)
      (unit (T i) (tr ⟨le_rfl, hij⟩))
    change (degTrunc i j (u * T i)).coeff i = (T i : ℤ[T;T⁻¹]).coeff i at h
    rw [cut, if_pos ⟨le_rfl, hij⟩, tc, if_pos rfl] at h
    obtain ⟨x, y, hx, hy, e⟩ := factors (ne_zero_of_eq_one h)
    have hzero := hu x hx
    have hyi := tr (i := i) (j := i) ⟨le_rfl, le_rfl⟩ y hy
    by_cases hi : i = 0
    · exact Or.inl ⟨hi, by omega⟩
    by_cases hj : j = 0
    · exact Or.inr ⟨by omega, hj⟩
    have tj : InRange i j (T j) := tr ⟨hij, le_rfl⟩
    have bad := ass (T (-1)) (T 1) (T j) (tr (by omega)) (tr (by omega)) tj
    unfold truncMul at bad
    rw [← T_add, ← T_add, keep (tr (by omega)), dropT (by omega),
      ← T_add, show (-1 : ℤ) + 1 + j = j by omega, keep tj, mul_zero] at bad
    have z := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff j) bad
    change (T j : ℤ[T;T⁻¹]).coeff j = (degTrunc i j 0).coeff j at z
    rw [tc, cut] at z
    simp at z
  · intro he
    constructor
    · intro a b c ha hb hc
      unfold truncMul
      rw [absorb he ha hb hc, mul_comm a (degTrunc i j (b * c)), absorb he hb hc ha,
        mul_assoc, mul_comm a]
    · have h1 : InRange i j 1 := by
        rw [← T_zero]
        exact tr (by omega)
      refine ⟨1, h1, ?_⟩
      intro a ha
      rw [truncMul, one_mul, keep ha]
