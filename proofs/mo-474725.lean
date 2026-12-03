import OMAStatements.S_mo_474725
import Mathlib

namespace OMA.P_mo_474725

open OMA.S_mo_474725 Finset

/-! Certificates are given by linear conditions, so they add up. -/

lemma sum_range_ext (A : ℕ → ℕ) (T T' : ℕ) (hT : T ≤ T') (h0 : ∀ t, T ≤ t → A t = 0) :
    ∑ t ∈ range T', A t = ∑ t ∈ range T, A t := by
  symm
  refine Finset.sum_subset (Finset.range_subset_range.2 hT) ?_
  intro t _ ht
  exact h0 t (by simpa using ht)

lemma cert_add {o1 i1 w1 o2 i2 w2 : ℕ → ℕ} (h1 : Certificate o1 i1 w1)
    (h2 : Certificate o2 i2 w2) : Certificate (o1 + o2) (i1 + i2) (w1 + w2) := by
  obtain ⟨R1, T1, A1, s1, r1, c1, k1, l1⟩ := h1
  obtain ⟨R2, T2, A2, s2, r2, c2, k2, l2⟩ := h2
  refine ⟨R1 + R2, T1 + T2, fun r t => A1 r t + A2 r t, ?_, ?_, ?_, ?_, ?_⟩
  · intro r t h
    show A1 r t + A2 r t = 0
    rw [s1 r t (by omega), s2 r t (by omega)]
  · intro r
    rw [Finset.sum_add_distrib, sum_range_ext (A1 r) T1 _ (by omega) (fun t ht => s1 r t (Or.inr ht)),
      sum_range_ext (A2 r) T2 _ (by omega) (fun t ht => s2 r t (Or.inr ht))]
    simp only [Pi.add_apply]
    rw [← r1 r, ← r2 r]; ring
  · intro t
    rw [Finset.sum_add_distrib,
      sum_range_ext (fun r => A1 r t) R1 _ (by omega) (fun r hr => s1 r t (Or.inl hr)),
      sum_range_ext (fun r => A2 r t) R2 _ (by omega) (fun r hr => s2 r t (Or.inl hr))]
    simp only [Pi.add_apply]
    rw [← c1 t, ← c2 t]
  · intro r t
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    have := k1 r t; have := k2 r t; omega
  · intro r t
    simp only [Finset.sum_add_distrib]
    have := l1 r t; have := l2 r t; omega

lemma cert_zero : Certificate 0 0 0 :=
  ⟨0, 0, fun _ _ => 0, by simp, by simp, by simp, by simp, by simp⟩

/-! The certificate for a single column of height a + b, inner column a, weight column b:
the labels 0, ..., b-1 fill rows a, ..., a+b-1. -/

lemma keyT (n a b r : ℕ) : ∑ s ∈ range n, (if r = a + s ∧ s < b then 1 else 0) =
    if a ≤ r ∧ r < a + n ∧ r < a + b then 1 else 0 := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

lemma keyR (n a b t : ℕ) : ∑ i ∈ range n, (if i = a + t ∧ t < b then 1 else 0) =
    if a + t < n ∧ t < b then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

lemma cert_column (a b : ℕ) : Certificate (column (a + b)) (column a) (column b) := by
  refine ⟨a + b, b, fun r t => if r = a + t ∧ t < b then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro r t h
    dsimp only
    split_ifs <;> omega
  · intro r
    dsimp only
    rw [keyT]; unfold column; split_ifs <;> omega
  · intro t
    dsimp only
    rw [keyR]; unfold column; split_ifs <;> omega
  · intro r t
    dsimp only
    rw [keyT, keyT]; unfold column; split_ifs <;> omega
  · intro r t
    dsimp only
    rw [keyR, keyR]; split_ifs <;> omega

/-! Support of the coproduct product. -/

lemma split_supp (h : ℕ) (p : (ℕ → ℕ) × (ℕ → ℕ)) (hp : (splitColumn h).coeff p ≠ 0) :
    ∃ i ≤ h, p = (column i, column (h - i)) := by
  classical
  by_contra hne
  push Not at hne
  apply hp
  unfold splitColumn
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
  intro e
  exact hne i.val (by omega) e.symm

lemma mul_supp (x y : BasisAlgebra) (p : (ℕ → ℕ) × (ℕ → ℕ)) (hp : (x * y).coeff p ≠ 0) :
    ∃ p1 p2, x.coeff p1 ≠ 0 ∧ y.coeff p2 ≠ 0 ∧ p = p1 + p2 := by
  classical
  have := AddMonoidAlgebra.support_coeff_mul_subset x y (Finsupp.mem_support_iff.2 hp)
  obtain ⟨p1, hp1, p2, hp2, e⟩ := Finset.mem_add.1 this
  exact ⟨p1, p2, Finsupp.mem_support_iff.1 hp1, Finsupp.mem_support_iff.1 hp2, e.symm⟩

lemma one_supp (p : (ℕ → ℕ) × (ℕ → ℕ)) (hp : (1 : BasisAlgebra).coeff p ≠ 0) : p = 0 := by
  classical
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hp
  by_contra hne
  exact hp (if_neg (Ne.symm hne))

lemma heightSum_succ {m : ℕ} (h : Fin (m+1) → ℕ) :
    heightSum h = column (h 0) + heightSum (fun j : Fin m => h j.succ) := by
  funext r
  simp only [heightSum, column, Fin.sum_univ_succ, Pi.add_apply]

theorem main_aux : ∀ (m : ℕ) (h : Fin m → ℕ) (μ ν : ℕ → ℕ),
    jackZeroCoeff h μ ν ≠ 0 → Certificate (heightSum h) μ ν := by
  intro m
  induction m with
  | zero =>
    intro h μ ν hc
    unfold jackZeroCoeff at hc
    rw [Finset.univ_eq_empty, Finset.prod_empty] at hc
    have e := one_supp _ hc
    simp only [Prod.mk_eq_zero] at e
    obtain ⟨rfl, rfl⟩ := e
    have : heightSum h = 0 := by funext r; simp [heightSum]
    rw [this]; exact cert_zero
  | succ m ih =>
    intro h μ ν hc
    unfold jackZeroCoeff at hc
    rw [Fin.prod_univ_succ] at hc
    obtain ⟨p1, p2, h1, h2, e⟩ := mul_supp _ _ _ hc
    obtain ⟨i, hi, rfl⟩ := split_supp _ _ h1
    have c2 := ih (fun j => h j.succ) p2.1 p2.2 h2
    have c1 := cert_column i (h 0 - i)
    rw [show i + (h 0 - i) = h 0 by omega] at c1
    have hm : μ = column i + p2.1 := congrArg Prod.fst e
    have hn : ν = column (h 0 - i) + p2.2 := congrArg Prod.snd e
    rw [heightSum_succ, hm, hn]
    exact cert_add c1 c2

end OMA.P_mo_474725

theorem OMA.solution : type_of% @OMA.S_mo_474725.main := OMA.P_mo_474725.main_aux
