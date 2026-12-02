import OMAStatements.S_mo_507875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_507875.main := by
  intro n a b c d x y hdet hx hy
  unfold OMA.S_mo_507875.Harmonic
  have key : ∀ (u v : ℂ), c * u + d ≠ 0 → c * v + d ≠ 0 →
      OMA.S_mo_507875.mob a b c d u - OMA.S_mo_507875.mob a b c d v
        = (u - v) / ((c * u + d) * (c * v + d)) := by
    intro u v hu hv
    unfold OMA.S_mo_507875.mob
    rw [div_sub_div _ _ hu hv]
    congr 1
    linear_combination (u - v) * hdet
  set P : ℂ := ∏ i, (c * x i + d) with hP
  set Q : ℂ := ∏ i, (c * y i + d) with hQ
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hx i
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hy i
  have h1 : ∀ σ : Equiv.Perm (Fin n),
      ∏ i, (OMA.S_mo_507875.mob a b c d (x i) - OMA.S_mo_507875.mob a b c d (y (σ i)))
        = (∏ i, (x i - y (σ i))) / (P * Q) := by
    intro σ
    have hQs : ∏ i, (c * y (σ i) + d) = Q := Equiv.prod_comp σ (fun j => c * y j + d)
    rw [Finset.prod_congr rfl fun i _ => key (x i) (y (σ i)) (hx i) (hy _),
      Finset.prod_div_distrib, Finset.prod_mul_distrib, hQs]
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, ← Finset.sum_div, div_eq_zero_iff]
  have : P * Q ≠ 0 := mul_ne_zero hP0 hQ0
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h this
  · intro h; exact Or.inl h
