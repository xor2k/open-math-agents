import OMAStatements.S_mo_326427
import Mathlib

namespace OMA.S_mo_326427.Aux
open MvPolynomial OMA.S_mo_326427

lemma adm_finite (n m H : ℕ) : {p : MvPolynomial (Fin n) ℤ | Admissible m H p}.Finite := by
  set D : Set (Fin n →₀ ℕ) := {f | Finsupp.degree f ≤ m} with hD
  have hDf : D.Finite := Finsupp.finite_of_degree_le m
  have : Finite D := hDf.to_subtype
  let f : MvPolynomial (Fin n) ℤ → (D → ℤ) := fun p d => p.coeff d.1
  have hinj : Set.InjOn f {p | Admissible m H p} := by
    intro p hp q hq h
    ext d
    by_cases hd : Finsupp.degree d ≤ m
    · exact congrFun h ⟨d, hd⟩
    · have h1 : p.coeff d = 0 := by
        apply coeff_eq_zero_of_totalDegree_lt
        have h3 := hp.2.1
        have h4 : m < ∑ i ∈ d.support, d i := not_le.mp hd
        omega
      have h2 : q.coeff d = 0 := by
        apply coeff_eq_zero_of_totalDegree_lt
        have h3 := hq.2.1
        have h4 : m < ∑ i ∈ d.support, d i := not_le.mp hd
        omega
      rw [h1, h2]
  apply Set.Finite.of_finite_image _ hinj
  apply Set.Finite.subset (Set.Finite.pi (t := fun _ : D => Set.Icc (-(H:ℤ)) H) (fun _ => Set.finite_Icc _ _))
  rintro _ ⟨p, hp, rfl⟩ d _
  have := hp.2.2 d.1
  show p.coeff d.1 ∈ Set.Icc (-(H:ℤ)) H
  rw [Set.mem_Icc]
  omega

lemma exists_pt (n m H : ℕ) : ∃ a : Fin n → ℤ, ∀ p, Admissible m H p → MvPolynomial.eval a p ≠ 0 := by
  have hfin := adm_finite n m H
  let Q : MvPolynomial (Fin n) ℤ := ∏ p ∈ hfin.toFinset, p
  have hQ : Q ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact ((hfin.mem_toFinset).1 hp).1
  by_contra hcon
  push_neg at hcon
  apply hQ
  apply MvPolynomial.funext
  intro a
  obtain ⟨p, hp, h0⟩ := hcon a
  rw [map_zero]
  simp only [Q, map_prod]
  exact Finset.prod_eq_zero ((hfin.mem_toFinset).2 hp) h0

end OMA.S_mo_326427.Aux

namespace OMA.S_mo_326427.Aux
open MvPolynomial OMA.S_mo_326427

theorem sol : ∀ (n m H : ℕ), 1 ≤ H →
    IsGreatest {v : ℝ | ∃ a : Fin n → ℂ, IsLeast (Values m H a) v} 1 := by
  intro n m H hH
  have h1mem : ∀ a : Fin n → ℂ, (1:ℝ) ∈ Values m H a := by
    intro a
    refine ⟨1, ⟨one_ne_zero, ?_, ?_⟩, ?_⟩
    · simp
    · intro d
      rw [MvPolynomial.coeff_one]
      split_ifs <;> simpa
    · simp
  constructor
  · obtain ⟨a, ha⟩ := exists_pt n m H
    refine ⟨fun i => (a i : ℂ), h1mem _, ?_⟩
    rintro v ⟨p, hp, rfl⟩
    have h := ha p hp
    have : MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (a i : ℂ)) p
        = ((MvPolynomial.eval a p : ℤ) : ℂ) := by
      have := MvPolynomial.hom_eval₂ p (RingHom.id ℤ) (Int.castRingHom ℂ) a
      exact this.symm
    rw [this, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs h
  · rintro v ⟨a, ha⟩
    exact ha.2 (h1mem a)

end OMA.S_mo_326427.Aux

theorem OMA.solution : type_of% @OMA.S_mo_326427.main := by
  exact OMA.S_mo_326427.Aux.sol
