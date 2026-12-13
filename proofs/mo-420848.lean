import OMAStatements.S_mo_420848

open MvPolynomial OMA.S_mo_420848

namespace FormTest

variable {k : Type} [Field k] {n : ℕ}

lemma mixed (x y : Fin n × Bool) (f : MvPolynomial (Fin n × Bool) k) :
    pderiv y (pderiv x f) = pderiv x (pderiv y f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i ih =>
    simp only [pderiv_mul, map_add, ih, pderiv_X, Pi.single_apply]
    split_ifs <;> simp <;> ac_rfl

lemma equalAtZero {f : MvPolynomial (Fin n × Bool) k} (h : IsSymPoly f)
    (i j : Fin n) :
    constantCoeff (pderiv (i, false) f) = constantCoeff (pderiv (j, false) f) := by
  let σ := Equiv.swap i j
  let e := Equiv.prodCongr σ (Equiv.refl Bool)
  have he : rename e f = f := h σ
  have eq := pderiv_rename e.injective (i, false) f
  rw [he, show e (i, false) = (j, false) by simp [e, σ]] at eq
  rw [eq, constantCoeff_rename]

end FormTest

open FormTest

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420848.main) := by
  rintro ⟨k, _, _, n, hn, H⟩
  let ω : Fin n × Bool → MvPolynomial (Fin n × Bool) k :=
    fun p => if p.2 then 0 else X (p.1, true)
  have hs : IsSymForm ω := by
    rintro σ ⟨i, b⟩
    cases b <;> simp [ω, permAct]
  obtain ⟨m, g, f, h, E⟩ := H ω hs
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, hn⟩
  let y := (a, true)
  have curl (i : Fin n) :
      constantCoeff (pderiv y (ω (i, false))) =
        ∑ r, (constantCoeff (pderiv y (g r)) * constantCoeff (pderiv (i, false) (f r)) -
          constantCoeff (pderiv (i, false) (g r)) * constantCoeff (pderiv y (f r))) := by
    have z : pderiv (i, false) (ω y) = 0 := by simp [ω, y]
    rw [← sub_zero (pderiv y (ω (i, false))), ← z, E, E y]
    simp only [map_sum, map_sub, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    simp only [pderiv_mul, map_add, map_mul, mixed (i, false) y, add_sub_add_right_eq_sub]
  have eq := curl a
  simp_rw [fun r => equalAtZero (h r).1 a b, fun r => equalAtZero (h r).2 a b] at eq
  rw [← curl b] at eq
  have hne : b ≠ a := by simp [a, b]
  simp [ω, y, pderiv_X, hne] at eq
