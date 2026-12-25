import OMAStatements.S_mo_319927

namespace OMA.S_mo_319927

open PowerSeries

/-- `f` has constant term one, first coefficient `u`, and `c2 - c1^2/2 = v`. -/
def Jet (f : PowerSeries ℚ) (u v : ℚ) : Prop :=
  coeff 0 f = 1 ∧ coeff 1 f = u ∧ coeff 2 f = v + u ^ 2 / 2

lemma c1m (f g : PowerSeries ℚ) : coeff 1 (f * g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

lemma c2m (f g : PowerSeries ℚ) : coeff 2 (f * g) =
    coeff 0 f * coeff 2 g + coeff 1 f * coeff 1 g + coeff 2 f * coeff 0 g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

lemma c0m (f g : PowerSeries ℚ) : coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

lemma Jet.one : Jet 1 0 0 := by
  refine ⟨by simp, by simp [coeff_one], by simp [coeff_one]⟩

lemma Jet.mul {f g : PowerSeries ℚ} {u v u' v' : ℚ} (hf : Jet f u v) (hg : Jet g u' v') :
    Jet (f * g) (u + u') (v + v') := by
  obtain ⟨a, b, c⟩ := hf
  obtain ⟨d, e, h⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · rw [c0m, a, d, one_mul]
  · rw [c1m, a, b, d, e]; ring
  · rw [c2m, a, b, c, d, e, h]; ring

lemma Jet.prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ) (u v : ι → ℚ)
    (h : ∀ i ∈ s, Jet (f i) (u i) (v i)) :
    Jet (∏ i ∈ s, f i) (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Jet.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma Jet.linear (c : ℚ) : Jet (1 + C c * X) c (-c ^ 2 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp [coeff_one]
  · simp [coeff_one, coeff_X]
    ring

lemma Jet.pow (c : ℚ) (k : ℕ) : Jet ((1 + C c * X) ^ k) (k * c) (k * (-c ^ 2 / 2)) := by
  have := Jet.prod (Finset.range k) (fun _ => 1 + C c * X) (fun _ => c) (fun _ => -c ^ 2 / 2)
    (fun _ _ => Jet.linear c)
  simpa using this

lemma Jet.inv (c : ℚ) : Jet (1 + C c * X)⁻¹ (-c) (c ^ 2 / 2) := by
  have h : (1 + C c * X)⁻¹ * (1 + C c * X) = (1 : PowerSeries ℚ) :=
    PowerSeries.inv_mul_cancel _ (by simp)
  generalize (1 + C c * X : PowerSeries ℚ)⁻¹ = g at *
  obtain ⟨l0, l1, l2⟩ := Jet.linear c
  have e0 := congrArg (coeff 0) h
  have e1 := congrArg (coeff 1) h
  have e2 := congrArg (coeff 2) h
  rw [c0m, l0] at e0
  rw [c1m, l0, l1] at e1
  rw [c2m, l0, l1, l2] at e2
  simp [coeff_one] at e0 e1 e2
  have g0 : coeff 0 g = 1 := by simpa using e0
  have g1 : coeff 1 g = -c := by
    rw [← coeff_zero_eq_constantCoeff_apply, g0] at e1
    linear_combination e1
  refine ⟨g0, g1, ?_⟩
  rw [← coeff_zero_eq_constantCoeff_apply, g0, g1] at e2
  linear_combination e2

end OMA.S_mo_319927

theorem OMA.solution : type_of% @OMA.S_mo_319927.main := by
  intro m K n q hcy
  have hcyQ : ∀ a, (∑ j, (q a j : ℚ)) = (n a : ℚ) + 1 := fun a => by exact_mod_cast hcy a
  constructor
  · intro a b
    unfold OMA.S_mo_319927.form
    split_ifs with h
    · subst h
      rw [sub_nonneg, ← hcyQ a]
      refine Finset.sum_le_sum fun j _ => ?_
      have : q a j ≤ q a j * q a j := Nat.le_mul_self _
      exact_mod_cast this
    · rw [sub_zero]; positivity
  · intro x
    have hA := OMA.S_mo_319927.Jet.prod Finset.univ
      (fun a => (1 + PowerSeries.C (x a) * PowerSeries.X) ^ (n a + 1))
      _ _ (fun a _ => OMA.S_mo_319927.Jet.pow (x a) (n a + 1))
    have hB := OMA.S_mo_319927.Jet.prod Finset.univ
      (fun j => (1 + PowerSeries.C (∑ a, (q a j : ℚ) * x a) * PowerSeries.X)⁻¹)
      _ _ (fun j _ => OMA.S_mo_319927.Jet.inv (∑ a, (q a j : ℚ) * x a))
    obtain ⟨_, h1, h2⟩ := hA.mul hB
    have hu : (∑ a, ((n a + 1 : ℕ) : ℚ) * x a) + ∑ j, -(∑ a, (q a j : ℚ) * x a) = 0 := by
      rw [Finset.sum_neg_distrib, Finset.sum_comm, add_neg_eq_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul, hcyQ]
      push_cast; ring
    rw [hu] at h1 h2
    refine ⟨h1, ?_⟩
    unfold OMA.S_mo_319927.chern
    rw [h2]
    have hsq : (∑ j, (∑ a, (q a j : ℚ) * x a) ^ 2)
        = ∑ a, ∑ b, (∑ j, (q a j : ℚ) * (q b j : ℚ)) * x a * x b := by
      simp only [sq]
      simp only [Finset.sum_mul_sum]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact Finset.sum_congr rfl fun j _ => by ring
    have hR : (∑ a, ∑ b, OMA.S_mo_319927.form n q a b * x a * x b)
        = (∑ j, (∑ a, (q a j : ℚ) * x a) ^ 2) - ∑ a, ((n a : ℚ) + 1) * x a ^ 2 := by
      rw [hsq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [OMA.S_mo_319927.form, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    have hL : (∑ a, ((n a + 1 : ℕ) : ℚ) * (-x a ^ 2 / 2))
        = -(∑ a, ((n a : ℚ) + 1) * x a ^ 2) / 2 := by
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by push_cast; ring
    rw [hR, hL, ← Finset.sum_div]
    ring
