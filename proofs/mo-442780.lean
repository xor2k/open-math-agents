import OMAStatements.S_mo_442780
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic

namespace PolygonReflection

open Real

private noncomputable def rot (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = j then cos x else if i = 0 then -sin x else sin x

private lemma rot_pow (x : ℝ) (n : ℕ) : rot x ^ n = rot (n * x) := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot]
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      rw [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [rot, cos_add, sin_add] <;> ring

private lemma period (θ : ℝ) :
    (∃ n : ℕ, 0 < n ∧ rot (2 * θ) ^ n = 1) ↔ ∃ q : ℚ, θ = (q : ℝ) * π := by
  constructor
  · rintro ⟨n, hn, h⟩
    rw [rot_pow] at h
    have hc : cos (n * (2 * θ)) = 1 := by
      simpa [rot] using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) h
    obtain ⟨k, hk⟩ := (cos_eq_one_iff _).mp hc
    refine ⟨(k : ℚ) / n, ?_⟩
    push_cast
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
    linarith
  · rintro ⟨q, rfl⟩
    refine ⟨q.den, q.den_pos, ?_⟩
    have hq : (q.den : ℝ) * (q : ℝ) = q.num := by
      exact_mod_cast q.den_mul_eq_num
    have hc : cos (q.den * (2 * ((q : ℝ) * π))) = 1 := by
      apply (cos_eq_one_iff _).mpr
      exact ⟨q.num, by rw [← hq]; ring⟩
    have hs := sin_eq_zero_iff_cos_eq.mpr (Or.inl hc)
    rw [rot_pow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot, hc, hs]

private lemma finite_iff {M : Type*} [Monoid M] {a : M} (ha : IsUnit a) :
    (Set.range (fun n : ℕ => a ^ n)).Finite ↔ ∃ n : ℕ, 0 < n ∧ a ^ n = 1 := by
  constructor
  · intro h
    obtain ⟨i, j, hij, he⟩ := h.exists_lt_map_eq_of_forall_mem
      (f := fun n : ℕ => a ^ n) (fun n => Set.mem_range_self n)
    refine ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
    obtain ⟨u, hu⟩ := ha.pow i
    apply (Units.mul_right_inj u).mp
    rw [hu, mul_one, ← pow_add, Nat.add_sub_of_le hij.le]
    exact he.symm
  · intro h
    rw [← Submonoid.coe_powers]
    exact (isOfFinOrder_iff_pow_eq_one.mpr h).finite_powers

end PolygonReflection

open PolygonReflection

theorem OMA.solution : type_of% @OMA.S_mo_442780.main := by
  intro θ R0 Rθ
  have h0 : R0 * R0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      rw [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [R0]
  have ht : Rθ * Rθ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      rw [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [Rθ] <;>
      nlinarith [Real.sin_sq_add_cos_sq (2 * θ)]
  have hr : Rθ * R0 = rot (2 * θ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      rw [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [Rθ, R0, rot]
  have hu : IsUnit (Rθ * R0) :=
    IsUnit.mul ⟨⟨Rθ, Rθ, ht, ht⟩, rfl⟩ ⟨⟨R0, R0, h0, h0⟩, rfl⟩
  have hp := period θ
  rw [← hr] at hp
  exact ⟨h0, ht, (finite_iff hu).trans hp, hp⟩
