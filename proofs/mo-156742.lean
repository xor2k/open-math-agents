import OMAStatements.S_mo_156742
open OMA.S_mo_156742

namespace MO156742

abbrev K := ZMod 2
abbrev P := Polynomial K

def gens : Set P := {Polynomial.X ^ 20, Polynomial.X ^ 22, Polynomial.X ^ 26,
  Polynomial.X ^ 30, Polynomial.X ^ 31, Polynomial.X ^ 33}

noncomputable abbrev A := Algebra.adjoin K gens

abbrev allowed (n : ℕ) : Prop :=
  n = 0 ∨ n = 20 ∨ n = 22 ∨ n = 26 ∨ n = 30 ∨ n = 31 ∨ n = 33 ∨
    n = 40 ∨ n = 42 ∨ n = 44 ∨ n = 46 ∨ n = 48 ∨ n = 50 ∨ n = 51 ∨
    n = 52 ∨ n = 53 ∨ 55 ≤ n

lemma allowed_add {i j : ℕ} (hi : allowed i) (hj : allowed j) : allowed (i+j) := by
  rcases hi with rfl | hi
  · simpa using hj
  rcases hj with rfl | hj
  · simpa only [add_zero] using (show allowed i from Or.inr hi)
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | hi
  all_goals
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | hj
    all_goals first | decide | (unfold allowed; omega)

lemma gens_finite : gens.Finite := by
  unfold gens
  simp

lemma coeff_vanish {x : P} (hx : x ∈ A) (n : ℕ) (hn : ¬ allowed n) :
    x.coeff n = 0 := by
  induction hx using Algebra.adjoin_induction generalizing n with
  | mem x hx =>
    simp only [gens, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rw [Polynomial.coeff_X_pow, if_neg]
      intro h
      subst n
      exact hn (by decide)
  | algebraMap r =>
    change (Polynomial.C r).coeff n = 0
    rw [Polynomial.coeff_C, if_neg]
    intro h
    exact hn (Or.inl h)
  | add x y _ _ hx hy =>
    rw [Polynomial.coeff_add, hx n hn, hy n hn, add_zero]
  | mul x y _ _ hx hy =>
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨i,j⟩ hij
    have hij' : i+j=n := by simpa using hij
    by_cases hi : allowed i
    · have hj : ¬ allowed j := fun hj => hn (hij' ▸ allowed_add hi hj)
      rw [hy j hj, mul_zero]
    · rw [hx i hi, zero_mul]

noncomputable def gen (n : ℕ) (h : Polynomial.X ^ n ∈ gens) : A :=
  ⟨Polynomial.X ^ n, Algebra.subset_adjoin h⟩

lemma square_unique {x y : P} (h : x ^ 2 = y ^ 2) : x = y := by
  have ht : (2 : P) = 0 := by
    exact CharP.cast_eq_zero P 2
  have he : (x-y)^2 = 0 := by
    calc
      (x-y)^2 = x^2 + y^2 - 2*x*y := by ring
      _ = y^2 + y^2 := by rw [h, ht, zero_mul, zero_mul, sub_zero]
      _ = 2 * y^2 := by ring
      _ = 0 := by rw [ht, zero_mul]
  rw [pow_two] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).elim id id)

lemma differential_zero (a b c u v w : A)
    (h₁ : b*w^2 = c*v^2) (h₂ : a*w^2 = c*u^2) (h₃ : a*v^2 = b*u^2) :
    KaehlerDifferential.D K A (a*b*w^2) = 0 := by
  let d := KaehlerDifferential.D K A
  change d (a*b*w^2) = 0
  have two_zero : (2 : A) = 0 := by
    apply Subtype.ext
    change (2 : P) = 0
    exact CharP.cast_eq_zero P 2
  have double_zero (m : Ω[A⁄K]) : m + m = 0 := by
    rw [← two_smul (↥A) m, two_zero]
    exact zero_smul (↥A) m
  have dsq (z : A) : d (z^2) = 0 := by
    rw [pow_two, d.leibniz, double_zero]
  have expand (x y z : A) :
      d (x*y*z^2) = (y*z^2) • d x + (x*z^2) • d y := by
    rw [d.leibniz, dsq, smul_zero, zero_add, d.leibniz, smul_add]
    simp only [smul_smul, mul_comm, add_comm]
  have f₁ : a*b*w^2 = a*c*v^2 := by
    rw [mul_assoc, mul_assoc, h₁]
  have f₂ : a*b*w^2 = b*c*u^2 := by
    rw [mul_comm a b, mul_assoc, mul_assoc, h₂]
  have he := congrArg d f₁
  rw [expand, expand, h₁] at he
  have he' := add_left_cancel he
  rw [f₂, expand, ← h₂, ← h₃, he', double_zero]

end MO156742

open MO156742

theorem OMA.solution : type_of% @OMA.S_mo_156742.main := by
  refine ⟨2, Nat.prime_two, A, inferInstance, inferInstance, inferInstance,
    Algebra.FiniteType.adjoin_of_finite gens_finite, ?_⟩
  let a := gen 20 (by simp [gens])
  let b := gen 22 (by simp [gens])
  let c := gen 26 (by simp [gens])
  let u := gen 30 (by simp [gens])
  let v := gen 31 (by simp [gens])
  let w := gen 33 (by simp [gens])
  refine ⟨a*b*w^2, differential_zero a b c u v w ?_ ?_ ?_, ?_⟩
  · apply Subtype.ext
    change (Polynomial.X : P)^22 * ((Polynomial.X : P)^33)^2 =
      (Polynomial.X : P)^26 * ((Polynomial.X : P)^31)^2
    simp only [← pow_mul, ← pow_add]
  · apply Subtype.ext
    change (Polynomial.X : P)^20 * ((Polynomial.X : P)^33)^2 =
      (Polynomial.X : P)^26 * ((Polynomial.X : P)^30)^2
    simp only [← pow_mul, ← pow_add]
  · apply Subtype.ext
    change (Polynomial.X : P)^20 * ((Polynomial.X : P)^31)^2 =
      (Polynomial.X : P)^22 * ((Polynomial.X : P)^30)^2
    simp only [← pow_mul, ← pow_add]
  · intro g hg
    have hg' := congrArg (fun x : A => (x : P)) hg
    change (g : P)^2 = (Polynomial.X : P)^20 * (Polynomial.X : P)^22 *
      ((Polynomial.X : P)^33)^2 at hg'
    have h : (g : P) = (Polynomial.X : P)^54 := by
      apply square_unique
      rw [hg']
      simp only [← pow_mul, ← pow_add]
    have hz := coeff_vanish g.property 54 (by decide)
    rw [h, Polynomial.coeff_X_pow, if_pos rfl] at hz
    exact one_ne_zero hz
