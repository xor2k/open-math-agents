import OMAStatements.S_mo_272841
import Mathlib

open scoped BigOperators

namespace OMA.S_mo_272841_Proof

open OMA.S_mo_272841

section TrivialExtension

variable {k : Type} [Field k] {n : ℕ}

private lemma sumNat_range (m : ℕ) (f : ℕ → k) :
    sumNat m f = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih => rw [sumNat, Finset.sum_range_succ, ih]

private lemma sumNat_fin (f : Fin n → k) :
    (sumNat n fun r => if h : r < n then f ⟨r, h⟩ else 0) = ∑ i, f i := by
  rw [sumNat_range, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => dif_pos i.isLt

private def front (x : Fin (n + n) → k) (i : Fin n) : k := x (i.castAdd n)

private def back (x : Fin (n + n) → k) (i : Fin n) : k := x (i.natAdd n)

private def pair (f t : Fin n → k) : k := ∑ i, f i * t i

private def ev (x : Fin (n + n) → k) (t : Fin n → k) : k := pair (back x) t

private lemma pair_basis (f : Fin n → k) (j : Fin n) : pair f (stdBasis n j) = f j := by
  unfold pair
  rw [Fintype.sum_eq_single j]
  · simp [stdBasis]
  · intro i hi
    simp [stdBasis, hi]

private lemma ev_ext {x y : Fin (n + n) → k} (h : front x = front y)
    (he : ∀ t, ev x t = ev y t) : x = y := by
  funext i
  refine Fin.addCases (fun j => congrFun h j) (fun j => ?_) i
  simpa only [ev, pair_basis, back] using he (stdBasis n j)

private lemma lin_eval (f : Fin n → k) : isLinearForm (pair f) := by
  constructor
  · intro t a
    simp only [pair, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro t u
    simp [pair, mul_add, Finset.sum_add_distrib]

private lemma eval_basis_sum (L : (Fin n → k) → k) (hL : isLinearForm L)
    (t : Fin n → k) : (∑ i, L (stdBasis n i) * t i) = L t := by
  let l : (Fin n → k) →ₗ[k] k :=
    { toFun := L
      map_add' := hL.2
      map_smul' := fun a x => hL.1 x a }
  have ht : (∑ i : Fin n, t i • stdBasis n i) = t := by
    funext j
    rw [Finset.sum_apply, Fintype.sum_eq_single j]
    · simp [stdBasis]
    · intro i hi
      simp [stdBasis, Ne.symm hi]
  calc
    (∑ i, L (stdBasis n i) * t i) = ∑ i, l (t i • stdBasis n i) := by
      exact Finset.sum_congr rfl fun i _ => by
        change L (stdBasis n i) * t i = L (fun j => t i * stdBasis n i j)
        rw [hL.1, mul_comm]
    _ = L t := by rw [← map_sum, ht]; rfl

variable (m : (Fin n → k) → (Fin n → k) → Fin n → k) (u : Fin n → k)

private lemma front_mul (x y : Fin (n + n) → k) :
    front (trivExtMul m (stdBasis n) x y) = m (front x) (front y) := by
  funext i
  simp only [front, trivExtMul, Fin.val_castAdd, dif_pos i.isLt]
  rfl

private lemma back_mul (x y : Fin (n + n) → k) :
    back (trivExtMul m (stdBasis n) x y) =
      fun j => ev y (m (stdBasis n j) (front x)) + ev x (m (front y) (stdBasis n j)) := by
  funext j
  have hj : ¬ n + j.val < n := by omega
  simp only [back, trivExtMul, Fin.val_natAdd, dif_neg hj, Nat.add_sub_cancel_left]
  let f : Fin n → k := fun i =>
    back y i * m (stdBasis n j) (front x) i + back x i * m (front y) (stdBasis n j) i
  exact (sumNat_fin f).trans (Finset.sum_add_distrib)

private lemma ev_mul (h : isAssocUnitalAlg m u) (x y : Fin (n + n) → k) (t : Fin n → k) :
    ev (trivExtMul m (stdBasis n) x y) t =
      ev y (m t (front x)) + ev x (m (front y) t) := by
  rcases h with ⟨hsl, hsr, hal, har, _, _⟩
  have h₁ : isLinearForm (fun v => ev y (m v (front x))) := by
    constructor
    · intro v a
      simp only [hsl]
      exact (lin_eval (back y)).1 _ _
    · intro v w
      simp only [hal]
      exact (lin_eval (back y)).2 _ _
  have h₂ : isLinearForm (fun v => ev x (m (front y) v)) := by
    constructor
    · intro v a
      simp only [hsr]
      exact (lin_eval (back x)).1 _ _
    · intro v w
      simp only [har]
      exact (lin_eval (back x)).2 _ _
  calc
    ev (trivExtMul m (stdBasis n) x y) t =
        (∑ i, ev y (m (stdBasis n i) (front x)) * t i) +
        (∑ i, ev x (m (front y) (stdBasis n i)) * t i) := by
      simp only [ev, pair, back_mul, add_mul, Finset.sum_add_distrib]
    _ = _ := congrArg₂ (· + ·) (eval_basis_sum _ h₁ t) (eval_basis_sum _ h₂ t)

private lemma front_one : front (trivExtOne u) = u := by
  funext i
  simp [front, trivExtOne, i.isLt]

private lemma ev_one (t : Fin n → k) : ev (trivExtOne u) t = 0 := by
  simp only [ev, pair, back, trivExtOne, Fin.val_natAdd]
  apply Finset.sum_eq_zero
  intro i _
  have hi : ¬ n + i.val < n := by omega
  simp [hi]

private lemma form_eq (x : Fin (n + n) → k) : trivExtForm u x = ev x u := by
  calc
    trivExtForm u x = ∑ i, u i * back x i := sumNat_fin (fun i => u i * back x i)
    _ = ev x u := by simp only [ev, pair, mul_comm]

private lemma trivExt_symmetric (h : isAssocUnitalAlg m u) :
    isSymmetricAlg (trivExtMul m (stdBasis n)) (trivExtOne u) (trivExtForm u) := by
  have hm := ev_mul m u h
  rcases h with ⟨hsl, hsr, hal, har, ha, hu⟩
  have hul (x) := (hu x).1
  have hur (x) := (hu x).2
  have fs (x : Fin (n + n) → k) (a : k) :
      front (fun i => a * x i) = fun i => a * front x i := rfl
  have fa (x y : Fin (n + n) → k) :
      front (fun i => x i + y i) = fun i => front x i + front y i := rfl
  have es (x : Fin (n + n) → k) (t : Fin n → k) (a : k) :
      ev (fun i => a * x i) t = a * ev x t := by
    simp only [ev, pair, back, Finset.mul_sum, mul_assoc]
  have ea (x y : Fin (n + n) → k) (t : Fin n → k) :
      ev (fun i => x i + y i) t = ev x t + ev y t := by
    simp only [ev, pair, back, add_mul, Finset.sum_add_distrib]
  have est (x : Fin (n + n) → k) (t : Fin n → k) (a : k) :
      ev x (fun i => a * t i) = a * ev x t := (lin_eval (back x)).1 t a
  have eat (x : Fin (n + n) → k) (t v : Fin n → k) :
      ev x (fun i => t i + v i) = ev x t + ev x v := (lin_eval (back x)).2 t v
  have hp (x y : Fin (n + n) → k) :
      trivExtForm u (trivExtMul m (stdBasis n) x y) = ev y (front x) + ev x (front y) := by
    rw [form_eq, hm, hul, hur]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y a
    apply ev_ext
    · simp only [front_mul, fs, hsl]
    · intro t
      simp only [hm, fs, hsr, es, est]
      ring
  · intro x y a
    apply ev_ext
    · simp only [front_mul, fs, hsr]
    · intro t
      simp only [hm, fs, hsl, es, est]
      ring
  · intro x y z
    apply ev_ext
    · simp only [front_mul, fa, hal]
    · intro t
      simp only [hm, fa, har, ea, eat]
      ring
  · intro x y z
    apply ev_ext
    · simp only [front_mul, fa, har]
    · intro t
      simp only [hm, fa, hal, ea, eat]
      ring
  · intro x y z
    apply ev_ext
    · simp only [front_mul, ha]
    · intro t
      simp only [hm, front_mul, ha]
      ring
  · intro x
    constructor <;> apply ev_ext <;>
      simp only [front_mul, front_one, hm, ev_one, hul, hur, zero_add, add_zero, forall_const]
  · intro x a
    simp only [form_eq, es]
  · intro x y
    simp only [form_eq, ea]
  · intro x y
    rw [hp, hp, add_comm]
  · rintro x ⟨i, hi⟩
    have hne : ∃ j, (front x j ≠ 0) ∨ (back x j ≠ 0) := by
      refine Fin.addCases (m := n) (n := n) (motive := fun i => x i ≠ 0 → _) ?_ ?_ i hi
      · exact fun j hj => ⟨j, Or.inl hj⟩
      · exact fun j hj => ⟨j, Or.inr hj⟩
    obtain ⟨j, hj | hj⟩ := hne
    · refine ⟨Fin.append (fun _ => 0) (stdBasis n j), ?_⟩
      rw [hp]
      have h₁ : front (Fin.append (fun _ => (0 : k)) (stdBasis n j)) = fun _ => 0 :=
        funext (Fin.append_left _ _)
      have h₂ : back (Fin.append (fun _ => (0 : k)) (stdBasis n j)) = stdBasis n j :=
        funext (Fin.append_right _ _)
      simp only [h₁, ev, h₂]
      have hh : pair (stdBasis n j) (front x) = front x j := by
        simpa only [pair, mul_comm] using pair_basis (front x) j
      rw [hh]
      simpa [pair] using hj
    · refine ⟨Fin.append (stdBasis n j) (fun _ => 0), ?_⟩
      rw [hp]
      have h₁ : front (Fin.append (stdBasis n j : Fin n → k) (fun _ => 0)) = stdBasis n j :=
        funext (Fin.append_left _ _)
      have h₂ : back (Fin.append (stdBasis n j : Fin n → k) (fun _ => 0)) = fun _ => 0 :=
        funext (Fin.append_right _ _)
      simp only [h₁, ev, h₂, pair_basis]
      simpa [pair] using hj

end TrivialExtension

section Examples

variable {k : Type} [Field k]

private lemma nakayama_symmetric :
    isSymmetricAlg (@nakayama3Mul k _) (@nakayama3One k _) (@nakayama3Form k _) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y a
    funext i
    fin_cases i <;> simp [nakayama3Mul] <;> ring
  · intro x y a
    funext i
    fin_cases i <;> simp [nakayama3Mul] <;> ring
  · intro x y z
    funext i
    fin_cases i <;> simp [nakayama3Mul] <;> ring
  · intro x y z
    funext i
    fin_cases i <;> simp [nakayama3Mul] <;> ring
  · intro x y z
    funext i
    fin_cases i <;> simp [nakayama3Mul] <;> ring
  · intro x
    constructor <;> funext i <;> fin_cases i <;> simp [nakayama3Mul, nakayama3One]
  · intros
    rfl
  · intros
    rfl
  · intro x y
    simp [nakayama3Form, nakayama3Mul]
    ring
  · rintro x ⟨i, hi⟩
    fin_cases i
    · exact ⟨stdBasis 3 2, by simpa [nakayama3Form, nakayama3Mul, stdBasis] using hi⟩
    · exact ⟨stdBasis 3 1, by simpa [nakayama3Form, nakayama3Mul, stdBasis] using hi⟩
    · exact ⟨stdBasis 3 0, by simpa [nakayama3Form, nakayama3Mul, stdBasis] using hi⟩

private lemma penny_symmetric :
    isSymmetricAlg (@pennyMul k _) (@pennyOne k _) (@pennyForm k _) ∧
    let e1 : Fin 7 → k := stdBasis 7 0
    let e2 : Fin 7 → k := stdBasis 7 3
    (∀ i : Fin 7, e1 i + e2 i = pennyOne i) ∧
    pennyMul e1 e1 = e1 ∧ pennyMul e2 e2 = e2 ∧
    pennyMul e1 e2 = (fun _ => 0) ∧ pennyMul e2 e1 = (fun _ => 0) := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y a
    funext i
    fin_cases i <;> simp [pennyMul] <;> ring
  · intro x y a
    funext i
    fin_cases i <;> simp [pennyMul] <;> ring
  · intro x y z
    funext i
    fin_cases i <;> simp [pennyMul] <;> ring
  · intro x y z
    funext i
    fin_cases i <;> simp [pennyMul] <;> ring
  · intro x y z
    funext i
    fin_cases i <;> simp [pennyMul] <;> ring
  · intro x
    constructor <;> funext i <;> fin_cases i <;> simp [pennyMul, pennyOne]
  · intro x a
    simp [pennyForm, mul_add]
  · intro x y
    simp [pennyForm]
    ring
  · intro x y
    simp [pennyForm, pennyMul]
    ring
  · rintro x ⟨i, hi⟩
    fin_cases i
    · exact ⟨stdBasis 7 2, by simpa [pennyForm, pennyMul, stdBasis] using hi⟩
    · exact ⟨stdBasis 7 1, by simpa [pennyForm, pennyMul, stdBasis] using hi⟩
    · exact ⟨stdBasis 7 0, by simpa [pennyForm, pennyMul, stdBasis] using hi⟩
    · exact ⟨stdBasis 7 4, by simpa [pennyForm, pennyMul, stdBasis] using hi⟩
    · exact ⟨stdBasis 7 3, by simpa [pennyForm, pennyMul, stdBasis] using hi⟩
    · exact ⟨stdBasis 7 6, by simpa [pennyForm, pennyMul, stdBasis] using hi⟩
    · exact ⟨stdBasis 7 5, by simpa [pennyForm, pennyMul, stdBasis] using hi⟩
  · intro i
    fin_cases i <;> simp [stdBasis, pennyOne]
  all_goals
    funext i
    fin_cases i <;> simp [pennyMul, stdBasis]

private lemma quat_symmetric : isSymmetricAlg quatMul quatOne quatForm := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y a
    funext i
    fin_cases i <;> simp [quatMul] <;> ring
  · intro x y a
    funext i
    fin_cases i <;> simp [quatMul] <;> ring
  · intro x y z
    funext i
    fin_cases i <;> simp [quatMul] <;> ring
  · intro x y z
    funext i
    fin_cases i <;> simp [quatMul] <;> ring
  · intro x y z
    funext i
    fin_cases i <;> simp [quatMul] <;> ring
  · intro x
    constructor <;> funext i <;> fin_cases i <;> simp [quatMul, quatOne]
  · intros
    rfl
  · intros
    rfl
  · intro x y
    simp [quatForm, quatMul]
    ring
  · rintro x ⟨i, hi⟩
    fin_cases i
    · exact ⟨stdBasis 4 0, by simpa [quatForm, quatMul, stdBasis] using hi⟩
    · exact ⟨stdBasis 4 1, by simpa [quatForm, quatMul, stdBasis] using hi⟩
    · exact ⟨stdBasis 4 2, by simpa [quatForm, quatMul, stdBasis] using hi⟩
    · exact ⟨stdBasis 4 3, by simpa [quatForm, quatMul, stdBasis] using hi⟩

private def quatNorm (x : Fin 4 → ℚ) : ℚ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

private lemma quatNorm_mul (x y : Fin 4 → ℚ) :
    quatNorm (quatMul x y) = quatNorm x * quatNorm y := by
  simp [quatNorm, quatMul]
  ring

private lemma quatNorm_zero {x : Fin 4 → ℚ} (h : quatNorm x = 0) : x = fun _ => 0 := by
  unfold quatNorm at h
  have h0 := sq_nonneg (x 0)
  have h1 := sq_nonneg (x 1)
  have h2 := sq_nonneg (x 2)
  have h3 := sq_nonneg (x 3)
  funext i
  fin_cases i
  · exact sq_eq_zero_iff.mp (by linarith : x 0 ^ 2 = 0)
  · exact sq_eq_zero_iff.mp (by linarith : x 1 ^ 2 = 0)
  · exact sq_eq_zero_iff.mp (by linarith : x 2 ^ 2 = 0)
  · exact sq_eq_zero_iff.mp (by linarith : x 3 ^ 2 = 0)

private lemma quat_no_zero_divisors (x y : Fin 4 → ℚ) (h : quatMul x y = fun _ => 0) :
    x = (fun _ => 0) ∨ y = (fun _ => 0) := by
  have hp : quatNorm x * quatNorm y = 0 := by
    rw [← quatNorm_mul, h]
    simp [quatNorm]
  exact (mul_eq_zero.mp hp).imp quatNorm_zero quatNorm_zero

private lemma quat_idempotent (e : Fin 4 → ℚ) (he : quatMul e e = e) :
    e = (fun _ => 0) ∨ e = quatOne := by
  rcases quat_symmetric.1 with ⟨_, _, _, ha, _, hu⟩
  let d : Fin 4 → ℚ := fun i => e i - quatOne i
  have hd : (fun i => d i + quatOne i) = e := funext fun i => sub_add_cancel _ _
  have h := ha e d quatOne
  rw [hd, he, (hu e).2] at h
  have hz : quatMul e d = fun _ => 0 := by
    funext i
    exact add_right_cancel ((congrFun h i).symm.trans (zero_add _).symm)
  exact (quat_no_zero_divisors e d hz).imp id
    (fun h => funext fun i => sub_eq_zero.mp (congrFun h i))

end Examples

end OMA.S_mo_272841_Proof

open OMA.S_mo_272841_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_272841.main := by
  refine ⟨?_, ?_, ?_, quat_symmetric, quat_no_zero_divisors, quat_idempotent,
    trivExt_symmetric _ _ quat_symmetric.1⟩
  · intro k _ n m u h
    exact trivExt_symmetric m u h
  · intro k _
    exact nakayama_symmetric
  · intro k _
    exact penny_symmetric
