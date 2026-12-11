import OMAStatements.S_mo_401421

namespace OMA.S_mo_401421.Sol

open Polynomial Filter Set
open scoped Topology

private lemma lapConst (c : ℝ) :
    HasHypLaplacian (fun _ _ => c) (fun _ _ => 0) := by
  refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, ?_⟩
  intro x y _
  exact ⟨hasDerivAt_const x c, hasDerivAt_const x 0,
    hasDerivAt_const y c, hasDerivAt_const y 0, by ring⟩

private lemma lapCongr {u Lu Lv : ℝ → ℝ → ℝ} (hu : HasHypLaplacian u Lu)
    (h : ∀ x y, 0 < y → Lu x y = Lv x y) : HasHypLaplacian u Lv := by
  rcases hu with ⟨ux, uy, uxx, uyy, hp⟩
  refine ⟨ux, uy, uxx, uyy, fun x y hy => ?_⟩
  rcases hp x y hy with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, h3, h4, (h x y hy).symm.trans h5⟩

private def PartialDerivatives (f fx fy fxx fyy : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 < y →
    HasDerivAt (fun t => f t y) (fx x y) x ∧
    HasDerivAt (fun t => fx t y) (fxx x y) x ∧
    HasDerivAt (fun t => f x t) (fy x y) y ∧
    HasDerivAt (fun t => fy x t) (fyy x y) y

private lemma lapPow {f fx fy fxx fyy A B : ℝ → ℝ → ℝ}
    (hf : PartialDerivatives f fx fy fxx fyy)
    (hA : ∀ x y, 0 < y → y ^ 2 * (fx x y ^ 2 + fy x y ^ 2) = f x y ^ 2 * A x y)
    (hB : ∀ x y, 0 < y → y ^ 2 * (fxx x y + fyy x y) = f x y * B x y)
    (m : ℕ) :
    HasHypLaplacian (fun x y => f x y ^ m)
      (fun x y => f x y ^ m * ((m : ℝ) * (((m : ℝ) - 1) * A x y + B x y))) := by
  cases m with
  | zero =>
    simpa using lapConst 1
  | succ k =>
    let e : ℝ := (k : ℝ) + 1
    refine ⟨fun x y => e * (f x y ^ k * fx x y),
      fun x y => e * (f x y ^ k * fy x y),
      fun x y => e * ((k : ℝ) * f x y ^ (k - 1) * fx x y ^ 2 + f x y ^ k * fxx x y),
      fun x y => e * ((k : ℝ) * f x y ^ (k - 1) * fy x y ^ 2 + f x y ^ k * fyy x y), ?_⟩
    intro x y hy
    obtain ⟨hx, hxx, hy', hyy⟩ := hf x y hy
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [e, mul_assoc] using hx.fun_pow (k + 1)
    · apply (((hx.fun_pow k).mul hxx).const_mul e).congr_deriv
      dsimp
      ring
    · simpa [e, mul_assoc] using hy'.fun_pow (k + 1)
    · apply (((hy'.fun_pow k).mul hyy).const_mul e).congr_deriv
      dsimp
      ring
    · have hp : (k : ℝ) * f x y ^ (k - 1) * f x y ^ 2 =
          (k : ℝ) * f x y ^ (k + 1) := by
        cases k with
        | zero => simp
        | succ j =>
          rw [mul_assoc, ← pow_add]
          rfl
      symm
      calc
        _ = e * ((k : ℝ) * f x y ^ (k - 1) *
              (y ^ 2 * (fx x y ^ 2 + fy x y ^ 2)) +
              f x y ^ k * (y ^ 2 * (fxx x y + fyy x y))) := by ring
        _ = _ := by
          rw [hA x y hy, hB x y hy, ← mul_assoc ((k : ℝ) * f x y ^ (k - 1)), hp,
            ← mul_assoc (f x y ^ k), ← pow_succ]
          push_cast
          dsimp [e]
          ring

private lemma eigen1 (m : ℕ) :
    HasHypLaplacian (hypEigen1 m)
      (fun x y => (m : ℝ) * ((m : ℝ) - 1) * hypEigen1 m x y) := by
  have hf : PartialDerivatives (fun _ y => y) (fun _ _ => 0) (fun _ _ => 1)
      (fun _ _ => 0) (fun _ _ => 0) := fun x y _ =>
    ⟨hasDerivAt_const x y, hasDerivAt_const x 0, hasDerivAt_id y, hasDerivAt_const y (1 : ℝ)⟩
  apply lapCongr (lapPow (A := fun _ _ => 1) (B := fun _ _ => 0) hf
    (by intros; ring) (by intros; ring) m)
  intro x y _
  unfold hypEigen1
  ring

private lemma eigenBaseDerivs :
    PartialDerivatives (fun x y => y / (x ^ 2 + y ^ 2))
      (fun x y => -2 * x * y / (x ^ 2 + y ^ 2) ^ 2)
      (fun x y => (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2)
      (fun x y => (6 * x ^ 2 * y - 2 * y ^ 3) / (x ^ 2 + y ^ 2) ^ 3)
      (fun x y => (2 * y ^ 3 - 6 * x ^ 2 * y) / (x ^ 2 + y ^ 2) ^ 3) := by
  intro x y hy
  have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hdx : HasDerivAt (fun t => t ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).fun_add (hasDerivAt_const x (y ^ 2))
  have hdy : HasDerivAt (fun t => x ^ 2 + t ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_const y (x ^ 2)).fun_add (hasDerivAt_pow 2 y)
  have hnx : HasDerivAt (fun t => -2 * t * y) (-2 * y) x := by
    simpa using ((hasDerivAt_id x).const_mul (-2 : ℝ)).mul_const y
  have hny : HasDerivAt (fun t => x ^ 2 - t ^ 2) (-2 * y) y := by
    simpa using (hasDerivAt_const y (x ^ 2)).fun_sub (hasDerivAt_pow 2 y)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ((hasDerivAt_const x y).div hdx hr).congr_deriv
    dsimp
    ring
  · apply (hnx.div (hdx.fun_pow 2) (pow_ne_zero 2 hr)).congr_deriv
    dsimp
    field_simp [hr]
    ring
  · apply ((hasDerivAt_id y).div hdy hr).congr_deriv
    dsimp
    ring
  · apply (hny.div (hdy.fun_pow 2) (pow_ne_zero 2 hr)).congr_deriv
    dsimp
    field_simp [hr]
    ring

private lemma eigen2 (m : ℕ) :
    HasHypLaplacian (hypEigen2 m)
      (fun x y => (m : ℝ) * ((m : ℝ) - 1) * hypEigen2 m x y) := by
  refine lapCongr (lapPow (A := fun _ _ => 1) (B := fun _ _ => 0) eigenBaseDerivs ?_ ?_ m) ?_
  · intro x y hy
    have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [hr]
    ring
  · intro x y _
    ring
  · intro x y _
    unfold hypEigen2
    ring

private lemma coordDerivs :
    PartialDerivatives hypCoord
      (fun x y => -2 * x * y ^ 2 / (x ^ 2 + y ^ 2) ^ 2)
      (fun x y => 2 * x ^ 2 * y / (x ^ 2 + y ^ 2) ^ 2)
      (fun x y => (6 * x ^ 2 * y ^ 2 - 2 * y ^ 4) / (x ^ 2 + y ^ 2) ^ 3)
      (fun x y => (2 * x ^ 4 - 6 * x ^ 2 * y ^ 2) / (x ^ 2 + y ^ 2) ^ 3) := by
  intro x y hy
  have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hdx : HasDerivAt (fun t => t ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).fun_add (hasDerivAt_const x (y ^ 2))
  have hdy : HasDerivAt (fun t => x ^ 2 + t ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_const y (x ^ 2)).fun_add (hasDerivAt_pow 2 y)
  have hnx : HasDerivAt (fun t => -2 * t * y ^ 2) (-2 * y ^ 2) x := by
    simpa using ((hasDerivAt_id x).const_mul (-2 : ℝ)).mul_const (y ^ 2)
  have hny : HasDerivAt (fun t => 2 * x ^ 2 * t) (2 * x ^ 2) y := by
    simpa using (hasDerivAt_id y).const_mul (2 * x ^ 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ((hasDerivAt_const x (y ^ 2)).div hdx hr).congr_deriv
    dsimp
    ring
  · apply (hnx.div (hdx.fun_pow 2) (pow_ne_zero 2 hr)).congr_deriv
    dsimp
    field_simp [hr]
    ring
  · apply ((hasDerivAt_pow 2 y).div hdy hr).congr_deriv
    dsimp
    ring
  · apply (hny.div (hdy.fun_pow 2) (pow_ne_zero 2 hr)).congr_deriv
    dsimp
    field_simp [hr]
    ring

private lemma coordPow (m : ℕ) :
    HasHypLaplacian (fun x y => hypCoord x y ^ m)
      (fun x y => 2 * (m : ℝ) * (2 * (m : ℝ) - 1) * hypCoord x y ^ m -
        4 * (m : ℝ) ^ 2 * hypCoord x y ^ (m + 1)) := by
  refine lapCongr (lapPow (A := fun x y => 4 * (1 - hypCoord x y))
    (B := fun x y => 2 - 4 * hypCoord x y) coordDerivs ?_ ?_ m) ?_
  · intro x y hy
    have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    unfold hypCoord
    field_simp [hr]
    ring
  · intro x y hy
    have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    unfold hypCoord
    field_simp [hr]
    ring
  · intro x y _
    rw [pow_succ]
    ring

private lemma lapSmul {u Lu : ℝ → ℝ → ℝ} (c : ℝ) (hu : HasHypLaplacian u Lu) :
    HasHypLaplacian (fun x y => c * u x y) (fun x y => c * Lu x y) := by
  rcases hu with ⟨ux, uy, uxx, uyy, h⟩
  refine ⟨fun x y => c * ux x y, fun x y => c * uy x y,
    fun x y => c * uxx x y, fun x y => c * uyy x y, ?_⟩
  intro x y hy
  rcases h x y hy with ⟨hx, hxx, hy', hyy, hL⟩
  refine ⟨hx.const_mul c, hxx.const_mul c, hy'.const_mul c, hyy.const_mul c, ?_⟩
  dsimp
  rw [hL]
  ring

private lemma lapAdd {u v Lu Lv : ℝ → ℝ → ℝ}
    (hu : HasHypLaplacian u Lu) (hv : HasHypLaplacian v Lv) :
    HasHypLaplacian (fun x y => u x y + v x y) (fun x y => Lu x y + Lv x y) := by
  rcases hu with ⟨ux, uy, uxx, uyy, hu⟩
  rcases hv with ⟨vx, vy, vxx, vyy, hv⟩
  refine ⟨fun x y => ux x y + vx x y, fun x y => uy x y + vy x y,
    fun x y => uxx x y + vxx x y, fun x y => uyy x y + vyy x y, ?_⟩
  intro x y hy
  rcases hu x y hy with ⟨hx, hxx, hy', hyy, hL⟩
  rcases hv x y hy with ⟨kx, kxx, ky, kyy, kL⟩
  refine ⟨hx.fun_add kx, hxx.fun_add kxx, hy'.fun_add ky, hyy.fun_add kyy, ?_⟩
  dsimp
  rw [hL, kL]
  ring

private lemma lapSum {ι : Type*} (S : Finset ι) (u Lu : ι → ℝ → ℝ → ℝ)
    (h : ∀ i ∈ S, HasHypLaplacian (u i) (Lu i)) :
    HasHypLaplacian (fun x y => ∑ i ∈ S, u i x y) (fun x y => ∑ i ∈ S, Lu i x y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using lapConst 0
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact lapAdd (h a (Finset.mem_insert_self a S))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma lapUnique {u v Lu Lv : ℝ → ℝ → ℝ}
    (hu : HasHypLaplacian u Lu) (hv : HasHypLaplacian v Lv)
    (h : ∀ x y, 0 < y → u x y = v x y) :
    ∀ x y, 0 < y → Lu x y = Lv x y := by
  rcases hu with ⟨ux, uy, uxx, uyy, hu⟩
  rcases hv with ⟨vx, vy, vxx, vyy, hv⟩
  have hx (x y : ℝ) (hy : 0 < y) : ux x y = vx x y :=
    (hu x y hy).1.unique ((hv x y hy).1.congr_of_eventuallyEq
      (Eventually.of_forall fun t => h t y hy))
  have hy' (x y : ℝ) (hy : 0 < y) : uy x y = vy x y := by
    apply (hu x y hy).2.2.1.unique
    apply (hv x y hy).2.2.1.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hy] with t ht using h x t ht
  intro x y hy
  have hxx : uxx x y = vxx x y :=
    (hu x y hy).2.1.unique ((hv x y hy).2.1.congr_of_eventuallyEq
      (Eventually.of_forall fun t => hx t y hy))
  have hyy : uyy x y = vyy x y := by
    apply (hu x y hy).2.2.2.1.unique
    apply (hv x y hy).2.2.2.1.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hy] with t ht using hy' x t ht
  rw [(hu x y hy).2.2.2.2, (hv x y hy).2.2.2.2, hxx, hyy]

private lemma lapPoly (P : ℝ[X]) :
    HasHypLaplacian (fun x y => P.eval (hypCoord x y))
      (fun x y => (hypPolyOp P).eval (hypCoord x y)) := by
  have heval : (fun x y => P.eval (hypCoord x y)) =
      fun x y => ∑ m ∈ P.support, P.coeff m * hypCoord x y ^ m := by
    funext x y
    exact eval_eq_sum
  rw [heval]
  simp only [hypPolyOp, Polynomial.sum, eval_finsetSum, eval_mul, eval_C, eval_sub, eval_pow, eval_X]
  exact lapSum P.support _ _ fun m _ => lapSmul (P.coeff m) (coordPow m)

private lemma opDegree {P : ℝ[X]} (hP : 1 ≤ P.natDegree) :
    (hypPolyOp P).natDegree = P.natDegree + 1 := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hP
  set d := P.natDegree
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    simp only [hypPolyOp, Polynomial.sum, finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro m hm
    have hm_le : m ≤ d := le_natDegree_of_mem_supp m hm
    have h1 : k ≠ m := by omega
    have h2 : k ≠ m + 1 := by omega
    simp only [coeff_C_mul, coeff_sub, coeff_X_pow, h1, h2, if_false, mul_zero, sub_zero]
  · apply le_natDegree_of_ne_zero
    simp only [hypPolyOp, Polynomial.sum, finsetSum_coeff]
    rw [Finset.sum_eq_single d]
    · have h1 : d + 1 ≠ d := by omega
      have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc : P.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hP0
      simp only [coeff_C_mul, coeff_sub, coeff_X_pow, h1, if_false, if_true, mul_zero,
        mul_one, zero_sub]
      exact mul_ne_zero hc (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd)))
    · intro m hm hmd
      have hm_le : m ≤ d := le_natDegree_of_mem_supp m hm
      have h1 : d + 1 ≠ m := by omega
      have h2 : d + 1 ≠ m + 1 := by omega
      simp only [coeff_C_mul, coeff_sub, coeff_X_pow, h1, h2, if_false, mul_zero, sub_zero]
    · exact fun h => (h (natDegree_mem_support_of_nonzero hP0)).elim

private lemma iterateDegree (s : ℕ) (hs : 1 ≤ s) (n : ℕ) :
    (hypPolyOp^[n] (X ^ s : ℝ[X])).natDegree = s + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', opDegree (by omega), ih]
    rfl

private lemma opEvalNeZero {s : ℕ} (hs : 1 ≤ s) {Q : ℝ[X]} (hQ : Q ≠ 0) :
    evalPolyOnHypOp Q (X ^ s) ≠ 0 := by
  set N := Q.natDegree
  have hcoeff : (evalPolyOnHypOp Q (X ^ s)).coeff (s + N) ≠ 0 := by
    simp only [evalPolyOnHypOp, Polynomial.sum, finsetSum_coeff]
    rw [Finset.sum_eq_single N]
    · rw [coeff_C_mul]
      apply mul_ne_zero (leadingCoeff_ne_zero.mpr hQ)
      have hdeg := iterateDegree s hs N
      rw [← hdeg]
      apply leadingCoeff_ne_zero.mpr
      intro h
      rw [h, natDegree_zero] at hdeg
      omega
    · intro n hn hne
      have hn_le : n ≤ N := le_natDegree_of_mem_supp n hn
      have h0 := coeff_eq_zero_of_natDegree_lt
        (p := hypPolyOp^[n] (X ^ s : ℝ[X])) (n := s + N) (by rw [iterateDegree s hs n]; omega)
      simp [coeff_C_mul, h0]
    · exact fun h => (h (natDegree_mem_support_of_nonzero hQ)).elim
  exact fun h => hcoeff (by rw [h, coeff_zero])

private lemma coordEvalNeZero {R : ℝ[X]} (hR : R ≠ 0) :
    ∃ x y : ℝ, 0 < y ∧ R.eval (hypCoord x y) ≠ 0 := by
  by_contra! h
  let f : ℕ → ℝ := fun k => hypCoord (k : ℝ) 1
  have hf : Function.Injective f := by
    intro a b hab
    simp only [f, hypCoord, one_pow, one_div, inv_inj, add_left_inj] at hab
    exact_mod_cast (sq_eq_sq₀ (Nat.cast_nonneg a) (Nat.cast_nonneg b)).mp hab
  apply hR
  apply eq_zero_of_infinite_isRoot
  apply (infinite_range_of_injective hf).mono
  rintro _ ⟨k, rfl⟩
  exact h k 1 zero_lt_one

private noncomputable def spectralPoly {N : ℕ} (lam : Fin N → ℝ) : ℝ[X] :=
  ∏ j : Fin N, (X - C (lam j))

private lemma spectralMonic {N : ℕ} (lam : Fin N → ℝ) : (spectralPoly lam).Monic :=
  monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (lam j)

private lemma spectralEval {N : ℕ} (lam : Fin N → ℝ) (j : Fin N) :
    (spectralPoly lam).eval (lam j) = 0 := by
  rw [spectralPoly, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

private lemma noExpansion (s : ℕ) (hs : 1 ≤ s) :
    ¬ ∃ (N : ℕ) (φ : Fin N → ℝ → ℝ → ℝ) (lam c : Fin N → ℝ),
      (∀ j : Fin N, HasHypLaplacian (φ j) (fun x y => lam j * φ j x y)) ∧
      (∀ x y : ℝ, 0 < y →
        hypEigen1 s x y * hypEigen2 s x y = ∑ j : Fin N, c j * φ j x y) := by
  rintro ⟨N, φ, lam, c, hφ, h⟩
  have hiter (n : ℕ) : ∀ x y : ℝ, 0 < y →
      (hypPolyOp^[n] (X ^ s : ℝ[X])).eval (hypCoord x y) =
        ∑ j : Fin N, c j * lam j ^ n * φ j x y := by
    induction n with
    | zero =>
      intro x y hy
      simp only [Function.iterate_zero_apply, eval_pow, eval_X, pow_zero, mul_one]
      rw [← h x y hy, hypEigen1, hypEigen2, ← mul_pow, hypCoord]
      congr 1
      ring
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hL : HasHypLaplacian (fun x y => ∑ j : Fin N, c j * lam j ^ n * φ j x y)
          (fun x y => ∑ j : Fin N, c j * lam j ^ (n + 1) * φ j x y) := by
        refine lapCongr (lapSum Finset.univ _ _ fun j _ => lapSmul (c j * lam j ^ n) (hφ j)) ?_
        intro x y _
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ]
        ring
      exact lapUnique (lapPoly _) hL ih
  let Q := spectralPoly lam
  obtain ⟨x, y, hy, hx⟩ := coordEvalNeZero (opEvalNeZero hs (spectralMonic lam).ne_zero)
  apply hx
  change (evalPolyOnHypOp Q (X ^ s)).eval (hypCoord x y) = 0
  simp only [evalPolyOnHypOp, Polynomial.sum, eval_finsetSum, eval_mul, eval_C,
    hiter _ x y hy, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  calc
    _ = Q.eval (lam j) * (c j * φ j x y) := by
      rw [eval_eq_sum, Polynomial.sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ => by ring
    _ = 0 := by rw [spectralEval, zero_mul]

private lemma torusLap (m n : ℤ) (x y : ℝ) :
    ∃ ux uy uxx uyy : ℝ → ℝ → ℝ,
      (∀ a b : ℝ,
        HasDerivAt (fun t => torusMode m n t b) (ux a b) a ∧
        HasDerivAt (fun t => ux t b) (uxx a b) a ∧
        HasDerivAt (fun t => torusMode m n a t) (uy a b) b ∧
        HasDerivAt (fun t => uy a t) (uyy a b) b) ∧
      -(uxx x y + uyy x y) =
        ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * torusMode m n x y := by
  let θ (a b : ℝ) := (m : ℝ) * a + (n : ℝ) * b
  refine ⟨fun a b => -(m : ℝ) * Real.sin (θ a b),
    fun a b => -(n : ℝ) * Real.sin (θ a b),
    fun a b => -(m : ℝ) ^ 2 * Real.cos (θ a b),
    fun a b => -(n : ℝ) ^ 2 * Real.cos (θ a b), ?_, ?_⟩
  · intro a b
    have hx : HasDerivAt (fun t => θ t b) (m : ℝ) a := by
      simpa [θ] using ((hasDerivAt_id a).const_mul (m : ℝ)).fun_add
        (hasDerivAt_const a ((n : ℝ) * b))
    have hy : HasDerivAt (fun t => θ a t) (n : ℝ) b := by
      simpa [θ] using (hasDerivAt_const b ((m : ℝ) * a)).fun_add
        ((hasDerivAt_id b).const_mul (n : ℝ))
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ((Real.hasDerivAt_cos _).comp a hx).congr_deriv (by ring)
    · exact (((Real.hasDerivAt_sin _).comp a hx).const_mul (-(m : ℝ))).congr_deriv (by ring)
    · exact ((Real.hasDerivAt_cos _).comp b hy).congr_deriv (by ring)
    · exact (((Real.hasDerivAt_sin _).comp b hy).const_mul (-(n : ℝ))).congr_deriv (by ring)
  · simp only [torusMode, θ]
    ring

private lemma torusMul (m₁ n₁ m₂ n₂ : ℤ) (x y : ℝ) :
    torusMode m₁ n₁ x y * torusMode m₂ n₂ x y =
      (1 / 2 : ℝ) * torusMode (m₁ + m₂) (n₁ + n₂) x y +
        (1 / 2 : ℝ) * torusMode (m₁ - m₂) (n₁ - n₂) x y := by
  simp only [torusMode, Int.cast_add, Int.cast_sub]
  have h := Real.two_mul_cos_mul_cos ((m₁ : ℝ) * x + (n₁ : ℝ) * y)
    ((m₂ : ℝ) * x + (n₂ : ℝ) * y)
  have ha : ((m₁ : ℝ) + (m₂ : ℝ)) * x + ((n₁ : ℝ) + (n₂ : ℝ)) * y =
      ((m₁ : ℝ) * x + (n₁ : ℝ) * y) + ((m₂ : ℝ) * x + (n₂ : ℝ) * y) := by ring
  have hs : ((m₁ : ℝ) - (m₂ : ℝ)) * x + ((n₁ : ℝ) - (n₂ : ℝ)) * y =
      ((m₁ : ℝ) * x + (n₁ : ℝ) * y) - ((m₂ : ℝ) * x + (n₂ : ℝ) * y) := by ring
  rw [ha, hs]
  linarith

private lemma spanDegrees (d : ℕ) (P : Fin (d + 1) → ℝ[X])
    (hP : ∀ l, P l ≠ 0 ∧ (P l).natDegree = (l : ℕ)) :
    ∀ (k : ℕ) (hk : k ≤ d) (Q : ℝ[X]), Q.natDegree ≤ k →
      ∃ c : Fin (k + 1) → ℝ,
        Q = ∑ l : Fin (k + 1), C (c l) * P ⟨(l : ℕ), by have := l.isLt; omega⟩ := by
  intro k
  induction k with
  | zero =>
    intro hk Q hQ
    let j : Fin (d + 1) := ⟨0, by omega⟩
    have hdeg : (P j).natDegree = 0 := (hP j).2
    have hj : (P j).coeff 0 ≠ 0 := by
      rw [← hdeg]
      exact leadingCoeff_ne_zero.mpr (hP j).1
    refine ⟨fun _ => Q.coeff 0 / (P j).coeff 0, ?_⟩
    rw [Fin.sum_univ_one]
    change Q = C (Q.coeff 0 / (P j).coeff 0) * P j
    calc
      Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hQ)
      _ = C (Q.coeff 0 / (P j).coeff 0) * C ((P j).coeff 0) := by
        rw [← C_mul, div_mul_cancel₀ _ hj]
      _ = _ := congrArg (fun p => C (Q.coeff 0 / (P j).coeff 0) * p)
        (eq_C_of_natDegree_eq_zero hdeg).symm
  | succ k ih =>
    intro hk Q hQ
    let j : Fin (d + 1) := ⟨k + 1, by omega⟩
    have hdeg : (P j).natDegree = k + 1 := (hP j).2
    have hj : (P j).coeff (k + 1) ≠ 0 := by
      rw [← hdeg]
      exact leadingCoeff_ne_zero.mpr (hP j).1
    let a := Q.coeff (k + 1) / (P j).coeff (k + 1)
    let R := Q - C a * P j
    have hcoeff : R.coeff (k + 1) = 0 := by
      simp only [R, coeff_sub, coeff_C_mul, a, div_mul_cancel₀ _ hj, sub_self]
    have hle : R.natDegree ≤ k + 1 := by
      refine (natDegree_sub_le _ _).trans (max_le hQ ?_)
      exact (natDegree_C_mul_le _ _).trans hdeg.le
    have hR : R.natDegree ≤ k := by
      by_contra! h
      have he : R.natDegree = k + 1 := by omega
      have hR0 : R ≠ 0 := by
        intro hz
        rw [hz, natDegree_zero] at h
        omega
      exact (leadingCoeff_ne_zero.mpr hR0) (by change R.coeff R.natDegree = 0; rw [he, hcoeff])
    obtain ⟨c, hc⟩ := ih (by omega) R hR
    refine ⟨Fin.snoc c a, ?_⟩
    rw [Fin.sum_univ_castSucc]
    have hsum : (∑ i : Fin (k + 1), C ((Fin.snoc c a : Fin (k + 2) → ℝ) i.castSucc) *
        P ⟨(i.castSucc : ℕ), by have := i.castSucc.isLt; omega⟩) = R := by
      rw [hc]
      exact Finset.sum_congr rfl fun i _ => by simp [Fin.snoc_castSucc]
    rw [hsum, Fin.snoc_last]
    change Q = Q - C a * P j + C a * P j
    exact (sub_add_cancel _ _).symm

private lemma annulEigenSum {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V) (N : ℕ) (φ : Fin N → V) (lam c : Fin N → ℝ)
    (hT : ∀ j, T (φ j) = lam j • φ j) :
    ∃ Q : ℝ[X], Q.Monic ∧ Q ≠ 0 ∧ evalOpPoly Q T (∑ j : Fin N, c j • φ j) = 0 := by
  let Q := spectralPoly lam
  have h_monic : Q.Monic := spectralMonic lam
  have hiter (n : ℕ) : T^[n] (∑ j : Fin N, c j • φ j) =
      ∑ j : Fin N, (c j * lam j ^ n) • φ j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hT j, smul_smul, pow_succ, mul_assoc]
  refine ⟨Q, h_monic, h_monic.ne_zero, ?_⟩
  simp only [evalOpPoly, Polynomial.sum, hiter, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  calc
    _ = Q.eval (lam j) • (c j • φ j) := by
      rw [eval_eq_sum, Polynomial.sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [smul_smul, smul_smul]
      congr 1
      ring
    _ = 0 := by rw [spectralEval, zero_smul]

end OMA.S_mo_401421.Sol

open OMA.S_mo_401421.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_401421.main := by
  refine ⟨fun s => ⟨eigen1 s, eigen2 s⟩, lapPoly, iterateDegree, ?_,
    noExpansion, torusLap, torusMul, ?_, ?_⟩
  · intro s hs Q hQ
    exact coordEvalNeZero (opEvalNeZero hs hQ)
  · intro d P l₁ l₂ hP _ hdeg
    refine spanDegrees d P hP ((l₁ : ℕ) + (l₂ : ℕ)) hdeg (P l₁ * P l₂) ?_
    exact Polynomial.natDegree_mul_le.trans (by rw [(hP l₁).2, (hP l₂).2])
  · intro V _ _ T N φ lam c hT
    exact annulEigenSum T N φ lam c hT
