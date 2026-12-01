import OMAStatements.S_mo_122056
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecificLimits.Normed

open Filter
open scoped BigOperators InnerProductSpace Topology

private lemma expect_cons {ι : Type*} [Fintype ι] {n : ℕ} (f : (Fin (n + 1) → ι) → ℝ) :
    (𝔼 t, f t) = 𝔼 s : Fin n → ι, 𝔼 a : ι, f (Fin.cons a s) := by
  calc
    (𝔼 t, f t) = 𝔼 p : ι × (Fin n → ι), f (Fin.cons p.1 p.2) :=
      (Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (n + 1) => ι) _ _ (fun _ => rfl)).symm
    _ = 𝔼 a : ι, 𝔼 s : Fin n → ι, f (Fin.cons a s) := by
      rw [← Finset.expect_product', Finset.univ_product_univ]
    _ = _ := Finset.expect_comm _ _ _

private lemma expect_signed_add {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : ι → ℝ) (he : ∀ a, e a = 1 ∨ e a = -1) (hz : (𝔼 a, e a) = 0)
    (y : ℝ) (f : ℝ → ℝ) :
    (𝔼 a, f (e a + y)) = (f (1 + y) + f (-1 + y)) / 2 := by
  have h (a : ι) : f (e a + y) =
      (f (1 + y) + f (-1 + y)) / 2 + ((f (1 + y) - f (-1 + y)) / 2) * e a := by
    rcases he a with h | h <;> rw [h] <;> ring
  simp only [h, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect,
    hz, mul_zero, add_zero]

private lemma sign_moments {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : ι → ℝ) (he : ∀ a, e a = 1 ∨ e a = -1) (hz : (𝔼 a, e a) = 0)
    (m : ℕ) :
    (𝔼 t : Fin m → ι, (∑ i, e (t i)) ^ 2) = (m : ℝ) ∧
    (𝔼 t : Fin m → ι, (∑ i, e (t i)) ^ 4) = 3 * (m : ℝ) ^ 2 - 2 * m ∧
    (𝔼 t : Fin m → ι, (∑ i, e (t i)) ^ 6) =
      15 * (m : ℝ) ^ 3 - 30 * (m : ℝ) ^ 2 + 16 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 (y : ℝ) : (𝔼 a, (e a + y) ^ 2) = y ^ 2 + 1 := by
      rw [expect_signed_add e he hz y (fun x => x ^ 2)]
      ring
    have h4 (y : ℝ) : (𝔼 a, (e a + y) ^ 4) = y ^ 4 + 6 * y ^ 2 + 1 := by
      rw [expect_signed_add e he hz y (fun x => x ^ 4)]
      ring
    have h6 (y : ℝ) : (𝔼 a, (e a + y) ^ 6) = y ^ 6 + 15 * y ^ 4 + 15 * y ^ 2 + 1 := by
      rw [expect_signed_add e he hz y (fun x => x ^ 6)]
      ring
    simp only [Nat.cast_succ, expect_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      h2, h4, h6, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect,
      ih.1, ih.2.1, ih.2.2]
    exact ⟨trivial, by ring, by ring⟩

/-- The sixth moment controls the contribution from large values to the squared deviation. -/
private lemma normalized_deviation (r : ℝ) (hr : 0 ≤ r) :
    (r ^ 2 - 1) ^ 2 ≤ 121 * (r - 1) ^ 2 + r ^ 6 / 100 := by
  by_cases h : r ≤ 10
  · have hs : (r + 1) ^ 2 ≤ 121 := by
      calc
        _ ≤ (11 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = _ := by norm_num
    calc
      _ = (r + 1) ^ 2 * (r - 1) ^ 2 := by ring
      _ ≤ 121 * (r - 1) ^ 2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hrs : 100 ≤ r ^ 2 := by nlinarith [sq_nonneg (r - 10)]
    calc
      _ ≤ (r ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      _ ≤ r ^ 6 / 100 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).2
        calc
          _ ≤ (r ^ 2) ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_left hrs (by positivity)
          _ = _ := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

private lemma expect_abs_sign_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : ι → ℝ) (he : ∀ a, e a = 1 ∨ e a = -1) (hz : (𝔼 a, e a) = 0)
    {m : ℕ} (hm : 2 ≤ m) :
    (𝔼 t : Fin m → ι, |∑ i, e (t i)|) ≤ (1 - 1 / 400) * Real.sqrt (m : ℝ) := by
  let s := Real.sqrt (m : ℝ)
  let S : (Fin m → ι) → ℝ := fun t => ∑ i, e (t i)
  let R : (Fin m → ι) → ℝ := fun t => |S t| / s
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  have hs4 : s ^ 4 = (m : ℝ) ^ 2 := by rw [← hs2]; ring
  have hs6 : s ^ 6 = (m : ℝ) ^ 3 := by rw [← hs2]; ring
  obtain ⟨h2, h4, h6⟩ := sign_moments e he hz m
  change (𝔼 t, S t ^ 2) = _ at h2
  change (𝔼 t, S t ^ 4) = _ at h4
  change (𝔼 t, S t ^ 6) = _ at h6
  have hR2 : (𝔼 t, R t ^ 2) = 1 := by
    simp only [R, div_pow, sq_abs, ← Finset.expect_div, h2, hs2]
    exact div_self (by linarith)
  have hR4 : 2 ≤ (𝔼 t, R t ^ 4) := by
    have hpow (x : ℝ) : |x| ^ 4 = x ^ 4 := (Even.pow_abs (by decide : Even 4) x)
    simp only [R, div_pow, hpow, ← Finset.expect_div, h4, hs4]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ m by positivity) (show (0 : ℝ) ≤ m - 2 by linarith)]
  have hR6 : (𝔼 t, R t ^ 6) ≤ 15 := by
    have hpow (x : ℝ) : |x| ^ 6 = x ^ 6 := (Even.pow_abs (by decide : Even 6) x)
    simp only [R, div_pow, hpow, ← Finset.expect_div, h6, hs6]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ m by positivity) (show (0 : ℝ) ≤ 30 * m - 16 by linarith)]
  have hdeviation := Finset.expect_le_expect (s := (Finset.univ : Finset (Fin m → ι)))
    (fun t _ => normalized_deviation (R t) (by dsimp [R]; positivity))
  have hsq (r : ℝ) : (r ^ 2 - 1) ^ 2 = (r ^ 4 - 2 * r ^ 2) + 1 := by ring
  have hlin (r : ℝ) : (r - 1) ^ 2 = (r ^ 2 - 2 * r) + 1 := by ring
  simp only [hsq, Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.expect_div,
    Finset.expect_sub_distrib, Fintype.expect_const, hR2] at hdeviation
  rw [show (fun t => (R t - 1) ^ 2) = fun t => (R t ^ 2 - 2 * R t) + 1 from
    funext fun t => hlin (R t)] at hdeviation
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
    Fintype.expect_const, hR2] at hdeviation
  have hmean : (𝔼 t, R t) ≤ 1 - 1 / 400 := by linarith
  change (𝔼 t, |S t|) ≤ _
  rw [show (𝔼 t, R t) = (𝔼 t, |S t|) / s from (Finset.expect_div _ _ _).symm] at hmean
  exact (div_le_iff₀ hs).1 hmean

private lemma expect_norm_sum_sq {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ι → E) (hv : ∀ a, ‖v a‖ = 1) (hz : ∑ a, v a = 0) (m : ℕ) :
    (𝔼 t : Fin m → ι, ‖∑ i, v (t i)‖ ^ 2) = (m : ℝ) := by
  have hstep (y : E) : (𝔼 a, ‖v a + y‖ ^ 2) = ‖y‖ ^ 2 + 1 := by
    have hzero : (𝔼 a, ⟪v a, y⟫_ℝ) = 0 := by
      rw [Fintype.expect_eq_sum_div_card, ← sum_inner, hz, inner_zero_left, zero_div]
    simp only [norm_add_sq_real, hv, one_pow, Finset.expect_add_distrib, Fintype.expect_const,
      ← Finset.mul_expect, hzero, mul_zero, add_zero]
    exact add_comm _ _
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Nat.cast_succ, expect_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      hstep, Finset.expect_add_distrib, Fintype.expect_const, ih]

private abbrev Cube (m : ℕ) := Fin (m + 1) → Bool

private def cubeSign (b : Bool) : ℝ := if b then 1 else -1

private lemma cubeSign_inj : Function.Injective cubeSign := by
  intro a b h
  cases a <;> cases b <;> norm_num [cubeSign] at *

private lemma cubeSign_cases (b : Bool) : cubeSign b = 1 ∨ cubeSign b = -1 := by
  cases b <;> simp [cubeSign]

private lemma cubeSign_not (b : Bool) : cubeSign (!b) = -cubeSign b := by
  cases b <;> simp [cubeSign]

private lemma cubeSign_abs (b : Bool) : |cubeSign b| = 1 := by
  cases b <;> simp [cubeSign]

private def flipCube (m : ℕ) : Cube m ≃ Cube m where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

private lemma first_sign_mean (m : ℕ) : (𝔼 x : Cube m, cubeSign (x 0)) = 0 := by
  have he := (flipCube m).sum_comp (fun x => cubeSign (x 0))
  simp only [flipCube, Equiv.coe_fn_mk, cubeSign_not, Finset.sum_neg_distrib] at he
  rw [Fintype.expect_eq_sum_div_card, show (∑ x : Cube m, cubeSign (x 0)) = 0 by linarith,
    zero_div]

/-- The first coordinate dominates while the remaining coordinates distinguish the vertices. -/
private noncomputable def tailWeight (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1) ^ 2

private noncomputable def cubeWeight (m : ℕ) : Fin (m + 1) → ℝ :=
  Fin.cons 1 fun _ => tailWeight m

private noncomputable def rawVertex (m : ℕ) (x : Cube m) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 fun i => cubeWeight m i * cubeSign (x i)

private noncomputable def cubeScale (m : ℕ) : ℝ :=
  (Real.sqrt (1 + (m : ℝ) * tailWeight m ^ 2))⁻¹

private noncomputable def cubeVertex (m : ℕ) (x : Cube m) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  cubeScale m • rawVertex m x

private lemma scale_pos (m : ℕ) : 0 < cubeScale m := by
  unfold cubeScale
  positivity

private lemma scale_le_one (m : ℕ) : cubeScale m ≤ 1 := by
  unfold cubeScale
  apply inv_le_one_of_one_le₀
  simpa only [Real.sqrt_one] using
    Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + (m : ℝ) * tailWeight m ^ 2 from
      le_add_of_nonneg_right (by positivity))

private lemma cubeWeight_pos (m : ℕ) (i : Fin (m + 1)) : 0 < cubeWeight m i := by
  refine Fin.cases ?_ (fun _ => ?_) i
  · exact zero_lt_one
  · change 0 < tailWeight m
    unfold tailWeight
    positivity

private lemma rawVertex_apply (m : ℕ) (x : Cube m) (i : Fin (m + 1)) :
    rawVertex m x i = cubeWeight m i * cubeSign (x i) := rfl

private lemma cubeVertex_unit (m : ℕ) (x : Cube m) : ‖cubeVertex m x‖ = 1 := by
  have hs (b : Bool) : cubeSign b ^ 2 = 1 := by cases b <;> norm_num [cubeSign]
  have hraw : ‖rawVertex m x‖ ^ 2 = 1 + (m : ℝ) * tailWeight m ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [rawVertex_apply, mul_pow, hs, Fin.sum_univ_succ, cubeWeight]
  have hn : ‖rawVertex m x‖ = Real.sqrt (1 + (m : ℝ) * tailWeight m ^ 2) := by
    rw [← hraw, Real.sqrt_sq (norm_nonneg _)]
  rw [cubeVertex, norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos m), hn, cubeScale]
  exact inv_mul_cancel₀ (by positivity)

private lemma cubeVertex_inj (m : ℕ) : Function.Injective (cubeVertex m) := by
  intro x y h
  funext i
  have hi := congrArg (fun (v : EuclideanSpace ℝ (Fin (m + 1))) => v i) h
  simp only [cubeVertex, PiLp.smul_apply, smul_eq_mul, rawVertex_apply] at hi
  exact cubeSign_inj (mul_left_cancel₀ (cubeWeight_pos m i).ne'
    (mul_left_cancel₀ (scale_pos m).ne' hi))

private lemma cubeVertex_sum (m : ℕ) : ∑ x : Cube m, cubeVertex m x = 0 := by
  have hneg (x : Cube m) : cubeVertex m (flipCube m x) = -cubeVertex m x := by
    ext i
    simp [cubeVertex, PiLp.smul_apply, PiLp.neg_apply, rawVertex_apply, flipCube, cubeSign_not]
  have he := (flipCube m).sum_comp (cubeVertex m)
  simp only [hneg, Finset.sum_neg_distrib] at he
  rcases eq_or_ne (∑ x : Cube m, cubeVertex m x) 0 with h | h
  · exact h
  · have htwo : (2 : ℝ) • (∑ x : Cube m, cubeVertex m x) = 0 := by
      rw [two_smul, ← neg_eq_iff_add_eq_zero]
      exact he
    exact False.elim (h ((smul_eq_zero.1 htwo).resolve_left (by norm_num)))

private noncomputable def cubeEmbedding (m : ℕ) :
    Cube m ↪ EuclideanSpace ℝ (Fin (m + 1)) :=
  ⟨cubeVertex m, cubeVertex_inj m⟩

private noncomputable def cubeSet (m : ℕ) : Finset (EuclideanSpace ℝ (Fin (m + 1))) :=
  Finset.univ.map (cubeEmbedding m)

private lemma cubeSet_card (m : ℕ) : (cubeSet m).card = 2 ^ (m + 1) := by
  simp [cubeSet, Cube, Fintype.card_pi]

private lemma cubeSet_unit (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) (hv : v ∈ cubeSet m) :
    ‖v‖ = 1 := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 hv
  exact cubeVertex_unit m x

private lemma cubeSet_sum (m : ℕ) : ∑ v ∈ cubeSet m, v = 0 := by
  rw [cubeSet, Finset.sum_map]
  exact cubeVertex_sum m

private noncomputable def cubeEquiv (m : ℕ) : Cube m ≃ ↥(cubeSet m) :=
  Equiv.ofBijective
    (fun x => ⟨cubeVertex m x, Finset.mem_map.2 ⟨x, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => cubeVertex_inj m (congrArg Subtype.val h), fun v => by
      obtain ⟨x, _, hx⟩ := Finset.mem_map.1 v.property
      exact ⟨x, Subtype.ext hx⟩⟩

private lemma abs_sign_sum_le {ι : Type*} [Fintype ι] (f : ι → Bool) :
    |∑ j, cubeSign (f j)| ≤ (Fintype.card ι : ℝ) := by
  calc
    _ ≤ ∑ j, |cubeSign (f j)| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp [cubeSign_abs]

private lemma tail_sum_bound (m : ℕ) {x : ℝ} (hx : |x| ≤ (m : ℝ)) :
    (tailWeight m * x) ^ 2 ≤ (1 / ((m : ℝ) + 1)) ^ 2 := by
  have hn : 0 < (m : ℝ) + 1 := by positivity
  have hw : 0 ≤ tailWeight m := by unfold tailWeight; positivity
  have h : tailWeight m * |x| ≤ 1 / ((m : ℝ) + 1) := by
    calc
      _ ≤ tailWeight m * m := mul_le_mul_of_nonneg_left hx hw
      _ ≤ _ := by
        unfold tailWeight
        field_simp
        linarith
  rw [← sq_abs, abs_mul, abs_of_nonneg hw]
  exact pow_le_pow_left₀ (mul_nonneg hw (abs_nonneg _)) h 2

private lemma raw_sum_coordinate (m : ℕ) (t : Fin m → Cube m) (i : Fin (m + 1)) :
    (∑ j, rawVertex m (t j)) i = cubeWeight m i * ∑ j, cubeSign (t j i) := by
  calc
    _ = ∑ j, rawVertex m (t j) i :=
      map_sum (PiLp.projₗ (𝕜 := ℝ) (p := 2) (fun _ : Fin (m + 1) => ℝ) i) _ _
    _ = _ := by simp only [rawVertex_apply, Finset.mul_sum]

private lemma cube_sum_length_le (m : ℕ) (t : Fin m → Cube m) :
    ‖∑ j, cubeVertex m (t j)‖ ≤ |∑ j, cubeSign (t j 0)| + 1 := by
  let S := ∑ j, cubeSign (t j 0)
  have hraw : ‖∑ j, rawVertex m (t j)‖ ^ 2 ≤ S ^ 2 + 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp only [raw_sum_coordinate, cubeWeight, Fin.cons_zero, Fin.cons_succ, one_mul, S]
    apply add_le_add_right
    calc
      _ ≤ ∑ _i : Fin m, (1 / ((m : ℝ) + 1)) ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          tail_sum_bound m (by simpa using abs_sign_sum_le (fun j => t j i.succ))
      _ = (m : ℝ) * (1 / ((m : ℝ) + 1)) ^ 2 := by simp
      _ ≤ 1 := by
        rw [div_pow, one_pow, mul_one_div]
        apply (div_le_iff₀ (by positivity)).2
        nlinarith
  have hnorm : ‖∑ j, rawVertex m (t j)‖ ≤ |S| + 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    calc
      _ ≤ S ^ 2 + 1 := hraw
      _ ≤ (|S| + 1) ^ 2 := by nlinarith [sq_abs S, abs_nonneg S]
  calc
    _ = cubeScale m * ‖∑ j, rawVertex m (t j)‖ := by
      simp only [cubeVertex, ← Finset.smul_sum, norm_smul, Real.norm_eq_abs,
        abs_of_pos (scale_pos m)]
    _ ≤ ‖∑ j, rawVertex m (t j)‖ := mul_le_of_le_one_left (norm_nonneg _) (scale_le_one m)
    _ ≤ _ := hnorm

open OMA.S_mo_122056

private lemma uniform_eq {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    expectation f = 𝔼 i, f i :=
  (Fintype.expect_eq_sum_div_card _).symm

private lemma centered_variance {ι : Type*} [Fintype ι] [Nonempty ι] (X : ι → ℝ) :
    (𝔼 i, (X i - (𝔼 j, X j)) ^ 2) = (𝔼 i, X i ^ 2) - (𝔼 j, X j) ^ 2 := by
  let μ := 𝔼 j, X j
  change (𝔼 i, (X i - μ) ^ 2) = (𝔼 i, X i ^ 2) - μ ^ 2
  have h (i : ι) : (X i - μ) ^ 2 = (X i ^ 2 - (2 * μ) * X i) + μ ^ 2 := by ring
  simp only [h, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    ← Finset.mul_expect, Fintype.expect_const]
  change (𝔼 i, X i ^ 2) - (2 * μ) * μ + μ ^ 2 = _
  ring

private lemma cube_variance_lower {m : ℕ} (hm : 2 ≤ m)
    (hlarge : 800 ≤ Real.sqrt (m : ℝ)) :
    1 ≤ lengthVariance m (cubeSet m) / Real.sqrt (m : ℝ) := by
  let s := Real.sqrt (m : ℝ)
  let X : (Fin m → ↥(cubeSet m)) → ℝ := sumLength
  let Y : (Fin m → Cube m) → ℝ := fun t => ‖∑ j, cubeVertex m (t j)‖
  let e : (Fin m → Cube m) ≃ (Fin m → ↥(cubeSet m)) :=
    Equiv.piCongrRight fun _ => cubeEquiv m
  have hx (t : Fin m → Cube m) : Y t = X (e t) := rfl
  have he := Fintype.expect_equiv e Y X hx
  have hvar : lengthVariance m (cubeSet m) = (𝔼 t, Y t ^ 2) - (𝔼 t, Y t) ^ 2 := by
    change expectation (fun t => (X t - expectation X) ^ 2) = _
    simp only [uniform_eq, ← he]
    rw [← centered_variance Y]
    exact (Fintype.expect_equiv e _ _ fun t => by rw [hx]).symm
  have hsecond : (𝔼 t, Y t ^ 2) = (m : ℝ) :=
    expect_norm_sum_sq (cubeVertex m) (cubeVertex_unit m) (cubeVertex_sum m) m
  have hmean : (𝔼 t, Y t) ≤ (1 - 1 / 400) * s + 1 := by
    calc
      _ ≤ (𝔼 t : Fin m → Cube m, (|∑ j, cubeSign (t j 0)| + 1)) :=
        Finset.expect_le_expect fun t _ => cube_sum_length_le m t
      _ ≤ _ := by
        rw [Finset.expect_add_distrib, Fintype.expect_const]
        exact add_le_add (expect_abs_sign_sum (fun x : Cube m => cubeSign (x 0))
          (fun x => cubeSign_cases (x 0)) (first_sign_mean m) hm) le_rfl
  have hmean0 : 0 ≤ (𝔼 t, Y t) := Finset.expect_nonneg fun _ _ => norm_nonneg _
  have hs : 0 < s := lt_of_lt_of_le (by norm_num) hlarge
  have hsq : s ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  have hmean_sq : (𝔼 t, Y t) ^ 2 ≤ (1 - 1 / 800) * (m : ℝ) := by
    calc
      _ ≤ ((1 - 1 / 800) * s) ^ 2 :=
        pow_le_pow_left₀ hmean0 (by linarith) 2
      _ = (1 - 1 / 800 : ℝ) ^ 2 * (m : ℝ) := by rw [mul_pow, hsq]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg m)
  rw [le_div_iff₀ hs, one_mul, hvar, hsecond]
  have hprod : 0 ≤ s * (s - 800) := mul_nonneg hs.le (sub_nonneg.2 hlarge)
  linarith [show s ^ 2 - 800 * s = s * (s - 800) by ring]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_122056.main) := by
  intro h
  have hd : Tendsto (fun m : ℕ => m + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hu : ∀ᶠ m : ℕ in atTop, (∀ v ∈ cubeSet m, ‖v‖ = 1) ∧ ∑ v ∈ cubeSet m, v = 0 :=
    Eventually.of_forall fun m => ⟨cubeSet_unit m, cubeSet_sum m⟩
  have hratio : Tendsto (fun m : ℕ => (m : ℝ) / ((cubeSet m).card : ℝ)) atTop (𝓝 0) := by
    have hdecay := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    simpa [cubeSet_card, pow_succ, Nat.cast_pow, div_div] using hdecay.div_const 2
  have hlim := h (fun m => m + 1) cubeSet hd hu
    ⟨2, 2, by norm_num, le_rfl, Eventually.of_forall fun m => by simp [cubeSet_card]⟩ hratio
  have hs : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlt : ∀ᶠ m : ℕ in atTop, lengthVariance m (cubeSet m) / Real.sqrt (m : ℝ) < 1 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨m, hm, hlarge, hsmall⟩ :=
    ((eventually_ge_atTop (2 : ℕ)).and ((hs.eventually_ge_atTop 800).and hlt)).exists
  exact (not_lt_of_ge (cube_variance_lower hm hlarge)) hsmall
