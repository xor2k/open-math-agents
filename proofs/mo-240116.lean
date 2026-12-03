import OMAStatements.S_mo_240116

open OMA.S_mo_240116
open Matrix Polynomial
open scoped BigOperators

namespace OMA.MO240116

private lemma feasible_bddAbove {V : Type} [Fintype V] (G : SimpleGraph V) :
    BddAbove (feasibleValues G) := by
  classical
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro r ⟨X, hX, htrace, -, rfl⟩
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  have htrace' : ∑ k : Fin m, ∑ i : V, (v k i) ^ 2 = 1 := by
    rw [Matrix.trace_sum] at htrace
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, star_trivial, pow_two] using htrace
  calc
    _ = ∑ k : Fin m, (∑ i : V, v k i) ^ 2 := by
      simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, star_trivial]
      calc
        _ = ∑ i : V, ∑ k : Fin m, ∑ j : V, v k i * v k j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin m, ∑ i : V, ∑ j : V, v k i * v k j := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro k _
          rw [pow_two, Finset.sum_mul]
          simp only [Finset.mul_sum]
    _ ≤ ∑ k : Fin m, (Fintype.card V : ℝ) * ∑ i : V, (v k i) ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      simpa only [Finset.card_univ] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := v k))
    _ = _ := by rw [← Finset.mul_sum, htrace', mul_one]

/-- The binary cube for David Roberson's Cayley graph in the answer to
https://mathoverflow.net/a/243306. The connection vectors have weight eight. -/
private abbrev Cube (n : ℕ) := Fin n → ZMod 2

private def weight {n : ℕ} (x : Cube n) : ℕ := ∑ i, (x i).val

private lemma weight_zero (n : ℕ) : weight (0 : Cube n) = 0 := by
  simp [weight]

private lemma cube_add_self {n : ℕ} (x : Cube n) : x + x = 0 := by
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  funext i
  exact h (x i)

private def graph : SimpleGraph (Cube 11) where
  Adj x y := weight (x + y) = 8
  symm := ⟨by intro x y h; simpa only [add_comm y x] using h⟩
  loopless := ⟨by intro x; simp [cube_add_self, weight_zero]⟩

private lemma graph_cliqueFree : graph.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  change weight (a + b) = 8 at hab
  change weight (a + c) = 8 at hac
  change weight (b + c) = 8 at hbc
  have hcoordinate : ∀ x y z : ZMod 2,
      (x + y).val + (x + z).val + (y + z).val ≤ 2 := by decide
  have hsum : weight (a + b) + weight (a + c) + weight (b + c) ≤ 22 := by
    simp only [weight, ← Finset.sum_add_distrib, Pi.add_apply]
    exact (Finset.sum_le_sum fun i _ => hcoordinate (a i) (b i) (c i)).trans
      (by simp)
  omega

private def sign (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

private def character {n : ℕ} (s x : Cube n) : ℤ := ∏ i, sign (s i * x i)

private lemma character_zero {n : ℕ} (s : Cube n) : character s 0 = 1 := by
  simp [character, sign]

private lemma zero_character {n : ℕ} (x : Cube n) : character 0 x = 1 := by
  simp [character, sign]

private lemma character_add {n : ℕ} (s x y : Cube n) :
    character s (x + y) = character s x * character s y := by
  have h : ∀ a b c : ZMod 2, sign (a * (b + c)) = sign (a * b) * sign (a * c) := by decide
  simp only [character, Pi.add_apply, h, Finset.prod_mul_distrib]

private lemma character_sum {n : ℕ} (x : Cube n) :
    ∑ s : Cube n, character s x = if x = 0 then (Fintype.card (Cube n) : ℤ) else 0 := by
  classical
  by_cases hx : x = 0
  · simp [hx, character_zero]
  · rw [if_neg hx]
    have hcoordinate : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    obtain ⟨i, hi⟩ := hcoordinate
    unfold character
    rw [← Fintype.prod_sum (fun (i : Fin n) (a : ZMod 2) => sign (a * x i))]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have h : ∀ a : ZMod 2, a ≠ 0 → ∑ b : ZMod 2, sign (b * a) = 0 := by
      decide
    exact h (x i) hi

private lemma weight_eq_card {n : ℕ} (s : Cube n) :
    weight s = (Finset.univ.filter fun i => s i ≠ 0).card := by
  have h : ∀ a : ZMod 2, a.val = if a ≠ 0 then 1 else 0 := by decide
  rw [weight, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => h (s i)

private lemma weight_le {n : ℕ} (s : Cube n) : weight s ≤ n := by
  rw [weight_eq_card]
  calc
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

/-- The coefficients are the sums of a character on the Hamming spheres. -/
private lemma generating_polynomial {n : ℕ} (s : Cube n) :
    ∑ x : Cube n, C (character s x) * X ^ weight x =
      (1 + X) ^ (n - weight s) * (1 - X) ^ weight s := by
  let factor (i : Fin n) (a : ZMod 2) : Polynomial ℤ :=
    C (sign (s i * a)) * X ^ a.val
  have hzero : (Finset.univ.filter fun i => s i = 0).card = n - weight s := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun i => s i = 0)
    rw [← weight_eq_card s, Finset.card_univ, Fintype.card_fin] at h
    omega
  calc
    _ = ∑ x : Cube n, ∏ i, factor i (x i) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [factor, character, weight, map_prod, ← Finset.prod_pow_eq_pow_sum,
        Finset.prod_mul_distrib]
    _ = ∏ i, ∑ a : ZMod 2, factor i a := (Fintype.prod_sum factor).symm
    _ = ∏ i, (1 + C (sign (s i)) * X) := by
      apply Finset.prod_congr rfl
      intro i _
      change (∑ a : Fin 2, factor i a) = _
      rw [Fin.sum_univ_two]
      change C (sign (s i * 0)) * X ^ 0 + C (sign (s i * 1)) * X ^ 1 = _
      simp [sign]
    _ = _ := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => s i = 0)]
      congr 1
      · rw [← hzero, ← Finset.prod_const]
        apply Finset.prod_congr rfl
        intro i hi
        simp [sign, (Finset.mem_filter.mp hi).2]
      · rw [weight_eq_card, ← Finset.prod_const]
        apply Finset.prod_congr rfl
        intro i hi
        simp [sign, (Finset.mem_filter.mp hi).2, sub_eq_add_neg]

private def eigenvalue (s : Cube 11) : ℤ :=
  ∑ x : Cube 11, if weight x = 8 then character s x else 0

private lemma eigenvalue_eq_coefficient (s : Cube 11) :
    eigenvalue s = ((1 + X) ^ (11 - weight s) * (1 - X) ^ weight s : Polynomial ℤ).coeff 8 := by
  rw [← generating_polynomial]
  simp only [Polynomial.finsetSum_coeff, eigenvalue, coeff_C_mul_X_pow]
  exact Finset.sum_congr rfl fun x _ => if_congr eq_comm rfl rfl

private lemma coeff_one_sub_X_pow (n k : ℕ) :
    ((1 - X : Polynomial ℤ) ^ n).coeff k = (-1) ^ k * (n.choose k : ℤ) := by
  have h : (1 - X : Polynomial ℤ) ^ n =
      ((1 + X : Polynomial ℤ) ^ n).comp (C (-1) * X) := by
    simp [sub_eq_add_neg]
  rw [h, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_one_add_X_pow, mul_comm]

private def eigenvalueByWeight (w : ℕ) : ℤ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (8 : ℕ),
    ((11 - w).choose p.1 : ℤ) * ((-1) ^ p.2 * (w.choose p.2 : ℤ))

private lemma eigenvalue_eq (s : Cube 11) : eigenvalue s = eigenvalueByWeight (weight s) := by
  rw [eigenvalue_eq_coefficient, Polynomial.coeff_mul]
  simp only [Polynomial.coeff_one_add_X_pow, coeff_one_sub_X_pow, eigenvalueByWeight]

private lemma eigenvalue_ge (s : Cube 11) : -75 ≤ eigenvalue s := by
  have h : ∀ w : Fin 12, -75 ≤ eigenvalueByWeight w := by decide
  exact (eigenvalue_eq s).symm ▸ h ⟨weight s, Nat.lt_succ_of_le (weight_le s)⟩

private lemma eigenvalue_zero : eigenvalue (0 : Cube 11) = 165 := by
  rw [eigenvalue_eq_coefficient, weight_zero]
  norm_num [Polynomial.coeff_one_add_X_pow, Nat.choose]

private lemma cube_card : Fintype.card (Cube 11) = 2048 := by
  norm_num [Cube, Fintype.card_fun]

private lemma cube_add_eq_zero_iff {n : ℕ} (x y : Cube n) : x + y = 0 ↔ y = x := by
  rw [← cube_add_self x, add_left_cancel_iff]

private def fourier {n : ℕ} (f : Cube n → ℤ) (s : Cube n) : ℤ :=
  ∑ z : Cube n, character s z * f z

/-- Fourier inversion in the unnormalized character basis of the binary cube. -/
private lemma fourier_inversion {n : ℕ} (f : Cube n → ℤ) (x : Cube n) :
    ∑ s : Cube n, character s x * fourier f s = (Fintype.card (Cube n) : ℤ) * f x := by
  classical
  calc
    _ = ∑ s : Cube n, ∑ z : Cube n, character s (x + z) * f z := by
      simp only [fourier, Finset.mul_sum, character_add, mul_assoc]
    _ = ∑ z : Cube n, (∑ s : Cube n, character s (x + z)) * f z := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      simp [character_sum, cube_add_eq_zero_iff, ite_mul]

private def kernel (z : Cube 11) : ℤ :=
  (if z = 0 then 75 else 0) + if weight z = 8 then 1 else 0

private lemma kernel_zero : kernel 0 = 75 := by
  simp [kernel, weight_zero]

private lemma fourier_kernel (s : Cube 11) : fourier kernel s = 75 + eigenvalue s := by
  classical
  simp only [fourier, kernel, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, character_zero, one_mul, eigenvalue, mul_one]

private lemma kernel_sum : ∑ z : Cube 11, kernel z = 240 := by
  calc
    _ = fourier kernel 0 := by simp [fourier, zero_character]
    _ = _ := by rw [fourier_kernel, eigenvalue_zero]; decide

/-- The adjacency matrix shifted by 75 times the identity, normalized to trace one. -/
private noncomputable def certificate : Matrix (Cube 11) (Cube 11) ℝ :=
  fun x y => (kernel (x + y) : ℝ) / (75 * 2048)

private lemma certificate_posSemidef : certificate.PosSemidef := by
  classical
  let H : Matrix (Cube 11) (Cube 11) ℝ := fun s x => (character s x : ℝ)
  let d : Cube 11 → ℝ := fun s => (fourier kernel s : ℝ)
  have hd : (diagonal d).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro s
    have hs : 0 ≤ fourier kernel s := by
      rw [fourier_kernel]
      linarith [eigenvalue_ge s]
    change 0 ≤ (fourier kernel s : ℝ)
    exact_mod_cast hs
  have hGram : Hᴴ * diagonal d * H = (2048 * (75 * 2048) : ℝ) • certificate := by
    ext x y
    rw [Matrix.mul_apply, Matrix.smul_apply]
    simp only [Matrix.mul_diagonal]
    change ∑ s : Cube 11, ((character s x : ℝ) * (fourier kernel s : ℝ)) *
      (character s y : ℝ) = _
    calc
      _ = ∑ s : Cube 11, ((character s (x + y) * fourier kernel s : ℤ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [character_add]
        push_cast
        ring
      _ = ((2048 * kernel (x + y) : ℤ) : ℝ) := by
        rw [← Int.cast_sum, fourier_inversion, cube_card]
        rfl
      _ = _ := by
        simp only [certificate, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
        ring
  have h := (hd.conjTranspose_mul_mul_same H).smul
    (a := (1 / (2048 * (75 * 2048)) : ℝ)) (by norm_num)
  have hscale : (1 / (2048 * (75 * 2048)) : ℝ) * (2048 * (75 * 2048)) = 1 := by
    norm_num
  rwa [hGram, smul_smul, hscale, one_smul] at h

private lemma certificate_trace : certificate.trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, certificate, cube_add_self,
    kernel_zero, Int.cast_ofNat, Finset.sum_const, Finset.card_univ, cube_card, nsmul_eq_mul]
  norm_num

private lemma certificate_sum : ∑ x, ∑ y, certificate x y = (16 / 5 : ℝ) := by
  have hrow (x : Cube 11) : ∑ y, certificate x y = (240 / (75 * 2048) : ℝ) := by
    calc
      _ = ∑ z : Cube 11, (kernel z : ℝ) / (75 * 2048) :=
        Equiv.sum_comp (Equiv.addLeft x) _
      _ = _ := by
        rw [← Finset.sum_div, ← Int.cast_sum, kernel_sum]
        rfl
  simp only [hrow, Finset.sum_const, Finset.card_univ, cube_card, nsmul_eq_mul]
  norm_num

private lemma certificate_feasible : (16 / 5 : ℝ) ∈ feasibleValues graphᶜ := by
  refine ⟨certificate, certificate_posSemidef, certificate_trace, ?_, certificate_sum.symm⟩
  intro x y h
  obtain ⟨hxy, hnot⟩ := (SimpleGraph.compl_adj graph x y).mp h
  have hn : x + y ≠ 0 := fun hz => hxy ((cube_add_eq_zero_iff x y).mp hz).symm
  change weight (x + y) ≠ 8 at hnot
  simp [certificate, kernel, hn, hnot]

end OMA.MO240116

open OMA.MO240116 in
theorem OMA.solution : type_of% @OMA.S_mo_240116.main := by
  refine ⟨Cube 11, inferInstance, graph, ?_, graph_cliqueFree, ?_⟩
  · rw [cube_card]
    norm_num
  · exact (show (3 : ℝ) < 16 / 5 by norm_num).trans_le
      (le_csSup (feasible_bddAbove _) certificate_feasible)
