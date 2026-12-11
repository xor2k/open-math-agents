import OMAStatements.S_mo_425331

open scoped Matrix.Norms.Frobenius
open OMA.S_mo_425331
open Matrix

namespace OMA.PinchingProof

private theorem orthogonal_identities {Q : Block}
    (hQ : Q ∈ orthogonalGroup (Fin 3) ℝ) :
    Q * Q.transpose = 1 ∧ Q.transpose * Q = 1 := by
  constructor
  · simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp hQ
  · simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp hQ

private theorem trace_blocks (A B D C : Block) :
    (fromBlocks A B D C).trace = A.trace + C.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

private noncomputable def energy {n : Type*} [Fintype n] (M : Matrix n n ℝ) : ℝ :=
  (M.transpose * M).trace

private theorem norm_sq {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    ‖M‖ ^ 2 = energy M := by
  rw [frobenius_norm_def, ← Real.rpow_two, ← Real.rpow_mul (by positivity)]
  rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, energy, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, transpose_apply]
  simp only [pow_two]
  rw [Finset.sum_comm]

private theorem energy_blocks (A B D C : Block) :
    energy (fromBlocks A B D C) = energy A + energy B + energy D + energy C := by
  simp only [energy, fromBlocks_transpose, fromBlocks_multiply, trace_blocks, trace_add]
  ring

private theorem energy_transpose (B : Block) : energy B.transpose = energy B := by
  rw [energy, energy, transpose_transpose, trace_mul_comm]

private theorem energy_transform (U V M : Block)
    (hU : U * U.transpose = 1) (hV : V * V.transpose = 1) :
    energy (U.transpose * M * V) = energy M := by
  unfold energy
  simp only [transpose_mul, transpose_transpose]
  have h : V.transpose * (M.transpose * U) * (U.transpose * M * V) =
      V.transpose * (M.transpose * (U * U.transpose) * M) * V := by
    noncomm_ring
  rw [h, hU, mul_one, trace_mul_comm, ← mul_assoc, hV, one_mul]

private theorem energy_diagonal_bound {x : Fin 3 → ℝ} {D : ℝ}
    (hD : 0 ≤ D) (hx : ∀ i, |x i| ≤ D) :
    energy (diagonal x) ≤ 3 * D ^ 2 := by
  rw [energy, diagonal_transpose, diagonal_mul_diagonal', trace_diagonal]
  simp only [Pi.mul_apply, ← pow_two]
  calc
    ∑ i, x i ^ 2 ≤ ∑ _i : Fin 3, D ^ 2 := by
      exact Finset.sum_le_sum fun i _ =>
        by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (x i)) hD).mpr (hx i)
    _ = _ := by norm_num

private theorem eigen_bounds {A Q : Block} {a : Fin 3 → ℝ}
    (hA : A.PosSemidef) (ha : Monotone a) (hQ : Q * Q.transpose = 1)
    (hd : Q.transpose * A * Q = diagonal a) :
    0 ≤ a 0 ∧ a 0 ≤ A.trace ∧
      ∀ i, |a i - A.trace / 3| ≤ a 2 - a 0 := by
  have hp := hA.conjTranspose_mul_mul_same Q
  rw [conjTranspose_eq_transpose_of_trivial, hd] at hp
  have h0 : 0 ≤ a 0 := by simpa using hp.diag_nonneg (i := 0)
  have hlo (i : Fin 3) : a 0 ≤ a i := ha (Fin.zero_le i)
  have hhi (i : Fin 3) : a i ≤ a 2 := ha (by omega)
  have ht := congrArg Matrix.trace hd
  rw [trace_mul_comm (Q.transpose * A) Q, ← mul_assoc, hQ, one_mul,
    trace_diagonal, Fin.sum_univ_three] at ht
  refine ⟨h0, by linarith [hlo 1, hlo 2], fun i => abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hlo i, hhi 0, hhi 1]
  · linarith [hhi i, hlo 1, hlo 2]

private theorem centered_diag {A Q : Block} {a : Fin 3 → ℝ}
    (hQ : Q.transpose * Q = 1) (hd : Q.transpose * A * Q = diagonal a)
    (m : ℝ) :
    Q.transpose * (A - m • (1 : Block)) * Q = diagonal (fun i => a i - m) := by
  rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hQ, hd]
  rw [← diagonal_sub]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [Matrix.diagonal, hij]

private theorem sublinear {k p d : ℝ} (hk : 0 < k) (hp : 0 ≤ p) (hp' : p < 1)
    (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → k * t ^ p ≤ d * t + C := by
  let T : ℝ := (k / d) ^ (1 - p)⁻¹
  have hT : 0 < T := Real.rpow_pos_of_pos (div_pos hk hd) _
  have hTp : T ^ (1 - p) = k / d := by
    dsimp [T]
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith : 1 - p ≠ 0),
      Real.rpow_one]
  refine ⟨k * T ^ p, by positivity, fun t ht => ?_⟩
  by_cases h : t ≤ T
  · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht h hp) hk.le).trans
      (le_add_of_nonneg_left (mul_nonneg hd.le ht))
  · have ht' : 0 < t := hT.trans (lt_of_not_ge h)
    have h₁ := Real.rpow_le_rpow hT.le (le_of_not_ge h) (by linarith : 0 ≤ 1 - p)
    rw [hTp, div_le_iff₀ hd] at h₁
    have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg ht p)
    have h₃ : t ^ (1 - p) * t ^ p = t := by
      rw [← Real.rpow_add ht', sub_add_cancel, Real.rpow_one]
    calc
      k * t ^ p ≤ t ^ (1 - p) * d * t ^ p := h₂
      _ = d * t := by rw [mul_comm _ d, mul_assoc, h₃]
      _ ≤ d * t + k * T ^ p := le_add_of_nonneg_right (by positivity)

private theorem offdiag_bound {K e d : ℝ} (hK : 0 < K) (he : 0 < e) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      s ^ (2 + e) ≤ K * t ^ 2 → s ≤ d * t + C := by
  let q : ℝ := (2 + e)⁻¹
  have he' : 0 < 2 + e := by linarith
  have hq : 0 < q := inv_pos.mpr he'
  have hp : 2 * q < 1 := by
    dsimp [q]
    rw [← div_eq_mul_inv, div_lt_one he']
    linarith
  obtain ⟨C, hC, h⟩ := sublinear (Real.rpow_pos_of_pos hK q)
    (mul_nonneg zero_le_two hq.le) hp hd
  refine ⟨C, hC, fun s t hs ht hst => ?_⟩
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg hs (2 + e)) hst hq.le
  change (s ^ (2 + e)) ^ (2 + e)⁻¹ ≤ (K * t ^ 2) ^ q at h'
  rw [Real.rpow_rpow_inv hs he'.ne', Real.mul_rpow hK.le (sq_nonneg t),
    ← Real.rpow_two t, ← Real.rpow_mul ht] at h'
  exact h'.trans (h t ht)

private theorem centered_blocks (A B C : Block) (h : A.trace = C.trace) :
    tracelessPart (curvatureMatrix A B C) =
      fromBlocks (A - (A.trace / 3) • (1 : Block)) B B.transpose
        (C - (C.trace / 3) • (1 : Block)) := by
  have ht : (curvatureMatrix A B C).trace = A.trace + C.trace :=
    trace_blocks A B B.transpose C
  have hm : (A.trace + C.trace) / 6 = A.trace / 3 := by rw [← h]; ring
  unfold tracelessPart
  rw [ht, hm, ← h]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [curvatureMatrix, Matrix.one_apply, fromBlocks]

end OMA.PinchingProof

open OMA.PinchingProof in
theorem OMA.solution : type_of% @OMA.S_mo_425331.main := by
  refine ⟨1, zero_lt_one, fun G _ => ⟨1, zero_lt_one, fun H hH => ?_⟩⟩
  refine ⟨1, zero_lt_one, fun δ _ _ => ⟨1, zero_lt_one, fun J _ => ?_⟩⟩
  refine ⟨1, zero_lt_one, fun e he _ => ⟨1, zero_lt_one, fun K hK => ?_⟩⟩
  have hH' : 0 < H := zero_lt_one.trans_le hH
  refine ⟨min 1 (1 / (6 * H)), lt_min zero_lt_one (by positivity), le_rfl,
    fun θ hθ hθmax => ⟨1, zero_lt_one, fun L hL ε hε => ?_⟩⟩
  have hθ' : θ < 1 := hθmax.trans_le (min_le_left _ _)
  let d : ℝ := ε / 3
  have hd : 0 < d := by positivity
  obtain ⟨P, hP, hp⟩ := sublinear (zero_lt_one.trans_le hL)
    (sub_nonneg.mpr hθ'.le) (by linarith : 1 - θ < 1) hd
  obtain ⟨N, hN, hn⟩ := offdiag_bound (zero_lt_one.trans_le hK) he hd
  refine ⟨6 * (P + N), fun A B C hpin => ?_⟩
  rcases hpin with ⟨hpos, htr, a, b, c, ⟨ha, Q, hQ, hQa⟩,
    ⟨hb0, hb, U, V, hU, hV, hUb⟩, ⟨hc, W, hW, hWc⟩,
    _, _, _, _, hs, haGap, hcGap⟩
  obtain ⟨hQ₁, hQ₂⟩ := orthogonal_identities hQ
  obtain ⟨hW₁, hW₂⟩ := orthogonal_identities hW
  have hA : A.PosSemidef := hpos.submatrix Sum.inl
  have hC : C.PosSemidef := hpos.submatrix Sum.inr
  obtain ⟨ha0, haTrace, haMean⟩ := eigen_bounds hA ha hQ₁ hQa
  obtain ⟨hc0, hcTrace, hcMean⟩ := eigen_bounds hC hc hW₁ hWc
  rw [← htr] at hcTrace
  let t := A.trace
  have ht : 0 ≤ t := ha0.trans haTrace
  let D := d * t + P + N
  have hD : 0 ≤ D := by positivity
  have gap (x y : ℝ) (hx : 0 ≤ x) (hxt : x ≤ t)
      (hy : y ≤ x + L * x ^ (1 - θ)) : y - x ≤ D := by
    have h := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx hxt (sub_nonneg.mpr hθ'.le)) (by linarith : 0 ≤ L)
    dsimp [D]
    linarith [hp t ht]
  have hbn (i : Fin 3) : 0 ≤ b i := hb0.trans (hb (Fin.zero_le i))
  have hs' : (b 1 + b 2) ^ (2 + e) ≤ K * t ^ 2 := by
    have h := mul_le_mul haTrace hcTrace hc0 ht
    calc
      _ ≤ K * a 0 * c 0 := hs
      _ ≤ K * t ^ 2 := by
        rw [mul_assoc, pow_two]
        exact mul_le_mul_of_nonneg_left h (by linarith)
  have hbD (i : Fin 3) : |b i| ≤ D := by
    have hi : b i ≤ b 2 := hb (by omega)
    rw [abs_of_nonneg (hbn i)]
    have h := hn (b 1 + b 2) t (add_nonneg (hbn 1) (hbn 2)) ht hs'
    dsimp [D]
    linarith [hbn 1]
  have hEA : energy (A - (A.trace / 3) • (1 : Block)) ≤ 3 * D ^ 2 := by
    rw [← energy_transform Q Q _ hQ₁ hQ₁, centered_diag hQ₂ hQa]
    exact energy_diagonal_bound hD (fun i => (haMean i).trans (gap _ _ ha0 haTrace haGap))
  have hEC : energy (C - (C.trace / 3) • (1 : Block)) ≤ 3 * D ^ 2 := by
    rw [← energy_transform W W _ hW₁ hW₁, centered_diag hW₂ hWc]
    exact energy_diagonal_bound hD (fun i => (hcMean i).trans (gap _ _ hc0 hcTrace hcGap))
  have hEB : energy B ≤ 3 * D ^ 2 := by
    rw [← energy_transform U V B (orthogonal_identities hU).1
      (orthogonal_identities hV).1, hUb]
    exact energy_diagonal_bound hD hbD
  have hNorm : ‖tracelessPart (curvatureMatrix A B C)‖ ≤ 6 * D := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_sq, centered_blocks A B C htr, energy_blocks, energy_transpose]
    nlinarith [sq_nonneg D]
  have ht' : (curvatureMatrix A B C).trace = t + t := by
    change (fromBlocks A B B.transpose C).trace = A.trace + A.trace
    rw [trace_blocks, htr]
  rw [ht']
  calc
    _ ≤ 6 * D := hNorm
    _ = _ := by dsimp [D, d]; ring
