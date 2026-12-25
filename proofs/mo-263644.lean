import OMAStatements.S_mo_263644

/-!
Source: https://mathoverflow.net/questions/263644
Credit: @Kay0k1

Tits quadratic form classification underlying Gabriel's theorem for
representation-finite hereditary (in particular 1-Gorenstein) quiver algebras:
(1) Type A_{n+1} (all n): exact sum-of-squares formula and strict positive definiteness;
(2) Type D_{m+4} (all m): exact sum-of-squares formula and strict positive definiteness;
(3) Type E_6: exact sum-of-squares formula and strict positive definiteness;
(4) Affine obstructions: nonzero positive isotropic vectors for tilde-D_4 and every
    cycle tilde-A_{n+1}.
Covers the quadratic-form ADE core for hereditary 1-Gorenstein quivers; does not
classify arbitrary non-hereditary representation-finite 1-Gorenstein algebras.
-/

open OMA.S_mo_263644
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_263644.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n v qA
    have hid : 2 * qA =
        v 0 ^ 2 + ∑ i : Fin n, (v i.castSucc - v i.succ) ^ 2 + v (Fin.last n) ^ 2 := by
      dsimp only [qA]
      have h1 : ∑ i : Fin (n + 1), v i ^ 2 = v 0 ^ 2 + ∑ i : Fin n, v i.succ ^ 2 :=
        Fin.sum_univ_succ (fun i => v i ^ 2)
      have h2 : ∑ i : Fin (n + 1), v i ^ 2 = (∑ i : Fin n, v i.castSucc ^ 2) + v (Fin.last n) ^ 2 :=
        Fin.sum_univ_castSucc (fun i => v i ^ 2)
      have hexp : ∑ i : Fin n, (v i.castSucc - v i.succ) ^ 2 =
          (∑ i : Fin n, v i.castSucc ^ 2) - 2 * (∑ i : Fin n, v i.castSucc * v i.succ) +
          (∑ i : Fin n, v i.succ ^ 2) := by
        calc ∑ i : Fin n, (v i.castSucc - v i.succ) ^ 2
            = ∑ i : Fin n, (v i.castSucc ^ 2 - 2 * (v i.castSucc * v i.succ) + v i.succ ^ 2) := by
                apply Finset.sum_congr rfl; intro i _; ring
          _ = (∑ i : Fin n, v i.castSucc ^ 2) - 2 * (∑ i : Fin n, v i.castSucc * v i.succ) +
              (∑ i : Fin n, v i.succ ^ 2) := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    refine ⟨hid, fun hne => ?_⟩
    have hnn : 0 ≤ 2 * qA := by
      rw [hid]
      positivity
    have hne0 : 2 * qA ≠ 0 := by
      intro hz
      rw [hid] at hz
      have hsum_nn : 0 ≤ ∑ i : Fin n, (v i.castSucc - v i.succ) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have hv0_sq : v 0 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v (Fin.last n))]
      have hsum_0 : ∑ i : Fin n, (v i.castSucc - v i.succ) ^ 2 = 0 := by
        nlinarith [sq_nonneg (v 0), sq_nonneg (v (Fin.last n))]
      have hdiff0 : ∀ i : Fin n, v i.castSucc = v i.succ := by
        intro i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j.castSucc - v j.succ))).mp hsum_0 i (Finset.mem_univ i)
        linarith [sq_eq_zero_iff.mp hi]
      have hv0 : v 0 = 0 := sq_eq_zero_iff.mp hv0_sq
      apply hne; funext i
      induction i using Fin.induction with
      | zero => exact hv0
      | succ k ih => rw [← hdiff0 k]; exact ih
    linarith [lt_of_le_of_ne hnn hne0.symm]
  · intro m v i0 i1 i2 qD
    have hid : 2 * qD = 2 * (v i0 - v i2 / 2) ^ 2 + 2 * (v i1 - v i2 / 2) ^ 2 +
        ∑ k : Fin (m + 1), (v ⟨k.val + 2, by omega⟩ - v ⟨k.val + 3, by omega⟩) ^ 2 +
        v (Fin.last (m + 3)) ^ 2 := by
      dsimp only [qD]
      have htail : ∑ i : Fin (m + 4), v i ^ 2 =
          v i0 ^ 2 + v i1 ^ 2 + ∑ j : Fin (m + 2), v ⟨j.val + 2, by omega⟩ ^ 2 := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        have : ∑ j : Fin (m + 2), v j.succ.succ ^ 2 =
            ∑ j : Fin (m + 2), v ⟨j.val + 2, by omega⟩ ^ 2 := by
          apply Finset.sum_congr rfl; intro j _; rfl
        rw [this]
        have h0eq : (0 : Fin (m + 4)) = i0 := rfl
        have h1eq : (Fin.succ 0 : Fin (m + 4)) = i1 := rfl
        rw [h0eq, h1eq]; ring
      have h1 : ∑ j : Fin (m + 2), v ⟨j.val + 2, by omega⟩ ^ 2 =
          v i2 ^ 2 + ∑ k : Fin (m + 1), v ⟨k.val + 3, by omega⟩ ^ 2 := by
        rw [Fin.sum_univ_succ]
        dsimp only [i2]; rfl
      have h2 : ∑ j : Fin (m + 2), v ⟨j.val + 2, by omega⟩ ^ 2 =
          (∑ k : Fin (m + 1), v ⟨k.val + 2, by omega⟩ ^ 2) + v (Fin.last (m + 3)) ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        congr 1
      have hexp : ∑ k : Fin (m + 1), (v ⟨k.val + 2, by omega⟩ - v ⟨k.val + 3, by omega⟩) ^ 2 =
          (∑ k : Fin (m + 1), v ⟨k.val + 2, by omega⟩ ^ 2) -
          2 * (∑ k : Fin (m + 1), v ⟨k.val + 2, by omega⟩ * v ⟨k.val + 3, by omega⟩) +
          (∑ k : Fin (m + 1), v ⟨k.val + 3, by omega⟩ ^ 2) := by
        calc ∑ k : Fin (m + 1), (v ⟨k.val + 2, by omega⟩ - v ⟨k.val + 3, by omega⟩) ^ 2
            = ∑ k : Fin (m + 1), (v ⟨k.val + 2, by omega⟩ ^ 2 -
                2 * (v ⟨k.val + 2, by omega⟩ * v ⟨k.val + 3, by omega⟩) +
                v ⟨k.val + 3, by omega⟩ ^ 2) := by
                apply Finset.sum_congr rfl; intro k _; ring
          _ = _ := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    refine ⟨hid, fun hne => ?_⟩
    have hnn : 0 ≤ 2 * qD := by rw [hid]; positivity
    have hne0 : 2 * qD ≠ 0 := by
      intro hz
      rw [hid] at hz
      have hsum_nn : 0 ≤ ∑ k : Fin (m + 1), (v ⟨k.val + 2, by omega⟩ - v ⟨k.val + 3, by omega⟩) ^ 2 :=
        Finset.sum_nonneg fun k _ => sq_nonneg _
      have ha0 : (v i0 - v i2 / 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (v i0 - v i2 / 2), sq_nonneg (v i1 - v i2 / 2), sq_nonneg (v (Fin.last (m + 3)))]
      have ha1 : (v i1 - v i2 / 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (v i0 - v i2 / 2), sq_nonneg (v i1 - v i2 / 2), sq_nonneg (v (Fin.last (m + 3)))]
      have hal : v (Fin.last (m + 3)) ^ 2 = 0 := by
        nlinarith [sq_nonneg (v i0 - v i2 / 2), sq_nonneg (v i1 - v i2 / 2), sq_nonneg (v (Fin.last (m + 3)))]
      have hsum0 : ∑ k : Fin (m + 1), (v ⟨k.val + 2, by omega⟩ - v ⟨k.val + 3, by omega⟩) ^ 2 = 0 := by
        nlinarith [sq_nonneg (v i0 - v i2 / 2), sq_nonneg (v i1 - v i2 / 2), sq_nonneg (v (Fin.last (m + 3)))]
      have hdiff0 : ∀ k : Fin (m + 1), v ⟨k.val + 2, by omega⟩ = v ⟨k.val + 3, by omega⟩ := by
        intro k
        have hk := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => sq_nonneg (v ⟨j.val + 2, by omega⟩ - v ⟨j.val + 3, by omega⟩))).mp hsum0 k (Finset.mem_univ k)
        linarith [sq_eq_zero_iff.mp hk]
      have htail0 : ∀ r : ℕ, (hr : r ≤ m + 1) → v ⟨m + 3 - r, by omega⟩ = 0 := by
        intro r
        induction r with
        | zero =>
          intro _
          exact sq_eq_zero_iff.mp hal
        | succ s ih =>
          intro hs
          have hstep := hdiff0 ⟨m + 1 - (s + 1), by omega⟩
          have h1 : (⟨m + 1 - (s + 1) + 2, by omega⟩ : Fin (m + 4)) = ⟨m + 3 - (s + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h2 : (⟨m + 1 - (s + 1) + 3, by omega⟩ : Fin (m + 4)) = ⟨m + 3 - s, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h1, h2] at hstep
          rw [hstep, ih (by omega)]
      have hv2 : v i2 = 0 := by
        have := htail0 (m + 1) le_rfl
        have hidx : (⟨m + 3 - (m + 1), by omega⟩ : Fin (m + 4)) = i2 := Fin.ext (by dsimp only [i2]; omega)
        rwa [hidx] at this
      have hv0 : v i0 = 0 := by linarith [sq_eq_zero_iff.mp ha0]
      have hv1 : v i1 = 0 := by linarith [sq_eq_zero_iff.mp ha1]
      apply hne; funext i
      by_cases hi0 : i.val = 0
      · have : i = i0 := Fin.ext hi0; rw [this, hv0]; rfl
      · by_cases hi1 : i.val = 1
        · have : i = i1 := Fin.ext hi1; rw [this, hv1]; rfl
        · have hr : m + 3 - i.val ≤ m + 1 := by omega
          have := htail0 (m + 3 - i.val) hr
          have hidx : (⟨m + 3 - (m + 3 - i.val), by omega⟩ : Fin (m + 4)) = i :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at this; exact this
    linarith [lt_of_le_of_ne hnn hne0.symm]
  · intro v qE6
    have hid : qE6 = (v 0 - v 1 / 2) ^ 2 + 3 / 4 * (v 1 - 2 / 3 * v 2) ^ 2 +
        (v 4 - v 3 / 2) ^ 2 + 3 / 4 * (v 3 - 2 / 3 * v 2) ^ 2 +
        (v 5 - v 2 / 2) ^ 2 + 1 / 12 * v 2 ^ 2 := by
      dsimp only [qE6]; ring
    refine ⟨hid, fun hne => ?_⟩
    have hnn : 0 ≤ qE6 := by rw [hid]; positivity
    have hne0 : qE6 ≠ 0 := by
      intro hz; rw [hid] at hz
      have s0 := sq_nonneg (v 0 - v 1 / 2)
      have s1 := sq_nonneg (v 1 - 2 / 3 * v 2)
      have s4 := sq_nonneg (v 4 - v 3 / 2)
      have s3 := sq_nonneg (v 3 - 2 / 3 * v 2)
      have s5 := sq_nonneg (v 5 - v 2 / 2)
      have s2 := sq_nonneg (v 2)
      have h2 : v 2 = 0 := sq_eq_zero_iff.mp (by linarith)
      have h1 : v 1 = 0 := by linarith [sq_eq_zero_iff.mp (by linarith : (v 1 - 2 / 3 * v 2) ^ 2 = 0)]
      have h0 : v 0 = 0 := by linarith [sq_eq_zero_iff.mp (by linarith : (v 0 - v 1 / 2) ^ 2 = 0)]
      have h3 : v 3 = 0 := by linarith [sq_eq_zero_iff.mp (by linarith : (v 3 - 2 / 3 * v 2) ^ 2 = 0)]
      have h4 : v 4 = 0 := by linarith [sq_eq_zero_iff.mp (by linarith : (v 4 - v 3 / 2) ^ 2 = 0)]
      have h5 : v 5 = 0 := by linarith [sq_eq_zero_iff.mp (by linarith : (v 5 - v 2 / 2) ^ 2 = 0)]
      apply hne; funext i; fin_cases i <;> assumption
    exact lt_of_le_of_ne hnn hne0.symm
  · refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro i; fin_cases i <;> norm_num
      · simp [Fin.sum_univ_succ]; norm_num
    · intro n v
      simp [v]
