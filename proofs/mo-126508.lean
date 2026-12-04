import OMAStatements.S_mo_126508
open OMA.S_mo_126508
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_126508.main := by
  classical
  intro n hn R hfirst hlast hpair hbianchi
  have htrace (v : Fin n → ℝ) :
      Matrix.trace (Jac R v) = ∑ i, ∑ j, v i * v j * Ric R i j := by
    change (∑ a, ∑ i, ∑ j, v i * v j * R a i a j) = _
    calc
      _ = ∑ i, ∑ a, ∑ j, v i * v j * R a i a j := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ a, v i * v j * R a i a j := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_comm
      _ = _ := by simp only [Ric, Finset.mul_sum]
  have hRic (i j : Fin n) : Ric R i j = Ric R j i := by
    unfold Ric
    exact Finset.sum_congr rfl (fun a _ => hpair a i a j)
  refine ⟨?_, htrace, fun i => rfl, ?_⟩
  · constructor
    · intro hz v
      simp [htrace, hz]
    · intro hz
      let e (i k : Fin n) : ℝ := if k = i then 1 else 0
      let B (u v : Fin n → ℝ) : ℝ := ∑ a, ∑ b, u a * (v b * Ric R a b)
      have hEval (i : Fin n) (f : Fin n → ℝ) :
          (∑ k, e i k * f k) = f i := by
        rw [Finset.sum_eq_single i]
        · simp [e]
        · intro k hk hki
          simp [e, hki]
        · simp
      have hBasis (i j : Fin n) : B (e i) (e j) = Ric R i j := by
        change (∑ a, ∑ b, e i a * (e j b * Ric R a b)) = _
        simp only [← Finset.mul_sum, hEval]
      have hPlus (u v : Fin n → ℝ) :
          B (fun k => u k + v k) (fun k => u k + v k) =
            B u u + B u v + (B v u + B v v) := by
        simp only [B, add_mul, mul_add, Finset.sum_add_distrib] <;> ring
      have hQ (v : Fin n → ℝ) : B v v = 0 := by
        simpa only [B, htrace, mul_assoc] using hz v
      have hDiag (i : Fin n) : Ric R i i = 0 := by
        simpa only [hBasis] using hQ (e i)
      intro i j
      have h := hQ (fun k => e i k + e j k)
      simp only [hPlus, hBasis, hDiag, zero_add, add_zero] at h
      linarith [hRic i j]
  · let S (i j : Fin n) : ℝ := R i j i j
    have hSymm (i j : Fin n) : S i j = S j i := by
      change R i j i j = R j i j i
      rw [hfirst i j i j, hlast j i i j, neg_neg]
    have hZero (i : Fin n) : S i i = 0 := by
      change R i i i i = 0
      linarith [hfirst i i i i]
    have hSplit (i j : Fin n) :
        S i j = (if i < j then S i j else 0) + (if j < i then S i j else 0) := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, not_lt_of_gt hij]
      · simp [hZero]
      · simp [hji, not_lt_of_gt hji]
    have hSwap :
        (∑ i, ∑ j, if j < i then S i j else 0) =
          ∑ i, ∑ j, if i < j then S i j else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [hSymm j i]
    calc
      (∑ i, Ric R i i) = ∑ i, ∑ j, S i j := by
        change (∑ i, ∑ j, S j i) = _
        exact Finset.sum_comm
      _ = ∑ i, ∑ j, ((if i < j then S i j else 0) + (if j < i then S i j else 0)) := by
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hSplit i j))
      _ = 2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), S i j := by
        simp only [Finset.sum_add_distrib, hSwap, Finset.sum_filter, two_mul]
