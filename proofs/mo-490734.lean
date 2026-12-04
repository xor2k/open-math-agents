import OMAStatements.S_mo_490734
open OMA.S_mo_490734

namespace OMA.Mo490734Proof

noncomputable def U (t x : ℝ) : ℝ :=
  Real.arctan x + (Real.pi * Real.sin t) * Real.sin x

noncomputable def H (x : ℝ) : ℝ :=
  -(2 * x) / (1 + x ^ 2) ^ 2

noncomputable def C (t x : ℝ) : ℝ :=
  (Real.pi * Real.cos t) * Real.sin x -
    (1 / 2) * (H x - (Real.pi * Real.sin t) * Real.sin x)

lemma timeDeriv (t x : ℝ) :
    HasDerivAt (fun s => U s x) ((Real.pi * Real.cos t) * Real.sin x) t := by
  exact (((Real.hasDerivAt_sin t).const_mul Real.pi).mul_const (Real.sin x)).const_add
    (Real.arctan x)

lemma spaceDeriv (t x : ℝ) :
    HasDerivAt (U t) (1 / (1 + x ^ 2) + (Real.pi * Real.sin t) * Real.cos x) x := by
  exact (Real.hasDerivAt_arctan x).add
    ((Real.hasDerivAt_sin x).const_mul (Real.pi * Real.sin t))

lemma secondDeriv (t x : ℝ) :
    HasDerivAt (deriv (U t)) (H x - (Real.pi * Real.sin t) * Real.sin x) x := by
  have he : deriv (U t) = fun y =>
      1 / (1 + y ^ 2) + (Real.pi * Real.sin t) * Real.cos y :=
    funext fun y => (spaceDeriv t y).deriv
  rw [he]
  have hden : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    simpa [id] using (((hasDerivAt_id x).pow 2).const_add (1 : ℝ))
  have hinv : HasDerivAt (fun y : ℝ => 1 / (1 + y ^ 2)) (H x) x := by
    simpa [one_div, H, Pi.inv_def] using hden.inv (by positivity)
  have h := hinv.add ((Real.hasDerivAt_cos x).const_mul (Real.pi * Real.sin t))
  rw [show H x + (Real.pi * Real.sin t) * (-Real.sin x) =
    H x - (Real.pi * Real.sin t) * Real.sin x by ring] at h
  exact h

lemma scaledBound {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |(Real.pi * a) * b| ≤ Real.pi := by
  have hab : |a| * |b| ≤ 1 := by
    calc
      |a| * |b| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  simpa only [abs_mul, abs_of_nonneg Real.pi_pos.le, mul_assoc, mul_one] using
    (mul_le_mul_of_nonneg_left hab Real.pi_pos.le)

lemma boundH (x : ℝ) : |H x| ≤ 2 := by
  have hx : |x| ≤ 1 + x ^ 2 := by
    have hs : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith [sq_nonneg (|x| - 1)]
  have hd : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (x ^ 2), sq_nonneg x]
  have hd0 : 0 < (1 + x ^ 2) ^ 2 := by positivity
  simp only [H, abs_div, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg hd0.le, div_le_iff₀ hd0]
  linarith

lemma boundU : Bounded U := by
  refine ⟨Real.pi / 2 + Real.pi, fun t x => ?_⟩
  have ha : |Real.arctan x| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
  exact (abs_add_le _ _).trans
    (add_le_add ha (scaledBound (Real.abs_sin_le_one t) (Real.abs_sin_le_one x)))

lemma boundC : Bounded C := by
  refine ⟨Real.pi + (1 / 2) * (2 + Real.pi), fun t x => ?_⟩
  have hs := scaledBound (Real.abs_sin_le_one t) (Real.abs_sin_le_one x)
  have hc := scaledBound (Real.abs_cos_le_one t) (Real.abs_sin_le_one x)
  have hd : |H x - (Real.pi * Real.sin t) * Real.sin x| ≤ 2 + Real.pi := by
    simpa only [sub_zero, zero_sub, abs_neg] using
      (abs_sub_le (H x) 0 ((Real.pi * Real.sin t) * Real.sin x)).trans
        (add_le_add (by simpa using boundH x) (by simpa using hs))
  unfold C
  calc
    |(Real.pi * Real.cos t) * Real.sin x -
        (1 / 2) * (H x - (Real.pi * Real.sin t) * Real.sin x)| ≤
        |(Real.pi * Real.cos t) * Real.sin x| +
          |(1 / 2) * (H x - (Real.pi * Real.sin t) * Real.sin x)| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le
        ((Real.pi * Real.cos t) * Real.sin x) 0
        ((1 / 2) * (H x - (Real.pi * Real.sin t) * Real.sin x))
    _ ≤ Real.pi + (1 / 2) * (2 + Real.pi) := by
      rw [abs_mul (1 / 2 : ℝ), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact add_le_add hc (mul_le_mul_of_nonneg_left hd (by norm_num))

lemma oddU (t x : ℝ) : U t (-x) = -U t x := by
  simp only [U, Real.arctan_neg, Real.sin_neg]
  ring

lemma oddC (t x : ℝ) : C t (-x) = -C t x := by
  simp only [C, H, Real.sin_neg, neg_sq]
  ring

lemma exampleEquation : Equation 1 U (fun _ _ => 0) (fun _ _ => 0) C := by
  intro t x
  rw [(timeDeriv t x).deriv, (secondDeriv t x).deriv]
  unfold C
  ring

noncomputable def points : Fin 3 → ℝ :=
  ![-(Real.pi / 2), Real.pi / 2, Real.pi / 2 + Real.pi]

lemma twoCrossings : Crossings (U (Real.pi / 2)) 2 := by
  have hp := Real.pi_pos
  have hpos : 0 < U (Real.pi / 2) (Real.pi / 2) := by
    dsimp [U]
    rw [Real.sin_pi_div_two]
    have h := Real.neg_pi_div_two_lt_arctan (Real.pi / 2)
    linarith
  have hneg : U (Real.pi / 2) (Real.pi / 2 + Real.pi) < 0 := by
    dsimp [U]
    rw [Real.sin_add_pi, Real.sin_pi_div_two]
    have h := Real.arctan_lt_pi_div_two (Real.pi / 2 + Real.pi)
    linarith
  have hleft : U (Real.pi / 2) (-(Real.pi / 2)) < 0 := by
    rw [oddU]
    linarith
  refine ⟨points, Fin.strictMono_iff_lt_succ.mpr ?_, ?_⟩
  · intro i
    fin_cases i
    · change -(Real.pi / 2) < Real.pi / 2
      linarith
    · change Real.pi / 2 < Real.pi / 2 + Real.pi
      linarith
  · intro i
    fin_cases i
    · simpa [points] using mul_neg_of_neg_of_pos hleft hpos
    · simpa [points] using mul_neg_of_pos_of_neg hpos hneg

lemma initialNoTwo : ¬ Crossings (U 0) 2 := by
  rintro ⟨x, hmono, hs⟩
  have hprod₀ : Real.arctan (x 0) * Real.arctan (x 1) < 0 := by
    simpa [U] using hs (0 : Fin 2)
  have hprod₁ : Real.arctan (x 1) * Real.arctan (x 2) < 0 := by
    simpa [U] using hs (1 : Fin 2)
  have hlt₀ := Real.arctan_strictMono (hmono (show (0 : Fin 3) < 1 by decide))
  have hlt₁ := Real.arctan_strictMono (hmono (show (1 : Fin 3) < 2 by decide))
  rcases mul_neg_iff.mp hprod₀ with h | h <;>
    rcases mul_neg_iff.mp hprod₁ with h' | h' <;> linarith

lemma nonincFails : ¬ NonIncreasingCrossings U := by
  intro h
  exact initialNoTwo
    (h 0 (Real.pi / 2) le_rfl (by positivity) 2 twoCrossings)

lemma boundZero : Bounded (fun _ _ => 0) := by
  exact ⟨0, fun _ _ => by simp⟩

lemma absorb (σ : ℝ) (u a b c : ℝ → ℝ → ℝ)
    (hb : Bounded b) (he : Equation σ u a b c)
    (hc : ∃ K : ℝ, ∀ t x, |c t x| ≤ K * |u t x|)
    (h : ∀ B : ℝ → ℝ → ℝ, Bounded B → Equation σ u a B (fun _ _ => 0) →
      NonIncreasingCrossings u) : NonIncreasingCrossings u := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨K, hK⟩ := hc
  let B : ℝ → ℝ → ℝ := fun t x => b t x + c t x / u t x
  apply h B
  · refine ⟨M + |K|, fun t x => (abs_add_le _ _).trans (add_le_add (hM t x) ?_)⟩
    by_cases hu : u t x = 0
    · simp [hu]
    · rw [abs_div, div_le_iff₀ (abs_pos.mpr hu)]
      exact (hK t x).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _))
  · intro t x
    have hcancel : c t x / u t x * u t x = c t x := by
      by_cases hu : u t x = 0
      · have hc0 : c t x = 0 := by
          have hcx := hK t x
          rw [hu, abs_zero, mul_zero] at hcx
          exact abs_eq_zero.mp (le_antisymm hcx (abs_nonneg _))
        simp [hu, hc0]
      · exact div_mul_cancel₀ _ hu
    simpa only [B, add_mul, hcancel, add_assoc, add_zero] using he t x

end OMA.Mo490734Proof

open OMA.Mo490734Proof

theorem OMA.solution : type_of% @OMA.S_mo_490734.main := by
  constructor
  · refine ⟨1, U, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, C,
      by norm_num, boundU, boundZero, boundZero, boundZero, boundC, ?_,
      exampleEquation, ?_, ?_, nonincFails⟩
    · intro t x
      exact ⟨(timeDeriv t x).differentiableAt, (spaceDeriv t x).differentiableAt,
        (secondDeriv t x).differentiableAt⟩
    · intro t x
      exact ⟨oddU t x, by simp, oddC t x⟩
    · intro t x
      refine ⟨differentiableAt_const _, ?_⟩
      simpa using exampleEquation t x
  · intro σ u a b c _ _ hb _ he hc h
    exact absorb σ u a b c hb he hc h
