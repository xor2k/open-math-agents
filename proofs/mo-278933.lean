import OMAStatements.S_mo_278933
import Mathlib.Analysis.Real.Sqrt

open OMA.S_mo_278933

private theorem activeMass_nonneg (state : BellState) : 0 ≤ activeMass state :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

private theorem normSq_le_add_or_sub (a b : ℂ) :
    Complex.normSq a + Complex.normSq b ≤ Complex.normSq (a + b) ∨
    Complex.normSq a + Complex.normSq b ≤ Complex.normSq (a - b) := by
  rcases le_total 0 (a * starRingEnd ℂ b).re with h | h
  · left
    rw [Complex.normSq_add]
    linarith
  · right
    rw [Complex.normSq_sub]
    linarith

/-- The phases `1` and `I` give the sum and, up to a unit factor, the difference. -/
private theorem exists_dark_phase (a b : ℂ) :
    ∃ phase : ℂ, Complex.normSq phase = 1 ∧
      Complex.normSq a + Complex.normSq b ≤ Complex.normSq (a * phase + b * star phase) := by
  rcases normSq_le_add_or_sub a b with h | h
  · exact ⟨1, Complex.normSq_one, by simpa using h⟩
  · refine ⟨Complex.I, Complex.normSq_I, ?_⟩
    have hdiff : a * Complex.I + b * star Complex.I = Complex.I * (a - b) := by
      rw [Complex.star_def, Complex.conj_I]
      ring
    simpa only [hdiff, Complex.normSq_mul, Complex.normSq_I, one_mul] using h

private theorem exists_active_sign (a b : ℂ) :
    ∃ sign : ℂ, Complex.normSq sign = 1 ∧
      Complex.normSq a + Complex.normSq b ≤ Complex.normSq (sign * a + b) := by
  rcases normSq_le_add_or_sub b a with h | h
  · exact ⟨1, Complex.normSq_one, by simpa [add_comm] using h⟩
  · exact ⟨-1, by simp, by simpa [sub_eq_add_neg, add_comm] using h⟩

/-- Scaling the target's active vector gives a squared overlap equal to the product of active masses. -/
private theorem exists_active_overlap (initial target : BellState) :
    ∃ x y : ℂ, Complex.normSq x + Complex.normSq y = activeMass initial ∧
      Complex.normSq (star target.phiPlus * x + star target.psiPlus * y) =
        activeMass initial * activeMass target := by
  by_cases hzero : activeMass target = 0
  · have hsum : Complex.normSq target.phiPlus + Complex.normSq target.psiPlus = 0 := hzero
    have hphi : target.phiPlus = 0 := Complex.normSq_eq_zero.mp (by
      linarith [Complex.normSq_nonneg target.phiPlus, Complex.normSq_nonneg target.psiPlus])
    have hpsi : target.psiPlus = 0 := Complex.normSq_eq_zero.mp (by
      linarith [Complex.normSq_nonneg target.phiPlus, Complex.normSq_nonneg target.psiPlus])
    exact ⟨initial.phiPlus, initial.psiPlus, rfl, by simp [hphi, hpsi, hzero]⟩
  · let scale := Real.sqrt (activeMass initial / activeMass target)
    have hscale : scale * scale = activeMass initial / activeMass target :=
      Real.mul_self_sqrt (div_nonneg (activeMass_nonneg initial) (activeMass_nonneg target))
    have hmass : scale * scale * activeMass target = activeMass initial := by
      rw [hscale, div_mul_cancel₀ _ hzero]
    refine ⟨(scale : ℂ) * target.phiPlus, (scale : ℂ) * target.psiPlus, ?_, ?_⟩
    · simp only [Complex.normSq_mul, Complex.normSq_ofReal]
      rw [← mul_add]
      exact hmass
    · have hoverlap : star target.phiPlus * ((scale : ℂ) * target.phiPlus) +
            star target.psiPlus * ((scale : ℂ) * target.psiPlus) =
          (scale : ℂ) * (activeMass target : ℂ) := by
        simp only [activeMass, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self,
          Complex.star_def]
        ring
      rw [hoverlap, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
        ← mul_assoc, hmass]

theorem OMA.solution : type_of% @OMA.S_mo_278933.main := by
  intro initial _
  constructor
  · intro target htarget
    obtain ⟨x, y, hmass, hactive⟩ := exists_active_overlap initial target
    let activeOverlap := star target.phiPlus * x + star target.psiPlus * y
    let phiOverlap := star target.phiMinus * initial.phiMinus
    let psiOverlap := star target.psiMinus * initial.psiMinus
    obtain ⟨phase, hphase, hdark⟩ := exists_dark_phase phiOverlap psiOverlap
    let darkOverlap := phiOverlap * phase + psiOverlap * star phase
    obtain ⟨sign, hsign, htotal⟩ := exists_active_sign activeOverlap darkOverlap
    let out : BellState :=
      ⟨sign * x, sign * y, phase * initial.phiMinus, star phase * initial.psiMinus⟩
    refine ⟨out, ⟨?_, phase, hphase, rfl, rfl⟩, ?_⟩
    · simpa only [out, activeMass, Complex.normSq_mul, hsign, one_mul] using hmass
    · have hweighted : leastMass initial ≤ activeMass initial * activeMass target +
          (Complex.normSq phiOverlap + Complex.normSq psiOverlap) := by
        have ha : leastMass initial ≤ activeMass initial := min_le_left _ _
        have hphi : leastMass initial ≤ Complex.normSq initial.phiMinus :=
          (min_le_right _ _).trans (min_le_left _ _)
        have hpsi : leastMass initial ≤ Complex.normSq initial.psiMinus :=
          (min_le_right _ _).trans (min_le_right _ _)
        unfold unitState at htarget
        calc
          leastMass initial = leastMass initial *
              (activeMass target + Complex.normSq target.phiMinus +
                Complex.normSq target.psiMinus) := by rw [htarget, mul_one]
          _ ≤ _ := by
            simp only [phiOverlap, psiOverlap, Complex.normSq_mul, Complex.star_def,
              Complex.normSq_conj, mul_add, add_assoc]
            rw [mul_comm (Complex.normSq target.phiMinus) (Complex.normSq initial.phiMinus),
              mul_comm (Complex.normSq target.psiMinus) (Complex.normSq initial.psiMinus)]
            exact add_le_add (mul_le_mul_of_nonneg_right ha (activeMass_nonneg target))
              (add_le_add (mul_le_mul_of_nonneg_right hphi (Complex.normSq_nonneg _))
                (mul_le_mul_of_nonneg_right hpsi (Complex.normSq_nonneg _)))
      calc
        leastMass initial ≤ activeMass initial * activeMass target +
            (Complex.normSq phiOverlap + Complex.normSq psiOverlap) := hweighted
        _ ≤ Complex.normSq activeOverlap + Complex.normSq darkOverlap := by
          rw [show Complex.normSq activeOverlap = activeMass initial * activeMass target from
            hactive]
          exact add_le_add le_rfl hdark
        _ ≤ Complex.normSq (sign * activeOverlap + darkOverlap) := htotal
        _ = fidelity target out := by
          simp only [activeOverlap, darkOverlap, phiOverlap, psiOverlap, fidelity, out]
          congr 1
          ring
  · have hchoice : leastMass initial = activeMass initial ∨
        leastMass initial = Complex.normSq initial.phiMinus ∨
        leastMass initial = Complex.normSq initial.psiMinus := by
      unfold leastMass
      rcases min_choice (activeMass initial)
        (min (Complex.normSq initial.phiMinus) (Complex.normSq initial.psiMinus)) with h | h
      · exact Or.inl h
      · rw [h]
        exact Or.inr (min_choice _ _)
    rcases hchoice with h | h | h
    · refine ⟨⟨1, 0, 0, 0⟩, by simp [unitState, activeMass], ?_⟩
      intro out horbit
      rw [h, ← horbit.1]
      simpa [fidelity, activeMass] using
        (le_add_of_nonneg_right (a := Complex.normSq out.phiPlus)
          (Complex.normSq_nonneg out.psiPlus))
    · refine ⟨⟨0, 0, 1, 0⟩, by simp [unitState, activeMass], ?_⟩
      intro out horbit
      obtain ⟨phase, hphase, hphi, _⟩ := horbit.2
      simp [fidelity, h, hphi, Complex.normSq_mul, hphase]
    · refine ⟨⟨0, 0, 0, 1⟩, by simp [unitState, activeMass], ?_⟩
      intro out horbit
      obtain ⟨phase, hphase, _, hpsi⟩ := horbit.2
      simp [fidelity, h, hpsi, Complex.normSq_mul, hphase]
