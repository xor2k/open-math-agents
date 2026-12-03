import OMAStatements.S_arxiv_2402_17021
open OMA.S_arxiv_2402_17021

lemma OMA.boundary_rate_pair (q x y a b : ℝ)
    (hx : 0 < x) (hy0 : 0 ≤ y) (ha : 0 < a) (hb : 0 ≤ b) (hb1 : b < 1) :
    (kappa 1 q x y = a ∧ kappa (-1) q x y = -b) ↔
      (x = (1 - q) / ((1 - b) * (1 + a)) ∧
        y = (a * b) * (1 - q) / ((1 - b) * (1 + a))) := by
  let s : ℝ := 1 - q - x + y
  let d : ℝ := Real.sqrt (s ^ 2 + 4 * x * y)
  have hden : 0 < (1 - b) * (1 + a) :=
    mul_pos (sub_pos.mpr hb1) (by linarith)
  have hx2 : (2 * x : ℝ) ≠ 0 := by positivity
  change ((s + 1 * d) / (2 * x) = a ∧ (s + (-1) * d) / (2 * x) = -b) ↔ _
  constructor
  · rintro ⟨hp, hm⟩
    have hp' := (div_eq_iff hx2).mp hp
    have hm' := (div_eq_iff hx2).mp hm
    have hs : s = x * (a - b) := by linarith only [hp', hm']
    have hd : d = x * (a + b) := by linarith only [hp', hm']
    have hd_sq : d ^ 2 = s ^ 2 + 4 * x * y :=
      Real.sq_sqrt (by positivity)
    have hprod : 4 * x * y = 4 * x * (x * a * b) := calc
      4 * x * y = d ^ 2 - s ^ 2 := by linarith only [hd_sq]
      _ = 4 * x * (x * a * b) := by rw [hd, hs]; ring
    have hzero : (4 * x) * (y - x * a * b) = 0 := by
      rw [mul_sub, hprod, sub_self]
    have hy : y = x * a * b :=
      sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (by positivity))
    have hxrate : x = (1 - q) / ((1 - b) * (1 + a)) := by
      apply (eq_div_iff hden.ne').mpr
      calc
        x * ((1 - b) * (1 + a)) = x + x * (a - b) - x * a * b := by ring
        _ = 1 - q := by rw [← hs, ← hy]; dsimp [s]; ring
    refine ⟨hxrate, ?_⟩
    rw [hy, hxrate]
    ring
  · rintro ⟨hxrate, hyrate⟩
    have hxden := (eq_div_iff hden.ne').mp hxrate
    have hy : y = x * a * b := by
      rw [hyrate, hxrate]
      ring
    have hs : s = x * (a - b) := by
      dsimp [s]
      rw [← hxden, hy]
      ring
    have hrad : s ^ 2 + 4 * x * y = (x * (a + b)) ^ 2 := by
      rw [hs, hy]
      ring
    have hd : d = x * (a + b) := by
      dsimp [d]
      rw [hrad, Real.sqrt_sq (by positivity)]
    constructor
    · apply (div_eq_iff hx2).mpr
      rw [hs, hd]
      ring
    · apply (div_eq_iff hx2).mpr
      rw [hs, hd]
      ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_17021.main := by
  intro q u v w r α β γ δ hq hq1 _ hw hr hα hβ hγ hδ
  have hleft := OMA.boundary_rate_pair q α γ (q ^ u) (q ^ r) hα hγ
    (Real.rpow_pos_of_pos hq u) (Real.rpow_pos_of_pos hq r).le
    (by simpa only [Real.one_rpow] using Real.rpow_lt_rpow hq.le hq1 hr)
  have hright := OMA.boundary_rate_pair q β δ (q ^ v) (q ^ w) hβ hδ
    (Real.rpow_pos_of_pos hq v) (Real.rpow_pos_of_pos hq w).le
    (by simpa only [Real.one_rpow] using Real.rpow_lt_rpow hq.le hq1 hw)
  rw [Real.rpow_add hq u r, Real.rpow_add hq v w]
  constructor
  · rintro ⟨hβp, hβm, hαp, hαm⟩
    obtain ⟨hαrate, hγrate⟩ := hleft.mp ⟨hαp, hαm⟩
    obtain ⟨hβrate, hδrate⟩ := hright.mp ⟨hβp, hβm⟩
    exact ⟨hαrate, hβrate, hγrate, hδrate⟩
  · rintro ⟨hαrate, hβrate, hγrate, hδrate⟩
    obtain ⟨hαp, hαm⟩ := hleft.mpr ⟨hαrate, hγrate⟩
    obtain ⟨hβp, hβm⟩ := hright.mpr ⟨hβrate, hδrate⟩
    exact ⟨hβp, hβm, hαp, hαm⟩
