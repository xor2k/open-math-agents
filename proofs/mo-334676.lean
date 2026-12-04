import OMAStatements.S_mo_334676

open OMA.S_mo_334676

theorem OMA.solution : type_of% @OMA.S_mo_334676.main := by
  classical
  intro I D inst n p q c1deg V W virtualCycle evImage fund fund_type pairing pairing_type
  intro correspondence quantumCoeff i j x y hx hy
  change ∀ u, p u - q u ≠ i → x u = 0 at hx
  change ∀ v, p v - q v ≠ j → y v = 0 at hy
  have hcoeff : ∀ d c, p c - q c ≠ i + j → quantumCoeff x y d c = 0 := by
    intro d c hc
    dsimp only [quantumCoeff]
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro v _
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    by_contra hterm
    obtain ⟨hleft, hcorr⟩ := mul_ne_zero_iff.mp hterm
    obtain ⟨hleft, hvb⟩ := mul_ne_zero_iff.mp hleft
    obtain ⟨hleft, hua⟩ := mul_ne_zero_iff.mp hleft
    obtain ⟨hleft, hyv⟩ := mul_ne_zero_iff.mp hleft
    obtain ⟨_, hxu⟩ := mul_ne_zero_iff.mp hleft
    have hu : p u - q u = i := by
      by_contra h
      exact hxu (hx u h)
    have hv : p v - q v = j := by
      by_contra h
      exact hyv (hy v h)
    obtain ⟨hpua, hqua⟩ := pairing_type u a hua
    obtain ⟨hpvb, hqvb⟩ := pairing_type v b hvb
    apply hcorr
    dsimp only [correspondence, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro z _
    cases hz : evImage d z with
    | none => simp [hz]
    | some we =>
      obtain ⟨w, e⟩ := we
      have hf : fund (2 * n - c1deg d) w a b c = 0 := by
        by_contra h
        obtain ⟨hp, hq⟩ := fund_type _ w a b c h
        apply hc
        linarith
      simp [hz, hf]
  constructor
  · intro d
    exact hcoeff d
  · intro S t c hc
    apply Finset.sum_eq_zero
    intro d _
    rw [hcoeff d c hc, mul_zero]
