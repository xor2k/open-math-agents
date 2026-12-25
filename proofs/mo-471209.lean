import OMAStatements.S_mo_471209

/-!
Source: https://mathoverflow.net/questions/471209
Credit: @Kay0k1

Sub-criticality homogeneity analysis for the quadratic stochastic wave equation
d_tt u = Delta u + u^2 + xi driven by space-time white noise in spatial dimension d.

Each binary tree T in the Picard expansion of u = Box^{-1}(u^2 + xi) with n >= 1
leaves (copies of white noise xi) has scaling homogeneity
  hom(d, n) = (n - 1) * ((7 - d) / 2) + (3 - d) / 2
under wave scaling (order 2, effective spacetime dimension d + 1, white noise
regularity -(d + 1)/2, convolution gain +2).

We prove:
1. Exact recursion: merging two subtrees of sizes n1, n2 via u^2 and applying
   Box^{-1} yields hom(d, n1 + n2) = hom(d, n1) + hom(d, n2) + 2.
2. Sub-criticality iff d <= 6: for natural d, hom(d, n) is strictly increasing
   in n iff d <= 6 (with d = 7 critical and d >= 8 supercritical).
3. Local sub-criticality (finiteness of negative-homogeneity trees): for d <= 6
   and any regularity threshold gamma : Q, there is an explicit finite bound N
   such that every tree with n > N leaves satisfies hom(d, n) >= gamma.
4. For d = 4, 5, 6 the base noise convolution has strictly negative regularity
   hom(d, 1) < 0 (requiring renormalization beyond the d = 2, 3 regime), while
   d <= 6 remains strictly sub-critical.
-/

theorem OMA.solution : type_of% @OMA.S_mo_471209.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d n1 n2
    unfold OMA.S_mo_471209.hom
    push_cast
    ring
  · intro d
    constructor
    · intro h
      have h0 := h 0
      unfold OMA.S_mo_471209.hom at h0
      push_cast at h0
      have hd : (d : ℚ) < 7 := by linarith
      have hd' : d < 7 := by exact_mod_cast hd
      omega
    · intro hd n
      unfold OMA.S_mo_471209.hom
      push_cast
      have hd' : (d : ℚ) ≤ 6 := by exact_mod_cast hd
      linarith
  · intro d hd n
    subst hd
    unfold OMA.S_mo_471209.hom
    norm_num
  · intro d hd γ
    have hstep : (1 / 2 : ℚ) ≤ (7 - (d : ℚ)) / 2 := by
      have hd' : (d : ℚ) ≤ 6 := by exact_mod_cast hd
      linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (γ - (3 - (d : ℚ)) / 2) + 1)
    refine ⟨N, fun n hn => ?_⟩
    unfold OMA.S_mo_471209.hom
    have hnat : (N : ℚ) + 1 ≤ (n : ℚ) := by
      have : N + 1 ≤ n := hn
      exact_mod_cast this
    have hnm1 : (0 : ℚ) ≤ (n : ℚ) - 1 := by linarith
    have hmul : ((n : ℚ) - 1) * (1 / 2) ≤ ((n : ℚ) - 1) * ((7 - (d : ℚ)) / 2) :=
      mul_le_mul_of_nonneg_left hstep hnm1
    linarith
  · intro d hd4 hd6
    unfold OMA.S_mo_471209.hom
    have h4 : (4 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd4
    have h6 : (d : ℚ) ≤ 6 := by exact_mod_cast hd6
    push_cast
    constructor <;> linarith
