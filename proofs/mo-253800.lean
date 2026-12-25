import OMAStatements.S_mo_253800

/-!
Source: https://mathoverflow.net/questions/253800
Credit: @Student, @Kay0k1

Proof of the Prym involution endomorphism-ring criterion on a 2-torsion-free
abelian group.

Scope caveat: Formalizes the exact integral lattice / endomorphism-ring
mechanism once the isotypic components have endomorphism ring Z and no cross-
homomorphisms. Does not formalize the moduli space R_g or generic monodromy.
-/

open OMA.S_mo_253800

theorem OMA.solution : type_of% @OMA.S_mo_253800.main := by
  intro L _ σ hinv h2tf
  refine ⟨?_, ?_, ?_⟩
  · -- L_+ ∩ L_- = 0
    intro x hxp hxm
    change σ x = x at hxp
    change σ x = -x at hxm
    have hsum : x + x = 0 := by
      have : x = -x := hxp.symm.trans hxm
      exact add_eq_zero_iff_eq_neg.mpr this
    have h2 : (2 : ℤ) • x = 0 := by
      simpa [two_zsmul] using hsum
    exact h2tf x h2
  · -- 2 x = (x + σ x) + (x - σ x)
    intro x
    refine ⟨?_, ?_, ?_⟩
    · change σ (x + σ x) = x + σ x
      rw [map_add, hinv, add_comm]
    · change σ (x - σ x) = -(x - σ x)
      rw [map_sub, hinv]
      abel
    · rw [two_zsmul]
      abel
  · -- Action of f with eigenvalues (lam, mu)
    intro f lam mu hfp hfm
    have htwice : ∀ x : L, (2 : ℤ) • f x = (lam + mu) • x + (lam - mu) • σ x := by
      intro x
      have hplus : σ (x + σ x) = x + σ x := by rw [map_add, hinv, add_comm]
      have hminus : σ (x - σ x) = -(x - σ x) := by rw [map_sub, hinv]; abel
      have h2x : (2 : ℤ) • x = (x + σ x) + (x - σ x) := by rw [two_zsmul]; abel
      calc (2 : ℤ) • f x
          = f ((2 : ℤ) • x) := (map_zsmul f 2 x).symm
        _ = f ((x + σ x) + (x - σ x)) := by rw [h2x]
        _ = f (x + σ x) + f (x - σ x) := map_add f _ _
        _ = lam • (x + σ x) + mu • (x - σ x) := by rw [hfp _ hplus, hfm _ hminus]
        _ = (lam + mu) • x + (lam - mu) • σ x := by
              rw [smul_add, smul_sub, add_zsmul, sub_zsmul]
              abel
    refine ⟨htwice, ?_⟩
    intro ⟨x₀, hx₀⟩
    have heven : Even (lam - mu) := by
      by_contra hodd
      have hmod : (lam - mu) % 2 = 1 := by
        rw [Int.even_iff] at hodd
        omega
      let k : ℤ := (lam - mu) / 2
      let m : ℤ := (lam + mu) / 2
      have hlm1 : lam - mu = 2 * k + 1 := by omega
      have hlm2 : lam + mu = 2 * m + 1 := by omega
      have h0 := htwice x₀
      rw [hlm1, hlm2] at h0
      have hrhs : (2 * m + 1) • x₀ + (2 * k + 1) • σ x₀ =
          (2 : ℤ) • (m • x₀ + k • σ x₀) + (x₀ + σ x₀) := by
        rw [add_zsmul, add_zsmul, one_zsmul, one_zsmul, smul_add, mul_zsmul, mul_zsmul]
        abel
      rw [hrhs] at h0
      have hdiv : x₀ + σ x₀ = (2 : ℤ) • (f x₀ - (m • x₀ + k • σ x₀)) := by
        rw [smul_sub]
        exact eq_sub_of_add_eq' h0.symm
      exact hx₀ _ hdiv
    refine ⟨heven, ?_⟩
    obtain ⟨b, hb⟩ := heven
    refine ⟨b + mu, b, ?_⟩
    intro x
    apply sub_eq_zero.mp
    apply h2tf (f x - ((b + mu) • x + b • σ x))
    rw [smul_sub, htwice x]
    have hlam : lam - mu = b + b := hb
    have hplus : lam + mu = 2 * (b + mu) := by omega
    have hminus : lam - mu = 2 * b := by omega
    rw [hplus, hminus, smul_add, mul_zsmul, mul_zsmul]
    abel
