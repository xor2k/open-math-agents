import OMAStatements.S_mo_250991

/-!
Source: https://mathoverflow.net/questions/250991
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Degree-zero part of the Serre/Hochschild-Serre spectral sequence with local coefficients: a section of the local system invariant under the fiber group N descends to an action of G/N (depends only on cosets) and the N-invariants are G-stable. Group-action model of pi_1 only, not the full spectral sequence.
-/

theorem helper_250991 {G M : Type*} [Group G] [MulAction G M] (N : Subgroup G) [N.Normal]
    (x : M) (hx : ∀ n ∈ N, n • x = x) :
    (∀ g h : G, g⁻¹ * h ∈ N → g • x = h • x) ∧
    (∀ g : G, ∀ n ∈ N, n • (g • x) = g • x) := by
  constructor
  · intro g h hgh
    have : h = g * (g⁻¹ * h) := by group
    rw [this, mul_smul, hx _ hgh]
  · intro g n hn
    have hc : g⁻¹ * n * g ∈ N := by
      simpa using (‹N.Normal›.conj_mem n hn g⁻¹)
    calc n • (g • x) = g • ((g⁻¹ * n * g) • x) := by
          rw [← mul_smul, ← mul_smul]; congr 1; group
      _ = g • x := by rw [hx _ hc]

theorem OMA.solution : type_of% @OMA.S_mo_250991.main := @helper_250991
