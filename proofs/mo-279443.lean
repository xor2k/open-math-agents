import OMAStatements.S_mo_279443

/-!
Source: https://mathoverflow.net/questions/279443
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the question asks whether the unique minimum Q(gamma) of the length function of a filling curve lies on the Teichmuller axis of the pseudo-Anosov Push(gamma). Formalized: the abstract equivariance mechanism governing such minimizers. For a group G acting on a set T and a function l with a unique strict minimizer Q: (1) the translated function l(g^-1 x) has the unique strict minimizer g Q (so Q(f(gamma)) = f Q(gamma) for mapping classes f); (2) if g preserves l, then g fixes Q, and therefore Q lies on no subset on which g acts without fixed points, in particular on no axis of g. Consequently any mapping class preserving the filling curve fixes Q(gamma) and is not pseudo-Anosov, and Q(gamma) is off the axis of every mapping class that preserves the length function. Not formalized: Teichmuller space, the Birman sequence, or the specific position of Q(gamma) relative to the axis of Push(gamma), which acts on the Teichmuller space of the punctured surface and does not preserve the length function there.
-/

theorem OMA.solution : type_of% @OMA.S_mo_279443.main := by
  intro G T _ _ l Q g hmin
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [inv_smul_smul]
    apply hmin
    intro h
    apply hx
    rw [← h, smul_inv_smul]
  · intro hinv
    have hfix : g • Q = Q := by
      by_contra h
      have := hmin (g • Q) h
      rw [hinv] at this
      exact lt_irrefl _ this
    exact ⟨hfix, fun L hL hQ => hL Q hQ hfix⟩
