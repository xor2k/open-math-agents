import OMAStatements.S_mo_70461

open OMA.S_mo_70461

theorem OMA.solution : type_of% @OMA.S_mo_70461.main := by
  intro F₁ F₂ _ equiv₁ equiv₂ subst bind eqNum evalGraph
    bind_congr bind_eq trans graph computable_bind fixed φ
  let θ (c : Nat.Partrec.Code) : F₁ := bind (evalGraph (Encodable.encode c)) φ
  let f (c : Nat.Partrec.Code) : Nat.Partrec.Code :=
    Nat.Partrec.Code.const (Encodable.encode (θ c))
  have hθ : Computable θ := by
    exact (computable_bind φ).comp (by exact?)
  have hf : Computable f := by
    have hc : Computable Nat.Partrec.Code.const := by
      have hp : Primrec Nat.Partrec.Code.const := by
        first
        | exact Nat.Partrec.Code.primrec_const
        | exact Nat.Partrec.Code.const_primrec
        | exact?
      exact hp.to_comp
    have he : Computable (Encodable.encode : F₁ → ℕ) := by
      exact?
    exact hc.comp (he.comp hθ)
  obtain ⟨c, hc⟩ := fixed f hf
  have hn : Encodable.encode (θ c) ∈ c.eval 0 := by
    rw [← hc]
    simp [f]
  refine ⟨θ c, trans _ _ _ ?_ (bind_eq φ _)⟩
  exact bind_congr _ _ _ (graph c _ hn)
