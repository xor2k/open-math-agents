import OMAStatements.S_mo_445087

open OMA.S_mo_445087 in
theorem OMA.solution : type_of% @OMA.S_mo_445087.main := by
  refine ⟨?_, by decide⟩
  intro H addH zeroH z hA hC h0 hI
  haveI : Std.Associative addH := ⟨hA⟩
  haveI : Std.Commutative addH := ⟨hC⟩
  have h0' : ∀ x, addH zeroH x = x := fun x => by rw [hC]; exact h0 x
  have hzz : ∀ a b, addH (addH a b) b = a := by intro a b; rw [hA, hI, h0]
  have hF : ∀ (L : List H) a, L.foldl addH a = addH a (L.foldl addH zeroH) := by
    intro L; induction L with
    | nil => intro a; simp [h0]
    | cons x L ih =>
      intro a; simp only [List.foldl_cons]; rw [ih, ih (addH zeroH x), h0', hA]
  have hpar : ∀ a b, parityBool (a + b) = xor (parityBool a) (parityBool b) := by
    intro a b
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [parityBool, Nat.add_mod, ha, hb]
  have P4 : ∀ L₁ L₂ : List H,
      johnsonLift addH zeroH z (L₁ ++ L₂) =
        addH (johnsonLift addH zeroH z L₁) (johnsonLift addH zeroH z L₂) := by
    intro L₁ L₂
    unfold johnsonLift
    rw [List.foldl_append, hF L₂ (L₁.foldl addH zeroH), List.length_append, hpar]
    generalize L₁.foldl addH zeroH = A
    generalize L₂.foldl addH zeroH = B
    cases parityBool L₁.length <;> cases parityBool L₂.length <;> simp [h0]
    · ac_rfl
    · ac_rfl
    · rw [show addH (addH A z) (addH B z) = addH (addH A B) (addH z z) by ac_rfl, hI, h0]
  have Ls : ∀ x, johnsonLift addH zeroH z [x] = addH x z := by
    intro x; simp [johnsonLift, parityBool, h0']
  have P1 : ∀ u v t : H, t = addH (addH u v) z →
      johnsonLift addH zeroH z [u, v] = johnsonLift addH zeroH z [t] := by
    intro u v t ht
    rw [show [u, v] = [u] ++ [v] from rfl, P4, Ls, Ls, Ls, ht]
    rw [show addH (addH u z) (addH v z) = addH (addH u v) (addH z z) by ac_rfl, hI, h0, hzz]
  have P2 : ∀ L₁ L₂ : List H, johnsonMove addH zeroH z L₁ L₂ →
      johnsonLift addH zeroH z L₁ = johnsonLift addH zeroH z L₂ := by
    intro L₁ L₂ h
    rcases h with ⟨hl, hs⟩ | ⟨rest, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨u, v, t, rest, h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · unfold johnsonLift; rw [hl, hs]
    · rw [h1, h2, show z :: rest = [z] ++ rest from rfl, P4, Ls, hI, h0']
    · rw [h1, h2, show z :: rest = [z] ++ rest from rfl, P4, Ls, hI, h0']
    · have ht : t = addH (addH u v) z := by
        rw [← h, hC (addH u v) (addH t (addH u v)), hzz]
      rw [h1, h2, show u :: v :: rest = [u, v] ++ rest from rfl,
        show t :: rest = [t] ++ rest from rfl, P4, P4, P1 u v t ht]
    · have ht : t = addH (addH u v) z := by
        rw [← h, hC (addH u v) (addH t (addH u v)), hzz]
      rw [h1, h2, show u :: v :: rest = [u, v] ++ rest from rfl,
        show t :: rest = [t] ++ rest from rfl, P4, P4, P1 u v t ht]
  refine ⟨P1, P2, ?_, P4, ?_, ?_⟩
  · intro chain
    induction chain with
    | nil => intro L₁ L₂ h; simp at h
    | cons a rest ih =>
      intro L₁ L₂ h1 h2 hc
      cases rest with
      | nil =>
        simp at h1 h2; subst h1 h2; rfl
      | cons b rest' =>
        simp at h1; subst h1
        rw [P2 _ _ hc.1]
        exact ih b L₂ rfl (by simpa using h2) hc.2
  · intro ξ hξ hξ0 hξz
    constructor
    · intro L₁ L₂; unfold spinQuad; rw [P4, hξ]
    · intro L₁ L₂ L₃ k h
      unfold spinQuad; rw [h, hξ, hξ]
      by_cases hk : parityBool k = true <;> simp [hk, hξ0, hξz]
  · intro ξ₁ ξ₂ _ _ h1 h2
    exact ⟨by rw [h1, h2]; rfl, fun L => rfl⟩
