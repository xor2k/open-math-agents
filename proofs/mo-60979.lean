import OMAStatements.S_mo_60979

open OMA.S_mo_60979

theorem OMA.solution : type_of% @OMA.S_mo_60979.main := by
  intro K _
  have descend : ∀ f : Model K → K,
      (∀ (W V : Model K) (C : WeierstrassCurve.VariableChange K),
        C • W.val = V.val → f W = f V) ↔
      ∃! g : Classes K → K, ∀ W, g (classOf W) = f W := by
    intro f
    constructor
    · intro hf
      let g : Classes K → K := Quotient.lift f (by
        rintro W V ⟨C, h⟩
        exact hf W V C h)
      have hg : ∀ W, g (classOf W) = f W := fun _ => rfl
      refine ⟨g, hg, ?_⟩
      intro g' hg'
      funext q
      refine Quotient.inductionOn q ?_
      intro W
      exact (hg' W).trans (hg W).symm
    · rintro ⟨g, hg, _⟩ W V C h
      have hq : classOf W = classOf V :=
        Quotient.sound (show (modelSetoid K).r W V from ⟨C, h⟩)
      exact (hg W).symm.trans ((congrArg g hq).trans (hg V))
  refine ⟨descend, (descend jValue).mp ?_⟩
  rintro ⟨W, hW⟩ ⟨V, hV⟩ C h
  change C • W = V at h
  subst V
  letI : W.IsElliptic := hW
  letI : (C • W).IsElliptic := hV
  change W.j = (C • W).j
  symm
  exact?
