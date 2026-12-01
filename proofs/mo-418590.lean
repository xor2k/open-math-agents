import OMAStatements.S_mo_418590

open Topology OMA.S_mo_418590

theorem OMA.solution : type_of% @OMA.S_mo_418590.main := by
  let : IndiscreteTopology Objects := ⟨rfl⟩
  have hparity : Continuous parity := continuous_induced_dom
  refine ⟨Inseparable.all, continuous_top, continuous_top, ?_, ?_, ?_, ?_⟩
  · apply continuous_induced_rng.2
    have h : parity ∘ identities = fun _ : Objects => false := by
      funext x
      simp [parity, identities]
    rw [h]
    exact continuous_const
  · apply continuous_induced_rng.2
    have h : parity ∘ inversion = parity := by
      funext a
      exact Bool.xor_comm _ _
    rw [h]
    exact hparity
  · apply continuous_induced_rng.2
    have hxor : Continuous (fun p : Bool × Bool => Bool.xor p.1 p.2) :=
      continuous_of_discreteTopology
    have hleft : Continuous (fun p : Composable => parity p.val.1) :=
      hparity.comp (continuous_fst.comp continuous_subtype_val)
    have hright : Continuous (fun p : Composable => parity p.val.2) :=
      hparity.comp (continuous_snd.comp continuous_subtype_val)
    convert hxor.comp (hleft.prodMk hright) using 1
    funext p
    have hmiddle : p.val.1.target = p.val.2.source := p.property
    change Bool.xor p.val.1.source.down p.val.2.target.down =
      Bool.xor (Bool.xor p.val.1.source.down p.val.1.target.down)
        (Bool.xor p.val.2.source.down p.val.2.target.down)
    rw [← hmiddle, Bool.xor_assoc, ← Bool.xor_assoc p.val.1.target.down,
      Bool.xor_self, Bool.false_xor]
  · rintro ⟨r, η, hη, hendpoints⟩
    let x : Objects := ⟨false⟩
    let y : Objects := ⟨true⟩
    have h : parity (η x) = parity (η y) :=
      ((Inseparable.all x y).map (hparity.comp hη)).eq
    simp only [parity, (hendpoints x).1, (hendpoints x).2,
      (hendpoints y).1, (hendpoints y).2] at h
    change Bool.xor r.down false = Bool.xor r.down true at h
    exact Bool.false_ne_true (Bool.xor_right_inj.mp h)
