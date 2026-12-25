import OMAStatements.S_mo_343931

/-!
# Equivalence of level-K Hecke eigensheaves over cofiltered compact open subgroups

Source: https://mathoverflow.net/questions/343931
Credit: @Kay0k1

Proof that the common-refinement relation on a cofiltered pullback system of level-K objects
(and on automorphic character data (K, chi)) is an equivalence relation satisfying the universal
property of the filtered colimit.
-/

theorem OMA.solution : type_of% @OMA.S_mo_343931.main := by
  refine ⟨?_, ?_⟩
  · intro I _ _ hcof F pull hpull_id hpull_comp R hR_refl hR_symm hR_trans hR_pull
    dsimp only
    have heqv : Equivalence (fun p q : Σ i, F i =>
        ∃ (k : I) (h1 : k ≤ p.1) (h2 : k ≤ q.1), R k (pull h1 p.2) (pull h2 q.2)) := by
      constructor
      · rintro ⟨i, x⟩
        exact ⟨i, le_refl i, le_refl i, hR_refl i _⟩
      · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, h1, h2, h⟩
        exact ⟨k, h2, h1, hR_symm k h⟩
      · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨l, z⟩ ⟨k1, h1i, h1j, hr1⟩ ⟨k2, h2j, h2l, hr2⟩
        rcases hcof k1 k2 with ⟨k, hk1, hk2⟩
        refine ⟨k, hk1.trans h1i, hk2.trans h2l, ?_⟩
        have ha := hR_pull hk1 hr1
        have hb := hR_pull hk2 hr2
        rw [hpull_comp hk1 h1i, hpull_comp hk1 h1j] at ha
        rw [hpull_comp hk2 h2j, hpull_comp hk2 h2l] at hb
        exact hR_trans k ha hb
    refine ⟨heqv, ?_, ?_⟩
    · intro Y g hgR hgpull
      let S : Setoid (Σ i, F i) := ⟨_, heqv⟩
      let g_bar : Quotient S → Y :=
        Quotient.lift (fun p => g p.1 p.2) (by
          rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, h1, h2, hr⟩
          have h1' : g k (pull h1 x) = g i x := hgpull h1 x
          have h2' : g k (pull h2 y) = g j y := hgpull h2 y
          rw [← h1', ← h2']
          exact hgR k hr)
      refine ⟨g_bar, fun i x => rfl, ?_⟩
      intro f hf
      funext q
      refine Quotient.inductionOn q fun p => ?_
      exact hf p.1 p.2
    · intro hrefl i x y
      constructor
      · rintro ⟨k, h1, h2, hr⟩
        exact hrefl h1 hr
      · intro hr
        exact ⟨i, le_refl i, le_refl i, by rw [hpull_id, hpull_id]; exact hr⟩
  · intro G A _ _ I K _ hcof
    dsimp only
    constructor
    · rintro ⟨i, chi⟩
      exact ⟨i, le_refl (K i), le_refl (K i), rfl⟩
    · rintro ⟨i, c1⟩ ⟨j, c2⟩ ⟨k, h1, h2, h⟩
      exact ⟨k, h2, h1, h.symm⟩
    · rintro ⟨i, c1⟩ ⟨j, c2⟩ ⟨l, c3⟩ ⟨k1, h1i, h1j, he1⟩ ⟨k2, h2j, h2l, he2⟩
      rcases hcof k1 k2 with ⟨k, hk1, hk2⟩
      refine ⟨k, hk1.trans h1i, hk2.trans h2l, ?_⟩
      ext g
      have h1g : c1 ⟨g.1, (hk1.trans h1i) g.2⟩ = c2 ⟨g.1, (hk1.trans h1j) g.2⟩ :=
        DFunLike.congr_fun he1 ⟨g.1, hk1 g.2⟩
      have h2g : c2 ⟨g.1, (hk2.trans h2j) g.2⟩ = c3 ⟨g.1, (hk2.trans h2l) g.2⟩ :=
        DFunLike.congr_fun he2 ⟨g.1, hk2 g.2⟩
      exact h1g.trans h2g
