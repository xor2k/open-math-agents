import OMAStatements.S_mo_199168

theorem OMA.solution : type_of% @OMA.S_mo_199168.main := by
  constructor
  · intro G A B C _ _ _ _ _ _ _ _ d e hd he hed
    have norm_inv : ∀ (M : Type) [AddCommGroup M] [DistribMulAction G M] (x : M) (g : G),
        g • (∑ h : G, h • x) = ∑ h : G, h • x := by
      intro M _ _ x g
      rw [Finset.smul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => by simp [mul_smul])
    have fixed : ∀ (M : Type) [AddCommGroup M] [DistribMulAction G M],
        Function.Injective (fun x : M => Fintype.card G • x) → ∀ (x y : M),
        Fintype.card G • y = ∑ h : G, h • x → ∀ g : G, g • y = y := by
      intro M _ _ hinj x y hy g
      apply hinj
      show Fintype.card G • (g • y) = Fintype.card G • y
      rw [smul_comm, hy, norm_inv M]
    constructor
    · intro g b a hb
      refine ⟨by rw [he, hb, smul_zero], by rw [smul_add, hd]⟩
    · intro hA hB
      constructor
      · intro b hb hinvb
        choose a ha using hinvb
        obtain ⟨b', hb'⟩ := hB.2 (∑ h : G, h • b)
        obtain ⟨a', ha'⟩ := hA.2 (∑ h : G, a h)
        simp only at hb' ha'
        have hdiff : b' - b = d a' := by
          apply hB.1
          show Fintype.card G • (b' - b) = Fintype.card G • d a'
          rw [smul_sub, hb', ← map_nsmul, ha', map_sum]
          rw [← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun g _ => ha g)
        refine ⟨b', fixed B hB.1 b b' hb', ?_, a', hdiff⟩
        have : b' = b + d a' := by rw [← hdiff]; abel
        rw [this, map_add, hb, hed, add_zero]
      · intro a ha
        obtain ⟨a', ha'⟩ := hA.2 (∑ h : G, h • a)
        simp only at ha'
        refine ⟨a', fixed A hA.1 a a' ha', ?_⟩
        apply hB.1
        show Fintype.card G • d a' = Fintype.card G • d a
        rw [← map_nsmul, ha', map_sum, ← Finset.card_univ, ← Finset.sum_const]
        exact Finset.sum_congr rfl (fun g _ => by rw [hd, ha])
  · let d : ZMod 2 →+ ZMod 4 := ZMod.lift 2
      ⟨(Int.castAddHom (ZMod 4)).comp (AddMonoidHom.mulLeft (2 : ℤ)), by decide⟩
    refine ⟨d, ?_, ?_, ?_, ?_⟩
    · unfold Function.Injective
      decide
    · decide
    · decide
    · decide
