import OMAStatements.S_mo_293366

private theorem smul_eq_zero_iff_corner
    {k A V : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V]
    [IsSimpleModule A V] {e : A}
    (hcorner : ∀ a : A, ∃ c : k, e * a * e = algebraMap k A c * e)
    {x : V} (hx : x ≠ 0) (hfix : e • x = x) (a : A) :
    a • x = 0 ↔ ∀ b : A, e * (b * a) * e = 0 := by
  have hact (b : A) : (e * (b * a) * e) • x = e • (b • (a • x)) := by
    rw [mul_smul, hfix, mul_smul, mul_smul]
  constructor
  · intro ha b
    obtain ⟨c, hc⟩ := hcorner (b * a)
    have hcx : c • x = 0 := calc
      c • x = (e * (b * a) * e) • x := by
        rw [hc, mul_smul, hfix, algebraMap_smul A]
      _ = 0 := by rw [hact, ha, smul_zero, smul_zero]
    have hc0 : c = 0 := (smul_eq_zero.mp hcx).resolve_right hx
    simp [hc, hc0]
  · intro h
    by_contra ha
    obtain ⟨b, hb⟩ := IsSimpleModule.toSpanSingleton_surjective A ha x
    change b • (a • x) = x at hb
    exact hx (by simpa only [h b, zero_smul, hb, hfix] using (hact b).symm)

theorem OMA.solution : type_of% @OMA.S_mo_293366.main := by
  intro k A M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e he hcorner
  rintro ⟨m, hm⟩ ⟨n, hn⟩
  let f := LinearMap.toSpanSingleton A M (e • m)
  let g := LinearMap.toSpanSingleton A N (e • n)
  have hker : LinearMap.ker f = LinearMap.ker g := by
    apply SetLike.ext
    intro a
    change a • (e • m) = 0 ↔ a • (e • n) = 0
    rw [smul_eq_zero_iff_corner hcorner hm (by rw [← mul_smul, he]),
      smul_eq_zero_iff_corner hcorner hn (by rw [← mul_smul, he])]
  exact ⟨(f.quotKerEquivOfSurjective (IsSimpleModule.toSpanSingleton_surjective A hm)).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans
      (g.quotKerEquivOfSurjective (IsSimpleModule.toSpanSingleton_surjective A hn)))⟩
