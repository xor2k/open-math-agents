import OMAStatements.S_mo_132679

open OMA.S_mo_132679

theorem OMA.solution : type_of% @OMA.S_mo_132679.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro v φ
    exact ⟨Classical.em _, fun h => ⟨h, h⟩⟩
  · let P (n : ℕ) := ∃ c : Nat.Partrec.Code,
      Encodable.encode c = n ∧ ¬ (c.eval n).Dom
    refine ⟨P, fun n => Classical.em _, ?_⟩
    intro f ⟨hf, hw⟩
    let g (n : ℕ) : Part ℕ := (cond (f n) (some 0) none : Option ℕ)
    have hg : Nat.Partrec g :=
      Partrec.nat_iff.mp ((hf.cond (Computable.const (some (0 : ℕ)))
        (Computable.const none)).ofOption)
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hg
    let n := Encodable.encode c
    have hP : P n ↔ ¬ (c.eval n).Dom := by
      constructor
      · rintro ⟨d, hd, h⟩
        have he : d = c := Encodable.encode_injective hd
        exact he ▸ h
      · intro h
        exact ⟨c, rfl, h⟩
    cases hfn : f n with
    | false =>
      apply (hw n).2 hfn
      apply hP.mpr
      rw [hc]
      exact (by simpa [g, hfn] using (Part.not_none_dom (α := ℕ)))
    | true =>
      apply hP.mp ((hw n).1 hfn)
      rw [hc]
      exact (by simpa [g, hfn] using Part.some_dom (0 : ℕ))
  · refine ⟨id, ?_⟩
    intro P Q e
    exact (Classical.em (if e then P else Q)).symm
  · intro σ hwin
    cases h : σ true false with
    | false =>
      have ht := hwin False True true false
      simp [h] at ht
    | true =>
      have ht := hwin True False true false
      simp [h] at ht
  · rintro Prov ⟨g, hg, hProv⟩ hSound
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hg
    have hSelf : Prov (Encodable.encode c) ↔ (c.eval (Encodable.encode c)).Dom := by
      rw [hc]
      exact hProv _
    have hNotProv : ¬ Prov (Encodable.encode c) := by
      intro hp
      exact hSound c hp (hSelf.mp hp)
    exact ⟨c, fun h => hNotProv (hSelf.mpr h), hNotProv⟩
