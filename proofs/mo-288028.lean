import OMAStatements.S_mo_288028

open OMA.S_mo_288028

theorem OMA.solution : type_of% @OMA.S_mo_288028.main := by
  classical
  intro P L G S _ cl k restriction h0 arf spinTheta parity lineSeries lineDegree
    sections uniqueSections noPencil
  let Bitangent := {l : L // ∃ D, restriction l = D + D}
  let OddSpin := {s : S // arf s = 1}
  have half_unique {l : L} {D E : P →₀ ℕ}
      (hD : restriction l = D + D) (hE : restriction l = E + E) : D = E := by
    ext p
    have h := congrArg (fun F : P →₀ ℕ => F p) (hD.symm.trans hE)
    simp only [Finsupp.add_apply] at h
    omega
  have half_data {l : L} {D : P →₀ ℕ} (hD : restriction l = D + D) :
      cl D + cl D = k ∧ h0 (cl D) = 1 := by
    have hcanonical := (lineSeries.2 (restriction l)).2 ⟨l, rfl⟩
    rw [hD, map_add] at hcanonical
    have hdegree := lineDegree l
    rw [hD, degree, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hdegree
    change degree D + degree D = 4 at hdegree
    have htwo : degree D = 2 := by omega
    have hpos := (sections (cl D)).2 ⟨D, rfl⟩
    have hle := noPencil D htwo
    exact ⟨hcanonical, by omega⟩
  let half (l : Bitangent) : P →₀ ℕ := l.property.choose
  have half_spec (l : Bitangent) : restriction l.val = half l + half l :=
    l.property.choose_spec
  let toSpin (l : Bitangent) : OddSpin :=
    let theta : {a : G // a + a = k} := ⟨cl (half l), (half_data (half_spec l)).1⟩
    ⟨spinTheta.symm theta, by
      rw [parity, spinTheta.apply_symm_apply]
      change (h0 (cl (half l)) : ZMod 2) = 1
      rw [(half_data (half_spec l)).2, Nat.cast_one]⟩
  have spin_class (l : Bitangent) : (spinTheta (toSpin l).val).val = cl (half l) := by
    simp [toSpin]
  have spin_class_of (l : Bitangent) (D : P →₀ ℕ) (hD : restriction l.val = D + D) :
      (spinTheta (toSpin l).val).val = cl D := by
    rw [spin_class, half_unique (half_spec l) hD]
  have inj : Function.Injective toSpin := by
    intro l m h
    have hclasses : cl (half l) = cl (half m) := by
      rw [← spin_class l, ← spin_class m, h]
    have hhalves := uniqueSections (half l) (half m) (half_data (half_spec l)).2 hclasses
    apply Subtype.ext
    apply lineSeries.1
    rw [half_spec l, half_spec m, hhalves]
  have surj : Function.Surjective toSpin := by
    intro s
    let theta := spinTheta s.val
    have hpos : 0 < h0 theta.val := by
      apply Nat.pos_of_ne_zero
      intro hzero
      have hparity := (parity s.val).symm.trans s.property
      change (h0 theta.val : ZMod 2) = 1 at hparity
      simp [hzero] at hparity
    obtain ⟨D, hD⟩ := (sections theta.val).1 hpos
    have hcanonical : cl (D + D) = k := by
      rw [map_add, hD]
      exact theta.property
    obtain ⟨l, hl⟩ := (lineSeries.2 (D + D)).1 hcanonical
    let b : Bitangent := ⟨l, D, hl⟩
    refine ⟨b, Subtype.ext (spinTheta.injective (Subtype.ext ?_))⟩
    exact (spin_class_of b D hl).trans hD
  exact ⟨Equiv.ofBijective toSpin ⟨inj, surj⟩, spin_class_of⟩
