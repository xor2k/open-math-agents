import OMAStatements.S_mo_312857

namespace OMA.Mo312857Proof

open OMA.S_mo_312857

private def Admits {n : ℕ} (I J : Interval n) : Prop :=
  left J ≤ left I ∧ left I ≤ right J ∧ right J ≤ right I

private theorem left_le_right {n : ℕ} (I : Interval n) : left I ≤ right I :=
  Nat.le_of_lt_succ I.2.isLt

private theorem interval_ext {n : ℕ} {I J : Interval n}
    (hl : left I = left J) (hr : right I = right J) : I = J := by
  rcases I with ⟨b, a⟩
  rcases J with ⟨d, c⟩
  have hb : b = d := Fin.ext hr
  subst d
  have ha : a = c := Fin.ext hl
  subst c
  rfl

private theorem common_left {n : ℕ} {I J : Interval n} (h : Admits I J) :
    Contains I (left I) ∧ Contains J (left I) :=
  ⟨⟨le_rfl, left_le_right I⟩, h.1, h.2.1⟩

private theorem map_line {k : Type} [Field k] {n : ℕ} {I J : Interval n}
    (h : Admits I J) (f : ℕ → k) :
    IsMap k I J f ↔ Line k (canonical k I J) f := by
  constructor
  · intro hf
    refine ⟨f (left I), funext fun t => ?_⟩
    by_cases ht : Contains I t ∧ Contains J t
    · have hp := common_left h
      have he := hf.2 (left I) t ht.1.1
      simpa [canonical, transition, hp.1, hp.2, ht.1, ht.2] using he.symm
    · simp [canonical, ht, hf.1 t ht]
  · rintro ⟨c, rfl⟩
    refine ⟨fun t ht => by simp [canonical, ht], ?_⟩
    intro s t hst
    by_cases hs : Contains I s ∧ Contains J s <;>
      by_cases ht : Contains I t ∧ Contains J t
    · simp [canonical, transition, hs, ht]
    · have hJ : ¬ Contains J t := by
        intro hjt
        exact ht ⟨⟨hs.1.1.trans hst, hjt.2.trans h.2.2⟩, hjt⟩
      simp [canonical, transition, hs, hJ]
    · have hI : ¬ Contains I s := by
        intro his
        exact hs ⟨his, ⟨h.1.trans his.1, hst.trans ht.2.2⟩⟩
      simp [canonical, transition, ht, hI]
    · simp [canonical, hs, ht]

private theorem map_zero {k : Type} [Field k] {n : ℕ} {I J : Interval n}
    (h : ¬ Admits I J) (f : ℕ → k) : IsMap k I J f ↔ f = 0 := by
  constructor
  · intro hf
    funext t
    change f t = 0
    by_cases ht : Contains I t ∧ Contains J t
    · by_cases hl : left J ≤ left I
      · have hr : right I < right J :=
          lt_of_not_ge (fun hr => h ⟨hl, ht.1.1.trans ht.2.2, hr⟩)
        have hj : Contains J (right J) := ⟨ht.2.1.trans ht.2.2, le_rfl⟩
        have hi : ¬ Contains I (right J) := fun hi => (not_le_of_gt hr) hi.2
        simpa [transition, ht.1, ht.2, hj, hi] using (hf.2 t (right J) ht.2.2)
      · have hi : Contains I (left I) := ⟨le_rfl, left_le_right I⟩
        have hj : ¬ Contains J (left I) := fun hj => hl hj.1
        simpa [transition, ht.1, ht.2, hj, hi] using (hf.2 (left I) t ht.1.1).symm
    · exact hf.1 t ht
  · rintro rfl
    exact ⟨by simp, by simp⟩

private theorem arrow_iff {k : Type} [Field k] {n : ℕ} {I J : Interval n}
    (hne : I ≠ J) : OneArrowEnd k I J ↔ Admits I J := by
  constructor
  · rintro ⟨_, _, ⟨g, hg, hmap⟩, _⟩
    by_contra h
    apply hg
    apply (map_zero h g).mp
    exact (hmap g).mpr ⟨1, funext fun t => (one_mul (g t)).symm⟩
  · intro h
    have hr : ¬ Admits J I := by
      intro hr
      exact hne (interval_ext (hr.1.antisymm h.1) (hr.2.2.antisymm h.2.2))
    refine ⟨map_line ⟨le_rfl, left_le_right I, le_rfl⟩,
      map_line ⟨le_rfl, left_le_right J, le_rfl⟩, ⟨canonical k I J, ?_, map_line h⟩,
      map_zero hr⟩
    intro hz
    have he := congrFun hz (left I)
    simp [canonical, common_left h] at he

private abbrev WithHom (n : ℕ) :=
  {p : Interval n × Interval n // Admits p.1 p.2}

private abbrev DistinctHom (n : ℕ) :=
  {p : Interval n × Interval n // p.1 ≠ p.2 ∧ Admits p.1 p.2}

private def splitHom (n : ℕ) : WithHom n ≃ DistinctHom n ⊕ Interval n :=
  (Equiv.sumCompl (fun p : WithHom n => p.val.1 ≠ p.val.2)).symm.trans <|
    Equiv.sumCongr
      { toFun := fun p => ⟨p.val.val, p.property, p.val.property⟩
        invFun := fun p => ⟨⟨p.val, p.property.2⟩, p.property.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      { toFun := fun p => p.val.val.1
        invFun := fun I => ⟨⟨(I, I), le_rfl, left_le_right I, le_rfl⟩, by simp⟩
        left_inv := by
          rintro ⟨⟨⟨I, J⟩, _⟩, he⟩
          have h : I = J := not_ne_iff.mp he
          subst J
          rfl
        right_inv := fun _ => rfl }

private def mkInterval {n : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < n) :
    Interval n :=
  ⟨⟨b, hb⟩, ⟨a, Nat.lt_succ_of_le hab⟩⟩

private def intervalToEmb {n : ℕ} (I : Interval n) : Fin 2 ↪o Fin (n + 1) := by
  have h := left_le_right I
  have hb : right I < n := I.1.isLt
  refine OrderEmbedding.ofStrictMono
    ![⟨left I, by omega⟩, ⟨right I + 1, by omega⟩] ?_
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  change left I < right I + 1
  omega

private def intervalOfEmb {n : ℕ} (e : Fin 2 ↪o Fin (n + 1)) : Interval n := by
  have h : (e 0).val < (e 1).val := e.strictMono (by decide : (0 : Fin 2) < 1)
  have hb := (e 1).isLt
  exact mkInterval (e 0).val ((e 1).val - 1) (by omega) (by omega)

private def intervalEquiv (n : ℕ) : Interval n ≃ (Fin 2 ↪o Fin (n + 1)) where
  toFun := intervalToEmb
  invFun := intervalOfEmb
  left_inv := by
    intro I
    apply interval_ext
    · rfl
    · change right I + 1 - 1 = right I
      omega
  right_inv := by
    intro e
    apply RelEmbedding.ext
    intro i
    apply Fin.ext
    have h : (e 0).val < (e 1).val := e.strictMono (by decide : (0 : Fin 2) < 1)
    fin_cases i
    · rfl
    · change (e 1).val - 1 + 1 = (e 1).val
      omega

private def withHomToEmb {n : ℕ} (p : WithHom n) : Fin 4 ↪o Fin (n + 3) := by
  have h₁ := p.property.1
  have h₂ := p.property.2.1
  have h₃ := p.property.2.2
  have hb : right p.val.1 < n := p.val.1.1.isLt
  refine OrderEmbedding.ofStrictMono
    ![⟨left p.val.2, by omega⟩, ⟨left p.val.1 + 1, by omega⟩,
      ⟨right p.val.2 + 2, by omega⟩, ⟨right p.val.1 + 3, by omega⟩] ?_
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · change left p.val.2 < left p.val.1 + 1
    omega
  · change left p.val.1 + 1 < right p.val.2 + 2
    omega
  · change right p.val.2 + 2 < right p.val.1 + 3
    omega

private theorem embSteps {r : ℕ} (e : Fin 4 ↪o Fin r) :
    (e 0).val < (e 1).val ∧ (e 1).val < (e 2).val ∧ (e 2).val < (e 3).val :=
  ⟨e.strictMono (by decide : (0 : Fin 4) < 1),
    e.strictMono (by decide : (1 : Fin 4) < 2),
    e.strictMono (by decide : (2 : Fin 4) < 3)⟩

private def withHomOfEmb {n : ℕ} (e : Fin 4 ↪o Fin (n + 3)) : WithHom n := by
  have h₁ := (embSteps e).1
  have h₂ := (embSteps e).2.1
  have h₃ := (embSteps e).2.2
  have hb := (e 3).isLt
  refine ⟨(mkInterval ((e 1).val - 1) ((e 3).val - 3) (by omega) (by omega),
    mkInterval (e 0).val ((e 2).val - 2) (by omega) (by omega)), ?_⟩
  change (e 0).val ≤ (e 1).val - 1 ∧
    (e 1).val - 1 ≤ (e 2).val - 2 ∧ (e 2).val - 2 ≤ (e 3).val - 3
  omega

private def withHomEquiv (n : ℕ) : WithHom n ≃ (Fin 4 ↪o Fin (n + 3)) where
  toFun := withHomToEmb
  invFun := withHomOfEmb
  left_inv := by
    intro p
    apply Subtype.ext
    apply Prod.ext
    · apply interval_ext
      · change left p.val.1 + 1 - 1 = left p.val.1
        omega
      · change right p.val.1 + 3 - 3 = right p.val.1
        omega
    · apply interval_ext
      · rfl
      · change right p.val.2 + 2 - 2 = right p.val.2
        omega
  right_inv := by
    intro e
    apply RelEmbedding.ext
    intro i
    apply Fin.ext
    obtain ⟨h₁, h₂, h₃⟩ := embSteps e
    fin_cases i
    · rfl
    · change (e 1).val - 1 + 1 = (e 1).val
      omega
    · change (e 2).val - 2 + 2 = (e 2).val
      omega
    · change (e 3).val - 3 + 3 = (e 3).val
      omega

private def finsetEquiv (r n : ℕ) :
    (Fin r ↪o Fin n) ≃ {s : Finset (Fin n) // s.card = r} where
  toFun e := ⟨Finset.univ.map e.toEmbedding, by simp⟩
  invFun s := s.val.orderEmbOfFin s.property
  left_inv e := by
    symm
    apply Finset.orderEmbOfFin_unique'
    intro i
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  right_inv s := Subtype.ext (Finset.map_orderEmbOfFin_univ s.val s.property)

private theorem card_orderEmb (r n : ℕ) :
    Nat.card (Fin r ↪o Fin n) = n.choose r := by
  rw [Nat.card_congr (finsetEquiv r n)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]

end OMA.Mo312857Proof

open OMA.S_mo_312857 OMA.Mo312857Proof in
theorem OMA.solution : type_of% @OMA.S_mo_312857.main := by
  intro k _ m
  have e : {p : Interval (m + 1) × Interval (m + 1) //
      p.1 ≠ p.2 ∧ OneArrowEnd k p.1 p.2} ≃ DistinctHom (m + 1) :=
    Equiv.subtypeEquivRight (fun p => and_congr_right (fun h => arrow_iff h))
  rw [Nat.card_congr e]
  have hsum := Nat.card_congr (splitHom (m + 1))
  rw [Nat.card_sum, Nat.card_congr (withHomEquiv (m + 1)), card_orderEmb,
    Nat.card_congr (intervalEquiv (m + 1)), card_orderEmb] at hsum
  change (m + 4).choose 4 = Nat.card (DistinctHom (m + 1)) + (m + 2).choose 2 at hsum
  have h₄ : 24 * (m + 4).choose 4 = (m + 4) * (m + 3) * (m + 2) * (m + 1) := by
    rw [← show Nat.factorial 4 = 24 by decide, ← Nat.descFactorial_eq_factorial_mul_choose]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero,
      show m + 4 - 3 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 - 1 = m + 3 by omega, Nat.sub_zero]
    ring
  have h₂ : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
    change Nat.factorial 2 * (m + 2).choose 2 = _
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero,
      show m + 2 - 1 = m + 1 by omega, Nat.sub_zero]
    ring
  have hp : (m + 4) * (m + 3) * (m + 2) * (m + 1) =
      m * (m + 1) * (m + 2) * (m + 7) + 12 * ((m + 2) * (m + 1)) := by ring
  omega
