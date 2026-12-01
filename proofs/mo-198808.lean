import OMAStatements.S_mo_198808

open scoped BigOperators

namespace OMA.S_mo_198808

open Equiv.Perm

private theorem reachable_iff {n : ℕ} (σ : Permutation n) (i j : Fin n) :
    (∃ k : ℕ, (σ ^ k) i = j) ↔ σ.SameCycle i j :=
  ⟨fun ⟨k, hk⟩ => ⟨k, by simpa only [zpow_natCast] using hk⟩,
    fun h => h.exists_nat_pow_eq⟩

private theorem orbitLength_conj {n : ℕ} (τ σ : Permutation n) (i : Fin n) :
    orbitLength (τ * σ * τ⁻¹) i = orbitLength σ (τ⁻¹ i) := by
  classical
  unfold orbitLength
  simp only [reachable_iff]
  apply Finset.card_equiv τ.symm
  intro j
  change j ∈ _ ↔ (τ⁻¹ j) ∈ _
  simp [sameCycle_conj]

private def relabel {n : ℕ} {F : Type*} [MulAction (Permutation n) F]
    {colors : ℕ → ℕ} (τ : Permutation n) (u : Objects n F colors) :
    Objects n F colors :=
  ⟨τ * u.1 * τ⁻¹, ⟨(τ • u.2.val.1, fun i => u.2.val.2 (τ⁻¹ i)), by
    refine ⟨?_, fun i => ?_⟩
    · simp [mul_smul, u.2.property.1]
    · change u.2.val.2 (τ.symm (τ (u.1 (τ⁻¹ i)))) = u.2.val.2 (τ⁻¹ i) ∧
        (u.2.val.2 (τ⁻¹ i)).val < colors (orbitLength (τ * u.1 * τ⁻¹) i)
      rw [τ.symm_apply_apply, orbitLength_conj]
      exact u.2.property.2 (τ⁻¹ i)⟩⟩

private theorem objects_ext {n : ℕ} {F : Type*} [MulAction (Permutation n) F]
    {colors : ℕ → ℕ} {u v : Objects n F colors}
    (hσ : u.1 = v.1) (hx : u.2.val.1 = v.2.val.1)
    (hc : u.2.val.2 = v.2.val.2) : u = v := by
  rcases u with ⟨σ, ⟨⟨x, c⟩, hu⟩⟩
  rcases v with ⟨τ, ⟨⟨y, d⟩, hv⟩⟩
  dsimp at hσ hx hc
  subst τ y d
  rfl

private abbrev relabelAction (n : ℕ) (F : Type*) [MulAction (Permutation n) F]
    (colors : ℕ → ℕ) : MulAction (Permutation n) (Objects n F colors) where
  smul := relabel
  one_smul u := by
    change relabel 1 u = u
    apply objects_ext
    · simp [relabel]
    · simp [relabel]
    · rfl
  mul_smul τ υ u := by
    change relabel (τ * υ) u = relabel τ (relabel υ u)
    apply objects_ext
    · simp [relabel, mul_assoc, mul_inv_rev]
    · simp [relabel, mul_smul]
    · rfl

private theorem action_cardinality (G X : Type*) [Group G] [Fintype G] [Finite X]
    [MulAction G X] :
    groupoidCardinality G X = (Nat.card X : ℚ) / (Fintype.card G : ℚ) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let : Fintype (Quotient (MulAction.orbitRel G X)) := Fintype.ofFinite _
  have hG : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcard := Fintype.card_congr (MulAction.selfEquivSigmaOrbits G X)
  rw [Fintype.card_sigma] at hcard
  unfold groupoidCardinality
  rw [Nat.card_eq_fintype_card, hcard, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q _
  rw [Nat.card_eq_fintype_card]
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := G) q.out
  have hq : (Fintype.card (MulAction.stabilizer G q.out) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  apply (eq_div_iff hG).2
  rw [← h, Nat.cast_mul, mul_left_comm, inv_mul_cancel₀ hq, mul_one]

private theorem orbitLength_le {n : ℕ} (σ : Permutation n) (i : Fin n) :
    orbitLength σ i ≤ n := by
  classical
  simpa [orbitLength] using Finset.card_le_univ
    (Finset.univ.filter fun j : Fin n => ∃ k : ℕ, (σ ^ k) i = j)

private theorem orbitLength_fixed {n : ℕ} {σ : Permutation n} {i : Fin n}
    (hi : σ i = i) : orbitLength σ i = 1 := by
  classical
  unfold orbitLength
  have h : (Finset.univ.filter fun j : Fin n => ∃ k : ℕ, (σ ^ k) i = j) = {i} := by
    ext j
    simp [pow_apply_eq_self_of_apply_eq_self hi, eq_comm]
  rw [h, Finset.card_singleton]

private theorem orbitLength_moved {n : ℕ} {σ : Permutation n} {i : Fin n}
    (hi : σ i ≠ i) : orbitLength σ i = (σ.cycleOf i).support.card := by
  classical
  unfold orbitLength
  congr 1
  ext j
  simp [reachable_iff, mem_support_cycleOf_iff' hi]

private abbrev CycleLabel {n : ℕ} (σ : Permutation n) :=
  Function.fixedPoints σ ⊕ ↥σ.cycleFactorsFinset

private def cycleLength {n : ℕ} {σ : Permutation n} : CycleLabel σ → ℕ
  | .inl _ => 1
  | .inr c => c.val.support.card

private noncomputable def cycleLabel {n : ℕ} (σ : Permutation n) (i : Fin n) :
    CycleLabel σ := by
  classical
  exact if h : σ i = i then .inl ⟨i, h⟩
    else .inr ⟨σ.cycleOf i, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr h)⟩

private theorem cycleLength_label {n : ℕ} (σ : Permutation n) (i : Fin n) :
    cycleLength (cycleLabel σ i) = orbitLength σ i := by
  classical
  by_cases h : σ i = i
  · simpa [cycleLabel, h, cycleLength] using (orbitLength_fixed h).symm
  · simpa [cycleLabel, h, cycleLength] using (orbitLength_moved h).symm

private theorem cycleLabel_eq_iff {n : ℕ} (σ : Permutation n) (i j : Fin n) :
    cycleLabel σ i = cycleLabel σ j ↔ σ.SameCycle i j := by
  classical
  by_cases hi : σ i = i
  · have h : σ.SameCycle i j ↔ i = j := by
      simp [← reachable_iff, pow_apply_eq_self_of_apply_eq_self hi]
    by_cases hj : σ j = j
    · simp [cycleLabel, hi, hj, h, Subtype.ext_iff]
    · simp [cycleLabel, hi, hj, h, show i ≠ j from fun e => hj (e ▸ hi)]
  · by_cases hj : σ j = j
    · have h : ¬ σ.SameCycle i j := fun h =>
        (notMem_support.mpr hj) (h.mem_support_iff.mp (mem_support.mpr hi))
      simp [cycleLabel, hi, hj, h]
    · simpa [cycleLabel, hi, hj] using
        (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr hi) (mem_support.mpr hj)).symm

private theorem cycleLabel_surjective {n : ℕ} (σ : Permutation n) :
    Function.Surjective (cycleLabel σ) := by
  classical
  rintro (x | c)
  · exact ⟨x.val, by simp [cycleLabel, show σ x.val = x.val from x.property]⟩
  · obtain ⟨i, hi⟩ := (mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support
    have hc := (eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c.val c.property i).2 hi
    have hm : σ i ≠ i := mem_support.mp (mem_cycleFactorsFinset_support_le c.property hi)
    exact ⟨i, by simp [cycleLabel, hm, Subtype.ext_iff, hc]⟩

private abbrev Colorings {n : ℕ} (σ : Permutation n) (colors : ℕ → ℕ) :=
  {c : Fin n → Fin (palette n colors) //
    ∀ i, c (σ i) = c i ∧ (c i).val < colors (orbitLength σ i)}

private theorem colors_le_palette {n : ℕ} {colors : ℕ → ℕ} {k : ℕ} (hk : k ≤ n) :
    colors k ≤ palette n colors :=
  Finset.le_sup (f := colors) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- A coloring is a choice from the palette of each cycle, including singleton cycles. -/
private noncomputable def coloringEquiv {n : ℕ} (σ : Permutation n) (colors : ℕ → ℕ) :
    Colorings σ colors ≃ (∀ l : CycleLabel σ, Fin (colors (cycleLength l))) := by
  classical
  let repr := (cycleLabel_surjective σ).hasRightInverse.choose
  have hrepr : Function.RightInverse repr (cycleLabel σ) :=
    (cycleLabel_surjective σ).hasRightInverse.choose_spec
  have hlen (l : CycleLabel σ) : orbitLength σ (repr l) = cycleLength l := by
    rw [← cycleLength_label, hrepr]
  have hstep (i : Fin n) : cycleLabel σ (σ i) = cycleLabel σ i :=
    (cycleLabel_eq_iff σ _ _).mpr SameCycle.rfl.apply_left
  have hconst (c : Colorings σ colors) (i j : Fin n) (h : cycleLabel σ i = cycleLabel σ j) :
      c.val i = c.val j := by
    obtain ⟨k, rfl⟩ := ((cycleLabel_eq_iff σ _ _).mp h).exists_nat_pow_eq
    clear h
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, (c.property _).1, ← ih]
  refine
    { toFun := fun c l => ⟨(c.val (repr l)).val, hlen l ▸ (c.property (repr l)).2⟩
      invFun := fun c => ⟨fun i => Fin.castLE (colors_le_palette (colors := colors)
        ((cycleLength_label σ i).symm ▸ orbitLength_le σ i)) (c (cycleLabel σ i)), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro i
    constructor
    · apply Fin.ext
      change (c (cycleLabel σ (σ i))).val = (c (cycleLabel σ i)).val
      rw [hstep]
    · simpa only [Fin.val_castLE, ← cycleLength_label σ i] using (c (cycleLabel σ i)).isLt
  · intro c
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact congrArg Fin.val (hconst c (repr (cycleLabel σ i)) i (hrepr _))
  · intro c
    funext l
    apply Fin.ext
    change (c (cycleLabel σ (repr l))).val = (c l).val
    rw [hrepr]

private theorem card_colorings {n : ℕ} (σ : Permutation n) (colors : ℕ → ℕ) :
    Nat.card (Colorings σ colors) =
      (σ.cycleType.map colors).prod * colors 1 ^ (n - σ.support.card) := by
  classical
  rw [Nat.card_congr (coloringEquiv σ colors), Nat.card_pi, Fintype.prod_sum_type]
  simp only [Nat.card_fin, cycleLength, Finset.prod_const, Finset.card_univ]
  rw [card_fixedPoints, Fintype.card_fin, sum_cycleType, mul_comm, cycleType_def,
    Multiset.map_map]
  rw [← Finset.attach_eq_univ]
  exact congrArg (· * colors 1 ^ (n - σ.support.card))
    (Finset.prod_attach σ.cycleFactorsFinset (fun c => colors c.support.card))

private theorem card_objects (n : ℕ) (F : Type*) [Fintype F] [MulAction (Permutation n) F]
    (colors : ℕ → ℕ) :
    Nat.card (Objects n F colors) = ∑ σ : Permutation n,
      Nat.card {x : F // σ • x = x} *
        ((σ.cycleType.map colors).prod * colors 1 ^ (n - σ.support.card)) := by
  classical
  change Nat.card (Σ σ : Permutation n, {p : F × (Fin n → Fin (palette n colors)) //
    σ • p.1 = p.1 ∧ ∀ i, p.2 (σ i) = p.2 i ∧ (p.2 i).val < colors (orbitLength σ i)}) = _
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Nat.card_congr (Equiv.subtypeProdEquivProd (p := fun x : F => σ • x = x)
    (q := fun c : Fin n → Fin (palette n colors) =>
      ∀ i, c (σ i) = c i ∧ (c i).val < colors (orbitLength σ i))),
    Nat.card_prod, card_colorings]

end OMA.S_mo_198808

open OMA.S_mo_198808 in
theorem OMA.solution : type_of% @OMA.S_mo_198808.main := by
  classical
  intro n F _ _ colors
  let finite : Finite (Objects n F colors) := by
    unfold Objects
    infer_instance
  let action := relabelAction n F colors
  refine ⟨finite, action, ?_, ?_⟩
  · intro τ u
    refine ⟨rfl, rfl, fun i => ?_⟩
    change u.2.val.2 (τ.symm (τ i)) = u.2.val.2 i
    rw [τ.symm_apply_apply]
  · rw [action_cardinality, card_objects, Fintype.card_perm, Fintype.card_fin]
    simp only [cycleContribution, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, mul_assoc]
