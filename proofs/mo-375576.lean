import OMAStatements.S_mo_375576

open OMA.S_mo_375576

private lemma part1 (A : Type) [CommRing A] (h : ∃ u : Aˣ, IsUnit ((u : A) ^ 2 - 1)) :
    N A = ⊤ := by
  rcases h with ⟨u, hu⟩
  rcases hu with ⟨v, hv⟩
  rw [eq_top_iff]
  intro x _
  refine AddSubgroup.subset_closure ⟨u, (v⁻¹ : Aˣ) * x, ?_⟩
  have hmul : ((u : A) ^ 2 - 1) * (v⁻¹ : Aˣ) = 1 := by
    rw [← hv]
    exact Units.mul_inv v
  calc
    x = 1 * x := (one_mul x).symm
    _ = (((u : A) ^ 2 - 1) * (v⁻¹ : Aˣ)) * x := by rw [hmul]
    _ = (u : A) ^ 2 * ((v⁻¹ : Aˣ) * x) - (v⁻¹ : Aˣ) * x := by ring

private lemma exists_ne_zero_one_neg_one {k : Type*} [Field k]
    (h : ∃ a b c d : k, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    ∃ r : k, r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 := by
  rcases h with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩
  by_contra! H
  have step : ∀ x : k, x = 0 ∨ x = 1 ∨ x = -1 := fun x => by
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · by_cases hx1 : x = 1
      · exact Or.inr (Or.inl hx1)
      · exact Or.inr (Or.inr (H x hx0 hx1))
  rcases step a with ha | ha | ha <;>
  rcases step b with hb | hb | hb <;>
  rcases step c with hc | hc | hc <;>
  rcases step d with hd | hd | hd <;>
  simp_all

private lemma part2 (A : Type) [CommRing A] [IsLocalRing A]
    (h : ∃ a b c d : IsLocalRing.ResidueField A,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    N A = ⊤ := by
  rcases exists_ne_zero_one_neg_one h with ⟨r, hr0, hr1, hrm1⟩
  rcases Ideal.Quotient.mk_surjective r with ⟨x, rfl⟩
  have hx : IsUnit x := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    exact hr0 (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  let u := hx.unit
  apply part1 A
  refine ⟨u, ?_⟩
  rw [← IsLocalRing.notMem_maximalIdeal]
  intro hmem
  have hres : Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) ((u : A) ^ 2 - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub, map_pow, map_one] at hres
  have hu_eq : (u : A) = x := hx.unit_spec
  rw [hu_eq] at hres
  let q := Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) x
  have hfac : (q - 1) * (q + 1) = 0 := by
    calc
      (q - 1) * (q + 1) = q ^ 2 - 1 := by ring
      _ = 0 := hres
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact hr1 (sub_eq_zero.mp h1)
  · exact hrm1 (eq_neg_of_add_eq_zero_left h2)

private lemma zmod3_unit_sq (u : (ZMod 3)ˣ) : (u : ZMod 3) ^ 2 = 1 := by
  rcases u with ⟨val, inv, hv, _⟩
  match val with
  | ⟨0, _⟩ =>
    change (0 : ZMod 3) * inv = 1 at hv
    rw [zero_mul] at hv
    exact absurd hv (by decide)
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

private lemma part3 : N (ZMod 3) = ⊥ := by
  unfold N
  rw [eq_bot_iff, AddSubgroup.closure_le]
  rintro x ⟨u, a, rfl⟩
  simp [zmod3_unit_sq u]

private lemma zmod2_unit_sq (u : (ZMod 2)ˣ) : (u : ZMod 2) ^ 2 = 1 := by
  rcases u with ⟨val, inv, hv, _⟩
  match val with
  | ⟨0, _⟩ =>
    change (0 : ZMod 2) * inv = 1 at hv
    rw [zero_mul] at hv
    exact absurd hv (by decide)
  | ⟨1, _⟩ => rfl

private lemma part4 : N (ZMod 2) = ⊥ := by
  unfold N
  rw [eq_bot_iff, AddSubgroup.closure_le]
  rintro x ⟨u, a, rfl⟩
  simp [zmod2_unit_sq u]

theorem OMA.solution : type_of% @OMA.S_mo_375576.main :=
  ⟨part1, part2, part3, part4⟩
