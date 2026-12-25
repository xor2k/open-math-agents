import OMAStatements.S_mo_232763

open OMA.S_mo_232763

open Filter Topology

theorem ag_value_coe (n : ℕ) (f : (Fin n → ℂ) → ℂ) :
    Germ.value (f : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = f 0 := rfl

theorem ag_value_mul (n : ℕ) (a b : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) :
    Germ.value (a * b) = Germ.value a * Germ.value b := by
  induction a using Germ.inductionOn
  induction b using Germ.inductionOn
  rfl

theorem ag_value_add (n : ℕ) (a b : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) :
    Germ.value (a + b) = Germ.value a + Germ.value b := by
  induction a using Germ.inductionOn
  induction b using Germ.inductionOn
  rfl

theorem ag_value_sub (n : ℕ) (a b : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) :
    Germ.value (a - b) = Germ.value a - Germ.value b := by
  induction a using Germ.inductionOn
  induction b using Germ.inductionOn
  rfl

theorem ag_value_one (n : ℕ) : Germ.value (1 : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = 1 := rfl

theorem ag_unit (n : ℕ) (g : analyticGerms n) : IsUnit g ↔ Germ.value g.1 ≠ 0 := by
  constructor
  · intro h h0
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.1 h
    have e := congrArg (fun x : analyticGerms n => Germ.value x.1) hu
    simp only [Subring.coe_mul, Subring.coe_one, ag_value_mul, ag_value_one] at e
    rw [h0, zero_mul] at e
    exact zero_ne_one e
  · intro h
    obtain ⟨g, f, hf, rfl⟩ := g
    change f 0 ≠ 0 at h
    refine isUnit_iff_exists_inv.2 ⟨⟨((fun x => (f x)⁻¹ : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ),
      ⟨_, hf.inv h, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change ((fun x => f x * (f x)⁻¹ : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) =
      ((fun _ => 1 : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ)
    apply Germ.coe_eq.2
    filter_upwards [hf.continuousAt.eventually_ne h] with x hx
    exact mul_inv_cancel₀ hx

theorem ag_local (n : ℕ) : IsLocalRing (analyticGerms n) := by
  have : Nontrivial (analyticGerms n) := by
    refine ⟨0, 1, fun h => ?_⟩
    have e := congrArg (fun x : analyticGerms n => Germ.value x.1) h
    exact zero_ne_one (α := ℂ) e
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases h : Germ.value a.1 = 0
  · right
    rw [ag_unit]
    simp only [AddSubgroupClass.coe_sub, Subring.coe_one, ag_value_sub, ag_value_one, h]
    norm_num
  · left
    exact (ag_unit n a).2 h

theorem OMA.solution : type_of% @OMA.S_mo_232763.main := by
  intro n
  have := ag_local n
  refine ⟨this, ag_unit n, fun I hI => ?_⟩
  have : Nontrivial (analyticGerms n ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have hq : IsLocalRing (analyticGerms n ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have nu : ∀ h : analyticGerms n, Germ.value h.1 = 0 → ¬ IsUnit (Ideal.Quotient.mk I h) := by
    intro h h0 hu
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1 hu
    obtain ⟨k, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at hv
    have hm : h * k - 1 ∈ IsLocalRing.maximalIdeal (analyticGerms n) :=
      IsLocalRing.le_maximalIdeal hI hv
    apply (IsLocalRing.mem_maximalIdeal _).1 hm
    rw [ag_unit]
    simp only [AddSubgroupClass.coe_sub, Subring.coe_mul, Subring.coe_one, ag_value_sub,
      ag_value_mul, ag_value_one, h0]
    norm_num
  refine ⟨hq, fun a => ?_⟩
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hc : ∀ c : ℂ, Germ.value (g - constGerm n c).1 = Germ.value g.1 - c := by
    intro c
    rw [AddSubgroupClass.coe_sub, ag_value_sub]
    rfl
  refine ⟨Germ.value g.1, ?_, fun c h => ?_⟩
  · change ¬ IsUnit _
    rw [← map_sub]
    apply nu
    rw [hc, sub_self]
  · by_contra hne
    apply h
    rw [← map_sub]
    apply IsUnit.map
    rw [ag_unit, hc]
    exact sub_ne_zero.2 (Ne.symm hne)
