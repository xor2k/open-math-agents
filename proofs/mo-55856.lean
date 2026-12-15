import OMAStatements.S_mo_55856

open OMA.S_mo_55856 CongruenceSubgroup Filter Matrix
namespace OMA_Helpers
noncomputable section

-- The quotient is a finitely generated abelian group of exponent dividing five.
theorem finite_homology : Finite (H1 11 5) := by
  let : Group.FG (SpecialLinearGroup (Fin 2) ℤ) :=
    Group.fg_iff.mpr ⟨_, SpecialLinearGroup.SL2Z_generators, by simp⟩
  let : (Gamma0 11).FiniteIndex :=
    Subgroup.finiteIndex_of_le (H := Gamma 11) fun g hg =>
      Gamma0_mem.mpr (Gamma_mem.mp hg).2.2.1
  let q := QuotientGroup.mk' (relations 11 5)
  have hc : ∀ a b : H1 11 5, a * b = b * a := by
    intro a b
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (relations 11 5) a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (relations 11 5) b
    have hm : x * y * x⁻¹ * y⁻¹ ∈ relations 11 5 :=
      Subgroup.subset_normalClosure (Or.inr (Or.inl ⟨x, y, rfl⟩))
    have he : q (x * y * x⁻¹ * y⁻¹) = 1 := QuotientGroup.eq_one_iff _ |>.mpr hm
    simp only [map_mul, map_inv, mul_inv_eq_iff_eq_mul, one_mul] at he
    exact he
  let : CommGroup (H1 11 5) := { (inferInstance : Group (H1 11 5)) with mul_comm := hc }
  apply CommGroup.finite_of_fg_isMulTorsion
  intro a
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (relations 11 5) a
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨5, by decide, ?_⟩
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Or.inr (Or.inr ⟨x, rfl⟩)))

-- The square of the lower-right entry modulo 11 kills all three kinds of relations.
def rho : Gamma0 11 →* (ZMod 11)ˣ := (Gamma0Map 11).toHomUnits ^ 2

lemma rho_val (g : Gamma0 11) : (rho g : ZMod 11) = (g.val 1 1 : ZMod 11) ^ 2 := by
  rw [rho, MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
  rfl

set_option maxHeartbeats 800000 in
lemma small (a d : ZMod 11) (h : a * d = 1)
    (ht : a + d = -2 ∨ a + d = -1 ∨ a + d = 0 ∨ a + d = 1 ∨ a + d = 2) :
    d ^ 2 = 1 := by
  revert a d
  decide

lemma kills : relations 11 5 ≤ rho.ker := by
  apply Subgroup.normalClosure_le_normal
  intro g hg
  change rho g = 1
  simp only [Set.mem_ofPred_eq] at hg
  rcases hg with ht | ⟨x, y, rfl⟩ | ⟨x, rfl⟩
  · apply Units.ext
    rw [rho_val, Units.val_one]
    apply small (g.val 0 0)
    · have h := g.val.det_coe
      rw [Matrix.det_fin_two] at h
      have hh := congrArg (fun z : ℤ => (z : ZMod 11)) h
      simpa only [Int.cast_sub, Int.cast_mul, Gamma0_mem.mp g.property, mul_zero,
        sub_zero, Int.cast_one] using hh
    · rw [← Int.cast_add]
      obtain ⟨hl, hu⟩ := abs_le.mp ht
      interval_cases (g.val 0 0 + g.val 1 1) <;> norm_num
  · simp only [map_mul, map_inv]
    rw [mul_right_comm (rho x) (rho y), mul_inv_cancel, one_mul, mul_inv_cancel]
  · rw [map_pow, rho, MonoidHom.pow_apply, ← pow_mul]
    have hn : Fintype.card (ZMod 11)ˣ = 2 * 5 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime (by decide : Nat.Prime 11)]
    rw [← hn]
    exact pow_card_eq_one

def phi : H1 11 5 →* (ZMod 11)ˣ := QuotientGroup.lift _ rho kills

lemma lift_val {D i : ℕ} (hD : Nat.Coprime D 11) (hi : IsUnit (i : ZMod D)) :
    (liftCusp 11 D i).val 1 1 = D := by
  have hc := ((ZMod.isUnit_iff_coprime i D).mp hi).symm.mul_right hD
  obtain ⟨a, b, hab⟩ := hc.isCoprime
  rw [Nat.cast_mul] at hab
  let m : SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![a, (i : ℤ); -b * 11, (D : ℤ)], by
      rw [Matrix.det_fin_two_of]
      push_cast at hab
      linear_combination hab⟩
  have hm : m ∈ Gamma0 11 := by
    rw [Gamma0_mem]
    change ((-b * 11 : ℤ) : ZMod 11) = 0
    rw [Int.cast_mul, Int.cast_ofNat, show (11 : ZMod 11) = 0 by decide, mul_zero]
  have hex : ∃ g : Gamma0 11, g.val 0 1 = (i : ℤ) ∧ g.val 1 1 = (D : ℤ) :=
    ⟨⟨m, hm⟩, rfl, rfl⟩
  exact (Classical.epsilon_spec hex).2

lemma total {D : ℕ} [NeZero D] (χ : DirichletCharacter ℤ D) (hne : χ ≠ 1) :
    ∑ i ∈ Finset.range D, χ (i : ZMod D) = 0 := by
  rw [← MulChar.sum_eq_zero_of_ne_one hne]
  refine Finset.sum_bij (fun i _ => (i : ZMod D)) (fun _ _ => Finset.mem_univ _)
    ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj h
    simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] using congrArg ZMod.val h
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩

-- Every lift with nonzero character value has the same image, so the exponents cancel.
lemma trivial_image {D : ℕ} [NeZero D] (χ : DirichletCharacter ℤ D)
    (hD : Nat.Coprime D 11) (hne : χ ≠ 1) : phi (special 11 5 D χ) = 1 := by
  let u := (ZMod.unitOfCoprime D hD) ^ 2
  have hp (n : ℕ) :
      phi (((List.range n).map fun i =>
        (QuotientGroup.mk (liftCusp 11 D i) : H1 11 5) ^ (-(χ (i : ZMod D)))).prod) =
        u ^ (-(∑ i ∈ Finset.range n, χ (i : ZMod D))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.prod_range_succ, map_mul, ih, Finset.sum_range_succ, neg_add, _root_.zpow_add,
        map_zpow]
      by_cases hi : IsUnit (n : ZMod D)
      · have hu : rho (liftCusp 11 D n) = u := by
          apply Units.ext
          rw [rho_val, lift_val hD hi, Int.cast_natCast]
          rfl
        change _ * rho (liftCusp 11 D n) ^ _ = _
        rw [hu]
      · simp [MulCharClass.map_nonunit χ hi]
  simpa only [special, total χ hne, neg_zero, zpow_zero] using hp D

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_55856.main) := by
  intro h
  -- The lift of 1/2 has image 4, so its class has an empty fiber for every bound.
  let a : H1 11 5 := QuotientGroup.mk (liftCusp 11 2 1)
  have ha : phi a ≠ 1 := by
    intro he
    change rho (liftCusp 11 2 1) = 1 at he
    have hh := congrArg (fun u : (ZMod 11)ˣ => (u : ZMod 11)) he
    change (rho (liftCusp 11 2 1) : ZMod 11) = 1 at hh
    rw [rho_val, lift_val (by decide) (by decide), Int.cast_natCast] at hh
    exact (by decide : (↑(2 : ℕ) : ZMod 11) ^ 2 ≠ 1) hh
  have hempty (B : ℕ) : IsEmpty {x : family 11 B // special 11 5 x.val.1 x.val.2 = a} := by
    refine ⟨fun ⟨⟨⟨D, χ⟩, hd, _, hc, _, _, hn⟩, he⟩ => ?_⟩
    change 1 < D at hd
    let : NeZero D := ⟨by omega⟩
    apply ha
    rw [← he]
    exact trivial_image χ hc hn
  specialize h 11 5 (by decide) (by decide) a
  simp only [Nat.card_of_isEmpty, Nat.cast_zero, zero_div] at h
  have hh : (1 : ℝ) / Nat.card (H1 11 5) = 0 :=
    tendsto_nhds_unique h tendsto_const_nhds
  let : Finite (H1 11 5) := finite_homology
  have hpos : 0 < Nat.card (H1 11 5) := Nat.card_pos
  exact (ne_of_gt (by positivity : (0 : ℝ) < 1 / Nat.card (H1 11 5))) hh
