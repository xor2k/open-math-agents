import OMAStatements.S_mo_364165

open OMA.S_mo_364165

namespace OMA.P364165

variable {k : Type} [Field k]

variable (k) in
/-- The projection from the group ring. -/
noncomputable def toGW : MonoidAlgebra ℤ kˣ →+* GW k := Ideal.Quotient.mk (Ideal.span (relations k))

theorem toGW_of (a : kˣ) : toGW k (MonoidAlgebra.of ℤ kˣ a) = form a := rfl

theorem toGW_surjective : Function.Surjective (toGW k) := Ideal.Quotient.mk_surjective

theorem toGW_eq {x y : MonoidAlgebra ℤ kˣ} (h : x - y ∈ relations k) : toGW k x = toGW k y :=
  Ideal.Quotient.eq.2 (Ideal.subset_span h)

theorem form_mul (a b : kˣ) : form (a * b) = form a * form b := by
  rw [← toGW_of, ← toGW_of, ← toGW_of, ← map_mul (toGW k), map_mul (MonoidAlgebra.of ℤ kˣ)]

theorem form_one : form (1 : kˣ) = 1 := by
  rw [← toGW_of, map_one (MonoidAlgebra.of ℤ kˣ), map_one (toGW k)]

theorem form_sq (a b : kˣ) : form (a * b ^ 2) = form a :=
  toGW_eq (Or.inl (Or.inl ⟨a, b, rfl⟩))

theorem form_sum (a b c : kˣ) (h : (c : k) = a + b) : form a + form b = form c + form (c * a * b) := by
  rw [← toGW_of, ← toGW_of, ← toGW_of, ← toGW_of, ← map_add (toGW k), ← map_add (toGW k)]
  exact toGW_eq (Or.inr ⟨a, b, c, h, rfl⟩)

theorem form_square (b : kˣ) : form (b ^ 2) = 1 := by
  rw [← one_mul (b ^ 2), form_sq, form_one]

theorem form_isSquare {a : kˣ} (h : IsSquare a) : form a = 1 := by
  obtain ⟨b, rfl⟩ := h
  rw [← sq, form_square]

/-- If each generator is a combination of 1 and t, then each element is. -/
theorem normal (t : GW k) (h : ∀ a : kˣ, form a = 1 ∨ form a = t) (x : GW k) : ∃ m n : ℤ, x = m + n * t := by
  obtain ⟨y, rfl⟩ := toGW_surjective x
  induction y using MonoidAlgebra.induction_on with
  | of a =>
    rcases h a with h | h
    · exact ⟨1, 0, by rw [toGW_of, h]; simp⟩
    · exact ⟨0, 1, by rw [toGW_of, h]; simp⟩
  | add x y hx hy =>
    obtain ⟨m, n, h1⟩ := hx
    obtain ⟨m', n', h2⟩ := hy
    refine ⟨m + m', n + n', ?_⟩
    rw [map_add, h1, h2]
    push_cast
    ring
  | smul r x hx =>
    obtain ⟨m, n, h1⟩ := hx
    refine ⟨r * m, r * n, ?_⟩
    rw [map_zsmul, h1, zsmul_eq_mul]
    push_cast
    ring

/-- Ring homomorphisms out of the Grothendieck-Witt ring. -/
theorem exists_hom {R : Type} [CommRing R] (s : kˣ →* R) (h1 : ∀ b, s b ^ 2 = 1)
    (h2 : ∀ a, s a + s (-a) = 1 + s (-1))
    (h3 : ∀ a b c : kˣ, (c : k) = a + b → s a + s b = s c + s c * s a * s b) :
    ∃ f : GW k →+* R, ∀ a, f (form a) = s a := by
  let g : MonoidAlgebra ℤ kˣ →+* R := (MonoidAlgebra.lift ℤ R kˣ s).toRingHom
  have hg : ∀ a, g (MonoidAlgebra.of ℤ kˣ a) = s a := fun a => MonoidAlgebra.lift_of s a
  have hker : ∀ x ∈ Ideal.span (relations k), g x = 0 := by
    intro x hx
    have h4 : Ideal.span (relations k) ≤ RingHom.ker g := by
      rw [Ideal.span_le]
      rintro x ((⟨a, b, rfl⟩ | ⟨a, rfl⟩) | ⟨a, b, c, h, rfl⟩)
      · change g _ = 0
        rw [map_sub, hg, hg, map_mul, map_pow, h1, mul_one, sub_self]
      · change g _ = 0
        rw [map_sub, map_add, map_add, hg, hg, hg, hg, h2, map_one, sub_self]
      · change g _ = 0
        rw [map_sub, map_add, map_add, hg, hg, hg, hg, h3 a b c h, map_mul, map_mul, sub_self]
    exact h4 hx
  exact ⟨Ideal.Quotient.lift _ g hker, fun a => hg a⟩

theorem exists_rank : ∃ f : GW k →+* ℤ, ∀ a, f (form a) = 1 :=
  exists_hom (1 : kˣ →* ℤ) (fun _ => one_pow 2) (fun _ => rfl) (fun _ _ _ _ => by simp)

theorem part1 (h : ∀ a : kˣ, IsSquare a) : ∃ e : GW k ≃+* ℤ, ∀ a : kˣ, e (form a) = 1 := by
  obtain ⟨f, hf⟩ := exists_rank (k := k)
  refine ⟨RingEquiv.ofBijective f ⟨?_, fun n => ⟨n, by simp⟩⟩, hf⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨m, n, rfl⟩ := normal (1 : GW k) (fun a => Or.inl (form_isSquare (h a))) x
  have h1 : m + n = 0 := by simpa using hx
  rw [mul_one, ← Int.cast_add, h1, Int.cast_zero]

theorem part2 [LinearOrder k] [IsStrictOrderedRing k] (h : ∀ a : k, 0 < a → IsSquare a) :
    ∃ f : GW k →+* ℤ × ℤ, Function.Injective f ∧
      (∀ a : kˣ, (0 < (a : k) → f (form a) = (1, 1)) ∧ ((a : k) < 0 → f (form a) = (1, -1))) ∧
      ∀ x : ℤ × ℤ, x ∈ Set.range f ↔ ∃ n : ℤ, x.2 = x.1 + 2 * n := by
  let s : kˣ →* ℤ :=
    { toFun := fun a => if 0 < (a : k) then 1 else -1
      map_one' := by simp
      map_mul' := fun a b => by
        rcases lt_or_gt_of_ne a.ne_zero with ha | ha <;> rcases lt_or_gt_of_ne b.ne_zero with hb | hb
        · have h1 := mul_pos_of_neg_of_neg ha hb
          simp [h1, ha.not_gt, hb.not_gt]
        · have h1 := mul_neg_of_neg_of_pos ha hb
          simp [h1.not_gt, ha.not_gt, hb]
        · have h1 := mul_neg_of_pos_of_neg ha hb
          simp [h1.not_gt, ha, hb.not_gt]
        · have h1 := mul_pos ha hb
          simp [h1, ha, hb] }
  have sp : ∀ a : kˣ, 0 < (a : k) → s a = 1 := fun a ha => if_pos ha
  have sn : ∀ a : kˣ, (a : k) < 0 → s a = -1 := fun a ha => if_neg ha.not_gt
  have hneg : ((-1 : kˣ) : k) < 0 := by simp
  obtain ⟨g, hg⟩ := exists_hom s
    (fun b => by rcases lt_or_gt_of_ne b.ne_zero with hb | hb <;> simp [sp, sn, hb])
    (fun a => by
      rw [sn (-1) hneg]
      rcases lt_or_gt_of_ne a.ne_zero with ha | ha
      · rw [sn a ha, sp (-a) (by simpa using ha)]; rfl
      · rw [sp a ha, sn (-a) (by simpa using ha)])
    (fun a b c hc => by
      rcases lt_or_gt_of_ne a.ne_zero with ha | ha <;> rcases lt_or_gt_of_ne b.ne_zero with hb | hb
      · rw [sn a ha, sn b hb, sn c (by rw [hc]; exact add_neg ha hb)]; rfl
      · rw [sn a ha, sp b hb]; ring
      · rw [sp a ha, sn b hb]; ring
      · rw [sp a ha, sp b hb, sp c (by rw [hc]; exact add_pos ha hb)]; rfl)
  obtain ⟨r, hr⟩ := exists_rank (k := k)
  have hpos : ∀ a : kˣ, 0 < (a : k) → form a = 1 := by
    intro a ha
    obtain ⟨b, hb⟩ := h a ha
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact a.ne_zero (by simpa using hb)
    exact form_isSquare ⟨Units.mk0 b hb0, Units.ext hb⟩
  have hgen : ∀ a : kˣ, form a = 1 ∨ form a = form (-1 : kˣ) := by
    intro a
    rcases lt_or_gt_of_ne a.ne_zero with ha | ha
    · right
      have h1 : form (-a) = 1 := hpos (-a) (by simpa using ha)
      rw [show a = -1 * -a by simp, form_mul, h1, mul_one]
    · exact Or.inl (hpos a ha)
  refine ⟨r.prod g, ?_, fun a => ⟨fun ha => ?_, fun ha => ?_⟩, fun x => ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨m, n, rfl⟩ := normal _ hgen x
    have h1 : m + n = 0 := by simpa [hr] using congrArg Prod.fst hx
    have h2 : m - n = 0 := by simpa [hg, sn (-1) hneg, sub_eq_add_neg] using congrArg Prod.snd hx
    have h3 : m = 0 := by omega
    have h4 : n = 0 := by omega
    simp [h3, h4]
  · exact Prod.ext (hr a) ((hg a).trans (sp a ha))
  · exact Prod.ext (hr a) ((hg a).trans (sn a ha))
  · rintro ⟨y, rfl⟩
    obtain ⟨m, n, rfl⟩ := normal _ hgen y
    refine ⟨-n, ?_⟩
    have h1 : r (m + n * form (-1 : kˣ)) = m + n := by simp [hr]
    have h2 : g (m + n * form (-1 : kˣ)) = m - n := by simp [hg, sn (-1) hneg, sub_eq_add_neg]
    change g _ = r _ + 2 * -n
    rw [h1, h2]
    ring
  · rintro ⟨n, hn⟩
    refine ⟨((x.1 + n : ℤ) : GW k) + ((-n : ℤ) : GW k) * form (-1 : kˣ), Prod.ext ?_ ?_⟩
    · change r _ = _
      rw [map_add, map_mul, hr, map_intCast, map_intCast]
      simp
    · change g _ = _
      rw [map_add, map_mul, hg, sn (-1) hneg, map_intCast, map_intCast, hn]
      simp
      ring

open Polynomial in
theorem sum_two_squares [Fintype k] (hk : ringChar k ≠ 2) (u : k) : ∃ a b : k, a ^ 2 + b ^ 2 = u := by
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic (R := k) (f := X ^ 2) (g := X ^ 2 - C u)
    (degree_X_pow 2) (degree_X_pow_sub_C (by decide) _) (FiniteField.odd_card_of_char_ne_two hk)
  refine ⟨a, b, ?_⟩
  rw [← sub_eq_zero]
  simpa only [eval_C, eval_X, eval_pow, eval_sub, ← add_sub_assoc] using hab

theorem sign_rel : ∀ x y z : ZMod 4, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → (z = 1 ∨ z = -1) →
    x + y = z + z * x * y ∧ x ^ 2 = 1 ∧ x + y * x = 1 + y := by decide

theorem part3 [Finite k] (hk : ringChar k ≠ 2) :
    (∃ f : GW k →+* ℤ × ZMod 4, Function.Injective f ∧
      (∀ a : kˣ, (IsSquare a → f (form a) = (1, 1)) ∧ (¬ IsSquare a → f (form a) = (1, -1))) ∧
      ∀ x : ℤ × ZMod 4, x ∈ Set.range f ↔ ∃ n : ZMod 4, x.2 = x.1 + 2 * n) ∧
    Nonempty (GW k ≃+ ℤ × ZMod 2) := by
  classical
  letI : Fintype k := Fintype.ofFinite k
  have hsq : ∀ a : kˣ, IsSquare (a : k) ↔ IsSquare a := by
    intro a
    constructor
    · rintro ⟨b, hb⟩
      have hb0 : b ≠ 0 := by
        rintro rfl
        exact a.ne_zero (by simpa using hb)
      exact ⟨Units.mk0 b hb0, Units.ext hb⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b, rfl⟩
  let s : kˣ →* ZMod 4 :=
    { toFun := fun a => ((quadraticChar k (a : k) : ℤ) : ZMod 4)
      map_one' := by simp
      map_mul' := fun a b => by rw [Units.val_mul, map_mul, Int.cast_mul] }
  have sp : ∀ a : kˣ, IsSquare a → s a = 1 := fun a ha => by
    change ((quadraticChar k (a : k) : ℤ) : ZMod 4) = 1
    rw [(quadraticChar_one_iff_isSquare a.ne_zero).2 ((hsq a).2 ha), Int.cast_one]
  have sn : ∀ a : kˣ, ¬ IsSquare a → s a = -1 := fun a ha => by
    change ((quadraticChar k (a : k) : ℤ) : ZMod 4) = -1
    rw [quadraticChar_neg_one_iff_not_isSquare.2 (fun h => ha ((hsq a).1 h)), Int.cast_neg, Int.cast_one]
  have sd : ∀ a : kˣ, s a = 1 ∨ s a = -1 := fun a => by
    by_cases ha : IsSquare a
    · exact Or.inl (sp a ha)
    · exact Or.inr (sn a ha)
  obtain ⟨g, hg⟩ := exists_hom s (fun b => (sign_rel _ _ _ (sd b) (sd b) (sd b)).2.1)
    (fun a => by
      rw [← neg_one_mul a, map_mul]
      exact (sign_rel _ _ _ (sd a) (sd (-1)) (sd a)).2.2)
    (fun a b c _ => (sign_rel _ _ _ (sd a) (sd b) (sd c)).1)
  obtain ⟨r, hr⟩ := exists_rank (k := k)
  obtain ⟨u, hu⟩ : ∃ u : kˣ, ¬ IsSquare u := by
    obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare hk
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hu IsSquare.zero
    exact ⟨Units.mk0 u hu0, fun h => hu ((hsq _).2 h)⟩
  have htwo : form u + form u = 1 + 1 := by
    obtain ⟨a, b, hab⟩ := sum_two_squares hk (u : k)
    have ha : a ≠ 0 := by
      rintro rfl
      exact hu ((hsq u).1 ⟨b, by rw [← hab]; ring⟩)
    have hb : b ≠ 0 := by
      rintro rfl
      exact hu ((hsq u).1 ⟨a, by rw [← hab]; ring⟩)
    have h1 := form_sum (Units.mk0 a ha ^ 2) (Units.mk0 b hb ^ 2) u (by simp [hab])
    rw [form_sq, form_sq, form_square, form_square] at h1
    exact h1.symm
  have hgen : ∀ a : kˣ, form a = 1 ∨ form a = form u := by
    intro a
    by_cases ha : IsSquare a
    · exact Or.inl (form_isSquare ha)
    · right
      have h1 : IsSquare (a * u) := by
        rw [← hsq, ← quadraticChar_one_iff_isSquare (a * u).ne_zero, Units.val_mul, map_mul,
          quadraticChar_neg_one_iff_not_isSquare.2 (fun h => ha ((hsq a).1 h)),
          quadraticChar_neg_one_iff_not_isSquare.2 (fun h => hu ((hsq u).1 h))]
        norm_num
      have h2 := form_isSquare h1
      have h3 : form u * form u = 1 := by rw [← form_mul, ← sq, form_square]
      rw [form_mul] at h2
      calc form a = form a * (form u * form u) := by rw [h3, mul_one]
        _ = (form a * form u) * form u := by ring
        _ = form u := by rw [h2, one_mul]
  have hrv : ∀ m n : ℤ, r (m + n * form u) = m + n := fun m n => by simp [hr]
  have hgv : ∀ m n : ℤ, g (m + n * form u) = m - n := fun m n => by simp [hg, sn u hu, sub_eq_add_neg]
  have hzero : ∀ n : ℤ, (2 : ℤ) ∣ n → ((-n : ℤ) : GW k) + n * form u = 0 := by
    rintro _ ⟨n, rfl⟩
    push_cast
    linear_combination (n : GW k) * htwo
  have hinj : Function.Injective (r.prod g) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨m, n, rfl⟩ := normal _ hgen x
    have h1 : m + n = 0 := (hrv m n).symm.trans (congrArg Prod.fst hx)
    have h2 : (m : ZMod 4) - n = 0 := (hgv m n).symm.trans (congrArg Prod.snd hx)
    have h3 : m = -n := by omega
    subst h3
    apply hzero
    rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    push_cast at h2
    omega
  refine ⟨⟨r.prod g, hinj, fun a => ⟨fun ha => ?_, fun ha => ?_⟩, fun x => ⟨?_, ?_⟩⟩, ?_⟩
  · exact Prod.ext (hr a) ((hg a).trans (sp a ha))
  · exact Prod.ext (hr a) ((hg a).trans (sn a ha))
  · rintro ⟨y, rfl⟩
    obtain ⟨m, n, rfl⟩ := normal _ hgen y
    refine ⟨-n, ?_⟩
    change g _ = ((r _ : ℤ) : ZMod 4) + 2 * -n
    rw [hrv, hgv]
    push_cast
    ring
  · rintro ⟨n, hn⟩
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective n
    refine ⟨((x.1 + n : ℤ) : GW k) + ((-n : ℤ) : GW k) * form u, Prod.ext ?_ ?_⟩
    · change r _ = _
      rw [hrv]
      ring
    · change g _ = _
      rw [hgv, hn]
      push_cast
      ring
  · -- the additive structure
    let q : ℤ × ℤ →+ GW k :=
      { toFun := fun x => ((x.1 - x.2 : ℤ) : GW k) + (x.2 : GW k) * form u
        map_zero' := by simp
        map_add' := fun x y => by
          rw [Prod.fst_add, Prod.snd_add]
          push_cast
          ring }
    let d : ℤ × ℤ →+ ℤ × ZMod 2 := (AddMonoidHom.id ℤ).prodMap (Int.castAddHom (ZMod 2))
    have hqs : Function.Surjective q := by
      intro y
      obtain ⟨m, n, rfl⟩ := normal _ hgen y
      exact ⟨(m + n, n), by change ((m + n - n : ℤ) : GW k) + _ = _; rw [add_sub_cancel_right]⟩
    have hds : Function.Surjective d := by
      rintro ⟨m, n⟩
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective n
      exact ⟨(m, n), rfl⟩
    have hker : q.ker = d.ker := by
      ext ⟨m, n⟩
      rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
      change ((m - n : ℤ) : GW k) + (n : GW k) * form u = 0 ↔ ((m, (n : ZMod 2)) : ℤ × ZMod 2) = 0
      rw [Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · intro h
        have h1 := congrArg r h
        have h2 := congrArg g h
        rw [hrv, map_zero] at h1
        rw [hgv, map_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
        push_cast at h2 ⊢
        constructor <;> omega
      · rintro ⟨h1, h2⟩
        subst h1
        rw [zero_sub]
        exact hzero n (by exact_mod_cast h2)
    exact ⟨((QuotientAddGroup.quotientKerEquivOfSurjective q hqs).symm.trans
      (QuotientAddGroup.quotientAddEquivOfEq hker)).trans (QuotientAddGroup.quotientKerEquivOfSurjective d hds)⟩

end OMA.P364165

theorem OMA.solution : type_of% @OMA.S_mo_364165.main :=
  ⟨fun _ _ h => OMA.P364165.part1 h, fun _ _ _ _ h => OMA.P364165.part2 h, fun _ _ _ h => OMA.P364165.part3 h⟩
