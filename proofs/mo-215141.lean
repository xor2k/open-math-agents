import OMAStatements.S_mo_215141

namespace OMA.P215141

open Polynomial OMA.S_mo_215141 OMA.S_mo_215141.StableGluing

variable {k V H : Type} [Field k] [Fintype H] [DecidableEq V] [DecidableEq H]
  (C : StableGluing k V H) (n : ℕ)

lemma mem_br (v : V) (h : H) : h ∈ C.branches v ↔ C.comp h = v := by simp [branches]

lemma card_br (v : V) : 3 ≤ (C.branches v).card := C.stable v

/-- the denominator at a branch -/
noncomputable def den (h : H) : k := (∏ j ∈ (C.branches (C.comp h)).erase h, (C.pos h - C.pos j)) ^ n

lemma den_ne (h : H) : den C n h ≠ 0 := by
  refine pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
  rw [Finset.mem_erase, mem_br] at hj
  intro h0
  exact hj.1 (C.pos_injective j h hj.2 (sub_eq_zero.mp h0).symm)

lemma lead_eq (h : H) (p : k[X]) : C.lead n h p = p.eval (C.pos h) / den C n h := rfl

lemma sq_one : ((-1 : k) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp

/-- the monic polynomial with roots in `T` -/
noncomputable def R (T : Finset H) : k[X] := ∏ h ∈ T, (X - Polynomial.C (C.pos h))

lemma R_monic (T : Finset H) : (R C T).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

lemma R_deg (T : Finset H) : (R C T).natDegree = T.card := by
  rw [R, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp

lemma R_eval (T : Finset H) (z : k) : (R C T).eval z = ∏ h ∈ T, (z - C.pos h) := by
  rw [R, eval_prod]; simp

lemma R_eval_mem (T : Finset H) (h : H) (hT : h ∈ T) : (R C T).eval (C.pos h) = 0 := by
  rw [R_eval]; exact Finset.prod_eq_zero hT (sub_self _)

lemma R_eval_ne (T : Finset H) (v : V) (hT : ∀ h ∈ T, C.comp h = v) (z : k)
    (hz : C.IsSmoothPoint v (some z)) : (R C T).eval z ≠ 0 := by
  rw [R_eval, Finset.prod_ne_zero_iff]
  intro h hh h0
  exact hz h (hT h hh) (congrArg some (sub_eq_zero.mp h0))

lemma R_der_ne (T : Finset H) (v : V) (hT : ∀ h ∈ T, C.comp h = v) (h : H) (hh : h ∈ T) :
    (derivative (R C T)).eval (C.pos h) ≠ 0 := by
  have h1 : R C T = (X - Polynomial.C (C.pos h)) * R C (T.erase h) := by
    rw [R, R, Finset.mul_prod_erase T (fun h => X - Polynomial.C (C.pos h)) hh]
  rw [h1, derivative_mul]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul,
    eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  rw [R_eval, Finset.prod_ne_zero_iff]
  intro j hj h0
  rw [Finset.mem_erase] at hj
  exact hj.1 (C.pos_injective j h ((hT j hj.2).trans (hT h hh).symm) (sub_eq_zero.mp h0).symm)

/-- interpolation at the branches of a component -/
noncomputable def interp (v : V) (c : H → k) : k[X] := Lagrange.interpolate (C.branches v) C.pos c

lemma injOn (v : V) : Set.InjOn C.pos (C.branches v) := by
  intro a ha b hb hab
  rw [Finset.mem_coe, mem_br] at ha hb
  exact C.pos_injective a b (ha.trans hb.symm) hab

lemma interp_eval (v : V) (c : H → k) (h : H) (hh : C.comp h = v) :
    (interp C v c).eval (C.pos h) = c h :=
  Lagrange.eval_interpolate_at_node c (injOn C v) ((mem_br C v h).mpr hh)

lemma interp_deg (v : V) (c : H → k) : (interp C v c).natDegree < (C.branches v).card := by
  have h1 := Lagrange.degree_interpolate_lt c (injOn C v)
  have h2 := card_br C v
  by_cases h0 : interp C v c = 0
  · rw [h0, natDegree_zero]; omega
  · exact (natDegree_lt_iff_degree_lt h0).mpr h1

lemma deg_two (hn : 2 ≤ n) (v : V) : (C.branches v).card ≤ C.deg n v + 1 := by
  have h2 := card_br C v
  have h3 : 2 * ((C.branches v).card - 2) ≤ C.deg n v := Nat.mul_le_mul_right _ hn
  omega

lemma deg_three (hn : 3 ≤ n) (v : V) : 3 * ((C.branches v).card - 2) ≤ C.deg n v :=
  Nat.mul_le_mul_right _ hn

/-- sections with prescribed leading coefficients at the nodes -/
lemma exists_section (hn : 2 ≤ n) (ρ : H → k) (hρ : ∀ h, ρ h = (-1) ^ n * ρ (C.σ h)) :
    ∃ p, C.IsSection n p ∧ ∀ h, (p (C.comp h)).eval (C.pos h) = ρ h * den C n h := by
  have h1 : ∀ h, (interp C (C.comp h) (fun h => ρ h * den C n h)).eval (C.pos h) = ρ h * den C n h :=
    fun h => interp_eval C _ _ h rfl
  refine ⟨fun v => interp C v (fun h => ρ h * den C n h), ⟨fun v => ?_, fun h => ?_⟩, h1⟩
  · change (interp C v (fun h => ρ h * den C n h)).natDegree ≤ _
    have := interp_deg C v (fun h => ρ h * den C n h)
    have := deg_two C n hn v
    omega
  · rw [lead_eq, lead_eq, h1, h1, mul_div_cancel_right₀ _ (den_ne C n _),
      mul_div_cancel_right₀ _ (den_ne C n _)]
    exact hρ h

/-- a polynomial on one component extends to a section if it glues at the nodes of this component
with itself -/
lemma extend (hn : 2 ≤ n) (v : V) (p : k[X]) (hp : p.natDegree ≤ C.deg n v)
    (hself : ∀ h, C.comp h = v → C.comp (C.σ h) = v →
      C.lead n h p = (-1) ^ n * C.lead n (C.σ h) p) :
    ∃ s, C.IsSection n s ∧ s v = p := by
  let c : H → k := fun h => if C.comp (C.σ h) = v then (-1) ^ n * C.lead n (C.σ h) p * den C n h else 0
  let s : V → k[X] := fun w => if w = v then p else interp C w c
  have hsv : s v = p := if_pos rfl
  have hs : ∀ w, w ≠ v → s w = interp C w c := fun w hw => if_neg hw
  refine ⟨s, ⟨fun w => ?_, fun h => ?_⟩, hsv⟩
  · by_cases hw : w = v
    · subst hw; rw [hsv]; exact hp
    · rw [hs w hw]
      have := interp_deg C w c
      have := deg_two C n hn w
      omega
  · have key : ∀ h, C.comp h ≠ v → C.lead n h (s (C.comp h)) =
        if C.comp (C.σ h) = v then (-1) ^ n * C.lead n (C.σ h) p else 0 := by
      intro h hh
      rw [hs _ hh, lead_eq, interp_eval C _ c h rfl]
      simp only [c]
      split_ifs
      · rw [mul_div_cancel_right₀ _ (den_ne C n _)]
      · rw [zero_div]
    by_cases h1 : C.comp h = v
    · by_cases h2 : C.comp (C.σ h) = v
      · rw [h1, h2, hsv]; exact hself h h1 h2
      · rw [key _ h2, C.σ_σ, if_pos h1, h1, hsv, ← mul_assoc, sq_one, one_mul]
    · by_cases h2 : C.comp (C.σ h) = v
      · rw [key _ h1, if_pos h2, h2, hsv]
      · rw [key _ h1, if_neg h2, key _ h2, C.σ_σ, if_neg h1, mul_zero]

/-- extension by zero -/
lemma extend_zero (v : V) (p : k[X]) (hp : p.natDegree ≤ C.deg n v)
    (h0 : ∀ h, C.comp h = v → p.eval (C.pos h) = 0) : C.IsSection n (Function.update 0 v p) := by
  have h1 : ∀ h, C.lead n h ((Function.update 0 v p : V → k[X]) (C.comp h)) = 0 := by
    intro h
    rw [lead_eq]
    by_cases hv : C.comp h = v
    · rw [hv, Function.update_self, h0 h hv, zero_div]
    · rw [Function.update_of_ne hv]; simp
  refine ⟨fun w => ?_, fun h => by rw [h1, h1, mul_zero]⟩
  by_cases hw : w = v
  · subst hw; rw [Function.update_self]; exact hp
  · rw [Function.update_of_ne hw]; simp

lemma add_section (p q : V → k[X]) (hp : C.IsSection n p) (hq : C.IsSection n q) :
    C.IsSection n (p + q) := by
  refine ⟨fun v => (natDegree_add_le _ _).trans (max_le (hp.1 v) (hq.1 v)), fun h => ?_⟩
  have h1 := hp.2 h
  have h2 := hq.2 h
  rw [lead_eq, lead_eq] at h1 h2 ⊢
  simp only [Pi.add_apply, eval_add, add_div, h1, h2]
  ring

/-- branches at which we ask for zeros -/
lemma exists_T (hn : 3 ≤ n) (v : V) : ∃ T : Finset H, (∀ h ∈ T, C.comp h = v) ∧
    T.card + 1 ≤ C.deg n v ∧ T.Nonempty ∧ ∀ h, C.comp h = v → C.comp (C.σ h) = v → h ∈ T := by
  have hc := card_br C v
  have hd := deg_three C n hn v
  by_cases h4 : 4 ≤ (C.branches v).card
  · exact ⟨C.branches v, fun h hh => (mem_br C v h).mp hh, by omega,
      Finset.card_pos.mp (by omega), fun h hh _ => (mem_br C v h).mpr hh⟩
  · have h3 : (C.branches v).card = 3 := by omega
    -- one of the three branches is glued to another component
    obtain ⟨j, hj, hj'⟩ : ∃ j, C.comp j = v ∧ C.comp (C.σ j) ≠ v := by
      by_contra! hcon
      have heven : Even (C.branches v).card := by
        have h5 : ∑ _h ∈ C.branches v, (1 : ZMod 2) = 0 := by
          refine Finset.sum_involution (fun h _ => C.σ h) (fun _ _ => by decide)
            (fun h _ _ => C.σ_ne h) (fun h hh => ?_) (fun h _ => C.σ_σ h)
          rw [mem_br] at hh ⊢
          exact hcon h hh
        rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h5
        exact ZMod.natCast_eq_zero_iff_even.mp h5
      rw [h3] at heven
      exact absurd heven (by decide)
    refine ⟨(C.branches v).erase j, fun h hh => (mem_br C v h).mp (Finset.mem_of_mem_erase hh), ?_, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem ((mem_br C v j).mpr hj)]; omega
    · rw [← Finset.card_pos, Finset.card_erase_of_mem ((mem_br C v j).mpr hj)]; omega
    · intro h h1 h2
      rw [Finset.mem_erase, mem_br]
      exact ⟨fun h0 => hj' (h0 ▸ h2), h1⟩

/-- multiples of `R T` extend to sections -/
lemma extend_mul (hn : 3 ≤ n) (v : V) (T : Finset H)
    (hT' : ∀ h, C.comp h = v → C.comp (C.σ h) = v → h ∈ T) (q : k[X])
    (hq : T.card + q.natDegree ≤ C.deg n v) : ∃ s, C.IsSection n s ∧ s v = R C T * q := by
  refine extend C n (by omega) v _ ?_ ?_
  · refine natDegree_mul_le.trans ?_
    rw [R_deg]; exact hq
  · intro h h1 h2
    have h3 := hT' h h1 h2
    have h4 := hT' (C.σ h) h2 (by rw [C.σ_σ]; exact h1)
    rw [lead_eq, lead_eq, eval_mul, eval_mul, R_eval_mem C T _ h3, R_eval_mem C T _ h4]
    simp

/-- a section with a simple zero at a given smooth point and no other zero among the smooth points of
its component -/
lemma simple_zero (hn : 3 ≤ n) (v : V) (x : Option k) (hx : C.IsSmoothPoint v x) :
    ∃ s, C.IsSection n s ∧ C.value n s v x = 0 ∧ C.slope n s v x ≠ 0 ∧
      ∀ y, C.IsSmoothPoint v y → y ≠ x → C.value n s v y ≠ 0 := by
  obtain ⟨T, hT, hcard, ⟨j, hj⟩, hT'⟩ := exists_T C n hn v
  let q : k[X] := (X - Polynomial.C (C.pos j)) ^ (C.deg n v - T.card - 1)
  have hqm : q.Monic := (monic_X_sub_C _).pow _
  have hqd : q.natDegree = C.deg n v - T.card - 1 := by
    rw [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one]
  have hqe : ∀ z, C.IsSmoothPoint v (some z) → q.eval z ≠ 0 := by
    intro z hz
    simp only [q, eval_pow, eval_sub, eval_X, eval_C]
    refine pow_ne_zero _ fun h0 => hz j (hT j hj) (congrArg some (sub_eq_zero.mp h0))
  have hRe := fun z hz => R_eval_ne C T v hT z hz
  cases x with
  | none =>
    obtain ⟨s, hs, hsv⟩ := extend_mul C n hn v T hT' q (by omega)
    have hm : (R C T * q).Monic := (R_monic C T).mul hqm
    have hd : (R C T * q).natDegree = C.deg n v - 1 := by
      rw [(R_monic C T).natDegree_mul hqm, R_deg, hqd]; omega
    refine ⟨s, hs, ?_, ?_, ?_⟩
    · change (s v).coeff _ = 0
      rw [hsv]; exact coeff_eq_zero_of_natDegree_lt (by omega)
    · change (s v).coeff _ ≠ 0
      rw [hsv, ← hd, hm.coeff_natDegree]; exact one_ne_zero
    · intro y hy hne
      cases y with
      | none => exact absurd rfl hne
      | some z =>
        change (s v).eval z ≠ 0
        rw [hsv, eval_mul]
        exact mul_ne_zero (hRe z hy) (hqe z hy)
  | some x =>
    have hm1 := (monic_X_sub_C x).mul hqm
    have hd1 : ((X - Polynomial.C x) * q).natDegree = C.deg n v - T.card := by
      rw [(monic_X_sub_C x).natDegree_mul hqm, hqd, natDegree_X_sub_C]; omega
    obtain ⟨s, hs, hsv⟩ := extend_mul C n hn v T hT' ((X - Polynomial.C x) * q) (by omega)
    have hm : (R C T * ((X - Polynomial.C x) * q)).Monic := (R_monic C T).mul hm1
    have hd : (R C T * ((X - Polynomial.C x) * q)).natDegree = C.deg n v := by
      rw [(R_monic C T).natDegree_mul hm1, R_deg, hd1]; omega
    refine ⟨s, hs, ?_, ?_, ?_⟩
    · change (s v).eval x = 0
      rw [hsv]; simp
    · change (derivative (s v)).eval x ≠ 0
      have h1 : (derivative (R C T * ((X - Polynomial.C x) * q))).eval x =
          (R C T).eval x * q.eval x := by
        simp [derivative_mul]
      rw [hsv, h1]
      exact mul_ne_zero (hRe x hx) (hqe x hx)
    · intro y hy hne
      cases y with
      | none =>
        change (s v).coeff _ ≠ 0
        rw [hsv, ← hd, hm.coeff_natDegree]; exact one_ne_zero
      | some z =>
        change (s v).eval z ≠ 0
        rw [hsv, eval_mul, eval_mul]
        refine mul_ne_zero (hRe z hy) (mul_ne_zero ?_ (hqe z hy))
        simp only [eval_sub, eval_X, eval_C]
        exact fun h0 => hne (congrArg some (sub_eq_zero.mp h0))

/-- a section supported on one component, zero at the nodes and nonzero at all smooth points of this
component -/
lemma bump (hn : 3 ≤ n) (v : V) : ∃ s, C.IsSection n s ∧ (∀ w, w ≠ v → s w = 0) ∧
    (∀ h, (s (C.comp h)).eval (C.pos h) = 0) ∧
    ∀ y, C.IsSmoothPoint v y → C.value n s v y ≠ 0 := by
  have hc := card_br C v
  have hd := deg_three C n hn v
  obtain ⟨j, hj⟩ : (C.branches v).Nonempty := Finset.card_pos.mp (by omega)
  let q : k[X] := (X - Polynomial.C (C.pos j)) ^ (C.deg n v - (C.branches v).card)
  have hqm : q.Monic := (monic_X_sub_C _).pow _
  have hqd : q.natDegree = C.deg n v - (C.branches v).card := by
    rw [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one]
  have hm : (R C (C.branches v) * q).Monic := (R_monic C _).mul hqm
  have hdd : (R C (C.branches v) * q).natDegree = C.deg n v := by
    rw [(R_monic C _).natDegree_mul hqm, R_deg, hqd]; omega
  have h0 : ∀ h, C.comp h = v → (R C (C.branches v) * q).eval (C.pos h) = 0 := by
    intro h hh
    rw [eval_mul, R_eval_mem C _ h ((mem_br C v h).mpr hh), zero_mul]
  refine ⟨Function.update 0 v (R C (C.branches v) * q), extend_zero C n v _ hdd.le h0,
    fun w hw => Function.update_of_ne hw _ _, ?_, ?_⟩
  · intro h
    by_cases hv : C.comp h = v
    · rw [hv, Function.update_self]; exact h0 h hv
    · rw [Function.update_of_ne hv]; simp
  · intro y hy
    cases y with
    | none =>
      change ((Function.update 0 v (R C (C.branches v) * q) : V → k[X]) v).coeff _ ≠ 0
      rw [Function.update_self, ← hdd, hm.coeff_natDegree]; exact one_ne_zero
    | some z =>
      change ((Function.update 0 v (R C (C.branches v) * q) : V → k[X]) v).eval z ≠ 0
      rw [Function.update_self, eval_mul]
      refine mul_ne_zero (R_eval_ne C _ v (fun h hh => (mem_br C v h).mp hh) z hy) ?_
      simp only [q, eval_pow, eval_sub, eval_X, eval_C]
      exact pow_ne_zero _ fun h0 => hy j ((mem_br C v j).mp hj) (congrArg some (sub_eq_zero.mp h0))

lemma value_add (p q : V → k[X]) (v : V) (x : Option k) :
    C.value n (p + q) v x = C.value n p v x + C.value n q v x := by
  cases x <;> simp [value]

lemma smul_section (a : k) (p : V → k[X]) (hp : C.IsSection n p) : C.IsSection n (a • p) := by
  refine ⟨fun v => (natDegree_smul_le _ _).trans (hp.1 v), fun h => ?_⟩
  have h1 := hp.2 h
  rw [lead_eq, lead_eq] at h1 ⊢
  simp only [Pi.smul_apply, eval_smul, smul_eq_mul, mul_div_assoc, h1]
  ring

lemma value_smul (a : k) (p : V → k[X]) (v : V) (x : Option k) :
    C.value n (a • p) v x = a * C.value n p v x := by
  cases x <;> simp [value]

/-- a point is smooth or a branch -/
lemma smooth_or (v : V) (x : Option k) :
    C.IsSmoothPoint v x ∨ ∃ h, C.comp h = v ∧ x = some (C.pos h) := by
  by_cases h : C.IsSmoothPoint v x
  · exact Or.inl h
  · right
    unfold IsSmoothPoint at h
    push Not at h
    exact h

lemma separates_points (hn : 3 ≤ n) : C.SeparatesPoints n := by
  rintro ⟨v, x⟩ ⟨w, y⟩ hxy
  simp only
  rcases smooth_or C w y with hy | ⟨h, hw, rfl⟩
  · rcases smooth_or C v x with hx | ⟨j, hv, rfl⟩
    · by_cases hvw : w = v
      · subst hvw
        obtain ⟨s, hs, h1, -, h2⟩ := simple_zero C n hn w x hx
        exact ⟨s, hs, h1, h2 y hy fun h0 => hxy (Or.inl (by rw [h0]))⟩
      · obtain ⟨s, hs, h1, -, h2⟩ := bump C n hn w
        refine ⟨s, hs, ?_, h2 y hy⟩
        cases x <;> simp [value, h1 v (Ne.symm hvw)]
    · obtain ⟨s, hs, -, h1, h2⟩ := bump C n hn w
      refine ⟨s, hs, ?_, h2 y hy⟩
      subst hv
      exact h1 j
  · subst hw
    -- a section which is nonzero only at the node of `h`
    let ρ : H → k := fun i => if i = h then 1 else if i = C.σ h then (-1) ^ n else 0
    have hne := C.σ_ne h
    have hρ : ∀ i, ρ i = (-1) ^ n * ρ (C.σ i) := by
      intro i
      simp only [ρ]
      by_cases h1 : i = h
      · subst h1; rw [if_pos rfl, if_neg hne, if_pos rfl, sq_one]
      · by_cases h2 : i = C.σ h
        · subst h2; rw [if_neg hne, if_pos rfl, C.σ_σ, if_pos rfl, mul_one]
        · have h3 : C.σ i ≠ h := fun h0 => h2 (by rw [← h0, C.σ_σ])
          have h4 : C.σ i ≠ C.σ h := fun h0 => h1 (by rw [← C.σ_σ i, h0, C.σ_σ])
          rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, mul_zero]
    obtain ⟨s, hs, hsv⟩ := exists_section C n (by omega) ρ hρ
    have hsh : (s (C.comp h)).eval (C.pos h) ≠ 0 := by
      rw [hsv]
      simp only [ρ, if_true, one_mul]
      exact den_ne C n h
    rcases smooth_or C v x with hx | ⟨j, hv, rfl⟩
    · obtain ⟨b, hb, -, h1, h2⟩ := bump C n hn v
      have h3 := h2 x hx
      refine ⟨s + (-(C.value n s v x / C.value n b v x)) • b,
        add_section C n _ _ hs (smul_section C n _ _ hb), ?_, ?_⟩
      · rw [value_add, value_smul]
        field_simp
        ring
      · rw [value_add, value_smul]
        have h4 : C.value n b (C.comp h) (some (C.pos h)) = 0 := h1 h
        rw [h4, mul_zero, add_zero]
        exact hsh
    · subst hv
      refine ⟨s, hs, ?_, hsh⟩
      change (s (C.comp j)).eval (C.pos j) = 0
      rw [hsv]
      have h1 : j ≠ h := fun h0 => hxy (Or.inl (by rw [h0]))
      have h2 : j ≠ C.σ h := fun h0 => hxy (Or.inr ⟨j, rfl, by rw [h0, C.σ_σ]⟩)
      simp only [ρ, if_neg h1, if_neg h2, zero_mul]

lemma der_mul_root (T : Finset H) (q : k[X]) (h : H) (hh : h ∈ T) :
    (derivative (R C T * q)).eval (C.pos h) = (derivative (R C T)).eval (C.pos h) * q.eval (C.pos h) := by
  rw [derivative_mul, eval_add, eval_mul, eval_mul, R_eval_mem C T h hh, zero_mul, add_zero]

lemma separates_tangents (hn : 3 ≤ n) : C.SeparatesTangents n := by
  refine ⟨fun v z hz => ?_, fun h α β => ?_⟩
  · obtain ⟨s, hs, h1, h2, -⟩ := simple_zero C n hn v z hz
    exact ⟨s, hs, h1, h2⟩
  · by_cases hv : C.comp (C.σ h) = C.comp h
    · obtain ⟨T, hT, hcard, -, hT'⟩ := exists_T C n hn (C.comp h)
      have m1 : h ∈ T := hT' h rfl hv
      have m2 : C.σ h ∈ T := hT' (C.σ h) hv (by rw [C.σ_σ])
      have d1 := R_der_ne C T _ hT h m1
      have d2 := R_der_ne C T _ hT _ m2
      have hne : C.pos h - C.pos (C.σ h) ≠ 0 := fun h0 =>
        C.σ_ne h (C.pos_injective _ _ hv (sub_eq_zero.mp h0).symm)
      let A := α / (derivative (R C T)).eval (C.pos h)
      let B := β / (derivative (R C T)).eval (C.pos (C.σ h))
      let e := (A - B) / (C.pos h - C.pos (C.σ h))
      let q : k[X] := Polynomial.C e * X + Polynomial.C (A - e * C.pos h)
      have q1 : q.eval (C.pos h) = A := by simp [q]
      have q2 : q.eval (C.pos (C.σ h)) = B := by
        have : e * (C.pos h - C.pos (C.σ h)) = A - B := div_mul_cancel₀ _ hne
        simp only [q, eval_add, eval_mul, eval_C, eval_X]
        linear_combination -this
      have hq : q.natDegree ≤ 1 := natDegree_linear_le
      obtain ⟨s, hs, hsv⟩ := extend_mul C n hn (C.comp h) T hT' q (by omega)
      refine ⟨s, hs, ?_, ?_, ?_, ?_⟩
      · change (s (C.comp h)).eval _ = 0
        rw [hsv, eval_mul, R_eval_mem C T h m1, zero_mul]
      · change (s (C.comp (C.σ h))).eval _ = 0
        rw [hv, hsv, eval_mul, R_eval_mem C T _ m2, zero_mul]
      · change (derivative (s (C.comp h))).eval _ = α
        rw [hsv, der_mul_root C T q h m1, q1]
        exact mul_div_cancel₀ _ d1
      · change (derivative (s (C.comp (C.σ h)))).eval _ = β
        rw [hv, hsv, der_mul_root C T q _ m2, q2]
        exact mul_div_cancel₀ _ d2
    · -- two different components
      have key : ∀ (i : H) (γ : k), ∃ p : k[X], p.natDegree ≤ C.deg n (C.comp i) ∧
          (∀ j, C.comp j = C.comp i → p.eval (C.pos j) = 0) ∧ (derivative p).eval (C.pos i) = γ := by
        intro i γ
        have mi := (mem_br C _ i).mpr rfl
        have d1 := R_der_ne C (C.branches (C.comp i)) _ (fun j hj => (mem_br C _ j).mp hj) i mi
        refine ⟨R C (C.branches (C.comp i)) *
          Polynomial.C (γ / (derivative (R C (C.branches (C.comp i)))).eval (C.pos i)), ?_, ?_, ?_⟩
        · refine natDegree_mul_le.trans ?_
          rw [R_deg, natDegree_C]
          have := card_br C (C.comp i)
          have := deg_three C n hn (C.comp i)
          omega
        · intro j hj
          rw [eval_mul, R_eval_mem C _ j ((mem_br C _ j).mpr hj), zero_mul]
        · rw [der_mul_root C _ _ i mi, eval_C]
          exact mul_div_cancel₀ _ d1
      obtain ⟨p, p1, p2, p3⟩ := key h α
      obtain ⟨q, q1, q2, q3⟩ := key (C.σ h) β
      have e1 : (Function.update (0 : V → k[X]) (C.comp h) p + Function.update (0 : V → k[X]) (C.comp (C.σ h)) q)
          (C.comp h) = p := by
        rw [Pi.add_apply, Function.update_self, Function.update_of_ne (Ne.symm hv)]; simp
      have e2 : (Function.update (0 : V → k[X]) (C.comp h) p + Function.update (0 : V → k[X]) (C.comp (C.σ h)) q)
          (C.comp (C.σ h)) = q := by
        rw [Pi.add_apply, Function.update_self, Function.update_of_ne hv]; simp
      refine ⟨_, add_section C n _ _ (extend_zero C n _ p p1 p2) (extend_zero C n _ q q1 q2), ?_, ?_, ?_, ?_⟩
      · change Polynomial.eval _ (_ : k[X]) = 0
        rw [e1]; exact p2 h rfl
      · change Polynomial.eval _ (_ : k[X]) = 0
        rw [e2]; exact q2 _ rfl
      · change Polynomial.eval _ (derivative (_ : k[X])) = α
        rw [e1]; exact p3
      · change Polynomial.eval _ (derivative (_ : k[X])) = β
        rw [e2]; exact q3

lemma h1_vanishes (hn : 2 ≤ n) : C.H1Vanishes n := by
  intro f hf
  choose q m hqm using hf
  have hP : ∀ v, (R C (C.branches v)).Monic := fun v => R_monic C _
  have hP0 : ∀ v, algebraMap k[X] (RatFunc k) (R C (C.branches v)) ≠ 0 := fun v =>
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).mpr (hP v).ne_zero
  -- polynomial part and proper fraction
  let s : V → k[X] := fun v => q v /ₘ (R C (C.branches v)) ^ m v
  let r : V → k[X] := fun v => q v %ₘ (R C (C.branches v)) ^ m v
  have hsr : ∀ v, f v = algebraMap k[X] (RatFunc k) (s v) + algebraMap k[X] (RatFunc k) (r v) /
      algebraMap k[X] (RatFunc k) (R C (C.branches v)) ^ m v := by
    intro v
    have h1 := modByMonic_add_div (q v) ((R C (C.branches v)) ^ m v)
    have h2 : f v = algebraMap k[X] (RatFunc k) (q v) /
      algebraMap k[X] (RatFunc k) (R C (C.branches v)) ^ m v := hqm v
    rw [h2, ← h1, map_add, map_mul, map_pow]
    have := pow_ne_zero (m v) (hP0 v)
    field_simp
    ring
  let p : V → k[X] := fun v => interp C v fun h => (s v).eval (C.pos h)
  let a : V → k[X] := fun v => s v - p v
  have ha : C.Glues n a := by
    have h0 : ∀ h, C.lead n h (a (C.comp h)) = 0 := by
      intro h
      rw [lead_eq]
      simp only [a, p, eval_sub]
      rw [interp_eval C _ _ h rfl, sub_self, zero_div]
    intro h
    rw [h0, h0, mul_zero]
  refine ⟨fun v => algebraMap k[X] (RatFunc k) (a v), fun v => algebraMap k[X] (RatFunc k) (a v) - f v,
    ⟨a, ha, fun v => rfl⟩, ⟨fun v => ?_, fun v => ?_⟩, ?_⟩
  · refine ⟨-(p v * (R C (C.branches v)) ^ m v + r v), m v, ?_⟩
    change algebraMap k[X] (RatFunc k) (a v) - f v =
      _ / algebraMap k[X] (RatFunc k) (R C (C.branches v)) ^ m v
    rw [hsr v]
    have := pow_ne_zero (m v) (hP0 v)
    simp only [a, map_sub, map_neg, map_add, map_mul, map_pow]
    field_simp
    ring
  · right
    have h1 : algebraMap k[X] (RatFunc k) (a v) - f v =
        algebraMap k[X] (RatFunc k) (-(p v * (R C (C.branches v)) ^ m v + r v)) /
          algebraMap k[X] (RatFunc k) ((R C (C.branches v)) ^ m v) := by
      rw [hsr v]
      have := pow_ne_zero (m v) (hP0 v)
      simp only [a, map_sub, map_neg, map_add, map_mul, map_pow]
      field_simp
      ring
    change RatFunc.intDegree (algebraMap k[X] (RatFunc k) (a v) - f v) ≤ _
    by_cases hN : -(p v * (R C (C.branches v)) ^ m v + r v) = 0
    · rw [h1, hN]; simp
    · have hm := (hP v).pow (m v)
      rw [h1, RatFunc.intDegree_div ((map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).mpr hN)
        ((map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).mpr hm.ne_zero),
        RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, natDegree_neg]
      have h2 : (r v).natDegree ≤ ((R C (C.branches v)) ^ m v).natDegree :=
        natDegree_modByMonic_le _ hm
      have h3 := interp_deg C v fun h => (s v).eval (C.pos h)
      have h4 := deg_two C n hn v
      have h5 : (p v * (R C (C.branches v)) ^ m v).natDegree ≤
          (p v).natDegree + ((R C (C.branches v)) ^ m v).natDegree := natDegree_mul_le
      have h6 := natDegree_add_le (p v * (R C (C.branches v)) ^ m v) (r v)
      have h7 : (p v).natDegree < (C.branches v).card := h3
      have h8 : (p v * (R C (C.branches v)) ^ m v + r v).natDegree ≤
          C.deg n v + ((R C (C.branches v)) ^ m v).natDegree := by
        refine h6.trans (max_le ?_ ?_) <;> omega
      omega
  · funext v
    simp

end OMA.P215141

theorem OMA.solution : type_of% @OMA.S_mo_215141.main := by
  intro k V H _ _ _ _ _ C n
  exact ⟨fun hn => OMA.P215141.h1_vanishes C n hn,
    fun hn => ⟨OMA.P215141.separates_points C n hn, OMA.P215141.separates_tangents C n hn⟩⟩
