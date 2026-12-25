import OMAStatements.S_mo_297573

open OMA.S_mo_297573

theorem OMA.pair_add_297573 {ι : Type} (β : ι → ℤ) (c d : ι →₀ ℤ) :
    pair β (c + d) = pair β c + pair β d := by
  unfold pair
  rw [map_add]

theorem OMA.pair_smul_297573 {ι : Type} (β : ι → ℤ) (n : ℤ) (c : ι →₀ ℤ) :
    pair β (n • c) = n * pair β c := by
  unfold pair
  rw [map_smul, smul_eq_mul]

theorem OMA.pair_zero_297573 {ι : Type} (β : ι → ℤ) : pair β (0 : ι →₀ ℤ) = 0 := by
  unfold pair
  rw [map_zero]

theorem OMA.pair_single_297573 {ι : Type} (β : ι → ℤ) (x : ι) (n : ℤ) :
    pair β (Finsupp.single x n) = n * β x := by
  unfold pair
  rw [Finsupp.linearCombination_single, smul_eq_mul]

theorem OMA.pair_ab_297573 {ι : Type} (β : ι → ℤ) (L : List (ι × Bool)) :
    pair β (ab L) = ev β L := by
  induction L with
  | nil => exact OMA.pair_zero_297573 β
  | cons l t ih =>
    obtain ⟨x, s⟩ := l
    show pair β (Finsupp.single x (sgn s) + ab t) = sgn s * β x + ev β t
    rw [OMA.pair_add_297573, OMA.pair_single_297573, ih]

theorem OMA.ab_append_297573 {ι : Type} (L₁ L₂ : List (ι × Bool)) :
    ab (L₁ ++ L₂) = ab L₁ + ab L₂ := by
  induction L₁ with
  | nil =>
    show ab L₂ = 0 + ab L₂
    rw [zero_add]
  | cons l t ih =>
    obtain ⟨x, s⟩ := l
    show Finsupp.single x (sgn s) + ab (t ++ L₂) = Finsupp.single x (sgn s) + ab t + ab L₂
    rw [ih, add_assoc]

theorem OMA.capW_append_297573 {ι : Type} (α : ι → ℤ) (L₁ L₂ : List (ι × Bool)) :
    capW α (L₁ ++ L₂) = capW α L₁ + capW α L₂ + ev α L₁ • ab L₂ := by
  induction L₁ with
  | nil =>
    show capW α L₂ = 0 + capW α L₂ + (0 : ℤ) • ab L₂
    rw [zero_add, zero_smul, add_zero]
  | cons l t ih =>
    obtain ⟨x, s⟩ := l
    show Finsupp.single x (if s then 0 else α x) + (sgn s * α x) • ab (t ++ L₂) + capW α (t ++ L₂) =
      Finsupp.single x (if s then 0 else α x) + (sgn s * α x) • ab t + capW α t + capW α L₂ +
        (sgn s * α x + ev α t) • ab L₂
    rw [ih, OMA.ab_append_297573, smul_add, add_smul]
    abel

theorem OMA.capW_pair_297573 {ι : Type} (α : ι → ℤ) (x : ι) (b : Bool) :
    capW α [(x, b), (x, !b)] = 0 := by
  cases b <;> simp [capW, ab, sgn]

theorem OMA.ab_pair_297573 {ι : Type} (x : ι) (b : Bool) :
    ab [(x, b), (x, !b)] = 0 := by
  cases b <;> simp [ab, sgn]

theorem OMA.ev_pair_297573 {ι : Type} (α : ι → ℤ) (x : ι) (b : Bool) :
    ev α [(x, b), (x, !b)] = 0 := by
  cases b <;> simp [ev, sgn]

theorem OMA.capW_step_297573 {ι : Type} (α : ι → ℤ) (L₁ L₂ : List (ι × Bool)) (x : ι) (b : Bool) :
    capW α (L₁ ++ (x, b) :: (x, !b) :: L₂) = capW α (L₁ ++ L₂) := by
  have e : L₁ ++ (x, b) :: (x, !b) :: L₂ = L₁ ++ ([(x, b), (x, !b)] ++ L₂) := rfl
  rw [e]
  simp only [OMA.capW_append_297573, OMA.ab_append_297573, OMA.capW_pair_297573,
    OMA.ab_pair_297573, OMA.ev_pair_297573, zero_smul, zero_add, add_zero]

noncomputable def OMA.C_297573 {ι : Type} (α : ι → ℤ) : FreeGroup ι → (ι →₀ ℤ) :=
  fun w => Quot.liftOn w (capW α) (fun L₁ L₂ h => by
    cases h
    exact OMA.capW_step_297573 α _ _ _ _)

theorem OMA.C_mk_297573 {ι : Type} (α : ι → ℤ) (L : List (ι × Bool)) :
    OMA.C_297573 α (FreeGroup.mk L) = capW α L := rfl

theorem OMA.hom_ev_297573 {ι G : Type} [Group G] (π : FreeGroup ι →* G) (a : G → ℤ) (α : ι → ℤ)
    (ha : ∀ x y : G, a (x * y) = a x + a y) (hgen : ∀ i, a (π (FreeGroup.of i)) = α i)
    (L : List (ι × Bool)) : a (π (FreeGroup.mk L)) = ev α L := by
  have ha1 : a 1 = 0 := by
    have h := ha 1 1
    rw [mul_one] at h
    linarith
  have hinv : ∀ g : G, a g⁻¹ = -a g := by
    intro g
    have h := ha g g⁻¹
    rw [mul_inv_cancel, ha1] at h
    linarith
  induction L with
  | nil =>
    show a (π (FreeGroup.mk [])) = 0
    rw [← FreeGroup.one_eq_mk, map_one, ha1]
  | cons l t ih =>
    obtain ⟨x, s⟩ := l
    have e : FreeGroup.mk ((x, s) :: t) = FreeGroup.mk [(x, s)] * FreeGroup.mk t := by
      rw [FreeGroup.mul_mk]
      rfl
    show a (π (FreeGroup.mk ((x, s) :: t))) = sgn s * α x + ev α t
    rw [e, map_mul, ha, ih]
    cases s
    · have e2 : FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ := by
        rw [FreeGroup.of, FreeGroup.inv_mk]
        rfl
      rw [e2, map_inv, hinv, hgen]
      simp [sgn]
    · have e2 : FreeGroup.mk [(x, true)] = FreeGroup.of x := rfl
      rw [e2, hgen]
      simp [sgn]

theorem OMA.solution : type_of% @OMA.S_mo_297573.main := by
  intro ι α
  refine ⟨OMA.C_297573 α, fun L => OMA.C_mk_297573 α L, ?_, ?_⟩
  · intro x y
    have e : FreeGroup.of x * FreeGroup.of y * (FreeGroup.of x)⁻¹ * (FreeGroup.of y)⁻¹ =
        FreeGroup.mk [(x, true), (y, true), (x, false), (y, false)] := rfl
    rw [e, OMA.C_mk_297573]
    ext i
    simp [capW, ab, sgn]
    ring
  · intro G _ π a b β ha hb hga hgb
    have ha1 : a 1 = 0 := by
      have h := ha 1 1
      rw [mul_one] at h
      linarith
    have hb1 : b 1 = 0 := by
      have h := hb 1 1
      rw [mul_one] at h
      linarith
    have hbinv : ∀ g : G, b g⁻¹ = -b g := by
      intro g
      have h := hb g g⁻¹
      rw [mul_inv_cancel, hb1] at h
      linarith
    have hmk : ∀ w : FreeGroup ι, ∃ L, w = FreeGroup.mk L :=
      fun w => Quot.inductionOn w (fun L => ⟨L, rfl⟩)
    have hm : ∀ u v : FreeGroup ι, pair β (OMA.C_297573 α (u * v)) =
        pair β (OMA.C_297573 α u) + pair β (OMA.C_297573 α v) + a (π u) * b (π v) := by
      intro u v
      obtain ⟨L₁, rfl⟩ := hmk u
      obtain ⟨L₂, rfl⟩ := hmk v
      rw [FreeGroup.mul_mk, OMA.C_mk_297573, OMA.C_mk_297573, OMA.C_mk_297573,
        OMA.capW_append_297573, OMA.pair_add_297573, OMA.pair_add_297573, OMA.pair_smul_297573,
        OMA.pair_ab_297573, OMA.hom_ev_297573 π a α ha hga L₁, OMA.hom_ev_297573 π b β hb hgb L₂]
    have hP1 : pair β (OMA.C_297573 α 1) = 0 := by
      rw [FreeGroup.one_eq_mk, OMA.C_mk_297573]
      exact OMA.pair_zero_297573 β
    refine ⟨hm, ?_, ?_, ?_⟩
    · intro r r2 hr hr2
      rw [hm, hr, ha1, zero_mul, add_zero]
    · intro g r hr
      have h1 := hm (g * r) g⁻¹
      have h2 := hm g r
      have h3 := hm g g⁻¹
      have e1 : a (π (g * r)) = a (π g) := by rw [map_mul, hr, mul_one]
      have e2 : b (π g⁻¹) = -b (π g) := by rw [map_inv, hbinv]
      have e3 : b (π r) = 0 := by rw [hr, hb1]
      rw [e1, e2] at h1
      rw [e3] at h2
      rw [mul_inv_cancel, e2, hP1] at h3
      linear_combination h1 + h2 - h3
    · intro s hs x y
      have h1 := hm (s x) (s y)
      have h2 := hm (s x * s y * (s (x * y))⁻¹) (s (x * y))
      have e1 : s x * s y * (s (x * y))⁻¹ * s (x * y) = s x * s y := by
        rw [inv_mul_cancel_right]
      have e2 : π (s x * s y * (s (x * y))⁻¹) = 1 := by
        rw [map_mul, map_mul, map_inv, hs, hs, hs, mul_inv_cancel]
      rw [hs, hs] at h1
      rw [e1, e2, ha1, zero_mul, add_zero] at h2
      linear_combination h2 - h1
