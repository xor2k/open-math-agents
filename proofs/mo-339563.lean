import OMAStatements.S_mo_339563

theorem OMA.solution : type_of% @OMA.S_mo_339563.main := by
  intro A₁ A₂ A₃ B₁ B₂ B₃ _ _ _ _ _ _ d₁ d₂ e₁ e₂ f₁ f₂ f₃ hd he c1 c2
  have inj : (Function.Injective (Int.castAddHom ℚ) ) := Int.cast_injective
  have sep : ∀ (G : Type) [AddCommGroup G] (x : G), x ≠ 0 → ∃ c : G →+ AddCircle (1 : ℚ), c x ≠ 0 := by
    intro G _ x hx
    obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (A := G) hx
    exact ⟨c, hc⟩
  have ext : ∀ (G H : Type) [AddCommGroup G] [AddCommGroup H] (i : G →+ H), Function.Injective i →
      ∀ c : G →+ AddCircle (1 : ℚ), ∃ c' : H →+ AddCircle (1 : ℚ), c'.comp i = c := by
    intro G H _ _ i hi c
    obtain ⟨c', hc'⟩ := CharacterModule.dual_surjective_of_injective i.toIntLinearMap hi c
    refine ⟨c', AddMonoidHom.ext fun x => ?_⟩
    exact DFunLike.congr_fun hc' x
  have factor : ∀ (G H : Type) [AddCommGroup G] [AddCommGroup H] (p : G →+ H) (c : G →+ AddCircle (1 : ℚ)),
      (∀ x, p x = 0 → c x = 0) → ∃ c' : H →+ AddCircle (1 : ℚ), c = c'.comp p := by
    intro G H _ _ p c h
    have hk : p.ker ≤ c.ker := fun x hx => h x hx
    let q : G ⧸ p.ker →+ AddCircle (1 : ℚ) := QuotientAddGroup.lift p.ker c hk
    obtain ⟨c', hc'⟩ := ext _ _ (QuotientAddGroup.kerLift p) (QuotientAddGroup.kerLift_injective p) q
    refine ⟨c', AddMonoidHom.ext fun x => ?_⟩
    have := DFunLike.congr_fun hc' (QuotientAddGroup.mk x)
    exact this.symm
  let ZA := d₂.ker
  let ZB := e₂.ker
  let IA : AddSubgroup ZA := d₁.range.addSubgroupOf ZA
  let IB : AddSubgroup ZB := e₁.range.addSubgroupOf ZB
  let fz : ZA →+ ZB := (f₂.comp ZA.subtype).codRestrict ZB fun a => by
    have := DFunLike.congr_fun c2 a.1
    have ha : d₂ a.1 = 0 := a.2
    simp [ha] at this
    exact this.symm
  have hfz : IA ≤ IB.comap fz := by
    rintro a ⟨x, hx⟩
    refine ⟨f₁ x, ?_⟩
    have := DFunLike.congr_fun c1 x
    simp at this
    change e₁ (f₁ x) = f₂ a.1
    rw [← this, hx]; rfl
  let h : ZA ⧸ IA →+ ZB ⧸ IB := QuotientAddGroup.map IA IB fz hfz
  have H1 : (∀ a, d₂ a = 0 → f₂ a ∈ e₁.range → a ∈ d₁.range) ↔ Function.Injective h := by
    rw [injective_iff_map_eq_zero]
    constructor
    · intro H x hx
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
      have hx' : fz a ∈ IB := (QuotientAddGroup.eq_zero_iff _).mp hx
      exact (QuotientAddGroup.eq_zero_iff _).mpr (H a.1 a.2 hx')
    · intro H a ha hf
      have hx : h (QuotientAddGroup.mk ⟨a, ha⟩) = 0 := (QuotientAddGroup.eq_zero_iff (fz ⟨a, ha⟩)).mpr hf
      exact (QuotientAddGroup.eq_zero_iff (N := IA) _).mp (H _ hx)
  have H2 : (∀ b, e₂ b = 0 → ∃ a, d₂ a = 0 ∧ b - f₂ a ∈ e₁.range) ↔ Function.Surjective h := by
    constructor
    · intro H y
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
      obtain ⟨a, ha, hab⟩ := H b.1 b.2
      refine ⟨QuotientAddGroup.mk ⟨a, ha⟩, ?_⟩
      change QuotientAddGroup.mk (fz ⟨a, ha⟩) = QuotientAddGroup.mk b
      rw [QuotientAddGroup.eq]
      change -(f₂ a) + b.1 ∈ e₁.range
      rwa [neg_add_eq_sub]
    · intro H b hb
      obtain ⟨x, hx⟩ := H (QuotientAddGroup.mk ⟨b, hb⟩)
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
      refine ⟨a.1, a.2, ?_⟩
      have := QuotientAddGroup.eq.mp (show (QuotientAddGroup.mk (fz a) : ZB ⧸ IB) = QuotientAddGroup.mk ⟨b, hb⟩ from hx)
      change -(f₂ a.1) + b ∈ e₁.range at this
      rwa [neg_add_eq_sub] at this
  -- cocycles of the dual complex give characters of homology
  have homA : ∀ φ : A₂ →+ AddCircle (1 : ℚ), φ.comp d₁ = 0 → ∃ c : ZA ⧸ IA →+ AddCircle (1 : ℚ), ∀ a : ZA, c a = φ a.1 := by
    intro φ hφ
    refine ⟨QuotientAddGroup.lift IA (φ.comp ZA.subtype) ?_, fun a => rfl⟩
    rintro a ⟨x, hx⟩
    have := DFunLike.congr_fun hφ x
    simpa [hx] using this
  have homB : ∀ ψ : B₂ →+ AddCircle (1 : ℚ), ψ.comp e₁ = 0 → ∃ c : ZB ⧸ IB →+ AddCircle (1 : ℚ), ∀ b : ZB, c b = ψ b.1 := by
    intro ψ hψ
    refine ⟨QuotientAddGroup.lift IB (ψ.comp ZB.subtype) ?_, fun b => rfl⟩
    rintro b ⟨x, hx⟩
    have := DFunLike.congr_fun hψ x
    simpa [hx] using this
  have liftB : ∀ c : ZB ⧸ IB →+ AddCircle (1 : ℚ), ∃ ψ : B₂ →+ AddCircle (1 : ℚ), ψ.comp e₁ = 0 ∧ ∀ b : ZB, ψ b.1 = c b := by
    intro c
    obtain ⟨ψ, hψ⟩ := ext _ _ ZB.subtype Subtype.val_injective (c.comp (QuotientAddGroup.mk' IB))
    have val : ∀ b : ZB, ψ b.1 = c b := fun b => DFunLike.congr_fun hψ b
    refine ⟨ψ, AddMonoidHom.ext fun x => ?_, val⟩
    have hx : e₂ (e₁ x) = 0 := DFunLike.congr_fun he x
    have h0 : (QuotientAddGroup.mk (⟨e₁ x, hx⟩ : ZB) : ZB ⧸ IB) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩
    have := val ⟨e₁ x, hx⟩
    rw [h0, map_zero] at this
    exact this
  have liftA : ∀ c : ZA ⧸ IA →+ AddCircle (1 : ℚ), ∃ φ : A₂ →+ AddCircle (1 : ℚ), φ.comp d₁ = 0 ∧ ∀ a : ZA, φ a.1 = c a := by
    intro c
    obtain ⟨φ, hφ⟩ := ext _ _ ZA.subtype Subtype.val_injective (c.comp (QuotientAddGroup.mk' IA))
    have val : ∀ a : ZA, φ a.1 = c a := fun a => DFunLike.congr_fun hφ a
    refine ⟨φ, AddMonoidHom.ext fun x => ?_, val⟩
    have hx : d₂ (d₁ x) = 0 := DFunLike.congr_fun hd x
    have h0 : (QuotientAddGroup.mk (⟨d₁ x, hx⟩ : ZA) : ZA ⧸ IA) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩
    have := val ⟨d₁ x, hx⟩
    rw [h0, map_zero] at this
    exact this
  rw [H1, H2]
  constructor
  · rintro ⟨hi, hs⟩
    constructor
    · intro ψ hψ ⟨χ, hχ⟩
      refine factor _ _ e₂ ψ fun b hb => ?_
      obtain ⟨c, hc⟩ := homB ψ hψ
      obtain ⟨x, hx⟩ := hs (QuotientAddGroup.mk ⟨b, hb⟩)
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
      have v : c (h (QuotientAddGroup.mk a)) = ψ (f₂ a.1) := hc (fz a)
      rw [hx, hc] at v
      have w := DFunLike.congr_fun hχ a.1
      have ha : d₂ a.1 = 0 := a.2
      simp [ha] at w
      exact v.trans w
    · intro φ hφ
      obtain ⟨c, hc⟩ := homA φ hφ
      obtain ⟨c', hc'⟩ := ext _ _ h hi c
      obtain ⟨ψ, hψ, val⟩ := liftB c'
      refine ⟨ψ, hψ, factor _ _ d₂ _ fun a ha => ?_⟩
      have w : c' (h (QuotientAddGroup.mk ⟨a, ha⟩)) = c (QuotientAddGroup.mk ⟨a, ha⟩) := DFunLike.congr_fun hc' _
      have v : ψ (f₂ a) = c' (h (QuotientAddGroup.mk ⟨a, ha⟩)) := val (fz ⟨a, ha⟩)
      rw [w, hc] at v
      simp [v]
  · rintro ⟨Ci, Cs⟩
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra hne
      obtain ⟨c, hc⟩ := sep _ x hne
      obtain ⟨φ, hφ, val⟩ := liftA c
      obtain ⟨ψ, hψ, χ, hχ⟩ := Cs φ hφ
      obtain ⟨c', hc'⟩ := homB ψ hψ
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
      have w := DFunLike.congr_fun hχ a.1
      have ha : d₂ a.1 = 0 := a.2
      simp [ha, sub_eq_zero] at w
      have v : c' (h (QuotientAddGroup.mk a)) = ψ (f₂ a.1) := hc' (fz a)
      rw [hx, map_zero] at v
      exact hc (by rw [← val a, w, ← v])
    · intro y
      by_contra hne
      have hne' : (QuotientAddGroup.mk y : (ZB ⧸ IB) ⧸ h.range) ≠ 0 := by
        rw [Ne, QuotientAddGroup.eq_zero_iff]
        exact hne
      obtain ⟨c, hc⟩ := sep _ _ hne'
      let c₀ := c.comp (QuotientAddGroup.mk' h.range)
      have kill : ∀ x, c₀ (h x) = 0 := by
        intro x
        have : (QuotientAddGroup.mk (h x) : (ZB ⧸ IB) ⧸ h.range) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩
        change c (QuotientAddGroup.mk (h x)) = 0
        rw [this, map_zero]
      obtain ⟨ψ, hψ, val⟩ := liftB c₀
      have coc : ∃ χ : A₃ →+ AddCircle (1 : ℚ), ψ.comp f₂ = χ.comp d₂ := by
        refine factor _ _ d₂ _ fun a ha => ?_
        have v : ψ (f₂ a) = c₀ (h (QuotientAddGroup.mk ⟨a, ha⟩)) := val (fz ⟨a, ha⟩)
        rw [kill] at v
        exact v
      obtain ⟨χ, hχ⟩ := Ci ψ hψ coc
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
      apply hc
      change c₀ (QuotientAddGroup.mk b) = 0
      rw [← val b, hχ]
      have hb : e₂ b.1 = 0 := b.2
      simp [hb]
