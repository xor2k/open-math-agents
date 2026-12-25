import OMAStatements.S_mo_167408

open OMA.S_mo_167408

theorem rep_mk_smul {F : Type} [Field F] (v : Fin 3 → F) (hv : v ≠ 0) :
    ∃ a : Fˣ, (Projectivization.mk F v hv).rep = (a : F) • v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  exact ⟨a, by rw [← ha, Units.smul_def]⟩

theorem inc_mk_left {F : Type} [Field F] (v : Fin 3 → F) (hv : v ≠ 0) (L : Pt F)
    (h : dotProduct v L.rep = 0) : Inc (Projectivization.mk F v hv) L := by
  obtain ⟨a, ha⟩ := rep_mk_smul v hv
  unfold Inc
  rw [ha, smul_dotProduct, h, smul_zero]

theorem inc_mk_right {F : Type} [Field F] (P : Pt F) (w : Fin 3 → F) (hw : w ≠ 0)
    (h : dotProduct P.rep w = 0) : Inc P (Projectivization.mk F w hw) := by
  obtain ⟨b, hb⟩ := rep_mk_smul w hw
  unfold Inc
  rw [hb, dotProduct_smul, h, smul_zero]

theorem card_vec (F : Type) [Field F] [Fintype F] :
    Nat.card (Fin 3 → F) = Fintype.card F ^ 3 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

theorem card_ne_zero_vec (F : Type) [Field F] [Fintype F] :
    Nat.card {w : Fin 3 → F // w ≠ 0} = Fintype.card F ^ 3 - 1 := by
  classical
  show Nat.card {w : Fin 3 → F // ¬ w = 0} = Fintype.card F ^ 3 - 1
  have h := Nat.card_congr (Equiv.sumCompl (fun w : Fin 3 → F => w = 0))
  have h1 : Nat.card {w : Fin 3 → F // w = 0} = 1 := Nat.card_unique
  rw [Nat.card_sum, h1, card_vec] at h
  omega

theorem card_pt (F : Type) [Field F] [Fintype F] :
    Nat.card (Pt F) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  have h3 : Module.finrank F (Fin 3 → F) = 3 := by simp
  rw [Projectivization.card_of_finrank F (Fin 3 → F) h3, Nat.card_eq_fintype_card]
  simp [Finset.sum_range_succ]
  ring

theorem card_perp (F : Type) [Field F] [Fintype F] (w : Fin 3 → F) (hw : w ≠ 0) :
    Nat.card {v : Fin 3 → F // dotProduct v w = 0} = Fintype.card F ^ 2 := by
  let f : (Fin 3 → F) →ₗ[F] F :=
    { toFun := fun v => dotProduct v w
      map_add' := fun x y => add_dotProduct x y w
      map_smul' := fun c x => by simp [smul_dotProduct] }
  have hsurj : Function.Surjective f := by
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext h)
    intro c
    refine ⟨Pi.single i (c * (w i)⁻¹), ?_⟩
    show dotProduct (Pi.single i (c * (w i)⁻¹)) w = c
    rw [single_dotProduct, mul_assoc, inv_mul_cancel₀ hi, mul_one]
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have h3 : Module.finrank F (Fin 3 → F) = 3 := by simp
  rw [hrange, finrank_top, Module.finrank_self, h3] at hrn
  have hker : Module.finrank F (LinearMap.ker f) = 2 := by omega
  have hc := Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.ker f)
  rw [hker, Nat.card_eq_fintype_card (α := F)] at hc
  rw [← hc]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun v => by rw [LinearMap.mem_ker]; rfl))

theorem card_perp_ne (F : Type) [Field F] [Fintype F] (w : Fin 3 → F) (hw : w ≠ 0) :
    Nat.card {v : Fin 3 → F // v ≠ 0 ∧ dotProduct v w = 0} = Fintype.card F ^ 2 - 1 := by
  classical
  have e : {v : Fin 3 → F // dotProduct v w = 0} ≃
      Unit ⊕ {v : Fin 3 → F // v ≠ 0 ∧ dotProduct v w = 0} :=
    { toFun := fun v => if h : v.1 = 0 then Sum.inl () else Sum.inr ⟨v.1, h, v.2⟩
      invFun := fun s => match s with
        | Sum.inl _ => ⟨0, by simp⟩
        | Sum.inr v => ⟨v.1, v.2.2⟩
      left_inv := by
        rintro ⟨v, hv⟩
        by_cases h : v = 0
        · subst h; simp
        · dsimp only; rw [dif_neg h]
      right_inv := by
        rintro (u | ⟨v, hv0, hv⟩)
        · simp
        · dsimp only; rw [dif_neg hv0] }
  have h := Nat.card_congr e
  rw [Nat.card_sum, card_perp F w hw, Nat.card_unique] at h
  omega

/-- Ordered pairs of nonzero orthogonal vectors. -/
abbrev OPairs (F : Type) [Field F] : Type :=
  {p : (Fin 3 → F) × (Fin 3 → F) // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ dotProduct p.1 p.2 = 0}

theorem card_opairs (F : Type) [Field F] [Fintype F] :
    Nat.card (OPairs F) = (Fintype.card F ^ 3 - 1) * (Fintype.card F ^ 2 - 1) := by
  classical
  have e : OPairs F ≃ Σ w : {w : Fin 3 → F // w ≠ 0},
      {v : Fin 3 → F // v ≠ 0 ∧ dotProduct v w.1 = 0} :=
    { toFun := fun p => ⟨⟨p.1.2, p.2.2.1⟩, ⟨p.1.1, p.2.1, p.2.2.2⟩⟩
      invFun := fun s => ⟨(s.2.1, s.1.1), s.2.2.1, s.1.2, s.2.2.2⟩
      left_inv := fun p => rfl
      right_inv := fun s => rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  rw [Finset.sum_congr rfl (fun w _ => card_perp_ne F w.1 w.2), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, card_ne_zero_vec]

theorem proj_inj {F : Type} [Field F] (P P' : Pt F) (a a' : Fˣ)
    (h : (a : F) • P.rep = (a' : F) • P'.rep) : P = P' ∧ a = a' := by
  have hP : P = P' := by
    rw [← Projectivization.mk_rep P, ← Projectivization.mk_rep P',
      Projectivization.mk_eq_mk_iff']
    refine ⟨(a : F)⁻¹ * a', ?_⟩
    rw [mul_smul, ← h, inv_smul_smul₀ a.ne_zero]
  subst hP
  refine ⟨rfl, Units.ext ?_⟩
  exact smul_left_injective F P.rep_nonzero h

theorem card_flag (F : Type) [Field F] [Fintype F] :
    Nat.card (Flag F) = (Fintype.card F ^ 2 + Fintype.card F + 1) * (Fintype.card F + 1) := by
  classical
  let g : Flag F × Fˣ × Fˣ → OPairs F := fun x =>
    ⟨((x.2.1 : F) • x.1.1.1.rep, (x.2.2 : F) • x.1.1.2.rep),
      smul_ne_zero x.2.1.ne_zero x.1.1.1.rep_nonzero,
      smul_ne_zero x.2.2.ne_zero x.1.1.2.rep_nonzero, by
        have hx : dotProduct x.1.1.1.rep x.1.1.2.rep = 0 := x.1.2
        simp only
        rw [smul_dotProduct, dotProduct_smul, hx, smul_zero, smul_zero]⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨⟨⟨P, L⟩, h⟩, a, b⟩ ⟨⟨⟨P', L'⟩, h'⟩, a', b'⟩ hgg
      have h1 := congrArg (fun s : OPairs F => s.1.1) hgg
      have h2 := congrArg (fun s : OPairs F => s.1.2) hgg
      simp only [g] at h1 h2
      obtain ⟨rfl, rfl⟩ := proj_inj P P' a a' h1
      obtain ⟨rfl, rfl⟩ := proj_inj L L' b b' h2
      rfl
    · rintro ⟨⟨v, w⟩, hv, hw, hvw⟩
      obtain ⟨c, hc⟩ := rep_mk_smul v hv
      obtain ⟨d, hd⟩ := rep_mk_smul w hw
      have hinc : Inc (Projectivization.mk F v hv) (Projectivization.mk F w hw) :=
        inc_mk_right _ w hw (by rw [hc, smul_dotProduct, hvw, smul_zero])
      refine ⟨⟨⟨⟨_, _⟩, hinc⟩, c⁻¹, d⁻¹⟩, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · show ((c⁻¹ : Fˣ) : F) • (Projectivization.mk F v hv).rep = v
        rw [hc, Units.val_inv_eq_inv_val, inv_smul_smul₀ c.ne_zero]
      · show ((d⁻¹ : Fˣ) : F) • (Projectivization.mk F w hw).rep = w
        rw [hd, Units.val_inv_eq_inv_val, inv_smul_smul₀ d.ne_zero]
  have h := Nat.card_eq_of_bijective g hg
  rw [card_opairs, Nat.card_prod, Nat.card_prod, Nat.card_units, Nat.card_eq_fintype_card (α := F)] at h
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card F = r + 1 := ⟨Fintype.card F - 1, by omega⟩
  rw [hr] at h ⊢
  have hr0 : 0 < r := by omega
  have e3 : (r + 1) ^ 3 - 1 = r * ((r + 1) ^ 2 + (r + 1) + 1) := by
    apply Nat.sub_eq_of_eq_add; ring
  have e2 : (r + 1) ^ 2 - 1 = r * ((r + 1) + 1) := by
    apply Nat.sub_eq_of_eq_add; ring
  rw [e3, e2, Nat.add_sub_cancel] at h
  have hrr : 0 < r * r := Nat.mul_pos hr0 hr0
  apply Nat.eq_of_mul_eq_mul_right hrr
  rw [h]; ring

theorem exists_perp {F : Type} [Field F] (w : Fin 3 → F) :
    ∃ v : Fin 3 → F, v ≠ 0 ∧ dotProduct v w = 0 := by
  by_cases h : w 0 = 0 ∧ w 1 = 0
  · refine ⟨Pi.single 0 1, by simp, ?_⟩
    rw [single_dotProduct, one_mul]; exact h.1
  · refine ⟨![-(w 1), w 0, 0], ?_, ?_⟩
    · intro hz
      apply h
      have h0 := congrFun hz 0
      have h1 := congrFun hz 1
      simp at h0 h1
      exact ⟨h1, h0⟩
    · simp [dotProduct, Fin.sum_univ_three]
      try ring

theorem range_eq (F : Type) [Field F] [Fintype F] :
    LinearMap.range (bd F) = LinearMap.ker (aug F) := by
  classical
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => rw [map_add, map_add, hc, hd, add_zero]
    | single e r =>
      simp [bd, aug, Finsupp.linearCombination_single]
  · have hP0 : (Pi.single 0 1 : Fin 3 → F) ≠ 0 := by simp
    let P0 : Pt F := Projectivization.mk F _ hP0
    have hpt : ∀ P : Pt F, Finsupp.single (Sum.inl P) (1 : ℚ) -
        Finsupp.single (Sum.inl P0) 1 ∈ LinearMap.range (bd F) := by
      intro P
      by_cases hPP : P = P0
      · rw [hPP, sub_self]; exact Submodule.zero_mem _
      · have hli : LinearIndependent F ![P.rep, P0.rep] := by
          rw [← Projectivization.independent_mk_iff_LinearIndependent P.rep_nonzero
            P0.rep_nonzero, Projectivization.mk_rep, Projectivization.mk_rep,
            Projectivization.independent_pair_iff_ne]
          exact hPP
        have hc : crossProduct P.rep P0.rep ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr hli
        have h1 : Inc P (Projectivization.mk F _ hc) := inc_mk_right P _ hc (dot_self_cross _ _)
        have h2 : Inc P0 (Projectivization.mk F _ hc) := inc_mk_right P0 _ hc (dot_cross_self _ _)
        refine ⟨Finsupp.single ⟨(P0, _), h2⟩ 1 - Finsupp.single ⟨(P, _), h1⟩ 1, ?_⟩
        simp only [bd, map_sub, Finsupp.linearCombination_single, one_smul]
        abel
    have hline : ∀ L : Pt F, Finsupp.single (Sum.inr L) (1 : ℚ) -
        Finsupp.single (Sum.inl P0) 1 ∈ LinearMap.range (bd F) := by
      intro L
      obtain ⟨v, hv0, hvL⟩ := exists_perp L.rep
      have h : Inc (Projectivization.mk F v hv0) L := inc_mk_left v hv0 L hvL
      have hm := add_mem (LinearMap.mem_range_self (bd F) (Finsupp.single ⟨(_, L), h⟩ 1))
        (hpt (Projectivization.mk F v hv0))
      rw [show bd F (Finsupp.single ⟨(_, L), h⟩ 1) = Finsupp.single (Sum.inr L) (1 : ℚ) -
          Finsupp.single (Sum.inl (Projectivization.mk F v hv0)) 1 by
        simp only [bd, Finsupp.linearCombination_single, one_smul]; rfl] at hm
      rwa [sub_add_sub_cancel] at hm
    have hall : ∀ u : Pt F ⊕ Pt F, Finsupp.single u (1 : ℚ) -
        Finsupp.single (Sum.inl P0) 1 ∈ LinearMap.range (bd F) := by
      rintro (P | L)
      · exact hpt P
      · exact hline L
    have hQ : ∀ c : Pt F ⊕ Pt F →₀ ℚ,
        c - (aug F c) • Finsupp.single (Sum.inl P0) 1 ∈ LinearMap.range (bd F) := by
      intro c
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add c d hc hd =>
        have := add_mem hc hd
        rw [map_add, add_smul]
        convert this using 1
        abel
      | single u r =>
        have := Submodule.smul_mem _ r (hall u)
        rw [smul_sub, Finsupp.smul_single_one] at this
        simpa [aug, Finsupp.linearCombination_single] using this
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have := hQ c
    rwa [hc, zero_smul, sub_zero] at this

theorem OMA.solution : type_of% @OMA.S_mo_167408.main := by
  intro F _ _
  classical
  have : Fintype (Pt F) := Fintype.ofFinite _
  have : Fintype (Flag F) := Fintype.ofFinite _
  refine ⟨card_pt F, card_flag F, range_eq F, ?_⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (bd F)
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (aug F)
  have hsurj : LinearMap.range (aug F) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    refine ⟨Finsupp.single (Sum.inl (Projectivization.mk F (Pi.single 0 1) (by simp))) r, ?_⟩
    simp [aug, Finsupp.linearCombination_single]
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card, Nat.card_sum, card_pt] at hrn2
  rw [range_eq, Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, card_flag] at hrn
  have h : (Fintype.card F ^ 2 + Fintype.card F + 1) * (Fintype.card F + 1) + 1 =
      Fintype.card F ^ 3 + 2 * (Fintype.card F ^ 2 + Fintype.card F + 1) := by ring
  omega
