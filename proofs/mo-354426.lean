import OMAStatements.S_mo_354426

namespace OMA.P_mo_354426

open Function OMA.S_mo_354426

private theorem stableSection : StableSectionCriterion := by
  intro G P X _ L R s hL hR hcomm _ _ hstable hbij p q
  let c (g : G) (x : X) := R g⁻¹ (L g (s x))
  have hc : Bijective (fun p : G × X ↦ c p.1 p.2) := hbij
  have coords_inj {g k : G} {x y : X} (heq : c g x = c k y) : (g, x) = (k, y) :=
    hc.1 heq
  -- The right action preserves each slice with fixed group coordinate.
  have right_preserves (h g : G) (x : X) : ∃ y, R h (c g x) = c g y := by
    obtain ⟨y, hy⟩ := hstable (g⁻¹ * h * g) x
    refine ⟨y, ?_⟩
    calc
      R h (c g x) = R (g⁻¹ * h) (L g (s x)) := hR _ _ _
      _ = R g⁻¹ (L g (R (g⁻¹ * h * g) (s x))) := by
        rw [hcomm, hR, mul_assoc (g⁻¹ * h), mul_inv_cancel, mul_one]
      _ = c g y := by rw [hy]
  have left_as_right (h g : G) (x : X) : L h (c g x) = R h (c (h * g) x) := by
    dsimp only [c]
    rw [hcomm, hL, hR]
    simp [mul_assoc]
  obtain ⟨⟨g, x⟩, hp⟩ := hc.2 p
  obtain ⟨⟨k, y⟩, hq⟩ := hc.2 q
  change c g x = p at hp
  change c k y = q at hq
  rw [← hp, ← hq]
  change ∃! t : G × X × X, ∃ h : G,
    R h⁻¹ (c g x) = c t.1 t.2.1 ∧ L h (c k y) = c t.1 t.2.2
  -- The group coordinates after the middle action are g and h * k.
  let h := g * k⁻¹
  have hh : h * k = g := by simp [h]
  obtain ⟨u, hu⟩ := right_preserves h⁻¹ g x
  obtain ⟨v, hv⟩ := right_preserves h g y
  have hv_left : L h (c k y) = c g v := by rw [left_as_right, hh, hv]
  refine ⟨(g, u, v), ⟨h, hu, hv_left⟩, ?_⟩
  rintro ⟨j, u', v'⟩ ⟨h', hu', hv'⟩
  obtain ⟨z, hz⟩ := right_preserves h'⁻¹ g x
  have hg : g = j := congrArg Prod.fst (coords_inj (hz.symm.trans hu'))
  subst j
  obtain ⟨w, hw⟩ := right_preserves h' (h' * k) y
  have hleft : L h' (c k y) = c (h' * k) w := (left_as_right h' k y).trans hw
  have hhk : h' * k = g := congrArg Prod.fst (coords_inj (hleft.symm.trans hv'))
  have heq : h' = h := mul_right_cancel (hhk.trans hh.symm)
  subst h'
  have hu_eq : u' = u := congrArg Prod.snd (coords_inj (hu'.symm.trans hu))
  have hv_eq : v' = v := congrArg Prod.snd (coords_inj (hv'.symm.trans hv_left))
  rw [hu_eq, hv_eq]

private theorem quotient_surjective : Surjective quotientCoordinates := by
  rintro ⟨x, w, t⟩
  exact ⟨((x, t), (0, w)), by simp [quotientCoordinates]⟩

private theorem quotient_fibers (p q : (ℂ × ℂ) × (ℂ × ℂ)) :
    quotientCoordinates p = quotientCoordinates q ↔
      ∃ g, q = (right p.1 (-g), left g p.2) := by
  constructor
  · rcases p with ⟨⟨x, y⟩, z, w⟩
    rcases q with ⟨⟨x', y'⟩, z', w'⟩
    intro heq
    simp only [quotientCoordinates, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, hs⟩
    refine ⟨z' - z, ?_⟩
    simp only [right, left, Prod.mk.injEq, true_and, and_true]
    exact ⟨by linear_combination -hs, by ring⟩
  · rintro ⟨g, rfl⟩
    simp only [quotientCoordinates, right, left, Prod.mk.injEq, true_and]
    abel

private theorem original_iso (a b : ℂ) (hab : a + b ≠ 0) : IsAnalyticIso (original a b) := by
  let t (p : ℂ × ℂ) := (p.1 + p.2) / (a + b)
  let inv (p : ℂ × ℂ) := (p.1 - a * t p, t p)
  refine ⟨?_, inv, ?_, ?_, ?_⟩
  · unfold original right left line
    fun_prop
  · dsimp [inv, t]
    fun_prop
  · rintro ⟨g, x⟩
    simp only [original, right, left, line, inv, t, Prod.mk.injEq]
    constructor <;> field_simp [hab] <;> ring
  · rintro ⟨u, v⟩
    simp only [original, right, left, line, inv, t, Prod.mk.injEq]
    constructor <;> field_simp [hab] <;> ring

private theorem diagonal_iso (a b : ℂ) (hab : a + b ≠ 0) :
    IsAnalyticIso (diagonal a b) ↔ a ≠ b := by
  constructor
  · rintro ⟨_, inv, _, hinv, _⟩ rfl
    have heq : diagonal a a (a, 0, 1) = diagonal a a (0, 1, 0) := by
      simp [diagonal, quotientCoordinates, right, left, line]
    have h := congrArg (fun p : ℂ × ℂ × ℂ ↦ p.2.1) (hinv.injective heq)
    exact zero_ne_one h
  · intro hne
    let d := a * a - b * b
    have hd : d ≠ 0 := by
      rw [show d = (a + b) * (a - b) by dsimp [d]; ring]
      exact mul_ne_zero hab (sub_ne_zero.mpr hne)
    -- Adding the first two outputs eliminates the group parameter.
    let s (p : ℂ × ℂ × ℂ) := (a * (p.1 + p.2.1) - b * p.2.2) / d
    let t (p : ℂ × ℂ × ℂ) := (a * p.2.2 - b * (p.1 + p.2.1)) / d
    let inv (p : ℂ × ℂ × ℂ) := (p.1 - a * s p, s p, t p)
    refine ⟨?_, inv, ?_, ?_, ?_⟩
    · unfold diagonal quotientCoordinates right left line
      fun_prop
    · dsimp [inv, s, t]
      fun_prop
    · rintro ⟨g, x, y⟩
      simp only [diagonal, quotientCoordinates, right, left, line, inv, s, t, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp [hd] <;> dsimp only [d] <;> ring
    · rintro ⟨u, v, w⟩
      simp only [diagonal, quotientCoordinates, right, left, line, inv, s, t, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp [hd] <;> dsimp only [d] <;> ring

end OMA.P_mo_354426

theorem OMA.solution : type_of% @OMA.S_mo_354426.main := by
  exact ⟨P_mo_354426.stableSection, P_mo_354426.quotient_surjective, P_mo_354426.quotient_fibers,
    fun a b hab ↦ ⟨P_mo_354426.original_iso a b hab, P_mo_354426.diagonal_iso a b hab⟩⟩
