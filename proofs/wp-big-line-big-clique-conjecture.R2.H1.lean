import OMAReductions.R_wp_big_line_big_clique_conjecture_R2

/-!
# Big-line-big-clique conjecture for clique size at most 3

For any `k ≤ 3` and `ℓ > 0`, taking `n = ℓ` suffices:
- If `S` is collinear, any `ℓ`-element subset `L ⊆ S` is collinear.
- Otherwise, `S` contains a triple `(a, b, c)` with strictly positive twice-area
  `area2 a b c = |(b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)|`.
  Choosing `(a, b, c) ∈ S ×ˢ S ×ˢ S` minimizing positive `area2`, no point `r ∈ S` can lie
  in the open segment between any two of `{a, b, c}` (otherwise replacing one endpoint by `r`
  scales `area2` by a factor in `(0, 1)`, contradicting minimality). Any `k`-element subset
  of `{a, b, c}` is then a mutually visible `k`-clique.
-/

namespace OMA.P_wp_big_line_big_clique_conjecture_R2_H1

abbrev Pt := EuclideanSpace ℝ (Fin 2)

private def cross2 (a b c : Pt) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private def area2 (a b c : Pt) : ℝ := |cross2 a b c|

private lemma area2_swap12 (a b c : Pt) : area2 b a c = area2 a b c := by
  unfold area2 cross2
  rw [← abs_neg]
  congr 1
  ring

private lemma area2_swap23 (a b c : Pt) : area2 a c b = area2 a b c := by
  unfold area2 cross2
  rw [← abs_neg]
  congr 1
  ring

private lemma area2_cyc (a b c : Pt) : area2 b c a = area2 a b c := by
  unfold area2 cross2
  congr 1
  ring

private lemma ne_of_area2_pos {a b c : Pt} (h : 0 < area2 a b c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; simp [area2, cross2] at h
  · rintro rfl; simp [area2, cross2] at h
  · rintro rfl; simp [area2, cross2] at h; exact h (by ring)

private lemma area2_openSegment_lt {a b c r : Pt} (hpos : 0 < area2 a b c)
    (hr : r ∈ openSegment ℝ a b) : 0 < area2 a r c ∧ area2 a r c < area2 a b c := by
  obtain ⟨u, v, hu, hv, huv, hcomb⟩ := hr
  have hr0 : r 0 = u * a 0 + v * b 0 := by
    have h0 := congrArg (fun p : Pt => p 0) hcomb.symm
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h0
  have hr1 : r 1 = u * a 1 + v * b 1 := by
    have h1 := congrArg (fun p : Pt => p 1) hcomb.symm
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h1
  have hcross : cross2 a r c = v * cross2 a b c := by
    unfold cross2
    rw [hr0, hr1]
    have hu_eq : u = 1 - v := by linarith
    rw [hu_eq]
    ring
  have harea : area2 a r c = v * area2 a b c := by
    unfold area2
    rw [hcross, abs_mul, abs_of_pos hv]
  rw [harea]
  have hv1 : v < 1 := by linarith
  exact ⟨mul_pos hv hpos, by nlinarith⟩

private lemma collinear_of_cross2_eq_zero (S : Finset Pt)
    (hzero : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, cross2 a b c = 0) :
    Collinear ℝ (S : Set Pt) := by
  by_cases hex : ∃ a ∈ S, ∃ b ∈ S, a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := hex
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b - a, fun c hc => ?_⟩
    have hcS : c ∈ S := Finset.mem_coe.mp hc
    have hcr : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := hzero a ha b hb c hcS
    have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hab
      ext i
      fin_cases i
      · change a 0 = b 0; linarith [hboth.1]
      · change a 1 = b 1; linarith [hboth.2]
    rcases hne with h0 | h1
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · change c 0 = ((c 0 - a 0) / (b 0 - a 0)) * (b 0 - a 0) + a 0
        field_simp [h0]
        ring
      · change c 1 = ((c 0 - a 0) / (b 0 - a 0)) * (b 1 - a 1) + a 1
        field_simp [h0]
        linarith
    · refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i
      · change c 0 = ((c 1 - a 1) / (b 1 - a 1)) * (b 0 - a 0) + a 0
        field_simp [h1]
        linarith
      · change c 1 = ((c 1 - a 1) / (b 1 - a 1)) * (b 1 - a 1) + a 1
        field_simp [h1]
        ring
  · push Not at hex
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    by_cases hne : S.Nonempty
    · obtain ⟨a, ha⟩ := hne
      refine ⟨a, 0, fun c hc => ⟨0, ?_⟩⟩
      have heq : c = a := (hex a ha c (Finset.mem_coe.mp hc)).symm
      simp [heq]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨0, 0, fun _ hc => by simp at hc⟩

end OMA.P_wp_big_line_big_clique_conjecture_R2_H1

theorem OMA.solution : OMA.R_wp_big_line_big_clique_conjecture_R2.H1 := by
  classical
  intro k ℓ hk hℓ hk3
  refine ⟨ℓ, fun S hS => ?_⟩
  by_cases hcol : Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
  · left
    obtain ⟨L, hLS, hLcard⟩ := Finset.exists_subset_card_eq hS
    exact ⟨L, hLS, hLcard, hcol.subset (Finset.coe_subset.mpr hLS)⟩
  · right
    have hex : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
        0 < OMA.P_wp_big_line_big_clique_conjecture_R2_H1.area2 a b c := by
      by_contra hall
      push Not at hall
      apply hcol
      refine OMA.P_wp_big_line_big_clique_conjecture_R2_H1.collinear_of_cross2_eq_zero S
        fun a ha b hb c hc => ?_
      have hle := hall a ha b hb c hc
      have h0 : OMA.P_wp_big_line_big_clique_conjecture_R2_H1.area2 a b c = 0 :=
        le_antisymm hle (abs_nonneg _)
      exact abs_eq_zero.mp h0
    let T := (S ×ˢ S ×ˢ S).filter fun t =>
      0 < OMA.P_wp_big_line_big_clique_conjecture_R2_H1.area2 t.1 t.2.1 t.2.2
    have hTne : T.Nonempty := by
      obtain ⟨a, ha, b, hb, c, hc, hpos⟩ := hex
      exact ⟨(a, b, c), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, hc⟩⟩, hpos⟩⟩
    obtain ⟨⟨a, b, c⟩, hmin_mem, hmin⟩ :=
      Finset.exists_min_image T
        (fun t => OMA.P_wp_big_line_big_clique_conjecture_R2_H1.area2 t.1 t.2.1 t.2.2) hTne
    obtain ⟨hprod, hpos⟩ := Finset.mem_filter.mp hmin_mem
    obtain ⟨haS, hbcS⟩ := Finset.mem_product.mp hprod
    obtain ⟨hbS, hcS⟩ := Finset.mem_product.mp hbcS
    obtain ⟨hab, hac, hbc⟩ := OMA.P_wp_big_line_big_clique_conjecture_R2_H1.ne_of_area2_pos hpos
    have hno_side : ∀ p q w : EuclideanSpace ℝ (Fin 2),
        p ∈ S → q ∈ S → w ∈ S →
        OMA.P_wp_big_line_big_clique_conjecture_R2_H1.area2 p q w =
          OMA.P_wp_big_line_big_clique_conjecture_R2_H1.area2 a b c →
        ∀ r ∈ S, r ∉ openSegment ℝ p q := by
      intro p q w hpS hqS hwS heq r hrS hrseg
      have hpqw_pos : 0 < OMA.P_wp_big_line_big_clique_conjecture_R2_H1.area2 p q w :=
        heq.symm ▸ hpos
      obtain ⟨hprw_pos, hprw_lt⟩ :=
        OMA.P_wp_big_line_big_clique_conjecture_R2_H1.area2_openSegment_lt hpqw_pos hrseg
      have hmemT : (p, r, w) ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hpS, Finset.mem_product.mpr ⟨hrS, hwS⟩⟩, hprw_pos⟩
      have hle := hmin (p, r, w) hmemT
      linarith
    let C₃ : Finset (EuclideanSpace ℝ (Fin 2)) := {a, b, c}
    have hC₃S : C₃ ⊆ S := by
      intro x hx
      simp only [C₃, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hC₃card : C₃.card = 3 := by
      simp [C₃, hab, hac, hbc]
    obtain ⟨C, hCC₃, hCcard⟩ := Finset.exists_subset_card_eq (show k ≤ C₃.card by omega)
    refine ⟨C, hCC₃.trans hC₃S, hCcard, fun p hp q hq hpq r hrS => ?_⟩
    have hp₃ := hCC₃ hp
    have hq₃ := hCC₃ hq
    simp only [C₃, Finset.mem_insert, Finset.mem_singleton] at hp₃ hq₃
    rcases hp₃ with hp' | hp' | hp' <;> rcases hq₃ with hq' | hq' | hq'
    · exact (hpq (hp'.trans hq'.symm)).elim
    · rw [hp', hq']; exact hno_side a b c haS hbS hcS rfl r hrS
    · rw [hp', hq']; exact hno_side a c b haS hcS hbS
        (OMA.P_wp_big_line_big_clique_conjecture_R2_H1.area2_swap23 a b c) r hrS
    · rw [hp', hq']; exact hno_side b a c hbS haS hcS
        (OMA.P_wp_big_line_big_clique_conjecture_R2_H1.area2_swap12 a b c) r hrS
    · exact (hpq (hp'.trans hq'.symm)).elim
    · rw [hp', hq']; exact hno_side b c a hbS hcS haS
        (OMA.P_wp_big_line_big_clique_conjecture_R2_H1.area2_cyc a b c) r hrS
    · rw [hp', hq']; exact hno_side c a b hcS haS hbS
        ((OMA.P_wp_big_line_big_clique_conjecture_R2_H1.area2_cyc b c a).trans
          (OMA.P_wp_big_line_big_clique_conjecture_R2_H1.area2_cyc a b c)) r hrS
    · rw [hp', hq']; exact hno_side c b a hcS hbS haS
        ((OMA.P_wp_big_line_big_clique_conjecture_R2_H1.area2_swap12 b c a).trans
          (OMA.P_wp_big_line_big_clique_conjecture_R2_H1.area2_cyc a b c)) r hrS
    · exact (hpq (hp'.trans hq'.symm)).elim
