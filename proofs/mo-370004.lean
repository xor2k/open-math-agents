import OMAStatements.S_mo_370004

namespace OMA.Mo370004

open S_mo_370004

private abbrev Point := ℝ × ℝ

private def along (p q : Point) (u : ℝ) : Point := p + u • (q - p)

private def lineValue {n : ℕ} (a b c s : Fin n → ℝ) (i : Fin n) (p : Point) : ℝ :=
  s i * (a i * p.1 + b i * p.2 - c i)

private lemma lineValue_zero {n : ℕ} {a b c s : Fin n → ℝ} {i : Fin n} {p : Point}
    (hs : s i ≠ 0) : lineValue a b c s i p = 0 ↔ OnLine a b c i p := by
  simp [lineValue, OnLine, hs, sub_eq_zero]

private lemma lineValue_along {n : ℕ} (a b c s : Fin n → ℝ) (i : Fin n)
    (p q : Point) (u : ℝ) :
    lineValue a b c s i (along p q u) =
      lineValue a b c s i p + u * (lineValue a b c s i q - lineValue a b c s i p) := by
  change lineValue a b c s i (p.1 + u * (q.1 - p.1), p.2 + u * (q.2 - p.2)) = _
  unfold lineValue
  ring

private lemma lineValue_segment {n : ℕ} (a b c s : Fin n → ℝ) (i : Fin n)
    (p q : Point) (u : ℝ) :
    lineValue a b c s i (along p q u) =
      (1 - u) * lineValue a b c s i p + u * lineValue a b c s i q := by
  rw [lineValue_along]
  ring

private lemma zero_between {x y : ℝ} (hx : x ≤ 0) (hy : 0 ≤ y) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ (1 - u) * x + u * y = 0 := by
  by_cases h : x = 0
  · exact ⟨0, le_rfl, zero_le_one, by simp [h]⟩
  have hden : 0 < y - x := sub_pos.mpr ((lt_of_le_of_ne hx h).trans_le hy)
  refine ⟨-x / (y - x), div_nonneg (neg_nonneg.mpr hx) hden.le,
    (div_le_one hden).mpr (by linarith), ?_⟩
  calc
    (1 - -x / (y - x)) * x + (-x / (y - x)) * y = x + (-x / (y - x)) * (y - x) := by ring
    _ = 0 := by rw [div_mul_cancel₀ _ hden.ne', add_neg_cancel]

private lemma line_parameter {a b : ℝ} {p q : Point} (hn : a ≠ 0 ∨ b ≠ 0)
    (heq : a * p.1 + b * p.2 = a * q.1 + b * q.2) :
    ∃ u : ℝ, p + u • (b, -a) = q := by
  by_cases ha : a = 0
  · have hb := hn.resolve_left (fun h => h ha)
    refine ⟨(q.1 - p.1) / b, Prod.ext ?_ ?_⟩
    · change p.1 + (q.1 - p.1) / b * b = q.1
      rw [div_mul_cancel₀ _ hb]
      ring
    · change p.2 + (q.1 - p.1) / b * -a = q.2
      simpa [ha, hb] using heq
  · refine ⟨(p.2 - q.2) / a, Prod.ext ?_ ?_⟩
    · change p.1 + (p.2 - q.2) / a * b = q.1
      field_simp
      linear_combination heq
    · change p.2 + (p.2 - q.2) / a * -a = q.2
      rw [mul_neg, div_mul_cancel₀ _ ha]
      ring

private lemma lineValue_tangent {n : ℕ} (a b c s : Fin n → ℝ) (i k : Fin n)
    (p : Point) (u : ℝ) :
    lineValue a b c s i (p + u • (b k, -a k)) =
      lineValue a b c s i p + u * (s i * (a i * b k - a k * b i)) := by
  change lineValue a b c s i (p.1 + u * b k, p.2 + u * -a k) = _
  unfold lineValue
  ring

private lemma no_bounded_ray {P : Set Point} (hP : Bornology.IsBounded P) {p q : Point}
    (hne : p ≠ q) (hray : ∀ r : ℝ, 0 ≤ r → along p q (-r) ∈ P) : False := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall p).mp hP
  have hdist : 0 < dist p q := dist_pos.mpr hne
  let r := max 0 R / dist p q + 1
  have hr : 0 ≤ r := add_nonneg (div_nonneg (le_max_left 0 R) hdist.le) zero_le_one
  have hbound := Metric.mem_closedBall.mp (hR (hray r hr))
  rw [dist_eq_norm, along, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg hr, ← dist_eq_norm, dist_comm q p] at hbound
  dsimp only [r] at hbound
  rw [add_mul, div_mul_cancel₀ _ hdist.ne', one_mul] at hbound
  linarith [le_max_right 0 R]

private lemma no_bounded_halfplanes_ray {n : ℕ} {a b c s : Fin n → ℝ} {P : Set Point}
    (hP : Bornology.IsBounded P) (hmem : ∀ x, x ∈ P ↔ ∀ i, lineValue a b c s i x ≤ 0)
    {p q : Point} (hp : p ∈ P) (hne : p ≠ q)
    (hdir : ∀ i, lineValue a b c s i p ≤ lineValue a b c s i q) : False := by
  apply no_bounded_ray hP hne
  intro r hr
  apply (hmem _).mpr
  intro i
  rw [lineValue_along]
  exact add_nonpos ((hmem p).mp hp i) (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hr) (sub_nonneg.mpr (hdir i)))

private lemma sign_ne_zero {s : ℝ} (hs : s = 1 ∨ s = -1) : s ≠ 0 := by
  rcases hs with rfl | rfl <;> norm_num

private lemma sign_neg_of_ne {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hne : s ≠ t) : t = -s := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp_all

private theorem uniqueness {n : ℕ} {a b c : Fin n → ℝ} (hgen : GeneralPosition a b c)
    {P Q : Set Point} (hP : IsConvexInducingPolygon a b c P)
    (hQ : IsConvexInducingPolygon a b c Q) : P = Q := by
  classical
  obtain ⟨⟨s, hs, hPs⟩, hPb, hPe⟩ := hP
  obtain ⟨⟨t, ht, hQt⟩, hQb, hQe⟩ := hQ
  by_contra hpq
  obtain ⟨k, hk⟩ : ∃ k, s k ≠ t k := by
    by_contra! h
    exact hpq (by rw [hPs, hQt, funext h])
  let F := lineValue a b c s
  let G := lineValue a b c t
  have hPmem (p : Point) : p ∈ P ↔ ∀ i, F i p ≤ 0 := by rw [hPs]; rfl
  have hQmem (p : Point) : p ∈ Q ↔ ∀ i, G i p ≤ 0 := by rw [hQt]; rfl
  have hsame {i : Fin n} (hi : s i = t i) (x : Point) : F i x = G i x := by
    simp only [F, G, lineValue, hi]
  have hopposite {i : Fin n} (hi : s i ≠ t i) (x : Point) : G i x = -F i x := by
    simp only [F, G, lineValue, sign_neg_of_ne (hs i) (ht i) hi, neg_mul]
  have hQ_ge {q : Point} (hq : q ∈ Q) {i : Fin n} (hi : s i ≠ t i) : 0 ≤ F i q := by
    have h := (hQmem q).mp hq i
    rwa [hopposite hi q, neg_nonpos] at h
  have hzero (i : Fin n) (p : Point) : F i p = 0 ↔ OnLine a b c i p :=
    lineValue_zero (sign_ne_zero (hs i))
  have hsegment (i : Fin n) (p q : Point) (u : ℝ) :
      F i (along p q u) = (1 - u) * F i p + u * F i q :=
    lineValue_segment a b c s i p q u

  obtain ⟨p₀, _, _, _, _, hp₀, _⟩ := hPe k
  let r (u : ℝ) : Point := p₀ + u • (b k, -a k)
  let slope (i : Fin n) : ℝ := s i * (a i * b k - a k * b i)
  have hrValue (i : Fin n) (u : ℝ) : F i (r u) = F i p₀ + u * slope i :=
    lineValue_tangent a b c s i k p₀ u
  have hrOn (u : ℝ) : OnLine a b c k (r u) := by
    apply (hzero k _).mp
    rw [hrValue, (hzero k _).mpr hp₀]
    simp [slope]
  have hslope_ne {i : Fin n} (hi : s i = t i) : slope i ≠ 0 :=
    mul_ne_zero (sign_ne_zero (hs i)) (hgen.2.1 i k (fun h => hk (h ▸ hi)))

  -- Each common supporting line meets the separating line within the convex hull of P and Q.
  have hcross (i : Fin n) (hi : s i = t i) :
      ∃ u : ℝ, F i (r u) = 0 ∧ ∀ j, s j = t j → F j (r u) ≤ 0 := by
    obtain ⟨p, hp, _, _, _, hpi, _⟩ := hPe i
    obtain ⟨q, hq, _, _, _, hqi, _⟩ := hQe i
    obtain ⟨u, h0, h1, hz⟩ := zero_between ((hPmem p).mp hp k) (hQ_ge hq hk)
    have hzOn : OnLine a b c k (along p q u) :=
      (hzero k _).mp ((hsegment k p q u).trans hz)
    obtain ⟨v, hv⟩ := line_parameter (hgen.1 k) (hp₀.trans hzOn.symm)
    change r v = along p q u at hv
    refine ⟨v, ?_, ?_⟩
    · rw [hv, hsegment, (hzero i _).mpr hpi, (hzero i _).mpr hqi]
      simp
    · intro j hj
      rw [hv, hsegment, hsame hj q]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) ((hPmem p).mp hp j))
        (mul_nonpos_of_nonneg_of_nonpos h0 ((hQmem q).mp hq j))

  -- On the separating line, a common inequality bounds the parameter from above or below.
  -- Two common inequalities bounding it in the same direction have the same zero.
  have sameSlopeSign (i j : Fin n) (hi : s i = t i) (hj : s j = t j)
      (hsign : 0 < slope i ↔ 0 < slope j) : i = j := by
    obtain ⟨u, hui, hu⟩ := hcross i hi
    obtain ⟨v, hvj, hv⟩ := hcross j hj
    have hdi : (v - u) * slope i ≤ 0 := by
      have h := hv i hi
      rw [hrValue] at h
      nlinarith only [h, hrValue i u ▸ hui]
    have hdj : (u - v) * slope j ≤ 0 := by
      have h := hu j hj
      rw [hrValue] at h
      nlinarith only [h, hrValue j v ▸ hvj]
    have huv : u = v := by
      by_cases hpos : 0 < slope i
      · exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_left hdj (hsign.mp hpos)))
          (sub_nonpos.mp (nonpos_of_mul_nonpos_left hdi hpos))
      · have hi_neg := lt_of_le_of_ne (le_of_not_gt hpos) (hslope_ne hi)
        have hj_neg := lt_of_le_of_ne (le_of_not_gt (fun h => hpos (hsign.mpr h))) (hslope_ne hj)
        exact le_antisymm (sub_nonneg.mp (nonneg_of_mul_nonpos_left hdi hi_neg))
          (sub_nonneg.mp (nonneg_of_mul_nonpos_left hdj hj_neg))
    by_contra hij
    exact hgen.2.2 i j k hij (fun h => hk (h ▸ hj)) (fun h => hk (h ▸ hi)) (r u)
      ((hzero i _).mp hui) ((hzero j _).mp (huv ▸ hvj)) (hrOn u)

  have pairOnLine (i : Fin n) : ∃ p ∈ P, ∃ q ∈ Q, p ≠ q ∧ F i p = 0 ∧ F i q = 0 := by
    obtain ⟨p, hp, p', hp', hne, hpi, hp'i⟩ := hPe i
    obtain ⟨q, hq, _, _, _, hqi, _⟩ := hQe i
    by_cases h : p = q
    · exact ⟨p', hp', q, hq, fun he => hne (h.trans he.symm),
        (hzero i _).mpr hp'i, (hzero i _).mpr hqi⟩
    · exact ⟨p, hp, q, hq, h, (hzero i _).mpr hpi, (hzero i _).mpr hqi⟩

  -- Choose points on a common supporting line when one exists. Their values agree on that
  -- line, and at most one other common inequality can determine the order of the points.
  have existsOrderedPair : ∃ p ∈ P, ∃ q ∈ Q, p ≠ q ∧
      ((∀ i, s i = t i → F i p ≤ F i q) ∨ (∀ i, s i = t i → F i q ≤ F i p)) := by
    by_cases hex : ∃ i, s i = t i
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨p, hp, q, hq, hne, hpi, hqi⟩ := pairOnLine i
      refine ⟨p, hp, q, hq, hne, ?_⟩
      by_cases hex' : ∃ j, j ≠ i ∧ s j = t j
      · obtain ⟨j, hji, hj⟩ := hex'
        have hop : ¬ (0 < slope i ↔ 0 < slope j) := by
          intro h
          exact hji (sameSlopeSign i j hi hj h).symm
        have hall (l : Fin n) (hl : s l = t l) : l = i ∨ l = j := by
          by_cases hil : 0 < slope i ↔ 0 < slope l
          · exact Or.inl (sameSlopeSign i l hi hl hil).symm
          · exact Or.inr (sameSlopeSign j l hj hl (by tauto)).symm
        have hcmp {x y : Point} (hx : F i x = 0) (hy : F i y = 0) (h : F j x ≤ F j y) :
            ∀ l, s l = t l → F l x ≤ F l y := by
          intro l hl
          rcases hall l hl with rfl | rfl
          · rw [hx, hy]
          · exact h
        exact (le_total (F j p) (F j q)).imp (hcmp hpi hqi) (hcmp hqi hpi)
      · left
        intro j hj
        have hji : j = i := by
          by_contra hji
          exact hex' ⟨j, hji, hj⟩
        rw [hji, hpi, hqi]
    · obtain ⟨p, hp, q, hq, hne, _, _⟩ := pairOnLine k
      exact ⟨p, hp, q, hq, hne, Or.inl (fun i hi => (hex ⟨i, hi⟩).elim)⟩

  -- Away from the other point, the chosen ray respects all opposite-sign inequalities too.
  obtain ⟨p, hp, q, hq, hne, hd | hd⟩ := existsOrderedPair
  · apply no_bounded_halfplanes_ray hPb hPmem hp hne
    intro i
    by_cases hi : s i = t i
    · exact hd i hi
    · exact ((hPmem p).mp hp i).trans (hQ_ge hq hi)
  · apply no_bounded_halfplanes_ray hQb hQmem hq hne.symm
    intro i
    by_cases hi : s i = t i
    · simpa only [hsame hi q, hsame hi p] using hd i hi
    · rw [show lineValue a b c t i p = -F i p from hopposite hi p]
      exact ((hQmem q).mp hq i).trans (neg_nonneg.mpr ((hPmem p).mp hp i))

end OMA.Mo370004

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370004.main) := by
  rintro ⟨n, a, b, c, hgen, P, Q, hP, hQ, hne⟩
  exact hne (OMA.Mo370004.uniqueness hgen hP hQ)
