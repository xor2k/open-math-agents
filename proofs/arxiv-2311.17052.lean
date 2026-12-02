import OMAStatements.S_arxiv_2311_17052

open OMA.S_arxiv_2311_17052

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17052.main := by
  intro lam hlam
  let r := Real.sqrt lam
  let t := 1 / (1 + r)
  have hr : 0 < r := Real.sqrt_pos.2 hlam
  have hr2 : r ^ 2 = lam := Real.sq_sqrt hlam.le
  have hk : 0 < 1 + r := by positivity
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos zero_lt_one hk, (div_lt_iff₀ hk).2 (by linarith)⟩
  have hden (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < x * (1 - x) :=
    mul_pos hx.1 (sub_pos.2 hx.2)
  have hspeed (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      v lam x = lam / (1 - x) + 1 / x := by
    have hL : L (-x) = 1 / (1 - x) := calc
      L (-x) = ∫ y : ℝ in Set.Ioi 0, Real.exp ((x - 1) * y) := by
        unfold L
        congr 1
        funext y
        rw [← Real.exp_add]
        congr 1
        ring
      _ = -Real.exp ((x - 1) * 0) / (x - 1) :=
        integral_exp_mul_Ioi (sub_neg.2 hx.2) 0
      _ = 1 / (1 - x) := by
        rw [show x - 1 = -(1 - x) by ring, mul_zero, Real.exp_zero, neg_div_neg_eq]
    rw [v, hL]
    field_simp [hx.1.ne', (sub_pos.2 hx.2).ne']
    ring
  have hnum (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      v lam x * (x * (1 - x)) = 1 + (lam - 1) * x := by
    rw [hspeed x hx]
    field_simp [hx.1.ne', (sub_pos.2 hx.2).ne']
    ring
  have hgap (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      (v lam x - (1 + r) ^ 2) * (x * (1 - x)) = ((1 + r) * x - 1) ^ 2 := by
    rw [sub_mul, hnum x hx, ← hr2]
    ring
  have hmin (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      v lam x = (1 + r) ^ 2 ↔ x = t := by
    calc
      v lam x = (1 + r) ^ 2 ↔ (v lam x - (1 + r) ^ 2) * (x * (1 - x)) = 0 := by
        simp [mul_eq_zero, (hden x hx).ne', sub_eq_zero]
      _ ↔ x = t := by
        rw [hgap x hx, sq_eq_zero_iff, sub_eq_zero, show t = 1 / (1 + r) from rfl,
          eq_div_iff hk.ne', mul_comm (1 + r) x]
  have hvmin : v lam t = (1 + r) ^ 2 := (hmin t ht).2 rfl
  refine ⟨hspeed, ⟨⟨t, ht, hvmin⟩, ?_⟩, hmin, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact sub_nonneg.mp
      (nonneg_of_mul_nonneg_left ((hgap x hx).symm ▸ sq_nonneg _) (hden x hx))
  · intro w hw
    change (1 + r) ^ 2 ≤ w at hw
    have hwpos : 0 < w := (sq_pos_of_pos hk).trans_le hw
    have htwo : 0 < 2 * w := by positivity
    let b := 1 + w - lam
    let d := b ^ 2 - 4 * w
    let s := Real.sqrt d
    let q (x : ℝ) := w * x ^ 2 - b * x + 1
    have hquad (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
        q x = (v lam x - w) * (x * (1 - x)) := by
      rw [sub_mul, hnum x hx]
      dsimp [q, b]
      ring
    have hcomplete (x : ℝ) : (2 * w * x - b) ^ 2 = d + 4 * w * q x := by
      dsimp [d, q]
      ring
    have hqt : q t ≤ 0 := by
      rw [hquad t ht, hvmin]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hw) (hden t ht).le
    have hsquared : (2 * w * t - b) ^ 2 ≤ d := by
      rw [hcomplete]
      have hfour : 0 ≤ 4 * w := by positivity
      linarith only [mul_nonpos_of_nonneg_of_nonpos hfour hqt]
    have hd : 0 ≤ d := (sq_nonneg _).trans hsquared
    have hs : s ^ 2 = d := Real.sq_sqrt hd
    have hs0 : 0 ≤ s := Real.sqrt_nonneg d
    have hb : 0 < b := by
      dsimp [b]
      nlinarith only [hw, hr2, hr]
    have hsb : s < b := by
      apply (sq_lt_sq₀ hs0 hb.le).mp
      rw [hs]
      dsimp [d]
      linarith only [hwpos]
    have hbounds := abs_le_of_sq_le_sq' (hs.symm ▸ hsquared) hs0
    have hlower : (b - s) / (2 * w) ≤ t :=
      (div_le_iff₀ htwo).2 (by linarith only [hbounds.1])
    have hupper : t ≤ (b + s) / (2 * w) :=
      (le_div_iff₀ htwo).2 (by linarith only [hbounds.2])
    have hinv : zetaInv lam w ∈ Set.Ioc 0 t :=
      ⟨div_pos (sub_pos.2 hsb) htwo, hlower⟩
    have hdisc : discrim w (-b) 1 = s * s := by
      rw [← sq, hs]
      simp [discrim, d]
    have hroots (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
        v lam x = w ↔ x = (b + s) / (2 * w) ∨ x = (b - s) / (2 * w) := by
      have h := quadratic_eq_zero_iff hwpos.ne' hdisc x
      rw [← sq, neg_mul, ← sub_eq_add_neg, neg_neg] at h
      change q x = 0 ↔ _ at h
      rw [hquad x hx] at h
      simpa [mul_eq_zero, (hden x hx).ne', sub_eq_zero] using h
    refine ⟨hinv, ?_⟩
    intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_lt ht.2⟩
    rw [hroots x hx']
    change (x = (b + s) / (2 * w) ∨ x = (b - s) / (2 * w)) ↔ x = (b - s) / (2 * w)
    refine ⟨?_, Or.inr⟩
    rintro (hplus | hminus)
    · have hxt : x = t := le_antisymm hx.2 (hplus ▸ hupper)
      have hcrit : w = (1 + r) ^ 2 := by
        rw [← hvmin, ← hxt]
        exact ((hroots x hx').2 (Or.inl hplus)).symm
      have hd0 : d = 0 := by
        dsimp [d, b]
        rw [hcrit, ← hr2]
        ring
      have hs0' : s = 0 := by simp [s, hd0]
      simpa [hs0'] using hplus
    · exact hminus
