import OMAStatements.S_mo_309920

open OMA.S_mo_309920

theorem contraction (f g : ℝ → ℝ → ℝ) (k : ℝ) (hk0 : 0 ≤ k) (hk : k < 1)
    (h : ∀ m c m' c', |f m c - f m' c'| + |g m c - g m' c'| ≤ k * (|m - m'| + |c - c'|)) :
    ∃! p : ℝ × ℝ, f p.1 p.2 = p.1 ∧ g p.1 p.2 = p.2 := by
  let e := WithLp.homeomorphProd 1 ℝ ℝ
  let Φ : WithLp 1 (ℝ × ℝ) → WithLp 1 (ℝ × ℝ) := fun p =>
    WithLp.toLp 1 (f p.fst p.snd, g p.fst p.snd)
  have hΦ : ContractingWith ⟨k, hk0⟩ Φ := by
    refine ⟨by exact_mod_cast hk, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
    rw [WithLp.prod_dist_eq_of_L1, WithLp.prod_dist_eq_of_L1]
    simp only [Φ, WithLp.toLp_fst, WithLp.toLp_snd, Real.dist_eq]
    exact h _ _ _ _
  refine ⟨((ContractingWith.fixedPoint Φ hΦ).fst, (ContractingWith.fixedPoint Φ hΦ).snd), ?_, ?_⟩
  · have := hΦ.fixedPoint_isFixedPt
    exact ⟨congrArg WithLp.fst this, congrArg WithLp.snd this⟩
  · rintro ⟨m, c⟩ ⟨a, b⟩
    have : Function.IsFixedPt Φ (WithLp.toLp 1 (m, c)) := by
      change WithLp.toLp 1 (f m c, g m c) = WithLp.toLp 1 (m, c)
      simp only at a b
      rw [a, b]
    have := hΦ.fixedPoint_unique this
    rw [← this]
    rfl

section
variable (G : ℝ → ℝ → ℝ → ℝ) (hc : Continuous fun z : ℝ × ℝ × ℝ => G z.1 z.2.1 z.2.2)
  (hs : ∀ x m c, 2 < |x| → G x m c = 0)
  (h1 : ∀ x m c m' c', |G x m c - G x m' c'| ≤ 1/10 * (|m - m'| + |c - c'|))
  (h2 : ∀ x y m c m' c', |(G y m c - G y m' c') - (G x m c - G x m' c')|
      ≤ 1/10 * (|m - m'| + |c - c'|) * |y - x|)

include h1 in
theorem through (x y m : ℝ) : ∃! c, y = m * x + c + G x m c := by
  have key := contraction (fun _ _ => 0) (fun _ c => y - m * x - G x m c) (1/10) (by norm_num)
    (by norm_num) (fun a c a' c' => by
      have := h1 x m c m c'
      rw [sub_self m, abs_zero, zero_add] at this
      rw [sub_self, abs_zero, zero_add]
      rw [show y - m * x - G x m c - (y - m * x - G x m c') = -(G x m c - G x m c') by ring, abs_neg]
      nlinarith [abs_nonneg (a - a')])
  obtain ⟨p, ⟨a, b⟩, u⟩ := key
  refine ⟨p.2, ?_, fun c hcc => ?_⟩
  · have e : p.1 = 0 := a.symm
    change y - m * x - G x m p.2 = p.2 at b
    change y = m * x + p.2 + G x m p.2
    linarith
  · have := u (0, c) ⟨rfl, by simp only; linarith⟩
    exact congrArg Prod.snd this

include hs h1 h2 in
theorem two_points (x₁ y₁ x₂ y₂ : ℝ) (hx : x₁ ≠ x₂) :
    ∃! l : ℝ × ℝ, y₁ = l.1 * x₁ + l.2 + G x₁ l.1 l.2 ∧ y₂ = l.1 * x₂ + l.2 + G x₂ l.1 l.2 := by
  have main : ∀ x₁ y₁ x₂ y₂ : ℝ, x₁ ≠ x₂ → |x₁| ≤ 2 →
      ∃! l : ℝ × ℝ, y₁ = l.1 * x₁ + l.2 + G x₁ l.1 l.2 ∧ y₂ = l.1 * x₂ + l.2 + G x₂ l.1 l.2 := by
    intro x₁ y₁ x₂ y₂ hx hb
    have hd : x₂ - x₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
    let f : ℝ → ℝ → ℝ := fun m c => (y₂ - y₁ - (G x₂ m c - G x₁ m c)) / (x₂ - x₁)
    let g : ℝ → ℝ → ℝ := fun m c => y₁ - f m c * x₁ - G x₁ m c
    have hf : ∀ m c m' c', |f m c - f m' c'| ≤ 1/10 * (|m - m'| + |c - c'|) := by
      intro m c m' c'
      have e : f m c - f m' c'
          = -((G x₂ m c - G x₂ m' c') - (G x₁ m c - G x₁ m' c')) / (x₂ - x₁) := by
        simp only [f]; ring
      rw [e, abs_div, abs_neg, div_le_iff₀ (abs_pos.2 hd)]
      exact h2 x₁ x₂ m c m' c'
    have key := contraction f g (4/10) (by norm_num) (by norm_num) (fun m c m' c' => by
      have a := hf m c m' c'
      have b : |g m c - g m' c'| ≤ |f m c - f m' c'| * 2 + 1/10 * (|m - m'| + |c - c'|) := by
        have e : g m c - g m' c'
            = -((f m c - f m' c') * x₁) + -(G x₁ m c - G x₁ m' c') := by
          simp only [g]; ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_neg, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) (h1 _ _ _ _ _)
      nlinarith [abs_nonneg (m - m'), abs_nonneg (c - c')])
    have iff : ∀ p : ℝ × ℝ, (y₁ = p.1 * x₁ + p.2 + G x₁ p.1 p.2 ∧ y₂ = p.1 * x₂ + p.2 + G x₂ p.1 p.2)
        ↔ (f p.1 p.2 = p.1 ∧ g p.1 p.2 = p.2) := by
      intro p
      have F : f p.1 p.2 = p.1 ↔ y₂ - y₁ - (G x₂ p.1 p.2 - G x₁ p.1 p.2) = p.1 * (x₂ - x₁) := by
        simp only [f, div_eq_iff hd]
      constructor
      · rintro ⟨a, b⟩
        have fm : f p.1 p.2 = p.1 := F.2 (by linear_combination b - a)
        refine ⟨fm, ?_⟩
        simp only [g, fm]; linarith
      · rintro ⟨a, b⟩
        have b' : y₁ - p.1 * x₁ - G x₁ p.1 p.2 = p.2 := by
          simp only [g, a] at b; exact b
        have a' := F.1 a
        exact ⟨by linarith, by linear_combination a' + b'⟩
    obtain ⟨p, a, u⟩ := key
    exact ⟨p, (iff p).2 a, fun q hq => u q ((iff q).1 hq)⟩
  by_cases a : |x₁| ≤ 2
  · exact main x₁ y₁ x₂ y₂ hx a
  by_cases b : |x₂| ≤ 2
  · have := main x₂ y₂ x₁ y₁ hx.symm b
    simpa only [and_comm] using this
  have z1 : ∀ m c, G x₁ m c = 0 := fun m c => hs _ _ _ (not_le.1 a)
  have z2 : ∀ m c, G x₂ m c = 0 := fun m c => hs _ _ _ (not_le.1 b)
  have hd : x₂ - x₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  simp only [z1, z2, add_zero]
  refine ⟨((y₂ - y₁) / (x₂ - x₁), y₁ - (y₂ - y₁) / (x₂ - x₁) * x₁), ⟨by simp, ?_⟩, ?_⟩
  · simp only; field_simp; ring
  · rintro ⟨m, c⟩ ⟨p, q⟩
    simp only at p q
    have e : m = (y₂ - y₁) / (x₂ - x₁) := by
      rw [eq_div_iff hd]; linear_combination p - q
    refine Prod.ext e ?_
    simp only [← e]; linarith

include hc hs h1 h2 in
theorem two_curves (m c m' c' : ℝ) (hm : m ≠ m') :
    ∃! x, m * x + c + G x m c = m' * x + c' + G x m' c' := by
  set a := m - m' with ha
  set b := c - c' with hb
  have a0 : a ≠ 0 := sub_ne_zero.2 hm
  have apos : 0 < |a| := abs_pos.2 a0
  let H : ℝ → ℝ := fun x => a * x + b + (G x m c - G x m' c')
  have iff : ∀ x, m * x + c + G x m c = m' * x + c' + G x m' c' ↔ H x = 0 := by
    intro x
    have : H x = (m * x + c + G x m c) - (m' * x + c' + G x m' c') := by
      simp only [H, ha, hb]; ring
    rw [this, sub_eq_zero]
  simp only [iff]
  have far : ∀ x, 2 < |x| → H x = a * x + b := by
    intro x hx
    simp only [H, hs _ _ _ hx, sub_self, add_zero]
  by_cases big : 6 * |a| < |b|
  · have nz : ∀ x, |x| ≤ 2 → H x ≠ 0 := by
      intro x hx h0
      have g := h1 x m c m' c'
      rw [← ha, ← hb] at g
      have e : b = -(a * x) + -(G x m c - G x m' c') := by
        simp only [H] at h0; linarith
      have : |b| ≤ |a| * 2 + 1/10 * (|a| + |b|) := by
        conv_lhs => rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_neg, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) g
      linarith
    have r : 2 < |-b / a| := by
      rw [abs_div, abs_neg, lt_div_iff₀ apos]; linarith
    refine ⟨-b / a, ?_, fun x hx => ?_⟩
    · change H (-b / a) = 0
      rw [far _ r]; field_simp; ring
    · change H x = 0 at hx
      rcases le_or_gt |x| 2 with h | h
      · exact absurd hx (nz x h)
      · rw [far x h] at hx
        rw [eq_div_iff a0]; linarith
  · have small : |b| ≤ 6 * |a| := not_lt.1 big
    have inc : ∀ x y, x < y → 0 < (H y - H x) / a := by
      intro x y hxy
      have g := h2 x y m c m' c'
      rw [← ha, ← hb, abs_of_pos (sub_pos.2 hxy)] at g
      set D := (G y m c - G y m' c') - (G x m c - G x m' c') with hD
      have e : H y - H x = a * (y - x) + D := by simp only [H, hD]; ring
      have : |D / a| < y - x := by
        rw [abs_div, div_lt_iff₀ apos]
        refine lt_of_le_of_lt g ?_
        have : 1/10 * (|a| + |b|) < |a| := by linarith
        nlinarith [sub_pos.2 hxy]
      rw [e, add_div, mul_div_cancel_left₀ _ a0]
      have := (abs_lt.1 this).1
      linarith
    have cont : Continuous fun x => H x / a := by
      have k : ∀ m c : ℝ, Continuous fun x => G x m c := fun m c =>
        hc.comp (by fun_prop : Continuous fun x : ℝ => (x, m, c))
      exact (((continuous_const.mul continuous_id).add continuous_const).add
        ((k m c).sub (k m' c'))).div_const _
    have mono : StrictMono fun x => H x / a := by
      intro x y hxy
      have := inc x y hxy
      rw [sub_div] at this
      linarith
    set R : ℝ := 2 + |b / a| + 1 with hR
    have R2 : 2 < R := by have := abs_nonneg (b / a); linarith
    have val : ∀ x, 2 < |x| → H x / a = x + b / a := by
      intro x hx
      rw [far x hx, add_div, mul_div_cancel_left₀ _ a0]
    have hi : 0 ≤ H R / a := by
      rw [val R (by rwa [abs_of_pos (by linarith)])]
      have := neg_abs_le (b / a)
      linarith
    have lo : H (-R) / a ≤ 0 := by
      rw [val (-R) (by rw [abs_neg, abs_of_pos (by linarith)]; exact R2)]
      have := le_abs_self (b / a)
      linarith
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : -R ≤ R) cont.continuousOn ⟨lo, hi⟩
    simp only at hx
    refine ⟨x, ?_, fun y hy => ?_⟩
    · exact (div_eq_zero_iff.1 hx).resolve_right a0
    · apply mono.injective
      simp only [hx]
      change H y = 0 at hy
      rw [hy, zero_div]

include hc hs h1 h2 in
theorem plane : IsPlane (fun x m c => m * x + c + G x m c) := by
  have PP : ∀ P Q : (ℝ × ℝ) ⊕ Option ℝ, P ≠ Q → ∃! l, Inc (fun x m c => m * x + c + G x m c) P l
      ∧ Inc (fun x m c => m * x + c + G x m c) Q l := by
    have aff : ∀ (p : ℝ × ℝ) (s : Option ℝ), ∃! l, Inc (fun x m c => m * x + c + G x m c) (.inl p) l
        ∧ Inc (fun x m c => m * x + c + G x m c) (.inr s) l := by
      intro p s
      cases s with
      | none =>
        refine ⟨.inr (some p.1), by simp [Inc], ?_⟩
        rintro (l | (_ | a)) ⟨u, v⟩
        · simp [Inc] at v
        · simp [Inc] at u
        · simp [Inc] at u; rw [u]
      | some s =>
        obtain ⟨c, hc1, hu⟩ := through G h1 p.1 p.2 s
        refine ⟨.inl (s, c), ⟨hc1, rfl⟩, ?_⟩
        rintro (l | (_ | a)) ⟨u, v⟩
        · obtain ⟨m, d⟩ := l
          simp only [Inc] at u v
          subst v
          rw [hu d u]
        · simp [Inc] at u
        · simp [Inc] at v
    rintro (p | s) (q | t) ne
    · by_cases hx : p.1 = q.1
      · have hy : p.2 ≠ q.2 := fun h => ne (by rw [Prod.ext hx h])
        refine ⟨.inr (some p.1), ⟨rfl, hx.symm⟩, ?_⟩
        rintro (l | (_ | a)) ⟨u, v⟩
        · simp only [Inc] at u v
          rw [← hx] at v
          exact absurd (u.trans v.symm) hy
        · simp [Inc] at u
        · simp [Inc] at u; rw [u]
      · obtain ⟨l, hl, hu⟩ := two_points G hs h1 h2 p.1 p.2 q.1 q.2 hx
        refine ⟨.inl l, hl, ?_⟩
        rintro (l' | (_ | a)) ⟨u, v⟩
        · rw [hu l' ⟨u, v⟩]
        · simp [Inc] at u
        · simp only [Inc] at u v
          exact absurd (u.trans v.symm) hx
    · exact aff p t
    · have := aff q s
      simpa only [and_comm] using this
    · refine ⟨.inr none, ?_, ?_⟩
      · cases s <;> cases t <;> simp [Inc]
      rintro (l | (_ | a)) ⟨u, v⟩
      · cases s <;> cases t <;> simp [Inc] at u v
        exact absurd (by rw [u, v]) ne
      · rfl
      · cases s <;> cases t <;> simp [Inc] at u v ne
  refine ⟨PP, ?_⟩
  have vert : ∀ (l : ℝ × ℝ) (s : Option ℝ), ∃! P, Inc (fun x m c => m * x + c + G x m c) P (.inl l)
      ∧ Inc (fun x m c => m * x + c + G x m c) P (.inr s) := by
    intro l s
    cases s with
    | none =>
      refine ⟨.inr (some l.1), by simp [Inc], ?_⟩
      rintro (p | (_ | t)) ⟨u, v⟩
      · simp [Inc] at v
      · simp [Inc] at u
      · simp [Inc] at u; rw [u]
    | some a =>
      refine ⟨.inl (a, l.1 * a + l.2 + G a l.1 l.2), by simp [Inc], ?_⟩
      rintro (p | (_ | t)) ⟨u, v⟩
      · simp only [Inc] at u v
        rw [show p = (a, l.1 * a + l.2 + G a l.1 l.2) from Prod.ext v (u.trans (by rw [v]))]
      · simp [Inc] at u
      · simp [Inc] at v
  rintro (⟨m, c⟩ | s) (⟨m', c'⟩ | t) ne
  · by_cases hm : m = m'
    · subst hm
      have hcc : c ≠ c' := fun h => ne (by rw [h])
      refine ⟨.inr (some m), by simp [Inc], ?_⟩
      rintro (p | (_ | t)) ⟨u, v⟩
      · simp only [Inc] at u v
        obtain ⟨d, -, hu⟩ := through G h1 p.1 p.2 m
        exact absurd ((hu c u).trans (hu c' v).symm) hcc
      · simp [Inc] at u
      · simp [Inc] at u; rw [u]
    · obtain ⟨x, hx, hu⟩ := two_curves G hc hs h1 h2 m c m' c' hm
      refine ⟨.inl (x, m * x + c + G x m c), ⟨rfl, hx⟩, ?_⟩
      rintro (p | (_ | t)) ⟨u, v⟩
      · simp only [Inc] at u v
        have e := hu p.1 (u.symm.trans v)
        rw [← e, ← u]
      · simp [Inc] at u
      · simp only [Inc] at u v
        exact absurd (u.symm.trans v) hm
  · exact vert (m, c) t
  · have := vert (m', c') s
    simpa only [and_comm] using this
  · cases s with
    | none =>
      cases t with
      | none => exact absurd rfl ne
      | some a =>
        refine ⟨.inr none, by simp [Inc], ?_⟩
        rintro (p | (_ | t)) ⟨u, v⟩
        · simp [Inc] at u
        · rfl
        · simp [Inc] at v
    | some a =>
      cases t with
      | none =>
        refine ⟨.inr none, by simp [Inc], ?_⟩
        rintro (p | (_ | t)) ⟨u, v⟩
        · simp [Inc] at v
        · rfl
        · simp [Inc] at u
      | some b =>
        have hab : a ≠ b := fun h => ne (by rw [h])
        refine ⟨.inr none, by simp [Inc], ?_⟩
        rintro (p | (_ | t)) ⟨u, v⟩
        · simp only [Inc] at u v
          exact absurd (u.symm.trans v) hab
        · rfl
        · simp [Inc] at u
end

theorem bounds (H : ℝ × ℝ × ℝ × ℝ → ℝ) (Hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H)
    (Hc : HasCompactSupport H) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (∀ x m c m' c', |ε * H (ε, x, m, c) - ε * H (ε, x, m', c')| ≤ 1/10 * (|m - m'| + |c - c'|)) ∧
      (∀ x y m c m' c', |(ε * H (ε, y, m, c) - ε * H (ε, y, m', c'))
        - (ε * H (ε, x, m, c) - ε * H (ε, x, m', c'))| ≤ 1/10 * (|m - m'| + |c - c'|) * |y - x|) := by
  have Hs1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ H) := Hs.fderiv_right (by simp)
  have d1 : Differentiable ℝ H := Hs.differentiable (by simp)
  have d2 : Differentiable ℝ (fderiv ℝ H) := Hs1.differentiable (by simp)
  obtain ⟨C1, hC1⟩ := Hs.lipschitzWith_of_hasCompactSupport Hc (by simp)
  obtain ⟨C2, hC2⟩ := Hs1.lipschitzWith_of_hasCompactSupport (Hc.fderiv ℝ) (by simp)
  set B1 : ℝ := (C1 : ℝ)
  set B2 : ℝ := (C2 : ℝ)
  have B10 : 0 ≤ B1 := C1.2
  have B20 : 0 ≤ B2 := C2.2
  set ε : ℝ := 1 / (10 * (B1 + B2 + 1)) with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]; linarith
  have εB : ε * B1 ≤ 1/10 ∧ ε * B2 ≤ 1/10 := by
    have : ε * (B1 + B2 + 1) = 1/10 := by rw [hε]; field_simp
    constructor <;> nlinarith
  have nrm : ∀ x m c m' c' : ℝ, ‖((ε, x, m, c) : ℝ × ℝ × ℝ × ℝ) - (ε, x, m', c')‖
      ≤ |m - m'| + |c - c'| := by
    intro x m c m' c'
    simp only [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, Real.norm_eq_abs]
    have a := abs_nonneg (m - m')
    have b := abs_nonneg (c - c')
    refine max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
  have lip1 : ∀ p q, ‖H p - H q‖ ≤ B1 * ‖p - q‖ := fun p q => hC1.norm_sub_le p q
  have lip2 : ∀ p q, ‖fderiv ℝ H p - fderiv ℝ H q‖ ≤ B2 * ‖p - q‖ := fun p q => hC2.norm_sub_le p q
  have h1 : ∀ x m c m' c', |ε * H (ε, x, m, c) - ε * H (ε, x, m', c')| ≤ 1/10 * (|m - m'| + |c - c'|) := by
    intro x m c m' c'
    have a := (lip1 (ε, x, m, c) (ε, x, m', c')).trans
      (mul_le_mul_of_nonneg_left (nrm x m c m' c') B10)
    rw [Real.norm_eq_abs] at a
    simp only [← mul_sub, abs_mul, abs_of_pos ε0]
    refine (mul_le_mul_of_nonneg_left a ε0.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right εB.1 (by positivity)
  have path : ∀ x m c : ℝ, HasDerivAt (fun t : ℝ => H (ε, t, m, c))
      (fderiv ℝ H (ε, x, m, c) (0, 1, 0, 0)) x := by
    intro x m c
    have : HasDerivAt (fun t : ℝ => ((ε, t, m, c) : ℝ × ℝ × ℝ × ℝ)) (0, 1, 0, 0) x :=
      (hasDerivAt_const x ε).prodMk ((hasDerivAt_id x).prodMk
        ((hasDerivAt_const x m).prodMk (hasDerivAt_const x c)))
    exact (d1 (ε, x, m, c)).hasFDerivAt.comp_hasDerivAt x this
  have h2 : ∀ x y m c m' c', |(ε * H (ε, y, m, c) - ε * H (ε, y, m', c')) - (ε * H (ε, x, m, c) - ε * H (ε, x, m', c'))|
      ≤ 1/10 * (|m - m'| + |c - c'|) * |y - x| := by
    intro x y m c m' c'
    have der : ∀ t : ℝ, HasDerivAt (fun t => ε * H (ε, t, m, c) - ε * H (ε, t, m', c'))
        (ε * fderiv ℝ H (ε, t, m, c) (0, 1, 0, 0) - ε * fderiv ℝ H (ε, t, m', c') (0, 1, 0, 0)) t :=
      fun t => ((path t m c).const_mul ε).sub ((path t m' c').const_mul ε)
    have bnd : ∀ t : ℝ, ‖ε * fderiv ℝ H (ε, t, m, c) (0, 1, 0, 0)
        - ε * fderiv ℝ H (ε, t, m', c') (0, 1, 0, 0)‖ ≤ 1/10 * (|m - m'| + |c - c'|) := by
      intro t
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg ε0.le]
      have a : ‖fderiv ℝ H (ε, t, m, c) (0, 1, 0, 0) - fderiv ℝ H (ε, t, m', c') (0, 1, 0, 0)‖
          ≤ B2 * (|m - m'| + |c - c'|) := by
        have e : ‖((0, 1, 0, 0) : ℝ × ℝ × ℝ × ℝ)‖ = 1 := by
          simp [Prod.norm_mk]
        have := (fderiv ℝ H (ε, t, m, c) - fderiv ℝ H (ε, t, m', c')).le_opNorm (0, 1, 0, 0)
        rw [e, mul_one, ContinuousLinearMap.sub_apply] at this
        exact this.trans ((lip2 _ _).trans (mul_le_mul_of_nonneg_left (nrm t m c m' c') B20))
      refine (mul_le_mul_of_nonneg_left a ε0.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right εB.2 (by positivity)
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (der t).hasDerivWithinAt) (fun t _ => bnd t) (Set.mem_univ x) (Set.mem_univ y)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs] at this
  exact ⟨ε, ε0, ε1, h1, h2⟩

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_309920.main := by
  intro ψ hψ
  let χ : ContDiffBump (0:ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let H : ℝ × ℝ × ℝ × ℝ → ℝ := fun q =>
    χ q.1 * χ q.2.1 * χ q.2.2.1 * χ q.2.2.2 *
      (q.2.1 ^ 2 * ψ (q.1 * q.2.1) q.2.2.1 (q.1 * q.2.2.2))
  have χs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ : ℝ → ℝ) := χ.contDiff
  have Hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H := by
    have p1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × ℝ × ℝ × ℝ => q.1 := contDiff_fst
    have p2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × ℝ × ℝ × ℝ => q.2.1 :=
      contDiff_fst.comp contDiff_snd
    have p3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.1 :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have p4 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.2 :=
      contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
    have inner := hψ.comp ((p1.mul p2).prodMk (p3.prodMk (p1.mul p4)))
    exact ((((χs.comp p1).mul (χs.comp p2)).mul (χs.comp p3)).mul (χs.comp p4)).mul
      ((p2.pow 2).mul inner)
  have out : ∀ t : ℝ, 2 ≤ |t| → χ t = 0 := fun t ht =>
    χ.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])
  have inn : ∀ t : ℝ, |t| ≤ 1 → χ t = 1 := fun t ht =>
    χ.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero])
  have supp : ∀ t : ℝ, χ t ≠ 0 → t ∈ Set.Icc (-2:ℝ) 2 := by
    intro t ht
    have : |t| < 2 := not_le.1 fun h => ht (out t h)
    exact ⟨(abs_lt.1 this).1.le, (abs_lt.1 this).2.le⟩
  have Hc : HasCompactSupport H := by
    refine HasCompactSupport.intro (isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_Icc.prod isCompact_Icc)) : IsCompact (Set.Icc (-2:ℝ) 2 ×ˢ
      (Set.Icc (-2:ℝ) 2 ×ˢ (Set.Icc (-2:ℝ) 2 ×ˢ Set.Icc (-2:ℝ) 2)))) ?_
    intro q hq
    by_contra h
    apply hq
    simp only [H, mul_ne_zero_iff] at h
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, -⟩ := h
    exact ⟨supp _ a, supp _ b, supp _ c, supp _ d⟩
  obtain ⟨ε, ε0, ε1, h1, h2⟩ := bounds H Hs Hc
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → ℝ → ℝ, G = fun x m c => ε * H (ε, x, m, c) := ⟨_, rfl⟩
  replace h1 : ∀ x m c m' c', |G x m c - G x m' c'| ≤ 1/10 * (|m - m'| + |c - c'|) := by
    subst hG; exact h1
  replace h2 : ∀ x y m c m' c', |(G y m c - G y m' c') - (G x m c - G x m' c')|
      ≤ 1/10 * (|m - m'| + |c - c'|) * |y - x| := by
    subst hG; exact h2
  have hs : ∀ x m c : ℝ, 2 < |x| → G x m c = 0 := by
    intro x m c hx
    simp only [hG, H, out x hx.le, mul_zero, zero_mul]
  have Gs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℝ × ℝ × ℝ => G z.1 z.2.1 z.2.2) := by
    subst hG
    exact contDiff_const.mul (Hs.comp (contDiff_const.prodMk contDiff_id))
  refine ⟨ε, ε0, G, Gs, ?_, plane G Gs.continuous hs h1 h2, ?_⟩
  · refine HasCompactSupport.intro (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
      IsCompact (Set.Icc (-2:ℝ) 2 ×ˢ (Set.Icc (-2:ℝ) 2 ×ˢ Set.Icc (-2:ℝ) 2))) ?_
    intro z hz
    by_contra h
    apply hz
    simp only [hG, H, mul_ne_zero_iff] at h
    obtain ⟨-, ⟨⟨⟨-, b⟩, c⟩, d⟩, -⟩ := h
    exact ⟨supp _ b, supp _ c, supp _ d⟩
  · intro x m c hx hm hcb
    have a : |x / ε| ≤ 1 := by rwa [abs_div, abs_of_pos ε0, div_le_one ε0]
    have b : |c / ε| ≤ 1 := by rwa [abs_div, abs_of_pos ε0, div_le_one ε0]
    have e0 : χ ε = 1 := inn ε (by rwa [abs_of_pos ε0])
    simp only [hG, H, e0, inn _ a, inn _ hm, inn _ b, mul_div_cancel₀ _ ε0.ne', one_mul]
    field_simp
    try ring
