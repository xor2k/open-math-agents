import OMAReductions.R_oeis_a058914_R1_H2_R1
import Mathlib

/-!
# Confining the lower irrational fixed point

Write `L x = x/(x+1)` and `R x = 1/(2-x) = 1 - L (1-x)`. The two functional equations give
`f (L x) = f x / 2` and `f (R x) = (1 + f x)/2` on `[0,1]`. A continuous solution takes values
in `[0,1]` (look at a minimum point and reflect), so on each Stern–Brocot interval, the image of
`[0,1]` under a word in `L` and `R`, the values of `f` lie in an explicit dyadic interval.
Finitely many such intervals show `f x < x` on `[1/4, 5/12)`. Near `0` an induction along
`L` gives `f t < 2t/(2+t)` on `(0,1/3]`, and writing `x = 1/(2+t)` the same bound gives
`f x > x` on `(3/7, 1/2)`.
-/

namespace A058914H1

open Set

def Bd (f : ℝ → ℝ) (a b c d : ℝ) : Prop := ∀ x ∈ Icc a b, c ≤ f x ∧ f x ≤ d

theorem bL (f : ℝ → ℝ) (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2)
    (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x)
    {a b c d a' b' c' d' : ℝ} (H : Bd f a b c d) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (e1 : a' = a/(a+1)) (e2 : b' = b/(b+1)) (e3 : c' = c/2) (e4 : d' = d/2) :
    Bd f a' b' c' d' := by
  intro x ⟨hx1, hx2⟩
  subst e1 e2 e3 e4
  have ha1 : 0 < a + 1 := by linarith
  have hb1 : 0 < b + 1 := by linarith
  have hxa : a ≤ x * (a+1) := (div_le_iff₀ ha1).mp hx1
  have hxb : x * (b+1) ≤ b := (le_div_iff₀ hb1).mp hx2
  have hx0 : 0 ≤ x := by nlinarith
  have hx12 : x < 1 := by nlinarith
  have h1x : 0 < 1 - x := by linarith
  set t := x/(1-x) with ht
  have hta : a ≤ t := by rw [ht, le_div_iff₀ h1x]; nlinarith
  have htb : t ≤ b := by rw [ht, div_le_iff₀ h1x]; nlinarith
  have hxt : t/(t+1) = x := by rw [ht]; field_simp; ring
  have := left t ⟨by linarith, by linarith⟩
  rw [hxt] at this
  obtain ⟨h1, h2⟩ := H t ⟨hta, htb⟩
  rw [this]; constructor <;> linarith

theorem bF (f : ℝ → ℝ)
    (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x)
    {a b c d : ℝ} (H : Bd f a b c d) (ha : 0 ≤ a) (hb : b ≤ 1) :
    Bd f (1-b) (1-a) (1-d) (1-c) := by
  intro x ⟨hx1, hx2⟩
  have := refl (1-x) ⟨by linarith, by linarith⟩
  rw [sub_sub_cancel] at this
  obtain ⟨h1, h2⟩ := H (1-x) ⟨by linarith, by linarith⟩
  rw [this]; constructor <;> linarith

theorem bR (f : ℝ → ℝ) (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2)
    (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x)
    {a b c d a' b' c' d' : ℝ} (H : Bd f a b c d) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (e1 : a' = 1/(2-a)) (e2 : b' = 1/(2-b)) (e3 : c' = (1+c)/2) (e4 : d' = (1+d)/2) :
    Bd f a' b' c' d' := by
  subst e1 e2 e3 e4
  have H1 := bF f refl H ha hb
  have H2 := bL f left refl H1 (by linarith) (by linarith) (by linarith) rfl rfl rfl rfl
  have H3 := bF f refl H2 (div_nonneg (by linarith) (by linarith))
    ((div_le_one (by linarith)).mpr (by linarith))
  have na : 2 - a ≠ 0 := by intro h; linarith
  have nb : 2 - b ≠ 0 := by intro h; linarith
  have q1 : 1 - (1-a)/(1-a+1) = 1/(2-a) := by
    rw [show 1-a+1 = 2-a by ring]; field_simp; ring
  have q2 : 1 - (1-b)/(1-b+1) = 1/(2-b) := by
    rw [show 1-b+1 = 2-b by ring]; field_simp; ring
  intro x hx
  rw [← q1, ← q2] at hx
  obtain ⟨h1, h2⟩ := H3 x hx
  constructor <;> linarith

/-- Values of a continuous solution lie in `[0,1]`. -/
theorem base (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2)
    (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x) : Bd f 0 1 0 1 := by
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hf
  have hmin' : ∀ y ∈ Icc (0:ℝ) 1, f m ≤ f y := fun y hy => hmin hy
  have key : 0 ≤ f m := by
    rcases le_or_gt m (1/2) with h | h
    · have h1 : 0 < 1 - m := by linarith
      set t := m/(1-m) with ht
      have ht0 : 0 ≤ t := div_nonneg hm.1 h1.le
      have ht1 : t ≤ 1 := by rw [ht, div_le_one h1]; linarith
      have e := left t ⟨ht0, ht1⟩
      have hxt : t/(t+1) = m := by rw [ht]; field_simp; ring
      rw [hxt] at e
      have := hmin' t ⟨ht0, ht1⟩
      linarith
    · set u := 1 - m with hu
      have hu0 : 0 ≤ u := by linarith [hm.2]
      have h1 : 0 < 1 - u := by linarith
      set t := u/(1-u) with ht
      have ht0 : 0 ≤ t := div_nonneg hu0 h1.le
      have ht1 : t ≤ 1 := by rw [ht, div_le_one h1]; linarith
      have e := left t ⟨ht0, ht1⟩
      have hxt : t/(t+1) = u := by rw [ht]; field_simp; ring
      rw [hxt] at e
      have r1 := refl m hm
      have r2 := refl t ⟨ht0, ht1⟩
      have := hmin' (1-t) ⟨by linarith, by linarith⟩
      linarith
  intro x hx
  have r := refl x hx
  have h1 := hmin' x hx
  have h2 := hmin' (1-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  constructor <;> linarith

theorem iv0 (f : ℝ → ℝ) (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2) (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x) (base : Bd f 0 1 0 1) : Bd f (1/4 : ℝ) (2/7 : ℝ) (1/8 : ℝ) (3/16 : ℝ) := by
  have h0 := base
  have h1 : Bd f (0 : ℝ) (1/2 : ℝ) (0 : ℝ) (1/2 : ℝ) := bL f left refl h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bd f (1/2 : ℝ) (2/3 : ℝ) (1/2 : ℝ) (3/4 : ℝ) := bR f left refl h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bd f (1/3 : ℝ) (2/5 : ℝ) (1/4 : ℝ) (3/8 : ℝ) := bL f left refl h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bd f (1/4 : ℝ) (2/7 : ℝ) (1/8 : ℝ) (3/16 : ℝ) := bL f left refl h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h4

theorem iv1 (f : ℝ → ℝ) (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2) (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x) (base : Bd f 0 1 0 1) : Bd f (2/7 : ℝ) (3/10 : ℝ) (3/16 : ℝ) (7/32 : ℝ) := by
  have h0 := base
  have h1 : Bd f (0 : ℝ) (1/2 : ℝ) (0 : ℝ) (1/2 : ℝ) := bL f left refl h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bd f (1/2 : ℝ) (2/3 : ℝ) (1/2 : ℝ) (3/4 : ℝ) := bR f left refl h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bd f (2/3 : ℝ) (3/4 : ℝ) (3/4 : ℝ) (7/8 : ℝ) := bR f left refl h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bd f (2/5 : ℝ) (3/7 : ℝ) (3/8 : ℝ) (7/16 : ℝ) := bL f left refl h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Bd f (2/7 : ℝ) (3/10 : ℝ) (3/16 : ℝ) (7/32 : ℝ) := bL f left refl h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h5

theorem iv2 (f : ℝ → ℝ) (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2) (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x) (base : Bd f 0 1 0 1) : Bd f (3/10 : ℝ) (1/3 : ℝ) (7/32 : ℝ) (1/4 : ℝ) := by
  have h0 := base
  have h1 : Bd f (1/2 : ℝ) (1 : ℝ) (1/2 : ℝ) (1 : ℝ) := bR f left refl h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bd f (2/3 : ℝ) (1 : ℝ) (3/4 : ℝ) (1 : ℝ) := bR f left refl h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bd f (3/4 : ℝ) (1 : ℝ) (7/8 : ℝ) (1 : ℝ) := bR f left refl h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bd f (3/7 : ℝ) (1/2 : ℝ) (7/16 : ℝ) (1/2 : ℝ) := bL f left refl h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Bd f (3/10 : ℝ) (1/3 : ℝ) (7/32 : ℝ) (1/4 : ℝ) := bL f left refl h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h5

theorem iv3 (f : ℝ → ℝ) (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2) (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x) (base : Bd f 0 1 0 1) : Bd f (1/3 : ℝ) (3/8 : ℝ) (1/4 : ℝ) (5/16 : ℝ) := by
  have h0 := base
  have h1 : Bd f (0 : ℝ) (1/2 : ℝ) (0 : ℝ) (1/2 : ℝ) := bL f left refl h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bd f (0 : ℝ) (1/3 : ℝ) (0 : ℝ) (1/4 : ℝ) := bL f left refl h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bd f (1/2 : ℝ) (3/5 : ℝ) (1/2 : ℝ) (5/8 : ℝ) := bR f left refl h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bd f (1/3 : ℝ) (3/8 : ℝ) (1/4 : ℝ) (5/16 : ℝ) := bL f left refl h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h4

theorem iv4 (f : ℝ → ℝ) (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2) (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x) (base : Bd f 0 1 0 1) : Bd f (3/8 : ℝ) (5/13 : ℝ) (5/16 : ℝ) (11/32 : ℝ) := by
  have h0 := base
  have h1 : Bd f (0 : ℝ) (1/2 : ℝ) (0 : ℝ) (1/2 : ℝ) := bL f left refl h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bd f (1/2 : ℝ) (2/3 : ℝ) (1/2 : ℝ) (3/4 : ℝ) := bR f left refl h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bd f (1/3 : ℝ) (2/5 : ℝ) (1/4 : ℝ) (3/8 : ℝ) := bL f left refl h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bd f (3/5 : ℝ) (5/8 : ℝ) (5/8 : ℝ) (11/16 : ℝ) := bR f left refl h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Bd f (3/8 : ℝ) (5/13 : ℝ) (5/16 : ℝ) (11/32 : ℝ) := bL f left refl h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h5

theorem iv5 (f : ℝ → ℝ) (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2) (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x) (base : Bd f 0 1 0 1) : Bd f (5/13 : ℝ) (2/5 : ℝ) (11/32 : ℝ) (3/8 : ℝ) := by
  have h0 := base
  have h1 : Bd f (1/2 : ℝ) (1 : ℝ) (1/2 : ℝ) (1 : ℝ) := bR f left refl h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bd f (2/3 : ℝ) (1 : ℝ) (3/4 : ℝ) (1 : ℝ) := bR f left refl h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bd f (2/5 : ℝ) (1/2 : ℝ) (3/8 : ℝ) (1/2 : ℝ) := bL f left refl h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bd f (5/8 : ℝ) (2/3 : ℝ) (11/16 : ℝ) (3/4 : ℝ) := bR f left refl h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Bd f (5/13 : ℝ) (2/5 : ℝ) (11/32 : ℝ) (3/8 : ℝ) := bL f left refl h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h5

theorem iv6 (f : ℝ → ℝ) (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2) (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x) (base : Bd f 0 1 0 1) : Bd f (2/5 : ℝ) (7/17 : ℝ) (3/8 : ℝ) (25/64 : ℝ) := by
  have h0 := base
  have h1 : Bd f (0 : ℝ) (1/2 : ℝ) (0 : ℝ) (1/2 : ℝ) := bL f left refl h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bd f (0 : ℝ) (1/3 : ℝ) (0 : ℝ) (1/4 : ℝ) := bL f left refl h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bd f (0 : ℝ) (1/4 : ℝ) (0 : ℝ) (1/8 : ℝ) := bL f left refl h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bd f (1/2 : ℝ) (4/7 : ℝ) (1/2 : ℝ) (9/16 : ℝ) := bR f left refl h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Bd f (2/3 : ℝ) (7/10 : ℝ) (3/4 : ℝ) (25/32 : ℝ) := bR f left refl h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Bd f (2/5 : ℝ) (7/17 : ℝ) (3/8 : ℝ) (25/64 : ℝ) := bL f left refl h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h6

theorem iv7 (f : ℝ → ℝ) (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2) (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x) (base : Bd f 0 1 0 1) : Bd f (7/17 : ℝ) (5/12 : ℝ) (25/64 : ℝ) (13/32 : ℝ) := by
  have h0 := base
  have h1 : Bd f (1/2 : ℝ) (1 : ℝ) (1/2 : ℝ) (1 : ℝ) := bR f left refl h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bd f (1/3 : ℝ) (1/2 : ℝ) (1/4 : ℝ) (1/2 : ℝ) := bL f left refl h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bd f (1/4 : ℝ) (1/3 : ℝ) (1/8 : ℝ) (1/4 : ℝ) := bL f left refl h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bd f (4/7 : ℝ) (3/5 : ℝ) (9/16 : ℝ) (5/8 : ℝ) := bR f left refl h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Bd f (7/10 : ℝ) (5/7 : ℝ) (25/32 : ℝ) (13/16 : ℝ) := bR f left refl h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Bd f (7/17 : ℝ) (5/12 : ℝ) (25/64 : ℝ) (13/32 : ℝ) := bL f left refl h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h6

theorem tbound (f : ℝ → ℝ) (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2)
    (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x) (base : Bd f 0 1 0 1) :
    ∀ t : ℝ, 0 < t → t ≤ 1/3 → f t < 2*t/(2+t) := by
  have T0 : ∀ t ∈ Icc (1/4 : ℝ) (1/3), f t < 2*t/(2+t) := by
    intro t ⟨h1, h2⟩
    have hp : 0 < 2 + t := by linarith
    rw [lt_div_iff₀ hp]
    rcases le_or_gt t (2/7) with h3 | h3
    · have := (iv0 f left refl base t ⟨h1, h3⟩).2; nlinarith
    rcases le_or_gt t (3/10) with h4 | h4
    · have := (iv1 f left refl base t ⟨h3.le, h4⟩).2; nlinarith
    · have := (iv2 f left refl base t ⟨h4.le, h2⟩).2; nlinarith
  have TN : ∀ n : ℕ, ∀ t ∈ Icc (1/((n:ℝ)+4)) (1/3), f t < 2*t/(2+t) := by
    intro n
    induction n with
    | zero => intro t ht; exact T0 t (by simpa using ht)
    | succ n ih =>
      intro t ⟨h1, h2⟩
      rcases le_or_gt (1/4) t with h3 | h3
      · exact T0 t ⟨h3, h2⟩
      have hn : (0:ℝ) < (n:ℝ) + 4 := by positivity
      have hn5 : (0:ℝ) < ((n+1:ℕ):ℝ) + 4 := by positivity
      have ht0 : 0 < t := lt_of_lt_of_le (by positivity) h1
      have h1' : 1 ≤ ((n:ℝ)+5) * t := by
        have := (div_le_iff₀ hn5).mp h1; push_cast at this; linarith
      have h1t : 0 < 1 - t := by linarith
      set s := t/(1-t) with hs
      have hst : s * (1 - t) = t := by rw [hs]; field_simp
      have hs0 : 0 < s := div_pos ht0 h1t
      have hsa : 1/((n:ℝ)+4) ≤ s := by
        rw [div_le_iff₀ hn]; nlinarith
      have hsb : s ≤ 1/3 := by rw [hs, div_le_iff₀ h1t]; linarith
      have e := left s ⟨hs0.le, by linarith⟩
      have hxt : s/(s+1) = t := by rw [hs]; field_simp; ring
      rw [hxt] at e
      have hI := ih s ⟨hsa, hsb⟩
      rw [e]
      have hp : 0 < 2 + t := by linarith
      have hp2 : 0 < 2 + s := by linarith
      rw [lt_div_iff₀ hp]
      rw [lt_div_iff₀ hp2] at hI
      nlinarith
  intro t ht0 ht1
  obtain ⟨n, hn⟩ := exists_nat_gt (1/t)
  apply TN n t ⟨?_, ht1⟩
  have hn4 : (0:ℝ) < (n:ℝ) + 4 := by positivity
  rw [div_le_iff₀ hn4]
  have := (div_lt_iff₀ ht0).mp hn
  nlinarith

theorem main (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2)
    (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x)
    (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (1/2)) (hfx : f x = x) : x ∈ Icc (5/12 : ℝ) (3/7) := by
  have base := A058914H1.base f hf left refl
  have T := tbound f left refl base
  obtain ⟨hx0, hx1⟩ := hx
  constructor
  · by_contra hlt
    push Not at hlt
    rcases le_or_gt x (1/3) with h | h
    · have h1 := T x hx0 h
      have : 2*x/(2+x) < x := by rw [div_lt_iff₀ (by linarith)]; nlinarith
      linarith
    rcases le_or_gt x (3/8) with h2 | h2
    · have := (iv3 f left refl base x ⟨h.le, h2⟩).2; linarith
    rcases le_or_gt x (5/13) with h3 | h3
    · have := (iv4 f left refl base x ⟨h2.le, h3⟩).2; linarith
    rcases le_or_gt x (2/5) with h4 | h4
    · have := (iv5 f left refl base x ⟨h3.le, h4⟩).2; linarith
    rcases le_or_gt x (7/17) with h5 | h5
    · have := (iv6 f left refl base x ⟨h4.le, h5⟩).2; linarith
    · have := (iv7 f left refl base x ⟨h5.le, hlt.le⟩).2; linarith
  · by_contra hgt
    push Not at hgt
    set t := 1/x - 2 with ht
    have hxt : t * x = 1 - 2 * x := by rw [ht]; field_simp
    have ht0 : 0 < t := by nlinarith
    have ht1 : t ≤ 1/3 := by nlinarith
    have hT := T t ht0 ht1
    have hw0 : 0 ≤ t/(t+1) := by positivity
    have hw1 : t/(t+1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have e1 := left t ⟨ht0.le, by linarith⟩
    have e2 := refl (t/(t+1)) ⟨hw0, hw1⟩
    have e3 := left (1 - t/(t+1)) ⟨by linarith, by linarith⟩
    have hxx : (1 - t/(t+1))/((1 - t/(t+1))+1) = x := by
      have : t + 1 ≠ 0 := by linarith
      have hx' : x ≠ 0 := hx0.ne'
      have h1x : 1 - x ≠ 0 := by intro h; linarith
      have hw : t/(t+1) = (1-2*x)/(1-x) := by
        rw [div_eq_div_iff this h1x]; linarith
      rw [hw]; field_simp; ring
    rw [hxx, e2, e1, hfx] at e3
    have : 2*t/(2+t) = 2 - 4*x := by
      rw [div_eq_iff (by linarith)]; nlinarith
    linarith

end A058914H1

theorem OMA.solution : OMA.R_oeis_a058914_R1_H2_R1.H1 := by
  intro f hf left refl x hx _ hfx
  exact A058914H1.main f hf left refl x hx hfx
