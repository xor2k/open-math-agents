import OMAStatements.S_arxiv_2605_30823
import Mathlib

open OMA.S_arxiv_2605_30823
open Matrix


section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma cs_perp (B : LinearMap.BilinForm ℝ V) (hs : LinearMap.IsSymm B) (hp : ∀ v, 0 ≤ B v v)
    (b d : V) (hγ : 0 < B d d) (y : V) (hy : B d y = 0) :
    B b y ^ 2 ≤ (B b b - B b d ^ 2 / B d d) * B y y := by
  have hsy : ∀ u v, B u v = B v u := fun u v => hs.eq u v
  have h := B.apply_sq_le_of_symm hp hs (b - (B b d / B d d) • d) y
  have e1 : B (b - (B b d / B d d) • d) y = B b y := by simp [hy]
  have e2 : B (b - (B b d / B d d) • d) (b - (B b d / B d d) • d)
      = B b b - B b d ^ 2 / B d d := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hsy d b]
    field_simp
    ring
  rw [e1, e2] at h
  exact h

lemma min_step (B : LinearMap.BilinForm ℝ V) (hs : LinearMap.IsSymm B) (hp : ∀ v, 0 ≤ B v v)
    (b d : V) (hγ : 0 < B d d) (hη : 0 ≤ 1 - B b b + B b d ^ 2 / B d d)
    (c : ℝ) (w0 : V) (hw0 : B d w0 = c) (l : ℝ) (hl : B b w0 = l)
    (hy : ∀ y, B d y = 0 → B w0 y = l * B b y) :
    ∀ w, B d w = c → B w0 w0 - B b w0 ^ 2 ≤ B w w - B b w ^ 2 := by
  have hsy : ∀ u v, B u v = B v u := fun u v => hs.eq u v
  intro w hw
  set y := w - w0 with hydef
  have hdy : B d y = 0 := by simp [hydef, hw, hw0]
  have hw' : w = w0 + y := by simp [hydef]
  have h1 := hy y hdy
  have h2 := cs_perp B hs hp b d hγ y hdy
  have h3 := hp y
  have e : B w w - B b w ^ 2 = (B w0 w0 - B b w0 ^ 2) + (B y y - B b y ^ 2) := by
    rw [hw']
    simp only [map_add, LinearMap.add_apply]
    rw [hsy y w0, h1, hl]
    ring
  rw [e]
  have : B y y - B b y ^ 2 ≥ 0 := by
    nlinarith [mul_nonneg hη h3]
  linarith

lemma unb_val (B : LinearMap.BilinForm ℝ V) (hs : LinearMap.IsSymm B)
    (b d : V) (hγ : 0 < B d d) (c t : ℝ) :
    let w := (c / B d d) • d + t • (b - (B b d / B d d) • d)
    B d w = c ∧ B w w - B b w ^ 2 =
      c ^ 2 / B d d - (B b d * c / B d d) ^ 2
        - 2 * (B b d * c / B d d) * (B b b - B b d ^ 2 / B d d) * t
        + t ^ 2 * (B b b - B b d ^ 2 / B d d) * (1 - (B b b - B b d ^ 2 / B d d)) := by
  have hsy : ∀ u v, B u v = B v u := fun u v => hs.eq u v
  intro w
  have hne : B d d ≠ 0 := hγ.ne'
  constructor
  · simp only [w, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [hsy d b]
    field_simp
    ring
  · simp only [w, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [hsy d b]
    field_simp
    ring


lemma real_unb1 (C p a L : ℝ) (ha : a < 0) (h : ∀ t : ℝ, L ≤ C + p * t + a * t ^ 2) : False := by
  obtain ⟨b, hb, rfl⟩ : ∃ b : ℝ, 0 < b ∧ a = -b := ⟨-a, by linarith, by ring⟩
  set T := |L - C| + 1 with hT
  have hT1 : 0 ≤ |L - C| := abs_nonneg _
  have h1 := h (1 + T / b)
  have h2 := h (-(1 + T / b))
  have e : b * (1 + T / b) ^ 2 = b + 2 * T + T ^ 2 / b := by field_simp; ring
  have : 0 ≤ T ^ 2 / b := by positivity
  have hp1 : C - L ≤ |L - C| := by rw [abs_sub_comm]; exact le_abs_self _
  have h3 : b * (1 + T / b) ^ 2 ≤ C - L := by nlinarith
  nlinarith

lemma real_unb2 (C p L : ℝ) (hp : p ≠ 0) (h : ∀ t : ℝ, L ≤ C + p * t) : False := by
  have := h (-(|L - C| + 1) / p)
  have e : p * (-(|L - C| + 1) / p) = -(|L - C| + 1) := by field_simp
  rw [e] at this
  nlinarith [abs_nonneg (L - C), neg_abs_le (L - C)]

lemma main_core (B : LinearMap.BilinForm ℝ V) (hs : LinearMap.IsSymm B) (hp : ∀ v, 0 ≤ B v v)
    (b d : V) (hγ : 0 < B d d) (c : ℝ) :
    let α := B b b
    let β := B b d
    let γ := B d d
    let η : ℝ := 1 - α + β ^ 2 / γ
    let g : V → ℝ := fun w => B w w - B b w ^ 2
    (BddBelow (g '' {w | B d w = c}) ↔ (0 < η ∨ (η = 0 ∧ β * c = 0))) ∧
    (0 < η → IsLeast (g '' {w | B d w = c}) (c ^ 2 * (1 - α) / (γ * (1 - α) + β ^ 2))) ∧
    (η = 0 ∧ β * c = 0 → IsLeast (g '' {w | B d w = c}) (c ^ 2 / γ)) := by
  intro α β γ η g
  have hsy : ∀ u v, B u v = B v u := fun u v => hs.eq u v
  have hne : γ ≠ 0 := hγ.ne'
  -- least element lemma: from min_step
  have least : ∀ w0 l, B d w0 = c → B b w0 = l → 0 ≤ η →
      (∀ y, B d y = 0 → B w0 y = l * B b y) →
      IsLeast (g '' {w | B d w = c}) (g w0) := by
    intro w0 l h0 hl hη hy
    refine ⟨⟨w0, h0, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact min_step B hs hp b d hγ hη c w0 h0 l hl hy w hw
  have part2 : 0 < η → IsLeast (g '' {w | B d w = c}) (c ^ 2 * (1 - α) / (γ * (1 - α) + β ^ 2)) := by
    intro hη
    have hηγ : γ * η ≠ 0 := by positivity
    set l := β * c / (γ * η) with hl
    set m := (c - l * β) / γ with hm
    have hdw : B d (l • b + m • d) = c := by
      simp only [map_add, map_smul, smul_eq_mul]
      rw [hsy d b]
      rw [hm]; field_simp; ring
    have key : l * (1 - α + β ^ 2 / γ) = β * c / γ := by
      have : l * η = β * c / γ := by rw [hl]; field_simp
      simpa [η] using this
    have hbw : B b (l • b + m • d) = l := by
      simp only [map_add, map_smul, smul_eq_mul]
      have e : m * β = β * c / γ - l * (β ^ 2 / γ) := by rw [hm]; field_simp
      show l * α + m * β = l
      linarith
    have hval : g (l • b + m • d) = m * c := by
      have e1 : B (l • b + m • d) (l • b + m • d) = l * l + m * c := by
        have gen : ∀ w, B (l • b + m • d) w = l * B b w + m * B d w := by
          intro w; simp
        rw [gen, hbw, hdw]
      simp only [g]
      rw [e1, hbw]; ring
    have := least (l • b + m • d) l hdw hbw hη.le (by
      intro y hy
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hy, hsy b y]; ring)
    rw [hval] at this
    have hden : γ * (1 - α) + β ^ 2 = γ * η := by simp only [η]; field_simp
    have halg : c ^ 2 * (1 - α) / (γ * (1 - α) + β ^ 2) = m * c := by
      have hD : γ * (1 - α) + β ^ 2 ≠ 0 := by rw [hden]; exact hηγ
      have hl' : l = β * c / (γ * (1 - α) + β ^ 2) := by rw [hl, hden]
      rw [hm, hl']
      generalize hDd : γ * (1 - α) + β ^ 2 = D at hD ⊢
      field_simp
      subst hDd
      ring
    rw [halg]; exact this
  have part3 : η = 0 ∧ β * c = 0 → IsLeast (g '' {w | B d w = c}) (c ^ 2 / γ) := by
    rintro ⟨h0, h1⟩
    have hdw : B d ((c / γ) • d) = c := by
      simp only [map_smul, smul_eq_mul]; exact div_mul_cancel₀ c hne
    have hbw : B b ((c / γ) • d) = 0 := by
      simp only [map_smul, smul_eq_mul]
      have : β = B b d := rfl
      rw [← this]
      field_simp; linarith
    have := least ((c / γ) • d) 0 hdw hbw h0.ge (by
      intro y hy
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [hy]; ring)
    convert this using 2
    simp only [g, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hbc : c / γ * β = 0 := by
      have : c / γ * β = β * c / γ := by ring
      rw [this, h1]; simp
    show c ^ 2 / γ = c / γ * (c / γ * γ) - (c / γ * β) ^ 2
    rw [hbc]; field_simp; ring
  refine ⟨?_, part2, part3⟩
  constructor
  · rintro hb
    by_contra hn
    obtain ⟨L, hL⟩ := hb
    have hval : ∀ t : ℝ, L ≤ c ^ 2 / γ - (β * c / γ) ^ 2
        - 2 * (β * c / γ) * (α - β ^ 2 / γ) * t
        + t ^ 2 * (α - β ^ 2 / γ) * (1 - (α - β ^ 2 / γ)) := by
      intro t
      obtain ⟨h1, h2⟩ := unb_val B hs b d hγ c t
      exact (hL ⟨_, h1, rfl⟩).trans_eq h2
    push Not at hn
    obtain ⟨hn1, hn2⟩ := hn
    have hs1 : α - β ^ 2 / γ = 1 - η := by simp only [η]; ring
    rw [hs1] at hval
    rcases hn1.lt_or_eq with hlt | heq
    · exact real_unb1 (c ^ 2 / γ - (β * c / γ) ^ 2) (-2 * (β * c / γ) * (1 - η)) ((1 - η) * (1 - (1 - η))) L
        (by nlinarith) (fun t => by have := hval t; nlinarith)
    · have := hn2 heq
      have hk : β * c / γ ≠ 0 := div_ne_zero this hne
      rw [heq] at hval
      exact real_unb2 (c ^ 2 / γ - (β * c / γ) ^ 2) (-2 * (β * c / γ) * (1 - 0)) L
        (by intro h; apply hk; linarith) (fun t => by have := hval t; nlinarith)
  · rintro (h | h)
    · exact IsLeast.bddBelow (part2 h)
    · exact IsLeast.bddBelow (part3 h)

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30823.main := by
  intro n A hA b d hd c α β γ η
  have hM : (A⁻¹).PosDef := Matrix.posDef_inv_iff.mpr hA
  set M := A⁻¹ with hMdef
  let B : LinearMap.BilinForm ℝ (Fin n → ℝ) := Matrix.toBilin' M
  have hB : ∀ u v, B u v = u ⬝ᵥ M *ᵥ v := fun u v => Matrix.toBilin'_apply' M u v
  have hsymm : ∀ u v, B u v = B v u := by
    intro u v
    rw [hB, hB, Matrix.dotProduct_mulVec, dotProduct_comm]
    have : M.transpose = M := by
      have := hM.isHermitian.eq
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
    rw [← Matrix.mulVec_transpose, this]
  have hs : LinearMap.IsSymm B := ⟨fun u v => by simpa using hsymm u v⟩
  have hp : ∀ v, 0 ≤ B v v := by
    intro v
    rw [hB]
    by_cases hv : v = 0
    · simp [hv]
    · simpa using (hM.dotProduct_mulVec_pos hv).le
  have hγ : 0 < B d d := by
    rw [hB]; simpa using hM.dotProduct_mulVec_pos hd
  have hu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hMA : M * A = 1 := Matrix.nonsing_inv_mul A hu
  have hAM : A * M = 1 := Matrix.mul_nonsing_inv A hu
  have hAs : ∀ u v, u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by
    intro u v
    have := hA.isHermitian.eq
    have h2 : A.transpose = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
    rw [Matrix.dotProduct_mulVec, dotProduct_comm]
    rw [← Matrix.mulVec_transpose, h2]
  have hset : values A b d c =
      (fun w : Fin n → ℝ => B w w - B b w ^ 2) '' {w | B d w = c} := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hMx : M *ᵥ (A *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hMA, Matrix.one_mulVec]
      refine ⟨A *ᵥ x, ?_, ?_⟩
      · show B d (A *ᵥ x) = c
        rw [hB, hMx]; exact hx
      · show B (A *ᵥ x) (A *ᵥ x) - B b (A *ᵥ x) ^ 2 = q A b x
        rw [hB, hB, hMx, q, dotProduct_comm (A *ᵥ x) x]
    · rintro ⟨w, hw, rfl⟩
      have hAw : A *ᵥ (M *ᵥ w) = w := by rw [Matrix.mulVec_mulVec, hAM, Matrix.one_mulVec]
      refine ⟨M *ᵥ w, ?_, ?_⟩
      · show d ⬝ᵥ M *ᵥ w = c
        rw [← hB]; exact hw
      · show q A b (M *ᵥ w) = B w w - B b w ^ 2
        rw [q, hAw, hB w w, hB b w, dotProduct_comm (M *ᵥ w) w]
  rw [hset]
  have hγ' : 0 < γ := by
    show 0 < d ⬝ᵥ M *ᵥ d
    rw [← hB]; exact hγ
  refine ⟨hγ', ?_⟩
  have := main_core B hs hp b d hγ c
  simp only [hB] at this
  simp only [hB, α, β, γ, η]
  exact this
