import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1

-- Step mo-379489.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction mo-379489.R1.H3.R1.H3.R1
-- Credit: @ordinarybob

open Finset Set Metric OMA.S_mo_379489

private def other1 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 0

private def other2 : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 2
  | 2 => 1

private lemma norm_sq_three (x : Space 3) (k : Fin 3) :
    ‖x‖ ^ 2 = (x k) ^ 2 + (x (other1 k)) ^ 2 + (x (other2 k)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  fin_cases k <;> simp [other1, other2] <;> ring

private lemma prod_three (a : Fin 3 → ℝ) (k : Fin 3) :
    a k * a (other1 k) * a (other2 k) = a 0 * a 1 * a 2 := by
  fin_cases k <;> dsimp [other1, other2] <;> ring

private lemma abs_sub_lt_of_natFloor_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (heq : ⌊x⌋₊ = ⌊y⌋₊) : |x - y| < 1 := by
  have hx1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hx2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hy1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  have hy2 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  rw [heq] at hx1 hx2
  rw [abs_lt]
  constructor <;> linarith

private lemma tube_box_bounds {δ : ℝ} (hδ : 0 < δ)
    (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a : Fin 3 → ℝ)
    (cω : Space 3) (ω : Direction 3)
    (hsub : {x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (cω + t • (ω : Space 3)) ≤ δ} ⊆
      (fun z : Space 3 => U z + x₀) ''
        {z : Space 3 | z 0 ∈ Set.Icc 0 (a 0) ∧ z 1 ∈ Set.Icc 0 (a 1) ∧ z 2 ∈ Set.Icc 0 (a 2)}) :
    (∀ i : Fin 3, 2 * δ ≤ a i) ∧ (∀ i : Fin 3, |U.symm (ω : Space 3) i| ≤ a i) := by
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : Space 3, ‖u‖ ≤ δ →
      ∀ i : Fin 3,
        0 ≤ (U.symm (cω - x₀) + t • U.symm (ω : Space 3) + u) i ∧
        (U.symm (cω - x₀) + t • U.symm (ω : Space 3) + u) i ≤ a i := by
    intro t ht u hu
    have hx : cω + t • (ω : Space 3) + U u ∈
        {x : Space 3 | ∃ s ∈ Set.Icc (0 : ℝ) 1, dist x (cω + s • (ω : Space 3)) ≤ δ} := by
      refine ⟨t, ht, ?_⟩
      rw [dist_eq_norm, add_sub_cancel_left, U.norm_map]
      exact hu
    obtain ⟨z, hzB, hzEq⟩ := hsub hx
    have hzeq : z = U.symm (cω - x₀) + t • U.symm (ω : Space 3) + u := by
      have h1 : U z = (cω - x₀) + t • (ω : Space 3) + U u := by
        have : U z = (cω + t • (ω : Space 3) + U u) - x₀ := eq_sub_of_add_eq hzEq
        rw [this]
        abel
      have h2 := congrArg U.symm h1
      simp only [LinearIsometryEquiv.symm_apply_apply, map_add, map_smul] at h2
      exact h2
    rw [← hzeq]
    intro i
    fin_cases i
    · exact hzB.1
    · exact hzB.2.1
    · exact hzB.2.2
  have hunit : ∀ (i : Fin 3) (s : ℝ), |s| = δ → ‖s • EuclideanSpace.single i (1 : ℝ)‖ ≤ δ := by
    intro i s hs
    rw [norm_smul, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_one, mul_one, hs]
  have hcoord : ∀ i : Fin 3,
      2 * δ ≤ a i ∧ |U.symm (ω : Space 3) i| ≤ a i := by
    intro i
    have h0p := hmem 0 ⟨le_rfl, zero_le_one⟩ (δ • EuclideanSpace.single i 1)
      (hunit i δ (abs_of_pos hδ)) i
    have h0m := hmem 0 ⟨le_rfl, zero_le_one⟩ ((-δ) • EuclideanSpace.single i 1)
      (hunit i (-δ) (by rw [abs_neg, abs_of_pos hδ])) i
    have h1p := hmem 1 ⟨zero_le_one, le_rfl⟩ (δ • EuclideanSpace.single i 1)
      (hunit i δ (abs_of_pos hδ)) i
    have h1m := hmem 1 ⟨zero_le_one, le_rfl⟩ ((-δ) • EuclideanSpace.single i 1)
      (hunit i (-δ) (by rw [abs_neg, abs_of_pos hδ])) i
    simp only [zero_smul, one_smul, add_zero, PiLp.add_apply, PiLp.smul_apply,
      EuclideanSpace.single, PiLp.single_apply, if_true, smul_eq_mul, mul_one] at h0p h0m h1p h1m
    refine ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  exact ⟨fun i => (hcoord i).1, fun i => (hcoord i).2⟩

private lemma two_dim_sep {δ : ℝ} (hδ : 0 < δ) (k : Fin 3) (s : Bool)
    {u₁ u₂ : Space 3} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hsep : δ ≤ ‖u₁ - u₂‖)
    (hs₁ : 1 / 2 ≤ if s then u₁ k else -u₁ k)
    (hs₂ : 1 / 2 ≤ if s then u₂ k else -u₂ k) :
    ¬ (|u₁ (other1 k) - u₂ (other1 k)| < δ / 5 ∧ |u₁ (other2 k) - u₂ (other2 k)| < δ / 5) := by
  rintro ⟨h1, h2⟩
  have hsq1 : (u₁ k) ^ 2 + (u₁ (other1 k)) ^ 2 + (u₁ (other2 k)) ^ 2 = 1 := by
    rw [← norm_sq_three u₁ k, hu₁, one_pow]
  have hsq2 : (u₂ k) ^ 2 + (u₂ (other1 k)) ^ 2 + (u₂ (other2 k)) ^ 2 = 1 := by
    rw [← norm_sq_three u₂ k, hu₂, one_pow]
  have hb11 : |u₁ (other1 k)| ≤ 1 := by
    have : (u₁ (other1 k)) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u₁ k), sq_nonneg (u₁ (other2 k))]
    nlinarith [sq_abs (u₁ (other1 k)), abs_nonneg (u₁ (other1 k))]
  have hb21 : |u₂ (other1 k)| ≤ 1 := by
    have : (u₂ (other1 k)) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u₂ k), sq_nonneg (u₂ (other2 k))]
    nlinarith [sq_abs (u₂ (other1 k)), abs_nonneg (u₂ (other1 k))]
  have hb12 : |u₁ (other2 k)| ≤ 1 := by
    have : (u₁ (other2 k)) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u₁ k), sq_nonneg (u₁ (other1 k))]
    nlinarith [sq_abs (u₁ (other2 k)), abs_nonneg (u₁ (other2 k))]
  have hb22 : |u₂ (other2 k)| ≤ 1 := by
    have : (u₂ (other2 k)) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u₂ k), sq_nonneg (u₂ (other1 k))]
    nlinarith [sq_abs (u₂ (other2 k)), abs_nonneg (u₂ (other2 k))]
  have hsumk : 1 ≤ |u₁ k + u₂ k| := by
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs₁ hs₂
    · have : u₁ k + u₂ k ≤ -1 := by linarith
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have : 1 ≤ u₁ k + u₂ k := by linarith
      rw [abs_of_nonneg (by linarith)]
      exact this
  have hdiffk : |u₁ k - u₂ k| ≤ 2 * |u₁ (other1 k) - u₂ (other1 k)| + 2 * |u₁ (other2 k) - u₂ (other2 k)| := by
    have hmul : |u₁ k - u₂ k| * |u₁ k + u₂ k| = |(u₁ k) ^ 2 - (u₂ k) ^ 2| := by
      rw [← abs_mul]
      ring_nf
    have heq : (u₁ k) ^ 2 - (u₂ k) ^ 2 =
        (u₂ (other1 k) - u₁ (other1 k)) * (u₂ (other1 k) + u₁ (other1 k)) +
        (u₂ (other2 k) - u₁ (other2 k)) * (u₂ (other2 k) + u₁ (other2 k)) := by
      linarith
    have hle1 : |(u₂ (other1 k) - u₁ (other1 k)) * (u₂ (other1 k) + u₁ (other1 k))| ≤
        2 * |u₁ (other1 k) - u₂ (other1 k)| := by
      rw [abs_mul, abs_sub_comm]
      have hadd : |u₂ (other1 k) + u₁ (other1 k)| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith)
      nlinarith [abs_nonneg (u₁ (other1 k) - u₂ (other1 k))]
    have hle2 : |(u₂ (other2 k) - u₁ (other2 k)) * (u₂ (other2 k) + u₁ (other2 k))| ≤
        2 * |u₁ (other2 k) - u₂ (other2 k)| := by
      rw [abs_mul, abs_sub_comm]
      have hadd : |u₂ (other2 k) + u₁ (other2 k)| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith)
      nlinarith [abs_nonneg (u₁ (other2 k) - u₂ (other2 k))]
    have hbound : |(u₁ k) ^ 2 - (u₂ k) ^ 2| ≤
        2 * |u₁ (other1 k) - u₂ (other1 k)| + 2 * |u₁ (other2 k) - u₂ (other2 k)| := by
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add hle1 hle2)
    have h1mul : |u₁ k - u₂ k| ≤ |u₁ k - u₂ k| * |u₁ k + u₂ k| := by
      nlinarith [abs_nonneg (u₁ k - u₂ k)]
    linarith
  have hsqk : (u₁ k - u₂ k) ^ 2 ≤
      8 * ((u₁ (other1 k) - u₂ (other1 k)) ^ 2 + (u₁ (other2 k) - u₂ (other2 k)) ^ 2) := by
    have h1' : (u₁ k - u₂ k) ^ 2 ≤
        (2 * |u₁ (other1 k) - u₂ (other1 k)| + 2 * |u₁ (other2 k) - u₂ (other2 k)|) ^ 2 := by
      rw [← sq_abs (u₁ k - u₂ k)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiffk 2
    have h2' : (2 * |u₁ (other1 k) - u₂ (other1 k)| + 2 * |u₁ (other2 k) - u₂ (other2 k)|) ^ 2 ≤
        8 * (|u₁ (other1 k) - u₂ (other1 k)| ^ 2 + |u₁ (other2 k) - u₂ (other2 k)| ^ 2) := by
      have hsq := sq_nonneg (|u₁ (other1 k) - u₂ (other1 k)| - |u₁ (other2 k) - u₂ (other2 k)|)
      linarith [show (2 * |u₁ (other1 k) - u₂ (other1 k)| + 2 * |u₁ (other2 k) - u₂ (other2 k)|) ^ 2 +
          4 * (|u₁ (other1 k) - u₂ (other1 k)| - |u₁ (other2 k) - u₂ (other2 k)|) ^ 2 =
          8 * (|u₁ (other1 k) - u₂ (other1 k)| ^ 2 + |u₁ (other2 k) - u₂ (other2 k)| ^ 2) by ring]
    rw [sq_abs, sq_abs] at h2'
    exact h1'.trans h2'
  have hnorm : δ ^ 2 ≤ (u₁ k - u₂ k) ^ 2 + (u₁ (other1 k) - u₂ (other1 k)) ^ 2 +
      (u₁ (other2 k) - u₂ (other2 k)) ^ 2 := by
    have h1' : δ ^ 2 ≤ ‖u₁ - u₂‖ ^ 2 := pow_le_pow_left₀ (le_of_lt hδ) hsep 2
    rw [norm_sq_three (u₁ - u₂) k] at h1'
    simpa [PiLp.sub_apply] using h1'
  have hs1 : (u₁ (other1 k) - u₂ (other1 k)) ^ 2 < δ ^ 2 / 25 := by
    rw [← sq_abs (u₁ (other1 k) - u₂ (other1 k))]
    have hlt := sq_lt_sq' (by linarith [abs_nonneg (u₁ (other1 k) - u₂ (other1 k))]) h1
    linarith [show (δ / 5) ^ 2 = δ ^ 2 / 25 by ring]
  have hs2 : (u₁ (other2 k) - u₂ (other2 k)) ^ 2 < δ ^ 2 / 25 := by
    rw [← sq_abs (u₁ (other2 k) - u₂ (other2 k))]
    have hlt := sq_lt_sq' (by linarith [abs_nonneg (u₁ (other2 k) - u₂ (other2 k))]) h2
    linarith [show (δ / 5) ^ 2 = δ ^ 2 / 25 by ring]
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  linarith only [hnorm, hsqk, hs1, hs2, hδ2]

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1.H1 := by
  classical
  intro δ hδ hδhalf Ω c hsep U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ Ω_R hsubΩ htube
  let a : Fin 3 → ℝ := ![a₀, a₁, a₂]
  have ha_pos : ∀ i : Fin 3, 0 < a i := by
    intro i; fin_cases i <;> simpa [a]
  have ha_prod : a 0 * a 1 * a 2 = a₀ * a₁ * a₂ := by simp [a]
  let v : Direction 3 → Space 3 := fun ω => U.symm (ω : Space 3)
  have hv_norm : ∀ ω : Direction 3, ‖v ω‖ = 1 := by
    intro ω
    simp [v, mem_sphere_zero_iff_norm.mp ω.property]
  have hv_sep : ∀ ω₁ ∈ Ω_R, ∀ ω₂ ∈ Ω_R, ω₁ ≠ ω₂ → δ ≤ ‖v ω₁ - v ω₂‖ := by
    intro ω₁ h₁ ω₂ h₂ hne
    have h1 := hsep ω₁ (hsubΩ h₁) ω₂ (hsubΩ h₂) hne
    rw [← dist_eq_norm]
    simpa [v, LinearIsometryEquiv.dist_map] using h1
  have hbox : ∀ ω ∈ Ω_R, (∀ i : Fin 3, 2 * δ ≤ a i) ∧ (∀ i : Fin 3, |v ω i| ≤ a i) := by
    intro ω hω
    have ht := htube ω hω
    exact tube_box_bounds hδ U x₀ a (c ω) ω (by simpa [a] using ht)
  let bucket : Fin 3 × Bool → Finset (Direction 3) := fun p =>
    Ω_R.filter fun ω => 1 / 2 ≤ if p.2 then v ω p.1 else -v ω p.1
  have hcover : Ω_R ⊆ Finset.univ.biUnion bucket := by
    intro ω hω
    rw [Finset.mem_biUnion]
    have hsq : (v ω 0) ^ 2 + (v ω 1) ^ 2 + (v ω 2) ^ 2 = 1 := by
      have h1 := norm_sq_three (v ω) 0
      rw [hv_norm ω, one_pow] at h1
      simpa [other1, other2] using h1.symm
    have hex : ∃ k : Fin 3, 1 / 2 ≤ |v ω k| := by
      by_contra h
      push Not at h
      have h0 : (v ω 0) ^ 2 < 1 / 4 := by
        rw [← sq_abs (v ω 0)]
        nlinarith [h 0, abs_nonneg (v ω 0)]
      have h1 : (v ω 1) ^ 2 < 1 / 4 := by
        rw [← sq_abs (v ω 1)]
        nlinarith [h 1, abs_nonneg (v ω 1)]
      have h2 : (v ω 2) ^ 2 < 1 / 4 := by
        rw [← sq_abs (v ω 2)]
        nlinarith [h 2, abs_nonneg (v ω 2)]
      linarith
    obtain ⟨k, hk⟩ := hex
    by_cases hpos : 0 ≤ v ω k
    · refine ⟨(k, true), Finset.mem_univ _, ?_⟩
      simp only [bucket, Finset.mem_filter, ↓reduceIte]
      exact ⟨hω, by rwa [abs_of_nonneg hpos] at hk⟩
    · refine ⟨(k, false), Finset.mem_univ _, ?_⟩
      simp only [bucket, Finset.mem_filter, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hω, by rwa [abs_of_neg (not_le.mp hpos)] at hk⟩
  have hbucket_le : ∀ p : Fin 3 × Bool,
      ((bucket p).card : ℝ) ≤ 242 * (a₀ * a₁ * a₂) / δ ^ 2 := by
    rintro ⟨k, s⟩
    by_cases hne : (bucket (k, s)).Nonempty
    · obtain ⟨ω₀, hω₀⟩ := hne
      have hω₀R : ω₀ ∈ Ω_R := (Finset.mem_filter.mp hω₀).1
      have h2δ : ∀ i : Fin 3, 2 * δ ≤ a i := (hbox ω₀ hω₀R).1
      have hak : 1 / 2 ≤ a k := by
        have h1 : 1 / 2 ≤ if s then v ω₀ k else -v ω₀ k := (Finset.mem_filter.mp hω₀).2
        have h2 : |v ω₀ k| ≤ a k := (hbox ω₀ hω₀R).2 k
        cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1
        · exact h1.trans ((neg_le_abs _).trans h2)
        · exact h1.trans ((le_abs_self _).trans h2)
      let i₁ := other1 k
      let i₂ := other2 k
      let step : ℝ := δ / 5
      have hstep : 0 < step := by positivity
      let N₁ : ℕ := ⌊2 * a i₁ / step⌋₊
      let N₂ : ℕ := ⌊2 * a i₂ / step⌋₊
      let grid : Finset (ℕ × ℕ) := Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1)
      let f : Direction 3 → ℕ × ℕ := fun ω =>
        (⌊(v ω i₁ + a i₁) / step⌋₊, ⌊(v ω i₂ + a i₂) / step⌋₊)
      have hmaps : Set.MapsTo f (bucket (k, s)) grid := by
        intro ω hω
        have hωR : ω ∈ Ω_R := (Finset.mem_filter.mp hω).1
        have hb1 : |v ω i₁| ≤ a i₁ := (hbox ω hωR).2 i₁
        have hb2 : |v ω i₂| ≤ a i₂ := (hbox ω hωR).2 i₂
        have hu1 : (v ω i₁ + a i₁) / step ≤ 2 * a i₁ / step :=
          div_le_div_of_nonneg_right (by linarith [(abs_le.mp hb1).2]) (le_of_lt hstep)
        have hu2 : (v ω i₂ + a i₂) / step ≤ 2 * a i₂ / step :=
          div_le_div_of_nonneg_right (by linarith [(abs_le.mp hb2).2]) (le_of_lt hstep)
        simp only [grid, f, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (Nat.floor_mono hu1), Nat.lt_succ_of_le (Nat.floor_mono hu2)⟩
      have hinj : Set.InjOn f (bucket (k, s)) := by
        intro ω₁ h₁ ω₂ h₂ hEq
        by_contra hneq
        have h₁R : ω₁ ∈ Ω_R := (Finset.mem_filter.mp h₁).1
        have h₂R : ω₂ ∈ Ω_R := (Finset.mem_filter.mp h₂).1
        have hs₁ : 1 / 2 ≤ if s then v ω₁ k else -v ω₁ k := (Finset.mem_filter.mp h₁).2
        have hs₂ : 1 / 2 ≤ if s then v ω₂ k else -v ω₂ k := (Finset.mem_filter.mp h₂).2
        have hnn11 : 0 ≤ (v ω₁ i₁ + a i₁) / step :=
          div_nonneg (by linarith [(abs_le.mp ((hbox ω₁ h₁R).2 i₁)).1]) (le_of_lt hstep)
        have hnn21 : 0 ≤ (v ω₂ i₁ + a i₁) / step :=
          div_nonneg (by linarith [(abs_le.mp ((hbox ω₂ h₂R).2 i₁)).1]) (le_of_lt hstep)
        have hnn12 : 0 ≤ (v ω₁ i₂ + a i₂) / step :=
          div_nonneg (by linarith [(abs_le.mp ((hbox ω₁ h₁R).2 i₂)).1]) (le_of_lt hstep)
        have hnn22 : 0 ≤ (v ω₂ i₂ + a i₂) / step :=
          div_nonneg (by linarith [(abs_le.mp ((hbox ω₂ h₂R).2 i₂)).1]) (le_of_lt hstep)
        have hf1 : ⌊(v ω₁ i₁ + a i₁) / step⌋₊ = ⌊(v ω₂ i₁ + a i₁) / step⌋₊ :=
          congrArg Prod.fst hEq
        have hf2 : ⌊(v ω₁ i₂ + a i₂) / step⌋₊ = ⌊(v ω₂ i₂ + a i₂) / step⌋₊ :=
          congrArg Prod.snd hEq
        have hd1 : |v ω₁ i₁ - v ω₂ i₁| < δ / 5 := by
          have hlt := abs_sub_lt_of_natFloor_eq hnn11 hnn21 hf1
          have hrew : (v ω₁ i₁ + a i₁) / step - (v ω₂ i₁ + a i₁) / step =
              (v ω₁ i₁ - v ω₂ i₁) / step := by ring
          rw [hrew, abs_div, abs_of_pos hstep, div_lt_one hstep] at hlt
          exact hlt
        have hd2 : |v ω₁ i₂ - v ω₂ i₂| < δ / 5 := by
          have hlt := abs_sub_lt_of_natFloor_eq hnn12 hnn22 hf2
          have hrew : (v ω₁ i₂ + a i₂) / step - (v ω₂ i₂ + a i₂) / step =
              (v ω₁ i₂ - v ω₂ i₂) / step := by ring
          rw [hrew, abs_div, abs_of_pos hstep, div_lt_one hstep] at hlt
          exact hlt
        exact two_dim_sep hδ k s (hv_norm ω₁) (hv_norm ω₂)
          (hv_sep ω₁ h₁R ω₂ h₂R hneq) hs₁ hs₂ ⟨hd1, hd2⟩
      have hcard_nat : (bucket (k, s)).card ≤ grid.card :=
        Finset.card_le_card_of_injOn f hmaps hinj
      have hgrid_card : (grid.card : ℝ) = ((N₁ : ℝ) + 1) * ((N₂ : ℝ) + 1) := by
        simp only [grid, Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one]
      have hai1 : 0 < a i₁ := ha_pos i₁
      have hai2 : 0 < a i₂ := ha_pos i₂
      have hN1 : (N₁ : ℝ) + 1 ≤ 11 * a i₁ / δ := by
        have hfl : (N₁ : ℝ) ≤ 2 * a i₁ / step := Nat.floor_le (by positivity)
        have h1 : 1 ≤ a i₁ / δ := by
          rw [one_le_div hδ]
          linarith [h2δ i₁]
        have h2 : 2 * a i₁ / step = 10 * a i₁ / δ := by
          simp only [step]; ring
        have h3 : 10 * a i₁ / δ + a i₁ / δ = 11 * a i₁ / δ := by ring
        linarith only [hfl, h1, h2, h3]
      have hN2 : (N₂ : ℝ) + 1 ≤ 11 * a i₂ / δ := by
        have hfl : (N₂ : ℝ) ≤ 2 * a i₂ / step := Nat.floor_le (by positivity)
        have h1 : 1 ≤ a i₂ / δ := by
          rw [one_le_div hδ]
          linarith [h2δ i₂]
        have h2 : 2 * a i₂ / step = 10 * a i₂ / δ := by
          simp only [step]; ring
        have h3 : 10 * a i₂ / δ + a i₂ / δ = 11 * a i₂ / δ := by ring
        linarith only [hfl, h1, h2, h3]
      have hcard_r : ((bucket (k, s)).card : ℝ) ≤ (11 * a i₁ / δ) * (11 * a i₂ / δ) := by
        have h1 : ((bucket (k, s)).card : ℝ) ≤ (grid.card : ℝ) := by exact_mod_cast hcard_nat
        rw [hgrid_card] at h1
        exact h1.trans (mul_le_mul hN1 hN2 (by positivity) (by positivity))
      have hmul : (11 * a i₁ / δ) * (11 * a i₂ / δ) ≤
          (2 * a k) * ((11 * a i₁ / δ) * (11 * a i₂ / δ)) := by
        have hpos : 0 ≤ (11 * a i₁ / δ) * (11 * a i₂ / δ) := by positivity
        nlinarith only [hak, hpos]
      have hrew : (2 * a k) * ((11 * a i₁ / δ) * (11 * a i₂ / δ)) =
          242 * (a₀ * a₁ * a₂) / δ ^ 2 := by
        have hp : a k * a i₁ * a i₂ = a₀ * a₁ * a₂ := by
          rw [← ha_prod]; exact prod_three a k
        calc (2 * a k) * ((11 * a i₁ / δ) * (11 * a i₂ / δ))
            = 242 * (a k * a i₁ * a i₂) / δ ^ 2 := by ring
          _ = 242 * (a₀ * a₁ * a₂) / δ ^ 2 := by rw [hp]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  have hsum : (Ω_R.card : ℝ) ≤ ∑ p : Fin 3 × Bool, ((bucket p).card : ℝ) := by
    have h1 : Ω_R.card ≤ ∑ p : Fin 3 × Bool, (bucket p).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast h1
  have htot : ∑ p : Fin 3 × Bool, ((bucket p).card : ℝ) ≤
      ∑ _p : Fin 3 × Bool, (242 * (a₀ * a₁ * a₂) / δ ^ 2) :=
    Finset.sum_le_sum fun p _ => hbucket_le p
  have hsix : ∑ _p : Fin 3 × Bool, (242 * (a₀ * a₁ * a₂) / δ ^ 2) =
      1452 * (a₀ * a₁ * a₂) / δ ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    ring
  have hfin : 1452 * (a₀ * a₁ * a₂) / δ ^ 2 ≤ 4096 * (a₀ * a₁ * a₂) / δ ^ 2 := by
    have hpos : 0 ≤ a₀ * a₁ * a₂ / δ ^ 2 := by positivity
    have h1 : 1452 * (a₀ * a₁ * a₂) / δ ^ 2 = 1452 * (a₀ * a₁ * a₂ / δ ^ 2) := by ring
    have h2 : 4096 * (a₀ * a₁ * a₂) / δ ^ 2 = 4096 * (a₀ * a₁ * a₂ / δ ^ 2) := by ring
    linarith only [hpos, h1, h2]
  linarith only [hsum, htot, hsix, hfin]
