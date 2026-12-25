import OMAStatements.S_mo_254063

namespace OMA.S_mo_254063

open Filter Topology

lemma normSq_nonneg (k : Mode) : 0 ≤ normSq k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma summ {w : ℕ → Mode → ℝ} (hw : IsRegulator w) (n : ℕ) (a : Mode → ℝ) (C : ℝ)
    (h : ∀ k, |a k| ≤ C) : Summable (fun k => w n k * a k) := by
  refine Summable.of_norm_bounded ((hw.summable n).mul_right C) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw.nonneg n k)]
  exact mul_le_mul_of_nonneg_left (h k) (hw.nonneg n k)

lemma term_bound {m : ℝ} (hm : 0 < m) (φ : ℝ) (k : Mode) :
    |(2 + Real.cos φ) / (normSq k + m ^ 2)| ≤ 3 / m ^ 2 := by
  have h1 := Real.neg_one_le_cos φ
  have h2 := Real.cos_le_one φ
  have h3 := normSq_nonneg k
  have h4 : 0 < m ^ 2 := by positivity
  rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
  exact div_le_div₀ (by norm_num) (by linarith) h4 (by linarith)

lemma not_summable (C : ℝ) (hC : 0 < C) :
    ¬ Summable (fun k : Mode => 1 / (2 * normSq k + C)) := by
  intro hs
  set T := ∑' k : Mode, 1 / (2 * normSq k + C) with hT
  have hpos : ∀ k : Mode, 0 ≤ 1 / (2 * normSq k + C) := fun k => by
    have := normSq_nonneg k
    positivity
  have hT0 : 0 ≤ T := tsum_nonneg hpos
  have key : ∀ N : ℕ, (N : ℝ) ^ 4 / (8 * (N : ℝ) ^ 2 + C) ≤ T := by
    intro N
    let s : Finset Mode := Fintype.piFinset fun _ : Fin 4 => Finset.Ico (0 : ℤ) N
    have hcard : s.card = N ^ 4 := by
      simp [s, Fintype.card_piFinset]
    have hb : ∀ k ∈ s, 1 / (8 * (N : ℝ) ^ 2 + C) ≤ 1 / (2 * normSq k + C) := by
      intro k hk
      have hk' := Fintype.mem_piFinset.mp hk
      have hi : ∀ i, (k i : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
        intro i
        have h := Finset.mem_Ico.mp (hk' i)
        have h0 : (0 : ℝ) ≤ k i := by exact_mod_cast h.1
        have h1 : (k i : ℝ) ≤ N := by exact_mod_cast h.2.le
        exact pow_le_pow_left₀ h0 h1 2
      have hn : normSq k ≤ 4 * (N : ℝ) ^ 2 := by
        unfold normSq
        rw [Fin.sum_univ_four]
        linarith [hi 0, hi 1, hi 2, hi 3]
      have := normSq_nonneg k
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have h1 := Finset.card_nsmul_le_sum s _ _ hb
    have h2 := hs.sum_le_tsum s (fun k _ => hpos k)
    rw [hcard, nsmul_eq_mul] at h1
    push_cast at h1
    calc (N : ℝ) ^ 4 / (8 * (N : ℝ) ^ 2 + C) = (N : ℝ) ^ 4 * (1 / (8 * (N : ℝ) ^ 2 + C)) := by ring
      _ ≤ _ := h1
      _ ≤ T := h2
  obtain ⟨N, hN⟩ := exists_nat_gt (T * (8 + C) + 1)
  have hN1 : (1 : ℝ) ≤ N := by
    have : 0 ≤ T * (8 + C) := by positivity
    linarith
  have h := key N
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
  rw [div_le_iff₀ (by positivity)] at h
  have h3 : T * (8 * (N : ℝ) ^ 2 + C) ≤ T * (8 + C) * (N : ℝ) ^ 2 := by
    have : T * C * 1 ≤ T * C * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hN2 (by positivity)
    nlinarith
  have h4 : (N : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤ T * (8 + C) * (N : ℝ) ^ 2 := by nlinarith
  have h5 : (N : ℝ) ^ 2 ≤ T * (8 + C) := le_of_mul_le_mul_right h4 (by positivity)
  nlinarith

lemma trig (φ α : ℝ) : (Real.sin (α / 2) ^ 2) ^ 2 / 2 ≤
    (1 - Real.cos φ) ^ 2 + (1 - Real.cos (φ + α)) ^ 2 := by
  have e1 : 1 - Real.cos φ = 2 * Real.sin (φ / 2) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub, show 2 * (φ / 2) = φ by ring]; ring
  have e2 : 1 - Real.cos (φ + α) = 2 * Real.sin ((φ + α) / 2) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub, show 2 * ((φ + α) / 2) = φ + α by ring]; ring
  have e3 : Real.sin (α / 2) = Real.sin ((φ + α) / 2) * Real.cos (φ / 2)
      - Real.cos ((φ + α) / 2) * Real.sin (φ / 2) := by
    rw [← Real.sin_sub]; congr 1; ring
  rw [e1, e2]
  set A := Real.sin ((φ + α) / 2)
  set B := Real.cos ((φ + α) / 2)
  set D := Real.cos (φ / 2)
  set E := Real.sin (φ / 2)
  have hD : D ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have hB : B ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have h1 : Real.sin (α / 2) ^ 2 ≤ 2 * (A ^ 2 + E ^ 2) := by
    rw [e3]
    have h2 : A ^ 2 * D ^ 2 ≤ A ^ 2 * 1 := mul_le_mul_of_nonneg_left hD (sq_nonneg _)
    have h3 : E ^ 2 * B ^ 2 ≤ E ^ 2 * 1 := mul_le_mul_of_nonneg_left hB (sq_nonneg _)
    nlinarith [sq_nonneg (A * D + B * E)]
  have h4 : (Real.sin (α / 2) ^ 2) ^ 2 ≤ (2 * (A ^ 2 + E ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith [sq_nonneg (A ^ 2 - E ^ 2)]

lemma braid_zero (Θ : Matrix (Fin 4) (Fin 4) ℝ) (k : Mode) : braid Θ k 0 = 0 := by
  simp [braid]

lemma braid_add_right (Θ : Matrix (Fin 4) (Fin 4) ℝ) (k p q : Mode) :
    braid Θ k (p + q) = braid Θ k p + braid Θ k q := by
  simp only [braid, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

lemma braid_add_left (Θ : Matrix (Fin 4) (Fin 4) ℝ) (k l p : Mode) :
    braid Θ (k + l) p = braid Θ k p + braid Θ l p := by
  simp only [braid, Pi.add_apply, Int.cast_add, add_mul, mul_add, Finset.sum_add_distrib]

lemma braid_single (Θ : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    braid Θ (Pi.single i 1) (Pi.single j 1) = 2 * Real.pi * Θ i j := by
  unfold braid
  congr 1
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp

lemma normSq_double (p : Mode) : normSq (p + p) = 4 * normSq p := by
  simp only [normSq, Pi.add_apply, Int.cast_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma normSq_zero : normSq 0 = 0 := by simp [normSq]

lemma normSq_shift (k : Mode) (i : Fin 4) :
    normSq (k + Pi.single i 1) ≤ 2 * normSq k + 2 := by
  have h : ∀ l : Fin 4, ((k + Pi.single i 1 : Mode) l : ℝ) ^ 2 ≤
      2 * (k l : ℝ) ^ 2 + 2 * (if l = i then 1 else 0) := by
    intro l
    by_cases hl : l = i
    · subst hl
      simp only [Pi.add_apply, Pi.single_eq_same, Int.cast_add, Int.cast_one, if_true]
      nlinarith [sq_nonneg ((k l : ℝ) - 1)]
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hl, add_zero, if_neg hl]
      nlinarith [sq_nonneg (k l : ℝ)]
  calc normSq (k + Pi.single i 1)
      ≤ ∑ l : Fin 4, (2 * (k l : ℝ) ^ 2 + 2 * (if l = i then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun l _ => h l
    _ = 2 * normSq k + 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        simp [normSq]

lemma combination {m g : ℝ} (hm : 0 < m) {w : ℕ → Mode → ℝ} (hw : IsRegulator w)
    (Θ : Matrix (Fin 4) (Fin 4) ℝ) (p : Mode) (n : ℕ) :
    3 * selfEnergy Θ m g w n 0 - 4 * selfEnergy Θ m g w n p + selfEnergy Θ m g w n (p + p) =
      g * ∑' k : Mode, w n k *
        (2 * (1 - Real.cos (braid Θ k p)) ^ 2 / (normSq k + m ^ 2)) := by
  have S : ∀ q, Summable (fun k : Mode =>
      w n k * ((2 + Real.cos (braid Θ k q)) / (normSq k + m ^ 2))) := fun q =>
    summ hw n _ _ fun k => term_bound hm _ k
  have H := (((S 0).hasSum.mul_left 3).sub ((S p).hasSum.mul_left 4)).add (S (p + p)).hasSum
  unfold selfEnergy
  have E : ∀ k : Mode, w n k * (2 * (1 - Real.cos (braid Θ k p)) ^ 2 / (normSq k + m ^ 2)) =
      3 * (w n k * ((2 + Real.cos (braid Θ k 0)) / (normSq k + m ^ 2)))
      - 4 * (w n k * ((2 + Real.cos (braid Θ k p)) / (normSq k + m ^ 2)))
      + w n k * ((2 + Real.cos (braid Θ k (p + p))) / (normSq k + m ^ 2)) := by
    intro k
    rw [braid_zero, braid_add_right, ← two_mul, Real.cos_two_mul, Real.cos_zero]
    ring
  rw [tsum_congr E, H.tsum_eq]
  ring

theorem hard {Θ : Matrix (Fin 4) (Fin 4) ℝ} {m g : ℝ} (hm : 0 < m) (hg : 0 < g)
    {w : ℕ → Mode → ℝ} (hw : IsRegulator w) (hR : OneLoopRenormalizable Θ m g w)
    (i j : Fin 4) : ∃ z : ℤ, Θ i j = z := by
  by_contra hz
  push Not at hz
  obtain ⟨δm, δZ, h⟩ := hR
  set p : Mode := Pi.single j 1 with hp
  obtain ⟨Γ0, h0⟩ := h 0
  obtain ⟨Γ1, h1⟩ := h p
  obtain ⟨Γ2, h2⟩ := h (p + p)
  have hT := ((h0.const_mul 3).sub (h1.const_mul 4)).add h2
  set a : Mode → ℝ := fun k => 2 * (1 - Real.cos (braid Θ k p)) ^ 2 / (normSq k + m ^ 2) with ha
  have hT' : Tendsto (fun n => g * ∑' k : Mode, w n k * a k) atTop
      (𝓝 (3 * Γ0 - 4 * Γ1 + Γ2)) := by
    refine hT.congr fun n => ?_
    rw [ha, ← combination hm hw Θ p n, normSq_double, normSq_zero]
    ring
  have hm2 : 0 < m ^ 2 := by positivity
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    have := normSq_nonneg k
    simp only [ha]
    positivity
  have hab : ∀ k, |a k| ≤ 8 / m ^ 2 := by
    intro k
    rw [abs_of_nonneg (ha0 k)]
    have h1 := Real.neg_one_le_cos (braid Θ k p)
    have h2 := Real.cos_le_one (braid Θ k p)
    have h3 := normSq_nonneg k
    refine div_le_div₀ (by norm_num) ?_ hm2 (by linarith)
    nlinarith
  have hsum : Summable a := by
    refine summable_of_sum_le ha0 (c := (3 * Γ0 - 4 * Γ1 + Γ2) / g) fun s => ?_
    rw [le_div_iff₀ hg, mul_comm]
    have hl : Tendsto (fun n => g * ∑ k ∈ s, w n k * a k) atTop (𝓝 (g * ∑ k ∈ s, 1 * a k)) :=
      (tendsto_finsetSum s fun k _ => (hw.tendsto_one k).mul_const (a k)).const_mul g
    simp only [one_mul] at hl
    refine le_of_tendsto_of_tendsto' hl hT' fun n => ?_
    exact mul_le_mul_of_nonneg_left ((summ hw n a _ hab).sum_le_tsum s
      fun k _ => mul_nonneg (hw.nonneg n k) (ha0 k)) hg.le
  set e : Mode := Pi.single i 1 with he
  have hshift : Summable (fun k : Mode => a (k + e)) := (Equiv.addRight e).summable_iff.mpr hsum
  have hs0 : Real.sin (2 * Real.pi * Θ i j / 2) ≠ 0 := by
    rw [show 2 * Real.pi * Θ i j / 2 = Real.pi * Θ i j by ring]
    intro h
    obtain ⟨z, hz'⟩ := Real.sin_eq_zero_iff.mp h
    apply hz z
    have := Real.pi_ne_zero
    field_simp at hz'
    linarith
  set c : ℝ := (Real.sin (2 * Real.pi * Θ i j / 2) ^ 2) ^ 2 / 2 with hc
  have hc0 : 0 < c := by positivity
  apply not_summable (2 + m ^ 2) (by positivity)
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    ((hsum.add hshift).mul_left (1 / (2 * c)))
  · have := normSq_nonneg k
    positivity
  · have hk := normSq_nonneg k
    have hk' := normSq_nonneg (k + e)
    have hsh := normSq_shift k i
    have ht := trig (braid Θ k p) (2 * Real.pi * Θ i j)
    have hb : braid Θ (k + e) p = braid Θ k p + 2 * Real.pi * Θ i j := by
      rw [braid_add_left, he, hp, braid_single]
    have hD : 0 < 2 * normSq k + (2 + m ^ 2) := by positivity
    have l1 : 2 * (1 - Real.cos (braid Θ k p)) ^ 2 / (2 * normSq k + (2 + m ^ 2)) ≤ a k := by
      simp only [ha]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have l2 : 2 * (1 - Real.cos (braid Θ k p + 2 * Real.pi * Θ i j)) ^ 2 /
        (2 * normSq k + (2 + m ^ 2)) ≤ a (k + e) := by
      simp only [ha, hb]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have l3 : 2 * c / (2 * normSq k + (2 + m ^ 2)) ≤ a k + a (k + e) := by
      refine le_trans ?_ (add_le_add l1 l2)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hD.le
    calc 1 / (2 * normSq k + (2 + m ^ 2))
        = 1 / (2 * c) * (2 * c / (2 * normSq k + (2 + m ^ 2))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left l3 (by positivity)

theorem easy {Θ : Matrix (Fin 4) (Fin 4) ℝ} {m g : ℝ} {w : ℕ → Mode → ℝ}
    (hZ : ∀ i j, ∃ z : ℤ, Θ i j = z) : OneLoopRenormalizable Θ m g w := by
  choose z hz using hZ
  have hcos : ∀ k p, Real.cos (braid Θ k p) = 1 := by
    intro k p
    have : braid Θ k p = ((∑ i, ∑ j, k i * z i j * p j : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [braid, hz]
      push_cast
      ring
    rw [this, Real.cos_int_mul_two_pi]
  refine ⟨fun n => - selfEnergy Θ m g w n 0, fun _ => 0, fun p => ⟨normSq p + m ^ 2, ?_⟩⟩
  refine tendsto_const_nhds.congr fun n => ?_
  have : selfEnergy Θ m g w n p = selfEnergy Θ m g w n 0 := by
    simp only [selfEnergy, hcos]
  rw [this]
  ring

end OMA.S_mo_254063

theorem OMA.solution : type_of% @OMA.S_mo_254063.main := by
  intro Θ _ m g hm hg w hw
  exact ⟨fun h i j => OMA.S_mo_254063.hard hm hg hw h i j, OMA.S_mo_254063.easy⟩
