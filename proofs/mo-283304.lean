import OMAStatements.S_mo_283304

namespace OMA.S_mo_283304.Proof

private lemma cos_arccos_div_two {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q ≤ 1) :
    Real.cos (Real.arccos q / 2) = Real.sqrt ((1 + q) / 2) := by
  have hpi : Real.arccos q / 2 ≤ Real.pi / 2 := by linarith [Real.arccos_le_pi q]
  have hcos : 0 ≤ Real.cos (Real.arccos q / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, Real.arccos_nonneg q], hpi⟩
  have hsq : Real.cos (Real.arccos q / 2) ^ 2 = (1 + q) / 2 := by
    have h1 := Real.cos_two_mul (Real.arccos q / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_arccos hq1 hq2] at h1
    linarith
  rw [← hsq, Real.sqrt_sq hcos]

private lemma sin_arccos_div_two {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q ≤ 1) :
    Real.sin (Real.arccos q / 2) = Real.sqrt ((1 - q) / 2) := by
  have h0 : 0 ≤ Real.arccos q / 2 := by linarith [Real.arccos_nonneg q]
  have hpi : Real.arccos q / 2 ≤ Real.pi := by linarith [Real.arccos_le_pi q, Real.pi_pos]
  have hsin : 0 ≤ Real.sin (Real.arccos q / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
  have hsq : Real.sin (Real.arccos q / 2) ^ 2 = (1 - q) / 2 := by
    have h1 := Real.cos_two_mul_eq_one_sub (Real.arccos q / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_arccos hq1 hq2] at h1
    linarith
  rw [← hsq, Real.sqrt_sq hsin]

private lemma totalAngle_nonneg (qs : List ℝ) : 0 ≤ totalAngle qs := by
  unfold totalAngle
  exact List.sum_nonneg (fun x hx => by
    rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
    exact Real.arccos_nonneg q)

private lemma rotation_spec : ∀ (qs : List ℝ), (∀ q ∈ qs, -1 ≤ q ∧ q ≤ 1) →
    (rotation qs).1 = Real.cos (totalAngle qs / 2) ∧
    (rotation qs).2.1 = Real.sin (totalAngle qs / 2) ∧
    ((rotation qs).2.2 ↔ totalAngle qs ≤ 2 * Real.pi)
  | [], _ => by
    simp [rotation, totalAngle, Real.pi_nonneg]
  | q :: qs, hq => by
    have hq0 := hq q (by simp)
    have hqs := rotation_spec qs (fun x hx => hq x (by simp [hx]))
    rcases hqs with ⟨hx, hy, hvalid⟩
    have hc := cos_arccos_div_two hq0.1 hq0.2
    have hs := sin_arccos_div_two hq0.1 hq0.2
    have hS0 : 0 ≤ totalAngle qs := totalAngle_nonneg qs
    have hθ0 : 0 ≤ Real.arccos q := Real.arccos_nonneg q
    have hθpi : Real.arccos q ≤ Real.pi := Real.arccos_le_pi q
    have htot : totalAngle (q :: qs) = Real.arccos q + totalAngle qs := by
      simp [totalAngle]
    dsimp [rotation]
    rw [hx, hy, ← hc, ← hs]
    refine ⟨?_, ?_, ?_⟩
    · rw [← Real.cos_add, htot, add_div]
    · rw [← Real.sin_add, htot, add_div]
    · rw [hvalid, htot, ← Real.sin_add, ← add_div]
      constructor
      · rintro ⟨hS2, hsin⟩
        by_contra hgt
        rw [not_le] at hgt
        have h1 : 0 < (Real.arccos q + totalAngle qs) / 2 - Real.pi := by linarith
        have h2 : (Real.arccos q + totalAngle qs) / 2 - Real.pi < Real.pi := by
          linarith [Real.pi_pos]
        have hpos : 0 < Real.sin ((Real.arccos q + totalAngle qs) / 2 - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi h1 h2
        rw [Real.sin_sub_pi] at hpos
        linarith
      · intro hle
        refine ⟨by linarith, ?_⟩
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

private lemma cornerCos_mem {n m : ℕ} (P : Subdivision n m) (h : Fin n → ℝ)
    (v : Fin n) (jk : Fin n × Fin n) :
    -1 ≤ cornerCos P h v jk ∧ cornerCos P h v jk ≤ 1 := by
  unfold cornerCos
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

end OMA.S_mo_283304.Proof

theorem OMA.solution : type_of% @OMA.S_mo_283304.main := by
  intro n m P k hk
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hcap, hv⟩
    refine ⟨h, hcap, fun v hbv => ?_⟩
    have hspec := OMA.S_mo_283304.Proof.rotation_spec
      ((P.corners v).map (OMA.S_mo_283304.cornerCos P h v))
      (fun q hq => by
        rcases List.mem_map.mp hq with ⟨jk, _, rfl⟩
        exact OMA.S_mo_283304.Proof.cornerCos_mem P h v jk)
    have hkv := hv v hbv
    have hkb := hk v hbv
    dsimp only
    rw [hspec.2.2, hspec.1]
    refine ⟨by linarith, ?_⟩
    have heq : OMA.S_mo_283304.totalAngle ((P.corners v).map (OMA.S_mo_283304.cornerCos P h v)) / 2 =
        Real.pi - k v / 2 := by linarith
    rw [heq, Real.cos_pi_sub]
  · rintro ⟨h, hcap, hv⟩
    refine ⟨h, hcap, fun v hbv => ?_⟩
    have hspec := OMA.S_mo_283304.Proof.rotation_spec
      ((P.corners v).map (OMA.S_mo_283304.cornerCos P h v))
      (fun q hq => by
        rcases List.mem_map.mp hq with ⟨jk, _, rfl⟩
        exact OMA.S_mo_283304.Proof.cornerCos_mem P h v jk)
    obtain ⟨hr1, hr2⟩ := hv v hbv
    rw [hspec.2.2] at hr1
    rw [hspec.1] at hr2
    have hkb := hk v hbv
    have hS0 := OMA.S_mo_283304.Proof.totalAngle_nonneg
      ((P.corners v).map (OMA.S_mo_283304.cornerCos P h v))
    have hcos : Real.cos (OMA.S_mo_283304.totalAngle
        ((P.corners v).map (OMA.S_mo_283304.cornerCos P h v)) / 2) =
        Real.cos (Real.pi - k v / 2) := by
      rw [hr2, Real.cos_pi_sub]
    have hinj := Real.strictAntiOn_cos.injOn
      ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩
      hcos
    linarith
