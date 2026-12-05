import OMAStatements.S_mo_226616
open OMA.S_mo_226616
open scoped RealInnerProductSpace
open Finset

lemma mo_checks {P : Finset (Finset Point)} {a : Point} (ha : a ≠ 0) :
    fits P a → checks P a := by
  intro h B hB
  obtain ⟨⟨t, ht⟩, ho⟩ := h B hB
  refine ⟨?_, ho⟩
  have hn : ⟪a, a⟫ ≠ 0 := by simpa using ha
  rw [ht, real_inner_smul_right, mul_div_cancel_right₀ _ hn]

lemma mo_fits {P : Finset (Finset Point)} {a : Point} :
    checks P a → fits P a := by
  intro h B hB
  exact ⟨⟨_, (h B hB).1⟩, (h B hB).2⟩

lemma mo_scale {P : Finset (Finset Point)} {a : Point} (h : fits P a)
    {t : ℝ} (ht : t ≠ 0) : fits P (t • a) := by
  intro B hB
  obtain ⟨⟨s, hs⟩, ho⟩ := h B hB
  refine ⟨⟨s / t, ?_⟩, ?_⟩
  · rw [smul_smul, div_mul_cancel₀ _ ht, ← hs]
  · intro x hx
    rw [real_inner_smul_left, ho x hx, mul_zero]

lemma mo_block_subset {X : Finset Point} {P : Finset (Finset Point)}
    (h : cover X P) {B : Finset Point} (hB : B ∈ P) : B ⊆ X := by
  intro x hx
  rw [← h.1]
  exact mem_biUnion.mpr ⟨B, hB, hx⟩

set_option maxHeartbeats 1500000 in
lemma mo_zero_axis {X : Finset Point} {P : Finset (Finset Point)}
    (hc : cover X P) (hz : ∀ B ∈ P, center B = 0) :
    (∃ a : Point, a ≠ 0 ∧ fits P a) ↔ Submodule.span ℝ (X : Set Point) ≠ ⊤ := by
  let S := Submodule.span ℝ (X : Set Point)
  have he : ∀ a : Point, fits P a ↔ a ∈ Sᗮ := by
    intro a
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hf x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        have hx' : x ∈ P.biUnion id := by rw [hc.1]; exact hx
        obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx'
        have hh := (hf B hB).2 x hxB
        rw [hz B hB, sub_zero] at hh
        simpa [real_inner_comm] using hh
      | zero => simp
      | add x y _ _ hx hy => simp [inner_add_left, hx, hy]
      | smul t x _ hx => simp [real_inner_smul_left, hx]
    · intro ha B hB
      rw [hz B hB]
      refine ⟨⟨0, by simp⟩, ?_⟩
      intro x hx
      rw [sub_zero, real_inner_comm]
      exact ha x (Submodule.subset_span (mo_block_subset hc hB hx))
  simp_rw [he]
  change (∃ a : Point, a ≠ 0 ∧ a ∈ Sᗮ) ↔ S ≠ ⊤
  constructor
  · rintro ⟨a, ha, hm⟩ htop
    rw [htop] at hm
    exact ha (by simpa using hm)
  · intro hS
    have hh : Sᗮ ≠ ⊥ := by
      intro hh
      apply hS
      first
      | exact Submodule.orthogonal_eq_bot_iff.mp hh
      | have ho := congrArg (fun T : Submodule ℝ Point => Tᗮ) hh
        simpa [Submodule.orthogonal_orthogonal] using ho
      | exact?
    obtain ⟨a, ha, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hh
    exact ⟨a, hn, ha⟩

lemma mo_test (X : Finset Point) : (∃ a, axis X a) ↔ finiteTest X := by
  classical
  constructor
  · rintro ⟨a, ha, P, hc, hf⟩
    refine ⟨P, mem_powerset.mpr (fun B hB => mem_powerset.mpr (mo_block_subset hc hB)), hc, ?_⟩
    by_cases hz : ∀ B ∈ P, center B = 0
    · exact Or.inr ⟨hz, (mo_zero_axis hc hz).mp ⟨a, ha, hf⟩⟩
    · push Not at hz
      obtain ⟨B, hB, hn⟩ := hz
      obtain ⟨t, ht⟩ := (hf B hB).1
      have ht' : t ≠ 0 := by rintro rfl; simp [ht] at hn
      exact Or.inl ⟨B, hB, hn, mo_checks hn (ht ▸ mo_scale hf ht')⟩
  · rintro ⟨P, _, hc, h⟩
    rcases h with ⟨B, _, hn, hh⟩ | ⟨hz, hs⟩
    · exact ⟨center B, hn, P, hc, mo_fits hh⟩
    · obtain ⟨a, ha, hf⟩ := (mo_zero_axis hc hz).mpr hs
      exact ⟨a, ha, P, hc, hf⟩

lemma mo_sum (X : Finset Point) (a : Point) (h : axis X a) :
    along a (∑ x ∈ X, x) := by
  classical
  obtain ⟨_, P, hc, hf⟩ := h
  have hb (B : Finset Point) (hB : B ∈ P) : along a (∑ x ∈ B, x) := by
    obtain ⟨t, ht⟩ := (hf B hB).1
    have hcard : (B.card : ℝ) ≠ 0 := by
      have hr := hc.2.2 B hB
      unfold regular at hr
      rcases hr with h | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> norm_num
    refine ⟨(B.card : ℝ) * t, ?_⟩
    rw [← smul_smul, ← ht, center, smul_smul, mul_inv_cancel₀ hcard, one_smul]
  rw [← hc.1, sum_biUnion hc.2.1]
  choose t ht using hb
  have hh : ∃ f : Finset Point → ℝ, ∀ B ∈ P, (∑ x ∈ B, x) = f B • a := by
    exact ⟨fun B => if hB : B ∈ P then t B hB else 0, by
      intro B hB
      simpa [hB] using ht B hB⟩
  obtain ⟨f, hf'⟩ := hh
  exact ⟨∑ B ∈ P, f B, by rw [sum_smul]; exact sum_congr rfl hf'⟩

lemma mo_mean (n : ℕ) (hn : n ≠ 0) (p q : Fin n → Point) (ε : ℝ)
    (h : ∀ i, ‖p i - q i‖ ≤ ε) :
    ‖mean p - mean q‖ ≤ ε ∧
      ∀ u : Point, ‖u‖ = 1 → ⟪u, mean p⟫ = 0 → |⟪u, mean q⟫| ≤ ε := by
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hm : ‖mean p - mean q‖ ≤ ε := by
    rw [mean, mean, ← smul_sub, ← sum_sub_distrib, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp)]
    calc
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖p i - q i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hp.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, ε :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (inv_nonneg.mpr hp.le)
      _ = ε := by simp [← mul_assoc, inv_mul_cancel₀ hp.ne']
  refine ⟨hm, ?_⟩
  intro u hu ho
  have hi := abs_real_inner_le_norm u (mean p - mean q)
  rw [inner_sub_right, ho, zero_sub, abs_neg, hu, one_mul] at hi
  exact hi.trans hm

lemma mo_proj_dot (n u v : Point) (hn : rdot n n = 1) :
    rdot (proj n u) (proj n v) = rdot u v - rdot u n * rdot v n := by
  unfold proj rdot at *
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hn]
  rw [real_inner_comm n v]
  ring

lemma mo_proj_sub (n p q : Point) : proj n p - proj n q = proj n (p - q) := by
  simp only [proj, rdot, inner_sub_left, sub_smul]
  abel

lemma mo_proj_dist (n p q : Point) (hn : rdot n n = 1) :
    sqdist (proj n p) (proj n q) = sqdist p q - (rdot p n - rdot q n)^2 := by
  unfold sqdist
  rw [mo_proj_sub, mo_proj_dot _ _ _ hn, pow_two]
  simp only [rdot, inner_sub_left]

lemma mo_triangle (n p q r : Point) (hn : rdot n n = 1) (he : equilateral p q r) :
    equilateral (proj n p) (proj n q) (proj n r) ↔
      rdot p n = rdot q n ∧ rdot q n = rdot r n := by
  unfold equilateral at *
  simp only [mo_proj_dist _ _ _ hn]
  constructor
  · rintro ⟨h₁, h₂⟩
    have h₃ : (rdot p n - rdot q n)^2 = (rdot q n - rdot r n)^2 := by linarith [he.1]
    have h₄ : (rdot q n - rdot r n)^2 = (rdot r n - rdot p n)^2 := by linarith [he.2]
    have split_sq (a b : ℝ) (h : a^2 = b^2) : a = b ∨ a = -b := by
      have hh : (a - b) * (a + b) = 0 := by nlinarith
      rcases mul_eq_zero.mp hh with h | h
      · left; linarith
      · right; linarith
    rcases split_sq _ _ h₃ with hs | hs <;> rcases split_sq _ _ h₄ with ht | ht <;>
      constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    simp [h₁, h₂, he.1, he.2]

lemma mo_square (n u v : Point) (hn : rdot n n = 1)
    (he : rdot u u = rdot v v) (ho : rdot u v = 0) :
    (rdot (proj n u) (proj n u) = rdot (proj n v) (proj n v) ∧
      rdot (proj n u) (proj n v) = 0) ↔ rdot u n = 0 ∧ rdot v n = 0 := by
  simp only [mo_proj_dot _ _ _ hn, he, ho]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hh : rdot u n * rdot v n = 0 := by linarith
    rcases mul_eq_zero.mp hh with h | h
    · exact ⟨h, by rw [h, zero_mul] at h₁; nlinarith⟩
    · exact ⟨by rw [h, zero_mul] at h₁; nlinarith, h⟩
  · rintro ⟨h₁, h₂⟩
    simp [h₁, h₂]

theorem OMA.solution : type_of% @OMA.S_mo_226616.main := by
  refine ⟨mo_test, mo_sum, ?_, mo_mean, mo_triangle, mo_square⟩
  intro X a b ha hb hn
  obtain ⟨s, hs⟩ := mo_sum X a ha
  obtain ⟨t, ht⟩ := mo_sum X b hb
  have ht' : t ≠ 0 := by rintro rfl; simp [ht] at hn
  refine ⟨t⁻¹ * s, ?_⟩
  rw [← smul_smul, ← hs, ht, smul_smul, inv_mul_cancel₀ ht', one_smul]
