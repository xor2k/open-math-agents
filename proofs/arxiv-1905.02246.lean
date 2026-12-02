import OMAStatements.S_arxiv_1905_02246
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_02246.main := by
  intro D L _ _ ι hc σ ⟨x1, hx1⟩ hz
  obtain ⟨z, hzdef⟩ : ∃ z : L → D, ∀ x, z x = ι (x⁻¹ * σ x) := ⟨_, fun _ => rfl⟩
  have zc : ∀ x, z x ∈ Subring.center D := by
    intro x
    rw [hzdef]
    by_cases h : x = 0
    · simp [h]
    · exact hz x h
  have hσ : ∀ x : L, ι (σ x) = ι x * z x := by
    intro x
    rw [hzdef]
    by_cases h : x = 0
    · simp [h]
    · rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  have z1 : z 1 = 1 := by
    have := hσ 1
    simpa using this.symm
  have lemA : ∀ u v : L, u ≠ 0 → (¬ ∃ w ∈ Subring.center D, ι v = ι u * w) →
      z u = z (u + v) ∧ z v = z (u + v) := by
    intro u v hu hnot
    have e : ι u * (z (u + v) - z u) = ι v * (z v - z (u + v)) := by
      have h1 := hσ (u + v)
      rw [map_add, map_add, map_add, hσ u, hσ v, add_mul] at h1
      rw [mul_sub, mul_sub]
      rw [sub_eq_sub_iff_add_eq_add, add_comm (ι v * z v) (ι u * z u)]
      exact h1.symm
    by_cases hq : z v - z (u + v) = 0
    · rw [hq, mul_zero] at e
      have hp : z (u + v) - z u = 0 := by
        rcases mul_eq_zero.mp e with h | h
        · exact absurd (by simpa using h) hu
        · exact h
      constructor
      · exact (sub_eq_zero.mp hp).symm
      · exact sub_eq_zero.mp hq
    · exfalso
      apply hnot
      have hqc : z v - z (u + v) ∈ Subring.center D := Subring.sub_mem _ (zc v) (zc _)
      have hpc : z (u + v) - z u ∈ Subring.center D := Subring.sub_mem _ (zc _) (zc u)
      refine ⟨(z (u + v) - z u) * (z v - z (u + v))⁻¹, ?_, ?_⟩
      · refine Subring.mul_mem _ hpc ?_
        rw [Subring.mem_center_iff] at hqc ⊢
        intro g
        exact ((Commute.inv_left₀ (hqc g).symm)).eq.symm
      · rw [← mul_assoc, e, mul_assoc, mul_inv_cancel₀ hq, mul_one]
  have allc : ∀ x : L, ι x ∈ Subring.center D := by
    by_contra hne
    push Not at hne
    obtain ⟨x0, hx0⟩ := hne
    have zx0 : z x0 = 1 := by
      have := lemA 1 x0 one_ne_zero (by
        rintro ⟨w, hw, h⟩
        rw [map_one, one_mul] at h
        exact hx0 (h ▸ hw))
      obtain ⟨h1, h2⟩ := this
      rw [z1] at h1
      rw [h2, ← h1]
    have zall : ∀ y : L, y ≠ 0 → z y = 1 := by
      intro y hy
      by_cases hyc : ι y ∈ Subring.center D
      · have := lemA y x0 hy (by
          rintro ⟨w, hw, h⟩
          exact hx0 (h ▸ Subring.mul_mem _ hyc hw))
        rw [this.1, ← this.2, zx0]
      · have := lemA 1 y one_ne_zero (by
          rintro ⟨w, hw, h⟩
          rw [map_one, one_mul] at h
          exact hyc (h ▸ hw))
        rw [this.2, ← this.1, z1]
    apply hx1
    by_cases h0 : x1 = 0
    · simp [h0]
    · have := hσ x1
      rw [zall x1 h0, mul_one] at this
      exact ι.injective this
  intro a b
  obtain ⟨x, rfl⟩ := hc a (fun x => Subring.mem_center_iff.mp (allc x) a)
  exact (Subring.mem_center_iff.mp (allc x) b).symm
