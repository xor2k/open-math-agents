import OMAStatements.S_mo_257489
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_257489.MO257489 Topology

theorem key (B : Type) [TopologicalSpace B] [T2Space B] (h : ChordCondition B) :
    Nonempty (B ≃ₜ Quotient antipodal) := by
  obtain ⟨K, hK, hc, h0, p, hp, hs, hne, hl⟩ := h
  have hn : K ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp h0
  have hpos : ∀ x : E, x ≠ 0 → 0 < gauge K x := fun x hx =>
    (gauge_pos (absorbent_nhds_zero hn)
      ((NormedSpace.isVonNBounded_iff ℝ).2 hK.isBounded)).2 hx
  have hfr : ∀ x : E, gauge K x = 1 ↔ x ∈ frontier K := fun x =>
    gauge_eq_one_iff_mem_frontier hc hn
  have hS0 : ∀ x : S, (x : E) ≠ 0 := fun x hx => by
    have := mem_sphere_zero_iff_norm.mp x.2
    rw [hx, norm_zero] at this
    exact zero_ne_one this
  have hSp : ∀ x : S, 0 < gauge K (x : E) := fun x => hpos _ (hS0 x)
  have hsm : ∀ (c : ℝ) (x : E), 0 ≤ c → gauge K (c • x) = c * gauge K x := fun c x h => by
    rw [gauge_smul_of_nonneg h, smul_eq_mul]
  let f : S → frontier K := fun x => ⟨(gauge K (x : E))⁻¹ • (x : E), (hfr _).1 (by
    rw [hsm _ _ (inv_nonneg.2 (hSp x).le), inv_mul_cancel₀ (hSp x).ne'])⟩
  have hfv : ∀ x : S, (f x : E) = (gauge K (x : E))⁻¹ • (x : E) := fun _ => rfl
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact (((continuous_gauge hc hn).comp continuous_subtype_val).inv₀
      (fun x => (hSp x).ne')).smul continuous_subtype_val
  -- a frontier point which is a positive multiple of a sphere point is its image
  have huniq : ∀ (x : S) (z : frontier K) (c : ℝ), 0 ≤ c → (z : E) = c • (x : E) → f x = z := by
    intro x z c hc0 hz
    have h1 := (hfr _).2 z.2
    rw [hz, hsm _ _ hc0] at h1
    apply Subtype.ext
    rw [hfv, hz, eq_inv_of_mul_eq_one_left h1]
  have hsurj : Function.Surjective (p ∘ f) := by
    intro b
    obtain ⟨z, rfl⟩ := hs b
    have hz0 : (z : E) ≠ 0 := fun h => by
      have := (hfr _).2 z.2
      rw [h, gauge_zero] at this
      exact zero_ne_one this
    have hzn : ‖(z : E)‖ ≠ 0 := norm_ne_zero_iff.2 hz0
    refine ⟨⟨‖(z : E)‖⁻¹ • (z : E), ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn]
    · exact congrArg p (huniq _ z ‖(z : E)‖ (norm_nonneg _)
        (by simp only [smul_smul, mul_inv_cancel₀ hzn, one_smul]))
  have hrel : ∀ x y : S, antipodal.r x y ↔ p (f x) = p (f y) := by
    intro x y
    constructor
    · rintro (rfl | h)
      · rfl
      · obtain ⟨w, hw, hpw⟩ := hne (f x)
        obtain ⟨t, ht⟩ := hl _ _ hpw
        have hg := inv_pos.2 (hSp x)
        rw [hfv, smul_smul] at ht
        have ht0 : t < 0 := by
          by_contra h'
          exact hw (huniq x w _ (mul_nonneg (not_lt.1 h') hg.le) ht)
        rw [hpw, huniq y w (-(t * (gauge K (x : E))⁻¹))
          (neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg ht0.le hg.le))
          (by rw [ht, h, smul_neg, neg_smul, neg_neg])]
    · intro h
      obtain ⟨t, ht⟩ := hl _ _ h
      rw [hfv, hfv, smul_smul] at ht
      have hy : (y : E) = (gauge K (y : E) * (t * (gauge K (x : E))⁻¹)) • (x : E) := by
        rw [mul_smul, ← ht, smul_smul, mul_inv_cancel₀ (hSp y).ne', one_smul]
      generalize gauge K (y : E) * (t * (gauge K (x : E))⁻¹) = s at hy
      have hn1 := mem_sphere_zero_iff_norm.mp y.2
      rw [hy, norm_smul, mem_sphere_zero_iff_norm.mp x.2, mul_one, Real.norm_eq_abs] at hn1
      rcases (abs_eq zero_le_one).1 hn1 with rfl | rfl
      · left; exact Subtype.ext (by rw [hy, one_smul])
      · right; rw [hy, neg_one_smul]
  let g : Quotient antipodal → B := Quotient.lift (p ∘ f) (fun x y h => (hrel x y).1 h)
  have hg : Continuous g := (hp.comp hf).quotient_lift _
  have hb : Function.Bijective g := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b (fun x y h => Quotient.sound ((hrel x y).2 h))
    · intro b
      obtain ⟨x, hx⟩ := hsurj b
      exact ⟨Quotient.mk _ x, hx⟩
  have : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have : CompactSpace (Quotient antipodal) := Quotient.compactSpace
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hb) hg).symm⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_257489.main := by
  intro M _ _ _ _ h
  exact OMA_Helpers.key _ h
