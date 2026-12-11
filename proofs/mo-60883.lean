import OMAStatements.S_mo_60883

namespace OMA.S_mo_60883_Helper

open TopologicalSpace
open scoped Manifold ContDiff
open OMA.S_mo_60883

private lemma centeredCoordinates_ne_zero {d : ℕ} {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [ChartedSpace (ℂ × ℂ) N]
    (p : N) (f : M → N) (hf : SmoothIntoComplexSurface (d := d) f)
    (hfree : TensorPullbackLocallyFree p f hf)
    (x : chartPreimage p f hf.1) :
    centeredCoordinates p f x ≠ 0 := by
  let U := chartPreimage p f hf.1
  let g := smoothCenteredCoordinates p f hf
  let R := SmoothComplexGerms (d := d) (x : M)
  let a : R := smoothGerm U x (firstCoordinate U g)
  let b : R := smoothGerm U x (secondCoordinate U g)
  obtain ⟨e⟩ := hfree x
  let ev : R →+* ℂ := smoothSheafCommRing.eval (realModel d) 𝓘(ℝ, ℂ) M ℂ (x : M)
  have ha : ev a = (centeredCoordinates p f x).1 :=
    smoothSheafCommRing.eval_germ U x.1 x.2 (firstCoordinate U g)
  have hb : ev b = (centeredCoordinates p f x).2 :=
    smoothSheafCommRing.eval_germ U x.1 x.2 (secondCoordinate U g)
  intro h0
  rw [h0] at ha hb
  simp only [Prod.fst_zero, Prod.snd_zero] at ha hb
  let q : R × R →ₗ[R] PullbackIdealStalk a b :=
    Submodule.mkQ (Submodule.span R ({(-b, a)} : Set (R × R)))
  obtain ⟨⟨r₀, s₀⟩, hr₀⟩ := Submodule.mkQ_surjective _ (e.symm 1)
  have key : ∀ r s : R, ∃ t : R, ev r = ev t * ev r₀ ∧ ev s = ev t * ev s₀ := by
    intro r s
    let t : R := e (q (r, s))
    refine ⟨t, ?_⟩
    have hq : q (r, s) = q (t * r₀, t * s₀) := by
      apply e.injective
      calc
        e (q (r, s)) = t := rfl
        _ = t • (1 : R) := by simp
        _ = t • e (e.symm 1) := by simp
        _ = e (t • q (r₀, s₀)) := by rw [← map_smul, hr₀]
        _ = e (q (t * r₀, t * s₀)) := by
          rw [← map_smul]
          rfl
    have hmem : (r, s) - (t * r₀, t * s₀) ∈ Submodule.span R ({(-b, a)} : Set (R × R)) :=
      (Submodule.Quotient.eq _).mp hq
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have h1 := congr_arg (fun z : R × R => ev z.1) hc
    have h2 := congr_arg (fun z : R × R => ev z.2) hc
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub,
      map_mul, map_neg, ha, hb, mul_zero, neg_zero, map_sub] at h1 h2
    exact ⟨sub_eq_zero.mp h1.symm, sub_eq_zero.mp h2.symm⟩
  obtain ⟨t₁, h1a, h1b⟩ := key 1 0
  obtain ⟨t₂, h2a, h2b⟩ := key 0 1
  simp only [map_one, map_zero] at h1a h1b h2a h2b
  have absurd : (1 : ℂ) = 0 := by
    calc
      (1 : ℂ) = (ev t₁ * ev r₀) * (ev t₂ * ev s₀) := by rw [← h1a, ← h2b, mul_one]
      _ = (ev t₁ * ev s₀) * (ev t₂ * ev r₀) := by ring
      _ = 0 * 0 := by rw [← h1b, ← h2a]
      _ = 0 := by ring
  exact one_ne_zero absurd

end OMA.S_mo_60883_Helper

theorem OMA.solution : type_of% @OMA.S_mo_60883.main := by
  intro d M N _ _ _ _ _ _ _ _ _ _ p f hf hfree
  let U := OMA.S_mo_60883.chartPreimage p f hf.1
  refine ⟨fun x => Submodule.span ℂ {OMA.S_mo_60883.centeredCoordinates p f x.1}, ?_, ?_⟩
  · intro x
    exact Submodule.mem_span_singleton_self _
  · intro x
    refine ⟨(⊤ : TopologicalSpace.Opens U), trivial, ?_, ?_⟩
    · exact ⟨fun y => OMA.S_mo_60883.centeredCoordinates p f y.1.1,
        (OMA.S_mo_60883.smoothCenteredCoordinates p f hf).contMDiff.comp contMDiff_subtype_val⟩
    · intro y
      exact ⟨OMA.S_mo_60883_Helper.centeredCoordinates_ne_zero p f hf hfree y.1, rfl⟩
