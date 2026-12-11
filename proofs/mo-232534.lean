import OMAStatements.S_mo_232534
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace OMA.S_mo_232534.SolutionHelpers

private theorem part1 (r : ℕ) :
    (∀ a : ℝ → Fin r → ℝ, IsBundleMorphism (pathBundleMorphism a)) ∧
    (∀ a : ℝ → Fin r → ℝ, ∀ t : ℝ, pathBundleMorphism a t 1 = a t) ∧
    (∀ Φ : ℝ → ℝ → Fin r → ℝ, IsBundleMorphism Φ →
      pathBundleMorphism (fun t => Φ t 1) = Φ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    refine ⟨fun t v₁ v₂ => ?_, fun t c v => ?_⟩
    · ext α
      simp [pathBundleMorphism, add_mul]
    · ext α
      simp [pathBundleMorphism, mul_assoc]
  · intro a t
    ext α
    simp [pathBundleMorphism]
  · intro Φ hΦ
    ext t v α
    have h := congr_fun (hΦ.2 t v 1) α
    simpa [pathBundleMorphism] using h.symm

private theorem part2 (n r : ℕ) (ρ : (Fin n → ℝ) → Fin n → Fin r → ℝ)
    (γ γ' : Fin n → ℝ) (a : ℝ → Fin r → ℝ) (t : ℝ) :
    IsAnchorCompatible ρ γ γ' (pathBundleMorphism a) t ↔ IsAPathAt ρ γ γ' a t := by
  constructor
  · intro h
    change anchorEval ρ γ (a t) = γ'
    simpa only [(part1 r).2.1 a t, one_mul] using h 1
  · intro h v
    ext i
    simp only [anchorEval, pathBundleMorphism]
    calc
      ∑ α : Fin r, ρ γ i α * (v * a t α)
          = ∑ α : Fin r, v * (ρ γ i α * a t α) := by
              refine Finset.sum_congr rfl fun α _ => ?_
              ring
      _ = v * ∑ α : Fin r, ρ γ i α * a t α := (Finset.mul_sum _ _ _).symm
      _ = v * γ' i := by
        change v * anchorEval ρ γ (a t) i = v * γ' i
        rw [show anchorEval ρ γ (a t) = γ' from h]

private theorem part3_a (n r : ℕ) (ρ : (Fin n → ℝ) → Fin n → Fin r → ℝ)
    (γ : ℝ → Fin n → ℝ) (γ' : Fin n → ℝ) (a : ℝ → Fin r → ℝ) (t : ℝ)
    (hγ : HasDerivAt γ γ' t) :
    IsAPathAt ρ (γ t) γ' a t ↔
      ∀ (f : (Fin n → ℝ) → ℝ) (df : (Fin n → ℝ) →L[ℝ] ℝ),
        HasFDerivAt f df (γ t) →
        HasDerivAt (fun s => f (γ s)) (df (anchorEval ρ (γ t) (a t))) t := by
  constructor
  · intro h f df hf
    rw [IsAPathAt] at h
    rw [h]
    exact hf.comp_hasDerivAt t hγ
  · intro h
    ext i
    let proj : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i
    have hproj : HasFDerivAt (fun x : Fin n → ℝ => x i) proj (γ t) := proj.hasFDerivAt
    have h1 : HasDerivAt (fun s => γ s i) (proj (anchorEval ρ (γ t) (a t))) t :=
      h (fun x => x i) proj hproj
    have h2 : HasDerivAt (fun s => γ s i) (proj γ') t :=
      hproj.comp_hasDerivAt t hγ
    exact h1.unique h2

private theorem part3_b (r : ℕ) (a : ℝ → Fin r → ℝ) (t : ℝ)
    (m : ℕ) (hm : 2 ≤ m) (η : (Fin m → Fin r → ℝ) → ℝ)
    (hη : IsAlternatingForm η) (v : Fin m → ℝ) :
    pullbackForm a η t v = 0 := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let u : Fin m → Fin r → ℝ := fun j => pathBundleMorphism a t (v j)
  change η u = 0
  have zero_slot (j : Fin m) (hj : v j = 0) : η u = 0 := by
    have hu : Function.update u j (fun α => 0 * u j α) = u := by
      ext k α
      by_cases hk : k = j
      · subst k
        simp [u, pathBundleMorphism, hj]
      · simp [Function.update, hk]
    have h := hη.1 u j 0
    rwa [hu, zero_mul] at h
  by_cases hv0 : v i0 = 0
  · exact zero_slot i0 hv0
  by_cases hv1 : v i1 = 0
  · exact zero_slot i1 hv1
  let c : ℝ := v i1 / v i0
  have hc : c ≠ 0 := div_ne_zero hv1 hv0
  let w := Function.update u i0 (fun α => c * u i0 α)
  have hw01 : w i0 = w i1 := by
    ext α
    simp only [w, Function.update_self, Function.update_of_ne h01.symm]
    change (v i1 / v i0) * (v i0 * a t α) = v i1 * a t α
    rw [← mul_assoc, div_mul_cancel₀ _ hv0]
  have hw0 : η w = 0 := hη.2 w i0 i1 h01 hw01
  have h := hη.1 u i0 c
  change η w = c * η u at h
  rw [hw0] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hc

private theorem part4 (r : ℕ) (C : Fin r → Fin r → Fin r → ℝ) (hC : IsSkewStructure C)
    (f₁ f₂ : ℝ → ℝ) (f₁' f₂' : ℝ) (a : ℝ → Fin r → ℝ) (a' : Fin r → ℝ) (t : ℝ)
    (hf₁ : HasDerivAt f₁ f₁' t) (hf₂ : HasDerivAt f₂ f₂' t)
    (ha : ∀ α : Fin r, HasDerivAt (fun s => a s α) (a' α) t) (α : Fin r) :
    HasDerivAt (fun s => f₂ s * a s α) (f₂' * a t α + f₂ t * a' α) t ∧
    HasDerivAt (fun s => f₁ s * a s α) (f₁' * a t α + f₁ t * a' α) t ∧
    (f₁ t * (f₂' * a t α + f₂ t * a' α) - f₂ t * (f₁' * a t α + f₁ t * a' α)) +
      ∑ β : Fin r, ∑ γ : Fin r,
        (f₁ t * a t β) * (f₂ t * a t γ) * C α β γ =
    pathBundleMorphism a t (f₁ t * f₂' - f₂ t * f₁') α := by
  refine ⟨hf₂.mul (ha α), hf₁.mul (ha α), ?_⟩
  have hsum :
      ∑ β : Fin r, ∑ γ : Fin r, (f₁ t * a t β) * (f₂ t * a t γ) * C α β γ = 0 := by
    let S := ∑ β : Fin r, ∑ γ : Fin r, (f₁ t * a t β) * (f₂ t * a t γ) * C α β γ
    have hneg : S = -S := by
      calc
        S = ∑ β : Fin r, ∑ γ : Fin r, (f₁ t * a t β) * (f₂ t * a t γ) * C α β γ := rfl
        _ = ∑ γ : Fin r, ∑ β : Fin r, (f₁ t * a t β) * (f₂ t * a t γ) * C α β γ :=
              Finset.sum_comm
        _ = ∑ β : Fin r, ∑ γ : Fin r, (f₁ t * a t γ) * (f₂ t * a t β) * C α γ β := rfl
        _ = ∑ β : Fin r, ∑ γ : Fin r, -((f₁ t * a t β) * (f₂ t * a t γ) * C α β γ) := by
              refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
              rw [hC α γ β]
              ring
        _ = -S := by simp [S, Finset.sum_neg_distrib]
    linarith
  rw [hsum, add_zero]
  simp only [pathBundleMorphism]
  ring

private theorem part5 :
    IsSkewStructure so3Bracket ∧
      ∀ (R ω t : ℝ),
        let γ : ℝ → Fin 3 → ℝ := fun s => ![R * Real.cos (ω * s), R * Real.sin (ω * s), 0]
        let γ' : Fin 3 → ℝ := ![-(R * ω * Real.sin (ω * t)), R * ω * Real.cos (ω * t), 0]
        let a : ℝ → Fin 3 → ℝ := fun _ => ![0, 0, ω]
        HasDerivAt γ γ' t ∧
        IsAPathAt so3Anchor (γ t) γ' a t ∧
        IsAnchorCompatible so3Anchor (γ t) γ' (pathBundleMorphism a) t := by
  refine ⟨?_, ?_⟩
  · intro α β γ
    fin_cases α <;> fin_cases β <;> fin_cases γ <;> simp [so3Bracket] <;> norm_num
  · intro R ω t γ γ' a
    have hangle : HasDerivAt (fun s : ℝ => ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hderiv : HasDerivAt γ γ' t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa [γ, γ', neg_mul, mul_neg, mul_assoc, mul_left_comm, mul_comm] using
          ((Real.hasDerivAt_cos (ω * t)).comp t hangle).const_mul R
      · simpa [γ, γ', mul_assoc, mul_left_comm, mul_comm] using
          ((Real.hasDerivAt_sin (ω * t)).comp t hangle).const_mul R
      · simpa [γ, γ'] using (hasDerivAt_const t (0 : ℝ))
    have hapath : IsAPathAt so3Anchor (γ t) γ' a t := by
      ext i
      fin_cases i <;>
        simp [anchorEval, so3Anchor, γ, γ', a, Fin.sum_univ_three] <;>
        ring
    exact ⟨hderiv, hapath, (part2 3 3 so3Anchor (γ t) γ' a t).mpr hapath⟩

end OMA.S_mo_232534.SolutionHelpers

theorem OMA.solution : type_of% @OMA.S_mo_232534.main := by
  refine ⟨OMA.S_mo_232534.SolutionHelpers.part1,
    OMA.S_mo_232534.SolutionHelpers.part2,
    fun n r ρ γ γ' a t hγ =>
      ⟨OMA.S_mo_232534.SolutionHelpers.part3_a n r ρ γ γ' a t hγ,
       OMA.S_mo_232534.SolutionHelpers.part3_b r a t⟩,
    OMA.S_mo_232534.SolutionHelpers.part4,
    OMA.S_mo_232534.SolutionHelpers.part5⟩
