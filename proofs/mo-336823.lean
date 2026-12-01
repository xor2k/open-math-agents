import OMAStatements.S_mo_336823

open scoped Manifold ContDiff
open OMA.S_mo_336823

private theorem exists_pos_roundNorm (p : Sphere) :
    ∃ v : TangentSpace (𝓡 2) p, 0 < roundNorm p v := by
  let _ : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩
  let v : TangentSpace (𝓡 2) p := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hv : v ≠ 0 := by
    intro h
    have h' := congrArg (fun w : Plane => w (0 : Fin 2)) h
    change (show Plane from v) (0 : Fin 2) = (0 : ℝ) at h'
    simp [v] at h'
  refine ⟨v, norm_pos_iff.mpr (fun h => hv ?_)⟩
  apply injective_mvfderiv_subtypeVal_sphere (n := 2) p
  simpa only [map_zero] using h

private theorem norm_mvfderiv_const_smul {f : Sphere → Plane} {p : Sphere}
    (hf : MDifferentiableAt (𝓡 2) (𝓡 2) f p)
    {c : ℝ} (hc : 0 ≤ c) (v : TangentSpace (𝓡 2) p) :
    ‖mvfderiv (𝓡 2) (fun q => c • f q) p v‖ = c * ‖mvfderiv (𝓡 2) f p v‖ := by
  change ‖mvfderiv (𝓡 2) ((fun _ : Sphere => c) • f) p v‖ = _
  rw [mvfderiv_smul (mdifferentiableAt_const (c := c)) hf, mvfderiv_const]
  simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

theorem OMA.solution : type_of% @OMA.S_mo_336823.main := by
  intro U hU
  constructor
  · rintro ⟨ε, hε, ⟨f, hf⟩, hexpand⟩
    by_contra hne
    obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨v, hv⟩ := exists_pos_roundNorm p
    let c : ℝ := max 0 (1 - ε)
    have hc : 0 ≤ c := le_max_left _ _
    have hc_lower : 1 - ε ≤ c := le_max_right _ _
    have hc_lt : c < 1 := max_lt (by norm_num) (by linarith)
    have hsmooth (g : Sphere → Plane) (hg : AdmissibleMap U ε g) {q : Sphere}
        (hq : q ∈ U) : MDifferentiableAt (𝓡 2) (𝓡 2) g q :=
      ((hg.1 q hq).contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
    -- The expansion bound keeps the scaled map above the admissible lower bound.
    have hscale (g : Sphere → Plane) (hg : AdmissibleMap U ε g) :
        AdmissibleMap U ε (fun q => c • g q) := by
      have hconst : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun _ : Sphere => c) U :=
        contMDiffOn_const
      refine ⟨hconst.smul hg.1, ?_⟩
      intro q hq w
      rw [norm_mvfderiv_const_smul (hsmooth g hg hq) hc]
      refine ⟨?_, ?_⟩
      · exact (mul_le_mul_of_nonneg_right hc_lower (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hexpand g hg q hq w) hc)
      · exact (mul_le_of_le_one_left (norm_nonneg _) hc_lt.le).trans (hg.2 q hq w).2
    have hpow (n : ℕ) : AdmissibleMap U ε (fun q => c ^ n • f q) := by
      induction n with
      | zero => simpa only [pow_zero, one_smul] using hf
      | succ n ih => simpa only [pow_succ', mul_smul] using hscale _ ih
    -- The powers of the scaling factor tend to zero.
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (x := (1 + ε)⁻¹) (by positivity) hc_lt
    have hbound := hexpand _ (hpow n) p hp v
    rw [norm_mvfderiv_const_smul (hsmooth f hf hp) (pow_nonneg hc n)] at hbound
    have hcoef : c ^ n * (1 + ε) < 1 :=
      (lt_div_iff₀ (by positivity : 0 < 1 + ε)).mp (by simpa only [one_div] using hn)
    have hcontra := calc
      roundNorm p v ≤ c ^ n * ‖mvfderiv (𝓡 2) f p v‖ := hbound
      _ ≤ c ^ n * ((1 + ε) * roundNorm p v) :=
        mul_le_mul_of_nonneg_left (hf.2 p hp v).2 (pow_nonneg hc n)
      _ = (c ^ n * (1 + ε)) * roundNorm p v := by rw [mul_assoc]
      _ < roundNorm p v := mul_lt_of_lt_one_left hv hcoef
    exact lt_irrefl _ hcontra
  · rintro rfl
    exact ⟨1, zero_lt_one, ⟨fun _ => 0, contMDiffOn_const, by simp⟩, by simp⟩
