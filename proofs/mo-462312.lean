import OMAStatements.S_mo_462312
import Mathlib

open MeasureTheory OMA.S_mo_462312

theorem OMA.solution : type_of% @OMA.S_mo_462312.main := by
  intro N L V _ _ _ _ _ H χ σ h0 hadd hnorm hinv hσ
  have key : ∀ (F : wigner H χ σ) (n : N) (l : L),
      F.val n l = χ (l⁻¹ • n) • F.val 0 l := by
    intro F n l
    have h := F.property 0 l (l⁻¹ • n) 1
    simpa using h
  have h1 : ∀ (F : wigner H χ σ) (l : L) (h : H),
      F.val 0 (l * h) = σ h⁻¹ (F.val 0 l) := by
    intro F l h
    have h := F.property 0 l 0 h
    simpa [h0] using h
  let T : wigner H χ σ ≃ₗ[ℂ] lorentz H σ :=
    { toFun := fun F => ⟨fun l => F.val 0 l, fun l h => h1 F l h⟩
      map_add' := fun F G => rfl
      map_smul' := fun c F => rfl
      invFun := fun f => ⟨fun n l => χ (l⁻¹ • n) • f.val l, by
        intro n l m h
        have e : ((l * (h : L))⁻¹ • (n + l • m)) = ((h⁻¹ : H) : L) • (l⁻¹ • n + m) := by
          simp [mul_smul, smul_add]
        have hf := f.property l h
        change χ ((l * (h : L))⁻¹ • (n + l • m)) • f.val (l * h) =
          χ m • σ h⁻¹ (χ (l⁻¹ • n) • f.val l)
        rw [e, hinv, hadd, hf, map_smul, smul_smul, mul_comm]⟩
      left_inv := by
        intro F
        apply Subtype.ext
        funext n l
        exact (key F n l).symm
      right_inv := by
        intro f
        apply Subtype.ext
        funext l
        change χ (l⁻¹ • (0 : N)) • f.val l = f.val l
        rw [smul_zero, h0, one_smul] }
  refine ⟨T, fun _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
  · intro a F
    refine ⟨⟨fun n l => F.val (a⁻¹ • n) (a⁻¹ * l), ?_⟩, fun _ _ => rfl, ?_⟩
    · intro n l m h
      have h := F.property (a⁻¹ • n) (a⁻¹ * l) m h
      simpa only [smul_add, mul_smul, mul_assoc] using h
    · intro l
      change F.val (a⁻¹ • (0 : N)) (a⁻¹ * l) = F.val 0 (a⁻¹ * l)
      rw [smul_zero]
  · intro Ω _ μ s b k F
    refine lintegral_congr fun x => ?_
    change _ = ENNReal.ofReal (‖F.val 0 (s x)‖ ^ 2)
    rw [key F, norm_smul, hnorm, one_mul, h1, hσ]
