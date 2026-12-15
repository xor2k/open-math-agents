import OMAStatements.S_mo_291176

noncomputable section
open OMA.S_mo_291176 MeasureTheory
open scoped ENNReal

namespace Wave

abbrev D := Idx × Idx

def weight (z : Coeff) : Abs D →L[ℝ] Abs D :=
  lp.mapCLM (E := fun _ : D => ℝ) (F := fun _ : D => ℝ) 1
    (fun i => z i • ContinuousLinearMap.id ℝ ℝ) (norm_nonneg z)
    (fun i => by simpa [norm_smul] using lp.norm_apply_le_norm ENNReal.top_ne_zero z i)

def build (T : S₂ →L[ℝ] Abs D) : Coeff →ₗ[ℝ] StrongDual ℝ S₂ where
  toFun z := (lp.tsumCLM ℝ D ℝ).comp ((weight z).comp T)
  map_add' z w := by
    apply ContinuousLinearMap.ext
    intro x
    change lp.tsumCLM ℝ D ℝ (weight (z + w) (T x)) =
      lp.tsumCLM ℝ D ℝ (weight z (T x)) + lp.tsumCLM ℝ D ℝ (weight w (T x))
    rw [← map_add]
    congr 1
    ext i
    exact add_mul (z i) (w i) (T x i)
  map_smul' c z := by
    apply ContinuousLinearMap.ext
    intro x
    change lp.tsumCLM ℝ D ℝ (weight (c • z) (T x)) =
      c • lp.tsumCLM ℝ D ℝ (weight z (T x))
    rw [← map_smul]
    congr 1
    ext i
    exact mul_assoc c (z i) (T x i)

lemma eval (T : S₂ →L[ℝ] Abs D) (z : Coeff) (x : S₂) :
    build T z x = ∑' i, z i * T x i := rfl

lemma dom {p q : ℝ≥0∞} {s : ℝ} {a x : Idx → ℝ} (ha : besov p q s a)
    {C : ℝ} (hc : 0 ≤ C) (hx : ∀ i, ‖x i‖ ≤ C * a i) : besov p q s x := by
  obtain ⟨r, hr, h⟩ := ha
  refine ⟨_, hr.const_mul C, fun j => ?_⟩
  have he : ‖C‖ₑ = ENNReal.ofReal C := by rw [← ofReal_norm, Real.norm_of_nonneg hc]
  rw [ENNReal.ofReal_mul hc, ← he]
  refine le_trans ?_ (mul_le_mul_right (h j) ‖C‖ₑ)
  rw [← eLpNorm_const_smul]
  apply eLpNorm_mono_real
  intro k
  have hrow : 0 ≤ row p s j := by unfold row; positivity
  rw [norm_mul, Real.norm_of_nonneg hrow, Pi.smul_apply, smul_eq_mul, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hx _) hrow

lemma series {α : Type} (x : Abs α) : Summable (fun i => ‖x i‖) := by
  simpa using (memℓp_gen_iff (p := 1) (by simp)).mp (lp.memℓp x)

lemma slice (T : S₂ →L[ℝ] Abs D) (z : Coeff) (x : S₂)
    (e : Idx → D) (hi : Function.Injective e)
    (hs : ∀ i, i ∉ Set.range e → T x i = 0)
    (y : Abs Idx) (c : ℝ) (hc : 0 ≤ c) (hy : ∀ i, T x (e i) = c * y i) :
    ‖build T z x‖ ≤ (‖z‖ * ∑' i, ‖y i‖) * c := by
  rw [eval, ← hi.tsum_eq (f := fun i => z i * T x i) (by
    intro i h
    by_contra hn
    exact h (by simp [hs i hn]))]
  have hsum : Summable (fun i => ‖z (e i) * T x (e i)‖) :=
    (series (weight z (T x))).comp_injective hi
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  rw [mul_right_comm, ← tsum_mul_left]
  refine hsum.tsum_le_tsum (fun i => ?_) ((series y).mul_left _)
  rw [norm_mul, hy, norm_mul, Real.norm_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero z _)
    (mul_nonneg hc (norm_nonneg _))

end Wave

open Wave

theorem OMA.solution : type_of% @OMA.S_mo_291176.main := by
  intro p q P Q s t _ _ _ _ a b ha hb hA hB ψ l r _ hl hd A B T hψA hψB hT
  have coeff (z : Coeff) (i j : Idx) :
      build T z (l (ψ i) (ψ j)) = z (i,j) * (a i * b j) := by
    rw [eval, tsum_eq_single (i,j)]
    · simp [hT, hψA, hψB]
    · rintro ⟨k,m⟩ h
      by_cases hk : k = i
      · have hm : m ≠ j := fun hm => h (Prod.ext hk hm)
        simp [hT, hψB, hm]
      · simp [hT, hψA, hk]
  refine ⟨build T, ?_, coeff, ?_, ?_⟩
  · intro z w h
    ext ⟨i,j⟩
    apply mul_right_cancel₀ (mul_pos (ha i) (hb j)).ne'
    rw [← coeff, ← coeff, h]
  · intro F
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨‖z‖, norm_nonneg _, fun i j => ?_⟩
      have hp := (mul_pos (ha i) (hb j)).le
      rw [coeff, norm_mul, Real.norm_of_nonneg hp]
      exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero z _) hp
    · rintro ⟨M, _, hM⟩
      let f : D → ℝ := fun u => F (l (ψ u.1) (ψ u.2)) / (a u.1 * b u.2)
      have hf : Memℓp f ⊤ := by
        apply memℓp_infty
        refine ⟨M, ?_⟩
        rintro _ ⟨⟨i,j⟩, rfl⟩
        have hp := mul_pos (ha i) (hb j)
        change ‖F (l (ψ i) (ψ j)) / (a i * b j)‖ ≤ M
        rw [norm_div, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
        exact hM i j
      refine ⟨⟨f, hf⟩, ContinuousLinearMap.ext_on hd ?_⟩
      rintro _ ⟨⟨i,j⟩, rfl⟩
      rw [coeff]
      exact div_mul_cancel₀ _ (mul_pos (ha i) (hb j)).ne'
  · intro z φ
    constructor
    · refine dom hA (C := ‖z‖ * ∑' j, ‖B φ j‖)
        (mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)) ?_
      intro i
      rw [ContinuousLinearMap.comp_apply, ← hl]
      refine slice T z _ (fun j => (i,j)) (fun _ _ h => congrArg Prod.snd h)
        ?_ (B φ) _ (ha i).le ?_
      · rintro ⟨k,j⟩ h
        have hk : k ≠ i := fun e => h ⟨j, Prod.ext e.symm rfl⟩
        simp [hT, hψA, hk]
      · intro j
        simp [hT, hψA]
    · refine dom hB (C := ‖z‖ * ∑' i, ‖A φ i‖)
        (mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)) ?_
      intro j
      rw [ContinuousLinearMap.comp_apply]
      refine slice T z _ (fun i => (i,j)) (fun _ _ h => congrArg Prod.fst h)
        ?_ (A φ) _ (hb j).le ?_
      · rintro ⟨i,k⟩ h
        have hk : k ≠ j := fun e => h ⟨i, Prod.ext rfl e.symm⟩
        simp [hT, hψB, hk]
      · intro i
        simp [hT, hψB, mul_comm]
