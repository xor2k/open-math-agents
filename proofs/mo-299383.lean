import OMAStatements.S_mo_299383
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_299383

variable {A : Type} [CStarAlgebra A]

lemma smul_mem_J (J : Ideal A) (z : ℂ) {x : A} (hx : x ∈ J) : z • x ∈ J := by
  have := J.mul_mem_left (algebraMap ℂ A z) hx
  rwa [← Algebra.smul_def] at this

lemma rsmul_mem_J (J : Ideal A) (z : ℝ) {x : A} (hx : x ∈ J) : z • x ∈ J := by
  have := J.mul_mem_left (algebraMap ℝ A z) hx
  rwa [← Algebra.smul_def] at this

lemma pow_sub_mem (J : Ideal A) [J.IsTwoSided] {x y : A} (h : x - y ∈ J) (n : ℕ) :
    x ^ n - y ^ n ∈ J := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : x ^ (n+1) - y ^ (n+1) = x ^ n * (x - y) + (x ^ n - y ^ n) * y := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [this]
    exact J.add_mem (J.mul_mem_left _ h) (J.mul_mem_right _ ih)

lemma exp_sub_mem (J : Ideal A) [J.IsTwoSided] (hJ : IsClosed (J : Set A)) {x y : A}
    (h : x - y ∈ J) : NormedSpace.exp x - NormedSpace.exp y ∈ J := by
  have hx := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x
  have hy := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) y
  have hs := hx.sub hy
  refine hJ.mem_of_tendsto hs (Filter.Eventually.of_forall fun s => ?_)
  refine J.sum_mem fun n _ => ?_
  rw [← smul_sub]
  exact smul_mem_J J _ (pow_sub_mem J h n)

lemma exp_symm {S : A} (hS : IsSelfAdjoint S) (h : S * S = 1) :
    NormedSpace.exp (Complex.I • (Real.pi • S)) = -1 := by
  set X : A := Complex.I • (Real.pi • S) with hX
  have hXX : X * X = algebraMap ℂ A (-(Real.pi : ℂ) ^ 2) := by
    have h1 : X = (Complex.I * (Real.pi : ℂ)) • S := by
      rw [hX, mul_smul, Complex.coe_smul]
    rw [h1, smul_mul_smul_comm, h, Algebra.algebraMap_eq_smul_one]
    congr 1
    linear_combination (Real.pi : ℂ) ^ 2 * Complex.I_mul_I
  have hn : IsStarNormal X := by
    have h1 : star X = -X := by
      rw [hX, star_smul, star_smul, hS.star_eq]; simp
    exact ⟨by rw [h1]; exact (Commute.refl X).neg_left⟩
  rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ) (a := X)]
  have : cfc (NormedSpace.exp : ℂ → ℂ) X = cfc (fun _ : ℂ => (-1 : ℂ)) X := by
    refine cfc_congr fun z hz => ?_
    have hz2 := spectrum.pow_mem_pow X 2 hz
    rw [pow_two X, hXX] at hz2
    have hz3 : z ^ 2 = -(Real.pi : ℂ) ^ 2 := by
      by_contra hne
      apply hz2
      rw [spectrum.mem_resolventSet_iff, ← map_sub]
      exact (IsUnit.mk0 _ (sub_ne_zero.2 hne)).map (algebraMap ℂ A)
    have hz4 : (z - Real.pi * Complex.I) * (z + Real.pi * Complex.I) = 0 := by
      linear_combination hz3 - (Real.pi : ℂ) ^ 2 * Complex.I_mul_I
    rw [← Complex.exp_eq_exp_ℂ]
    rcases mul_eq_zero.1 hz4 with h5 | h5
    · rw [sub_eq_zero.1 h5]; exact Complex.exp_pi_mul_I
    · rw [eq_neg_of_add_eq_zero_left h5, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [this, cfc_const (-1 : ℂ) X]
  simp

variable [PartialOrder A] [StarOrderedRing A]

lemma key (J : Ideal A) [J.IsTwoSided] {F : A} (hF : IsSelfAdjoint F) (hFJ : F * F - 1 ∈ J)
    {c : ℝ} (hc : 0 < c) (hle : algebraMap ℝ A c ≤ F * F) :
    ∃ B : A, IsSelfAdjoint B ∧ (∀ a, Commute a (F * F) → Commute a B) ∧
      (F * B) * (F * B) = 1 ∧ F * B - F ∈ J ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit ((1 - t) • F + t • (F * B)) := by
  have ha : IsSelfAdjoint (F * F) := by
    simpa [hF.star_eq] using IsSelfAdjoint.star_mul_self F
  have hsp : ∀ x ∈ spectrum ℝ (F * F), 0 < x := fun x hx =>
    hc.trans_le ((algebraMap_le_iff_le_spectrum (a := F * F) (r := c) ha).1 hle x hx)
  have hf : ContinuousOn (fun y : ℝ => (√y)⁻¹) (spectrum ℝ (F * F)) :=
    Real.continuous_sqrt.continuousOn.inv₀ fun x hx => (Real.sqrt_pos.2 (hsp x hx)).ne'
  set B := cfc (fun y : ℝ => (√y)⁻¹) (F * F) with hB
  have hcomm : ∀ a, Commute a (F * F) → Commute a B := fun a h =>
    (Commute.cfc_real h.symm _).symm
  have hFB : Commute F B := hcomm F ((Commute.refl F).mul_right (Commute.refl F))
  have hBB : (F * F) * (B * B) = 1 := by
    have h1 : (F * F) * (B * B) = cfc (fun y : ℝ => y * ((√y)⁻¹ * (√y)⁻¹)) (F * F) := by
      rw [cfc_mul (fun y : ℝ => y) (fun y : ℝ => (√y)⁻¹ * (√y)⁻¹) (F * F) continuousOn_id
        (hf.mul hf), cfc_mul _ _ (F * F) hf hf, cfc_id' ℝ (F * F)]
    rw [h1, ← cfc_one ℝ (F * F)]
    refine cfc_congr fun x hx => ?_
    have := hsp x hx
    have h2 := Real.mul_self_sqrt this.le
    have h3 := (Real.sqrt_pos.2 this).ne'
    simp only [Pi.one_apply]
    rw [← mul_inv, h2, mul_inv_cancel₀ this.ne']
  have hS : (F * B) * (F * B) = 1 := by
    rw [hFB.symm.mul_mul_mul_comm, hBB]
  have hFu : IsUnit F := by
    have h1 : F * (B * (F * B)) = 1 := by rw [← mul_assoc, hS]
    have h2 : (B * (F * B)) * F = 1 := by
      rw [← h1]
      exact ((hFB.mul_right ((Commute.refl F).mul_right hFB)).eq).symm
    exact ⟨⟨F, _, h1, h2⟩, rfl⟩
  refine ⟨B, cfc_predicate _ _, hcomm, hS, ?_, ?_⟩
  · have hg : ContinuousOn (fun y : ℝ => (√y * (1 + √y))⁻¹) (spectrum ℝ (F * F)) := by
      refine ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_
      have := Real.sqrt_pos.2 (hsp x hx)
      positivity
    have h1 : B - 1 = (1 - F * F) * cfc (fun y : ℝ => (√y * (1 + √y))⁻¹) (F * F) := by
      have h2 : (1 - F * F) = cfc (fun y : ℝ => 1 - y) (F * F) := by
        rw [cfc_sub (fun _ : ℝ => (1:ℝ)) (fun y => y) (F * F), cfc_const_one ℝ (F * F), cfc_id' ℝ (F * F)]
      have h3 : B - 1 = cfc (fun y : ℝ => (√y)⁻¹ - 1) (F * F) := by
        rw [cfc_sub (fun y : ℝ => (√y)⁻¹) (fun _ => (1:ℝ)) (F * F) hf, cfc_const_one ℝ (F * F)]
      rw [h2, h3, ← cfc_mul _ _ (F * F) (by fun_prop) hg]
      refine cfc_congr fun x hx => ?_
      have h4 := Real.sqrt_pos.2 (hsp x hx)
      have h5 := Real.sq_sqrt (hsp x hx).le
      have h6 : 1 + √x ≠ 0 := by positivity
      have h8 : (√x)⁻¹ - 1 = (1 - √x ^ 2) * (√x * (1 + √x))⁻¹ := by
        field_simp
        ring
      rw [h5] at h8
      exact h8
    have h7 : F * B - F = F * (B - 1) := by noncomm_ring
    rw [h7, h1]
    refine J.mul_mem_left _ (J.mul_mem_right _ ?_)
    rw [← neg_sub]; exact J.neg_mem hFJ
  · intro t ht
    have h1 : (1 - t) • F + t • (F * B) = F * cfc (fun y : ℝ => (1 - t) + t * (√y)⁻¹) (F * F) := by
      rw [cfc_add (F * F) (fun _ : ℝ => 1 - t) (fun y : ℝ => t * (√y)⁻¹) (by fun_prop)
        (continuousOn_const.mul hf), cfc_const_mul t _ (F * F) hf, cfc_const (1 - t) (F * F),
        mul_add, mul_smul_comm, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    rw [h1]
    refine hFu.mul ?_
    refine (isUnit_cfc_iff (fun y : ℝ => (1 - t) + t * (√y)⁻¹) (F * F)
      (continuousOn_const.add (continuousOn_const.mul hf))).2 ?_
    intro x hx
    have h4 := inv_pos.2 (Real.sqrt_pos.2 (hsp x hx))
    rcases ht.2.lt_or_eq with h | h
    · have := mul_nonneg ht.1 h4.le
      exact (by linarith : 0 < (1 - t) + t * (√x)⁻¹).ne'
    · subst h
      exact (by linarith : 0 < (1 - 1 : ℝ) + 1 * (√x)⁻¹).ne'

end OMA_Helpers

open OMA.S_mo_299383 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_299383.main := by
  intro A _ _ _ J _ hJ
  refine ⟨?_, ?_⟩
  · rintro n γ e - F ⟨hF, hFJ, hγ, he⟩ c hc hle
    obtain ⟨B, hB, hcomm, hS, hSJ, hu⟩ := key J hF hFJ hc hle
    have hFB : Commute F B := hcomm F ((Commute.refl F).mul_right (Commute.refl F))
    have anti : ∀ g : A, g * F = -(F * g) → ∀ t : ℝ,
        g * ((1 - t) • F + t • (F * B)) = -(((1 - t) • F + t • (F * B)) * g) := by
      intro g hg t
      have h1 : Commute g (F * F) := by
        change g * (F * F) = F * F * g
        rw [← mul_assoc, hg, neg_mul, mul_assoc, hg, mul_neg, neg_neg, mul_assoc]
      have h2 : g * (F * B) = -(F * B * g) := by
        rw [← mul_assoc, hg, neg_mul, mul_assoc, (hcomm g h1).eq, mul_assoc]
      rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, hg, h2,
        smul_neg, smul_neg, neg_add]
    have hd : ∀ t : ℝ, (1 - t) • F + t • (F * B) - F ∈ J := by
      intro t
      have : (1 - t) • F + t • (F * B) - F = t • (F * B - F) := by module
      rw [this]; exact rsmul_mem_J J t hSJ
    refine ⟨fun t => (1 - t) • F + t • (F * B), by fun_prop, by simp, by simpa using hS, ?_, ?_⟩
    · intro t ht
      refine ⟨⟨?_, ?_, anti γ hγ t, fun i => anti (e i) (he i) t⟩, hu t ht, hd t⟩
      · exact ((IsSelfAdjoint.all _).smul hF).add
          ((IsSelfAdjoint.all _).smul ((hF.commute_iff hB).1 hFB))
      · have h1 := J.add_mem (pow_sub_mem J (hd t) 2) hFJ
        simpa [pow_two] using h1
    · intro a ha t
      have h1 : Commute a B := hcomm a (ha.mul_right ha)
      exact (ha.smul_right _).add_right ((ha.mul_right h1).smul_right _)
  · intro F hF hFJ c hc hle
    obtain ⟨B, hB, hcomm, hS, hSJ, hu⟩ := key J hF hFJ hc hle
    have hFB : Commute F B := hcomm F ((Commute.refl F).mul_right (Commute.refl F))
    have hSs : IsSelfAdjoint (F * B) := (hF.commute_iff hB).1 hFB
    refine ⟨fun t => oddIndexUnitary ((1 - t) • F + t • (F * B)), ?_, by simp, ?_, ?_⟩
    · unfold oddIndexUnitary
      letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
      have h0 := NormedSpace.exp_continuous (𝔸 := A)
      exact (h0.comp (by fun_prop :
        Continuous fun t : ℝ => Complex.I • (Real.pi • ((1 - t) • F + t • (F * B))))).neg
    · simp [oddIndexUnitary, exp_symm hSs hS]
    · intro t ht
      have hsa : IsSelfAdjoint ((1 - t) • F + t • (F * B)) :=
        ((IsSelfAdjoint.all _).smul hF).add ((IsSelfAdjoint.all _).smul hSs)
      constructor
      · have h1 : IsSelfAdjoint (Real.pi • ((1 - t) • F + t • (F * B))) :=
          (IsSelfAdjoint.all _).smul hsa
        have h2 := (selfAdjoint.expUnitary ⟨_, h1⟩).2
        rw [selfAdjoint.expUnitary_coe] at h2
        exact (-(⟨_, h2⟩ : unitary A)).2
      · have h3 : Complex.I • (Real.pi • ((1 - t) • F + t • (F * B)))
            - Complex.I • (Real.pi • (F * B)) ∈ J := by
          rw [← smul_sub, ← smul_sub]
          refine smul_mem_J J _ (rsmul_mem_J J _ ?_)
          have : (1 - t) • F + t • (F * B) - F * B = (t - 1) • (F * B - F) := by module
          rw [this]; exact rsmul_mem_J J _ hSJ
        have h4 := J.neg_mem (exp_sub_mem J hJ h3)
        rw [exp_symm hSs hS] at h4
        have h5 : ∀ x : A, -(x - -1) = -x - 1 := fun x => by abel
        rw [h5] at h4
        exact h4
