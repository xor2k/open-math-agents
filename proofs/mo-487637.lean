import OMAStatements.S_mo_487637
import Mathlib

namespace OMA.P_mo_487637

open Matrix

/-- Abstract core: if all involutions of `G` are conjugate to the involution `t`, then no
automorphism is fixed-point-free with surjective twisted map `A ↦ g A * A⁻¹`. -/
lemma core {G : Type*} [Group G] (t : G) (ht2 : t * t = 1) (ht1 : t ≠ 1)
    (hinv : ∀ x : G, x * x = 1 → x ≠ 1 → ∃ c : G, x = c * t * c⁻¹)
    (g : G ≃* G) (hfix : ∀ A, g A = A → A = 1) (hsurj : ∀ B, ∃ A, g A * A⁻¹ = B) : False := by
  have h2 : g t * g t = 1 := by rw [← map_mul, ht2, map_one]
  have h1 : g t ≠ 1 := by
    intro h
    exact ht1 (g.injective (h.trans (map_one g).symm))
  obtain ⟨a, ha⟩ := hinv (g t) h2 h1
  obtain ⟨A, hA⟩ := hsurj a
  have key : g (A⁻¹ * t * A) = A⁻¹ * t * A := by
    rw [map_mul, map_mul, map_inv, ha, ← hA]
    group
  have := hfix _ key
  apply ht1
  have e : t = A * (A⁻¹ * t * A) * A⁻¹ := by group
  rw [e, this]
  group

abbrev SL (K : Type) [Field K] := Matrix.SpecialLinearGroup (Fin 2) K

/-- The matrix [[0,1],[-1,0]]. -/
def N0 (K : Type) [Field K] : SL K :=
  ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

lemma N0_coe (K : Type) [Field K] :
    ((N0 K : SL K) : Matrix (Fin 2) (Fin 2) K) = !![0, 1; -1, 0] := rfl

lemma mem_center_iff_two {K : Type} [Field K] (A : SL K) :
    A ∈ Subgroup.center (SL K) ↔
      (A : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 ∧ (A : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 ∧
        (A : Matrix (Fin 2) (Fin 2) K) 0 0 = (A : Matrix (Fin 2) (Fin 2) K) 1 1 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, -, hr⟩
    rw [← hr]
    simp
  · rintro ⟨h01, h10, h00⟩
    refine ⟨(A : Matrix (Fin 2) (Fin 2) K) 0 0, ?_, ?_⟩
    · have hd := A.property
      rw [Matrix.det_fin_two, h01, h10, ← h00] at hd
      simpa [sq] using hd
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [h01, h10, h00]

lemma N0_not_center (K : Type) [Field K] : N0 K ∉ Subgroup.center (SL K) := by
  rw [mem_center_iff_two]
  simp [N0]

lemma N0_sq_center (K : Type) [Field K] : N0 K * N0 K ∈ Subgroup.center (SL K) := by
  rw [mem_center_iff_two, Matrix.SpecialLinearGroup.coe_mul, N0_coe]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma conj_to_N0 (K : Type) [Field K] [IsAlgClosed K] (A : SL K)
    (hA : A * A ∈ Subgroup.center (SL K)) (hA1 : A ∉ Subgroup.center (SL K)) :
    ∃ C : SL K, C * N0 K * C⁻¹ = A := by
  set a := (A : Matrix (Fin 2) (Fin 2) K) 0 0 with ha
  set b := (A : Matrix (Fin 2) (Fin 2) K) 0 1 with hb
  set c := (A : Matrix (Fin 2) (Fin 2) K) 1 0 with hc
  set d := (A : Matrix (Fin 2) (Fin 2) K) 1 1 with hd
  have hdet : a * d - b * c = 1 := by
    have := A.property
    rw [Matrix.det_fin_two] at this
    exact this
  rw [mem_center_iff_two] at hA hA1
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hA
  rw [← ha, ← hb, ← hc, ← hd] at hA hA1
  obtain ⟨e01, e10, e00⟩ := hA
  -- trace zero
  have htr : a + d = 0 := by
    by_contra h
    apply hA1
    have hb0 : b = 0 := by
      have : b * (a + d) = 0 := by linear_combination e01
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd h' h
    have hc0 : c = 0 := by
      have : c * (a + d) = 0 := by linear_combination e10
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd h' h
    refine ⟨hb0, hc0, ?_⟩
    have : (a - d) * (a + d) = 0 := by linear_combination e00
    rcases mul_eq_zero.mp this with h' | h'
    · linear_combination h'
    · exact absurd h' h
  have hdd : d = -a := by linear_combination htr
  have hsq : a * a + b * c = -1 := by rw [hdd] at hdet; linear_combination -hdet
  -- a vector (p, r) with nonzero value of the quadratic form
  have hQ : ∃ p r : K, b * r * r + 2 * a * p * r - c * p * p ≠ 0 := by
    by_cases hc0 : c = 0
    · by_cases hb0 : b = 0
      · refine ⟨1, 1, ?_⟩
        intro h
        apply hA1
        refine ⟨hb0, hc0, ?_⟩
        rw [hdd]
        rw [hb0, hc0] at h
        linear_combination h
      · exact ⟨0, 1, by simpa using hb0⟩
    · exact ⟨1, 0, by simpa using hc0⟩
  obtain ⟨p0, r0, hpr⟩ := hQ
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_eq_mul_self (b * r0 * r0 + 2 * a * p0 * r0 - c * p0 * p0)⁻¹
  set p := μ * p0
  set r := μ * r0
  have hQ1 : b * r * r + 2 * a * p * r - c * p * p = 1 := by
    have : b * r * r + 2 * a * p * r - c * p * p
        = (μ * μ) * (b * r0 * r0 + 2 * a * p0 * r0 - c * p0 * p0) := by
      simp only [p, r]; ring
    rw [this, ← hμ, inv_mul_cancel₀ hpr]
  let Cm : Matrix (Fin 2) (Fin 2) K := !![p, -(a * p + b * r); r, -(c * p + d * r)]
  have hCdet : Cm.det = 1 := by
    simp only [Cm, Matrix.det_fin_two_of]
    rw [hdd]
    linear_combination hQ1
  let C : SL K := ⟨Cm, hCdet⟩
  have hCc : (C : Matrix (Fin 2) (Fin 2) K) = Cm := rfl
  refine ⟨C, ?_⟩
  suffices hh : C * N0 K = A * C by
    rw [hh]; group
  ext i j
  have hAm : (A : Matrix (Fin 2) (Fin 2) K) = !![a, b; c, d] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp only [Matrix.SpecialLinearGroup.coe_mul, hAm, N0_coe, hCc, Cm]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> rw [hdd] <;>
    first
      | ring1
      | linear_combination p * hsq
      | linear_combination (-p) * hsq
      | linear_combination r * hsq
      | linear_combination (-r) * hsq

end OMA.P_mo_487637

open OMA.P_mo_487637 in
theorem OMA.solution : type_of% @OMA.S_mo_487637.main := by
  intro K _ _ _
  rintro ⟨g, hfix, hsurj⟩
  set Z := Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K)
  let t : Matrix.SpecialLinearGroup (Fin 2) K ⧸ Z := QuotientGroup.mk (N0 K)
  refine core t ?_ ?_ ?_ g hfix hsurj
  · show QuotientGroup.mk (N0 K * N0 K) = (1 : Matrix.SpecialLinearGroup (Fin 2) K ⧸ Z)
    rw [QuotientGroup.eq_one_iff]
    exact N0_sq_center K
  · intro h
    exact N0_not_center K ((QuotientGroup.eq_one_iff _).mp h)
  · intro x hx2 hx1
    induction x using QuotientGroup.induction_on with
    | H A =>
      have hA : A * A ∈ Z := by
        rw [← QuotientGroup.eq_one_iff]
        exact hx2
      have hA1 : A ∉ Z := by
        intro h
        exact hx1 ((QuotientGroup.eq_one_iff _).mpr h)
      obtain ⟨C, hC⟩ := conj_to_N0 K A hA hA1
      refine ⟨QuotientGroup.mk C, ?_⟩
      rw [← hC]
      rfl
