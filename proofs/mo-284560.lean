import OMAStatements.S_mo_284560
import Mathlib.NumberTheory.NumberField.ClassNumber

open scoped NumberField nonZeroDivisors
open NumberField OMA.S_mo_284560

namespace OMA.Mo284560Proof

open InfinitePlace

variable {K : Type*} [Field K] [NumberField K]

private theorem idealNorm_pos (I : (Ideal (𝓞 K))⁰) : 0 < idealNorm K I :=
  Nat.pos_of_ne_zero fun h =>
    (mem_nonZeroDivisors_iff_ne_zero.mp I.property) (Ideal.absNorm_eq_zero_iff.mp h)

private theorem minimum_spec (C : ClassGroup (𝓞 K)) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧ idealNorm K I = classMinimum K C := by
  classical
  unfold classMinimum
  exact Nat.find_spec (p := fun n => ∃ I : (Ideal (𝓞 K))⁰,
    ClassGroup.mk0 I = C ∧ idealNorm K I = n) _

private theorem minimum_le (I : (Ideal (𝓞 K))⁰) :
    classMinimum K (ClassGroup.mk0 I) ≤ idealNorm K I := by
  classical
  unfold classMinimum
  exact Nat.find_min' _ ⟨I, rfl, rfl⟩

private theorem complexPlaces_eq_one {d : ℕ} (hd : 0 < d)
    (hdeg : Module.finrank ℚ K = 2) (hdisc : discr K = -(d : ℤ)) :
    nrComplexPlaces K = 1 := by
  have h := card_add_two_mul_card_eq_rank K
  rw [hdeg] at h
  have hs := sign_discr K
  rw [hdisc, Int.sign_eq_neg_one_of_neg (neg_lt_zero.mpr (by exact_mod_cast hd))] at hs
  by_contra hn
  have hz : nrComplexPlaces K = 0 := by omega
  simp [hz] at hs

private theorem exists_small_ideal {d : ℕ} (hd : 0 < d)
    (hdeg : Module.finrank ℚ K = 2) (hdisc : discr K = -(d : ℤ))
    (C : ClassGroup (𝓞 K)) :
    ∃ J ∈ idealsUpTo K d, ClassGroup.mk0 J = C := by
  classical
  obtain ⟨J, hJ, hbound⟩ := exists_ideal_in_class_of_norm_le C
  have hc := complexPlaces_eq_one hd hdeg hdisc
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : Real.sqrt (d : ℝ) ≤ d := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ d by positivity)
    nlinarith [Real.sqrt_nonneg (d : ℝ), mul_nonneg (sub_nonneg.mpr hdR)
      (show (0 : ℝ) ≤ d by positivity)]
  have hp : (4 / Real.pi : ℝ) * (1 / 2) ≤ 1 := by
    have hπ := Real.pi_gt_three
    have hπ' : 0 < Real.pi := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hπ']
    linarith
  rw [hc, hdeg, hdisc] at hbound
  norm_num at hbound
  refine ⟨J, ?_, hJ⟩
  rw [idealsUpTo, Set.Finite.mem_toFinset]
  change Ideal.absNorm (J : Ideal (𝓞 K)) ≤ d
  rw [← mul_assoc] at hbound
  have hle : (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) ≤ (d : ℝ) :=
    hbound.trans ((mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg _)).trans
      ((one_mul _).le.trans hsq))
  exact_mod_cast hle

private theorem embedding_bound (hc : nrComplexPlaces K = 1)
    (hdeg : Module.finrank ℚ K = 2) (x : 𝓞 K) {B : ℕ}
    (hpos : 0 < elementNorm K x) (hB : elementNorm K x ≤ B) :
    ∀ φ : K →+* ℂ, ‖φ (x : K)‖ ≤ (B : ℝ) := by
  classical
  have hr : nrRealPlaces K = 0 := by
    have h := card_add_two_mul_card_eq_rank K
    rw [hc, hdeg] at h
    omega
  have hcard : Fintype.card (InfinitePlace K) ≤ 1 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, hr, hc]
  have hcomplex : ∀ w : InfinitePlace K, w.IsComplex := by
    intro w
    by_contra hw
    have hw' : w.IsReal := by simpa using hw
    have : Nonempty {v : InfinitePlace K // v.IsReal} := ⟨⟨w, hw'⟩⟩
    exact (Nat.ne_of_gt Fintype.card_pos) hr
  intro φ
  let w := InfinitePlace.mk φ
  have hp := prod_eq_abs_norm (x : K)
  rw [Finset.prod_eq_single w (fun v _ hv => (hv (Fintype.card_le_one_iff.mp hcard v w)).elim)
    (fun h => (h (Finset.mem_univ _)).elim), (hcomplex w).mult_eq_two] at hp
  have hnorm : ‖φ (x : K)‖ ^ 2 = (elementNorm K x : ℝ) := by
    change w (x : K) ^ 2 = _
    rw [hp, ← Algebra.coe_norm_int, Rat.cast_abs, Rat.cast_intCast, ← Int.cast_abs,
      ← Int.natCast_natAbs, Int.cast_natCast, elementNorm]
  have hBR : (elementNorm K x : ℝ) ≤ B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  nlinarith [norm_nonneg (φ (x : K)), mul_nonneg (sub_nonneg.mpr hB1)
    (show (0 : ℝ) ≤ B by positivity)]

private theorem mem_test (hc : nrComplexPlaces K = 1)
    (hdeg : Module.finrank ℚ K = 2) (J : (Ideal (𝓞 K))⁰) (n : ℕ) (x : 𝓞 K) :
    x ∈ normTest K J n ↔
      x ∈ (J : Ideal (𝓞 K)) ^ 4 ∧ 0 < elementNorm K x ∧
        elementNorm K x ≤ n * idealNorm K J ^ 4 := by
  classical
  rw [normTest, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rw [elementsUpTo, Set.Finite.mem_toFinset]
  exact ⟨x.isIntegral_coe, embedding_bound hc hdeg x h.2.1 h.2.2⟩

private theorem element_from_ideal (A I : (Ideal (𝓞 K))⁰)
    (hI : ClassGroup.mk0 I = (ClassGroup.mk0 A)⁻¹) :
    ∃ x ∈ (A : Ideal (𝓞 K)),
      0 < elementNorm K x ∧ elementNorm K x = idealNorm K I * idealNorm K A := by
  have h : ClassGroup.mk0 (A * I) = 1 := by rw [map_mul, hI, mul_inv_cancel]
  have hp := (ClassGroup.mk0_eq_one_iff (A * I).property).mp h
  obtain ⟨x, hx⟩ := hp.principal
  change (↑(A * I) : Ideal (𝓞 K)) = Ideal.span {x} at hx
  have hn : elementNorm K x = idealNorm K I * idealNorm K A := by
    rw [elementNorm, ← Ideal.absNorm_span_singleton, ← hx]
    change Ideal.absNorm ((A : Ideal (𝓞 K)) * (I : Ideal (𝓞 K))) = _
    rw [map_mul, mul_comm]
    rfl
  refine ⟨x, Ideal.dvd_span_singleton.mp ⟨I, hx.symm⟩, ?_, hn⟩
  rw [hn]
  exact Nat.mul_pos (idealNorm_pos I) (idealNorm_pos A)

private theorem ideal_from_element (A : (Ideal (𝓞 K))⁰) {x : 𝓞 K}
    (hx : x ∈ (A : Ideal (𝓞 K))) (hpos : 0 < elementNorm K x) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = (ClassGroup.mk0 A)⁻¹ ∧
      elementNorm K x = idealNorm K I * idealNorm K A := by
  obtain ⟨I, hI⟩ := Ideal.dvd_span_singleton.mpr hx
  have hn : elementNorm K x = Ideal.absNorm I * idealNorm K A := by
    rw [elementNorm, ← Ideal.absNorm_span_singleton, hI, map_mul, mul_comm]
    rfl
  let I' : (Ideal (𝓞 K))⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr fun hz => by
    simp [hz, Ideal.absNorm_eq_zero_iff.mpr (rfl : (⊥ : Ideal (𝓞 K)) = ⊥)] at hn
    omega⟩
  have hp : Submodule.IsPrincipal (↑(A * I') : Ideal (𝓞 K)) := by
    change Submodule.IsPrincipal ((A : Ideal (𝓞 K)) * I)
    rw [← hI]
    infer_instance
  have h := (ClassGroup.mk0_eq_one_iff (A * I').property).mpr hp
  rw [map_mul] at h
  exact ⟨I', eq_inv_of_mul_eq_one_right h, hn⟩

private theorem test_iff (hc : nrComplexPlaces K = 1)
    (hdeg : Module.finrank ℚ K = 2) (J : (Ideal (𝓞 K))⁰) (n : ℕ) :
    ((normTest K J n).Nonempty ∧
      ∀ x ∈ normTest K J n, elementNorm K x = n * idealNorm K J ^ 4) ↔
      classMinimum K ((ClassGroup.mk0 J)⁻¹ ^ 4) = n := by
  classical
  let A := J ^ 4
  let m := classMinimum K ((ClassGroup.mk0 J)⁻¹ ^ 4)
  have hA : (ClassGroup.mk0 A)⁻¹ = (ClassGroup.mk0 J)⁻¹ ^ 4 := by
    simp [A, inv_pow]
  have hN : idealNorm K A = idealNorm K J ^ 4 := by
    change Ideal.absNorm ((J : Ideal (𝓞 K)) ^ 4) = _
    exact map_pow Ideal.absNorm _ _
  have hxFor : m ≤ n → ∃ x ∈ normTest K J n, elementNorm K x = m * idealNorm K A := by
    intro hmn
    obtain ⟨I, hI, hmin⟩ := minimum_spec ((ClassGroup.mk0 J)⁻¹ ^ 4)
    obtain ⟨x, hx, hp, hn⟩ := element_from_ideal A I (hI.trans hA.symm)
    change idealNorm K I = m at hmin
    rw [hmin] at hn
    refine ⟨x, (mem_test hc hdeg J n x).mpr ⟨hx, hp, ?_⟩, hn⟩
    rw [hn, ← hN]
    exact Nat.mul_le_mul_right _ hmn
  have hxMin : ∀ x ∈ normTest K J n, m * idealNorm K A ≤ elementNorm K x := by
    intro x hx
    obtain ⟨hx, hp, _⟩ := (mem_test hc hdeg J n x).mp hx
    obtain ⟨I, hI, hn⟩ := ideal_from_element A hx hp
    have hm := minimum_le I
    rw [hI, hA] at hm
    rw [hn]
    exact Nat.mul_le_mul_right _ hm
  change _ ↔ m = n
  constructor
  · rintro ⟨⟨x, hx⟩, hall⟩
    have hmn : m ≤ n := by
      have hh := hxMin x hx
      rw [hall x hx, ← hN] at hh
      exact Nat.le_of_mul_le_mul_right hh (idealNorm_pos A)
    obtain ⟨y, hy, he⟩ := hxFor hmn
    have h := hall y hy
    rw [he, ← hN] at h
    exact Nat.eq_of_mul_eq_mul_right (idealNorm_pos A) h
  · intro hm
    obtain ⟨x, hx, _⟩ := hxFor hm.le
    refine ⟨⟨x, hx⟩, fun y hy => le_antisymm ((mem_test hc hdeg J n y).mp hy).2.2 ?_⟩
    simpa only [hm, hN] using hxMin y hy

end OMA.Mo284560Proof

theorem OMA.solution : type_of% @OMA.S_mo_284560.main := by
  classical
  intro K _ _ d hd hdeg hdisc
  open OMA.Mo284560Proof in
  have hc := complexPlaces_eq_one hd hdeg hdisc
  let s := (Finset.Icc 1 d).filter fun n => n ^ 4 ≤ d ∧
    ∃ J ∈ idealsUpTo K d, (normTest K J n).Nonempty ∧
      ∀ x ∈ normTest K J n, elementNorm K x = n * (idealNorm K J) ^ 4
  change _ = s.card
  rw [← Set.ncard_coe_finset s]
  congr 1
  ext n
  change (∃ C : ClassGroup (𝓞 K), classMinimum K (C ^ 4) = n ∧ n ^ 4 ≤ d) ↔ n ∈ s
  simp only [s, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨C, hC, hnd⟩
    obtain ⟨I, _, hI⟩ := minimum_spec (C ^ 4)
    obtain ⟨J, hJ, hJc⟩ := exists_small_ideal hd hdeg hdisc C⁻¹
    refine ⟨⟨?_, (Nat.le_pow (by decide : 0 < 4)).trans hnd⟩, hnd, J, hJ, ?_⟩
    · simpa only [hI, hC] using (Nat.succ_le_of_lt (idealNorm_pos I))
    · apply (test_iff hc hdeg J n).mpr
      simpa only [hJc, inv_inv] using hC
  · rintro ⟨_, hn, J, _, hJ⟩
    exact ⟨(ClassGroup.mk0 J)⁻¹, (test_iff hc hdeg J n).mp hJ, hn⟩
