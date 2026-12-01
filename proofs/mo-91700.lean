import OMAStatements.S_mo_91700
import Mathlib

open scoped ComplexOrder
open OMA.S_mo_91700

namespace OMA.Mo91700

open scoped BigOperators

/-- The piecewise linear ramp with transition from (i-1) to (i). -/
private def ramp (i : ℕ) (t : ℝ) : ℝ :=
  max (t - ((i : ℝ) - 1)) 0 - max (t - i) 0

private lemma ramp_zero {i : ℕ} {t : ℝ} (h : t ≤ (i : ℝ) - 1) : ramp i t = 0 := by
  simp [ramp, max_eq_right (show t - ((i : ℝ) - 1) ≤ 0 by linarith),
    max_eq_right (show t - i ≤ 0 by linarith)]

private lemma ramp_one {i : ℕ} {t : ℝ} (h : (i : ℝ) ≤ t) : ramp i t = 1 := by
  rw [ramp, max_eq_left (show 0 ≤ t - ((i : ℝ) - 1) by linarith),
    max_eq_left (show 0 ≤ t - i by linarith)]
  ring

private lemma ramp_nonneg (i : ℕ) (t : ℝ) : 0 ≤ ramp i t := by
  apply sub_nonneg.mpr
  exact max_le_max (by linarith) le_rfl

private lemma ramp_succ_le (i : ℕ) (t : ℝ) : ramp (i + 1) t ≤ ramp i t := by
  by_cases h : (i : ℝ) ≤ t
  · rw [ramp_one h]
    simp only [ramp, Nat.cast_add, Nat.cast_one]
    rcases le_total (t - (i + 1)) 0 with h₀ | h₀
    · rw [max_eq_right h₀, max_eq_left (by linarith : 0 ≤ t - (i + 1 - 1))]
      linarith
    · rw [max_eq_left h₀, max_eq_left (by linarith : 0 ≤ t - (i + 1 - 1))]
      linarith
  · have hi : t ≤ ((i + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
    rw [ramp_zero hi]
    exact ramp_nonneg i t

private lemma sum_bilinear_diag {V E : Type*} [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid E] [Module ℝ E] (D : V →ₗ[ℝ] V →ₗ[ℝ] E)
    (s : Finset ℕ) (p q : ℕ → V)
    (hz : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → D (p i) (q j) = 0) :
    (∑ i ∈ s, D (p i) (q i)) = D (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  symm
  rw [map_sum D, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_sum]
  exact Finset.sum_eq_single_of_mem i hi (hz i hi)

private lemma mod_three_separation {i j : ℕ} (hm : i % 3 = j % 3) (hne : j ≠ i) :
    j + 2 ≤ i + 1 ∨ i + 1 + 2 ≤ j := by
  omega

/-- A bounded zero-product bilinear form balances multiplication by a real function.
The ramp differences have disjoint supports at distance at least two. Grouping adjacent
pairs by their three residue classes gives a bound independent of the number of ramps. -/
private lemma balance {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : C(K, ℝ) →ₗ[ℝ] C(K, ℝ) →ₗ[ℝ] E) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ f g, ‖f‖ ≤ 1 → ‖g‖ ≤ 1 → ‖B f g‖ ≤ M)
    (hz : ∀ f g, f * g = 0 → B f g = 0)
    (t : C(K, ℝ)) (ht : ∀ x, 0 ≤ t x) :
    B t 1 = B 1 t := by
  classical
  let D := B - B.flip
  have hDapply (f g : C(K, ℝ)) : D f g = B f g - B g f := rfl
  have hDzero (f g : C(K, ℝ)) (h : f * g = 0) : D f g = 0 := by
    rw [hDapply, hz _ _ h, hz _ _ (by simpa only [mul_comm] using h), sub_zero]
  have hDnorm (f g : C(K, ℝ)) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) : ‖D f g‖ ≤ 2 * M := by
    rw [hDapply]
    exact (norm_sub_le _ _).trans (by linarith [hB f g hf hg, hB g f hg hf])
  by_contra hne
  have hpos : 0 < ‖D t 1‖ := norm_pos_iff.mpr (by simpa [hDapply, sub_eq_zero] using hne)
  let δ : ℝ := ‖D t 1‖ / (6 * M + 1)
  have hδ : 0 < δ := div_pos hpos (by linarith)
  let u := δ⁻¹ • t
  have hu₀ (x : K) : 0 ≤ u x := mul_nonneg (inv_nonneg.mpr hδ.le) (ht x)
  obtain ⟨N, hN⟩ := exists_nat_gt ‖u‖
  have huN (x : K) : u x ≤ (N : ℝ) := (u.apply_le_norm x).trans hN.le
  let r (i : ℕ) : C(K, ℝ) := ⟨fun x => ramp i (u x), by unfold ramp; fun_prop⟩
  let p (i : ℕ) : C(K, ℝ) := r i - r (i + 1)
  have hr (i : ℕ) (x : K) : r i x = ramp i (u x) := rfl
  have hp (i : ℕ) (x : K) : p i x = ramp i (u x) - ramp (i + 1) (u x) := rfl
  have hpn (i : ℕ) (x : K) : 0 ≤ p i x := sub_nonneg.mpr (ramp_succ_le i (u x))
  have hr₀ : r 0 = 1 := by
    ext x
    exact ramp_one (by exact_mod_cast hu₀ x)
  have hpsum (s : Finset ℕ) (k : ℕ) (hs : s ⊆ Finset.range k) :
      ‖∑ i ∈ s, p i‖ ≤ 1 := by
    apply (ContinuousMap.norm_le _ zero_le_one).2
    intro x
    simp only [ContinuousMap.sum_apply, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => hpn i x)]
    calc
      ∑ i ∈ s, p i x ≤ ∑ i ∈ Finset.range k, p i x :=
        Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ => hpn i x
      _ = r 0 x - r k x := by
        change (∑ i ∈ Finset.range k, (r i x - r (i + 1) x)) = _
        clear hs
        induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih]; ring
      _ ≤ 1 := by rw [hr₀]; exact sub_le_self 1 (ramp_nonneg k (u x))
  have hpsum' (s : Finset ℕ) (hs : s ⊆ Finset.range N) : ‖∑ i ∈ s, p (i + 1)‖ ≤ 1 := by
    rw [← Finset.sum_image (f := p) (g := fun i : ℕ => i + 1)
      (by intro i _ j _ h; exact Nat.add_right_cancel h : Set.InjOn (fun i : ℕ => i + 1) ↑s)]
    apply hpsum _ (N + 1)
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    simpa using hs hi
  have hrsum : (∑ i ∈ Finset.range N, r (i + 1)) = u := by
    ext x
    simp only [ContinuousMap.sum_apply, hr, ramp, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have htel (k : ℕ) :
        (∑ i ∈ Finset.range k, (max (u x - (i : ℝ)) 0 - max (u x - ((i : ℝ) + 1)) 0))
          = max (u x) 0 - max (u x - k) 0 := by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [htel, max_eq_left (hu₀ x), max_eq_right (sub_nonpos.mpr (huN x)), sub_zero]
  have hprod₁ (i : ℕ) : r (i + 1) * (1 - r i) = 0 := by
    ext x
    change ramp (i + 1) (u x) * (1 - ramp i (u x)) = 0
    by_cases hi : (i : ℝ) ≤ u x
    · rw [ramp_one hi, sub_self, mul_zero]
    · have hi' : u x ≤ ((i + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
      rw [ramp_zero hi', zero_mul]
  have hp_above (i : ℕ) (x : K) (h : ((i + 1 : ℕ) : ℝ) ≤ u x) : p i x = 0 := by
    rw [hp, ramp_one (by push_cast at h; linarith : (i : ℝ) ≤ u x), ramp_one h, sub_self]
  have hp_below (i : ℕ) (x : K) (h : u x ≤ (i : ℝ) - 1) : p i x = 0 := by
    rw [hp, ramp_zero h, ramp_zero (by push_cast; linarith), sub_self]
  have hprod₂ (i : ℕ) : r (i + 2) * p i = 0 := by
    ext x
    change ramp (i + 2) (u x) * p i x = 0
    by_cases hi : ((i + 1 : ℕ) : ℝ) ≤ u x
    · rw [hp_above i x hi, mul_zero]
    · have hi' : u x ≤ ((i + 2 : ℕ) : ℝ) - 1 := by push_cast at hi ⊢; linarith
      rw [ramp_zero hi', zero_mul]
  have hdisj (i j : ℕ) (h : i + 2 ≤ j) : p i * p j = 0 := by
    ext x
    change p i x * p j x = 0
    by_cases hx : ((i + 1 : ℕ) : ℝ) ≤ u x
    · rw [hp_above i x hx, zero_mul]
    · have hij : (i : ℝ) + 2 ≤ j := by exact_mod_cast h
      rw [hp_below j x (by push_cast at hx; linarith), mul_zero]
  have hstep (i : ℕ) : D (r (i + 1)) 1 = D (p (i + 1)) (p i) := by
    have h₁ := hDzero _ _ (hprod₁ i)
    rw [map_sub, sub_eq_zero] at h₁
    have h₂ : D (r (i + 1)) (r (i + 1)) = 0 := by rw [hDapply, sub_self]
    have h₃ := hDzero _ _ (hprod₂ i)
    calc
      D (r (i + 1)) 1 = D (r (i + 1)) (r i) := h₁
      _ = D (r (i + 1)) (p i) := by
        change D (r (i + 1)) (r i) = D (r (i + 1)) (r i - r (i + 1))
        rw [map_sub, h₂, sub_zero]
      _ = D (p (i + 1)) (p i) := by
        change D (r (i + 1)) (p i) = D (r (i + 1) - r (i + 2)) (p i)
        have hsub : D (r (i + 1) - r (i + 2)) (p i) =
            D (r (i + 1)) (p i) - D (r (i + 2)) (p i) :=
          congrArg (fun L : C(K, ℝ) →ₗ[ℝ] E => L (p i)) (map_sub D _ _)
        rw [hsub, h₃, sub_zero]
  let color (i : ℕ) : Fin 3 := ⟨i % 3, Nat.mod_lt i (by decide)⟩
  let F (k : Fin 3) := (Finset.range N).filter (fun i => color i = k)
  have hF (k : Fin 3) : F k ⊆ Finset.range N := Finset.filter_subset _ _
  have hcolor (k : Fin 3) :
      (∑ i ∈ F k, D (p (i + 1)) (p i)) =
        D (∑ i ∈ F k, p (i + 1)) (∑ i ∈ F k, p i) := by
    apply sum_bilinear_diag D
    intro i hi j hj hji
    apply hDzero
    have him : color i = k := (Finset.mem_filter.mp hi).2
    have hjm : color j = k := (Finset.mem_filter.mp hj).2
    have hmod : i % 3 = j % 3 := congrArg Fin.val (him.trans hjm.symm)
    rcases mod_three_separation hmod hji with h | h
    · exact (mul_comm _ _).trans (hdisj j (i + 1) h)
    · exact hdisj (i + 1) j h
  have hsum_color (f : ℕ → E) :
      (∑ i ∈ Finset.range N, f i) = ∑ k : Fin 3, ∑ i ∈ F k, f i := by
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (g := color)
      (fun _ _ => Finset.mem_univ _) f
  have hsum_steps :
      D u 1 = ∑ i ∈ Finset.range N, D (p (i + 1)) (p i) := by
    calc
      D u 1 = D (∑ i ∈ Finset.range N, r (i + 1)) 1 :=
        congrArg (fun f => D f 1) hrsum.symm
      _ = ∑ i ∈ Finset.range N, D (r (i + 1)) 1 := by
        rw [map_sum D, LinearMap.sum_apply]
      _ = _ := Finset.sum_congr rfl fun i _ => hstep i
  have hsum_grouped :
      D u 1 = ∑ k : Fin 3, D (∑ i ∈ F k, p (i + 1)) (∑ i ∈ F k, p i) :=
    hsum_steps.trans ((hsum_color (fun i => D (p (i + 1)) (p i))).trans
      (Finset.sum_congr rfl fun k _ => hcolor k))
  have hbound : ‖D u 1‖ ≤ 6 * M := by
    rw [hsum_grouped]
    apply (norm_sum_le _ _).trans
    calc
      ∑ k : Fin 3, ‖D (∑ i ∈ F k, p (i + 1)) (∑ i ∈ F k, p i)‖
          ≤ ∑ _ : Fin 3, 2 * M :=
        Finset.sum_le_sum fun k _ => hDnorm _ _ (hpsum' _ (hF k)) (hpsum _ _ (hF k))
      _ = 6 * M := by simp; ring
  have htu : t = δ • u := by
    change t = δ • (δ⁻¹ • t)
    rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  have hh : ‖D t 1‖ ≤ δ * (6 * M) := by
    rw [htu, map_smul, LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg hδ.le]
    exact mul_le_mul_of_nonneg_left hbound hδ.le
  have he : δ * (6 * M + 1) = ‖D t 1‖ := div_mul_cancel₀ _ (by linarith)
  linarith

section PositiveMaps

variable {A C : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  (φ : A →ₚ[ℂ] C)

-- adapted from `cp_map_star` in proofs/mo-252765.lean
private lemma positive_map_star (a : A) : φ (star a) = star (φ a) := by
  obtain ⟨y, hy_nonneg, _, hy⟩ := CStarAlgebra.exists_sum_four_nonneg a
  have hys (i : Fin 4) : star (y i) = y i := (hy_nonneg i).isSelfAdjoint.star_eq
  have hφys (i : Fin 4) : star (φ (y i)) = φ (y i) :=
    (φ.map_nonneg (hy_nonneg i)).isSelfAdjoint.star_eq
  rw [hy]
  simp only [star_sum, star_smul, map_sum, map_smul, hys, hφys]

omit [StarOrderedRing A] [StarOrderedRing C] in
private lemma map_real_smul (r : ℝ) (a : A) : φ (r • a) = r • φ a := by
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]

omit [StarOrderedRing A] [StarOrderedRing C] in
private lemma associativity_iff :
    (∀ a b c : A, φ (a * b) * φ c = φ a * φ (b * c)) ↔
      (∀ a b : A, φ a * φ b = φ 1 * φ (a * b)) := by
  constructor
  · intro h a b
    simpa using h 1 a b
  · intro h a b c
    rw [h (a * b) c, h a (b * c), mul_assoc]

/-- Balancing on the spectrum moves a positive element from the first factor to the second. -/
private lemma weighted_mul_of_nonneg
    (hz : ∀ a b : A, a * b = 0 → φ a * φ b = 0)
    (a b : A) (ha : 0 ≤ a) :
    φ a * φ b = φ 1 * φ (a * b) := by
  let L : C(spectrum ℝ a, ℝ) →⋆ₐ[ℝ] A := cfcHom ha.isSelfAdjoint
  let B : C(spectrum ℝ a, ℝ) →ₗ[ℝ] C(spectrum ℝ a, ℝ) →ₗ[ℝ] C :=
    LinearMap.mk₂ ℝ (fun f g => φ (L f) * φ (L g * b))
      (fun f g k => by simp only [map_add, add_mul])
      (fun r f g => by simp only [map_smul, map_real_smul, smul_mul_assoc])
      (fun f g k => by simp only [map_add, add_mul, mul_add])
      (fun r f g => by simp only [map_smul, smul_mul_assoc, map_real_smul, mul_smul_comm])
  have hB (f g : C(spectrum ℝ a, ℝ)) : B f g = φ (L f) * φ (L g * b) := rfl
  have hzero (f g : C(spectrum ℝ a, ℝ)) (hfg : f * g = 0) : B f g = 0 := by
    rw [hB]
    apply hz
    rw [← mul_assoc, ← map_mul, hfg, map_zero, zero_mul]
  obtain ⟨K, hK⟩ := φ.exists_norm_apply_le
  let M : ℝ := (K : ℝ) * ((K : ℝ) * ‖b‖)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hL (f : C(spectrum ℝ a, ℝ)) : ‖L f‖ = ‖f‖ :=
    norm_cfcHom a f ha.isSelfAdjoint
  have hbound (f g : C(spectrum ℝ a, ℝ)) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
      ‖B f g‖ ≤ M := by
    have hf' : ‖φ (L f)‖ ≤ (K : ℝ) := by
      calc
        _ ≤ (K : ℝ) * ‖L f‖ := hK _
        _ ≤ (K : ℝ) * 1 := mul_le_mul_of_nonneg_left ((hL f).le.trans hf) K.2
        _ = _ := mul_one _
    have hg' : ‖L g * b‖ ≤ ‖b‖ := by
      calc
        _ ≤ ‖L g‖ * ‖b‖ := norm_mul_le _ _
        _ ≤ 1 * ‖b‖ := mul_le_mul_of_nonneg_right ((hL g).le.trans hg) (norm_nonneg b)
        _ = _ := one_mul _
    rw [hB]
    exact (norm_mul_le _ _).trans
      (mul_le_mul hf' ((hK _).trans (mul_le_mul_of_nonneg_left hg' K.2)) (norm_nonneg _) K.2)
  let t : C(spectrum ℝ a, ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ a)
  have ht (x : spectrum ℝ a) : 0 ≤ t x :=
    (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) a ha.isSelfAdjoint).mp ha x.1 x.2
  have hLt : L t = a := cfcHom_id ha.isSelfAdjoint
  simpa only [hB, hLt, map_one, one_mul] using balance B hM hbound hzero t ht

private lemma weighted_mul
    (hz : ∀ a b : A, a * b = 0 → φ a * φ b = 0) (a b : A) :
    φ a * φ b = φ 1 * φ (a * b) := by
  obtain ⟨y, hy₀, _, hy⟩ := CStarAlgebra.exists_sum_four_nonneg a
  have hi (i : Fin 4) : φ (y i) * φ b = φ 1 * φ (y i * b) :=
    weighted_mul_of_nonneg φ hz _ b (hy₀ i)
  rw [hy]
  simp only [map_sum, Finset.sum_mul, map_smul, smul_mul_assoc, Finset.mul_sum, mul_smul_comm, hi]

omit [StarOrderedRing A] [StarOrderedRing C] in
private lemma weight_commute
    (hm : ∀ a b : A, φ a * φ b = φ 1 * φ (a * b)) (a : A) :
    Commute (φ 1) (φ a) := by
  show φ 1 * φ a = φ a * φ 1
  simpa using (hm a 1).symm

private lemma mul_le_mul_left_of_commute {a b h : C} (hle : a ≤ b) (hh : 0 ≤ h)
    (ha : Commute h a) (hb : Commute h b) : h * a ≤ h * b := by
  rw [← sub_nonneg, ← mul_sub]
  exact (hb.sub_right ha).mul_nonneg hh (sub_nonneg.mpr hle)

private lemma norm_mul_bound
    (hm : ∀ a b : A, φ a * φ b = φ 1 * φ (a * b)) (a b : A) :
    ‖φ (a * b)‖ ≤ ‖a‖ * ‖φ b‖ := by
  have h₁ : 0 ≤ φ 1 := φ.map_nonneg zero_le_one
  have hle : star (a * b) * (a * b) ≤ ‖a‖ ^ 2 • (star b * b) := by
    have h := star_left_conjugate_le_conjugate
      (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := a)) b
    simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
      star_mul, mul_assoc] at h ⊢
    exact h
  have hi (x : A) : star (φ x) * φ x = φ 1 * φ (star x * x) := by
    rw [← positive_map_star, hm]
  have hle' : star (φ (a * b)) * φ (a * b) ≤ ‖a‖ ^ 2 • (star (φ b) * φ b) := by
    rw [hi, hi, ← mul_smul_comm, ← map_real_smul]
    exact mul_le_mul_left_of_commute (φ.monotone hle) h₁
      (weight_commute φ hm _) (weight_commute φ hm _)
  have hn := CStarAlgebra.norm_le_norm_of_nonneg_of_le (star_mul_self_nonneg (φ (a * b))) hle'
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)] at hn
  simp only [CStarRing.norm_star_mul_self, ← pow_two, ← mul_pow] at hn
  nlinarith [norm_nonneg (φ (a * b)), mul_nonneg (norm_nonneg a) (norm_nonneg (φ b))]

private lemma kernel_ideal
    (hm : ∀ a b : A, φ a * φ b = φ 1 * φ (a * b)) :
    IsClosed {a : A | φ a = 0} ∧
      (∀ a x : A, φ x = 0 → φ (a * x) = 0) ∧
      (∀ a x : A, φ x = 0 → φ (x * a) = 0) ∧
      (∀ x : A, φ x = 0 → φ (star x) = 0) := by
  have hleft (a x : A) (hx : φ x = 0) : φ (a * x) = 0 := by
    have hb := norm_mul_bound φ hm a x
    rw [hx, norm_zero, mul_zero, norm_le_zero_iff] at hb
    exact hb
  have hstar (x : A) (hx : φ x = 0) : φ (star x) = 0 := by
    rw [positive_map_star, hx, star_zero]
  refine ⟨isClosed_eq (map_continuous φ) continuous_const, hleft, ?_, hstar⟩
  intro a x hx
  simpa only [star_mul, star_star] using hstar _ (hleft (star a) (star x) (hstar x hx))

private noncomputable def cutoff {T : Type} [CStarAlgebra T] (r : ℝ) (x : T) : T :=
  cfc (fun t : ℝ => max (t - r) 0) x

private lemma cutoff_nonneg {T : Type} [CStarAlgebra T] [PartialOrder T] [StarOrderedRing T]
    (r : ℝ) (x : T) : 0 ≤ cutoff r x :=
  cfc_nonneg fun _ _ => le_max_right _ _

private lemma cutoff_ne_zero {T : Type} [CStarAlgebra T] [PartialOrder T] [StarOrderedRing T]
    {r : ℝ} {x : T} (hr : 0 ≤ r) (hx : 0 ≤ x) (hlt : r < ‖x‖) : cutoff r x ≠ 0 := by
  let _ : Nontrivial T := ⟨⟨x, 0, norm_pos_iff.mp (hr.trans_lt hlt)⟩⟩
  have hn := norm_apply_le_norm_cfc (fun t : ℝ => max (t - r) 0) x
    (CStarAlgebra.norm_mem_spectrum_of_nonneg hx) (by fun_prop) hx.isSelfAdjoint
  intro he
  change ‖max (‖x‖ - r) 0‖ ≤ ‖cutoff r x‖ at hn
  rw [he, norm_zero, max_eq_left (sub_nonneg.mpr hlt.le),
    Real.norm_of_nonneg (sub_nonneg.mpr hlt.le)] at hn
  linarith

private lemma cutoff_pow_le {T : Type} [CStarAlgebra T] [PartialOrder T] [StarOrderedRing T]
    {r : ℝ} {x : T} (hr : 0 ≤ r) (hx : 0 ≤ x) (n : ℕ) :
    r ^ n • cutoff r x ≤ x ^ n * cutoff r x := by
  let f : ℝ → ℝ := fun t => max (t - r) 0
  have hf : Continuous f := by dsimp [f]; fun_prop
  change r ^ n • cfc f x ≤ x ^ n * cfc f x
  rw [← cfc_const_mul (r ^ n) f x hf.continuousOn,
    ← cfc_pow_id (R := ℝ) x n hx.isSelfAdjoint,
    ← cfc_mul (fun t : ℝ => t ^ n) f x (by fun_prop) hf.continuousOn]
  apply cfc_mono (hf := (continuous_const.mul hf).continuousOn)
    (hg := ((continuous_id.pow n).mul hf).continuousOn)
  intro t _
  by_cases h : r ≤ t
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr h n) (le_max_right _ _)
  · simp [f, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

/-- A cutoff of the weight gives a nonzero positive map whose kernel is trivial by simplicity. -/
private lemma simple_norm
    (hm : ∀ a b : A, φ a * φ b = φ 1 * φ (a * b))
    (hs : IsSimpleCStar A) (a : A) : ‖φ a‖ = ‖a‖ * ‖φ 1‖ := by
  have hup : ‖φ a‖ ≤ ‖a‖ * ‖φ 1‖ := by simpa using norm_mul_bound φ hm a 1
  refine le_antisymm hup ?_
  by_contra! hlt
  let h := φ 1
  have hh₀ : 0 ≤ h := φ.map_nonneg zero_le_one
  have ha₀ : 0 < ‖a‖ := by
    by_contra! ha
    have hh := norm_nonneg a
    have he : ‖a‖ = 0 := le_antisymm ha hh
    rw [he, zero_mul] at hlt
    exact (not_lt_of_ge (norm_nonneg _)) hlt
  have hratio : ‖φ a‖ / ‖a‖ < ‖h‖ := (div_lt_iff₀ ha₀).2 (by rw [mul_comm]; exact hlt)
  obtain ⟨r, hrL, hrU⟩ := exists_between hratio
  have hr₀ : 0 < r := (div_nonneg (norm_nonneg _) ha₀.le).trans_lt hrL
  have hlt' : ‖φ a‖ < ‖a‖ * r := by
    simpa [mul_comm] using (div_lt_iff₀ ha₀).1 hrL
  obtain ⟨s, hsL, hsU⟩ := exists_between
    (show ‖φ a‖ ^ 2 / r ^ 2 < ‖a‖ ^ 2 from
      (div_lt_iff₀ (by positivity)).2 (by
        rw [← mul_pow]
        exact (sq_lt_sq₀ (norm_nonneg _) (mul_nonneg ha₀.le hr₀.le)).2 hlt'))
  have hs₀ : 0 < s := (div_nonneg (sq_nonneg _) (sq_nonneg _)).trans_lt hsL
  have hstrict : ‖φ a‖ ^ 2 < s * r ^ 2 := (div_lt_iff₀ (by positivity)).1 hsL
  let x := star a * a
  have hx₀ : 0 ≤ x := star_mul_self_nonneg _
  let d := cutoff s x
  let w := cutoff r h
  have hd₀ : 0 ≤ d := cutoff_nonneg _ _
  have hw₀ : 0 ≤ w := cutoff_nonneg _ _
  have hdn : d ≠ 0 := cutoff_ne_zero hs₀.le hx₀
    (by simpa [x, CStarRing.norm_star_mul_self, ← pow_two] using hsU)
  have hwn : w ≠ 0 := cutoff_ne_zero hr₀.le hh₀ hrU
  have hwcomm (b : A) : Commute w (φ b) := (weight_commute φ hm b).cfc_real _
  have hwh : Commute w h := hwcomm 1
  let ψ : A →ₚ[ℂ] C :=
    { toLinearMap := (LinearMap.mulLeft ℂ w).comp φ.toLinearMap
      monotone' := fun b c hbc =>
        mul_le_mul_left_of_commute (φ.monotone hbc) hw₀ (hwcomm b) (hwcomm c) }
  have hψ (b : A) : ψ b = w * φ b := rfl
  have hψm (b c : A) : ψ b * ψ c = ψ 1 * ψ (b * c) := by
    simp only [hψ]
    change (w * φ b) * (w * φ c) = (w * h) * (w * φ (b * c))
    calc
      _ = w * (φ b * w) * φ c := by simp only [mul_assoc]
      _ = w * w * (φ b * φ c) := by rw [(hwcomm b).symm.eq]; simp only [mul_assoc]
      _ = w * w * (h * φ (b * c)) := congrArg (fun z => w * w * z) (hm b c)
      _ = w * (w * h) * φ (b * c) := by simp only [mul_assoc]
      _ = w * (h * w) * φ (b * c) := by rw [hwh.eq]
      _ = _ := by simp only [mul_assoc]
  have hψ1 : ψ 1 ≠ 0 := by
    intro he
    have hh : r • w ≤ h * w := by simpa using cutoff_pow_le hr₀.le hh₀ 1
    have hwz : h * w = 0 := hwh.eq.symm.trans he
    rw [hwz] at hh
    have hz := le_antisymm hh (smul_nonneg hr₀.le hw₀)
    exact hwn ((smul_eq_zero.mp hz).resolve_left hr₀.ne')
  obtain ⟨hclosed, hleft, hright, hstar⟩ := kernel_ideal ψ hψm
  have hinj : ∀ b : A, ψ b = 0 → b = 0 :=
    (hs {b | ψ b = 0} hclosed (map_zero ψ)
      (fun b hb c hc => by change ψ b = 0 at hb; change ψ c = 0 at hc; simp [hb, hc])
      (fun c b hb => by change ψ b = 0 at hb; simp [hb])
      hleft hright hstar).resolve_right (fun hall => hψ1 (hall 1))
  let y := star (φ a) * φ a
  have hy₀ : 0 ≤ y := star_mul_self_nonneg _
  have hy : y = h * φ x := by dsimp [y, h, x]; rw [← positive_map_star, hm]
  have hdx : Commute d x := (Commute.refl x).cfc_real _
  have hφdx : Commute (φ d) (φ x) := by
    show φ d * φ x = φ x * φ d
    rw [hm d x, hm x d, hdx.eq]
  have hφdh : Commute (φ d) h := (weight_commute φ hm d).symm
  have hφdy : Commute (φ d) y := hy ▸ (hφdh.mul_right hφdx)
  have hφd₀ : 0 ≤ φ d := φ.map_nonneg hd₀
  have hdle : s • d ≤ x * d := by simpa using cutoff_pow_le hs₀.le hx₀ 1
  have hlower : s • (h ^ 2 * φ d) ≤ y * φ d := by
    calc
      _ = h ^ 2 * φ (s • d) := by rw [map_real_smul, mul_smul_comm]
      _ ≤ h ^ 2 * φ (x * d) :=
        mul_le_mul_left_of_commute (φ.monotone hdle) (CStarAlgebra.pow_nonneg hh₀ _)
          ((weight_commute φ hm _).pow_left _) ((weight_commute φ hm _).pow_left _)
      _ = h * (φ x * φ d) := by rw [hm, pow_two, mul_assoc]
      _ = _ := by rw [← mul_assoc, hy]
  have hupper : y * φ d ≤ ‖φ a‖ ^ 2 • φ d := by
    have hu := mul_le_mul_left_of_commute hy₀.isSelfAdjoint.le_algebraMap_norm_self hφd₀
      hφdy (Algebra.commute_algebraMap_right ‖y‖ (φ d))
    simpa only [hφdy.eq, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      y, CStarRing.norm_star_mul_self, ← pow_two] using hu
  have hwcomm_sq : Commute w (h ^ 2) := hwh.pow_right _
  have hinter : s • (w * (h ^ 2 * φ d)) ≤ ‖φ a‖ ^ 2 • (w * φ d) := by
    simpa only [mul_smul_comm] using
      mul_le_mul_left_of_commute (hlower.trans hupper) hw₀
        ((hwcomm_sq.mul_right (hwcomm d)).smul_right s) ((hwcomm d).smul_right _)
  have hwle : r ^ 2 • w ≤ w * h ^ 2 := by
    rw [hwcomm_sq.eq]
    exact cutoff_pow_le hr₀.le hh₀ 2
  have hrect : r ^ 2 • (w * φ d) ≤ w * (h ^ 2 * φ d) := by
    have h₁ := (hwcomm d).symm.smul_right (r ^ 2)
    have h₂ := (hwcomm d).symm.mul_right (hφdh.pow_right 2)
    have hl := mul_le_mul_left_of_commute hwle hφd₀ h₁ h₂
    simpa only [h₁.eq, h₂.eq, smul_mul_assoc, mul_assoc] using hl
  have hf := (smul_le_smul_of_nonneg_left hrect hs₀.le).trans hinter
  rw [smul_smul, ← sub_nonneg, ← sub_smul] at hf
  have hq : 0 ≤ w * φ d := (hwcomm d).mul_nonneg hw₀ hφd₀
  have hz := le_antisymm (smul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hstrict.le) hq) hf
  exact hdn (hinj d ((smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hstrict.ne)))

end PositiveMaps

/-- Sandwiching a nonzero entry by matrix units puts every matrix unit in the ideal. -/
private lemma matrix_simple (n : ℕ) : IsSimpleCStar (CStarMatrix (Fin n) (Fin n) ℂ) := by
  classical
  intro S _ h0 hadd _ hleft hright _
  by_cases hz : ∀ x ∈ S, x = 0
  · exact Or.inl hz
  right
  push Not at hz
  obtain ⟨x, hx, hx₀⟩ := hz
  have he : ∃ i j : Fin n, x i j ≠ 0 := by
    by_contra! hc
    exact hx₀ (CStarMatrix.ext hc)
  obtain ⟨i, j, hij⟩ := he
  let E (u v : Fin n) (c : ℂ) : CStarMatrix (Fin n) (Fin n) ℂ :=
    CStarMatrix.ofMatrix (Matrix.single u v c)
  have hE (u v : Fin n) (c : ℂ) : E u v c ∈ S := by
    have h := hright (E j v (1 : ℂ)) _ (hleft (E u i (c / x i j)) x hx)
    change E u i (c / x i j) * x * E j v 1 ∈ S at h
    have heq : E u i (c / x i j) * x * E j v 1 = E u v c := by
      apply CStarMatrix.ofMatrix.symm.injective
      change Matrix.single u i (c / x i j) * CStarMatrix.ofMatrix.symm x *
        Matrix.single j v 1 = Matrix.single u v c
      rw [Matrix.single_mul_mul_single, mul_one]
      change Matrix.single u v (c / x i j * x i j) = Matrix.single u v c
      rw [div_mul_cancel₀ _ hij]
    rwa [heq] at h
  have hsum {ι : Type} (s : Finset ι) (f : ι → CStarMatrix (Fin n) (Fin n) ℂ)
      (hf : ∀ k ∈ s, f k ∈ S) : (∑ k ∈ s, f k) ∈ S := by
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      exact hadd _ (hf k (Finset.mem_insert_self _ _)) _
        (ih fun t ht => hf t (Finset.mem_insert_of_mem ht))
  intro y
  have hy : y = ∑ u : Fin n, ∑ v : Fin n, E u v (y u v) := by
    apply CStarMatrix.ofMatrix.symm.injective
    exact Matrix.matrix_eq_sum_single (CStarMatrix.ofMatrix.symm y)
  rw [hy]
  exact hsum _ _ fun u _ => hsum _ _ fun v _ => hE u v _

private lemma projection_example :
    ∃ (φ : (Fin 2 → ℂ) →ₚ[ℂ] (Fin 2 → ℂ)) (a : Fin 2 → ℂ),
      (∀ x y : Fin 2 → ℂ, x * y = 0 → φ x * φ y = 0) ∧
      ‖φ a‖ < ‖a‖ * ‖φ 1‖ := by
  let φ : (Fin 2 → ℂ) →ₚ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun x _ => x 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      monotone' := fun _ _ h _ => h 0 }
  let a : Fin 2 → ℂ := Pi.single 1 1
  refine ⟨φ, a, ?_, ?_⟩
  · intro x y h
    funext i
    exact congrFun h 0
  · have hφa : φ a = 0 := by
      ext1 i
      change a 0 = 0
      simp [a]
    have hφ1 : φ 1 = 1 := rfl
    have ha : a ≠ 0 := by
      intro h
      have hh := congrFun h (1 : Fin 2)
      simp [a] at hh
    simpa [hφa, hφ1] using norm_pos_iff.mpr ha

end OMA.Mo91700

open OMA.Mo91700 in
theorem OMA.solution : type_of% @OMA.S_mo_91700.main := by
  refine ⟨?_, matrix_simple, projection_example⟩
  intro A C _ _ _ _ _ _ φ
  refine ⟨associativity_iff φ, ?_⟩
  intro hz
  have hm := weighted_mul φ hz
  exact ⟨(associativity_iff φ).mpr hm, norm_mul_bound φ hm,
    kernel_ideal φ hm, simple_norm φ hm⟩
