import OMAStatements.S_mo_383216

open Complex Filter OMA.S_mo_383216
open scoped BigOperators Pointwise

namespace OMA
namespace TorusDecay

noncomputable section

private abbrev Lattice := ℤ × ℤ
private abbrev Family := Lattice → ℂ

private def length (z : Lattice) : ℝ :=
  ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)

private def radius (z : Lattice) : ℝ := 1 + length z

private def squareWeight (z : Lattice) : ℝ := 1 + (z.1 : ℝ)^2 + (z.2 : ℝ)^2

private def expWeight (c : ℝ) (z : Lattice) : ℝ := Real.exp (c * length z)

private def BoundedCoeffs (W : Lattice → ℝ) (a : Family) : Prop :=
  ∃ C : ℝ, ∀ z, W z * ‖a z‖ ≤ C

private lemma length_nonneg (z : Lattice) : 0 ≤ length z := Nat.cast_nonneg _

private lemma radius_one_le (z : Lattice) : 1 ≤ radius z := by
  unfold radius
  linarith [length_nonneg z]

private lemma length_eq_abs (z : Lattice) :
    length z = |(z.1 : ℝ)| + |(z.2 : ℝ)| := by
  simp only [length, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]

private lemma length_neg (z : Lattice) : length (-z) = length z := by
  simp [length]

private lemma length_split (z w : Lattice) : length z ≤ length w + length (z - w) := by
  simp only [length_eq_abs, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  have h (x y : ℝ) : |x| ≤ |y| + |x - y| := by
    have h := abs_add_le y (x - y)
    rwa [show y + (x - y) = x by ring] at h
  linarith [h (z.1 : ℝ) (w.1 : ℝ), h (z.2 : ℝ) (w.2 : ℝ)]

private lemma radius_split (z w : Lattice) : radius z ≤ radius w * radius (z - w) := by
  unfold radius
  nlinarith [length_split z w, mul_nonneg (length_nonneg w) (length_nonneg (z - w))]

private lemma expWeight_split {c : ℝ} (hc : 0 ≤ c) (z w : Lattice) :
    expWeight c z ≤ expWeight c w * expWeight c (z - w) := by
  rw [expWeight, expWeight, expWeight, ← Real.exp_add, ← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (length_split z w) hc)

private lemma expWeight_one_le {c : ℝ} (hc : 0 ≤ c) (z : Lattice) :
    1 ≤ expWeight c z :=
  Real.one_le_exp (mul_nonneg hc (length_nonneg z))

private lemma squareWeight_le_radius_sq (z : Lattice) : squareWeight z ≤ radius z ^ 2 := by
  simp only [squareWeight, radius, length_eq_abs]
  nlinarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ),
    mul_nonneg (abs_nonneg (z.1 : ℝ)) (abs_nonneg (z.2 : ℝ)),
    sq_abs (z.1 : ℝ), sq_abs (z.2 : ℝ)]

private lemma radius_le_squareWeight (z : Lattice) : radius z ≤ 2 * squareWeight z := by
  simp only [squareWeight, radius, length_eq_abs]
  nlinarith [sq_nonneg (|(z.1 : ℝ)| - 1/2), sq_nonneg (|(z.2 : ℝ)| - 1/2),
    sq_abs (z.1 : ℝ), sq_abs (z.2 : ℝ)]

private lemma smooth_iff (a : Family) :
    a ∈ A_smooth ↔ ∀ k : ℕ, BoundedCoeffs (fun z => radius z ^ k) a := by
  constructor
  · intro ha k
    obtain ⟨C, hC⟩ := ha k
    refine ⟨2^k * C, fun z => ?_⟩
    calc
      radius z ^ k * ‖a z‖ ≤ (2 * squareWeight z)^k * ‖a z‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [radius_one_le z])
          (radius_le_squareWeight z) k) (norm_nonneg _)
      _ = 2^k * (squareWeight z ^ k * ‖a z‖) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC z) (by positivity)
  · intro ha k
    obtain ⟨C, hC⟩ := ha (2*k)
    refine ⟨C, fun z => ?_⟩
    change squareWeight z ^ k * ‖a z‖ ≤ C
    calc
      squareWeight z ^ k * ‖a z‖ ≤ (radius z ^ 2)^k * ‖a z‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold squareWeight; positivity)
          (squareWeight_le_radius_sq z) k) (norm_nonneg _)
      _ ≤ C := by rw [← pow_mul]; exact hC z

private def phase (θ : ℝ) (m n : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * θ * (m : ℂ) * (n : ℂ))

private lemma phase_norm (θ : ℝ) (m n : ℤ) : ‖phase θ m n‖ = 1 := by
  have h : (2 * (Real.pi : ℂ) * Complex.I * θ * (m : ℂ) * (n : ℂ)) =
      ((2 * Real.pi * θ * (m : ℝ) * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [phase, h, Complex.norm_exp_ofReal_mul_I]

private def kernel (θ : ℝ) (a b : Family) (z w : Lattice) : ℂ :=
  a w * b (z - w) * phase θ w.2 (z.1 - w.1)

private lemma norm_kernel (θ : ℝ) (a b : Family) (z w : Lattice) :
    ‖kernel θ a b z w‖ = ‖a w‖ * ‖b (z - w)‖ := by
  simp [kernel, phase_norm]

private lemma norm_twistedStar (θ : ℝ) (a : Family) (z : Lattice) :
    ‖twistedStar θ a z‖ = ‖a (-z)‖ := by
  change ‖star (a (-z)) * phase θ z.1 z.2‖ = _
  simp [phase_norm]

private def coord (first : Bool) (z : Lattice) : ℤ := if first then z.1 else z.2

private def coefficient (first : Bool) (z : Lattice) : ℂ :=
  2 * Real.pi * Complex.I * (coord first z : ℂ)

private def deriv (first : Bool) (a : Family) : Family := fun z => coefficient first z * a z

private lemma coefficient_norm (first : Bool) (z : Lattice) :
    ‖coefficient first z‖ ≤ (2 * Real.pi) * radius z := by
  simp only [coefficient, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le, norm_ofNat, Complex.norm_intCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [radius, length_eq_abs]
  cases first <;> simp only [coord, Bool.false_eq_true, if_false, if_true,
    ← Int.cast_abs] <;> push_cast <;>
    linarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ)]

private lemma bounded_add {W : Lattice → ℝ} (hW : ∀ z, 0 ≤ W z) {a b : Family}
    (ha : BoundedCoeffs W a) (hb : BoundedCoeffs W b) : BoundedCoeffs W (a+b) := by
  obtain ⟨C, hC⟩ := ha
  obtain ⟨D, hD⟩ := hb
  refine ⟨C+D, fun z => ?_⟩
  change W z * ‖a z + b z‖ ≤ C+D
  calc
    _ ≤ W z * (‖a z‖ + ‖b z‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (hW z)
    _ ≤ _ := by rw [mul_add]; exact add_le_add (hC z) (hD z)

private lemma bounded_smul {W : Lattice → ℝ} (c : ℂ) {a : Family}
    (ha : BoundedCoeffs W a) : BoundedCoeffs W (c • a) := by
  obtain ⟨C, hC⟩ := ha
  refine ⟨‖c‖ * C, fun z => ?_⟩
  change W z * ‖c * a z‖ ≤ _
  rw [norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hC z) (norm_nonneg _)

private lemma bounded_star {W : Lattice → ℝ} (hW : ∀ z, W (-z) = W z)
    (θ : ℝ) {a : Family} (ha : BoundedCoeffs W a) : BoundedCoeffs W (twistedStar θ a) := by
  obtain ⟨C, hC⟩ := ha
  refine ⟨C, fun z => ?_⟩
  rw [norm_twistedStar, ← hW z]
  exact hC (-z)

private lemma bounded_deriv {W V : Lattice → ℝ} (hW : ∀ z, 0 ≤ W z)
    (first : Bool) {K : ℝ} (hK : 0 ≤ K) (hWV : ∀ z, W z * radius z ≤ K * V z)
    {a : Family} (ha : BoundedCoeffs V a) : BoundedCoeffs W (deriv first a) := by
  obtain ⟨C, hC⟩ := ha
  refine ⟨(2 * Real.pi * K) * C, fun z => ?_⟩
  simp only [deriv, norm_mul]
  calc
    _ ≤ W z * ((2 * Real.pi * radius z) * ‖a z‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (coefficient_norm first z) (norm_nonneg _)) (hW z)
    _ = (2 * Real.pi) * ((W z * radius z) * ‖a z‖) := by ring
    _ ≤ (2 * Real.pi) * ((K * V z) * ‖a z‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hWV z) (norm_nonneg _))
        (by positivity)
    _ ≤ _ := by
      rw [mul_assoc K, ← mul_assoc (2 * Real.pi)]
      exact mul_le_mul_of_nonneg_left (hC z) (by positivity)

private lemma bounded_mul {W : Lattice → ℝ} (hW : ∀ z, 1 ≤ W z)
    (hsplit : ∀ z w, W z ≤ W w * W (z - w))
    (θ : ℝ) {a b : Family} (ha : Summable (fun z => W z * ‖a z‖))
    (hb : BoundedCoeffs W b) : BoundedCoeffs W (twistedMul θ a b) := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨(∑' w, W w * ‖a w‖) * C, fun z => ?_⟩
  have hnonneg (w : Lattice) : 0 ≤ W w := (by linarith [hW w])
  have hdom (w : Lattice) :
      W z * ‖kernel θ a b z w‖ ≤ (W w * ‖a w‖) * C := by
    rw [norm_kernel]
    calc
      _ ≤ (W w * W (z - w)) * (‖a w‖ * ‖b (z - w)‖) :=
        mul_le_mul_of_nonneg_right (hsplit z w) (by positivity)
      _ = (W w * ‖a w‖) * (W (z - w) * ‖b (z - w)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC (z - w))
        (mul_nonneg (hnonneg w) (norm_nonneg _))
  have hg := ha.mul_right C
  have hn : Summable (fun w => ‖kernel θ a b z w‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w =>
      (le_mul_of_one_le_left (norm_nonneg _) (hW z)).trans (hdom w)) hg
  change W z * ‖∑' w, kernel θ a b z w‖ ≤ _
  calc
    _ ≤ W z * ∑' w, ‖kernel θ a b z w‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hn) (hnonneg z)
    _ = ∑' w, W z * ‖kernel θ a b z w‖ := tsum_mul_left.symm
    _ ≤ ∑' w, (W w * ‖a w‖) * C := (hn.mul_left _).tsum_mono hg hdom
    _ = _ := tsum_mul_right

private lemma summable_product {f g : ℤ → ℝ}
    (hf : Summable f) (hg : Summable g) (hf₀ : ∀ n, 0 ≤ f n) (hg₀ : ∀ n, 0 ≤ g n) :
    Summable (fun z : Lattice => f z.1 * g z.2) := by
  apply (summable_prod_of_nonneg fun z => mul_nonneg (hf₀ z.1) (hg₀ z.2)).mpr
  refine ⟨fun x => hg.mul_left (f x), ?_⟩
  simp_rw [tsum_mul_left]
  exact hf.mul_right _

private lemma summable_inv_square :
    Summable (fun n : ℤ => 1 / (1 + (n.natAbs : ℝ))^2) := by
  have h : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply Summable.of_nat_of_neg <;> simpa [add_comm] using h

private lemma summable_inv_radius :
    Summable (fun z : Lattice => 1 / radius z ^ 4) := by
  have h := summable_product summable_inv_square summable_inv_square
    (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun z => by have := radius_one_le z; positivity)
    (fun z => ?_) h
  have hr : 0 < radius z := lt_of_lt_of_le zero_lt_one (radius_one_le z)
  have h' : (1 + (z.1.natAbs : ℝ)) * (1 + (z.2.natAbs : ℝ)) ≤ radius z ^ 2 := by
    unfold radius length
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) z.1.natAbs, Nat.cast_nonneg (α := ℝ) z.2.natAbs,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) z.1.natAbs) (Nat.cast_nonneg (α := ℝ) z.2.natAbs)]
  rw [one_div_mul_one_div, ← mul_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h' 2)

private lemma summable_smooth (a : Family) (ha : a ∈ A_smooth) (k : ℕ) :
    Summable (fun z => radius z ^ k * ‖a z‖) := by
  obtain ⟨C, hC⟩ := (smooth_iff a).mp ha (k+4)
  refine Summable.of_nonneg_of_le (fun z => by have := radius_one_le z; positivity)
    (fun z => ?_) (summable_inv_radius.mul_left C)
  have hr : 0 < radius z := lt_of_lt_of_le zero_lt_one (radius_one_le z)
  rw [mul_one_div, le_div_iff₀ (pow_pos hr _)]
  simpa only [pow_add, mul_right_comm] using hC z

private lemma smooth_l1 {a : Family} (ha : a ∈ A_smooth) : IsL1 a := by
  simpa only [IsL1, pow_zero, one_mul] using summable_smooth a ha 0

-- adapted from `summable_exp_neg_mul_sq_int` in proofs/mo-143329.lean
private lemma summable_exp_length {c : ℝ} (hc : 0 < c) :
    Summable (fun z : Lattice => expWeight (-c) z) := by
  have hn : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ))) := by
    simpa only [mul_comm (-c), Real.exp_nat_mul] using
      summable_geometric_of_lt_one (Real.exp_pos (-c)).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  have hi : Summable (fun n : ℤ => Real.exp (-c * (n.natAbs : ℝ))) := by
    apply Summable.of_nat_of_neg <;> simpa using hn
  have h := summable_product hi hi (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  simpa only [expWeight, length, Nat.cast_add, mul_add, Real.exp_add] using h

private lemma expWeight_add (c d : ℝ) (z : Lattice) :
    expWeight (c + d) z = expWeight c z * expWeight d z := by
  simp only [expWeight, add_mul, Real.exp_add]

private lemma expWeight_mono {c d : ℝ} (h : c ≤ d) (z : Lattice) :
    expWeight c z ≤ expWeight d z :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (length_nonneg z))

private lemma bounded_exp_mono {c d : ℝ} (h : c ≤ d) {a : Family}
    (ha : BoundedCoeffs (expWeight d) a) : BoundedCoeffs (expWeight c) a := by
  obtain ⟨C, hC⟩ := ha
  exact ⟨C, fun z => (mul_le_mul_of_nonneg_right (expWeight_mono h z) (norm_nonneg _)).trans (hC z)⟩

private lemma summable_exp_coeffs {c d : ℝ} (hcd : d < c) {a : Family}
    (ha : BoundedCoeffs (expWeight c) a) :
    Summable (fun z => expWeight d z * ‖a z‖) := by
  obtain ⟨C, hC⟩ := ha
  refine Summable.of_nonneg_of_le (fun z => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (fun z => ?_) ((summable_exp_length (sub_pos.mpr hcd)).mul_right C)
  calc
    _ = expWeight (- (c - d)) z * (expWeight c z * ‖a z‖) := by
      rw [← mul_assoc, ← expWeight_add, show -(c - d) + c = d by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hC z) (Real.exp_pos _).le

private lemma polynomial_le_exp {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → (1+t)^k ≤ C * Real.exp (c*t) := by
  refine ⟨(k.factorial : ℝ) / c^k * Real.exp c, by positivity, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg hc.le (by positivity : 0 ≤ 1+t)) k
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at h
  calc
    (1 + t)^k ≤ Real.exp c * Real.exp (c * t) * (k.factorial : ℝ) / c^k := by
      apply (le_div_iff₀ (pow_pos hc k)).mpr
      rwa [mul_comm ((1+t)^k)]
    _ = _ := by ring

private lemma alg_subset_hol : A_alg ⊆ A_hol := by
  intro a ha
  have hf : (Function.support a).Finite := ha
  obtain ⟨C, hC⟩ := ((hf.image fun z => expWeight 1 z * ‖a z‖).bddAbove)
  refine ⟨1, zero_lt_one, max 0 C, fun z => ?_⟩
  change expWeight 1 z * ‖a z‖ ≤ max 0 C
  by_cases hz : z ∈ Function.support a
  · exact (hC ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  · change ¬ a z ≠ 0 at hz
    simp [not_ne_iff.mp hz]

private lemma hol_subset_smooth : A_hol ⊆ A_smooth := by
  intro a ha
  obtain ⟨c, hc, C, hC⟩ := ha
  apply (smooth_iff a).mpr
  intro k
  obtain ⟨D, hD, hbound⟩ := polynomial_le_exp hc k
  refine ⟨D * C, fun z => ?_⟩
  exact (mul_le_mul_of_nonneg_right (hbound (length z) (length_nonneg z)) (norm_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC z) hD)

private lemma alg_zero : (0 : Family) ∈ A_alg := by
  simp [A_alg]

private lemma alg_unit : unitElem ∈ A_alg := by
  classical
  change (Function.support unitElem).Finite
  refine (Set.finite_singleton ((0, 0) : Lattice)).subset ?_
  intro z hz
  by_contra h
  exact hz (if_neg h)

private lemma alg_l1 {a : Family} (ha : a ∈ A_alg) : IsL1 a := by
  exact smooth_l1 (hol_subset_smooth (alg_subset_hol ha))

private lemma alg_add {a b : Family} (ha : a ∈ A_alg) (hb : b ∈ A_alg) :
    a + b ∈ A_alg := by
  exact Function.HasFiniteSupport.add ha hb

private lemma alg_smul (c : ℂ) {a : Family} (ha : a ∈ A_alg) : c • a ∈ A_alg :=
  Function.HasFiniteSupport.smul_right (fun _ : Lattice => c) ha

private lemma alg_deriv (first : Bool) {a : Family} (ha : a ∈ A_alg) :
    deriv first a ∈ A_alg :=
  Function.HasFiniteSupport.fun_mul_right (coefficient first) ha

private lemma alg_star (θ : ℝ) {a : Family} (ha : a ∈ A_alg) : twistedStar θ a ∈ A_alg := by
  have hf : (Function.support a).Finite := ha
  change (Function.support (twistedStar θ a)).Finite
  apply (hf.preimage_embedding (Equiv.neg Lattice).toEmbedding).subset
  intro z hz
  change a (-z) ≠ 0
  intro ha'
  exact hz (norm_eq_zero.mp (by rw [norm_twistedStar, ha', norm_zero]))

private lemma alg_mul (θ : ℝ) {a b : Family} (ha : a ∈ A_alg) (hb : b ∈ A_alg) :
    twistedMul θ a b ∈ A_alg := by
  change (Function.support (twistedMul θ a b)).Finite
  refine (Set.Finite.add ha hb).subset ?_
  intro z hz
  by_contra h
  apply hz
  change (∑' w, kernel θ a b z w) = 0
  calc
    _ = ∑' _ : Lattice, (0 : ℂ) := by
      apply tsum_congr
      intro w
      by_cases hw : a w = 0
      · simp [kernel, hw]
      have hb' : b (z - w) = 0 := by
        by_contra hb'
        have hsum := Set.add_mem_add (show w ∈ Function.support a from hw)
          (show z - w ∈ Function.support b from hb')
        rw [add_comm w, sub_add_cancel] at hsum
        exact h hsum
      simp [kernel, hb']
    _ = 0 := tsum_zero

-- adapted from `exists_finite_atomic_approximation` in proofs/Erdos254.erdos_254.variants.cassels.lean
private lemma alg_dense : IsL1Dense A_alg := by
  classical
  intro a ha ε hε
  obtain ⟨F, hF⟩ := ((tendsto_tsum_compl_atTop_zero (fun z => ‖a z‖)).eventually
    (gt_mem_nhds hε)).exists
  let s : Family := (↑F : Set Lattice).indicator a
  have hs : s ∈ A_alg := F.finite_toSet.subset Set.support_indicator_subset
  refine ⟨s, hs, alg_l1 hs, ?_⟩
  calc
    l1Norm (a - s) =
        ∑' z : Lattice, ((↑F : Set Lattice)ᶜ).indicator (fun z => ‖a z‖) z := by
      apply tsum_congr
      intro z
      by_cases hz : z ∈ F <;> simp [s, hz]
    _ = ∑' z : {z // z ∉ F}, ‖a z‖ := (tsum_subtype _ _).symm
    _ < ε := hF

private lemma dense_of_alg {S : Set Family} (hS : A_alg ⊆ S) : IsL1Dense S := by
  intro a ha ε hε
  obtain ⟨s, hs, hs₁, hεs⟩ := alg_dense a ha ε hε
  exact ⟨s, hS hs, hs₁, hεs⟩

private lemma alg_subalgebra (θ : ℝ) : IsClosedDenseStarSubalg θ A_alg := by
  refine ⟨fun _ => alg_l1, alg_zero, alg_unit, fun _ ha _ hb => alg_add ha hb,
    fun c _ => alg_smul c, fun _ ha _ hb => alg_mul θ ha hb, fun _ => alg_star θ,
    fun _ ha => alg_deriv true ha, fun _ ha => alg_deriv false ha, alg_dense⟩

private lemma hol_add {a b : Family} (ha : a ∈ A_hol) (hb : b ∈ A_hol) : a+b ∈ A_hol := by
  obtain ⟨c, hc, ha⟩ := ha
  obtain ⟨d, hd, hb⟩ := hb
  exact ⟨min c d, lt_min hc hd, bounded_add (fun _ => (Real.exp_pos _).le)
    (bounded_exp_mono (min_le_left _ _) ha) (bounded_exp_mono (min_le_right _ _) hb)⟩

private lemma hol_mul (θ : ℝ) {a b : Family} (ha : a ∈ A_hol) (hb : b ∈ A_hol) :
    twistedMul θ a b ∈ A_hol := by
  obtain ⟨c, hc, ha⟩ := ha
  obtain ⟨d, hd, hb⟩ := hb
  let r := min c d / 2
  have hr : 0 < r := half_pos (lt_min hc hd)
  have hmin : r < min c d := half_lt_self (lt_min hc hd)
  exact ⟨r, hr, bounded_mul (expWeight_one_le hr.le) (expWeight_split hr.le) θ
    (summable_exp_coeffs (hmin.trans_le (min_le_left c d)) ha)
    (bounded_exp_mono (hmin.le.trans (min_le_right c d)) hb)⟩

private lemma hol_deriv (first : Bool) {a : Family} (ha : a ∈ A_hol) :
    deriv first a ∈ A_hol := by
  obtain ⟨c, hc, ha⟩ := ha
  obtain ⟨C, hC, hbound⟩ := polynomial_le_exp (half_pos hc) 1
  refine ⟨c/2, half_pos hc, bounded_deriv (fun _ => (Real.exp_pos _).le) first hC ?_ ha⟩
  intro z
  calc
    _ ≤ expWeight (c/2) z * (C * expWeight (c/2) z) :=
      mul_le_mul_of_nonneg_left (by simpa only [pow_one, radius, expWeight] using hbound (length z) (length_nonneg z))
        (Real.exp_pos _).le
    _ = C * expWeight c z := by
      rw [mul_left_comm, ← expWeight_add, add_halves]

private lemma hol_subalgebra (θ : ℝ) : IsClosedDenseStarSubalg θ A_hol := by
  refine ⟨fun _ ha => smooth_l1 (hol_subset_smooth ha), alg_subset_hol alg_zero,
    alg_subset_hol alg_unit, fun _ ha _ hb => hol_add ha hb, ?_,
    fun _ ha _ hb => hol_mul θ ha hb, ?_,
    fun _ ha => hol_deriv true ha, fun _ ha => hol_deriv false ha,
    dense_of_alg alg_subset_hol⟩
  · intro d a ha
    obtain ⟨c, hc, ha⟩ := ha
    exact ⟨c, hc, bounded_smul d ha⟩
  · intro a ha
    obtain ⟨c, hc, ha⟩ := ha
    exact ⟨c, hc, bounded_star (W := expWeight c) (by simp [expWeight, length_neg]) θ ha⟩

private lemma radius_pow_one_le (k : ℕ) (z : Lattice) : 1 ≤ radius z ^ k :=
  one_le_pow₀ (radius_one_le z)

private lemma smooth_deriv (first : Bool) {a : Family} (ha : a ∈ A_smooth) :
    deriv first a ∈ A_smooth := by
  apply (smooth_iff _).mpr
  intro k
  refine bounded_deriv (fun z => le_trans zero_le_one (radius_pow_one_le k z))
    first zero_le_one (fun z => by rw [one_mul, pow_succ]) ((smooth_iff a).mp ha (k+1))

private lemma smooth_subalgebra (θ : ℝ) : IsClosedDenseStarSubalg θ A_smooth := by
  have hsub := alg_subset_hol.trans hol_subset_smooth
  refine ⟨fun _ => smooth_l1, hsub alg_zero, hsub alg_unit, ?_, ?_, ?_, ?_,
    fun _ ha => smooth_deriv true ha, fun _ ha => smooth_deriv false ha, dense_of_alg hsub⟩
  · intro a ha b hb
    apply (smooth_iff _).mpr
    intro k
    exact bounded_add (fun z => le_trans zero_le_one (radius_pow_one_le k z))
      ((smooth_iff a).mp ha k) ((smooth_iff b).mp hb k)
  · intro c a ha
    apply (smooth_iff _).mpr
    intro k
    exact bounded_smul c ((smooth_iff a).mp ha k)
  · intro a ha b hb
    apply (smooth_iff _).mpr
    intro k
    exact bounded_mul (radius_pow_one_le k) (fun z w => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (le_trans zero_le_one (radius_one_le z)) (radius_split z w) k)
      θ (summable_smooth a ha k) ((smooth_iff b).mp hb k)
  · intro a ha
    apply (smooth_iff _).mpr
    intro k
    exact bounded_star (by simp [radius, length_neg]) θ ((smooth_iff a).mp ha k)

private lemma summable_kernel (θ : ℝ) {a b : Family} (ha : IsL1 a) (hb : IsL1 b)
    (z : Lattice) : Summable (kernel θ a b z) := by
  have ha' : Summable (fun w => ‖a w‖) := ha
  have hb' : Summable (fun w => ‖b w‖) := hb
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => ?_)
    (ha'.mul_right (l1Norm b))
  rw [norm_kernel]
  exact mul_le_mul_of_nonneg_left (hb'.le_tsum (z - w) (fun _ _ => norm_nonneg _))
    (norm_nonneg _)

private lemma coefficient_split (first : Bool) (z w : Lattice) :
    coefficient first z = coefficient first w + coefficient first (z - w) := by
  have h : coord first z = coord first w + coord first (z - w) := by
    cases first <;> simp [coord]
  simp only [coefficient, ← mul_add, ← Int.cast_add, ← h]

private lemma deriv_mul (θ : ℝ) (first : Bool) {a b : Family}
    (ha : a ∈ A_smooth) (hb : b ∈ A_smooth) :
    deriv first (twistedMul θ a b) =
      twistedMul θ (deriv first a) b + twistedMul θ a (deriv first b) := by
  funext z
  change coefficient first z * (∑' w, kernel θ a b z w) =
    (∑' w, kernel θ (deriv first a) b z w) + (∑' w, kernel θ a (deriv first b) z w)
  rw [← tsum_mul_left, ← (summable_kernel θ (smooth_l1 (smooth_deriv first ha)) (smooth_l1 hb) z).tsum_add
    (summable_kernel θ (smooth_l1 ha) (smooth_l1 (smooth_deriv first hb)) z)]
  apply tsum_congr
  intro w
  rw [coefficient_split first z w]
  simp only [kernel, deriv]
  ring

private lemma coefficient_star (first : Bool) (z : Lattice) :
    star (coefficient first (-z)) = coefficient first z := by
  have h : coord first (-z) = -coord first z := by cases first <;> rfl
  simp only [coefficient, h, Int.cast_neg, Complex.star_def, map_mul, map_ofNat,
    map_neg, map_intCast, Complex.conj_I, Complex.conj_ofReal]
  ring

private lemma deriv_star (θ : ℝ) (first : Bool) (a : Family) :
    deriv first (twistedStar θ a) = twistedStar θ (deriv first a) := by
  funext z
  change coefficient first z * (star (a (-z)) * phase θ z.1 z.2) =
    star (coefficient first (-z) * a (-z)) * phase θ z.1 z.2
  rw [star_mul, coefficient_star]
  ring

private lemma alg_ssubset_hol : A_alg ⊂ A_hol := by
  rw [ssubset_iff_subset_not_subset]
  refine ⟨alg_subset_hol, ?_⟩
  let a : Family := fun z => Real.exp (-length z)
  have ha : a ∈ A_hol := by
    refine ⟨1, zero_lt_one, 1, fun z => ?_⟩
    change expWeight 1 z * ‖(Real.exp (-length z) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, expWeight, one_mul,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  intro h
  have hf : (Function.support a).Finite := h ha
  have hu : Function.support a = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    change (Real.exp (-length z) : ℂ) ≠ 0
    exact_mod_cast (Real.exp_ne_zero _)
  rw [hu] at hf
  exact Set.infinite_univ hf

private lemma smooth_witness : (fun z : Lattice => (Real.exp (-Real.sqrt (length z)) : ℂ)) ∈ A_smooth := by
  apply (smooth_iff _).mpr
  intro k
  obtain ⟨C, hC, hbound⟩ := polynomial_le_exp zero_lt_one (2*k)
  refine ⟨C, fun z => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  let t := Real.sqrt (length z)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = length z := Real.sq_sqrt (length_nonneg z)
  have hr : radius z ≤ (1+t)^2 := by unfold radius; nlinarith
  change radius z ^ k * Real.exp (-t) ≤ C
  calc
    _ ≤ ((1+t)^2)^k * Real.exp (-t) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (le_trans zero_le_one (radius_one_le z)) hr k) (Real.exp_pos _).le
    _ ≤ (C * Real.exp t) * Real.exp (-t) := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_right (by simpa only [one_mul] using hbound t ht) (Real.exp_pos _).le
    _ = C := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma hol_ssubset_smooth : A_hol ⊂ A_smooth := by
  rw [ssubset_iff_subset_not_subset]
  refine ⟨hol_subset_smooth, fun h => ?_⟩
  obtain ⟨c, hc, C, hC⟩ := h smooth_witness
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 / c) C)
  have hnC : C < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hn2 : 2 < c * (n : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_left _ _) hn)
  have ht : length (((n : ℤ)^2), 0) = (n : ℝ)^2 := by
    simp [length_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ))]
  have hz := hC (((n : ℤ)^2), 0)
  change expWeight c (((n : ℤ)^2), 0) *
    ‖(Real.exp (-Real.sqrt (length (((n : ℤ)^2), 0))) : ℂ)‖ ≤ C at hz
  rw [expWeight, ht, Real.sqrt_sq (Nat.cast_nonneg n), Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add] at hz
  have harg : (n : ℝ) ≤ c * (n : ℝ)^2 + -(n : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn2.le) (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  linarith [Real.add_one_le_exp (c * (n : ℝ)^2 + -(n : ℝ))]

end

end TorusDecay
end OMA

open OMA.TorusDecay

theorem OMA.solution : type_of% @OMA.S_mo_383216.main := by
  intro θ
  refine ⟨smooth_subalgebra θ, hol_subalgebra θ, alg_subalgebra θ, ?_, ?_,
    alg_ssubset_hol, hol_ssubset_smooth, ?_⟩
  · intro a ha b hb
    exact ⟨deriv_mul θ true ha hb, deriv_mul θ false ha hb⟩
  · intro a _
    exact ⟨deriv_star θ true a, deriv_star θ false a⟩
  · intro B _ _ Φ hΦ S hS a ha ε hε
    obtain ⟨s, hs, hs₁, hεs⟩ := hS a ha ε hε
    exact ⟨s, hs, (hΦ a s ha hs₁).trans_lt hεs⟩
