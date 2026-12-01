import OMAStatements.S_mo_58680

namespace OMA.MO58680

open S_mo_58680 Finset Filter
open scoped BigOperators Topology

noncomputable section

private abbrev I := Set.Icc (0 : ℝ) 1
private abbrev A := C(I, ℂ)

/-- For equally spaced nodes of spacing `h`, taking `c = 4 / h` gives the
order-`k` divided differences weighted by `4^k`. -/
private def diff (c : ℝ) (u : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, j => u j
  | k + 1, j => (c : ℂ) * (diff c u k (j + 1) - diff c u k j) / ((k : ℂ) + 1)

private lemma diff_step (c : ℝ) (u : ℕ → ℂ) (k j : ℕ) :
    (c : ℂ) * (diff c u k (j + 1) - diff c u k j) =
      ((k : ℂ) + 1) * diff c u (k + 1) j := by
  have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [diff]
  field_simp

private lemma diff_add (c : ℝ) (u v : ℕ → ℂ) (k j : ℕ) :
    diff c (u + v) k j = diff c u k j + diff c v k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [diff, ih]
    ring

private lemma diff_smul (c : ℝ) (z : ℂ) (u : ℕ → ℂ) (k j : ℕ) :
    diff c (z • u) k j = z * diff c u k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [diff, ih]
    ring

private lemma diff_star (c : ℝ) (u : ℕ → ℂ) (k j : ℕ) :
    diff c (star u) k j = star (diff c u k j) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [diff, ih, star_div₀, star_mul', star_sub, star_add, star_one,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_natCast]

private lemma diff_const (c : ℝ) (z : ℂ) (k j : ℕ) :
    diff c (fun _ => z) (k + 1) j = 0 := by
  induction k generalizing j with
  | zero => simp [diff]
  | succ k ih => rw [diff, ih, ih, sub_self, mul_zero, zero_div]

private lemma diff_congr (c : ℝ) (u v : ℕ → ℂ) (k j : ℕ)
    (h : ∀ i, j ≤ i → i ≤ j + k → u i = v i) :
    diff c u k j = diff c v k j := by
  induction k generalizing j with
  | zero => exact h j le_rfl (by simp)
  | succ k ih =>
    simp only [diff]
    rw [ih (j + 1) (fun i lo hi => h i (by omega) (by omega)),
      ih j (fun i lo hi => h i lo (by omega))]

private lemma diff_mul (c : ℝ) (u v : ℕ → ℂ) (k j : ℕ) :
    diff c (u * v) k j =
      ∑ i ∈ range (k + 1), diff c u i j * diff c v (k - i) (j + i) := by
  induction k generalizing j with
  | zero => simp [diff]
  | succ k ih =>
    let term (i : ℕ) := diff c u i j * diff c v (k + 1 - i) (j + i)
    let first (i : ℕ) := (i : ℂ) * term i
    let second (i : ℕ) := ((k : ℂ) + 1 - i) * term i
    have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    apply (mul_right_inj' hk).mp
    rw [← diff_step, ih, ih, ← sum_sub_distrib, mul_sum]
    calc
      _ = ∑ i ∈ range (k + 1), (first (i + 1) + second i) := by
        apply sum_congr rfl
        intro i hi
        have hle : i ≤ k := by simpa using hi
        have hidx : j + 1 + i = j + (i + 1) := by omega
        have hsub : k + 1 - (i + 1) = k - i := by omega
        have hsub' : k + 1 - i = (k - i) + 1 := by omega
        have hcast : ((k - i : ℕ) : ℂ) = (k : ℂ) - i := Nat.cast_sub hle
        rw [hidx]
        dsimp only [first, second, term]
        rw [hsub, hsub', ← hidx, Nat.cast_add, Nat.cast_one]
        rw [show (k : ℂ) + 1 - i = ((k - i : ℕ) : ℂ) + 1 by rw [hcast]; ring]
        have hv := diff_step c v (k - i) (j + i)
        rw [show j + i + 1 = j + 1 + i by omega] at hv
        linear_combination diff c v (k - i) (j + 1 + i) * diff_step c u i j +
          diff c u i j * hv
      _ = ∑ i ∈ range (k + 2), (first i + second i) := by
        have hfirst : (∑ i ∈ range (k + 2), first i) =
            ∑ i ∈ range (k + 1), first (i + 1) := by
          rw [sum_range_succ' first (k + 1)]
          simp [first]
        have hsecond : (∑ i ∈ range (k + 2), second i) =
            ∑ i ∈ range (k + 1), second i := by
          rw [sum_range_succ second (k + 1)]
          simp [second]
        simp only [sum_add_distrib, hfirst, hsecond]
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        dsimp only [first, second, term]
        ring


private def node (n j : ℕ) : I :=
  ⟨(min j n : ℕ) / ((n : ℝ) + 1), by
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity), one_mul]
      have h : ((min j n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast min_le_right j n
      linarith⟩

private def gridDiff (n : ℕ) (f : A) (k j : ℕ) : ℂ :=
  diff (4 * ((n : ℝ) + 1)) (fun i => f (node n i)) k j

private def component (n k : ℕ) (f : A) : ℝ :=
  if k = 0 then ‖f‖ else ‖fun j : Fin (n + 1 - k) => gridDiff n f k j‖

/-- Add the supremum norm and the maximum absolute weighted divided difference at each
positive order up to the grid size. -/
private def familyNorm (n : ℕ) (f : A) : ℝ :=
  ∑ k ∈ range (n + 1), component n k f

private lemma component_nonneg (n k : ℕ) (f : A) : 0 ≤ component n k f := by
  unfold component
  split <;> exact norm_nonneg _

private lemma familyNorm_nonneg (n : ℕ) (f : A) : 0 ≤ familyNorm n f :=
  sum_nonneg fun k _ => component_nonneg n k f

private lemma component_le (n k : ℕ) (f : A) (hk : k ≤ n) :
    component n k f ≤ familyNorm n f :=
  single_le_sum (fun i _ => component_nonneg n i f) (mem_range.mpr (by omega))

private lemma norm_le_familyNorm (n : ℕ) (f : A) : ‖f‖ ≤ familyNorm n f := by
  simpa [component] using component_le n 0 f (Nat.zero_le n)

private lemma gridDiff_le (n k j : ℕ) (f : A) (hj : j + k ≤ n) :
    ‖gridDiff n f k j‖ ≤ component n k f := by
  by_cases hk : k = 0
  · subst k
    exact f.norm_coe_le_norm _
  · rw [component, if_neg hk]
    exact norm_le_pi_norm (fun i : Fin (n + 1 - k) => gridDiff n f k i)
      ⟨j, by omega⟩

private lemma component_add (n k : ℕ) (f g : A) :
    component n k (f + g) ≤ component n k f + component n k g := by
  by_cases hk : k = 0
  · simp only [component, if_pos hk]
    exact norm_add_le f g
  · simp only [component, if_neg hk]
    have h : (fun j : Fin (n + 1 - k) => gridDiff n (f + g) k j) =
        (fun j : Fin (n + 1 - k) => gridDiff n f k j) +
        (fun j : Fin (n + 1 - k) => gridDiff n g k j) := by
      funext j
      exact diff_add _ _ _ _ _
    rw [h]
    exact norm_add_le _ _

private lemma familyNorm_add (n : ℕ) (f g : A) :
    familyNorm n (f + g) ≤ familyNorm n f + familyNorm n g := by
  simp only [familyNorm, ← sum_add_distrib]
  exact sum_le_sum fun k _ => component_add n k f g

private lemma component_smul (n k : ℕ) (z : ℂ) (f : A) :
    component n k (z • f) = ‖z‖ * component n k f := by
  by_cases hk : k = 0
  · simpa only [component, if_pos hk] using norm_smul z f
  · simp only [component, if_neg hk]
    have h : (fun j : Fin (n + 1 - k) => gridDiff n (z • f) k j) =
        z • (fun j : Fin (n + 1 - k) => gridDiff n f k j) := by
      funext j
      exact diff_smul _ _ _ _ _
    rw [h, norm_smul]

private lemma familyNorm_smul (n : ℕ) (z : ℂ) (f : A) :
    familyNorm n (z • f) = ‖z‖ * familyNorm n f := by
  simp [familyNorm, component_smul, mul_sum]

private lemma component_star (n k : ℕ) (f : A) :
    component n k (star f) = component n k f := by
  by_cases hk : k = 0
  · simpa only [component, if_pos hk] using norm_star f
  · simp only [component, if_neg hk]
    have h : (fun j : Fin (n + 1 - k) => gridDiff n (star f) k j) =
        star (fun j : Fin (n + 1 - k) => gridDiff n f k j) := by
      funext j
      exact diff_star _ _ _ _
    rw [h, norm_star]

private lemma familyNorm_star (n : ℕ) (f : A) :
    familyNorm n (star f) = familyNorm n f := by
  simp [familyNorm, component_star]

private lemma component_one (n k : ℕ) :
    component n k 1 = if k = 0 then 1 else 0 := by
  cases k with
  | zero =>
    have : Nonempty I := ⟨node n 0⟩
    simp [component]
  | succ k =>
    have h : (fun j : Fin (n + 1 - (k + 1)) => gridDiff n 1 (k + 1) j) = 0 := by
      funext j
      exact diff_const _ _ _ _
    simp [component, h]

private lemma familyNorm_one (n : ℕ) : familyNorm n 1 = 1 := by
  simp [familyNorm, component_one]

private lemma continuous_gridDiff (n k j : ℕ) :
    Continuous (fun f : A => gridDiff n f k j) := by
  induction k generalizing j with
  | zero => exact continuous_eval_const _
  | succ k ih =>
    change Continuous (fun f : A => _ * (gridDiff n f k (j + 1) - gridDiff n f k j) / _)
    exact (continuous_const.mul ((ih _).sub (ih _))).div_const _

private lemma continuous_familyNorm (n : ℕ) : Continuous (familyNorm n) := by
  unfold familyNorm
  apply continuous_finsetSum
  intro k _
  change Continuous (fun f : A => component n k f)
  by_cases hk : k = 0
  · simpa only [component, if_pos hk] using (continuous_norm : Continuous (norm : A → ℝ))
  · simp only [component, if_neg hk]
    exact (continuous_pi fun j : Fin (n + 1 - k) => continuous_gridDiff n k j).norm

private lemma gridDiff_zero (n j : ℕ) (f : A) :
    gridDiff n f 0 j = f (node n j) := rfl

private lemma gridDiff_mul (n k j : ℕ) (f g : A) :
    gridDiff n (f * g) k j =
      ∑ i ∈ range (k + 1), gridDiff n f i j * gridDiff n g (k - i) (j + i) :=
  diff_mul _ _ _ _ _

private lemma component_mul (n k : ℕ) (f g : A) :
    component n k (f * g) ≤
      ∑ i ∈ range (k + 1), component n i f * component n (k - i) g := by
  by_cases hk : k = 0
  · subst k
    simpa [component] using norm_mul_le f g
  rw [component, if_neg hk, pi_norm_le_iff_of_nonneg (sum_nonneg fun i _ =>
    mul_nonneg (component_nonneg n i f) (component_nonneg n (k - i) g))]
  intro j
  have hj : (j : ℕ) + k ≤ n := by have := j.isLt; omega
  rw [gridDiff_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  rw [norm_mul]
  exact mul_le_mul (gridDiff_le n i j f (by omega))
    (gridDiff_le n (k - i) (j + i) g (by omega)) (norm_nonneg _) (component_nonneg n i f)

private lemma familyNorm_mul (n : ℕ) (f g : A) :
    familyNorm n (f * g) ≤ familyNorm n f * familyNorm n g := by
  unfold familyNorm
  refine (sum_le_sum fun k _ => component_mul n k f g).trans ?_
  have h := (sum_Ico_Ico_comm 0 (n + 1)
    (fun i k => component n i f * component n (k - i) g)).symm
  simp only [Nat.Ico_zero_eq_range] at h
  rw [h, sum_mul_sum]
  apply sum_le_sum
  intro i hi
  rw [sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  exact sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.sub_le _ _)) (fun j _ _ =>
      mul_nonneg (component_nonneg n i f) (component_nonneg n j g))

private lemma familyNorm_zero (n : ℕ) : familyNorm n 0 = 0 := by
  have h := familyNorm_smul n (0 : ℂ) (0 : A)
  have hz : (0 : ℂ) • (0 : A) = 0 := by
    ext x
    exact mul_zero (0 : ℂ)
  rwa [hz, norm_zero, zero_mul] at h

private def family (n : ℕ) : BanachStarSubalgebra where
  subalg := ⊤
  nrm f := familyNorm n f
  nrm_nonneg f := familyNorm_nonneg n f
  nrm_ge_cstar f := norm_le_familyNorm n f
  nrm_eq_zero f := by
    constructor
    · intro h
      apply Subtype.ext
      change (f : A) = 0
      have hf := norm_le_familyNorm n (f : A)
      rw [h] at hf
      exact norm_eq_zero.mp (le_antisymm hf (norm_nonneg _))
    · rintro rfl
      exact familyNorm_zero n
  nrm_add_le f g := familyNorm_add n f g
  nrm_smul z f := familyNorm_smul n z f
  nrm_mul_le f g := familyNorm_mul n f g
  nrm_one := familyNorm_one n
  nrm_star f := familyNorm_star n f
  complete u hu := by
    let v : ℕ → A := fun k => u k
    have hC : CauchySeq v := Metric.cauchySeq_iff.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun m hm k hk => ?_⟩
      rw [dist_eq_norm]
      exact (norm_le_familyNorm n (v m - v k)).trans_lt (hN m hm k hk)
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hC
    have hsub : Tendsto (fun k => v k - l) atTop (𝓝 0) := by
      simpa only [sub_self] using hl.sub_const l
    have hnorm : Tendsto (fun k => familyNorm n (v k - l)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, familyNorm_zero] using
        (continuous_familyNorm n).continuousAt.tendsto.comp hsub
    refine ⟨⟨l, by trivial⟩, fun ε hε => ?_⟩
    exact eventually_atTop.mp (hnorm.eventually (gt_mem_nhds hε))

private lemma asup_iff (f : A) : f ∈ Asup family ↔ ∃ C : ℝ, ∀ n, familyNorm n f ≤ C := by
  constructor
  · rintro ⟨_, C, hC⟩
    exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
  · rintro ⟨C, hC⟩
    refine ⟨fun _ => by trivial, C, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hC n

private def boundedAlgebra : StarSubalgebra ℂ A where
  carrier := Asup family
  mul_mem' := by
    intro f g hf hg
    obtain ⟨C, hC⟩ := (asup_iff f).mp hf
    obtain ⟨D, hD⟩ := (asup_iff g).mp hg
    refine (asup_iff _).mpr ⟨C * D, fun n => (familyNorm_mul n f g).trans ?_⟩
    exact mul_le_mul (hC n) (hD n) (familyNorm_nonneg _ _)
      ((familyNorm_nonneg 0 f).trans (hC 0))
  one_mem' := (asup_iff _).mpr ⟨1, fun n => (familyNorm_one n).le⟩
  add_mem' := by
    intro f g hf hg
    obtain ⟨C, hC⟩ := (asup_iff f).mp hf
    obtain ⟨D, hD⟩ := (asup_iff g).mp hg
    exact (asup_iff _).mpr ⟨C + D, fun n =>
      (familyNorm_add n f g).trans (add_le_add (hC n) (hD n))⟩
  zero_mem' := (asup_iff _).mpr ⟨0, fun n => (familyNorm_zero n).le⟩
  algebraMap_mem' z := by
    refine (asup_iff _).mpr ⟨‖z‖, fun n => ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, familyNorm_smul, familyNorm_one, mul_one]
  star_mem' := by
    intro f hf
    obtain ⟨C, hC⟩ := (asup_iff f).mp hf
    exact (asup_iff _).mpr ⟨C, fun n => (familyNorm_star n f).le.trans (hC n)⟩

private lemma diff_affine_one (c : ℝ) (p q : ℂ) (j : ℕ) :
    diff c (fun i => p + (i : ℂ) * q) 1 j = (c : ℂ) * q := by
  simp only [diff, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, div_one]
  ring

private lemma diff_affine_high (c : ℝ) (p q : ℂ) (k j : ℕ) :
    diff c (fun i => p + (i : ℂ) * q) (k + 2) j = 0 := by
  induction k generalizing j with
  | zero => rw [diff, diff_affine_one, diff_affine_one, sub_self, mul_zero, zero_div]
  | succ k ih =>
    change (c : ℂ) * (diff c (fun i => p + (i : ℂ) * q) (k + 2) (j + 1) -
      diff c (fun i => p + (i : ℂ) * q) (k + 2) j) / _ = 0
    rw [ih, ih, sub_self, mul_zero, zero_div]

private def a : A :=
  ⟨fun x => ((1 + x.1 : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (continuous_const.add continuous_subtype_val)⟩

private lemma a_norm (x : I) : ‖a x‖ = 1 + x.1 := by
  change ‖((1 + x.1 : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_of_nonneg]
  exact add_nonneg zero_le_one x.2.1

private lemma a_norm_le (x : I) : ‖a x‖ ≤ 2 := by
  rw [a_norm]
  linarith [x.2.2]

private lemma a_ne_zero (x : I) : a x ≠ 0 := by
  have h : 0 < ‖a x‖ := by rw [a_norm]; linarith [x.2.1]
  exact norm_pos_iff.mp h

private lemma gridDiff_a (n k j : ℕ) (hj : j + k ≤ n) :
    gridDiff n a k j =
      diff (4 * ((n : ℝ) + 1)) (fun i => 1 + (i : ℂ) * ((n : ℂ) + 1)⁻¹) k j := by
  apply diff_congr
  intro i _ hi
  have hin := hi.trans hj
  change ((1 + (min i n : ℕ) / ((n : ℝ) + 1) : ℝ) : ℂ) = _
  simp [min_eq_left hin, div_eq_mul_inv]

private lemma gridDiff_a_one (n j : ℕ) (hj : j + 1 ≤ n) :
    gridDiff n a 1 j = 4 := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [gridDiff_a n 1 j hj, diff_affine_one]
  push_cast
  field_simp

private lemma gridDiff_a_high (n k j : ℕ) (hj : j + (k + 2) ≤ n) :
    gridDiff n a (k + 2) j = 0 := by
  rw [gridDiff_a n (k + 2) j hj, diff_affine_high]

private lemma familyNorm_a_le (n : ℕ) : familyNorm n a ≤ 6 := by
  have h₀ : component n 0 a ≤ 2 := by
    change ‖a‖ ≤ 2
    exact (a.norm_le (by norm_num)).mpr a_norm_le
  have h₁ : component n 1 a ≤ 4 := by
    rw [component, if_neg one_ne_zero, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    rw [gridDiff_a_one n j (by have := j.isLt; omega)]
    norm_num
  have h₂ (k : ℕ) : component n (k + 2) a = 0 := by
    rw [component, if_neg (by omega), norm_eq_zero]
    funext j
    exact gridDiff_a_high n k j (by have := j.isLt; omega)
  rw [familyNorm, sum_range_succ']
  cases n with
  | zero =>
    simp only [sum_range_zero, zero_add]
    linarith
  | succ n =>
    rw [sum_range_succ']
    simp only [h₂, sum_const_zero]
    linarith

private lemma a_mem : a ∈ Asup family :=
  (asup_iff a).mpr ⟨6, familyNorm_a_le⟩

-- adapted from `eCharStarSubalgebra_dense` in Fuglede.FugledeConjecture.variants.dim_1.R1.H1.lean
private lemma dense_asup : Dense (Asup family) := by
  have hsep : boundedAlgebra.SeparatesPoints := by
    intro x y hxy
    refine ⟨a, ⟨a, a_mem, rfl⟩, ?_⟩
    intro h
    apply hxy
    apply Subtype.ext
    exact add_left_cancel (Complex.ofReal_injective h)
  intro f
  change f ∈ closure (boundedAlgebra : Set A)
  rw [← StarSubalgebra.topologicalClosure_coe,
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep]
  trivial

private def b : A :=
  ⟨fun x => (a x)⁻¹, a.continuous.inv₀ a_ne_zero⟩

private lemma a_mul_b : a * b = 1 := by
  ext x
  change a x * (a x)⁻¹ = 1
  exact mul_inv_cancel₀ (a_ne_zero x)

private lemma family_stable (n : ℕ) :
    IsHolomorphicallyStable ((family n).subalg : Set A) := by
  intro f _ U h _ hd hU
  have hm : Set.MapsTo f Set.univ U := fun x _ => hU ⟨x, rfl⟩
  refine ⟨⟨h ∘ f, continuousOn_univ.mp (hd.continuousOn.comp f.continuous.continuousOn hm)⟩,
    fun _ => rfl, by trivial⟩

/-- The product formula for the reciprocal has only two terms because the denominator is
affine. -/
private lemma inverse_recur (n k j : ℕ) (hj : j + (k + 1) ≤ n) :
    a (node n j) * gridDiff n b (k + 1) j + 4 * gridDiff n b k (j + 1) = 0 := by
  have h := gridDiff_mul n (k + 1) j a b
  rw [a_mul_b] at h
  have hzero : gridDiff n 1 (k + 1) j = 0 := diff_const _ _ _ _
  rw [hzero] at h
  symm
  calc
    0 = _ := h
    _ = ∑ i ∈ range 2, gridDiff n a i j * gridDiff n b (k + 1 - i) (j + i) := by
      symm
      apply sum_subset (range_mono (by omega))
      intro i hi hi'
      have hi₁ := mem_range.mp hi
      have hi₂ : 2 ≤ i := Nat.le_of_not_gt fun hlt => hi' (mem_range.mpr hlt)
      have ha := gridDiff_a_high n (i - 2) j (by omega)
      rw [show i - 2 + 2 = i by omega] at ha
      rw [ha, zero_mul]
    _ = _ := by
      rw [sum_range_succ _ 1, sum_range_one, gridDiff_a_one n j (by omega)]
      simp only [gridDiff_zero, Nat.sub_zero, add_zero, Nat.add_sub_cancel]

private lemma inverse_lower (n k j : ℕ) (hj : j + k ≤ n) :
    (2 : ℝ) ^ k / 2 ≤ ‖gridDiff n b k j‖ := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, gridDiff_zero]
    change 1 / 2 ≤ ‖(a (node n j))⁻¹‖
    rw [norm_inv, inv_eq_one_div]
    exact one_div_le_one_div_of_le (norm_pos_iff.mpr (a_ne_zero _)) (a_norm_le _)
  | succ k ih =>
    have h := inverse_recur n k j hj
    have heq : a (node n j) * gridDiff n b (k + 1) j = -(4 * gridDiff n b k (j + 1)) := by
      linear_combination h
    have hnorm := congrArg norm heq
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [norm_mul, norm_neg, norm_mul, h4] at hnorm
    have hcompare := mul_le_mul_of_nonneg_right (a_norm_le (node n j))
      (norm_nonneg (gridDiff n b (k + 1) j))
    rw [hnorm] at hcompare
    have hrec := ih (j + 1) (by omega)
    rw [pow_succ]
    linarith

private lemma b_not_mem : b ∉ Asup family := by
  intro hb
  obtain ⟨C, hC⟩ := (asup_iff b).mp hb
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * C) (by norm_num : (1 : ℝ) < 2)
  have hn' := (inverse_lower n n 0 (by omega)).trans
    ((gridDiff_le n n 0 b (by omega)).trans ((component_le n n b le_rfl).trans (hC n)))
  linarith

private lemma not_stable : ¬ IsHolomorphicallyStable (Asup family) := by
  intro h
  have hU : Set.range a ⊆ ({0} : Set ℂ)ᶜ := by
    rintro _ ⟨x, rfl⟩
    exact a_ne_zero x
  have hd : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) ({0} : Set ℂ)ᶜ :=
    differentiableOn_id.inv fun _ hz => hz
  obtain ⟨g, hg, hgmem⟩ := h a a_mem _ _ isOpen_compl_singleton hd hU
  have : g = b := ContinuousMap.ext hg
  exact b_not_mem (this ▸ hgmem)

end

end OMA.MO58680

theorem OMA.solution : type_of% @OMA.S_mo_58680.main := by
  open OMA.MO58680 in
  exact ⟨family, fun n f => subset_closure (by trivial), family_stable,
    dense_asup, not_stable, a, a_mem, b, a_mul_b, b_not_mem⟩
