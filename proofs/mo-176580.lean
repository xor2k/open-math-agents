import OMAStatements.S_mo_176580
import Mathlib

namespace OMA.P176580
open MeasureTheory OMA.S_mo_176580

def mono {n : ℕ} (e : Count n) (x : Vec n) : ℝ := ∏ i, x i ^ e i

noncomputable def coef (n : ℕ) (c : Count n) (p : ℝ) (u : Allocation n c) : ℝ :=
  ∏ i : Fin n, ((c i).choose (u i).val : ℝ) * p ^ ((u i).val) * (1 - p) ^ (c i - (u i).val)

lemma likelihood_expand (n : ℕ) (c : Count n) (p : ℝ) (x y : Vec n) :
    likelihood n c p x y =
      ∑ u : Allocation n c, coef n c p u * (mono (first n c u) x * mono (second n c u) y) := by
  unfold likelihood
  have h1 : ∀ i, (p * x i + (1 - p) * y i) ^ (c i) =
      ∑ u : Fin (c i + 1), (((c i).choose u : ℝ) * p ^ (u : ℕ) * (1 - p) ^ (c i - u)) *
        (x i ^ (u : ℕ) * y i ^ (c i - u)) := by
    intro i
    rw [add_pow, ← Fin.sum_univ_eq_sum_range (fun m => (p * x i) ^ m * ((1 - p) * y i) ^ (c i - m) *
      ((c i).choose m : ℝ))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_pow, mul_pow]
    ring
  simp_rw [h1]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold coef mono first second
  simp only [Finset.prod_mul_distrib]

def bump {n : ℕ} (e : Count n) (i : Fin n) : Count n := fun j => e j + if j = i then 1 else 0

lemma mono_single_mul {n : ℕ} (e : Count n) (i : Fin n) (x : Vec n) :
    x i * mono e x = mono (bump e i) x := by
  unfold mono bump
  have : ∏ j, x j ^ (e j + if j = i then 1 else 0) =
      (∏ j, x j ^ e j) * ∏ j, x j ^ (if j = i then 1 else 0) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => pow_add _ _ _
  have h2 : ∏ j, x j ^ (if j = i then 1 else 0) = x i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [this, h2, mul_comm]

lemma rise_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < rise a k :=
  Finset.prod_pos fun j _ => by positivity

lemma rise_succ (a : ℝ) (k : ℕ) : rise a (k + 1) = rise a k * (a + k) := by
  unfold rise; rw [Finset.prod_range_succ]

lemma mom_single {n : ℕ} (hn : 0 < n) (a : Vec n) (ha : ∀ i, 0 < a i) (u : Count n) (i : Fin n) :
    mom n a (bump u i) =
      mom n a u * ((a i + (u i : ℝ)) / (Finset.univ.sum a + Finset.univ.sum (fun j => (u j : ℝ)))) := by
  have hsum : 0 < Finset.univ.sum a := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.sum_pos (fun j _ => ha j) Finset.univ_nonempty
  have hs : Finset.univ.sum (bump u i) = Finset.univ.sum u + 1 := by
    show ∑ j, (u j + if j = i then 1 else 0) = _
    rw [Finset.sum_add_distrib]
    simp
  have hprod : ∏ j, rise (a j) (bump u i j) = (∏ j, rise (a j) (u j)) * (a i + (u i : ℝ)) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => rise (a j) (bump u i j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => rise (a j) (u j)) (Finset.mem_univ i)]
    have : ∏ j ∈ Finset.univ.erase i, rise (a j) (bump u i j) =
        ∏ j ∈ Finset.univ.erase i, rise (a j) (u j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have : j ≠ i := Finset.ne_of_mem_erase hj
      simp [bump, this]
    rw [this]
    simp only [bump, if_true, rise_succ]
    ring
  unfold mom
  rw [hprod, hs, rise_succ]
  have h1 := rise_pos hsum (Finset.univ.sum u)
  have h2 : 0 < Finset.univ.sum a + (Finset.univ.sum u : ℕ) := by positivity
  have h3 : ((Finset.univ.sum u : ℕ) : ℝ) = Finset.univ.sum (fun j => (u j : ℝ)) := by push_cast; rfl
  rw [← h3]
  field_simp

lemma simplex_ae {n : ℕ} {a : Vec n} {mu : Measure (Vec n)} (hd : dirLaw n a mu) :
    ∀ᵐ x ∂mu, ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  obtain ⟨hprob, hsupp, -⟩ := hd
  have hmeas : MeasurableSet {x : Vec n | (∀ i, 0 ≤ x i) ∧ Finset.univ.sum x = 1} := by
    have h1 : MeasurableSet {x : Vec n | ∀ i, 0 ≤ x i} := by
      have : {x : Vec n | ∀ i, 0 ≤ x i} = ⋂ i, {x : Vec n | 0 ≤ x i} := by ext; simp
      rw [this]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
    have h2 : MeasurableSet {x : Vec n | Finset.univ.sum x = 1} :=
      measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const
    exact h1.inter h2
  have hc := (prob_compl_eq_zero_iff hmeas).mpr hsupp
  rw [ae_iff]
  refine measure_mono_null ?_ hc
  intro x hx hxs
  apply hx
  intro i
  obtain ⟨h0, h1⟩ := hxs
  refine ⟨h0 i, ?_⟩
  rw [← h1]
  exact Finset.single_le_sum (f := x) (fun j _ => h0 j) (Finset.mem_univ i)

lemma mono_meas {n : ℕ} (e : Count n) : Measurable (mono e) := by
  unfold mono
  exact Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _

lemma mono_integrable {n : ℕ} {a : Vec n} {mu : Measure (Vec n)} (hd : dirLaw n a mu) (e : Count n) :
    Integrable (mono e) mu := by
  have : IsProbabilityMeasure mu := hd.1
  refine Integrable.of_bound (mono_meas e).aestronglyMeasurable 1 ?_
  filter_upwards [simplex_ae hd] with x hx
  unfold mono
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (hx i).1 _)]
  exact Finset.prod_le_one (fun i _ => pow_nonneg (hx i).1 _)
    (fun i _ => pow_le_one₀ (hx i).1 (hx i).2)

lemma int_sum {n : ℕ} {a b : Vec n} {mu nu : Measure (Vec n)} (hmu : dirLaw n a mu)
    (hnu : dirLaw n b nu) {ι : Type} [Fintype ι] (K : ι → ℝ) (E1 E2 : ι → Count n) :
    ∫ xy, ∑ u, K u * (mono (E1 u) xy.1 * mono (E2 u) xy.2) ∂(mu.prod nu) =
      ∑ u, K u * (mom n a (E1 u) * mom n b (E2 u)) := by
  have : IsProbabilityMeasure mu := hmu.1
  have : IsProbabilityMeasure nu := hnu.1
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : ∫ x, mono (E1 u) x ∂mu = mom n a (E1 u) := hmu.2.2 (E1 u)
    have h2 : ∫ x, mono (E2 u) x ∂nu = mom n b (E2 u) := hnu.2.2 (E2 u)
    rw [integral_const_mul, integral_prod_mul (mono (E1 u)) (mono (E2 u)), h1, h2]
  · intro u _
    exact ((mono_integrable hmu (E1 u)).mul_prod (mono_integrable hnu (E2 u))).const_mul _

end OMA.P176580


namespace OMA.P176580
open MeasureTheory OMA.S_mo_176580

lemma mom_pos {n : ℕ} (hn : 0 < n) (a : Vec n) (ha : ∀ i, 0 < a i) (u : Count n) :
    0 < mom n a u := by
  have hsum : 0 < Finset.univ.sum a := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.sum_pos (fun j _ => ha j) Finset.univ_nonempty
  unfold mom
  exact div_pos (Finset.prod_pos fun i _ => rise_pos (ha i) _) (rise_pos hsum _)

lemma weight_eq (n : ℕ) (a b : Vec n) (c : Count n) (p : ℝ) (u : Allocation n c) :
    weight n a b c p u = coef n c p u * (mom n a (first n c u) * mom n b (second n c u)) := by
  unfold weight coef
  rw [mul_assoc]

lemma coef_nonneg (n : ℕ) (c : Count n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : Allocation n c) :
    0 ≤ coef n c p u := by
  unfold coef
  refine Finset.prod_nonneg fun i _ => ?_
  have : 0 ≤ 1 - p := by linarith
  positivity

lemma exists_coef_pos (n : ℕ) (c : Count n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ u : Allocation n c, 0 < coef n c p u := by
  by_cases h : p = 0
  · refine ⟨fun i => ⟨0, Nat.succ_pos _⟩, ?_⟩
    unfold coef
    refine Finset.prod_pos fun i _ => ?_
    subst h
    simp only [pow_zero, mul_one, sub_zero, one_pow, Nat.sub_zero, Nat.choose_zero_right,
      Nat.cast_one]
    norm_num
  · have hp : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h)
    refine ⟨fun i => ⟨c i, Nat.lt_succ_self _⟩, ?_⟩
    unfold coef
    refine Finset.prod_pos fun i _ => ?_
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, one_mul]
    positivity

end OMA.P176580

theorem OMA.solution : type_of% @OMA.S_mo_176580.main := by
  intro n a b c p mu nu hn hab hp0 hp1 hmu hnu L Z
  open OMA.P176580 OMA.S_mo_176580 in
  have ha : ∀ i, 0 < a i := fun i => (hab i).1
  have hb : ∀ i, 0 < b i := fun i => (hab i).2
  have hL : ∀ xy : Vec n × Vec n, L xy =
      ∑ u : Allocation n c, coef n c p u * (mono (first n c u) xy.1 * mono (second n c u) xy.2) :=
    fun xy => likelihood_expand n c p xy.1 xy.2
  have hZ : Z = zsum n a b c p := by
    have : Z = ∫ xy, ∑ u : Allocation n c, coef n c p u *
        (mono (first n c u) xy.1 * mono (second n c u) xy.2) ∂(mu.prod nu) :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hL)
    rw [this, int_sum hmu hnu (coef n c p) (first n c) (second n c)]
    unfold zsum
    exact Finset.sum_congr rfl fun u _ => (weight_eq n a b c p u).symm
  have hZpos : 0 < Z := by
    rw [hZ]
    unfold zsum
    obtain ⟨u0, hu0⟩ := exists_coef_pos n c hp0 hp1
    refine Finset.sum_pos' (fun u _ => ?_) ⟨u0, Finset.mem_univ _, ?_⟩
    · rw [weight_eq]
      exact mul_nonneg (coef_nonneg n c hp0 hp1 u)
        (mul_nonneg (mom_pos hn a ha _).le (mom_pos hn b hb _).le)
    · rw [weight_eq]
      exact mul_pos hu0 (mul_pos (mom_pos hn a ha _) (mom_pos hn b hb _))
  refine ⟨hZpos, hZ, fun i => ⟨?_, ?_⟩⟩
  · congr 1
    have hx : ∀ xy : Vec n × Vec n, xy.1 i * L xy =
        ∑ u : Allocation n c, coef n c p u *
          (mono (bump (first n c u) i) xy.1 * mono (second n c u) xy.2) := by
      intro xy
      rw [hL, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← mono_single_mul]
      ring
    have : ∫ xy, xy.1 i * L xy ∂(mu.prod nu) = ∫ xy, ∑ u : Allocation n c, coef n c p u *
          (mono (bump (first n c u) i) xy.1 * mono (second n c u) xy.2) ∂(mu.prod nu) :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hx)
    show ∫ xy, xy.1 i * L xy ∂(mu.prod nu) = _
    rw [this, int_sum hmu hnu (coef n c p) (fun u => bump (first n c u) i) (second n c)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mom_single hn a ha (first n c u) i, weight_eq]
    simp only [first]
    ring
  · congr 1
    have hx : ∀ xy : Vec n × Vec n, xy.2 i * L xy =
        ∑ u : Allocation n c, coef n c p u *
          (mono (first n c u) xy.1 * mono (bump (second n c u) i) xy.2) := by
      intro xy
      rw [hL, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← mono_single_mul]
      ring
    have : ∫ xy, xy.2 i * L xy ∂(mu.prod nu) = ∫ xy, ∑ u : Allocation n c, coef n c p u *
          (mono (first n c u) xy.1 * mono (bump (second n c u) i) xy.2) ∂(mu.prod nu) :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hx)
    show ∫ xy, xy.2 i * L xy ∂(mu.prod nu) = _
    rw [this, int_sum hmu hnu (coef n c p) (first n c) (fun u => bump (second n c u) i)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mom_single hn b hb (second n c u) i, weight_eq]
    ring
