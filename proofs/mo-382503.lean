import OMAStatements.S_mo_382503

/-!
# Proof of double-Schur content-product expansion properties

This file proves the five claims in `OMA.S_mo_382503.main`:
1. Reconstruction of the content series from the `(1,1)` and `(2,2)` slices.
2. Identification of slice exponentiation with formal substitution into the exponential series.
3. Coefficient formula for the auxiliary polynomial `numerator`.
4. Holomorphicity (differentiability on `ℂ`) of `numerator`.
5. Non-existence of a double-Schur content-product model for `expSlices counterInput`.
-/

namespace OMA.P_mo_382503

open OMA.S_mo_382503 Finset PowerSeries Matrix

private lemma multiset_exists_cons {α : Type*} [DecidableEq α] {m : Multiset α} (hm : m ≠ 0) :
    ∃ a s, m = a ::ₘ s := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hm
  exact ⟨a, m.erase a, (Multiset.cons_erase ha).symm⟩

private lemma complete_singleton_one (n : ℕ) :
    complete [(1 : Laurent ℂ)] n = 1 := by
  simp only [complete, one_pow, one_mul]
  rw [Finset.sum_eq_single n]
  · simp
  · intro j hj hne
    have : j < n := by
      rw [Finset.mem_range] at hj
      omega
    have hnz : n - j ≠ 0 := by omega
    simp [hnz]
  · intro hn
    exfalso
    apply hn
    simp

private lemma schur_one_singleton (k : ℕ) :
    schur [(1 : Laurent ℂ)] [k] = 1 := by
  simp only [schur, List.length_singleton]
  rw [Matrix.det_unique]
  simp [complete_singleton_one]

private lemma schur_one_pair :
    schur [(1 : Laurent ℂ)] [1, 1] = 0 := by
  simp only [schur, List.length_cons, List.length_nil]
  rw [Matrix.det_fin_two]
  simp [complete_singleton_one]

private lemma rescale_zero (G : PowerSeries ℂ) :
    PowerSeries.rescale 0 G = PowerSeries.C (PowerSeries.coeff 0 G) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp
  | succ n => simp

private lemma rescale_one (G : PowerSeries ℂ) :
    PowerSeries.rescale 1 G = G := by
  apply PowerSeries.ext
  intro n
  simp

private lemma content_zero_of_coeff_zero {G : PowerSeries ℂ}
    (h0 : PowerSeries.coeff 0 G = 0) {d : ℕ} (hd : 0 < d) (p : Nat.Partition d) :
    content G 0 (rows p) = 0 := by
  have hne : p.parts ≠ 0 := by
    intro h
    have := p.parts_sum
    rw [h, Multiset.sum_zero] at this
    omega
  have hrows_ne : rows p ≠ [] := by
    intro h
    have hlen := congr_arg List.length h
    simp only [rows, Multiset.length_sort, List.length_nil, Multiset.card_eq_zero] at hlen
    exact hne hlen
  obtain ⟨k, ks, hrows⟩ := List.exists_cons_of_ne_nil hrows_ne
  have hk_mem : k ∈ p.parts := by
    rw [← Multiset.mem_sort (· ≥ ·), ← rows, hrows]
    exact List.mem_cons_self
  have hk_pos : 0 < k := p.parts_pos hk_mem
  rw [hrows]
  simp only [content]
  have hprod0 : (∏ j ∈ range k, rescale ((j : ℂ) - (0 : ℕ)) G) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hk_pos)
    simp only [CharP.cast_eq_zero, sub_zero, rescale_zero, h0, map_zero]
  rw [hprod0, zero_mul]

private lemma model_eq_of_coeff_zero {G H : PowerSeries ℂ}
    (hG : PowerSeries.coeff 0 G = 0) (hH : PowerSeries.coeff 0 H = 0) :
    model G = model H := by
  funext d e x y
  by_cases hde : d = e
  · subst hde
    simp only [model, ↓reduceIte]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine Finset.sum_congr rfl fun p _ => ?_
      have hp0 : p.parts = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro a ha
        have := p.parts_pos ha
        have := Multiset.le_sum_of_mem ha
        rw [p.parts_sum] at this
        omega
      have hrows : rows p = [] := by simp [rows]
      simp [hrows, content]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [content_zero_of_coeff_zero hG hd p, content_zero_of_coeff_zero hH hd p]
  · simp [model, hde]

private lemma partition_one_unique (p : Nat.Partition 1) :
    p.parts = {1} := by
  have hsum := p.parts_sum
  have hpos : ∀ a ∈ p.parts, 0 < a := fun a ha => p.parts_pos ha
  have hne : p.parts ≠ 0 := by
    intro h; rw [h, Multiset.sum_zero] at hsum; omega
  obtain ⟨a, s, heq⟩ := multiset_exists_cons hne
  rw [heq] at hsum hpos
  have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
  rw [Multiset.sum_cons] at hsum
  have hs : s = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro b hb
    have hbpos := hpos b (Multiset.mem_cons_of_mem hb)
    have hble := Multiset.le_sum_of_mem hb
    omega
  subst hs
  simp only [Multiset.sum_zero, add_zero] at hsum
  subst hsum
  exact heq

private lemma model_one_one (G : PowerSeries ℂ) :
    model G 1 1 [1] [1] = embed (PowerSeries.C (PowerSeries.coeff 0 G)) := by
  simp only [model, ↓reduceIte]
  have hpart : ∀ p : Nat.Partition 1, rows p = [1] := fun p => by
    have hp := partition_one_unique p
    rw [rows, hp]
    simp
  let p0 : Nat.Partition 1 := ⟨{1}, by simp, by simp⟩
  have huniv : (Finset.univ : Finset (Nat.Partition 1)) = {p0} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext1
    exact partition_one_unique p
  rw [huniv, Finset.sum_singleton, hpart p0]
  simp only [schur_one_singleton, one_mul, content, Finset.prod_range_one,
    CharP.cast_eq_zero, sub_zero, rescale_zero, mul_one]

private lemma model_one_one_coeff_zero (G : PowerSeries ℂ) :
    (model G 1 1 [1] [1]).coeff 0 = PowerSeries.coeff 0 G := by
  rw [model_one_one, embed]
  change (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C (PowerSeries.coeff 0 G))).coeff ((0 : ℕ) : ℤ) = _
  rw [HahnSeries.ofPowerSeries_apply_coeff]
  simp

private lemma partition_two_cases (p : Nat.Partition 2) :
    p.parts = {2} ∨ p.parts = {1, 1} := by
  have hsum := p.parts_sum
  have hpos : ∀ a ∈ p.parts, 0 < a := fun a ha => p.parts_pos ha
  have hne : p.parts ≠ 0 := by
    intro h; rw [h, Multiset.sum_zero] at hsum; omega
  obtain ⟨a, s, heq⟩ := multiset_exists_cons hne
  rw [heq] at hsum hpos
  have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
  rw [Multiset.sum_cons] at hsum
  by_cases hs0 : s = 0
  · subst hs0
    simp only [Multiset.sum_zero, add_zero] at hsum
    subst hsum
    left; exact heq
  · obtain ⟨b, t, heqs⟩ := multiset_exists_cons hs0
    rw [heqs] at hsum hpos
    have hb : 0 < b := hpos b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self b t))
    rw [Multiset.sum_cons] at hsum
    have ht0 : t = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro c hc
      have hcpos := hpos c (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc))
      have hcle := Multiset.le_sum_of_mem hc
      omega
    subst ht0
    simp only [Multiset.sum_zero, add_zero] at hsum
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    subst ha1 hb1
    right
    rw [heq, heqs]
    rfl

private lemma model_two_two (G : PowerSeries ℂ) :
    model G 2 2 [1] [1] = embed (PowerSeries.C (PowerSeries.coeff 0 G) * G) := by
  let p2 : Nat.Partition 2 := ⟨{2}, by simp, by simp⟩
  simp only [model, ↓reduceIte]
  rw [Finset.sum_eq_single p2]
  · have hrows : rows p2 = [2] := by simp [rows, p2]
    rw [hrows, schur_one_singleton]
    simp only [one_mul, content, Finset.prod_range_succ, Finset.prod_range_zero,
      CharP.cast_eq_zero, sub_zero, Nat.cast_one, mul_one]
    rw [rescale_zero, rescale_one]
  · intro p _ hne
    rcases partition_two_cases p with h | h
    · exfalso; apply hne; ext1; exact h
    · have hrows : rows p = [1, 1] := by
        simp [rows, h, Multiset.sort_cons]
      rw [hrows, schur_one_pair]
      simp
  · intro h
    exfalso
    exact h (Finset.mem_univ p2)

private lemma model_two_two_coeff (G : PowerSeries ℂ) (n : ℕ) :
    (model G 2 2 [1] [1]).coeff (n : ℤ) = PowerSeries.coeff 0 G * PowerSeries.coeff n G := by
  rw [model_two_two, embed, HahnSeries.ofPowerSeries_apply_coeff]
  simp [PowerSeries.coeff_C_mul]

private lemma model_candidate_model (G : PowerSeries ℂ) :
    model (candidate (model G)) = model G := by
  by_cases h0 : PowerSeries.coeff 0 G = 0
  · have hcand : candidate (model G) = 0 := by
      apply PowerSeries.ext
      intro n
      simp [candidate, reconstruct, model_one_one_coeff_zero, h0]
    rw [hcand]
    exact model_eq_of_coeff_zero (by simp) h0
  · have hcand : candidate (model G) = G := by
      apply PowerSeries.ext
      intro n
      simp only [candidate, reconstruct, coeff_mk, model_one_one_coeff_zero, model_two_two_coeff]
      field_simp [h0]
    rw [hcand]

private lemma realize_mulSlice (A B : Series ℂ) (x y : List (Laurent ℂ)) :
    realize (mulSlice A B) x y = realize A x y * realize B x y := by
  apply PowerSeries.ext
  intro d
  apply PowerSeries.ext
  intro e
  simp only [realize, coeff_mk, PowerSeries.coeff_mul, mulSlice]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k =>
    (mk fun e => A i e x y) * (mk fun e => B k e x y))]
  simp only [map_sum, coeff_mk, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => A i j x y * B (d - i) k x y)]

private lemma realize_convolutionPower (A : Series ℂ) (x y : List (Laurent ℂ)) (r : ℕ) :
    realize (convolutionPower A r) x y = (realize A x y) ^ r := by
  induction r with
  | zero =>
    apply PowerSeries.ext
    intro d
    apply PowerSeries.ext
    intro e
    simp only [convolutionPower, realize, coeff_mk, pow_zero]
    rcases d with _ | d <;> rcases e with _ | e <;> simp [PowerSeries.coeff_one]
  | succ r ih =>
    rw [convolutionPower, realize_mulSlice, ih, pow_succ']

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {b : PowerSeries R}
    (hb : PowerSeries.constantCoeff b = 0) :
    ∀ (r d : ℕ), d < r → PowerSeries.coeff d (b ^ r) = 0 := by
  intro r
  induction r with
  | zero =>
    intro d hd
    omega
  | succ r ih =>
    intro d hd
    rw [pow_succ', PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i b * coeff j (b ^ r))]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [PowerSeries.coeff_zero_eq_constantCoeff, hb]
    · have hdr : d - i < r := by omega
      rw [ih (d - i) hdr, mul_zero]

private lemma expSlices_realize (A : Series ℂ) (x y : List (Laurent ℂ))
    (h0 : ∀ e, A 0 e x y = 0) :
    realize (expSlices A) x y = (exponentialKernel (K := ℂ)).subst (realize A x y) := by
  have hcc : PowerSeries.constantCoeff (realize A x y) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    apply PowerSeries.ext
    intro e
    simp [realize, h0]
  have hb : PowerSeries.HasSubst (realize A x y) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hcc
  apply PowerSeries.ext
  intro d
  rw [PowerSeries.coeff_subst' hb exponentialKernel d]
  have hsupp : Function.support (fun r : ℕ =>
      PowerSeries.coeff r (exponentialKernel (K := ℂ)) •
        PowerSeries.coeff d ((realize A x y) ^ r)) ⊆ (Finset.range (d + 1) : Set ℕ) := by
    intro r hr
    rw [Function.mem_support] at hr
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hdr
    have hlt : d < r := by omega
    rw [coeff_pow_eq_zero_of_lt hcc r d hlt, smul_zero] at hr
    exact hr rfl
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  apply PowerSeries.ext
  intro e
  rw [map_sum]
  conv_lhs => simp only [realize, coeff_mk, expSlices]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← realize_convolutionPower A x y r, realize]
  have hker : PowerSeries.coeff r (exponentialKernel (K := ℂ)) =
      PowerSeries.C (embed (PowerSeries.C ((r.factorial : ℂ)⁻¹))) := by
    simp only [exponentialKernel, PowerSeries.coeff_map, PowerSeries.coeff_exp, scalarHom,
      RingHom.coe_comp, Function.comp_apply, eq_ratCast, one_div, embed]
    congr 2
    push_cast
    rfl
  rw [smul_eq_mul, hker, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  simp

private lemma expSlices_counterInput_1_1 :
    expSlices (K := ℂ) counterInput 1 1 [1] [1] = 0 := by
  simp only [expSlices, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hc0 : convolutionPower (K := ℂ) counterInput 0 1 1 [1] [1] = 0 := by
    simp [convolutionPower]
  have hc1 : convolutionPower (K := ℂ) counterInput 1 1 1 [1] [1] = 0 := by
    simp only [convolutionPower, mulSlice]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
    have hi2 : i < 2 := Finset.mem_range.mp hi
    have hzero : counterInput (K := ℂ) i j [1] [1] = 0 := by
      simp only [counterInput]
      split_ifs with h
      · omega
      · rfl
    rw [hzero, zero_mul]
  rw [hc0, hc1, mul_zero, mul_zero, add_zero]

private lemma expSlices_counterInput_2_2 :
    expSlices (K := ℂ) counterInput 2 2 [1] [1] = parameter := by
  simp only [expSlices, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hc0 : convolutionPower (K := ℂ) counterInput 0 2 2 [1] [1] = 0 := by
    simp [convolutionPower]
  have hc1 : convolutionPower (K := ℂ) counterInput 1 2 2 [1] [1] = parameter := by
    simp only [convolutionPower, mulSlice]
    rw [Finset.sum_eq_single 2]
    · rw [Finset.sum_eq_single 2]
      · simp [counterInput]
      · intro j _ hj
        simp [counterInput, hj]
      · intro h; exfalso; exact h (by simp)
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [counterInput, hi]
    · intro h; exfalso; exact h (by simp)
  have hc2 : convolutionPower (K := ℂ) counterInput 2 2 2 [1] [1] = 0 := by
    simp only [convolutionPower, mulSlice]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = 2 ∧ j = 2
    · obtain ⟨rfl, rfl⟩ := hij
      have h100 : convolutionPower (K := ℂ) counterInput 1 0 0 [1] [1] = 0 := by
        simp [convolutionPower, mulSlice, counterInput]
      change counterInput 2 2 [1] [1] * convolutionPower counterInput 1 0 0 [1] [1] = 0
      rw [h100, mul_zero]
    · have hzero : counterInput (K := ℂ) i j [1] [1] = 0 := by
        simp [counterInput, hij]
      rw [hzero, zero_mul]
  rw [hc0, hc1, hc2]
  simp [embed]

end OMA.P_mo_382503

theorem OMA.solution : type_of% @OMA.S_mo_382503.main := by
  open OMA.S_mo_382503 OMA.P_mo_382503 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A
    constructor
    · rintro ⟨G, hG⟩
      rw [hG, model_candidate_model]
    · intro h
      exact ⟨candidate (expSlices A), h⟩
  · intro A x y h0
    exact expSlices_realize A x y h0
  · intro g d q
    by_cases hg : g = 0
    · simp only [numerator, hg, ↓reduceIte, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hd : d = 2 <;> simp [hd]
    · simp [numerator, hg]
  · intro g q
    by_cases hg : g = 0
    · simp only [numerator, hg, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact (differentiable_id.pow 2).const_mul _
    · simp only [numerator, hg, ↓reduceIte, Polynomial.eval_zero]
      exact differentiable_const 0
  · rintro ⟨G, hG⟩
    have h11 : expSlices (K := ℂ) counterInput 1 1 [1] [1] = model G 1 1 [1] [1] := by
      rw [hG]
    rw [expSlices_counterInput_1_1] at h11
    have hG0 : PowerSeries.coeff 0 G = 0 := by
      have := congr_arg (fun s : Laurent ℂ => s.coeff 0) h11
      simpa [model_one_one_coeff_zero] using this.symm
    have h22 : expSlices (K := ℂ) counterInput 2 2 [1] [1] = model G 2 2 [1] [1] := by
      rw [hG]
    rw [expSlices_counterInput_2_2] at h22
    have hm22 : model G 2 2 [1] [1] = 0 := by
      rw [model_two_two, hG0]
      simp [embed]
    rw [hm22] at h22
    have hcoeff1 := congr_arg (fun s : Laurent ℂ => s.coeff (1 : ℤ)) h22
    simp only [parameter, embed, HahnSeries.coeff_zero] at hcoeff1
    change (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.X : PowerSeries ℂ)).coeff ((1 : ℕ) : ℤ) = 0 at hcoeff1
    rw [HahnSeries.ofPowerSeries_apply_coeff] at hcoeff1
    simp at hcoeff1
