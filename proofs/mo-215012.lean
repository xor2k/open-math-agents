import OMAStatements.S_mo_215012
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

open Finset OMA.S_mo_215012
open scoped Classical

-- If a deterministic coordinate misses its event, both sides vanish. Otherwise
-- the joint event is the event at the single varying coordinate.
private theorem independent_single {I : Type*} [Fintype I] (p : ℝ)
    (X : I → Bool → ℝ) (j : I) (hX : ∀ i ≠ j, X i true = X i false) :
    independent p X := by
  intro E
  let f (i : I) := avg p (fun b => if X i b ∈ E i then 1 else 0)
  change _ = ∏ i, f i
  by_cases h : ∀ i ≠ j, X i false ∈ E i
  · have hEvent (b : Bool) : (∀ i, X i b ∈ E i) ↔ X j b ∈ E j := by
      refine ⟨fun hAll => hAll j, fun hj i => ?_⟩
      by_cases hi : i = j
      · simpa [hi] using hj
      · cases b with
        | false => exact h i hi
        | true => simpa [hX i hi] using h i hi
    simp only [hEvent]
    rw [Fintype.prod_eq_single j]
    intro i hi
    simp [f, avg, hX i hi, h i hi]
  · push Not at h
    obtain ⟨i, hij, hi⟩ := h
    have hEvent (b : Bool) : ¬ (∀ k, X k b ∈ E k) := by
      intro hAll
      cases b with
      | false => exact hi (hAll i)
      | true => exact hi (by simpa [hX i hij] using hAll i)
    simp only [hEvent, if_false, avg, mul_zero, add_zero]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [f, avg, hX i hij, hi]

private theorem avg_const (p c : ℝ) : avg p (fun _ => c) = c := by
  unfold avg
  ring

private theorem variance_const (p c : ℝ) : variance p (fun _ => c) = 0 := by
  simp [variance, avg_const]

private theorem avg_spike {p : ℝ} (hp : 0 < p) :
    avg p (fun b => if b then 2 / p else 0) = 2 := by
  simp [avg, mul_div_cancel₀ _ hp.ne']

private theorem variance_spike {p : ℝ} (hp : 0 < p) :
    variance p (fun b => if b then 2 / p else 0) = 4 * (1 - p) / p := by
  rw [variance, avg_spike hp]
  simp only [Bool.false_eq_true, if_false, if_true]
  field_simp
  ring

private theorem anchor_bound {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) : 100 ≤ 100 / p := by
  apply (le_div_iff₀ hp).mpr
  linarith

private theorem spike_bound {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    4 * (1 - p) / p ≤ (100 / p + 2)^2 / 100 := by
  calc
    4 * (1 - p) / p ≤ 4 / p := by
      apply div_le_div_of_nonneg_right _ hp.le
      linarith
    _ = (100 / p) / 25 := by ring
    _ ≤ (100 / p + 2)^2 / 100 := by
      have ha := anchor_bound hp hp1
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 100 / p by positivity)]

private theorem five_zero (p : ℝ) : fixedFive p 0 = fun _ => 100 / p := by
  funext b
  simp [fixedFive]

private theorem five_one (p : ℝ) :
    fixedFive p 1 = fun b => if b then 2 / p else 0 := by
  funext b
  norm_num [fixedFive]

private theorem five_other (p : ℝ) {i : Fin 5} (h0 : i ≠ 0) (h1 : i ≠ 1) :
    fixedFive p i = fun _ => 1 / 4 := by
  funext b
  simp [fixedFive, h0, h1]

private theorem five_avg {p : ℝ} (hp : 0 < p) (i : Fin 5) :
    avg p (fixedFive p i) = if i = 0 then 100 / p else if i = 1 then 2 else 1 / 4 := by
  by_cases h0 : i = 0
  · simp [h0, five_zero, avg_const]
  by_cases h1 : i = 1
  · simp [h1, five_one, avg_spike hp]
  · simp [h0, h1, five_other p h0 h1, avg_const]

private theorem five_var {p : ℝ} (hp : 0 < p) (i : Fin 5) :
    variance p (fixedFive p i) = if i = 1 then 4 * (1 - p) / p else 0 := by
  by_cases h0 : i = 0
  · norm_num [h0, five_zero, variance_const]
  by_cases h1 : i = 1
  · simp [h1, five_one, variance_spike hp]
  · simp [h1, five_other p h0 h1, variance_const]

private theorem five_independent_valid {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    independent p (fixedFive p) ∧ valid p (fixedFive p) {0, 1} := by
  refine ⟨independent_single p _ 1 ?_, ?_⟩
  · intro i hi
    by_cases h0 : i = 0
    · simp [h0, five_zero]
    · simp [five_other p h0 hi]
  have hcompl : ({0, 1} : Finset (Fin 5))ᶜ = {2, 3, 4} := by decide
  have avgHeavy : ∑ i ∈ ({0, 1} : Finset (Fin 5)), avg p (fixedFive p i) =
      100 / p + 2 := by
    norm_num [five_avg hp, Finset.sum_insert]
  have varHeavy : ∑ i ∈ ({0, 1} : Finset (Fin 5)), variance p (fixedFive p i) =
      4 * (1 - p) / p := by
    norm_num [five_var hp, Finset.sum_insert]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i b
    by_cases h0 : i = 0
    · rw [h0, five_zero]
      positivity
    by_cases h1 : i = 1
    · rw [h1, five_one]
      cases b <;> simp; positivity
    · rw [five_other p h0 h1]
      norm_num
  · rw [avgHeavy]
    linarith [anchor_bound hp hp1]
  · rw [hcompl, Finset.sum_insert (by decide : 2 ∉ ({3, 4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : 3 ∉ ({4} : Finset (Fin 5))), Finset.sum_singleton]
    have hsmall (i : Fin 5) (h0 : i ≠ 0) (h1 : i ≠ 1) :
        avg p (fixedFive p i) = 1 / 4 := by simp [five_avg hp, h0, h1]
    rw [hsmall 2 (by decide) (by decide), hsmall 3 (by decide) (by decide),
      hsmall 4 (by decide) (by decide)]
    norm_num
  · rw [avgHeavy, varHeavy]
    exact spike_bound hp hp1
  · rw [hcompl]
    have h : ∑ i ∈ ({2, 3, 4} : Finset (Fin 5)), variance p (fixedFive p i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hne : i ≠ 1 := fun e => (by decide : 1 ∉ ({2, 3, 4} : Finset (Fin 5))) (e ▸ hi)
      simp [five_var hp, hne]
    rw [h]
    norm_num

-- The omitted coordinate is a realized minimum. It is the spike coordinate
-- when the spike is absent and a small constant coordinate when it appears.
private theorem five_top_success {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (b : Bool)
    {T : Finset (Fin 5)} (hT : IsTopFour (fun i => fixedFive p i b) T) :
    residual p (fixedFive p) T < 2 ↔ b = true := by
  obtain ⟨j, hj⟩ : ∃ j, Tᶜ = {j} := Finset.card_eq_one.mp (by
    simp [Finset.card_compl, hT.1])
  have hjout : j ∉ T := by
    have : j ∈ Tᶜ := by simp [hj]
    exact Finset.mem_compl.mp this
  have hmem {i : Fin 5} (hi : i ≠ j) : i ∈ T := by
    by_contra hout
    have : i ∈ Tᶜ := Finset.mem_compl.mpr hout
    exact hi (by simpa [hj] using this)
  have h0 : j ≠ 0 := by
    intro he
    have hi : (2 : Fin 5) ∈ T := hmem (by rw [he]; decide)
    have hle := hT.2 2 hi j hjout
    change fixedFive p j b ≤ fixedFive p 2 b at hle
    rw [he, five_zero, five_other p (by decide : (2 : Fin 5) ≠ 0) (by decide)] at hle
    linarith [anchor_bound hp hp1]
  have hspike : (2 : ℝ) ≤ 2 / p := by
    apply (le_div_iff₀ hp).mpr
    linarith
  rw [residual, hj, Finset.sum_singleton, five_avg hp j, if_neg h0]
  cases b with
  | false =>
      have h1 : j = 1 := by
        by_contra hne
        have hle := hT.2 1 (hmem (Ne.symm hne)) j hjout
        change fixedFive p j false ≤ fixedFive p 1 false at hle
        rw [five_other p h0 hne, five_one] at hle
        norm_num at hle
      simp [h1]
  | true =>
      have h1 : j ≠ 1 := by
        intro he
        have hi : (2 : Fin 5) ∈ T := hmem (by rw [he]; decide)
        have hle := hT.2 2 hi j hjout
        change fixedFive p j true ≤ fixedFive p 2 true at hle
        rw [he, five_one, five_other p (by decide : (2 : Fin 5) ≠ 0) (by decide)] at hle
        simp at hle
        linarith
      norm_num [h1]

private theorem five_probability {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (select : Bool → Finset (Fin 5))
    (hselect : ∀ b, IsTopFour (fun i => fixedFive p i b) (select b)) :
    (∑ b : Bool, if residual p (fixedFive p) (select b) < 2 then bern p b else 0) = p := by
  simp only [five_top_success hp hp1 _ (hselect _)]
  simp [Fintype.univ_bool, bern]

private theorem family_other {K : ℕ} (p : ℝ) {j i : Fin K} (hi : i ≠ j) :
    family p j (some i) = fun _ => 0 := by
  funext b
  simp [family, hi]

private theorem family_spike {K : ℕ} (p : ℝ) (j : Fin K) :
    family p j (some j) = fun b => if b then 2 / p else 0 := by
  funext b
  simp [family]

private theorem family_avg_nonneg {K : ℕ} {p : ℝ} (hp : 0 < p) (j : Fin K)
    (i : Option (Fin K)) : 0 ≤ avg p (family p j i) := by
  cases i with
  | none =>
      change 0 ≤ avg p (fun _ => 100 / p)
      rw [avg_const]
      positivity
  | some i =>
      by_cases hi : i = j
      · rw [hi, family_spike, avg_spike hp]
        norm_num
      · rw [family_other p hi, avg_const]

private theorem family_independent_valid {K : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (j : Fin K) : independent p (family p j) ∧ valid p (family p j) {none, some j} := by
  refine ⟨independent_single p _ (some j) ?_, ?_⟩
  · intro i hi
    cases i with
    | none => rfl
    | some i => rw [family_other p (fun e => hi (congrArg some e))]
  have avgHeavy : ∑ i ∈ ({none, some j} : Finset (Option (Fin K))), avg p (family p j i) =
      100 / p + 2 := by
    simp [Finset.sum_insert, family_spike, show family p j none = (fun _ => 100 / p) from rfl,
      avg_const, avg_spike hp]
  have varHeavy : ∑ i ∈ ({none, some j} : Finset (Option (Fin K))),
      variance p (family p j i) = 4 * (1 - p) / p := by
    simp [Finset.sum_insert, family_spike, show family p j none = (fun _ => 100 / p) from rfl,
      variance_const, variance_spike hp]
  have hzero (i : Option (Fin K)) (hi : i ∈ ({none, some j} : Finset (Option (Fin K)))ᶜ) :
      family p j i = fun _ => 0 := by
    cases i with
    | none => simp at hi
    | some i =>
        apply family_other
        intro e
        simp [e] at hi
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i b
    cases i <;> cases b <;> simp [family] <;> positivity
  · rw [avgHeavy]
    linarith [anchor_bound hp hp1]
  · have h : ∑ i ∈ ({none, some j} : Finset (Option (Fin K)))ᶜ, avg p (family p j i) = 0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hzero i hi, avg_const])
    rw [h]
    norm_num
  · rw [avgHeavy, varHeavy]
    exact spike_bound hp hp1
  · have h : ∑ i ∈ ({none, some j} : Finset (Option (Fin K)))ᶜ,
        variance p (family p j i) = 0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hzero i hi, variance_const])
    rw [h]
    norm_num

private theorem family_must_retain {K : ℕ} {p : ℝ} (hp : 0 < p) (j : Fin K)
    {T : Finset (Option (Fin K))} (h : residual p (family p j) T < 2) : some j ∈ T := by
  by_contra hout
  have hle : avg p (family p j (some j)) ≤ residual p (family p j) T :=
    Finset.single_le_sum (f := fun i => avg p (family p j i))
      (fun i _ => family_avg_nonneg hp j i) (Finset.mem_compl.mpr hout)
  rw [family_spike, avg_spike hp] at hle
  exact (not_lt_of_ge hle) h

-- Swapping the two sums counts how many hidden indices each retained set contains.
private theorem retention_average {K r : ℕ} (hK : 0 < K) {d : Rule r K} (hd : validRule d)
    (x : Fin r → Option (Fin K) → ℝ) :
    ∃ j : Fin K, (∑ T : Finset (Option (Fin K)), if some j ∈ T then d x T else 0) ≤
      4 / (K : ℝ) := by
  have hKReal : 0 < (K : ℝ) := by exact_mod_cast hK
  have hsum : (∑ j : Fin K, ∑ T : Finset (Option (Fin K)),
      if some j ∈ T then d x T else 0) ≤ 4 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ T : Finset (Option (Fin K)), (T.eraseNone.card : ℝ) * d x T := by
        apply Finset.sum_congr rfl
        intro T _
        simp only [← Finset.mem_eraseNone]
        have hfilter : (univ.filter fun j => j ∈ T.eraseNone) = T.eraseNone := by
          ext j
          simp
        rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ T : Finset (Option (Fin K)), 4 * d x T := by
        apply Finset.sum_le_sum
        intro T _
        by_cases hT : 4 < T.card
        · rw [hd.2.2 x T hT]
          simp
        · apply mul_le_mul_of_nonneg_right _ (hd.1 x T)
          exact_mod_cast (Finset.card_eraseNone_le T).trans (Nat.le_of_not_gt hT)
      _ = 4 := by rw [← Finset.mul_sum, hd.2.1, mul_one]
  have hconst : (∑ _ : Fin K, (4 / (K : ℝ))) = 4 := by
    simp [Fintype.card_fin]
    field_simp
  have hne : (univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  rw [← hconst] at hsum
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le hne hsum
  exact ⟨j, hj⟩

private theorem bern_total (p : ℝ) (r : ℕ) :
    (∑ bits : Fin r → Bool, ∏ t, bern p (bits t)) = 1 := by
  rw [← Fintype.sum_pow]
  have h : (∑ b : Bool, bern p b) = 1 := by
    simp [Fintype.univ_bool, bern]
  rw [h, one_pow]

private theorem bern_nonneg {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bern p b := by
  cases b <;> simp [bern, hp.le, sub_nonneg.mpr hp1]

private theorem family_bound {K r : ℕ} (hK : 0 < K) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (d : Rule r K) (hd : validRule d) :
    ∃ j : Fin K, independent p (family p j) ∧ valid p (family p j) {none, some j} ∧
      success d p (family p j) ≤ (r : ℝ) * p + 4 / (K : ℝ) := by
  -- The all-false sample has the same observation array for every hidden index.
  let zeroBits : Fin r → Bool := fun _ => false
  let x : Fin r → Option (Fin K) → ℝ := fun _ i =>
    match i with
    | none => 100 / p
    | some _ => 0
  obtain ⟨j, hj⟩ := retention_average hK hd x
  obtain ⟨hind, hvalid⟩ := family_independent_valid hp hp1 j
  refine ⟨j, hind, hvalid, ?_⟩
  let weight (bits : Fin r → Bool) := ∏ t, bern p (bits t)
  let score (bits : Fin r → Bool) :=
    ∑ T : Finset (Option (Fin K)), if residual p (family p j) T < 2 then
      d (fun t i => family p j i (bits t)) T else 0
  have hweight (bits : Fin r → Bool) : 0 ≤ weight bits :=
    Finset.prod_nonneg (fun t _ => bern_nonneg hp hp1 (bits t))
  have hscore (bits : Fin r → Bool) : score bits ≤ 1 := by
    rw [← hd.2.1 (fun t i => family p j i (bits t))]
    apply Finset.sum_le_sum
    intro T _
    split
    · exact le_rfl
    · exact hd.1 _ _
  have hx : (fun t i => family p j i (zeroBits t)) = x := by
    funext t i
    cases i <;> simp [zeroBits, x, family]
  have hscoreZero : score zeroBits ≤ 4 / (K : ℝ) := by
    unfold score
    rw [hx]
    refine le_trans (Finset.sum_le_sum ?_) hj
    intro T _
    by_cases h : residual p (family p j) T < 2
    · rw [if_pos h, if_pos (family_must_retain hp j h)]
    · rw [if_neg h]
      split
      · exact hd.1 _ _
      · exact le_rfl
  have hwZero : weight zeroBits = (1 - p) ^ r := by
    simp [weight, zeroBits, bern]
  have hwOne : weight zeroBits ≤ 1 := by
    rw [hwZero]
    exact pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith)
  have hwRest : (∑ bits ∈ univ.erase zeroBits, weight bits) ≤ (r : ℝ) * p := by
    have h := Finset.sum_erase_add univ weight (Finset.mem_univ zeroBits)
    rw [bern_total p r] at h
    have hb := one_add_mul_sub_le_pow (a := 1 - p) (by linarith) r
    rw [hwZero] at h
    linarith
  change (∑ bits, weight bits * score bits) ≤ _
  rw [← Finset.sum_erase_add univ (fun bits => weight bits * score bits)
    (Finset.mem_univ zeroBits)]
  apply add_le_add
  · refine le_trans (Finset.sum_le_sum (fun bits _ => ?_)) hwRest
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hscore bits) (hweight bits)
  · calc
      _ ≤ weight zeroBits * (4 / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left hscoreZero (hweight _)
      _ ≤ 4 / (K : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hwOne (by positivity :
          0 ≤ 4 / (K : ℝ))

theorem OMA.solution : type_of% @OMA.S_mo_215012.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hp1
    obtain ⟨hind, hvalid⟩ := five_independent_valid hp hp1
    exact ⟨hind, hvalid, five_probability hp hp1⟩
  · intro K r p hK hp hp1 d hd
    exact family_bound hK hp hp1 d hd
  · intro r ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (8 / ε)
    have hKReal : 0 < (K : ℝ) := lt_trans (by positivity) hK
    have hKPos : 0 < K := by exact_mod_cast hKReal
    have hsmallK : 4 / (K : ℝ) < ε / 2 := by
      have h := (div_lt_iff₀ hε).mp hK
      apply (div_lt_iff₀ hKReal).mpr
      linarith
    let p : ℝ := min 1 (ε / (2 * ((r : ℝ) + 1)))
    have hp : 0 < p := lt_min (by norm_num) (by positivity)
    have hp1 : p ≤ 1 := min_le_left _ _
    have hsmallP : (r : ℝ) * p ≤ ε / 2 := by
      have h := (le_div_iff₀ (by positivity : 0 < 2 * ((r : ℝ) + 1))).mp
        (min_le_right 1 (ε / (2 * ((r : ℝ) + 1))))
      change p * (2 * ((r : ℝ) + 1)) ≤ ε at h
      nlinarith
    refine ⟨K, p, hKPos, hp, hp1, fun d hd => ?_⟩
    obtain ⟨j, hind, hvalid, hj⟩ := family_bound hKPos hp hp1 d hd
    exact ⟨j, hind, hvalid, hj.trans_lt (by linarith)⟩
