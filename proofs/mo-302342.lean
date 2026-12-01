import OMAStatements.S_mo_302342

open Filter Finset
open scoped BigOperators Fin.NatCast

namespace OMA.Mo302342

open OMA.S_mo_302342

noncomputable section

private def avg {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ w, f w) / (2 : ℝ)^n

private def mass {n : ℕ} (P : (Fin n → Bool) → Prop) : ℝ :=
  open scoped Classical in
  avg (fun w => if P w then 1 else 0)

private lemma avg_mono {n : ℕ} {f g : (Fin n → Bool) → ℝ} (h : ∀ w, f w ≤ g w) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun w _ => h w)) (by positivity)

private lemma avg_const {n : ℕ} (a : ℝ) : avg (n := n) (fun _ => a) = a := by
  simp [avg, Nat.cast_pow, mul_div_cancel_left₀]

private lemma avg_add {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    avg (fun w => f w + g w) = avg f + avg g := by
  simp [avg, sum_add_distrib, add_div]

private lemma avg_mul {n : ℕ} (a : ℝ) (f : (Fin n → Bool) → ℝ) :
    avg (fun w => a * f w) = a * avg f := by
  unfold avg
  rw [← mul_sum, mul_div_assoc]

private lemma avg_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → Bool) → ℝ) :
    avg (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, avg (f i) := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

private lemma mass_card {n : ℕ} (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    mass P = ((univ.filter P).card : ℝ) / (2 : ℝ)^n := by
  unfold mass avg
  congr 1
  calc
    _ = ∑ w, if P w then (1 : ℝ) else 0 := by
      exact sum_congr rfl fun w _ => by by_cases h : P w <;> simp [h]
    _ = _ := by rw [← sum_filter]; simp

private lemma mass_mono {n : ℕ} {P Q : (Fin n → Bool) → Prop} (h : ∀ w, P w → Q w) :
    mass P ≤ mass Q := by
  classical
  apply avg_mono
  intro w
  by_cases hp : P w
  · simp [hp, h w hp]
  · simp [hp]
    split <;> norm_num

private lemma probability_mass {n : ℕ} (select : (Fin n → Bool) → Finset (Fin n))
    (S : Finset (Fin n)) :
    probability select S = mass (fun w => select w = S) := by
  classical
  rw [mass_card]
  rfl

private lemma probability_nonneg {n : ℕ} (select : (Fin n → Bool) → Finset (Fin n))
    (S : Finset (Fin n)) : 0 ≤ probability select S := by
  unfold probability
  positivity

private lemma sum_probability {n : ℕ} (select : (Fin n → Bool) → Finset (Fin n)) :
    ∑ S, probability select S = 1 := by
  classical
  simp_rw [probability_mass, mass, ← avg_sum]
  convert avg_const (n := n) 1 using 1
  congr 1
  funext w
  simp [eq_comm]

/-- The logarithm inequality bounds the contribution of an atom relative to the uniform law. -/
private lemma entropy_term_le {m p : ℝ} (hm : 0 < m) (hp : 0 ≤ p) :
    -p * Real.logb 2 p ≤ p * Real.logb 2 m + (m⁻¹ - p) / Real.log 2 := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [div_nonneg, hm.le, Real.log_nonneg]
  have h := Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hm) hp)
  rw [Real.log_div (inv_ne_zero hm.ne') hp.ne', Real.log_inv] at h
  have hh := mul_le_mul_of_nonneg_left h hp.le
  have hc : p * (m⁻¹ / p - 1) = m⁻¹ - p := by
    rw [mul_sub, mul_comm p (m⁻¹ / p), div_mul_cancel₀ _ hp.ne', mul_one]
  rw [hc] at hh
  unfold Real.logb
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  simp only [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith only [hh]) hl

private lemma entropy_upper (n k : ℕ) (select : (Fin n → Bool) → Finset (Fin n))
    (hcard : ∀ w, (select w).card = k) :
    entropy select ≤ Real.logb 2 (n.choose k : ℝ) := by
  classical
  let T := (univ : Finset (Fin n)).powersetCard k
  have hT (w : Fin n → Bool) : select w ∈ T := by simp [T, hcard]
  have hzero (S : Finset (Fin n)) (hS : S ∉ T) : probability select S = 0 := by
    rw [probability_mass]
    unfold mass avg
    have hne (w : Fin n → Bool) : select w ≠ S := fun h => hS (h ▸ hT w)
    simp [hne]
  have hsum : ∑ S ∈ T, probability select S = 1 := by
    rw [← sum_probability select]
    exact sum_subset (subset_univ _) (fun S _ => hzero S)
  have hc : T.card = n.choose k := by simp [T]
  have hm : 0 < (n.choose k : ℝ) := by
    rw [← hc]
    exact_mod_cast card_pos.mpr ⟨_, hT (fun _ => false)⟩
  unfold entropy
  rw [← sum_subset (subset_univ T) (fun S _ hS => by simp [hzero S hS])]
  refine (sum_le_sum fun S _ => entropy_term_le hm (probability_nonneg select S)).trans_eq ?_
  rw [sum_add_distrib, ← sum_mul, hsum, one_mul, ← sum_div, sum_sub_distrib,
    hsum, sum_const, nsmul_eq_mul, hc, mul_inv_cancel₀ hm.ne', sub_self, zero_div, add_zero]

private def slot {n : ℕ} [NeZero n] (i : Fin n) (a : ℕ) : Fin n :=
  i + (a : Fin n) - 1

private lemma cyclic_add {n : ℕ} [NeZero n] (i : Fin n) (a : ℕ) :
    cyclic i a = i + (a : Fin n) := by
  apply Fin.ext
  simp [cyclic, Fin.add_def, Fin.val_natCast, Nat.add_mod_mod]

private lemma slot_zero {n : ℕ} [NeZero n] (i : Fin n) :
    slot i 0 = cyclic i (n - 1) := by
  rw [cyclic_add]
  have hn := NeZero.pos n
  have he : ((n - 1 : ℕ) : Fin n) + 1 = 0 := by
    have hc := Nat.cast_add (R := Fin n) (n - 1) 1
    rw [Nat.sub_add_cancel (by omega), Nat.cast_one] at hc
    rw [← hc]
    apply Fin.ext
    simp
  simp only [slot, Nat.cast_zero, add_zero]
  exact sub_eq_of_eq_add (by rw [add_assoc, he, add_zero])

private lemma slot_succ {n : ℕ} [NeZero n] (i : Fin n) (a : ℕ) :
    slot i (a + 1) = cyclic i a := by
  rw [cyclic_add]
  simp only [slot, Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]

private lemma mem_starts_slots {n t : ℕ} [NeZero n] (w : Fin n → Bool) (i : Fin n) :
    i ∈ starts w t ↔ ∀ a : Fin (t + 1), w (slot i a.val) = decide (a.val = 0) := by
  classical
  simp only [starts, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hb, hz⟩ a
    rcases Nat.eq_zero_or_pos a.val with ha | ha
    · simpa [ha, slot_zero] using hb
    · obtain ⟨b, hb'⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
      rw [hb', Nat.succ_eq_add_one, slot_succ]
      simpa using hz b (by have := a.isLt; omega)
  · intro h
    refine ⟨?_, fun j hj => ?_⟩
    · simpa [slot_zero] using h ⟨0, by omega⟩
    · simpa [slot_succ] using h ⟨j + 1, by omega⟩

private lemma slot_inj {n t : ℕ} [NeZero n] (ht : t < n) (i : Fin n) :
    Function.Injective (fun a : Fin (t + 1) => slot i a.val) := by
  intro a b hab
  have hc : (a.val : Fin n) = (b.val : Fin n) := by
    simpa [slot] using hab
  apply Fin.ext
  have h := congrArg Fin.val hc
  simpa [Fin.val_natCast, Nat.mod_eq_of_lt (show a.val < n by have := a.isLt; omega),
    Nat.mod_eq_of_lt (show b.val < n by have := b.isLt; omega)] using h

/-- An overlap at unequal offsets would force the predecessor of one start to be a zero. -/
private lemma slots_overlap_aux {n t : ℕ} [NeZero n] {w : Fin n → Bool}
    {i j : Fin n} (hi : i ∈ starts w t) (hj : j ∈ starts w t)
    {a b : Fin (t + 1)} (hle : a.val ≤ b.val) (he : slot i a.val = slot j b.val) :
    i = j := by
  classical
  have hf : slot i 0 = slot j (b.val - a.val) := by
    have hc : i + (a.val : Fin n) = j + (b.val : Fin n) := by simpa [slot] using he
    have hd : i = j + ((b.val - a.val : ℕ) : Fin n) := by
      apply add_right_cancel (b := (a.val : Fin n))
      rw [add_assoc, ← Nat.cast_add, Nat.sub_add_cancel hle]
      exact hc
    simp only [slot, Nat.cast_zero, add_zero]
    rw [← hd]
  have h0 := (mem_starts_slots w i).mp hi ⟨0, by omega⟩
  have h1 := (mem_starts_slots w j).mp hj ⟨b.val - a.val, by have := b.isLt; omega⟩
  have hd : b.val - a.val = 0 := by
    by_contra hn
    simp only [decide_false, hn] at h1
    simp only [decide_true] at h0
    rw [hf] at h0
    simp_all
  rw [hd] at hf
  simpa [slot] using hf

private lemma slots_injOn {n t : ℕ} [NeZero n] (ht : t < n)
    {w : Fin n → Bool} {S : Finset (Fin n)} (hS : S ⊆ starts w t) :
    Set.InjOn (fun p : Fin n × Fin (t + 1) => slot p.1 p.2.val)
      (↑(S ×ˢ (univ : Finset (Fin (t + 1)))) : Set _) := by
  intro ⟨i, a⟩ hi ⟨j, b⟩ hj hab
  have hwi := hS ((mem_product.mp (mem_coe.mp hi)).1)
  have hwj := hS ((mem_product.mp (mem_coe.mp hj)).1)
  have hij : i = j := by
    rcases le_total a.val b.val with h | h
    · exact slots_overlap_aux hwi hwj h hab
    · exact (slots_overlap_aux hwj hwi h hab.symm).symm
  subst j
  exact Prod.ext rfl (slot_inj ht i hab)

private lemma mass_pattern {n : ℕ} (D : Finset (Fin n)) (v : Fin n → Bool) :
    mass (fun w => ∀ x ∈ D, w x = v x) = 1 / (2 : ℝ)^D.card := by
  classical
  let choices (x : Fin n) : Finset Bool := if x ∈ D then {v x} else univ
  have he : (univ.filter (fun w : Fin n → Bool => ∀ x ∈ D, w x = v x)) =
      Fintype.piFinset choices := by
    ext w
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h x => by by_cases hx : x ∈ D <;> simp [choices, hx, h],
      fun h x hx => by simpa [choices, hx] using h x⟩
  have hc : (Fintype.piFinset choices).card = 2 ^ (n - D.card) := by
    rw [Fintype.card_piFinset]
    simp only [choices, apply_ite card, card_singleton, card_univ, Fintype.card_bool,
      prod_ite, prod_const_one, one_mul, prod_const]
    have hfilter : (univ.filter fun x : Fin n => x ∉ D) = univ \ D := by ext; simp
    rw [hfilter, card_sdiff_of_subset (subset_univ D), card_univ, Fintype.card_fin]
  rw [mass_card, he, hc, Nat.cast_pow, Nat.cast_ofNat]
  have hD : D.card ≤ n := by simpa using card_le_univ D
  calc
    _ = (2 : ℝ)^(n - D.card) / ((2 : ℝ)^(n - D.card) * (2 : ℝ)^D.card) := by
      rw [← pow_add, Nat.sub_add_cancel hD]
    _ = _ := by rw [div_mul_eq_div_div, div_self (by positivity)]

private lemma mass_starts_of_witness {n t : ℕ} [NeZero n] (ht : t < n)
    (S : Finset (Fin n)) {v : Fin n → Bool} (hv : S ⊆ starts v t) :
    mass (fun w => S ⊆ starts w t) = 1 / (2 : ℝ)^(S.card * (t + 1)) := by
  classical
  let A := S ×ˢ (univ : Finset (Fin (t + 1)))
  let d (p : Fin n × Fin (t + 1)) := slot p.1 p.2.val
  let D := A.image d
  have hd : D.card = S.card * (t + 1) := by
    rw [card_image_of_injOn (slots_injOn ht hv), card_product, card_univ, Fintype.card_fin]
  have hP : (fun w => S ⊆ starts w t) = (fun w => ∀ x ∈ D, w x = v x) := by
    funext w
    apply propext
    constructor
    · intro hw x hx
      obtain ⟨⟨i, a⟩, ha, rfl⟩ := mem_image.mp hx
      have hi := (mem_product.mp ha).1
      exact ((mem_starts_slots w i).mp (hw hi) a).trans
        (((mem_starts_slots v i).mp (hv hi) a).symm)
    · intro hw i hi
      apply (mem_starts_slots w i).mpr
      intro a
      exact (hw (slot i a.val) (mem_image.mpr ⟨(i, a), by simp [A, hi], rfl⟩)).trans
        ((mem_starts_slots v i).mp (hv hi) a)
  rw [hP, mass_pattern, hd]

private lemma mass_starts_le {n t : ℕ} [NeZero n] (ht : t < n) (S : Finset (Fin n)) :
    mass (fun w => S ⊆ starts w t) ≤ 1 / (2 : ℝ)^(S.card * (t + 1)) := by
  classical
  by_cases h : ∃ w, S ⊆ starts w t
  · obtain ⟨w, hw⟩ := h
    exact (mass_starts_of_witness ht S hw).le
  · have hn (w : Fin n → Bool) : ¬ S ⊆ starts w t := fun hw => h ⟨w, hw⟩
    simp [mass, avg, hn]

private lemma mass_single_start {n t : ℕ} [NeZero n] (ht : t < n) (i : Fin n) :
    mass (fun w => i ∈ starts w t) = 1 / (2 : ℝ)^(t + 1) := by
  classical
  let v (x : Fin n) := decide (x = slot i 0)
  have hv : i ∈ starts v t := by
    apply (mem_starts_slots v i).mpr
    intro a
    have he : slot i a.val = slot i 0 ↔ a.val = 0 := by
      constructor
      · intro h
        have h' := slot_inj ht i (a₂ := ⟨0, by omega⟩) h
        exact congrArg Fin.val h'
      · intro h
        rw [h]
    simp [v, he]
  simpa using mass_starts_of_witness ht {i} (singleton_subset_iff.mpr hv)

/-- Distinct compatible starts prescribe disjoint blocks, so their joint probability is the product. -/
private lemma start_moments {n t : ℕ} [NeZero n] (ht : t < n) :
    let μ : ℝ := (n : ℝ) / 2^(t + 1)
    avg (n := n) (fun w => ((starts w t).card : ℝ)) = μ ∧
    avg (n := n) (fun w => ((starts w t).card : ℝ)^2) ≤ μ^2 + μ := by
  classical
  let p : ℝ := 1 / 2^(t + 1)
  let B (i : Fin n) (w : Fin n → Bool) : ℝ := if i ∈ starts w t then 1 else 0
  have hcard (w : Fin n → Bool) : ∑ i, B i w = ((starts w t).card : ℝ) := by
    change (∑ i, if i ∈ starts w t then (1 : ℝ) else 0) = _
    rw [← sum_filter]
    simp
  have hB (i : Fin n) : avg (B i) = p := by
    change avg (B i) = 1 / 2^(t + 1)
    rw [← mass_single_start ht i]
    unfold mass
    congr 1
    funext w
    by_cases h : i ∈ starts w t <;> simp [B, h]
  have hpair (i j : Fin n) :
      avg (fun w => B i w * B j w) ≤ p^2 + (if j = i then p else 0) := by
    by_cases hij : j = i
    · subst j
      have he : (fun w => B i w * B i w) = B i := by
        funext w
        by_cases h : i ∈ starts w t <;> simp [B, h]
      rw [he, hB, if_pos rfl]
      linarith [sq_nonneg p]
    · have he : avg (fun w => B i w * B j w) =
          mass (fun w => {i, j} ⊆ starts w t) := by
        unfold mass
        congr 1
        funext w
        by_cases hi : i ∈ starts w t <;> by_cases hj : j ∈ starts w t <;>
          simp [B, insert_subset_iff, hi, hj]
      rw [if_neg hij, add_zero, he]
      have h := mass_starts_le ht {i, j}
      have hc : ({i, j} : Finset (Fin n)).card = 2 := by simp [Ne.symm hij]
      rw [hc, Nat.mul_comm, pow_mul] at h
      simpa [p, div_pow] using h
  have hμ : (n : ℝ) * p = (n : ℝ) / 2^(t + 1) := by simp [p, div_eq_mul_inv]
  constructor
  · simp_rw [← hcard, avg_sum, hB, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, hμ]
  · have hs (w : Fin n → Bool) :
        ((starts w t).card : ℝ)^2 = ∑ i, ∑ j, B i w * B j w := by
      rw [← hcard, pow_two, sum_mul]
      simp only [mul_sum]
    simp_rw [hs, avg_sum]
    calc
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, (p^2 + (if j = i then p else 0)) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hpair i j
      _ = ((n : ℝ) * p)^2 + (n : ℝ) * p := by
        simp [sum_add_distrib, nsmul_eq_mul]
        ring
      _ = _ := by rw [hμ]

/-- A quadratic bound for the start count gives positive mass to words with enough starts. -/
private lemma enough_starts {n t k : ℕ} [NeZero n] (ht : t < n)
    (hμ : 1 ≤ (n : ℝ) / 2^(t + 1)) (hk : 4 * (k : ℝ) ≤ (n : ℝ) / 2^(t + 1)) :
    1 / 4 ≤ mass (n := n) (fun w => k ≤ (starts w t).card) := by
  classical
  let μ : ℝ := (n : ℝ) / 2^(t + 1)
  let X (w : Fin n → Bool) : ℝ := (starts w t).card
  let I (w : Fin n → Bool) : ℝ :=
    @ite ℝ _ (Classical.propDecidable (k ≤ (starts w t).card)) 1 0
  change 1 / 4 ≤ avg I
  change 1 ≤ μ at hμ
  change 4 * (k : ℝ) ≤ μ at hk
  have hpoint (w : Fin n → Bool) : 4 * μ * X w ≤ μ^2 + 4 * μ^2 * I w + (X w)^2 := by
    by_cases h : k ≤ (starts w t).card
    · simp [I, h]
      nlinarith only [sq_nonneg (X w - 2 * μ), sq_nonneg μ]
    · have hx : X w ≤ (k : ℝ) := by
        change ((starts w t).card : ℝ) ≤ k
        exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge h))
      simp [I, h]
      nlinarith only [mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hx
        (by norm_num : (0 : ℝ) ≤ 4)) hk) (show 0 ≤ μ by linarith), sq_nonneg (X w)]
  have hh := avg_mono hpoint
  rw [avg_mul, avg_add, avg_add, avg_const, avg_mul] at hh
  have hm : avg X = μ ∧ avg (fun w => (X w)^2) ≤ μ^2 + μ := start_moments ht
  rw [hm.1] at hh
  have hμ' : μ ≤ μ^2 := by nlinarith only [mul_le_mul_of_nonneg_left hμ (show 0 ≤ μ by linarith)]
  have hprod : μ^2 * (1 - 4 * avg I) ≤ 0 := by nlinarith only [hh, hm.2, hμ']
  by_contra! h
  exact (not_lt_of_ge hprod) (mul_pos (by positivity) (by linarith))

private lemma mass_select_ne {n : ℕ} (select : (Fin n → Bool) → Finset (Fin n))
    (S₀ : Finset (Fin n)) :
    ∑ S ∈ (univ.erase S₀), probability select S = mass (fun w => select w ≠ S₀) := by
  classical
  simp_rw [probability_mass, mass, ← avg_sum]
  congr 1
  funext w
  by_cases h : select w = S₀
  · rw [if_neg (not_not_intro h)]
    apply sum_eq_zero
    intro S hS
    rw [if_neg (fun hs => (mem_erase.mp hS).1 (hs.symm.trans h))]
  · rw [if_pos h, sum_eq_single (select w)]
    · simp
    · intro S _ hs
      simp [Ne.symm hs]
    · simp [h]

/-- Outside the fallback atom, each output prescribes all the bits of its selected blocks. -/
private lemma entropy_lower {n t k : ℕ} [NeZero n] (ht : t < n) (ht₃ : 3 ≤ t)
    (hk : 0 < k) (hm : 1 / 4 ≤ mass (fun w : Fin n → Bool => k ≤ (starts w t).card))
    (S₀ : Finset (Fin n)) (select : (Fin n → Bool) → Finset (Fin n))
    (hcard : ∀ w, (select w).card = k)
    (hgood : ∀ w, k ≤ (starts w t).card → select w ⊆ starts w t)
    (hbad : ∀ w, ¬ k ≤ (starts w t).card → select w = S₀) :
    (1 / 8 : ℝ) * (k : ℝ) * (t + 1 : ℝ) ≤ entropy select := by
  classical
  let G (w : Fin n → Bool) := k ≤ (starts w t).card
  let d := k * (t + 1)
  let q : ℝ := 1 / 2^d
  have hd : 4 ≤ d := by
    calc 4 ≤ t + 1 := by omega
         _ = 1 * (t + 1) := by simp
         _ ≤ d := Nat.mul_le_mul_right _ hk
  have hq : q ≤ 1 / 16 := by
    have hh : (2 : ℝ)^4 ≤ (2 : ℝ)^d := pow_le_pow_right₀ (by norm_num) hd
    exact one_div_le_one_div_of_le (by norm_num) (by norm_num at hh ⊢; exact hh)
  have hcap (S : Finset (Fin n)) :
      mass (fun w => G w ∧ select w = S) ≤ q := by
    by_cases hS : S.card = k
    · exact (mass_mono (Q := fun w => S ⊆ starts w t) fun w ⟨hg, hs⟩ =>
        hs ▸ hgood w hg).trans (by simpa [q, d, hS] using mass_starts_le ht S)
    · have hnot (w : Fin n → Bool) : ¬ (G w ∧ select w = S) :=
        fun h => hS (h.2 ▸ hcard w)
      have hqpos : 0 ≤ q := by dsimp [q]; positivity
      simpa [mass, avg, hnot] using hqpos
  have hsmall (S : Finset (Fin n)) (hS : S ≠ S₀) : probability select S ≤ q := by
    rw [probability_mass]
    exact (mass_mono fun w h => ⟨by
      by_contra hn
      exact hS (h.symm.trans (hbad w hn)), h⟩).trans (hcap S)
  have hsplit : mass G ≤ mass (fun w => G w ∧ select w = S₀) +
      mass (fun w => select w ≠ S₀) := by
    unfold mass
    rw [← avg_add]
    apply avg_mono
    intro w
    by_cases hg : G w <;> by_cases hs : select w = S₀ <;> simp [hg, hs]
  have hweight : (1 / 8 : ℝ) ≤ ∑ S ∈ (univ.erase S₀), probability select S := by
    rw [mass_select_ne]
    change 1 / 4 ≤ mass G at hm
    linarith only [hm, hsplit, hcap S₀, hq]
  have hlogq : Real.logb 2 q = -(d : ℝ) := by
    simp [q, Real.logb_pow]
  have hterm (S : Finset (Fin n)) (hS : S ∈ univ.erase S₀) :
      probability select S * (d : ℝ) ≤ -(probability select S) * Real.logb 2 (probability select S) := by
    rcases (probability_nonneg select S).eq_or_lt with h | h
    · simp [← h]
    · have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h
        (hsmall S (mem_erase.mp hS).1)
      rw [hlogq] at hlog
      nlinarith only [mul_le_mul_of_nonneg_left hlog h.le]
  have hnonneg (S : Finset (Fin n)) :
      0 ≤ -(probability select S) * Real.logb 2 (probability select S) := by
    have h0 := probability_nonneg select S
    have h1 : probability select S ≤ 1 := by
      rw [← sum_probability select]
      exact single_le_sum (fun T _ => probability_nonneg select T) (mem_univ S)
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h0)
      (Real.logb_nonpos (by norm_num) h0 h1)
  calc
    _ = (1 / 8 : ℝ) * (d : ℝ) := by push_cast [d]; ring
    _ ≤ (∑ S ∈ (univ.erase S₀), probability select S) * (d : ℝ) :=
      mul_le_mul_of_nonneg_right hweight (by positivity)
    _ ≤ ∑ S ∈ (univ.erase S₀), -(probability select S) * Real.logb 2 (probability select S) := by
      rw [sum_mul]
      exact sum_le_sum hterm
    _ ≤ entropy select := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun S _ _ => hnonneg S)

private lemma power_bound (a : ℕ) (ha : 8 ≤ a) : 8 * a ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ]
    omega

private lemma eventual_lower (n : ℕ) (hn : 256 ≤ n) :
    0 < count n ∧ ∃ select : (Fin n → Bool) → Finset (Fin n),
      (∀ w, (select w).card = count n) ∧
      (∀ w, count n ≤ (starts w (threshold n)).card → select w ⊆ starts w (threshold n)) ∧
      (1 / 8 : ℝ) * (count n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ entropy select := by
  classical
  have hn₀ : n ≠ 0 := by omega
  let : NeZero n := ⟨hn₀⟩
  let L := Nat.log 2 n
  let t := threshold n
  let k := count n
  have hL : 8 ≤ L := (by decide : 8 ≤ Nat.log 2 256).trans (Nat.log_mono_right hn)
  have ht₃ : 3 ≤ t := (by decide : 3 ≤ Nat.log 2 8).trans (Nat.log_mono_right hL)
  have hLn : L < n := Nat.log_lt_self 2 hn₀
  have ht : t < n := (Nat.log_lt_self 2 (show L ≠ 0 by omega)).trans hLn
  have hpow : 2^L ≤ n := Nat.pow_log_le_self 2 hn₀
  have hden : 0 < 8 * L := by omega
  have hcount : k = n / (8 * L) := by simp [k, count, L, max_eq_right (by omega : 1 ≤ L)]
  have hk : 0 < k := by
    rw [hcount]
    exact Nat.div_pos ((power_bound L hL).trans hpow) hden
  have hkn : k ≤ n := by rw [hcount]; exact Nat.div_le_self _ _
  have h8 : k * (8 * L) ≤ n := by rw [hcount]; exact Nat.div_mul_le_self _ _
  have h2t : 2^(t+1) ≤ 2 * L := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (show L ≠ 0 by omega))
  have hkμ : 4 * (k : ℝ) ≤ (n : ℝ) / 2^(t+1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hh := Nat.mul_le_mul_left (4*k) h2t
    have he : 4*k*(2*L) = k*(8*L) := by ring
    rw [he] at hh
    exact_mod_cast hh.trans h8
  have hμ : 1 ≤ (n : ℝ) / 2^(t+1) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hlog : Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (t + 1 : ℝ) := by
    have ha : Real.logb 2 (n : ℝ) ≤ (L + 1 : ℝ) := by
      have hh : (n : ℝ) < (2 : ℝ)^(L+1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
        (show (0 : ℝ) < n by exact_mod_cast (Nat.pos_of_ne_zero hn₀)) hh
      simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h.le
    have hb : (L + 1 : ℝ) ≤ (2 : ℝ)^(t+1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
    have hp : 0 < Real.logb 2 (n : ℝ) := by
      have hl := Real.natLog_le_logb n 2
      have : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
      exact this.trans_le hl
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hp (ha.trans hb)
    simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  obtain ⟨S₀, _, hS₀⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin n))) (n := k) (by simpa using hkn)
  let choose (w : Fin n → Bool) (hw : k ≤ (starts w t).card) :=
    Classical.choose (exists_subset_card_eq hw)
  let select (w : Fin n → Bool) := if hw : k ≤ (starts w t).card then choose w hw else S₀
  have hc (w : Fin n → Bool) : (select w).card = k := by
    by_cases hw : k ≤ (starts w t).card
    · simpa only [select, dif_pos hw] using (Classical.choose_spec (exists_subset_card_eq hw)).2
    · simpa [select, hw] using hS₀
  have hg (w : Fin n → Bool) (hw : k ≤ (starts w t).card) : select w ⊆ starts w t := by
    simpa only [select, dif_pos hw] using (Classical.choose_spec (exists_subset_card_eq hw)).1
  have hf (w : Fin n → Bool) (hw : ¬ k ≤ (starts w t).card) : select w = S₀ := dif_neg hw
  refine ⟨hk, select, hc, hg, ?_⟩
  exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
    (entropy_lower ht ht₃ hk (enough_starts ht hμ hkμ) S₀ select hc hg hf)

end

end OMA.Mo302342

theorem OMA.solution : type_of% @OMA.S_mo_302342.main := by
  refine ⟨⟨1 / 8, by norm_num, ?_⟩, OMA.Mo302342.entropy_upper⟩
  exact Filter.eventually_atTop.mpr ⟨256, OMA.Mo302342.eventual_lower⟩
