import OMAStatements.S_mo_468656
import Mathlib

/-
Route: the theorem is a bounded-differences (Hoeffding-Azuma) inequality on the slice of
weight-k strings, proved by induction on the length with Hoeffding lemma from Mathlib,
followed by a Chernoff bound; both statistics move by at most 6 when two positions change.
-/

namespace OMA.P_mo_468656

open OMA.S_mo_468656 Finset MeasureTheory ProbabilityTheory

noncomputable def avg (Ω : Finset (Finset ℕ)) (g : Finset ℕ → ℝ) : ℝ := (∑ s ∈ Ω, g s) / Ω.card

def Lip (Ω : Finset (Finset ℕ)) (g : Finset ℕ → ℝ) (d : ℝ) : Prop :=
  ∀ s ∈ Ω, ∀ s' ∈ Ω, ∀ i j : ℕ, (∀ y, y ≠ i → y ≠ j → (y ∈ s ↔ y ∈ s')) → |g s - g s'| ≤ d

lemma dc (n k : ℕ) (G : Finset ℕ → ℝ) :
    ∑ s ∈ strings n (k + 1), ∑ x ∈ s, G (s.erase x) =
      ∑ t ∈ strings n k, ∑ x ∈ range n \ t, G t := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩) (fun p _ => ⟨insert p.2 p.1, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s, x⟩ h
    simp only [strings, mem_sigma, mem_powersetCard, mem_sdiff, mem_range] at h ⊢
    refine ⟨⟨(erase_subset _ _).trans h.1.1, by rw [card_erase_of_mem h.2, h.1.2]; rfl⟩,
      mem_range.mp (h.1.1 h.2), notMem_erase _ _⟩
  · rintro ⟨t, x⟩ h
    simp only [strings, mem_sigma, mem_powersetCard, mem_sdiff, mem_range] at h ⊢
    refine ⟨⟨insert_subset (mem_range.mpr h.2.1) h.1.1, by rw [card_insert_of_notMem h.2.2, h.1.2]⟩,
      mem_insert_self _ _⟩
  · rintro ⟨s, x⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]
  · rintro ⟨t, x⟩ h
    simp only [mem_sigma, mem_sdiff] at h
    simp [erase_insert h.2.2]
  · rintro ⟨s, _⟩ _
    rfl

lemma card_strings (n k : ℕ) : ((strings n k).card : ℝ) = (n.choose k : ℝ) := by
  simp [strings, card_powersetCard]

lemma coupling (n k : ℕ) (hk : k + 1 ≤ n) (g : Finset ℕ → ℝ) (d : ℝ)
    (hL : Lip (strings (n + 1) (k + 1)) g d) :
    |avg (strings n (k + 1)) g - avg (strings n k) (fun t => g (insert n t))| ≤ d := by
  have hW : ((n.choose (k + 1) : ℕ) : ℝ) * (k + 1) = (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  have cA : (0 : ℝ) < n.choose (k + 1) := by exact_mod_cast Nat.choose_pos hk
  have cB : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hnk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
    have : 0 < n - k := by omega
    exact_mod_cast this
  set SA := ∑ s ∈ strings n (k + 1), g s
  set SB := ∑ t ∈ strings n k, g (insert n t)
  have e1 : ∑ s ∈ strings n (k + 1), ∑ x ∈ s, (g s - g (insert n (s.erase x))) =
      (k + 1) * SA - ((n - k : ℕ) : ℝ) * SB := by
    rw [show (∑ s ∈ strings n (k + 1), ∑ x ∈ s, (g s - g (insert n (s.erase x)))) =
      ∑ s ∈ strings n (k + 1), ∑ x ∈ s, g s -
        ∑ s ∈ strings n (k + 1), ∑ x ∈ s, (fun t => g (insert n t)) (s.erase x) by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun s _ => sum_sub_distrib _ _]
    rw [dc n k (fun t => g (insert n t))]
    congr 1
    · rw [mul_sum]
      refine sum_congr rfl fun s hs => ?_
      simp only [strings, mem_powersetCard] at hs
      rw [sum_const, hs.2, nsmul_eq_mul]; push_cast; ring
    · rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      simp only [strings, mem_powersetCard] at ht
      rw [sum_const, card_sdiff_of_subset ht.1, card_range, ht.2, nsmul_eq_mul]
  have hx : ∀ s ∈ strings n (k + 1), ∀ x ∈ s, |g s - g (insert n (s.erase x))| ≤ d := by
    intro s hs x hx
    simp only [strings, mem_powersetCard] at hs
    have hn : n ∉ s.erase x := fun h => by
      have := hs.1 (mem_of_mem_erase h); simp at this
    refine hL s (mem_powersetCard.mpr ⟨hs.1.trans (range_subset_range.mpr (by omega)), hs.2⟩)
      (insert n (s.erase x)) (mem_powersetCard.mpr ⟨insert_subset (mem_range.mpr (by omega))
        ((erase_subset _ _).trans (hs.1.trans (range_subset_range.mpr (by omega)))), ?_⟩) x n ?_
    · rw [card_insert_of_notMem hn, card_erase_of_mem hx, hs.2]; omega
    · intro y hy1 hy2
      simp only [mem_insert, mem_erase]
      constructor
      · intro h; right; exact ⟨hy1, h⟩
      · rintro (h | ⟨_, h⟩)
        · exact absurd h hy2
        · exact h
  have e2 : |∑ s ∈ strings n (k + 1), ∑ x ∈ s, (g s - g (insert n (s.erase x)))| ≤
      (n.choose (k + 1) : ℝ) * (k + 1) * d := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ s ∈ strings n (k + 1), ((k : ℝ) + 1) * d := by
          refine sum_le_sum fun s hs => (abs_sum_le_sum_abs _ _).trans ?_
          have hs' := hs
          simp only [strings, mem_powersetCard] at hs'
          calc _ ≤ ∑ x ∈ s, d := sum_le_sum fun x hx' => hx s hs x hx'
            _ = _ := by rw [sum_const, hs'.2, nsmul_eq_mul]; push_cast; ring
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_strings]; ring
  rw [e1] at e2
  unfold avg
  rw [card_strings, card_strings]
  have h : SA / (n.choose (k + 1) : ℝ) - SB / (n.choose k : ℝ) =
      ((k + 1) * SA - ((n - k : ℕ) : ℝ) * SB) / ((n.choose (k + 1) : ℝ) * (k + 1)) := by
    rw [div_sub_div _ _ cA.ne' cB.ne', div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-((n.choose (k + 1) : ℝ) * SB)) * hW
  have hp : (0 : ℝ) < (n.choose (k + 1) : ℝ) * (k + 1) := mul_pos cA (by positivity)
  rw [h, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  linarith [e2]

lemma hoeff2 (p a b d l : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hab : p * a + (1 - p) * b = 0)
    (hd : |a - b| ≤ d) :
    p * Real.exp (l * a) + (1 - p) * Real.exp (l * b) ≤ Real.exp (l ^ 2 * d ^ 2 / 8) := by
  let μ : Measure Bool := ENNReal.ofReal p • Measure.dirac true +
    ENNReal.ofReal (1 - p) • Measure.dirac false
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp0 (by linarith)]
    simp⟩
  let X : Bool → ℝ := fun ω => if ω then a else b
  have hint : ∀ g : Bool → ℝ, ∫ ω, g ω ∂μ = p * g true + (1 - p) * g false := by
    intro g
    have hi : ∀ ν : Measure Bool, [IsFiniteMeasure ν] → Integrable g ν :=
      fun ν _ => Integrable.of_finite
    have f1 : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac true) := ⟨by simp⟩
    have f2 : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac false) := ⟨by simp⟩
    simp only [μ]
    rw [integral_add_measure (hi _) (hi _), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp0,
      ENNReal.toReal_ofReal (by linarith)]
    simp [smul_eq_mul]
  have hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (min a b) (max a b) := by
    refine Filter.Eventually.of_forall fun ω => ?_
    cases ω <;> simp [X]
  have hc : μ[X] = 0 := by rw [hint]; simpa [X] using hab
  have H := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (Measurable.of_discrete (f := X)).aemeasurable hb hc
  have H2 := H.mgf_le l
  have hm : mgf X μ l = p * Real.exp (l * a) + (1 - p) * Real.exp (l * b) := by
    unfold mgf; rw [hint]; simp [X]
  rw [hm] at H2
  refine H2.trans (Real.exp_le_exp.mpr ?_)
  have e : ((((‖max a b - min a b‖₊ / 2) ^ 2 : NNReal)) : ℝ) = (|a - b| / 2) ^ 2 := by
    push_cast
    rw [Real.norm_eq_abs, max_sub_min_eq_abs', abs_abs]
  rw [e]
  have h0 : 0 ≤ |a - b| := abs_nonneg _
  have h1 : |a - b| ^ 2 ≤ d ^ 2 := by nlinarith
  nlinarith [sq_nonneg l]

lemma avg_single (u : Finset ℕ) (g : Finset ℕ → ℝ) (l : ℝ) :
    avg {u} (fun s => Real.exp (l * (g s - avg {u} g))) = 1 := by
  simp [avg]

lemma core (d : ℝ) (_hd : 0 ≤ d) (l : ℝ) : ∀ n k, k ≤ n → ∀ g : Finset ℕ → ℝ,
    Lip (strings n k) g d →
    avg (strings n k) (fun s => Real.exp (l * (g s - avg (strings n k) g))) ≤
      Real.exp (l ^ 2 * n * d ^ 2 / 8) := by
  have one_le : ∀ n : ℕ, 1 ≤ Real.exp (l ^ 2 * n * d ^ 2 / 8) := fun n =>
    Real.one_le_exp (by positivity)
  intro n
  induction n with
  | zero =>
    intro k hk g _
    have hk0 : k = 0 := by omega
    subst hk0
    have : strings 0 0 = {∅} := by simp [strings]
    rw [this, avg_single]; exact one_le 0
  | succ n ih =>
    intro k hk g hL
    rcases k with _ | k
    · have : strings (n + 1) 0 = {∅} := by simp [strings]
      rw [this, avg_single]; exact one_le _
    by_cases hkn : k + 1 = n + 1
    · have : strings (n + 1) (k + 1) = {range (n + 1)} := by
        have := Finset.powersetCard_self (range (n + 1))
        rw [card_range] at this
        rw [strings, hkn, this]
      rw [this, avg_single]; exact one_le _
    have hk' : k + 1 ≤ n := by omega
    set A := strings n (k + 1)
    set B := strings n k
    have hsplit : strings (n + 1) (k + 1) = A ∪ B.image (insert n) := by
      simp only [A, B, strings]
      rw [range_add_one, powersetCard_succ_insert notMem_range_self]
    have hdisj : Disjoint A (B.image (insert n)) := by
      rw [disjoint_left]
      intro s hs hs2
      simp only [A, strings, mem_powersetCard] at hs
      obtain ⟨t, _, rfl⟩ := mem_image.mp hs2
      have := hs.1 (mem_insert_self n t)
      simp at this
    have hinj : Set.InjOn (insert n) (B : Set (Finset ℕ)) := by
      intro t ht t' ht' e
      have hn : n ∉ t := fun h => by
        have := (mem_powersetCard.mp ht).1 h; simp at this
      have hn' : n ∉ t' := fun h => by
        have := (mem_powersetCard.mp ht').1 h; simp at this
      rw [← erase_insert hn, ← erase_insert hn']
      exact congrArg (fun u => Finset.erase u n) e
    have hsum : ∀ F : Finset ℕ → ℝ, ∑ s ∈ strings (n + 1) (k + 1), F s =
        ∑ s ∈ A, F s + ∑ t ∈ B, F (insert n t) := by
      intro F
      rw [hsplit, sum_union hdisj, sum_image (fun x hx y hy e => hinj hx hy e)]
    have hcA : (0 : ℝ) < A.card := by rw [card_strings]; exact_mod_cast Nat.choose_pos hk'
    have hcB : (0 : ℝ) < B.card := by rw [card_strings]; exact_mod_cast Nat.choose_pos (by omega)
    have hcard : ((strings (n + 1) (k + 1)).card : ℝ) = A.card + B.card := by
      rw [card_strings, card_strings, card_strings, Nat.choose_succ_succ']; push_cast; ring
    have hLA : Lip A g d := fun s hs s' hs' i j h =>
      hL s (by rw [hsplit]; exact mem_union_left _ hs) s' (by rw [hsplit]; exact mem_union_left _ hs') i j h
    have hLB : Lip B (fun t => g (insert n t)) d := by
      intro t ht t' ht' i j h
      refine hL _ (by rw [hsplit]; exact mem_union_right _ (mem_image_of_mem _ ht)) _
        (by rw [hsplit]; exact mem_union_right _ (mem_image_of_mem _ ht')) i j ?_
      intro y h1 h2
      simp only [mem_insert]
      rw [h y h1 h2]
    have IA := ih (k + 1) hk' g hLA
    have IB := ih k (by omega) (fun t => g (insert n t)) hLB
    have hC := coupling n k hk' g d hL
    set E := Real.exp (l ^ 2 * n * d ^ 2 / 8)
    set m0 := avg A g
    set m1 := avg B (fun t => g (insert n t))
    set m := avg (strings (n + 1) (k + 1)) g
    have hm : m = (A.card * m0 + B.card * m1) / (A.card + B.card) := by
      simp only [m, m0, m1, avg]
      rw [hsum, hcard]
      field_simp
    have SA : ∑ s ∈ A, Real.exp (l * (g s - m)) ≤ Real.exp (l * (m0 - m)) * (A.card * E) := by
      have e : ∑ s ∈ A, Real.exp (l * (g s - m)) =
          Real.exp (l * (m0 - m)) * ∑ s ∈ A, Real.exp (l * (g s - m0)) := by
        rw [mul_sum]; refine sum_congr rfl fun s _ => ?_
        rw [← Real.exp_add]; ring_nf
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      unfold avg at IA
      rwa [div_le_iff₀ hcA, mul_comm] at IA
    have SB : ∑ t ∈ B, Real.exp (l * (g (insert n t) - m)) ≤
        Real.exp (l * (m1 - m)) * (B.card * E) := by
      have e : ∑ t ∈ B, Real.exp (l * (g (insert n t) - m)) =
          Real.exp (l * (m1 - m)) * ∑ t ∈ B, Real.exp (l * (g (insert n t) - m1)) := by
        rw [mul_sum]; refine sum_congr rfl fun s _ => ?_
        rw [← Real.exp_add]; ring_nf
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      unfold avg at IB
      rwa [div_le_iff₀ hcB, mul_comm] at IB
    have hp0 : 0 ≤ (A.card : ℝ) / (A.card + B.card) := by positivity
    have hp1 : (A.card : ℝ) / (A.card + B.card) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have H := hoeff2 ((A.card : ℝ) / (A.card + B.card)) (m0 - m) (m1 - m) d l hp0 hp1
      (by rw [hm]; field_simp; ring) (by rw [show m0 - m - (m1 - m) = m0 - m1 by ring]; exact hC)
    show (∑ s ∈ strings (n + 1) (k + 1), Real.exp (l * (g s - m))) /
      ((strings (n + 1) (k + 1)).card : ℝ) ≤ _
    rw [hsum, hcard, div_le_iff₀ (by positivity)]
    have e2 : Real.exp (l ^ 2 * ((n + 1 : ℕ) : ℝ) * d ^ 2 / 8) = E * Real.exp (l ^ 2 * d ^ 2 / 8) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    rw [e2]
    have H' : (A.card : ℝ) * Real.exp (l * (m0 - m)) + B.card * Real.exp (l * (m1 - m)) ≤
        (A.card + B.card) * Real.exp (l ^ 2 * d ^ 2 / 8) := by
      have hpos : (0 : ℝ) < A.card + B.card := by positivity
      have q : (1 - (A.card : ℝ) / (A.card + B.card)) = B.card / (A.card + B.card) := by
        field_simp; ring
      rw [q] at H
      have h3 : ((A.card : ℝ) + B.card) * ((A.card : ℝ) / (A.card + B.card) * Real.exp (l * (m0 - m)) +
          B.card / (A.card + B.card) * Real.exp (l * (m1 - m))) =
          (A.card : ℝ) * Real.exp (l * (m0 - m)) + B.card * Real.exp (l * (m1 - m)) := by
        field_simp
      rw [← h3]
      exact mul_le_mul_of_nonneg_left H hpos.le
    have hE : 0 ≤ E := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left H' hE]

/-- Exponential moment bound (Hoeffding-Azuma on the slice), proved below by induction
on n: split the strings by whether position n is used, apply Hoeffding lemma to the
two-point variable of conditional means (which differ by at most d, see `coupling`). -/
lemma mgf_bound (n k : ℕ) (hk : k ≤ n) (f : Finset ℕ → ℕ) (d : ℝ) (hd : 0 < d)
    (hlip : ∀ s ∈ strings n k, ∀ s' ∈ strings n k, ∀ i j : ℕ,
        (∀ y, y ≠ i → y ≠ j → (y ∈ s ↔ y ∈ s')) → |(f s : ℝ) - f s'| ≤ d) (l : ℝ) :
    (∑ s ∈ strings n k, Real.exp (l * ((f s : ℝ) -
        (∑ s ∈ strings n k, (f s : ℝ)) / ((strings n k).card : ℝ)))) /
      ((strings n k).card : ℝ) ≤ Real.exp (l ^ 2 * n * d ^ 2 / 8) :=
  core d hd.le l n k hk (fun s => (f s : ℝ)) hlip

/-- Chernoff counting bound on a finite set. -/
lemma chernoff {α : Type*} (Ω : Finset α) (g : α → ℝ) (μ t l : ℝ) (hl : 0 ≤ l)
    [DecidablePred fun s => μ + t ≤ g s] :
    ((Ω.filter fun s => μ + t ≤ g s).card : ℝ) ≤
      Real.exp (-l * t) * ∑ s ∈ Ω, Real.exp (l * (g s - μ)) := by
  rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
  calc (∑ s ∈ Ω.filter fun s => μ + t ≤ g s, ((1 : ℕ) : ℝ))
      ≤ ∑ s ∈ Ω.filter fun s => μ + t ≤ g s, Real.exp (-l * t) * Real.exp (l * (g s - μ)) := by
        refine Finset.sum_le_sum fun s hs => ?_
        rw [Finset.mem_filter] at hs
        rw [← Real.exp_add, Nat.cast_one]
        apply Real.one_le_exp
        nlinarith [hs.2]
    _ ≤ ∑ s ∈ Ω, Real.exp (-l * t) * Real.exp (l * (g s - μ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)

/-- Bounded differences on the slice, derived from `mgf_bound` (constant c = 2). -/
lemma slice_concentration : ∃ c : ℝ, 0 < c ∧
    ∀ (n k : ℕ), 0 < n → k ≤ n → ∀ (f : Finset ℕ → ℕ) (d : ℝ), 0 < d →
      (∀ s ∈ strings n k, ∀ s' ∈ strings n k, ∀ i j : ℕ,
        (∀ y, y ≠ i → y ≠ j → (y ∈ s ↔ y ∈ s')) → |(f s : ℝ) - f s'| ≤ d) →
      ∀ t : ℝ, 0 ≤ t → upperTail n k f t ≤ Real.exp (-c * t ^ 2 / (n * d ^ 2)) := by
  refine ⟨2, by norm_num, ?_⟩
  intro n k hn hk f d hd hlip t ht
  have hcard : (0 : ℝ) < ((strings n k).card : ℝ) := by
    unfold strings
    rw [Finset.card_powersetCard, Finset.card_range]
    exact_mod_cast Nat.choose_pos hk
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set l : ℝ := 4 * t / (n * d ^ 2) with hl_def
  have hl : 0 ≤ l := by positivity
  have A := mgf_bound n k hk f d hd hlip l
  unfold upperTail
  dsimp only
  refine le_trans (div_le_div_of_nonneg_right (chernoff _ _ _ _ l hl) hcard.le) ?_
  rw [mul_div_assoc]
  calc _ ≤ Real.exp (-l * t) * Real.exp (l ^ 2 * n * d ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left A (Real.exp_pos _).le
    _ = Real.exp (-2 * t ^ 2 / (n * d ^ 2)) := by
        rw [← Real.exp_add]
        congr 1
        rw [hl_def]
        field_simp
        ring

lemma card_shift_le_one (n m y : ℕ) :
    ((range n).filter fun x => (x + m) % n = y).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  simp only [mem_filter, mem_range] at ha hb
  have h : (a + m) ≡ (b + m) [MOD n] := by
    unfold Nat.ModEq; rw [ha.2, hb.2]
  have h2 := Nat.ModEq.add_right_cancel' m h
  unfold Nat.ModEq at h2
  rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at h2

/-- Window statistics move by at most 6 when two positions change. -/
lemma window_lip (n : ℕ) (P : Finset ℕ → ℕ → Prop) [∀ s, DecidablePred (P s)]
    (hP : ∀ s s' : Finset ℕ, ∀ x, x < n → (x ∈ s ↔ x ∈ s') →
      ((x + 1) % n ∈ s ↔ (x + 1) % n ∈ s') → ((x + 2) % n ∈ s ↔ (x + 2) % n ∈ s') →
      (P s x ↔ P s' x))
    (s s' : Finset ℕ) (i j : ℕ) (hag : ∀ y, y ≠ i → y ≠ j → (y ∈ s ↔ y ∈ s')) :
    ((range n).filter (P s)).card ≤ ((range n).filter (P s')).card + 6 := by
  classical
  let B : ℕ → ℕ → Finset ℕ := fun m y => (range n).filter fun x => (x + m) % n = y
  have hsub : (range n).filter (P s) \ (range n).filter (P s') ⊆
      ((B 0 i ∪ B 0 j) ∪ (B 1 i ∪ B 1 j)) ∪ (B 2 i ∪ B 2 j) := by
    intro x hx
    simp only [mem_sdiff, mem_filter, mem_range, not_and] at hx
    by_contra hc
    simp only [B, mem_union, mem_filter, mem_range, not_or, not_and, Nat.add_zero] at hc
    have hx0 : x % n = x := Nat.mod_eq_of_lt hx.1.1
    apply hx.2 hx.1.1
    refine (hP s s' x hx.1.1 ?_ ?_ ?_).mp hx.1.2
    · apply hag
      · intro e; exact hc.1.1.1 hx.1.1 (by rw [hx0]; exact e)
      · intro e; exact hc.1.1.2 hx.1.1 (by rw [hx0]; exact e)
    · exact hag _ (hc.1.2.1 hx.1.1) (hc.1.2.2 hx.1.1)
    · exact hag _ (hc.2.1 hx.1.1) (hc.2.2 hx.1.1)
  have hB : ∀ m y, (B m y).card ≤ 1 := fun m y => card_shift_le_one n m y
  have h1 := Finset.card_le_card_sdiff_add_card (s := (range n).filter (P s))
    (t := (range n).filter (P s'))
  have h2 := Finset.card_le_card hsub
  have h3 : (((B 0 i ∪ B 0 j) ∪ (B 1 i ∪ B 1 j)) ∪ (B 2 i ∪ B 2 j)).card ≤ 6 := by
    refine (card_union_le _ _).trans ?_
    have a1 := (card_union_le (B 0 i ∪ B 0 j) (B 1 i ∪ B 1 j))
    have a2 := card_union_le (B 0 i) (B 0 j)
    have a3 := card_union_le (B 1 i) (B 1 j)
    have a4 := card_union_le (B 2 i) (B 2 j)
    have := hB 0 i; have := hB 0 j; have := hB 1 i; have := hB 1 j
    have := hB 2 i; have := hB 2 j
    omega
  omega

lemma window_lip_abs (n : ℕ) (P : Finset ℕ → ℕ → Prop) [∀ s, DecidablePred (P s)]
    (hP : ∀ s s' : Finset ℕ, ∀ x, x < n → (x ∈ s ↔ x ∈ s') →
      ((x + 1) % n ∈ s ↔ (x + 1) % n ∈ s') → ((x + 2) % n ∈ s ↔ (x + 2) % n ∈ s') →
      (P s x ↔ P s' x))
    (s s' : Finset ℕ) (i j : ℕ) (hag : ∀ y, y ≠ i → y ≠ j → (y ∈ s ↔ y ∈ s')) :
    |(((range n).filter (P s)).card : ℝ) - ((range n).filter (P s')).card| ≤ 6 := by
  have a := window_lip n P hP s s' i j hag
  have b := window_lip n P hP s' s i j (fun y h1 h2 => (hag y h1 h2).symm)
  rw [abs_sub_le_iff]
  constructor
  · have : (((range n).filter (P s)).card : ℝ) ≤ ((range n).filter (P s')).card + 6 := by
      exact_mod_cast a
    linarith
  · have : (((range n).filter (P s')).card : ℝ) ≤ ((range n).filter (P s)).card + 6 := by
      exact_mod_cast b
    linarith

lemma lip_pairs (n : ℕ) (s s' : Finset ℕ) (i j : ℕ)
    (hag : ∀ y, y ≠ i → y ≠ j → (y ∈ s ↔ y ∈ s')) :
    |(pairs n s : ℝ) - pairs n s'| ≤ 6 := by
  unfold pairs
  exact window_lip_abs n (fun s x => x ∈ s ∧ (x + 1) % n ∈ s)
    (fun s s' x _ h0 h1 _ => by rw [h0, h1]) s s' i j hag

lemma lip_triples (n : ℕ) (s s' : Finset ℕ) (i j : ℕ)
    (hag : ∀ y, y ≠ i → y ≠ j → (y ∈ s ↔ y ∈ s')) :
    |(triples n s : ℝ) - triples n s'| ≤ 6 := by
  unfold triples
  exact window_lip_abs n (fun s x => x ∉ s ∧ (x + 1) % n ∈ s ∧ (x + 2) % n ∈ s)
    (fun s s' x _ h0 h1 h2 => by rw [h0, h1, h2]) s s' i j hag

end OMA.P_mo_468656

open OMA.P_mo_468656 in
theorem OMA.solution : type_of% @OMA.S_mo_468656.main := by
  obtain ⟨c, hc, h⟩ := slice_concentration
  refine ⟨c / 36, by positivity, fun n k hn hk t ht => ⟨?_, ?_⟩⟩
  · have := h n k hn hk (OMA.S_mo_468656.pairs n) 6 (by norm_num)
      (fun s _ s' _ i j hag => lip_pairs n s s' i j hag) t ht
    refine this.trans (le_of_eq ?_)
    congr 1
    ring
  · have := h n k hn hk (OMA.S_mo_468656.triples n) 6 (by norm_num)
      (fun s _ s' _ i j hag => lip_triples n s s' i j hag) t ht
    refine this.trans (le_of_eq ?_)
    congr 1
    ring
