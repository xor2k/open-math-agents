import OMAStatements.S_mo_132443

open Finset OMA.S_mo_132443
open scoped BigOperators

private lemma sum_incoming_mul {S A : Type} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (m : S → A → ℝ) (h : S → ℝ) :
    (∑ y, incoming P m y * h y) = ∑ x, ∑ a, m x a * ∑ y, P x a y * h y := by
  simp only [incoming, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private lemma occupation_certificate {S A : Type} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (m r : S → A → ℝ) (h : S → ℝ) (hm : occupation P m) :
    reward m r = reward m (residual P r h) ∧
      ∀ lo hi : ℝ,
        (∀ x a, 0 < m x a → lo ≤ residual P r h x a) →
        (∀ x a, 0 < m x a → residual P r h x a ≤ hi) →
        lo ≤ reward m r ∧ reward m r ≤ hi := by
  obtain ⟨hnonneg, hmass, hflow⟩ := hm
  -- Stationarity identifies the incoming and outgoing averages of the bias.
  have hbalance : (∑ x, ∑ a, m x a * h x) =
      ∑ x, ∑ a, m x a * ∑ y, P x a y * h y := calc
    _ = ∑ x, (∑ a, m x a) * h x := by simp only [sum_mul]
    _ = ∑ x, incoming P m x * h x := by simp only [hflow]
    _ = _ := sum_incoming_mul P m h
  have hinvariance : reward m r = reward m (residual P r h) := by
    simp only [reward, residual, returnWithBias, mul_sub, mul_add, sum_sub_distrib,
      sum_add_distrib, ← hbalance, add_sub_cancel_right]
  refine ⟨hinvariance, ?_⟩
  intro lo hi hlo hhi
  have hpoint (x : S) (a : A) :
      m x a * lo ≤ m x a * residual P r h x a ∧
        m x a * residual P r h x a ≤ m x a * hi := by
    rcases (hnonneg x a).eq_or_lt with hz | hp
    · simp [← hz]
    · exact ⟨mul_le_mul_of_nonneg_left (hlo x a hp) hp.le,
        mul_le_mul_of_nonneg_left (hhi x a hp) hp.le⟩
  have hconstant (c : ℝ) : (∑ x, ∑ a, m x a * c) = c := by
    simp only [← sum_mul]
    change mass m * c = c
    rw [hmass, one_mul]
  rw [hinvariance]
  constructor
  · rw [← hconstant lo]
    exact sum_le_sum fun x _ => sum_le_sum fun a _ => (hpoint x a).1
  · rw [← hconstant hi]
    exact sum_le_sum fun x _ => sum_le_sum fun a _ => (hpoint x a).2

private lemma tv_bound {S : Type} [Fintype S] (p q h : S → ℝ) (l u : ℝ)
    (hmass : (∑ y, p y) = ∑ y, q y) (hh : ∀ y, l ≤ h y ∧ h y ≤ u) :
    |(∑ y, p y * h y) - (∑ y, q y * h y)| ≤ tv p q * (u - l) := by
  -- The difference of the two rows has mass zero, so the midpoint can be subtracted.
  let c : ℝ := (l + u) / 2
  have hcenter (y : S) : |h y - c| ≤ (u - l) / 2 := by
    obtain ⟨hlo, hhi⟩ := hh y
    dsimp only [c]
    exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
  have hzero : (∑ y, (p y - q y)) = 0 := by rw [sum_sub_distrib, hmass, sub_self]
  have heq : (∑ y, (p y - q y) * (h y - c)) =
      (∑ y, p y * h y) - (∑ y, q y * h y) := calc
    _ = (∑ y, (p y - q y) * h y) - (∑ y, (p y - q y)) * c := by
      rw [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => mul_sub _ _ _
    _ = _ := by simp only [hzero, zero_mul, sub_zero, sub_mul, sum_sub_distrib]
  rw [← heq]
  calc
    _ ≤ ∑ y, |(p y - q y) * (h y - c)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, |p y - q y| * ((u - l) / 2) := sum_le_sum fun y _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hcenter y) (abs_nonneg _)
    _ = tv p q * (u - l) := by
      rw [← sum_mul, tv]
      ring

private lemma sum_aggregate_mul {S C : Type} [Fintype S] [Fintype C] [DecidableEq C]
    (tag : S → C) (p : S → ℝ) (h : C → ℝ) :
    (∑ j, aggregate tag p j * h j) = ∑ y, p y * h (tag y) := by
  -- The weight is constant on each fiber, as in the grouping in proofs/mo-154572.lean.
  simp only [aggregate, sum_mul]
  calc
    (∑ j : C, ∑ y ∈ univ.filter (fun y => tag y = j), p y * h j)
        = ∑ j : C, ∑ y ∈ univ.filter (fun y => tag y = j), p y * h (tag y) := by
      refine sum_congr rfl fun j _ => sum_congr rfl fun y hy => ?_
      rw [(mem_filter.mp hy).2]
    _ = _ := sum_fiberwise univ tag (fun y => p y * h (tag y))

theorem OMA.solution : type_of% @OMA.S_mo_132443.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S A _ _ P m v hP hm hflow
    -- Summing the balance equations detects the reference volume (fedja, MathOverflow 132443).
    have htotal : (∑ y, incoming P m y) = mass m := by
      simpa only [mul_one, hP, mass] using sum_incoming_mul P m (fun _ => 1)
    calc
      v = v * mass m := by rw [hm, mul_one]
      _ = ∑ y, v * ∑ a, m y a := by rw [mass, mul_sum]
      _ = ∑ y, incoming P m y := sum_congr rfl fun y _ => hflow y
      _ = 1 := htotal.trans hm
  · intro S A _ _ P m r h hm
    exact occupation_certificate P m r h hm
  · intro S A _ _ _ P r ν ε l u h g hP hν hminor hh x x'
    -- The common part of each row gives the same contribution at every state and action.
    let d (y : S) : ℝ := h y - g y
    let common : ℝ := ∑ y, ε * ν y * d y
    have hrow (z : S) (a : A) :
        common + (1 - ε) * l ≤ returnWithBias P r h z a - returnWithBias P r g z a ∧
        returnWithBias P r h z a - returnWithBias P r g z a ≤ common + (1 - ε) * u := by
      let w (y : S) : ℝ := P z a y - ε * ν y
      have hw (y : S) : 0 ≤ w y := sub_nonneg.mpr (hminor z a y)
      have hw_sum : (∑ y, w y) = 1 - ε := by
        simp only [w, sum_sub_distrib, ← mul_sum, hP, hν, mul_one]
      have hdiff : returnWithBias P r h z a - returnWithBias P r g z a =
          common + ∑ y, w y * d y := by
        unfold returnWithBias
        rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
        dsimp only [common, w, d]
        rw [← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      have hlower : (∑ y, w y * l) ≤ ∑ y, w y * d y :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hh y).1 (hw y)
      have hupper : (∑ y, w y * d y) ≤ ∑ y, w y * u :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hh y).2 (hw y)
      simp only [← sum_mul, hw_sum] at hlower hupper
      rw [hdiff]
      exact ⟨add_le_add le_rfl hlower, add_le_add le_rfl hupper⟩
    obtain ⟨a, ha, hmax⟩ : ∃ a ∈ (univ : Finset A),
        bellman P r h x = returnWithBias P r h x a :=
      exists_mem_eq_sup' univ_nonempty _
    obtain ⟨a', ha', hmax'⟩ : ∃ a' ∈ (univ : Finset A),
        bellman P r g x' = returnWithBias P r g x' a' :=
      exists_mem_eq_sup' univ_nonempty _
    have hg : returnWithBias P r g x a ≤ bellman P r g x :=
      le_sup' (returnWithBias P r g x) ha
    have hh' : returnWithBias P r h x' a' ≤ bellman P r h x' :=
      le_sup' (returnWithBias P r h x') ha'
    rw [hmax, hmax']
    linarith only [hg, hh', (hrow x a).2, (hrow x' a').1]
  · intro S _ p q h l u hmass hh
    exact tv_bound p q h l u hmass hh
  · intro S A C _ _ _ _ tag P Q m r s h l u lo hi δr δp hm hP hQ hlu
      hh hr hp hlo hhi
    let lifted (y : S) : ℝ := h (tag y)
    have hmass (x : S) (a : A) :
        (∑ j, aggregate tag (P x a) j) = ∑ j, Q (tag x) a j := by
      simpa only [mul_one, hP x a, hQ (tag x) a] using
        sum_aggregate_mul tag (P x a) (fun _ => 1)
    have herror (x : S) (a : A) :
        |residual P r lifted x a - residual Q s h (tag x) a| ≤ δr + δp * (u - l) := by
      have hrow :
          |(∑ y, P x a y * lifted y) - (∑ j, Q (tag x) a j * h j)| ≤ δp * (u - l) := by
        dsimp only [lifted]
        rw [← sum_aggregate_mul tag (P x a) h]
        exact (tv_bound _ _ h l u (hmass x a) hh).trans
          (mul_le_mul_of_nonneg_right (hp x a) (sub_nonneg.mpr hlu))
      have hdiff : residual P r lifted x a - residual Q s h (tag x) a =
          (r x a - s (tag x) a) +
            ((∑ y, P x a y * lifted y) - (∑ j, Q (tag x) a j * h j)) := by
        unfold residual returnWithBias lifted
        ring
      rw [hdiff]
      exact (abs_add_le _ _).trans (add_le_add (hr x a) hrow)
    refine (occupation_certificate P m r lifted hm).2 _ _ ?_ ?_
    · intro x a hpos
      linarith only [hlo x a hpos, (abs_le.mp (herror x a)).1]
    · intro x a hpos
      linarith only [hhi x a hpos, (abs_le.mp (herror x a)).2]
