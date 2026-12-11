import OMAReductions.R_opg_rendezvous_on_a_line_R1_H1_R1

/-! The finite-horizon lower bound for two unit-speed discrete walks. -/

open scoped ENNReal

private def walk (w : ℕ → Bool) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, if w i then 1 else -1

private def prefixPos {n : ℕ} (u : Fin n → Bool) (k : ℕ) : ℤ :=
  ∑ i : Fin n, if i.val < k then (if u i then 1 else -1) else 0

private lemma prefixPos_eq_walk (w : ℕ → Bool) {n k : ℕ} (hk : k ≤ n) :
    prefixPos (fun i : Fin n => w i.val) k = walk w k := by
  let f (i : ℕ) : ℤ := if w i then 1 else -1
  change (∑ i : Fin n, if i.val < k then f i.val else 0) = ∑ i ∈ Finset.range k, f i
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < k then f i else 0) n, ← Finset.sum_filter]
  have hfilter : (Finset.range n).filter (· < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter]

/-- Each step contributes at most one to the distance from the starting position. -/
private lemma walk_displacement (w : ℕ → Bool) {n k : ℕ} (hk : n ≤ k) :
    (walk w n - walk w k).natAbs ≤ k - n := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hkn ih =>
      let d : ℤ := if w k then 1 else -1
      have hd : d.natAbs = 1 := by unfold d; split <;> decide
      have hstep : walk w (k + 1) = walk w k + d := by
        simp only [walk, Finset.sum_range_succ, d]
      calc
        _ = ((walk w n - walk w k) - d).natAbs := by rw [hstep, sub_add_eq_sub_sub]
        _ ≤ (walk w n - walk w k).natAbs + d.natAbs := Int.natAbs_sub_le _ _
        _ ≤ (k + 1) - n := by omega

private noncomputable def horizonHit {n : ℕ} (a b : ℤ) (u v : Fin n → Bool) : ℝ≥0∞ :=
  min (⨅ k : {k : Fin (n + 1) // a * prefixPos u k = 2 + b * prefixPos v k},
    (k.val.val : ℝ≥0∞))
    ((n + (a * prefixPos u n - (2 + b * prefixPos v n)).natAbs / 2 : ℕ) : ℝ≥0∞)

private noncomputable def fullHit (a b : ℤ) (w₁ w₂ : ℕ → Bool) : ℝ≥0∞ :=
  ⨅ k : {k : ℕ // a * walk w₁ k = 2 + b * walk w₂ k}, (k.val : ℝ≥0∞)

private lemma horizonHit_le_fullHit (n : ℕ) (w₁ w₂ : ℕ → Bool) (a b : ℤ)
    (ha : a.natAbs = 1) (hb : b.natAbs = 1) :
    horizonHit a b (fun i : Fin n => w₁ i.val) (fun i : Fin n => w₂ i.val) ≤ fullHit a b w₁ w₂ := by
  unfold fullHit
  apply le_iInf
  rintro ⟨k, hmeet⟩
  by_cases hk : k ≤ n
  · have h : a * prefixPos (fun i : Fin n => w₁ i.val) k =
        2 + b * prefixPos (fun i : Fin n => w₂ i.val) k := by
      rw [prefixPos_eq_walk w₁ hk, prefixPos_eq_walk w₂ hk]
      exact hmeet
    let t : {i : Fin (n + 1) // a * prefixPos (fun j : Fin n => w₁ j.val) i =
        2 + b * prefixPos (fun j : Fin n => w₂ j.val) i} := ⟨⟨k, by omega⟩, h⟩
    exact (min_le_left _ _).trans (iInf_le _ t)
  · have hnk : n ≤ k := by omega
    have hrew : a * walk w₁ n - (2 + b * walk w₂ n) =
        a * (walk w₁ n - walk w₁ k) - b * (walk w₂ n - walk w₂ k) := by
      linear_combination hmeet
    have hgap : (a * walk w₁ n - (2 + b * walk w₂ n)).natAbs ≤ 2 * (k - n) := by
      rw [hrew]
      refine (Int.natAbs_sub_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_mul, ha, hb, one_mul, one_mul]
      have hu := walk_displacement w₁ hnk
      have hv := walk_displacement w₂ hnk
      omega
    refine (min_le_right _ _).trans ?_
    rw [prefixPos_eq_walk w₁ le_rfl, prefixPos_eq_walk w₂ le_rfl]
    exact_mod_cast (show n + (a * walk w₁ n - (2 + b * walk w₂ n)).natAbs / 2 ≤ k by omega)

/-- The truncated meeting-time average is a lower bound on the full average. -/
theorem OMA.solution : OMA.R_opg_rendezvous_on_a_line_R1_H1_R1.H1 := by
  intro n w₁ w₂
  let u : Fin n → Bool := fun i => w₁ i.val
  let v : Fin n → Bool := fun i => w₂ i.val
  change (horizonHit 1 1 u v + horizonHit 1 (-1) u v + horizonHit (-1) 1 u v +
    horizonHit (-1) (-1) u v) / 4 ≤
    (fullHit 1 1 w₁ w₂ + fullHit 1 (-1) w₁ w₂ + fullHit (-1) 1 w₁ w₂ + fullHit (-1) (-1) w₁ w₂) / 4
  have hh (a b : ℤ) (ha : a.natAbs = 1) (hb : b.natAbs = 1) :
      horizonHit a b u v ≤ fullHit a b w₁ w₂ := horizonHit_le_fullHit n w₁ w₂ a b ha hb
  exact ENNReal.div_le_div_right
    (add_le_add (add_le_add (add_le_add (hh 1 1 (by decide) (by decide))
      (hh 1 (-1) (by decide) (by decide))) (hh (-1) 1 (by decide) (by decide)))
      (hh (-1) (-1) (by decide) (by decide))) 4
