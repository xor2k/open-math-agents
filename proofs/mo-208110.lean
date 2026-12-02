import OMAStatements.S_mo_208110

/-!
Following Eric Wofsey's comment on MathOverflow 208110, we use stereographic coordinates
to identify the infinite sphere with the weak union of the finite-dimensional real spaces.
Interleaving coordinates then gives a model with two sphere factors, on which the two
generators act antipodally in their respective factors.
-/

open OMA.S_mo_208110
open Function Set Filter
open scoped Topology

namespace OMA
namespace InfiniteSphere

noncomputable section

private theorem continuous_stage {X : Type*} [TopologicalSpace X]
    (s : ℕ → Set X) (n : ℕ) : Continuous (stageInclusion s n) :=
  continuous_iff_coinduced_le.2 (le_iSup (fun i =>
    TopologicalSpace.coinduced (stageInclusion s i) inferInstance) n)

private theorem continuous_union {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : ℕ → Set X} {f : DirectUnion s → Y}
    (h : ∀ n, Continuous (f ∘ stageInclusion s n)) : Continuous f :=
  continuous_iSup_dom.2 fun n => continuous_coinduced_dom.2 (h n)

private theorem continuous_into_stage {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    {s : ℕ → Set X} (f : A → DirectUnion s) (n : ℕ)
    (hf : Continuous (fun x => (f x).1)) (h : ∀ x, (f x).1 ∈ s n) :
    Continuous f :=
  (continuous_stage s n).comp (hf.subtype_mk h)

private abbrev Seq := ℕ → ℝ

private theorem supported_mono {m n : ℕ} {x : Seq} (h : m ≤ n) (hx : supported m x) :
    supported n x := fun i hi => hx i (h.trans hi)

private theorem squareSum_range {n : ℕ} {x : Seq} (hx : supported n x) :
    squareSum x = ∑ i ∈ Finset.range n, x i ^ 2 := by
  apply tsum_eq_sum
  intro i hi
  rw [hx i (by simpa using hi), zero_pow (by decide : (2 : ℕ) ≠ 0)]

private theorem squareSum_nonneg {n : ℕ} {x : Seq} (hx : supported n x) :
    0 ≤ squareSum x := by
  rw [squareSum_range hx]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem continuous_squareSum {p : Seq → Prop} (n : ℕ) :
    Continuous (fun x : sequenceStages p n => squareSum x.1) := by
  simp_rw [fun x : sequenceStages p n => squareSum_range x.2.1]
  exact continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp continuous_subtype_val).pow 2)

private def unitSeq (n : ℕ) : Seq := fun i => if i = n then 1 else 0

private theorem coord_sq_le_one {n : ℕ} {x : Seq} (hx : supported n x)
    (hs : squareSum x = 1) (j : ℕ) : x j ^ 2 ≤ 1 := by
  by_cases hj : j < n
  · rw [← hs, squareSum_range hx]
    exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr hj)
  · simp [hx j (Nat.le_of_not_gt hj)]

private theorem eq_unitSeq {n : ℕ} {x : Seq} (hx : supported n x)
    (hs : squareSum x = 1) {j : ℕ} (hj : x j = 1) : x = unitSeq j := by
  funext i
  by_cases h : i = j
  · subst i
    simpa [unitSeq] using hj
  simp only [unitSeq, h, if_false]
  by_cases hi : i < n
  · have hjn : j < n := by
      by_contra! h
      have := hx j h
      linarith
    have hij := Finset.sum_le_sum_of_subset_of_nonneg
      (s := ({i, j} : Finset ℕ)) (t := Finset.range n) (f := fun k => x k ^ 2)
      (Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr hi,
        Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hjn)⟩) (fun _ _ _ => sq_nonneg _)
    rw [← squareSum_range hx, hs] at hij
    simp [h, hj] at hij
    nlinarith [sq_nonneg (x i)]
  · exact hx i (Nat.le_of_not_gt hi)

/-- Stereographic translation of a circle, written in homogeneous coordinates. -/
private def circleDen (r a b t : ℝ) : ℝ := r + t * b + t ^ 2 * (r + a) / 2

private def circleMove (r t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let d := circleDen r p.1 p.2 t
  (r * (r + p.1) / d - r, r * (p.2 + t * (r + p.1)) / d)

private theorem circleDen_pos {r a b : ℝ} (hr : 0 < r)
    (h : a ^ 2 + b ^ 2 ≤ r ^ 2) (t : ℝ) : 0 < circleDen r a b t := by
  have ha : 0 ≤ r + a := by nlinarith [sq_nonneg b]
  rcases ha.eq_or_lt with he | hp
  · have hb : b = 0 := by
      have he' : a = -r := by linarith
      rw [he'] at h
      nlinarith
    simpa [circleDen, hb, ← he] using hr
  · have hp' : 0 < (r + a) ^ 2 := sq_pos_of_pos hp
    have hmul : 0 < 2 * (r + a) * circleDen r a b t := by
      calc
        _ = (b + t * (r + a)) ^ 2 + (r + a) ^ 2 + (r ^ 2 - a ^ 2 - b ^ 2) := by
          unfold circleDen
          ring
        _ > 0 := by nlinarith [sq_nonneg (b + t * (r + a))]
    exact pos_of_mul_pos_right hmul (by positivity)

private theorem circleMove_zero {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℝ) :
    circleMove r 0 p = p := by
  ext <;> simp [circleMove, circleDen, hr, mul_div_cancel_left₀]

private theorem circleMove_norm {r : ℝ} {p : ℝ × ℝ} (hr : 0 < r)
    (hp : p.1 ^ 2 + p.2 ^ 2 = r ^ 2) (t : ℝ) :
    (circleMove r t p).1 ^ 2 + (circleMove r t p).2 ^ 2 = r ^ 2 := by
  let d := circleDen r p.1 p.2 t
  have hd : d ≠ 0 := (circleDen_pos hr hp.le t).ne'
  change (r * (r + p.1) / d - r) ^ 2 + (r * (p.2 + t * (r + p.1)) / d) ^ 2 = r ^ 2
  have h : (r + p.1) ^ 2 + (p.2 + t * (r + p.1)) ^ 2 = 2 * (r + p.1) * d := by
    dsimp [d, circleDen]
    linear_combination hp
  field_simp [hd]
  linear_combination h

private theorem circleMove_inverse {r : ℝ} {p : ℝ × ℝ} (hr : 0 < r)
    (hp : p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2) (t : ℝ) :
    circleMove r (-t) (circleMove r t p) = p := by
  let d := circleDen r p.1 p.2 t
  have hd : d ≠ 0 := (circleDen_pos hr hp t).ne'
  have he : circleDen r (circleMove r t p).1 (circleMove r t p).2 (-t) = r ^ 2 / d := by
    change circleDen r (r * (r + p.1) / d - r) (r * (p.2 + t * (r + p.1)) / d)
      (-t) = r ^ 2 / d
    unfold circleDen
    field_simp [hd]
    dsimp [d, circleDen]
    ring
  ext
  · change r * (r + (r * (r + p.1) / d - r)) /
      circleDen r (circleMove r t p).1 (circleMove r t p).2 (-t) - r = p.1
    rw [he]
    field_simp [hd, hr.ne']
    ring
  · change r * (r * (p.2 + t * (r + p.1)) / d + -t * (r + (r * (r + p.1) / d - r))) /
      circleDen r (circleMove r t p).1 (circleMove r t p).2 (-t) = p.2
    rw [he]
    field_simp [hd, hr.ne']
    ring

private def pairSq (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

private def pairRadius (p : ℝ × ℝ) : ℝ := max (1 / 2) (√(pairSq p))

private theorem pairRadius_pos (p : ℝ × ℝ) : 0 < pairRadius p :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

private theorem pairSq_le_radius (p : ℝ × ℝ) : pairSq p ≤ pairRadius p ^ 2 := by
  have h : 0 ≤ pairSq p := by unfold pairSq; positivity
  exact (Real.sq_sqrt h).symm.le.trans
    ((sq_le_sq₀ (Real.sqrt_nonneg _) (pairRadius_pos p).le).2 (le_max_right _ _))

/-- The translation is zero below a threshold in the squared plane radius.
The threshold tends to one as the plane moves out along the coordinates. -/
private def moveParam (n : ℕ) (s : ℝ) : ℝ :=
  max 0 (1 - ((n : ℝ) + 2) * (1 - s))

private def pairMove (n : ℕ) (e : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  circleMove (pairRadius p) (e * moveParam n (pairSq p)) p

private theorem moveParam_zero {n : ℕ} {s : ℝ} (h : 1 ≤ ((n : ℝ) + 2) * (1 - s)) :
    moveParam n s = 0 := by unfold moveParam; exact max_eq_left (by linarith)

private theorem pairMove_fix {n : ℕ} {e : ℝ} {p : ℝ × ℝ}
    (h : 1 ≤ ((n : ℝ) + 2) * (1 - pairSq p)) : pairMove n e p = p := by
  simp [pairMove, moveParam_zero h, circleMove_zero (pairRadius_pos p).ne']

private theorem pairMove_small {n : ℕ} {e : ℝ} {p : ℝ × ℝ}
    (hp : √(pairSq p) ≤ 1 / 2) : pairMove n e p = p := by
  apply pairMove_fix
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hs : 0 ≤ pairSq p := by unfold pairSq; positivity
  have hs' := Real.sq_sqrt hs
  have ht := Real.sqrt_nonneg (pairSq p)
  nlinarith [mul_nonneg hn (show 0 ≤ 1 - pairSq p by nlinarith)]

private theorem pairMove_sq (n : ℕ) (e : ℝ) (p : ℝ × ℝ) :
    pairSq (pairMove n e p) = pairSq p := by
  by_cases hp : √(pairSq p) ≤ 1 / 2
  · rw [pairMove_small hp]
  · have hs : 0 ≤ pairSq p := by unfold pairSq; positivity
    have hr : pairRadius p ^ 2 = pairSq p := by
      unfold pairRadius
      rw [max_eq_right (le_of_not_ge hp), Real.sq_sqrt hs]
    exact (circleMove_norm (pairRadius_pos p) hr.symm _).trans hr

private theorem pairMove_inverse (n : ℕ) (e : ℝ) (p : ℝ × ℝ) :
    pairMove n (-e) (pairMove n e p) = p := by
  unfold pairMove at ⊢
  change circleMove (pairRadius (pairMove n e p)) (-e * moveParam n (pairSq (pairMove n e p)))
    (pairMove n e p) = p
  have hr : pairRadius (pairMove n e p) = pairRadius p := by
    unfold pairRadius
    rw [pairMove_sq]
  rw [hr, pairMove_sq, neg_mul]
  exact circleMove_inverse (pairRadius_pos p) (pairSq_le_radius p) _

private theorem continuous_pairMove (n : ℕ) (e : ℝ) : Continuous (pairMove n e) := by
  have hs : Continuous pairSq := by unfold pairSq; fun_prop
  have hr : Continuous pairRadius := by unfold pairRadius; fun_prop
  have ht : Continuous (fun p => e * moveParam n (pairSq p)) := by unfold moveParam; fun_prop
  have hd : Continuous (fun p : ℝ × ℝ => circleDen (pairRadius p) p.1 p.2
      (e * moveParam n (pairSq p))) := by unfold circleDen; fun_prop
  unfold pairMove circleMove
  exact (Continuous.sub (Continuous.div (by fun_prop) hd
      (fun p => (circleDen_pos (pairRadius_pos p) (pairSq_le_radius p) _).ne')) hr).prodMk
    (Continuous.div (by fun_prop) hd
      (fun p => (circleDen_pos (pairRadius_pos p) (pairSq_le_radius p) _).ne'))

private theorem pairMove_nonpos (n : ℕ) (e a : ℝ) (ha : a ≤ 0) :
    pairMove n e (a, 0) = (a, 0) := by
  by_cases hp : √(pairSq (a, 0)) ≤ 1 / 2
  · exact pairMove_small hp
  · have hr : pairRadius (a, 0) = -a := by
      unfold pairRadius
      rw [max_eq_right (le_of_not_ge hp)]
      simp [pairSq, Real.sqrt_sq_eq_abs, abs_of_nonpos ha]
    ext <;> simp [pairMove, circleMove, circleDen, hr]

private theorem pairMove_pole (n : ℕ) : pairMove n 1 (1, 0) = (0, 1) := by
  ext <;> norm_num [pairMove, pairRadius, pairSq, moveParam, circleMove, circleDen]

private def coords (n : ℕ) (x : Seq) : ℝ × ℝ := (x n, x (n + 1))

private def step (n : ℕ) (e : ℝ) (x : Seq) : Seq :=
  fun i => if i = n then (pairMove n e (coords n x)).1
    else if i = n + 1 then (pairMove n e (coords n x)).2 else x i

private theorem coords_step (n : ℕ) (e : ℝ) (x : Seq) :
    coords n (step n e x) = pairMove n e (coords n x) := by
  ext <;> simp [coords, step]

private theorem step_eq_of_ne {n i : ℕ} (e : ℝ) (x : Seq)
    (hi : i ≠ n) (hi' : i ≠ n + 1) : step n e x i = x i := by
  simp [step, hi, hi']

private theorem step_inverse (n : ℕ) (e : ℝ) (x : Seq) : step n (-e) (step n e x) = x := by
  have hc : coords n (step n (-e) (step n e x)) = coords n x := by
    rw [coords_step, coords_step, pairMove_inverse]
  funext i
  by_cases hi : i = n
  · subst i
    exact congrArg Prod.fst hc
  by_cases hi' : i = n + 1
  · subst i
    exact congrArg Prod.snd hc
  rw [step_eq_of_ne _ _ hi hi', step_eq_of_ne _ _ hi hi']

private theorem step_support {n m : ℕ} {x : Seq} (e : ℝ) (hm : n + 2 ≤ m)
    (hx : supported m x) : supported m (step n e x) := by
  intro i hi
  rw [step_eq_of_ne _ _ (by omega) (by omega), hx i hi]

private theorem step_eq_self {n : ℕ} {e : ℝ} {x : Seq}
    (h : pairMove n e (coords n x) = coords n x) : step n e x = x := by
  funext i
  simp only [step]
  rw [h]
  split_ifs with h₁ h₂
  · subst i
    rfl
  · subst i
    rfl
  · rfl

private theorem step_fix_support {n : ℕ} {x : Seq} (e : ℝ) (hx : supported n x) :
    step n e x = x := by
  apply step_eq_self
  apply pairMove_fix
  simp [coords, pairSq, hx n le_rfl, hx (n + 1) (by omega)]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  linarith

private theorem step_pole (n : ℕ) : step n 1 (unitSeq n) = unitSeq (n + 1) := by
  have hc : coords n (unitSeq n) = (1, 0) := by simp [coords, unitSeq]
  funext i
  simp [step, hc, pairMove_pole, unitSeq]
  split_ifs <;> first | rfl | omega

private theorem step_squareSum {n m : ℕ} {x : Seq} (e : ℝ) (hm : n + 2 ≤ m)
    (hx : supported m x) : squareSum (step n e x) = squareSum x := by
  let pair : Finset ℕ := {n, n + 1}
  have hsub : pair ⊆ Finset.range m := by
    apply Finset.insert_subset_iff.mpr
    exact ⟨Finset.mem_range.mpr (by omega), Finset.singleton_subset_iff.mpr
      (Finset.mem_range.mpr (by omega))⟩
  have hsum (z : Seq) : ∑ i ∈ Finset.range m, z i ^ 2 =
      (∑ i ∈ Finset.range m \ pair, z i ^ 2) + pairSq (coords n z) := by
    rw [← Finset.sum_sdiff hsub]
    simp [pair, pairSq, coords]
  have hpair : pairSq (coords n (step n e x)) = pairSq (coords n x) := by
    rw [coords_step, pairMove_sq]
  rw [squareSum_range (step_support e hm hx), squareSum_range hx, hsum, hsum, hpair]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hnot := (Finset.mem_sdiff.mp hi).2
  simp only [pair, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  rw [step_eq_of_ne _ _ hnot.1 hnot.2]

private theorem continuous_step (n : ℕ) (e : ℝ) : Continuous (step n e) := by
  have hc : Continuous (coords n) := (continuous_apply n).prodMk (continuous_apply (n + 1))
  have hp := (continuous_pairMove n e).comp hc
  apply continuous_pi
  intro i
  by_cases hi : i = n
  · simpa only [step, if_pos hi, comp_apply] using hp.fst
  by_cases hi' : i = n + 1
  · simpa only [step, if_neg hi, if_pos hi', comp_apply] using hp.snd
  · simpa only [step, if_neg hi, if_neg hi'] using (continuous_apply (A := fun _ : ℕ => ℝ) i)

private def forward : ℕ → Seq → Seq
  | 0 => id
  | n + 1 => step n 1 ∘ forward n

private def backward : ℕ → Seq → Seq
  | 0 => id
  | n + 1 => backward n ∘ step n (-1)

private theorem forward_backward (n : ℕ) (x : Seq) : forward n (backward n x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [forward, backward, comp_apply, ih]
    simpa using step_inverse n (-1) x

private theorem backward_forward (n : ℕ) (x : Seq) : backward n (forward n x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [forward, backward, comp_apply, step_inverse, ih]

private theorem forward_support {n m : ℕ} {x : Seq} (hn : n < m) (hx : supported m x) :
    supported m (forward n x) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    exact step_support 1 (by omega) (ih (by omega))

private theorem backward_support {n m : ℕ} {x : Seq} (hn : n < m) (hx : supported m x) :
    supported m (backward n x) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    exact ih (by omega) (step_support (-1) (by omega) hx)

private theorem forward_squareSum {n m : ℕ} {x : Seq} (hn : n < m) (hx : supported m x) :
    squareSum (forward n x) = squareSum x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (step_squareSum 1 (by omega) (forward_support (by omega) hx)).trans (ih (by omega))

private theorem backward_squareSum {n m : ℕ} {x : Seq} (hn : n < m) (hx : supported m x) :
    squareSum (backward n x) = squareSum x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    exact (ih (by omega) (step_support (-1) (by omega) hx)).trans
      (step_squareSum (-1) (by omega) hx)

private theorem continuous_forward (n : ℕ) : Continuous (forward n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact (continuous_step n 1).comp ih

private theorem continuous_backward (n : ℕ) : Continuous (backward n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact ih.comp (continuous_step n (-1))

private theorem forward_pole (n : ℕ) : forward n (unitSeq 0) = unitSeq n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [forward, comp_apply, ih, step_pole]

private theorem backward_stable {m n : ℕ} {x : Seq} (hn : n ≤ m) (hx : supported n x) :
    backward m x = backward n x := by
  induction m, hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    simp only [backward, comp_apply, step_fix_support (-1) (supported_mono hm hx), ih]

private def Settled (x : Seq) (n : ℕ) : Prop :=
  supported (n + 1) (forward n x) ∧ step n 1 (forward n x) = forward n x

private theorem forward_stable {m n : ℕ} {x : Seq} (hn : n ≤ m) (hx : Settled x n) :
    forward m x = forward n x := by
  induction m, hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    simp only [forward, comp_apply, ih]
    rcases hm.eq_or_lt with rfl | h
    · exact hx.2
    · exact step_fix_support 1 (supported_mono h hx.1)

private theorem settled_of_sign {x : Seq} {n : ℕ} (hx : supported (n + 1) x)
    (h : forward n x n < 0 ∨ 1 < ((n : ℝ) + 2) * (1 - (forward n x n) ^ 2)) :
    Settled x n := by
  have hy : supported (n + 1) (forward n x) := forward_support (by omega) hx
  refine ⟨hy, step_eq_self ?_⟩
  change pairMove n 1 (forward n x n, forward n x (n + 1)) =
    (forward n x n, forward n x (n + 1))
  rw [hy (n + 1) le_rfl]
  rcases h with h | h
  · exact pairMove_nonpos _ _ _ h.le
  · apply pairMove_fix
    simpa [pairSq] using h.le

/-- Once all unprocessed coordinates are zero, the squared coordinate at the
moving pole can only decrease. -/
private theorem moving_sq_le {n m : ℕ} {x : Seq} (hn : n ≤ m) (hx : supported (n + 1) x) :
    (forward m x m) ^ 2 ≤ (forward n x n) ^ 2 := by
  induction m, hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hy : supported (m + 1) (forward m x) :=
      forward_support (by omega) (supported_mono (by omega) hx)
    have h := pairMove_sq m 1 (coords m (forward m x))
    rw [← coords_step] at h
    change (step m 1 (forward m x) m) ^ 2 + (step m 1 (forward m x) (m + 1)) ^ 2 =
      (forward m x m) ^ 2 + (forward m x (m + 1)) ^ 2 at h
    rw [hy (m + 1) le_rfl] at h
    change (step m 1 (forward m x) (m + 1)) ^ 2 ≤ _
    nlinarith [sq_nonneg (step m 1 (forward m x) m)]

private theorem exists_settling {n : ℕ} {x : Seq} (hx : supported (n + 1) x)
    (hs : squareSum x = 1) (h0 : x 0 ≠ 1) :
    ∃ m ≥ n, forward m x m < 0 ∨ 1 < ((m : ℝ) + 2) * (1 - (forward m x m) ^ 2) := by
  by_cases h : forward n x n < 0
  · exact ⟨n, le_rfl, Or.inl h⟩
  have hys := (forward_squareSum (Nat.lt_succ_self n) hx).trans hs
  have hy : supported (n + 1) (forward n x) := forward_support (by omega) hx
  have ha : (forward n x n) ^ 2 < 1 := by
    apply lt_of_le_of_ne (coord_sq_le_one hy hys n)
    intro he
    have hu : forward n x n = 1 := by nlinarith [le_of_not_gt h]
    have hp := eq_unitSeq hy hys hu
    have heq : x = unitSeq 0 := by
      rw [← backward_forward n x, hp, ← forward_pole n, backward_forward]
    exact h0 (by simp [heq, unitSeq])
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - (forward n x n) ^ 2))
  let m := max n k
  have hm : n ≤ m := le_max_left _ _
  refine ⟨m, hm, Or.inr ?_⟩
  have hk' : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right n k
  have hmono := moving_sq_le hm hx
  calc
    1 < (k : ℝ) * (1 - (forward n x n) ^ 2) := by
      exact (div_lt_iff₀ (by linarith)).mp hk
    _ ≤ ((m : ℝ) + 2) * (1 - (forward m x m) ^ 2) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)

private abbrev sphereStages := sequenceStages fun x => squareSum x = 1

private def puncturedPred (x : Seq) : Prop := squareSum x = 1 ∧ x 0 ≠ 1

private abbrev puncturedStages := sequenceStages puncturedPred

private abbrev Punctured := DirectUnion puncturedStages

private theorem union_support {p : Seq → Prop} (x : DirectUnion (sequenceStages p)) :
    ∃ n, supported n x.1 := by
  obtain ⟨n, hn⟩ := x.2
  exact ⟨n, hn.1⟩

private theorem union_pred {p : Seq → Prop} (x : DirectUnion (sequenceStages p)) : p x.1 := by
  obtain ⟨_, hn⟩ := x.2
  exact hn.2

private theorem back_into_puncture {n : ℕ} {x : Seq} (hx : supported n x)
    (hs : squareSum x = 1) : backward n x ∈ puncturedStages (n + 1) := by
  have hx' := supported_mono (Nat.le_succ n) hx
  have hy := backward_support (Nat.lt_succ_self n) hx'
  have hnorm := (backward_squareSum (Nat.lt_succ_self n) hx').trans hs
  refine ⟨hy, hnorm, fun he => ?_⟩
  have hu := eq_unitSeq hy hnorm he
  have heq : x = unitSeq n := by
    rw [← forward_backward n x, hu, forward_pole]
  have hz := hx n le_rfl
  rw [heq] at hz
  simp [unitSeq] at hz

/-- The inverse finite compositions stabilize as soon as the stage contains the input. -/
private def toPunctured (x : SphereInf) : Punctured :=
  let n := (union_support x).choose
  ⟨backward n x.1, ⟨n + 1, back_into_puncture (union_support x).choose_spec
    (union_pred x)⟩⟩

private theorem toPunctured_apply {x : SphereInf} {n : ℕ} (hx : supported n x.1) :
    (toPunctured x).1 = backward n x.1 := by
  let m := (union_support x).choose
  change backward m x.1 = backward n x.1
  exact (backward_stable (le_max_left m n) (union_support x).choose_spec).symm.trans
    (backward_stable (le_max_right m n) hx)

private theorem settles (x : Punctured) : ∃ n, Settled x.1 n := by
  obtain ⟨n, hn⟩ := union_support x
  have hp := union_pred x
  obtain ⟨m, hm, h⟩ := exists_settling (supported_mono (Nat.le_succ n) hn) hp.1 hp.2
  exact ⟨m, settled_of_sign (supported_mono (by omega) hn) h⟩

private theorem forward_punctured_squareSum (x : Punctured) (n : ℕ) :
    squareSum (forward n x.1) = 1 := by
  obtain ⟨m, hm⟩ := union_support x
  let k := max (n + 1) m
  have hk : n < k := lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _)
  exact (forward_squareSum hk (supported_mono (le_max_right _ _) hm)).trans (union_pred x).1

private def fromPunctured (x : Punctured) : SphereInf :=
  let n := (settles x).choose
  let h := (settles x).choose_spec
  ⟨forward n x.1, ⟨n + 1, h.1, forward_punctured_squareSum x n⟩⟩

private theorem fromPunctured_apply {x : Punctured} {n : ℕ} (hx : Settled x.1 n) :
    (fromPunctured x).1 = forward n x.1 := by
  let m := (settles x).choose
  change forward m x.1 = forward n x.1
  exact (forward_stable (le_max_left m n) (settles x).choose_spec).symm.trans
    (forward_stable (le_max_right m n) hx)

private theorem continuous_toPunctured : Continuous toPunctured := by
  apply continuous_union
  intro n
  let f := toPunctured ∘ stageInclusion sphereStages n
  have hf (x : sphereStages n) : (f x).1 = backward n x.1 := toPunctured_apply x.2.1
  apply continuous_into_stage f (n + 1)
  · simp_rw [hf]
    exact (continuous_backward n).comp continuous_subtype_val
  · intro x
    rw [hf]
    exact back_into_puncture x.2.1 x.2.2

private theorem locally_settled {n : ℕ} (x : puncturedStages n) :
    ∃ m, ∀ᶠ y in 𝓝 x, Settled y.1 m := by
  obtain ⟨m, hm, hx⟩ := exists_settling (supported_mono (Nat.le_succ n) x.2.1) x.2.2.1 x.2.2.2
  let U : Set (puncturedStages n) :=
    {y | forward m y.1 m < 0 ∨ 1 < ((m : ℝ) + 2) * (1 - (forward m y.1 m) ^ 2)}
  have hcoord : Continuous (fun y : puncturedStages n => forward m y.1 m) :=
    (continuous_apply m).comp ((continuous_forward m).comp continuous_subtype_val)
  have hopen : IsOpen U := by
    have hb : Continuous (fun y : puncturedStages n => ((m : ℝ) + 2) *
        (1 - (forward m y.1 m) ^ 2)) := by fun_prop
    exact (isOpen_lt hcoord continuous_const).union (isOpen_lt continuous_const hb)
  refine ⟨m, Filter.eventually_of_mem (hopen.mem_nhds hx) ?_⟩
  intro y hy
  exact settled_of_sign (supported_mono (by omega) y.2.1) hy

private theorem continuous_fromPunctured : Continuous fromPunctured := by
  apply continuous_union
  intro n
  let f := fromPunctured ∘ stageInclusion puncturedStages n
  apply continuous_iff_continuousAt.2
  intro x
  obtain ⟨m, hm⟩ := locally_settled x
  obtain ⟨U, hU, hopen, hx⟩ := mem_nhds_iff.mp hm
  have hsettled (y : U) : Settled y.1.1 m := hU y.2
  have hcont : Continuous (fun y : U => f y.1) := by
    have hf (y : U) : (f y.1).1 = forward m y.1.1 := fromPunctured_apply (hsettled y)
    apply continuous_into_stage (fun y : U => f y.1) (m + 1)
    · simp_rw [hf]
      exact (continuous_forward m).comp (continuous_subtype_val.comp continuous_subtype_val)
    · intro y
      change (f y.1).1 ∈ sphereStages (m + 1)
      rw [hf]
      exact ⟨(hsettled y).1, forward_punctured_squareSum (stageInclusion puncturedStages n y.1) m⟩
  exact (continuousOn_iff_continuous_domRestrict.2 hcont).continuousAt (hopen.mem_nhds hx)

/-- Moving the pole through successive coordinate planes gives a homeomorphism onto the
sphere with the first pole removed. -/
private def spherePunctured : SphereInf ≃ₜ Punctured where
  toFun := toPunctured
  invFun := fromPunctured
  left_inv x := by
    obtain ⟨n, hn⟩ := union_support x
    have hs : Settled (toPunctured x).1 n := by
      unfold Settled
      rw [toPunctured_apply hn, forward_backward]
      exact ⟨supported_mono (Nat.le_succ n) hn, step_fix_support 1 hn⟩
    apply Subtype.ext
    rw [fromPunctured_apply hs, toPunctured_apply hn, forward_backward]
  right_inv x := by
    obtain ⟨n, hn⟩ := settles x
    have hs : supported (n + 1) (fromPunctured x).1 := by
      rw [fromPunctured_apply hn]
      exact hn.1
    apply Subtype.ext
    rw [toPunctured_apply hs, fromPunctured_apply hn,
      ← forward_stable (Nat.le_succ n) hn, backward_forward]
  continuous_toFun := continuous_toPunctured
  continuous_invFun := continuous_fromPunctured

/-! ### Stereographic projection from the omitted pole -/

private abbrev realStages := sequenceStages fun _ => True

private abbrev RealInf := DirectUnion realStages

private def tailSeq (x : Seq) : Seq := fun i => x (i + 1)

private def scaleSeq (c : ℝ) (x : Seq) : Seq := fun i => c * x i

private theorem tail_support {n : ℕ} {x : Seq} (hx : supported (n + 1) x) :
    supported n (tailSeq x) := fun i hi => hx (i + 1) (by omega)

private theorem scale_support (c : ℝ) {n : ℕ} {x : Seq} (hx : supported n x) :
    supported n (scaleSeq c x) := by
  intro i hi
  simp [scaleSeq, hx i hi]

private theorem squareSum_split {n : ℕ} {x : Seq} (hx : supported (n + 1) x) :
    squareSum x = x 0 ^ 2 + squareSum (tailSeq x) := by
  rw [squareSum_range hx, squareSum_range (tail_support hx), Finset.sum_range_succ']
  simp [tailSeq, add_comm]

private theorem squareSum_scale (c : ℝ) {n : ℕ} {x : Seq} (hx : supported n x) :
    squareSum (scaleSeq c x) = c ^ 2 * squareSum x := by
  rw [squareSum_range (scale_support c hx), squareSum_range hx, Finset.mul_sum]
  simp only [scaleSeq, mul_pow]

private def stereo (x : Seq) : Seq := scaleSeq (1 - x 0)⁻¹ (tailSeq x)

private def unstereo (x : Seq) : Seq
  | 0 => (squareSum x - 1) / (squareSum x + 1)
  | i + 1 => scaleSeq (2 / (squareSum x + 1)) x i

private theorem stereo_support {n : ℕ} {x : Seq} (hx : supported n x) :
    supported n (stereo x) :=
  scale_support _ (tail_support (supported_mono (Nat.le_succ n) hx))

private theorem unstereo_support {n : ℕ} {x : Seq} (hx : supported n x) :
    supported (n + 1) (unstereo x) := by
  intro i hi
  cases i with
  | zero => omega
  | succ i => exact scale_support _ hx i (by omega)

private theorem stereo_squareSum {n : ℕ} {x : Seq} (hx : supported n x)
    (hs : squareSum x = 1) (hp : x 0 ≠ 1) :
    squareSum (stereo x) = (1 + x 0) / (1 - x 0) := by
  have hd : 1 - x 0 ≠ 0 := sub_ne_zero.mpr hp.symm
  have hx' := supported_mono (Nat.le_succ n) hx
  have ht : squareSum (tailSeq x) = 1 - x 0 ^ 2 := by
    linarith [squareSum_split hx']
  rw [stereo, squareSum_scale _ (tail_support hx'), ht]
  field_simp [hd]
  ring

private theorem unstereo_mem {n : ℕ} {x : Seq} (hx : supported n x) :
    unstereo x ∈ puncturedStages (n + 1) := by
  have hd : squareSum x + 1 ≠ 0 := by linarith [squareSum_nonneg hx]
  have hu := unstereo_support hx
  refine ⟨hu, ?_, ?_⟩
  · have ht : tailSeq (unstereo x) = scaleSeq (2 / (squareSum x + 1)) x := rfl
    rw [squareSum_split hu, ht, squareSum_scale _ hx]
    change ((squareSum x - 1) / (squareSum x + 1)) ^ 2 +
      (2 / (squareSum x + 1)) ^ 2 * squareSum x = 1
    field_simp [hd]
    ring
  · intro h
    change (squareSum x - 1) / (squareSum x + 1) = 1 at h
    have := (div_eq_iff hd).mp h
    linarith

private theorem stereo_unstereo {n : ℕ} {x : Seq} (hx : supported n x) :
    stereo (unstereo x) = x := by
  have hd : squareSum x + 1 ≠ 0 := by linarith [squareSum_nonneg hx]
  have h : 1 - (squareSum x - 1) / (squareSum x + 1) = 2 / (squareSum x + 1) := by
    field_simp [hd]
    ring
  funext i
  change (1 - (squareSum x - 1) / (squareSum x + 1))⁻¹ *
    (2 / (squareSum x + 1) * x i) = x i
  rw [h]
  field_simp [hd]

private theorem unstereo_stereo {n : ℕ} {x : Seq} (hx : supported n x)
    (hs : squareSum x = 1) (hp : x 0 ≠ 1) : unstereo (stereo x) = x := by
  have hd : 1 - x 0 ≠ 0 := sub_ne_zero.mpr hp.symm
  have h := stereo_squareSum hx hs hp
  have hd' : (1 + x 0) / (1 - x 0) + 1 = 2 / (1 - x 0) := by
    field_simp [hd]
    ring
  funext i
  cases i with
  | zero =>
    simp only [unstereo, h, hd']
    field_simp [hd]
    ring
  | succ i =>
    simp only [unstereo, scaleSeq, h, hd']
    change 2 / (2 / (1 - x 0)) * ((1 - x 0)⁻¹ * x (i + 1)) = x (i + 1)
    field_simp [hd]

private theorem continuous_stereo (n : ℕ) :
    Continuous (fun x : puncturedStages n => stereo x.1) := by
  apply continuous_pi
  intro i
  have h0 : Continuous (fun x : puncturedStages n => x.1 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  have hi : Continuous (fun x : puncturedStages n => x.1 (i + 1)) :=
    (continuous_apply (i + 1)).comp continuous_subtype_val
  exact ((continuous_const.sub h0).inv₀ (fun x => sub_ne_zero.mpr x.2.2.2.symm)).mul hi

private theorem continuous_unstereo (n : ℕ) :
    Continuous (fun x : realStages n => unstereo x.1) := by
  have hnorm := continuous_squareSum (p := fun _ => True) n
  have hd (x : realStages n) : squareSum x.1 + 1 ≠ 0 := by
    linarith [squareSum_nonneg x.2.1]
  apply continuous_pi
  intro i
  cases i with
  | zero => exact (hnorm.sub continuous_const).div (hnorm.add continuous_const) hd
  | succ i =>
    have hi : Continuous (fun x : realStages n => x.1 i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact (continuous_const.div (hnorm.add continuous_const) hd).mul hi

private def project (x : Punctured) : RealInf :=
  ⟨stereo x.1, by
    obtain ⟨n, hn⟩ := union_support x
    exact ⟨n, stereo_support hn, trivial⟩⟩

private def unproject (x : RealInf) : Punctured :=
  ⟨unstereo x.1, by
    obtain ⟨n, hn⟩ := union_support x
    exact ⟨n + 1, unstereo_mem hn⟩⟩

private def puncturedReal : Punctured ≃ₜ RealInf where
  toFun := project
  invFun := unproject
  left_inv x := by
    obtain ⟨n, hn⟩ := union_support x
    exact Subtype.ext (unstereo_stereo hn (union_pred x).1 (union_pred x).2)
  right_inv x := by
    obtain ⟨n, hn⟩ := union_support x
    exact Subtype.ext (stereo_unstereo hn)
  continuous_toFun := by
    apply continuous_union
    intro n
    exact continuous_into_stage _ n (continuous_stereo n) (fun x => ⟨stereo_support x.2.1, trivial⟩)
  continuous_invFun := by
    apply continuous_union
    intro n
    exact continuous_into_stage _ (n + 1) (continuous_unstereo n) (fun x => unstereo_mem x.2.1)

private def sphereReal : SphereInf ≃ₜ RealInf := spherePunctured.trans puncturedReal

/-! ### The product with the final topology of the paired stages

A neighborhood in a fixed input stage maps into a common output stage for both
coordinates. This allows continuity of the product maps to be checked in that
output stage.
-/

private abbrev SeqUnion (p : Seq → Prop) := DirectUnion (sequenceStages p)

private abbrev pairStages (p : Seq → Prop) (n : ℕ) :=
  sequenceStages p n ×ˢ sequenceStages p n

private abbrev SeqPair (p : Seq → Prop) := DirectUnion (pairStages p)

private abbrev sphereProperty (x : Seq) : Prop := squareSum x = 1

private abbrev SpherePair := SeqPair sphereProperty

private abbrev RealPair := SeqPair fun _ => True

private def pairFst {p : Seq → Prop} (x : SeqPair p) : SeqUnion p :=
  ⟨x.1.1, x.2.imp fun _ h => h.1⟩

private def pairSnd {p : Seq → Prop} (x : SeqPair p) : SeqUnion p :=
  ⟨x.1.2, x.2.imp fun _ h => h.2⟩

private def mkPair {p : Seq → Prop} (x y : SeqUnion p) : SeqPair p :=
  ⟨(x.1, y.1), by
    obtain ⟨m, hm⟩ := union_support x
    obtain ⟨n, hn⟩ := union_support y
    exact ⟨max m n, ⟨supported_mono (le_max_left _ _) hm, union_pred x⟩,
      ⟨supported_mono (le_max_right _ _) hn, union_pred y⟩⟩⟩

private def pairMap {p q : Seq → Prop} (f : SeqUnion p → SeqUnion q)
    (x : SeqPair p) : SeqPair q := mkPair (f (pairFst x)) (f (pairSnd x))

private theorem continuous_union_val {X : Type*} [TopologicalSpace X] (s : ℕ → Set X) :
    Continuous (fun x : DirectUnion s => x.1) := by
  apply continuous_union
  intro n
  exact continuous_subtype_val

private theorem continuous_into_local_stage {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    {s : ℕ → Set X} (f : A → DirectUnion s) (hf : Continuous (fun x => (f x).1))
    (h : ∀ x, ∃ n, ∀ᶠ y in 𝓝 x, (f y).1 ∈ s n) : Continuous f := by
  apply continuous_iff_continuousAt.2
  intro x
  obtain ⟨n, hn⟩ := h x
  obtain ⟨U, hU, hopen, hx⟩ := mem_nhds_iff.mp hn
  have hc : Continuous (fun y : U => f y.1) :=
    continuous_into_stage _ n (hf.comp continuous_subtype_val) (fun y => hU y.2)
  exact (continuousOn_iff_continuous_domRestrict.2 hc).continuousAt (hopen.mem_nhds hx)

private def LocallySupported {p q : Seq → Prop} (f : SeqUnion p → SeqUnion q) : Prop :=
  ∀ n (x : sequenceStages p n), ∃ m, ∀ᶠ y in 𝓝 x,
    supported m (f (stageInclusion (sequenceStages p) n y)).1

private theorem continuous_pairMap {p q : Seq → Prop} {f : SeqUnion p → SeqUnion q}
    (hf : Continuous f) (hb : LocallySupported f) : Continuous (pairMap f) := by
  apply continuous_union
  intro n
  let l : pairStages p n → sequenceStages p n := fun x => ⟨x.1.1, x.2.1⟩
  let r : pairStages p n → sequenceStages p n := fun x => ⟨x.1.2, x.2.2⟩
  have hl : Continuous l := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hr : Continuous r := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  let fₙ := f ∘ stageInclusion (sequenceStages p) n
  have hfn : Continuous fₙ := hf.comp (continuous_stage _ _)
  have hv := (continuous_union_val (sequenceStages q)).comp hfn
  apply continuous_into_local_stage
  · exact (hv.comp hl).prodMk (hv.comp hr)
  · intro x
    obtain ⟨m, hm⟩ := hb n (l x)
    obtain ⟨k, hk⟩ := hb n (r x)
    refine ⟨max m k, ?_⟩
    have hm' : ∀ᶠ y in 𝓝 x, supported m (fₙ (l y)).1 :=
      hl.continuousAt.eventually hm
    have hk' : ∀ᶠ y in 𝓝 x, supported k (fₙ (r y)).1 :=
      hr.continuousAt.eventually hk
    filter_upwards [hm', hk'] with y h1 h2
    exact ⟨⟨supported_mono (le_max_left _ _) h1, union_pred (fₙ (l y))⟩,
      ⟨supported_mono (le_max_right _ _) h2, union_pred (fₙ (r y))⟩⟩

private theorem sphereReal_bound : LocallySupported sphereReal := by
  intro n x
  refine ⟨n + 1, Filter.Eventually.of_forall fun y => ?_⟩
  change supported (n + 1) (stereo (toPunctured (stageInclusion sphereStages n y)).1)
  apply stereo_support
  rw [toPunctured_apply y.2.1]
  exact (back_into_puncture y.2.1 y.2.2).1

private theorem sphereReal_symm_bound : LocallySupported sphereReal.symm := by
  intro n x
  let u : realStages n → puncturedStages (n + 1) := fun y => ⟨unstereo y.1, unstereo_mem y.2.1⟩
  have hu : Continuous u := (continuous_unstereo n).subtype_mk _
  obtain ⟨m, hm⟩ := locally_settled (u x)
  have hv : ∀ᶠ y in 𝓝 x, Settled (u y).1 m := hu.continuousAt.eventually hm
  refine ⟨m + 1, ?_⟩
  filter_upwards [hv] with y hy
  change supported (m + 1) (fromPunctured (unproject (stageInclusion realStages n y))).1
  rw [fromPunctured_apply (x := unproject (stageInclusion realStages n y)) hy]
  exact hy.1

private def spherePairRealPair : SpherePair ≃ₜ RealPair where
  toFun := pairMap sphereReal
  invFun := pairMap sphereReal.symm
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val (sphereReal.symm_apply_apply (pairFst x)))
      (congrArg Subtype.val (sphereReal.symm_apply_apply (pairSnd x)))
  right_inv x := by
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val (sphereReal.apply_symm_apply (pairFst x)))
      (congrArg Subtype.val (sphereReal.apply_symm_apply (pairSnd x)))
  continuous_toFun := continuous_pairMap sphereReal.continuous sphereReal_bound
  continuous_invFun := continuous_pairMap sphereReal.symm.continuous sphereReal_symm_bound

private def splitSeq (x : Seq) : Seq × Seq :=
  (fun i => x (2 * i), fun i => x (2 * i + 1))

private def interleave (x : Seq × Seq) : Seq :=
  fun i => if i % 2 = 0 then x.1 (i / 2) else x.2 (i / 2)

private theorem interleave_split (x : Seq) : interleave (splitSeq x) = x := by
  funext i
  by_cases hi : i % 2 = 0
  · simp only [interleave, if_pos hi, splitSeq]
    congr 1
    omega
  · simp only [interleave, if_neg hi, splitSeq]
    congr 1
    omega

private theorem split_interleave (x : Seq × Seq) : splitSeq (interleave x) = x := by
  apply Prod.ext <;> funext i
  · simp [splitSeq, interleave]
  · simp [splitSeq, interleave, show (2 * i + 1) / 2 = i by omega]

private theorem split_mem {n : ℕ} {x : Seq} (hx : supported n x) :
    splitSeq x ∈ pairStages (fun _ => True) n :=
  ⟨⟨fun i hi => hx (2 * i) (by omega), trivial⟩,
    ⟨fun i hi => hx (2 * i + 1) (by omega), trivial⟩⟩

private theorem interleave_mem {n : ℕ} {x : Seq × Seq}
    (hx : x ∈ pairStages (fun _ => True) n) : interleave x ∈ realStages (2 * n) := by
  refine ⟨fun i hi => ?_, trivial⟩
  have h : n ≤ i / 2 := by omega
  unfold interleave
  split_ifs
  · exact hx.1.1 _ h
  · exact hx.2.1 _ h

private theorem continuous_split : Continuous splitSeq := by
  exact (continuous_pi fun i => continuous_apply (2 * i)).prodMk
    (continuous_pi fun i => continuous_apply (2 * i + 1))

private theorem continuous_interleave : Continuous interleave := by
  apply continuous_pi
  intro i
  by_cases hi : i % 2 = 0
  · simp only [interleave, if_pos hi]
    exact (continuous_apply (i / 2)).comp
      (continuous_fst : Continuous (Prod.fst : Seq × Seq → Seq))
  · simp only [interleave, if_neg hi]
    exact (continuous_apply (i / 2)).comp
      (continuous_snd : Continuous (Prod.snd : Seq × Seq → Seq))

private def realSplit : RealInf ≃ₜ RealPair where
  toFun x := ⟨splitSeq x.1, x.2.imp fun _ hn => split_mem hn.1⟩
  invFun x := ⟨interleave x.1, by
    obtain ⟨n, hn⟩ := x.2
    exact ⟨2 * n, interleave_mem hn⟩⟩
  left_inv x := Subtype.ext (interleave_split x.1)
  right_inv x := Subtype.ext (split_interleave x.1)
  continuous_toFun := by
    apply continuous_union
    intro n
    exact continuous_into_stage _ n (continuous_split.comp continuous_subtype_val)
      (fun x => split_mem x.2.1)
  continuous_invFun := by
    apply continuous_union
    intro n
    exact continuous_into_stage _ (2 * n) (continuous_interleave.comp continuous_subtype_val)
      (fun x => interleave_mem x.2)

private def sphereProduct : SphereInf ≃ₜ SpherePair :=
  sphereReal.trans (realSplit.trans spherePairRealPair.symm)

/-! ### Independent antipodal actions -/

private theorem zmodTwo_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmodTwo_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmodTwo_cases a with rfl | rfl <;> decide

private def sign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

private theorem sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  rcases zmodTwo_cases a with rfl | rfl
  · simp [sign]
  rcases zmodTwo_cases b with rfl | rfl
  · simp [sign]
  · simp [sign, zmodTwo_add_self]

private theorem sign_sq (a : ZMod 2) : sign a ^ 2 = 1 := by
  by_cases ha : a = 0 <;> norm_num [sign, ha]

private theorem sign_stage (a : ZMod 2) {n : ℕ} {x : Seq} (hx : x ∈ sphereStages n) :
    scaleSeq (sign a) x ∈ sphereStages n := by
  refine ⟨scale_support _ hx.1, ?_⟩
  change squareSum (scaleSeq (sign a) x) = 1
  rw [squareSum_scale _ hx.1, sign_sq, one_mul]
  exact hx.2

private def pairSign (a b : ZMod 2) (x : SpherePair) : SpherePair :=
  ⟨(scaleSeq (sign a) x.1.1, scaleSeq (sign b) x.1.2),
    x.2.imp fun _ hx => ⟨sign_stage a hx.1, sign_stage b hx.2⟩⟩

private theorem pairSign_zero (x : SpherePair) : pairSign 0 0 x = x := by
  apply Subtype.ext
  apply Prod.ext <;> funext i <;> simp [pairSign, scaleSeq, sign]

private theorem pairSign_add (a b c d : ZMod 2) (x : SpherePair) :
    pairSign (a + c) (b + d) x = pairSign a b (pairSign c d x) := by
  apply Subtype.ext
  apply Prod.ext <;> funext i <;> simp [pairSign, scaleSeq, sign_add, mul_assoc]

private theorem pairSign_involution (a b : ZMod 2) (x : SpherePair) :
    pairSign a b (pairSign a b x) = x := by
  rw [← pairSign_add, zmodTwo_add_self, zmodTwo_add_self, pairSign_zero]

private theorem continuous_pairSign (a b : ZMod 2) : Continuous (pairSign a b) := by
  have hc (c : ℝ) : Continuous (scaleSeq c) := by
    exact continuous_pi fun i => continuous_const.mul (continuous_apply i)
  apply continuous_union
  intro n
  apply continuous_into_stage _ n
  · exact (((hc _).comp continuous_fst).comp continuous_subtype_val).prodMk
      (((hc _).comp continuous_snd).comp continuous_subtype_val)
  · intro x
    exact ⟨sign_stage a x.2.1, sign_stage b x.2.2⟩

private def signHomeo (a b : ZMod 2) : SpherePair ≃ₜ SpherePair where
  toFun := pairSign a b
  invFun := pairSign a b
  left_inv := pairSign_involution a b
  right_inv := pairSign_involution a b
  continuous_toFun := continuous_pairSign a b
  continuous_invFun := continuous_pairSign a b

private theorem sign_eq_of_fixed (a : ZMod 2) {x : Seq} (hs : squareSum x = 1)
    (h : scaleSeq (sign a) x = x) : a = 0 := by
  by_contra ha
  have hz : x = 0 := by
    funext i
    have hi : -x i = x i := by simpa [scaleSeq, sign, ha] using congrFun h i
    change x i = 0
    linarith
  simp [hz, squareSum] at hs

private theorem pairSign_free (a b : ZMod 2) (x : SpherePair) (h : pairSign a b x = x) :
    a = 0 ∧ b = 0 :=
  ⟨sign_eq_of_fixed a (union_pred (pairFst x)) (congrArg (fun z : SpherePair => z.1.1) h),
    sign_eq_of_fixed b (union_pred (pairSnd x)) (congrArg (fun z : SpherePair => z.1.2) h)⟩

private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

private def moveSphere (g : Klein) : SphereInf ≃ₜ SphereInf :=
  (sphereProduct.trans (signHomeo g.toAdd.1 g.toAdd.2)).trans sphereProduct.symm

private theorem moveSphere_eval (g : Klein) (x : SphereInf) :
    sphereProduct (moveSphere g x) = pairSign g.toAdd.1 g.toAdd.2 (sphereProduct x) :=
  sphereProduct.apply_symm_apply _

private def kleinAction : Klein →* (SphereInf ≃ₜ SphereInf) where
  toFun := moveSphere
  map_one' := by
    apply Homeomorph.ext
    intro x
    apply sphereProduct.injective
    rw [moveSphere_eval]
    exact pairSign_zero _
  map_mul' g h := by
    apply Homeomorph.ext
    intro x
    apply sphereProduct.injective
    rw [Homeomorph.mul_apply, moveSphere_eval, moveSphere_eval, moveSphere_eval]
    exact pairSign_add g.toAdd.1 g.toAdd.2 h.toAdd.1 h.toAdd.2 (sphereProduct x)

private theorem kleinAction_free (g : Klein) (x : SphereInf) (h : kleinAction g x = x) :
    g = 1 := by
  have hx : sphereProduct (moveSphere g x) = sphereProduct x := congrArg sphereProduct h
  rw [moveSphere_eval] at hx
  obtain ⟨ha, hb⟩ := pairSign_free _ _ _ hx
  exact Prod.ext ha hb

end
end InfiniteSphere
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_208110.main :=
  ⟨OMA.InfiniteSphere.kleinAction, OMA.InfiniteSphere.kleinAction_free⟩
