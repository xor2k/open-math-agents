import OMAStatements.S_mo_252512

open BinaryMartingaleStability
open scoped BigOperators

private lemma twoPointCost_eq {a b : ℝ} (ab : a ≤ b) (plan : Bool → Bool → ℝ) :
    twoPointCost a b plan = (b - a) * (plan true false + plan false true) := by
  have forward : |b - a| = b - a := abs_of_nonneg (sub_nonneg.mpr ab)
  have backward : |a - b| = b - a := (abs_sub_comm a b).trans forward
  simp [twoPointCost, endpoint, forward, backward]
  ring

private lemma probability_bounds {a b x : ℝ} (ab : a < b) (ax : a ≤ x) (xb : x ≤ b) :
    0 ≤ probability a b x ∧ probability a b x ≤ 1 := by
  have h : 0 < b - a := sub_pos.mpr ab
  unfold probability
  exact ⟨div_nonneg (sub_nonneg.mpr ax) h.le, (div_le_one h).mpr (sub_le_sub_right xb a)⟩

private lemma monotonePlan_nonneg {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (u v : Bool) : 0 ≤ monotonePlan p q u v := by
  cases u <;> cases v
  · simpa [monotonePlan] using sub_nonneg.mpr (max_le hp.2 hq.2)
  · simp [monotonePlan]
  · simp [monotonePlan]
  · simpa [monotonePlan] using le_min hp.1 hq.1

private lemma monotonePlan_left (p q : ℝ) (u : Bool) :
    (∑ v, monotonePlan p q u v) = mass p u := by
  rcases le_total p q with hpq | hqp
  · cases u <;>
      simp [monotonePlan, mass, min_eq_left hpq, max_eq_right hpq,
        max_eq_right (sub_nonpos.mpr hpq), max_eq_left (sub_nonneg.mpr hpq)]
  · cases u <;>
      simp [monotonePlan, mass, min_eq_right hqp, max_eq_left hqp,
        max_eq_right (sub_nonpos.mpr hqp), max_eq_left (sub_nonneg.mpr hqp)]

private lemma monotonePlan_swap (p q : ℝ) (u v : Bool) :
    monotonePlan p q u v = monotonePlan q p v u := by
  cases u <;> cases v <;> simp [monotonePlan, min_comm, max_comm]

private lemma monotonePlan_right (p q : ℝ) (v : Bool) :
    (∑ u, monotonePlan p q u v) = mass q v := by
  simpa only [monotonePlan_swap p q] using monotonePlan_left q p v

private lemma monotonePlan_total (p q : ℝ) :
    (∑ u, ∑ v, monotonePlan p q u v) = 1 := by
  simp only [monotonePlan_left]
  simp [mass]

private lemma monotonePlan_cost {a b : ℝ} (ab : a ≤ b) (p q : ℝ) :
    twoPointCost a b (monotonePlan p q) = (b - a) * |p - q| := by
  rw [twoPointCost_eq ab]
  congr 1
  rcases le_total p q with hpq | hqp
  · have h := sub_nonpos.mpr hpq
    simp [monotonePlan, max_eq_right h, max_eq_left (sub_nonneg.mpr hpq), abs_of_nonpos h]
  · have h := sub_nonneg.mpr hqp
    simp [monotonePlan, max_eq_left h, max_eq_right (sub_nonpos.mpr hqp), abs_of_nonneg h]

private lemma probability_abs_diff {a b : ℝ} (ab : a < b) (x y : ℝ) :
    (b - a) * |probability a b x - probability a b y| = |x - y| := by
  have h : x - a - (y - a) = x - y := by ring
  simp only [probability, ← sub_div, h, abs_div, abs_of_pos (sub_pos.mpr ab)]
  field_simp [sub_ne_zero.mpr ab.ne']

private lemma monotonePlan_pair_cost {a b : ℝ} (ab : a < b) (x y : ℝ) :
    (∑ u, ∑ v, monotonePlan (probability a b x) (probability a b y) u v *
      (|x - y| + |endpoint a b u - endpoint a b v|)) = 2 * |x - y| := by
  let p := probability a b x
  let q := probability a b y
  have hcost : twoPointCost a b (monotonePlan p q) = |x - y| :=
    (monotonePlan_cost ab.le p q).trans (probability_abs_diff ab x y)
  calc
    _ = (∑ u, ∑ v, monotonePlan p q u v) * |x - y| + twoPointCost a b (monotonePlan p q) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, twoPointCost, p, q]
    _ = _ := by rw [monotonePlan_total, hcost, one_mul, two_mul]

private lemma inward_distance {ε : ℝ} (lo : 0 ≤ ε) (hi : ε ≤ 1 / 2) (old row : Bool) :
    |endpoint 0 1 old - inwardEndpoint ε row| = if old = row then ε else 1 - ε := by
  have h : 0 ≤ 1 - ε := by linarith
  cases old <;> cases row <;>
    simp [endpoint, inwardEndpoint, abs_of_nonneg lo, abs_of_nonneg h,
      abs_of_nonpos (sub_nonpos.mpr (show ε ≤ 1 by linarith))]

private lemma inward_terminal_cost {ε : ℝ} (lo : 0 ≤ ε) (hi : ε ≤ 1 / 2) :
    (∑ row, ∑ term, inwardMass ε row term * |endpoint 0 1 term - inwardEndpoint ε row|) =
      2 * ε * (1 - ε) := by
  simp only [inward_distance lo hi]
  simp [inwardMass, mass, inwardEndpoint]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_252512.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b x p ab
    simp [mass, endpoint, probability, eq_div_iff (sub_ne_zero.mpr ab.ne')]
    constructor <;> intro h <;> linarith only [h]
  · intro a b p q ab plan nonneg left right
    -- The difference of the right-endpoint masses is the signed off-diagonal mass.
    have hp : plan true true + plan true false = p := by
      simpa [mass] using left true
    have hq : plan true true + plan false true = q := by
      simpa [mass] using right true
    have hd : p - q = plan true false - plan false true := by linarith only [hp, hq]
    rw [twoPointCost_eq ab, hd]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ab)
    exact abs_le.mpr ⟨by linarith only [nonneg true false],
      by linarith only [nonneg false true]⟩
  · intro I J a b ab x y hx hy source hs i j u v
    exact mul_nonneg (hs i j)
      (monotonePlan_nonneg (probability_bounds ab (hx i).1 (hx i).2)
        (probability_bounds ab (hy j).1 (hy j).2) u v)
  · intro I J _ _ a b x y source
    constructor
    · intro i u
      simp only [liftPlan, ← Finset.mul_sum, monotonePlan_left, Finset.sum_mul]
    · intro j v
      simp only [liftPlan, ← Finset.mul_sum, monotonePlan_right, Finset.sum_mul]
  · intro I J _ _ a b ab x y source
    simp only [pairCost, sourceCost, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [liftPlan, mul_assoc, ← Finset.mul_sum, monotonePlan_pair_cost ab]
    ring
  · intro ε lo hi
    constructor
    · intro old row
      rw [inward_distance lo hi]
      split
      · exact le_rfl
      · linarith
    · intro old
      simp [inward_distance lo hi]
  · intro ε lo hi repair nonnegative columns
    -- The distance of a destination from the diagonal bounds every incoming cost.
    unfold repairCost
    calc
      2 * ε * (1 - ε) =
          ∑ row, ∑ term, inwardMass ε row term *
            |endpoint 0 1 term - inwardEndpoint ε row| := (inward_terminal_cost lo hi).symm
      _ = ∑ old, ∑ row, ∑ term, repair old row term *
            |endpoint 0 1 term - inwardEndpoint ε row| := by
        simp_rw [← columns, Finset.sum_mul]
        rw [Finset.sum_comm (f := fun old row => ∑ term, repair old row term *
          |endpoint 0 1 term - inwardEndpoint ε row|)]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ _ := by
        refine Finset.sum_le_sum fun old _ => Finset.sum_le_sum fun row _ =>
          Finset.sum_le_sum fun term _ => ?_
        apply mul_le_mul_of_nonneg_left _ (nonnegative old row term)
        rw [abs_sub_comm (endpoint 0 1 old) (endpoint 0 1 term), add_comm]
        exact abs_sub_le _ _ _
  · intro ε lo hi
    refine ⟨?_, ?_, ?_⟩
    · intro old row term
      unfold diagonalRepair
      split
      · unfold inwardMass
        apply mul_nonneg (by norm_num)
        cases row <;> cases term <;> simp [mass, inwardEndpoint] <;> linarith
      · exact le_rfl
    · intro row term
      cases term <;> simp [diagonalRepair]
    · intro old
      cases old <;> simp [diagonalRepair, inwardMass, mass, inwardEndpoint] <;> ring
  · intro ε lo hi
    rw [← inward_terminal_cost lo hi]
    simp [repairCost, diagonalRepair]
    ac_rfl
