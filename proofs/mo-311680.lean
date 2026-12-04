import OMAStatements.S_mo_311680
import Mathlib
open OMA.S_mo_311680
open MeasureTheory Set
open Filter Topology

namespace Counter

abbrev Digit (n : ℕ) := Fin (2 ^ (n + 3))
abbrev X := ∀ n : ℕ, Digit n

def hub {n : ℕ} (u : Digit n) : Prop := u.val < 2

noncomputable def scale (n : ℕ) : ℝ := (1 / 2) ^ n

lemma scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

lemma scale_step (n : ℕ) : scale (n + 1) = scale n / 2 := by
  simp [scale, pow_succ, div_eq_mul_inv]

lemma scale_anti {i j : ℕ} (h : i ≤ j) : scale j ≤ scale i := by
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma scale_small (r : ℝ) (hr : 0 < r) : ∃ n, 2 * scale n < r := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 : ℝ) / 2 < 1 by norm_num)).eventually
      (gt_mem_nhds (show (0 : ℝ) < r / 2 by positivity))
  obtain ⟨n, hn⟩ := h.exists
  change scale n < r / 2 at hn
  exact ⟨n, by linarith⟩

noncomputable def localDist (n : ℕ) (u v : Digit n) : ℝ := by
  classical
  exact if u = v then 0 else if (hub u ↔ hub v) then 2 * scale n else scale n

lemma local_self (n : ℕ) (u : Digit n) : localDist n u u = 0 := by
  simp [localDist]

lemma local_comm (n : ℕ) (u v : Digit n) : localDist n u v = localDist n v u := by
  classical
  by_cases h : u = v
  · subst v
    rfl
  · by_cases hh : hub u ↔ hub v
    · simp only [localDist, if_neg h, if_neg (Ne.symm h), if_pos hh, if_pos hh.symm]
    · have hh' : ¬ (hub v ↔ hub u) := fun h' => hh h'.symm
      simp only [localDist, if_neg h, if_neg (Ne.symm h), if_neg hh, if_neg hh']

lemma local_bounds (n : ℕ) (u v : Digit n) :
    0 ≤ localDist n u v ∧ localDist n u v ≤ 2 * scale n := by
  classical
  have hs := scale_pos n
  unfold localDist
  split_ifs <;> constructor <;> linarith

lemma local_lower (n : ℕ) {u v : Digit n} (h : u ≠ v) :
    scale n ≤ localDist n u v := by
  classical
  have hs := scale_pos n
  simp only [localDist, if_neg h]
  split_ifs <;> linarith

lemma local_triangle (n : ℕ) (u v w : Digit n) :
    localDist n u w ≤ localDist n u v + localDist n v w := by
  by_cases huv : u = v
  · subst v
    simp [local_self]
  by_cases hvw : v = w
  · subst w
    simp [local_self]
  linarith [(local_bounds n u w).2, local_lower n huv, local_lower n hvw]

noncomputable def d (x y : X) : ℝ := ⨆ n, localDist n (x n) (y n)

lemma local_le_d (x y : X) (n : ℕ) : localDist n (x n) (y n) ≤ d x y := by
  apply le_ciSup (f := fun i => localDist i (x i) (y i)) _ n
  exact ⟨2 * scale 0, by
    rintro _ ⟨i, rfl⟩
    linarith [(local_bounds i (x i) (y i)).2, scale_anti (Nat.zero_le i)]⟩

def pref (x : X) (n : ℕ) : Set X := {y | ∀ i < n, y i = x i}

lemma pref_dist {x y : X} {n : ℕ} (h : y ∈ pref x n) : d x y ≤ 2 * scale n := by
  apply ciSup_le
  intro i
  by_cases hi : i < n
  · rw [h i hi, local_self]
    linarith [scale_pos n]
  · linarith [(local_bounds i (x i) (y i)).2, scale_anti (Nat.le_of_not_gt hi)]

lemma pref_eq_of_dist {x y : X} {n : ℕ} (h : d x y < scale n) :
    y ∈ pref x (n + 1) := by
  intro i hi
  by_contra hne
  linarith [local_lower i (Ne.symm hne), local_le_d x y i,
    scale_anti (show i ≤ n by omega)]

lemma pref_open (x : X) (n : ℕ) : IsOpen (pref x n) := by
  have h : pref x n = (↑(Finset.range n) : Set ℕ).pi (fun i => {x i}) := by
    ext y
    simp [pref, Set.mem_pi]
  rw [h]
  exact isOpen_set_pi (Finset.finite_toSet _) (fun _ _ => isOpen_discrete _)

noncomputable instance : MetricSpace X := MetricSpace.ofDistTopology d
  (fun x => by simp [d, local_self])
  (fun x y => by simp only [d]; congr 1; funext n; exact local_comm n _ _)
  (fun x y z => by
    apply ciSup_le
    intro n
    exact (local_triangle n _ _ _).trans (add_le_add (local_le_d x y n) (local_le_d y z n)))
  (fun s => by
    constructor
    · intro hs x hx
      obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hs x hx
      let n := I.sup id
      refine ⟨scale n, scale_pos n, ?_⟩
      intro y hy
      apply hsub
      intro i hi
      have hin : i ≤ n := Finset.le_sup (f := id) hi
      rw [pref_eq_of_dist hy i (by omega)]
      exact (hu i hi).2
    · intro hs
      apply isOpen_pi_iff.mpr
      intro x hx
      obtain ⟨r, hr, hsub⟩ := hs x hx
      obtain ⟨n, hn⟩ := scale_small r hr
      refine ⟨Finset.range n, fun i => {x i}, fun i _ => ⟨isOpen_discrete _, rfl⟩, ?_⟩
      intro y hy
      apply hsub y
      apply lt_of_le_of_lt (pref_dist (x := x) (y := y) (n := n) ?_) hn
      intro i hi
      exact hy i (by simpa using hi))
  (fun x y h => by
    funext n
    exact (pref_eq_of_dist (n := n) (by rw [h]; exact scale_pos n) n (Nat.lt_succ_self n)).symm)

lemma dist_def (x y : X) : dist x y = d x y := rfl

def matchDigit {n : ℕ} (u v : Digit n) : Prop :=
  u = v ∨ ¬ (hub u ↔ hub v)

lemma local_match {n : ℕ} {u v : Digit n} {r : ℝ}
    (hr : scale n < r) (hr' : r ≤ 2 * scale n) :
    localDist n u v < r ↔ matchDigit u v := by
  classical
  by_cases h : u = v
  · simp [localDist, matchDigit, h, (scale_pos n).trans hr]
  · by_cases hh : hub u ↔ hub v
    · simp [localDist, matchDigit, h, hh, not_lt.mpr hr']
    · simp [localDist, matchDigit, h, hh, hr]

lemma ball_shape {x y : X} {n : ℕ} {r : ℝ}
    (hr : scale n < r) (hr' : r ≤ 2 * scale n) :
    y ∈ Metric.ball x r ↔ y ∈ pref x n ∧ matchDigit (x n) (y n) := by
  rw [Metric.mem_ball, dist_comm, dist_def]
  constructor
  · intro h
    refine ⟨?_, (local_match hr hr').mp ((local_le_d x y n).trans_lt h)⟩
    intro i hi
    apply pref_eq_of_dist (n := i) _ i (Nat.lt_succ_self i)
    have hscale := scale_anti (show i + 1 ≤ n by omega)
    rw [scale_step] at hscale
    linarith
  · rintro ⟨hp, hm⟩
    have hh : localDist n (x n) (y n) ≤ scale n := by
      classical
      rcases hm with he | he
      · rw [he, local_self]
        exact (scale_pos n).le
      · by_cases h : x n = y n <;> simp [localDist, h, he, (scale_pos n).le]
    apply lt_of_le_of_lt (ciSup_le (f := fun i => localDist i (x i) (y i)) ?_) hr
    intro i
    rcases lt_trichotomy i n with hi | rfl | hi
    · rw [hp i hi, local_self]
      exact (scale_pos n).le
    · exact hh
    · have hscale := scale_anti (show n + 1 ≤ i by omega)
      rw [scale_step] at hscale
      linarith [(local_bounds i (x i) (y i)).2]

noncomputable def rad (n : ℕ) : ℝ := 3 * scale n / 2

lemma rad_low (n : ℕ) : scale n < rad n := by
  unfold rad
  linarith [scale_pos n]

lemma rad_high (n : ℕ) : rad n ≤ 2 * scale n := by
  unfold rad
  linarith [scale_pos n]

def family : Set (Set X) := {B | B = univ ∨ ∃ x n, B = Metric.ball x (rad n)}

lemma size_ge (n : ℕ) : 4 ≤ 2 ^ (n + 3) := by
  rw [pow_add]
  have h : 0 < (2 : ℕ) ^ n := by positivity
  omega

def digit {n : ℕ} (k : ℕ) (hk : k < 4) : Digit n :=
  ⟨k, lt_of_lt_of_le hk (size_ge n)⟩

def zero (n : ℕ) : Digit n := digit 0 (by decide)
def one (n : ℕ) : Digit n := digit 1 (by decide)
def two (n : ℕ) : Digit n := digit 2 (by decide)
def three (n : ℕ) : Digit n := digit 3 (by decide)

lemma hub_zero (n : ℕ) : hub (zero n) := by change 0 < 2; decide
lemma hub_one (n : ℕ) : hub (one n) := by change 1 < 2; decide
lemma hub_two (n : ℕ) : ¬ hub (two n) := by change ¬ 2 < 2; decide
lemma hub_three (n : ℕ) : ¬ hub (three n) := by change ¬ 3 < 2; decide

lemma other_same {n : ℕ} (u : Digit n) : ∃ v, u ≠ v ∧ (hub u ↔ hub v) := by
  classical
  by_cases h : hub u
  · by_cases he : u = zero n
    · refine ⟨one n, ?_, by simp [h, hub_one]⟩
      intro hh
      have hh' := congrArg Fin.val (he.symm.trans hh)
      change (0 : ℕ) = 1 at hh'
      omega
    · exact ⟨zero n, he, by simp [h, hub_zero]⟩
  · by_cases he : u = two n
    · refine ⟨three n, ?_, by simp [h, hub_three]⟩
      intro hh
      have hh' := congrArg Fin.val (he.symm.trans hh)
      change (2 : ℕ) = 3 at hh'
      omega
    · exact ⟨two n, he, by simp [h, hub_two]⟩

lemma other_opposite {n : ℕ} (u : Digit n) : ∃ v, u ≠ v ∧ ¬ (hub u ↔ hub v) := by
  classical
  by_cases h : hub u
  · refine ⟨two n, ?_, by simp [h, hub_two]⟩
    intro he
    exact hub_two n (he ▸ h)
  · refine ⟨zero n, ?_, by simp [h, hub_zero]⟩
    intro he
    exact h (he.symm ▸ hub_zero n)

lemma pref_update (x : X) (n : ℕ) (u : Digit n) : Function.update x n u ∈ pref x n := by
  intro i hi
  exact Function.update_of_ne (by omega : i ≠ n) u x

lemma same_pref {x y z : X} {n : ℕ} (hx : x ∈ pref z n) (hy : y ∈ pref z n) :
    y ∈ pref x n := fun i hi => (hy i hi).trans (hx i hi).symm

lemma ball_univ_radius {x : X} {r : ℝ} (h : Metric.ball x r = univ) : 2 < r := by
  obtain ⟨u, hne, hh⟩ := other_same (x 0)
  have hy : Function.update x 0 u ∈ Metric.ball x r := by rw [h]; trivial
  rw [Metric.mem_ball, dist_comm, dist_def] at hy
  have hd := local_le_d x (Function.update x 0 u) 0
  simp [localDist, hne, hh, scale] at hd
  exact hd.trans_lt hy

lemma ball_radius {x y : X} {r : ℝ} {n : ℕ} (hr : 0 < r)
    (h : Metric.ball x r = Metric.ball y (rad n)) :
    scale n < r ∧ r ≤ 2 * scale n := by
  have hx : x ∈ Metric.ball y (rad n) := h ▸ Metric.mem_ball_self hr
  have hp := ((ball_shape (rad_low n) (rad_high n)).mp hx).1
  constructor
  · obtain ⟨u, hne, hu⟩ := other_opposite (y n)
    let z := Function.update y n u
    have hz : z ∈ Metric.ball y (rad n) := (ball_shape (rad_low n) (rad_high n)).mpr
      ⟨pref_update y n u, Or.inr (by simpa [z] using hu)⟩
    have step : ∀ w ∈ Metric.ball y (rad n), x n ≠ w n → scale n < r := by
      intro w hw hdiff
      rw [← h, Metric.mem_ball, dist_comm, dist_def] at hw
      exact (local_lower n hdiff).trans_lt ((local_le_d x w n).trans_lt hw)
    by_cases he : x n = y n
    · apply step z hz
      simpa [z, he] using hne
    · exact step y (Metric.mem_ball_self ((scale_pos n).trans (rad_low n))) he
  · obtain ⟨u, hne, hu⟩ := other_same (y n)
    let z := Function.update y n u
    have hz : z ∉ Metric.ball y (rad n) := by
      rw [ball_shape (rad_low n) (rad_high n)]
      simp [matchDigit, z, hne, hu]
    rw [← h, Metric.mem_ball, dist_comm, dist_def, not_lt] at hz
    exact hz.trans (pref_dist (same_pref hp (pref_update y n u)))

lemma family_fine (x : X) (t : ℝ) (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ r < t ∧ Metric.ball x r ∈ family := by
  obtain ⟨n, hn⟩ := scale_small t ht
  exact ⟨rad n, (scale_pos n).trans (rad_low n), (rad_high n).trans_lt hn,
    Or.inr ⟨x, n, rfl⟩⟩

lemma family_cover (r : ℝ) (hr : 0 < r) (x : X) :
    ∃ y s, (1 / 4 : ℝ) * r ≤ s ∧ s ≤ (1 / 4 : ℝ)⁻¹ * r ∧
      Metric.ball y s ∈ family ∧ x ∈ Metric.ball y s := by
  by_cases h : 1 < r
  · have hb : Metric.ball x (3 * r) = univ := by
      apply Set.eq_univ_of_forall
      intro y
      rw [Metric.mem_ball, dist_comm, dist_def]
      have hd := pref_dist (x := x) (y := y) (n := 0) (by simp [pref])
      norm_num [scale] at hd
      linarith
    refine ⟨x, 3 * r, by linarith, by norm_num; linarith, Or.inl hb, ?_⟩
    exact Metric.mem_ball_self (by positivity)
  · have hex : ∃ n, scale n ≤ r := by
      obtain ⟨n, hn⟩ := scale_small r hr
      exact ⟨n, by linarith [scale_pos n]⟩
    let n := Nat.find hex
    have hn : scale n ≤ r := Nat.find_spec hex
    have hlo : r / 2 ≤ scale n := by
      cases hn' : n with
      | zero => norm_num [scale]; linarith
      | succ k =>
        have hk : ¬ scale k ≤ r := Nat.find_min hex (show k < n by rw [hn']; omega)
        rw [scale_step]
        linarith
    refine ⟨x, rad n, ?_, ?_, Or.inr ⟨x, n, rfl⟩, ?_⟩
    · unfold rad
      linarith
    · norm_num
      unfold rad
      linarith
    · exact Metric.mem_ball_self ((scale_pos n).trans (rad_low n))

noncomputable def digitMeasure (n : ℕ) : Measure (Digit n) :=
  (PMF.uniformOfFintype (Digit n)).toMeasure

instance digitProbability (n : ℕ) : IsProbabilityMeasure (digitMeasure n) := by
  unfold digitMeasure
  infer_instance

noncomputable def μ : Measure X := Measure.infinitePi digitMeasure

instance : IsProbabilityMeasure μ := by
  unfold μ
  infer_instance

lemma digit_mass (n : ℕ) (u : Digit n) :
    digitMeasure n {u} = (2 : ENNReal)⁻¹ ^ (n + 3) := by
  rw [digitMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]
  norm_num

lemma pref_mass (x : X) (n : ℕ) :
    μ (pref x n) = ∏ i ∈ Finset.range n, (2 : ENNReal)⁻¹ ^ (i + 3) := by
  have h : pref x n = (↑(Finset.range n) : Set ℕ).pi (fun i => {x i}) := by
    ext y
    simp [pref, Set.mem_pi]
  rw [h, μ, Measure.infinitePi_pi digitMeasure (fun _ _ => measurableSet_singleton _)]
  exact Finset.prod_congr rfl fun i _ => digit_mass i (x i)

lemma pref_real_eq (x y : X) (n : ℕ) : μ.real (pref x n) = μ.real (pref y n) := by
  simp only [Measure.real, pref_mass]

lemma adm : admissible μ family := by
  refine ⟨?_, 1 / 2, 1, 1 / 4, by norm_num, by norm_num, by norm_num, ?_,
    family_cover, family_fine⟩
  · intro B hB
    rcases hB with he | ⟨x, n, he⟩
    · let x : X := zero
      refine ⟨x, 3, by norm_num, he.trans ?_⟩
      symm
      apply Set.eq_univ_of_forall
      intro y
      rw [Metric.mem_ball, dist_comm, dist_def]
      have hd := pref_dist (x := x) (y := y) (n := 0) (by simp [pref])
      norm_num [scale] at hd
      linarith
    · exact ⟨x, rad n, (scale_pos n).trans (rad_low n), he⟩
  · intro x y r s hr hs hx hy hrs
    simp only [one_mul]
    rcases hy with he | ⟨v, m, he⟩
    · rw [he]
      exact measureReal_mono (subset_univ _)
    · obtain ⟨hsl, hsu⟩ := ball_radius hs he
      rcases hx with hxe | ⟨u, n, hxe⟩
      · have hr' := ball_univ_radius hxe
        have hscale := scale_anti (Nat.zero_le m)
        have hscale' : scale m ≤ 1 := by simpa [scale] using hscale
        linarith
      · obtain ⟨hrl, hru⟩ := ball_radius hr hxe
        have hmn : m < n := by
          by_contra! h
          linarith [scale_anti h]
        have h₁ : Metric.ball x r ⊆ pref x (m + 1) := by
          intro z hz i hi
          exact ((ball_shape hrl hru).mp hz).1 i (by omega)
        have h₂ : pref y (m + 1) ⊆ Metric.ball y s := by
          intro z hz
          exact (ball_shape hsl hsu).mpr
            ⟨fun i hi => hz i (by omega), Or.inl (hz m (by omega)).symm⟩
        change μ.real (Metric.ball x r) ≤ μ.real (Metric.ball y s)
        exact (measureReal_mono h₁).trans
          ((pref_real_eq x y (m + 1)).le.trans (measureReal_mono h₂))

def core : Set X := {x | ∀ n, ¬ hub (x n)}

def badCoord (n : ℕ) : Set X := {x | hub (x n)}

lemma badCoord_measurable (n : ℕ) : MeasurableSet (badCoord n) :=
  (show MeasurableSet {u : Digit n | hub u} from (Set.to_countable _).measurableSet).preimage
    (measurable_pi_apply n)

lemma core_compl : coreᶜ = ⋃ n, badCoord n := by
  classical
  ext x
  simp [core, badCoord]

lemma core_measurable : MeasurableSet core := by
  have h : MeasurableSet coreᶜ := by
    rw [core_compl]
    exact MeasurableSet.iUnion badCoord_measurable
  simpa using h.compl

lemma badCoord_mass (n : ℕ) : μ (badCoord n) = (2 : ENNReal)⁻¹ ^ (n + 2) := by
  have hh : {u : Digit n | hub u} = {zero n} ∪ {one n} := by
    ext u
    simp only [mem_ofPred_eq, mem_union, mem_singleton_iff]
    constructor
    · intro hu
      change u.val < 2 at hu
      by_cases h : u.val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by change u.val = 1; omega))
    · rintro (rfl | rfl)
      · exact hub_zero _
      · exact hub_one _
  have hne : zero n ≠ one n := by
    intro he
    have hv := congrArg Fin.val he
    change (0 : ℕ) = 1 at hv
    omega
  have hpre : badCoord n = (fun x : X => x n) ⁻¹' ({zero n} ∪ {one n}) := by
    rw [← hh]
    rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply n)
    ((measurableSet_singleton _).union (measurableSet_singleton _)), μ,
    Measure.infinitePi_map_eval, measure_union (by simpa using hne)
      (measurableSet_singleton _), digit_mass, digit_mass]
  rw [show n + 3 = (n + 2) + 1 by omega, pow_succ, ← mul_add]
  have hhalf : (2 : ENNReal)⁻¹ + 2⁻¹ = 1 := by
    exact ENNReal.inv_two_add_inv_two
  rw [hhalf, mul_one]

lemma core_mass_ne_zero : μ core ≠ 0 := by
  have hb : μ coreᶜ ≤ 1 / 2 := by
    rw [core_compl]
    refine (measure_iUnion_le badCoord).trans ?_
    simp only [badCoord_mass]
    have hpow (n : ℕ) : (2 : ENNReal)⁻¹ ^ (n + 2) =
        (2 : ENNReal)⁻¹ ^ 2 * (2 : ENNReal)⁻¹ ^ n := by
      rw [pow_add, mul_comm]
    rw [show (fun n : ℕ => (2 : ENNReal)⁻¹ ^ (n + 2)) =
      (fun n : ℕ => (2 : ENNReal)⁻¹ ^ 2 * (2 : ENNReal)⁻¹ ^ n) from funext hpow]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    norm_num
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv]
  intro h
  have hc := measure_compl (μ := μ) core_measurable (measure_ne_top μ _)
  rw [h, tsub_zero, measure_univ] at hc
  rw [hc] at hb
  norm_num at hb

lemma density_bound (x : X) (hx : x ∈ core) (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hB : Metric.ball x r ∈ family) :
    (μ (Metric.ball x r ∩ core)).toReal / (μ (Metric.ball x r)).toReal ≤ 1 / 2 := by
  rcases hB with he | ⟨y, n, he⟩
  · linarith [ball_univ_radius he]
  obtain ⟨hl, hu⟩ := ball_radius hr he
  let z := Function.update x n (zero n)
  have hz : z n = zero n := by simp [z]
  have hzx : z ∈ pref x n := pref_update x n (zero n)
  have hxz : x n ≠ z n := by
    rw [hz]
    intro h
    exact hx n (h.symm ▸ hub_zero n)
  have hcore : Metric.ball x r ∩ core ⊆ pref x (n + 1) := by
    rintro w ⟨hw, hwc⟩ i hi
    obtain ⟨hp, hm⟩ := (ball_shape hl hu).mp hw
    by_cases hin : i < n
    · exact hp i hin
    · have hie : i = n := by omega
      subst i
      rcases hm with heq | hne
      · exact heq.symm
      · exact (hne (iff_of_false (hx n) (hwc n))).elim
  have hsub : pref x (n + 1) ∪ pref z (n + 1) ⊆ Metric.ball x r := by
    intro w hw
    apply (ball_shape hl hu).mpr
    rcases hw with hw | hw
    · exact ⟨fun i hi => hw i (by omega), Or.inl (hw n (by omega)).symm⟩
    · have hwn := hw n (Nat.lt_succ_self n)
      exact ⟨fun i hi => (hw i (by omega)).trans (hzx i hi),
        Or.inr (by rw [hwn, hz]; simp [hx n, hub_zero])⟩
  have hdis : Disjoint (pref x (n + 1)) (pref z (n + 1)) := by
    rw [Set.disjoint_left]
    intro w hw hw'
    exact hxz ((hw n (by omega)).symm.trans (hw' n (by omega)))
  have hb := measureReal_mono (μ := μ) hsub
  rw [measureReal_union hdis (pref_open z (n + 1)).measurableSet,
    ← pref_real_eq x z (n + 1)] at hb
  have hc := measureReal_mono (μ := μ) hcore
  change μ.real (Metric.ball x r ∩ core) / μ.real (Metric.ball x r) ≤ 1 / 2
  have hnon : 0 ≤ μ.real (Metric.ball x r) := ENNReal.toReal_nonneg
  rcases hnon.eq_or_lt with hzero | hpos
  · rw [← hzero, div_zero]
    norm_num
  · apply (div_le_iff₀ hpos).mpr
    linarith

end Counter

theorem OMA.solution : type_of% @OMA.S_mo_311680.main := by
  intro h
  have ha := h Counter.X Counter.μ Counter.family Counter.adm Counter.core Counter.core_measurable
  have hn := ae_iff.mp ha
  apply Counter.core_mass_ne_zero
  apply measure_mono_null _ hn
  intro x hx hd
  obtain ⟨r, hr, hrt, hB, hden⟩ := hd hx (1 / 2) 1 (by norm_num) (by norm_num)
  linarith [Counter.density_bound x hx r hr hrt hB]
