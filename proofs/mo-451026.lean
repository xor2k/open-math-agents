import OMAStatements.S_mo_451026
import Mathlib

open OMA.S_mo_451026 Filter Topology
noncomputable section
namespace GaugeExample

lemma partition (g d : ℝ → ℝ) (hd : ∀ t, 0 < d t) (a b : ℝ) (hab : a ≤ b) :
    ∃ s, FineSum g d a b s := by
  let S := {x : ℝ | x ≤ b ∧ ∃ s, FineSum g d a x s}
  have ha : a ∈ S := ⟨hab, _, .single le_rfl le_rfl (by simpa using hd a)⟩
  have hb : b ∈ upperBounds S := fun _ h => h.1
  let c := sSup S
  have hc : c ≤ b := csSup_le ⟨_, ha⟩ hb
  have ac : a ≤ c := le_csSup ⟨_, hb⟩ ha
  obtain ⟨x, hx, hxc⟩ := exists_lt_of_lt_csSup (s := S) ⟨_, ha⟩
    (show c - d c / 2 < sSup S from sub_lt_self _ (half_pos (hd c)))
  have xc : x ≤ c := le_csSup ⟨_, hb⟩ hx
  obtain ⟨_, s, hs⟩ := hx
  have ax : a ≤ x := by
    clear * - hs
    induction hs with
    | single h k _ => exact h.trans k
    | join h k _ _ _ _ => exact h.trans k
  have step (y : ℝ) (cy : c ≤ y) (yb : y ≤ b) (hy : y < c + d c / 2) : y ∈ S :=
    ⟨yb, _, .join ax (xc.trans cy) hs (.single xc cy (by linarith))⟩
  by_cases e : c = b
  · exact (step b e.le le_rfl (by linarith [hd c])).2
  obtain ⟨y, cy, hy⟩ := exists_between (lt_min (hc.lt_of_ne e)
    (show c < c + d c / 2 by linarith [hd c]))
  exact False.elim (cy.not_ge (le_csSup ⟨_, hb⟩ (step y cy.le
    (lt_min_iff.mp hy).1.le (lt_min_iff.mp hy).2)))

lemma constantSum {g d : ℝ → ℝ} {a b s v : ℝ} (h : FineSum g d a b s)
    (hg : ∀ t ∈ Set.Icc a b, g t = v) : s = (b-a)*v := by
  induction h with
  | single h k _ => rw [hg _ ⟨h,k⟩]
  | join h k _ _ l r =>
    rw [l (fun t ht => hg t ⟨ht.1, ht.2.trans k⟩),
        r (fun t ht => hg t ⟨h.trans ht.1, ht.2⟩)]
    ring

lemma small {g : ℝ → ℝ} (hg : HK g) (hz : g 0 = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ a b v : ℝ, 0 ≤ a → a ≤ b → b < r →
      (∀ t ∈ Set.Icc a b, g t = v) → |(b-a)*v| < 1/8 := by
  obtain ⟨L,hL⟩ := hg
  obtain ⟨d,hd,h⟩ := hL (1/16) (by norm_num)
  refine ⟨min 1 (d 0), lt_min one_pos (hd 0), ?_⟩
  intro a b v ha hab hb hv
  obtain ⟨hb1, hbd⟩ := lt_min_iff.mp hb
  obtain ⟨s,hs⟩ := partition g d hd a b hab
  obtain ⟨u,hu⟩ := partition g d hd b 1 hb1.le
  have pre (x : ℝ) (hx : 0 ≤ x) (hxd : x < d 0) : FineSum g d 0 x 0 := by
    simpa [hz] using (FineSum.single (g := g) (δ := d) le_rfl hx (by simpa using hxd))
  have p := abs_lt.mp (h _ (.join (ha.trans hab) hb1.le (pre b (ha.trans hab) hbd) hu))
  have q := abs_lt.mp (h _ (.join (ha.trans hab) hb1.le
    (.join ha hab (pre a ha (hab.trans_lt hbd)) hs) hu))
  rw [← constantSum hs hv, abs_lt]
  constructor <;> linarith

def B (c : ℝ) : ContDiffBump c := ⟨1/4, 1/2, by norm_num, by norm_num⟩

lemma off {c z : ℝ} (h : 1/2 ≤ |z-c|) : B c z = 0 := by
  by_contra hn
  have hm : z ∈ Function.support (B c) := hn
  rw [(B c).support_eq, Metric.mem_ball, Real.dist_eq] at hm
  exact h.not_gt hm

lemma onB {c z : ℝ} (h : |z-c| ≤ 1/4) : B c z = 1 :=
  (B c).one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq]; exact h)

def A (n : ℕ) : ℝ := (1/8 : ℝ)^n

lemma pos (n : ℕ) : 0 < A n := by unfold A; positivity

lemma limA : Tendsto A atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def block (a : ℝ) (p : ℝ × ℝ) :=
  a^2 * (B 1 (p.2/a) * Real.sin (p.1 / a^3) + B 3 (p.2/a) * Real.cos (p.1 / a^3))

lemma support {a : ℝ} (ha : 0 < a) {p : ℝ × ℝ} (h : block a p ≠ 0) :
    a/2 < p.2 ∧ p.2 < 4*a := by
  have aux : 1/2 < p.2/a ∧ p.2/a < 4 := by
    constructor
    · by_contra! e
      apply h
      rw [block, off (c := 1) (by linarith [neg_le_abs (p.2/a-1)]),
        off (c := 3) (by linarith [neg_le_abs (p.2/a-3)])]
      ring
    · by_contra! e
      apply h
      rw [block, off (c := 1) (by linarith [le_abs_self (p.2/a-1)]),
        off (c := 3) (by linarith [le_abs_self (p.2/a-3)])]
      ring
  exact ⟨by linarith [(lt_div_iff₀ ha).mp aux.1], (div_lt_iff₀ ha).mp aux.2⟩

def F (p : ℝ × ℝ) := ∑' n : ℕ, block (A n) p

lemma sep {n m : ℕ} (h : n < m) : 4*A m ≤ A n/2 := by
  have hh : A m ≤ A (n+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  unfold A at *
  rw [pow_succ] at hh
  linarith

lemma single {n : ℕ} {p : ℝ × ℝ} (h : A n/2 < p.2) (k : p.2 < 4*A n) :
    F p = block (A n) p := by
  apply tsum_eq_single n
  intro m hm
  by_contra e
  obtain ⟨u,v⟩ := support (pos m) e
  rcases hm.lt_or_gt with l|l
  · linarith [sep l]
  · linarith [sep l]

lemma bound (p : ℝ × ℝ) : |F p| ≤ 8 * p.2^2 := by
  by_cases h : ∃ n, block (A n) p ≠ 0
  · obtain ⟨n,hn⟩ := h
    obtain ⟨l,r⟩ := support (pos n) hn
    rw [single l r, block, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have aux (c t : ℝ) (ht : |t| ≤ 1) : |B c (p.2/A n) * t| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (B c).nonneg]
      exact mul_le_one₀ (B c).le_one (abs_nonneg _) ht
    apply le_trans (b := A n ^ 2 * 2)
    · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (abs_add_le _ _).trans (by
        linarith [aux 1 _ (Real.abs_sin_le_one (p.1/A n^3)),
          aux 3 _ (Real.abs_cos_le_one (p.1/A n^3))])
    · nlinarith [pos n, mul_nonneg (sub_nonneg.mpr l.le)
        (show 0 ≤ p.2 + A n/2 by linarith [pos n])]
  · push Not at h
    simp [F, h, show 0 ≤ 8 * p.2^2 by positivity]

lemma zero (x : ℝ) : F (x,0) = 0 := by
  have h := bound (x,0)
  simpa using h

lemma diff (p : ℝ × ℝ) : DifferentiableAt ℝ F p := by
  by_cases hp : p.2 = 0
  · suffices HasFDerivAt F (0 : (ℝ × ℝ) →L[ℝ] ℝ) p from this.differentiableAt
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε he
    have fp : F p = 0 := by change F (p.1,p.2) = 0; rw [hp, zero]
    filter_upwards [Metric.ball_mem_nhds p (show 0 < ε/8 by positivity)] with q hq
    rw [Metric.mem_ball, dist_eq_norm] at hq
    simp only [fp, sub_zero, ContinuousLinearMap.zero_apply, Real.norm_eq_abs]
    have h : |q.2| ≤ ‖q-p‖ := by
      simpa [hp, Real.norm_eq_abs] using norm_snd_le (q-p)
    exact (bound q).trans (by nlinarith [sq_le_sq.mpr (show |q.2| ≤ |‖q-p‖| from h.trans (le_abs_self _)), norm_nonneg (q-p),
      mul_le_mul_of_nonneg_right hq.le (norm_nonneg (q-p))])
  obtain ⟨N,hN⟩ := eventually_atTop.1 (limA.eventually
    (gt_mem_nhds (show 0 < |p.2|/8 by exact div_pos (abs_pos.mpr hp) (by norm_num))))
  have db (c : ℝ) : Differentiable ℝ (⇑(B c)) :=
    (B c).contDiff.differentiable (n := 1) one_ne_zero
  have df : Differentiable ℝ (fun q => ∑ n ∈ Finset.range N, block (A n) q) := by
    unfold block
    fun_prop
  apply (df p).congr_of_eventuallyEq
  have cont : Continuous (fun q : ℝ × ℝ => |q.2|) := continuous_snd.abs
  filter_upwards [cont.continuousAt.eventually
    (lt_mem_nhds (show |p.2|/2 < |p.2| from half_lt_self (abs_pos.mpr hp)))] with q hq
  apply tsum_eq_sum
  intro n hn
  by_contra e
  obtain ⟨l,r⟩ := support (pos n) e
  change |p.2|/2 < |q.2| at hq
  rw [abs_of_pos (by linarith [pos n] : 0 < q.2)] at hq
  have u : A n < |p.2|/8 := hN n (by simpa using hn)
  linarith

def g (x y : ℝ) := deriv (fun t => F (t,y)) x

lemma slopes (n : ℕ) (x : ℝ) :
    (∀ y ∈ Set.Icc (A n) (A n + A n/4), g x y = Real.cos (x/A n^3) / A n) ∧
    (∀ y ∈ Set.Icc (3*A n) (3*A n + A n/4), g x y = -Real.sin (x/A n^3) / A n) := by
  have ha := pos n
  have hd := (hasDerivAt_id' x).div_const (A n^3)
  constructor
  · intro y hy
    obtain ⟨l,r⟩ := hy
    have u : 1 ≤ y/A n := (le_div_iff₀ ha).mpr (by linarith)
    have v : y/A n ≤ 5/4 := (div_le_iff₀ ha).mpr (by linarith)
    have e : (fun t => F (t,y)) = fun t => A n^2 * Real.sin (t/A n^3) := by
      funext t
      rw [single (n := n) (by dsimp; linarith) (by dsimp; linarith), block]
      dsimp
      rw [onB (c := 1) (by rw [abs_le]; constructor <;> linarith),
        off (c := 3) (by linarith [neg_le_abs (y/A n-3)])]
      ring
    rw [g, e, (hd.sin.const_mul (A n^2)).deriv]
    field_simp
  · intro y hy
    obtain ⟨l,r⟩ := hy
    have u : 3 ≤ y/A n := (le_div_iff₀ ha).mpr (by linarith)
    have v : y/A n ≤ 13/4 := (div_le_iff₀ ha).mpr (by linarith)
    have e : (fun t => F (t,y)) = fun t => A n^2 * Real.cos (t/A n^3) := by
      funext t
      rw [single (n := n) (by dsimp; linarith) (by dsimp; linarith), block]
      dsimp
      rw [onB (c := 3) (by rw [abs_le]; constructor <;> linarith),
        off (c := 1) (by linarith [le_abs_self (y/A n-1)])]
      ring
    rw [g, e, (hd.cos.const_mul (A n^2)).deriv]
    field_simp

lemma bad (x : ℝ) : ¬ HK (g x) := by
  intro h
  have hz : g x 0 = 0 := by simp [g, zero]
  obtain ⟨r,hr,H⟩ := small h hz
  obtain ⟨n,hn⟩ := (limA.eventually (gt_mem_nhds (show 0 < r/4 by positivity))).exists
  change A n < r/4 at hn
  have ha := pos n
  have aux (a v : ℝ) (l : 0 ≤ a) (u : a + A n/4 < r)
      (hv : ∀ t ∈ Set.Icc a (a + A n/4), g x t = v/A n) : v^2 < 1/4 := by
    have b := H _ _ _ l (by linarith : a ≤ a + A n/4) u hv
    rw [show (a + A n/4 - a) * (v/A n) = v/4 by field_simp; ring, abs_lt] at b
    nlinarith [mul_pos (show 0 < 1/2 - v by linarith) (show 0 < 1/2 + v by linarith)]
  have c := aux _ _ ha.le (by linarith) (slopes n x).1
  have s := aux _ _ (by positivity : 0 ≤ 3*A n) (by linarith) (slopes n x).2
  nlinarith [Real.sin_sq_add_cos_sq (x/A n^3)]

end GaugeExample

open GaugeExample

theorem OMA.solution : type_of% @OMA.S_mo_451026.main := by
  exact ⟨F, diff, fun x _ => bad x⟩
