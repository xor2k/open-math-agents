import OMAStatements.S_mo_203620
open OMA.S_mo_203620
open scoped ContDiff RealInnerProductSpace Topology
open Set Filter

namespace Billiard

noncomputable def q (i : ℕ) : ℝ := (1 / 2) ^ i
noncomputable def c (i : ℕ) : ℝ := -q i
noncomputable def r (i : ℕ) : ℝ := 3 / 8 * q i

lemma qp (i : ℕ) : 0 < q i := by unfold q; positivity
lemma qs (i : ℕ) : q (i+1) = q i / 2 := by simp [q, pow_succ]; ring
lemma qb (i : ℕ) : q i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma cs (i : ℕ) : c (i+1) - c i = q i / 2 := by simp [c, qs]; ring
lemma cm : StrictMono c := strictMono_nat_of_lt_succ fun i => by linarith [cs i, qp i]
lemma rp (i : ℕ) : 0 < r i := by exact mul_pos (by norm_num) (qp i)

noncomputable def cut (x : ℝ) : ℝ :=
  Real.smoothTransition (x + 2) * Real.smoothTransition (2 - x)

lemma cut_eq {x : ℝ} (hl : -1 ≤ x) (hr : x ≤ 1) : cut x = 1 := by
  simp [cut, Real.smoothTransition.one_of_one_le (show 1 ≤ x+2 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 2-x by linarith)]

noncomputable def base (j : ℕ) (b : Bool) (x : ℝ) : ℝ :=
  (x - c j) * cut x * Real.smoothTransition ((x - c j) / r j + if b then 1 else 0)

lemma base_smooth (j : ℕ) (b : Bool) : ContDiff ℝ ∞ (base j b) := by
  have ht := @Real.smoothTransition.contDiff ⊤
  unfold base cut
  fun_prop

lemma base_support (j : ℕ) (b : Bool) : HasCompactSupport (base j b) := by
  apply HasCompactSupport.intro (K := Icc (-2:ℝ) 2) isCompact_Icc
  intro x hx
  have h : x < -2 ∨ 2 < x := by simpa only [mem_Icc, not_and_or, not_le] using hx
  rcases h with h | h
  · simp [base, cut, Real.smoothTransition.zero_of_nonpos (show x+2 ≤ 0 by linarith)]
  · simp [base, cut, Real.smoothTransition.zero_of_nonpos (show 2-x ≤ 0 by linarith)]

lemma bounds (j k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ b x,
    ‖iteratedFDeriv ℝ k (base j b) x‖ ≤ M := by
  obtain ⟨A,hA⟩ := ((base_support j false).iteratedFDeriv k).exists_bound_of_continuous
    ((base_smooth j false).continuous_iteratedFDeriv (by exact_mod_cast le_top))
  obtain ⟨B,hB⟩ := ((base_support j true).iteratedFDeriv k).exists_bound_of_continuous
    ((base_smooth j true).continuous_iteratedFDeriv (by exact_mod_cast le_top))
  refine ⟨max A B, le_trans (norm_nonneg _) ((hA 0).trans (le_max_left _ _)), ?_⟩
  intro b x
  cases b
  · exact (hA x).trans (le_max_left _ _)
  · exact (hB x).trans (le_max_right _ _)

lemma coeffs : ∃ a : ℕ → ℝ, (∀ j, 0 < a j ∧ a j ≤ q j) ∧
    ∀ k j b x, k ≤ j → a j * ‖iteratedFDeriv ℝ k (base j b) x‖ ≤ q j := by
  classical
  choose M hM h using bounds
  let D : ℕ → ℝ := fun j => 1 + ∑ k ∈ Finset.range (j+1), M j k
  have hd (j : ℕ) : 1 ≤ D j := by
    have := Finset.sum_nonneg (s := Finset.range (j+1)) (fun k _ => hM j k)
    dsimp [D]
    linarith
  refine ⟨fun j => q j / D j, fun j => ⟨div_pos (qp j) (by linarith [hd j]), ?_⟩, ?_⟩
  · exact div_le_self (qp _).le (hd _)
  · intro k j b x hk
    have hm : M j k ≤ D j := by
      have hh := Finset.single_le_sum (f := M j) (fun n _ => hM j n)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      dsimp [D]
      linarith
    calc
      _ ≤ (q j / D j) * D j := mul_le_mul_of_nonneg_left ((h j k b x).trans hm)
        (div_nonneg (qp j).le (by linarith [hd j]))
      _ = q j := div_mul_cancel₀ _ (by linarith [hd j])

noncomputable def term (a w : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (a j * w j) * base j true x + (a j * (1 - w j)) * base j false x

noncomputable def graph (a w : ℕ → ℝ) (x : ℝ) : ℝ := ∑' j, term a w j x

lemma qsum : Summable q := by
  exact summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)

lemma term_smooth (a w : ℕ → ℝ) (j : ℕ) : ContDiff ℝ ∞ (term a w j) := by
  unfold term
  exact (contDiff_const.mul (base_smooth j true)).add (contDiff_const.mul (base_smooth j false))

lemma graph_smooth {a w : ℕ → ℝ} (ha : ∀ j, 0 < a j ∧ a j ≤ q j)
    (hw : ∀ j, 0 < w j ∧ w j < 1)
    (hb : ∀ k j b x, k ≤ j → a j * ‖iteratedFDeriv ℝ k (base j b) x‖ ≤ q j) :
    ContDiff ℝ ∞ (graph a w) := by
  classical
  choose M hm hM using bounds
  let v : ℕ → ℕ → ℝ := fun k j => if k ≤ j then q j else a j * M j k
  apply contDiff_tsum (v := v) (fun j => term_smooth a w j)
  · intro k _
    apply (summable_nat_add_iff k).mp
    simpa [v, Nat.le_add_left] using (summable_nat_add_iff k).mpr qsum
  · intro k j x _
    have hbound (b : Bool) : a j * ‖iteratedFDeriv ℝ k (base j b) x‖ ≤ v k j := by
      by_cases hj : k ≤ j
      · simpa [v, hj] using hb k j b x hj
      · exact le_trans (mul_le_mul_of_nonneg_left (hM j k b x) (ha j).1.le) (by simp [v, hj])
    change ‖iteratedFDeriv ℝ k
      ((a j * w j) • base j true + (a j * (1-w j)) • base j false) x‖ ≤ _
    rw [iteratedFDeriv_add_apply, iteratedFDeriv_const_smul_apply, iteratedFDeriv_const_smul_apply]
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg (ha j).1.le (hw j).1.le),
        Real.norm_of_nonneg (mul_nonneg (ha j).1.le (by linarith [(hw j).2]))]
      calc
        _ = w j * (a j * ‖iteratedFDeriv ℝ k (base j true) x‖) +
           (1-w j) * (a j * ‖iteratedFDeriv ℝ k (base j false) x‖) := by ring
        _ ≤ w j * v k j + (1-w j) * v k j :=
          add_le_add (mul_le_mul_of_nonneg_left (hbound true) (hw j).1.le)
            (mul_le_mul_of_nonneg_left (hbound false) (by linarith [(hw j).2]))
        _ = _ := by ring
    all_goals first | exact (base_smooth j _).contDiffAt.of_le (by exact_mod_cast le_top) |
      exact (contDiff_const.smul (base_smooth j _)).contDiffAt.of_le (by exact_mod_cast le_top)

end Billiard

namespace Billiard

noncomputable def lower (i : ℕ) := c i - r i
noncomputable def upper (i : ℕ) := c i + r i

lemma lm : StrictMono lower := strictMono_nat_of_lt_succ fun i => by
  dsimp [lower, c, r]; rw [qs]; linarith [qp i]
lemma um : StrictMono upper := strictMono_nat_of_lt_succ fun i => by
  dsimp [upper, c, r]; rw [qs]; linarith [qp i]
lemma sep (i : ℕ) : upper i < c (i+1) ∧ c i < lower (i+1) ∧ lower (i+1) < upper i := by
  dsimp [upper, lower, c, r]; rw [qs]
  constructor
  · linarith [qp i]
  constructor <;> linarith [qp i]
lemma cr (i : ℕ) : -1 ≤ c i ∧ c i < 1 := ⟨by linarith [qb i, show c i = -q i from rfl],
  by linarith [qp i, show c i = -q i from rfl]⟩

noncomputable def wt (w : ℕ → ℝ) (j : ℕ) (x : ℝ) :=
  w j * Real.smoothTransition ((x-c j)/r j + 1) +
  (1-w j) * Real.smoothTransition ((x-c j)/r j)

lemma term_eq (a w : ℕ → ℝ) (j : ℕ) (x : ℝ) :
    term a w j x = a j * (x-c j) * cut x * wt w j x := by
  simp only [term, base, wt, Bool.false_eq_true, if_false, if_true, add_zero]
  ring

lemma term_left (a w : ℕ → ℝ) {j : ℕ} {x : ℝ} (hx : x ≤ lower j) :
    term a w j x = 0 := by
  have ht : (x-c j)/r j ≤ -1 := (div_le_iff₀ (rp j)).2 (by dsimp [lower] at hx; linarith)
  rw [term_eq]
  simp [wt, Real.smoothTransition.zero_of_nonpos (show (x-c j)/r j + 1 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (ht.trans (by norm_num))]

lemma term_right (a w : ℕ → ℝ) {j : ℕ} {x : ℝ} (hx : upper j ≤ x)
    (hl : -1 ≤ x) (hh : x ≤ 1) : term a w j x = a j * (x-c j) := by
  have ht : 1 ≤ (x-c j)/r j := (le_div_iff₀ (rp j)).2 (by dsimp [upper] at hx; linarith)
  rw [term_eq, cut_eq hl hh]
  simp only [wt, Real.smoothTransition.one_of_one_le ht,
    Real.smoothTransition.one_of_one_le (show 1 ≤ (x-c j)/r j + 1 by linarith)]
  ring

lemma wt_bounds {w : ℕ → ℝ} {j : ℕ} (hw : 0 < w j ∧ w j < 1) (x : ℝ) :
    0 ≤ wt w j x ∧ wt w j x ≤ 1 := by
  unfold wt
  constructor
  · exact add_nonneg (mul_nonneg hw.1.le (Real.smoothTransition.nonneg _))
      (mul_nonneg (by linarith [hw.2]) (Real.smoothTransition.nonneg _))
  · calc
      _ ≤ w j * 1 + (1-w j) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) hw.1.le)
          (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (by linarith [hw.2]))
      _ = 1 := by ring

lemma wt_pos {w : ℕ → ℝ} {j : ℕ} (hw : 0 < w j ∧ w j < 1) {x : ℝ}
    (hx : lower j < x) : 0 < wt w j x := by
  have ht : -1 < (x-c j)/r j := (lt_div_iff₀ (rp j)).2 (by dsimp [lower] at hx; linarith)
  unfold wt
  exact add_pos_of_pos_of_nonneg (mul_pos hw.1 (Real.smoothTransition.pos_of_pos (by linarith)))
    (mul_nonneg (by linarith [hw.2]) (Real.smoothTransition.nonneg _))

lemma wt_lt {w : ℕ → ℝ} {j : ℕ} (hw : 0 < w j ∧ w j < 1) {x : ℝ}
    (hx : x < upper j) : wt w j x < 1 := by
  have ht : (x-c j)/r j < 1 := (div_lt_iff₀ (rp j)).2 (by dsimp [upper] at hx; linarith)
  unfold wt
  calc
    _ < w j * 1 + (1-w j) * 1 :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) hw.1.le)
        (mul_lt_mul_of_pos_left (Real.smoothTransition.lt_one_of_lt_one ht) (by linarith [hw.2]))
    _ = 1 := by ring

noncomputable def slope (a : ℕ → ℝ) (i : ℕ) := ∑ j ∈ Finset.range (i+1), a j
noncomputable def line (a : ℕ → ℝ) (i : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range (i+1), a j * (x-c j)

lemma slope_succ (a : ℕ → ℝ) (i : ℕ) : slope a (i+1) = slope a i + a (i+1) :=
  Finset.sum_range_succ _ _

lemma line_mix (a : ℕ → ℝ) (i : ℕ) (x y u v : ℝ) (h : u+v=1) :
    line a i (u*x+v*y) = u*line a i x+v*line a i y := by
  simp only [line, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  linear_combination (a j * c j) * h

lemma line_sub (a : ℕ → ℝ) (i : ℕ) (x y : ℝ) :
    line a i y - line a i x = (y-x) * slope a i := by
  simp only [line, slope, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma graph_sum (a w : ℕ → ℝ) {i : ℕ} {x : ℝ} (hx : x ≤ lower (i+1)) :
    graph a w x = ∑ j ∈ Finset.range (i+1), term a w j x := by
  apply tsum_eq_sum
  intro j hj
  exact term_left a w (hx.trans (lm.monotone (by simpa using hj)))

lemma graph_chord (a w : ℕ → ℝ) (i : ℕ) :
    graph a w (c i) = line a i (c i) ∧ graph a w (c (i+1)) = line a i (c (i+1)) := by
  constructor
  · rw [graph_sum a w (sep i).2.1.le]
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases hji.eq_or_lt with rfl | h
    · simp [term_eq]
    · exact term_right a w ((sep j).1.le.trans (cm.monotone h)) (cr i).1 (cr i).2.le
  · rw [graph_sum a w (sep (i+1)).2.1.le, Finset.sum_range_succ]
    simp only [term_eq a w (i+1), sub_self, mul_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    apply term_right a w _ (cr (i+1)).1 (cr (i+1)).2.le
    exact (um.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans (sep i).1.le

lemma graph_below {a w : ℕ → ℝ} (ha : ∀ j, 0 < a j) (hw : ∀ j, 0 < w j ∧ w j < 1)
    {i : ℕ} {x : ℝ} (hl : c i < x) (hr : x < c (i+1)) :
    graph a w x < line a i x := by
  have hc : cut x = 1 := cut_eq ((cr i).1.trans hl.le) (hr.le.trans (cr _).2.le)
  rw [graph_sum a w (hr.le.trans (sep (i+1)).2.1.le), Finset.sum_range_succ]
  have hsum : ∀ j ∈ Finset.range (i+1), term a w j x ≤ a j * (x-c j) := by
    intro j hj
    have h : c j ≤ c i := cm.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [term_eq, hc, mul_one]
    exact mul_le_of_le_one_right (mul_nonneg (ha j).le (by linarith)) (wt_bounds (hw j) x).2
  have hneg : a (i+1) * (x-c (i+1)) < 0 := mul_neg_of_pos_of_neg (ha _) (sub_neg.mpr hr)
  have hlast : term a w (i+1) x ≤ 0 := by
    rw [term_eq, hc, mul_one]
    exact mul_nonpos_of_nonpos_of_nonneg hneg.le (wt_bounds (hw _) x).1
  by_cases hx : x < upper i
  · have hs : term a w i x < a i * (x-c i) := by
      rw [term_eq, hc, mul_one]
      exact mul_lt_of_lt_one_right (mul_pos (ha _) (sub_pos.mpr hl)) (wt_lt (hw _) hx)
    exact (add_le_of_nonpos_right hlast).trans_lt
      (Finset.sum_lt_sum hsum ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self _), hs⟩)
  · have hs : term a w (i+1) x < 0 := by
      rw [term_eq, hc, mul_one]
      exact mul_neg_of_neg_of_pos hneg (wt_pos (hw _) ((sep i).2.2.trans_le (le_of_not_gt hx)))
    exact (add_lt_add_of_le_of_lt (Finset.sum_le_sum hsum) hs).trans_eq (add_zero _)

lemma graph_derivative (a w : ℕ → ℝ) (i : ℕ) :
    HasDerivAt (graph a w) (slope a i + a (i+1) * w (i+1)) (c (i+1)) := by
  have hnear : ∀ᶠ x in 𝓝 (c (i+1)), x ∈ Ioo (upper i) (min 1 (lower (i+2))) :=
    Ioo_mem_nhds (sep i).1 (lt_min (cr _).2 (sep (i+1)).2.1)
  have hlow : -1 < upper i := by dsimp [upper]; linarith [(cr i).1, rp i]
  have hline : HasDerivAt (line a i) (slope a i) (c (i+1)) := by
    apply HasDerivAt.fun_sum
    intro j hj
    simpa using ((hasDerivAt_id (c (i+1))).sub_const (c j)).const_mul (a j)
  have ht : HasDerivAt (term a w (i+1)) (a (i+1) * w (i+1)) (c (i+1)) := by
    have hw : Differentiable ℝ (wt w (i+1)) := by
      have ht := (@Real.smoothTransition.contDiff ⊤).differentiable (by simp)
      unfold wt
      fun_prop
    have hd := (hw (c (i+1))).hasDerivAt
    have hh := ((((hasDerivAt_id (c (i+1))).sub_const (c (i+1))).const_mul (a (i+1))).mul hd)
    simp only [id_eq, sub_self, mul_zero, zero_mul, mul_one, add_zero, wt, zero_div,
      zero_add, Real.smoothTransition.one_of_one_le le_rfl,
      Real.smoothTransition.zero_of_nonpos le_rfl] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [hnear] with x hx
    rw [term_eq, cut_eq (hlow.le.trans hx.1.le) (hx.2.le.trans (min_le_left _ _)), mul_one]
    rfl
  apply (hline.add ht).congr_of_eventuallyEq
  filter_upwards [hnear] with x hx
  rw [graph_sum a w (hx.2.le.trans (min_le_right _ _)), Finset.sum_range_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact term_right a w ((um.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans hx.1.le)
    (hlow.le.trans hx.1.le) (hx.2.le.trans (min_le_left _ _))

end Billiard

namespace Billiard

noncomputable def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

@[simp] lemma pt0 (x y : ℝ) : pt x y 0 = x := rfl
@[simp] lemma pt1 (x y : ℝ) : pt x y 1 = y := rfl

lemma point_eta (p : Plane) : pt (p 0) (p 1) = p := by
  apply PiLp.ext
  intro j
  fin_cases j <;> rfl

lemma pt_cont {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => pt (f x) (g x)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro j
  fin_cases j
  · exact hf
  · exact hg

lemma inner_coord (p z : Plane) : ⟪p,z⟫ = p 0 * z 0 + p 1 * z 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

lemma norm_coord (p : Plane) : ‖p‖ ^ 2 = (p 0)^2+(p 1)^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

noncomputable def level (f : ℝ → ℝ) (p : Plane) := f (p 0) - p 1
def table (f : ℝ → ℝ) : Set Plane := {p | f (p 0) < p 1}

lemma level_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (level f) :=
  (hf.comp (EuclideanSpace.proj (0 : Fin 2)).contDiff).sub (EuclideanSpace.proj (1 : Fin 2)).contDiff

lemma table_open {f : ℝ → ℝ} (hf : Continuous f) : IsOpen (table f) :=
  isOpen_lt (hf.comp (EuclideanSpace.proj (0 : Fin 2)).continuous) (EuclideanSpace.proj (1 : Fin 2)).continuous

lemma table_connected {f : ℝ → ℝ} (hf : Continuous f) : IsConnected (table f) := by
  let F : ℝ × ℝ → Plane := fun p => pt p.1 (f p.1 + Real.exp p.2)
  have hc : Continuous F := pt_cont continuous_fst ((hf.comp continuous_fst).add
    (Real.continuous_exp.comp continuous_snd))
  have he : F '' univ = table f := by
    ext p
    constructor
    · rintro ⟨x, _, rfl⟩
      change f (pt x.1 (f x.1 + Real.exp x.2) 0) < pt x.1 (f x.1 + Real.exp x.2) 1
      simp only [pt0, pt1]
      linarith [Real.exp_pos x.2]
    · intro hp
      change f (p 0) < p 1 at hp
      refine ⟨(p 0, Real.log (p 1 - f (p 0))), mem_univ _, ?_⟩
      dsimp [F]
      rw [Real.exp_log (sub_pos.mpr hp)]
      convert point_eta p using 2
      ring
  exact he ▸ isConnected_univ.image F hc.continuousOn

lemma table_frontier {f : ℝ → ℝ} (hf : Continuous f) :
    frontier (table f) = {p | level f p = 0} := by
  rw [frontier, (table_open hf).interior_eq]
  ext p
  change (p ∈ closure (table f) ∧ ¬ f (p 0) < p 1) ↔ f (p 0) - p 1 = 0
  constructor
  · rintro ⟨hc,hn⟩
    have hcl : IsClosed {z : Plane | f (z 0) ≤ z 1} :=
      isClosed_le (hf.comp (EuclideanSpace.proj (0 : Fin 2)).continuous) (EuclideanSpace.proj (1 : Fin 2)).continuous
    have hle : p ∈ {z : Plane | f (z 0) ≤ z 1} :=
      closure_minimal (fun z hz => show f (z 0) ≤ z 1 from le_of_lt hz) hcl hc
    change f (p 0) ≤ p 1 at hle
    linarith [le_of_not_gt hn]
  · intro hp
    have he : f (p 0) = p 1 := sub_eq_zero.mp hp
    refine ⟨mem_closure_iff_seq_limit.mpr ⟨fun n => pt (p 0) (p 1 + q n), ?_, ?_⟩, by linarith⟩
    · intro n
      change f (pt (p 0) (p 1 + q n) 0) < pt (p 0) (p 1 + q n) 1
      simpa [he] using qp n
    · have hq : Tendsto q atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hh := (pt_cont (f := fun _ : ℝ => p 0) (g := fun z : ℝ => p 1 + z)
        continuous_const (continuous_const.add continuous_id)).continuousAt.tendsto.comp hq
      simpa [Function.comp_def, point_eta] using hh

lemma grad {f : ℝ → ℝ} {p : Plane} {d : ℝ} (hd : HasDerivAt f d (p 0)) :
    gradient (level f) p = pt d (-1) := by
  apply HasGradientAt.gradient
  apply hasGradientAt_iff_hasFDerivAt.mpr
  have hh := (hd.comp_hasFDerivAt p (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt).sub
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hm : (InnerProductSpace.toDual ℝ Plane) (pt d (-1)) =
      d • EuclideanSpace.proj (0 : Fin 2) - EuclideanSpace.proj (1 : Fin 2) := by
    apply ContinuousLinearMap.ext
    intro z
    rw [InnerProductSpace.toDual_apply_apply, inner_coord]
    simp only [pt0, pt1]
    change d * z 0 + -1 * z 1 = d * z 0 - z 1
    ring
  rw [hm]
  exact hh

lemma graph_zero (a w : ℕ → ℝ) {x : ℝ} (hx : x ≤ -2 ∨ 2 ≤ x) : graph a w x = 0 := by
  have hc : cut x = 0 := by
    rcases hx with hx | hx
    · simp [cut, Real.smoothTransition.zero_of_nonpos (show x+2 ≤ 0 by linarith)]
    · simp [cut, Real.smoothTransition.zero_of_nonpos (show 2-x ≤ 0 by linarith)]
  simp [graph, term_eq, hc]

lemma table_nonconvex (a w : ℕ → ℝ) (ha : 0 < a 0) : ¬ Convex ℝ (table (graph a w)) := by
  let t := graph a w (c 1) / 2
  have ht : 0 < t := by
    dsimp [t]
    rw [(graph_chord a w 0).2]
    change 0 < (∑ j ∈ Finset.range 1, a j * (c 1 - c j)) / 2
    rw [Finset.sum_range_one]
    exact div_pos (mul_pos ha (sub_pos.mpr (cm (show 0 < 1 by decide)))) (by norm_num)
  let p := pt (c 1 - 4) t
  let z := pt (c 1 + 4) t
  have hp : p ∈ table (graph a w) := by
    change graph a w (c 1 - 4) < t
    rw [graph_zero a w (Or.inl (by linarith [(cr 1).2]))]
    exact ht
  have hz : z ∈ table (graph a w) := by
    change graph a w (c 1 + 4) < t
    rw [graph_zero a w (Or.inr (by linarith [(cr 1).1]))]
    exact ht
  have hm : midpoint ℝ p z = pt (c 1) t := by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [midpoint, AffineMap.lineMap_apply, p, z] <;> ring
  intro h
  have hh := h.midpoint_mem hp hz
  rw [hm] at hh
  change graph a w (c 1) < t at hh
  dsimp [t] at ht hh
  linarith

noncomputable def hit (a w : ℕ → ℝ) (i : ℕ) := pt (c i) (graph a w (c i))

lemma chord_inside {a w : ℕ → ℝ} (ha : ∀ j, 0 < a j) (hw : ∀ j, 0 < w j ∧ w j < 1)
    (i : ℕ) : openSegment ℝ (hit a w i) (hit a w (i+1)) ⊆ table (graph a w) := by
  rintro z ⟨u,v,hu,hv,hs,rfl⟩
  change graph a w (u*c i+v*c (i+1)) <
    u*graph a w (c i)+v*graph a w (c (i+1))
  rw [(graph_chord a w i).1, (graph_chord a w i).2, ← line_mix a i _ _ _ _ hs]
  have hc : c i < c (i+1) := cm (Nat.lt_succ_self _)
  apply graph_below ha hw
  · nlinarith [mul_pos hv (sub_pos.mpr hc), congrArg (fun z => z * c i) hs]
  · nlinarith [mul_pos hu (sub_pos.mpr hc), congrArg (fun z => z * c (i+1)) hs]

end Billiard

namespace Billiard

lemma hit_diff (a w : ℕ → ℝ) (i : ℕ) :
    hit a w (i+1) - hit a w i = (q i / 2) • pt 1 (slope a i) := by
  apply PiLp.ext
  intro j
  fin_cases j
  · change c (i+1)-c i = (q i/2)*1
    rw [cs, mul_one]
  · change graph a w (c (i+1))-graph a w (c i) = (q i/2)*slope a i
    rw [(graph_chord a w i).1, (graph_chord a w i).2, line_sub, cs]

lemma hit_ne (a w : ℕ → ℝ) (i : ℕ) : hit a w i ≠ hit a w (i+1) := by
  intro h
  have he : c i = c (i+1) := congrArg (fun p : Plane => p 0) h
  exact (cm (Nat.lt_succ_self i)).ne he

lemma hit_dist (a w : ℕ → ℝ) (i : ℕ) :
    dist (hit a w i) (hit a w (i+1)) = (q i / 2) * ‖pt 1 (slope a i)‖ := by
  rw [dist_comm, dist_eq_norm, hit_diff, norm_smul, Real.norm_of_nonneg (by linarith [qp i])]

lemma slope_bound {a : ℕ → ℝ} (ha : ∀ j, 0 < a j ∧ a j ≤ q j) (i : ℕ) :
    0 ≤ slope a i ∧ slope a i ≤ 2 := by
  refine ⟨Finset.sum_nonneg (fun j _ => (ha j).1.le), ?_⟩
  have h : slope a i ≤ 2 * (1-q (i+1)) := by
    induction i with
    | zero =>
      change (∑ j ∈ Finset.range 1, a j) ≤ _
      rw [Finset.sum_range_one]
      norm_num [q] at *
      exact (ha 0).2
    | succ i ih =>
      rw [slope_succ, qs (i+1)]
      linarith [(ha (i+1)).2]
  linarith [qp (i+1)]

lemma hit_summable {a w : ℕ → ℝ} (ha : ∀ j, 0 < a j ∧ a j ≤ q j) :
    Summable (fun i => dist (hit a w i) (hit a w (i+1))) := by
  apply Summable.of_norm_bounded (qsum.mul_left (3/2))
  intro i
  rw [Real.norm_of_nonneg dist_nonneg, hit_dist]
  have hn := norm_coord (pt 1 (slope a i))
  simp only [pt0, pt1, one_pow] at hn
  have hb := slope_bound ha i
  have h : ‖pt 1 (slope a i)‖ ≤ 3 := by
    nlinarith [mul_nonneg hb.1 (sub_nonneg.mpr hb.2), norm_nonneg (pt 1 (slope a i))]
  calc
    _ ≤ (q i / 2) * 3 := mul_le_mul_of_nonneg_left h (by linarith [qp i])
    _ = _ := by ring

noncomputable def ax (s : ℝ) : ℝ := ‖pt 1 s‖⁻¹
noncomputable def dir (s : ℝ) : Plane := ax s • pt 1 s

lemma pt_ne (s : ℝ) : pt 1 s ≠ 0 := by
  intro h
  have he : (1:ℝ) = 0 := congrArg (fun p : Plane => p 0) h
  norm_num at he

lemma ax_pos (s : ℝ) : 0 < ax s := inv_pos.mpr (norm_pos_iff.mpr (pt_ne s))

lemma dir0 (s : ℝ) : dir s 0 = ax s := by change ax s * 1 = _; ring
lemma dir1 (s : ℝ) : dir s 1 = ax s * s := rfl
lemma dir_norm (s : ℝ) : ‖dir s‖ = 1 := by
  rw [dir, norm_smul, Real.norm_of_nonneg (ax_pos s).le, ax,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (pt_ne s))]

lemma hit_velocity (a w : ℕ → ℝ) (i : ℕ) :
    velocity (hit a w i) (hit a w (i+1)) = dir (slope a i) := by
  rw [velocity, hit_diff, hit_dist, smul_smul, dir, ax]
  congr 1
  field_simp [(qp i).ne', norm_ne_zero_iff.mpr (pt_ne (slope a i))]

noncomputable def mix (s t : ℝ) : ℝ := ax t / (ax s + ax t)

lemma mix_bounds (s t : ℝ) : 0 < mix s t ∧ mix s t < 1 := by
  have hs := ax_pos s
  have ht := ax_pos t
  exact ⟨div_pos ht (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩

lemma reflect (s t : ℝ) :
    let d := s + (t-s) * mix s t
    let N := pt d (-1)
    dir t = dir s - (2 * ⟪dir s,N⟫ / ‖N‖^2) • N := by
  dsimp only
  let d := s + (t-s) * mix s t
  let N := pt d (-1)
  let A := ax s
  let B := ax t
  change dir t = dir s - (2 * ⟪dir s,N⟫ / ‖N‖^2) • N
  have hp : 0 < A+B := add_pos (ax_pos _) (ax_pos _)
  have he : d * (A+B) = A*s+B*t := by
    dsimp [d, mix, A, B]
    field_simp [show ax s + ax t ≠ 0 from hp.ne']
    ring
  have hs := norm_coord (dir s)
  have ht := norm_coord (dir t)
  rw [dir_norm, dir0, dir1] at hs ht
  change 1^2 = A^2+(A*s)^2 at hs
  change 1^2 = B^2+(B*t)^2 at ht
  have hh : (A-B + (A*s-B*t)*d)*(A+B) = 0 := by
    calc
      _ = (A^2-B^2)+(A*s-B*t)*(d*(A+B)) := by ring
      _ = 0 := by rw [he]; nlinarith only [hs, ht]
  have hz : A-B + (A*s-B*t)*d = 0 := (mul_eq_zero.mp hh).resolve_right hp.ne'
  have hn : ‖N‖^2 = d^2+1 := by simpa [N] using norm_coord N
  have hi : ⟪dir s,N⟫ = A*d-A*s := by rw [inner_coord, dir0, dir1]; simp [N, A]; ring
  have hk : 2 * ⟪dir s,N⟫ / ‖N‖^2 = B*t-A*s := by
    rw [hi, hn, div_eq_iff (by positivity : d^2+1 ≠ 0)]
    nlinarith only [he, congrArg (fun x : ℝ => x*d) hz]
  rw [hk]
  apply PiLp.ext
  intro j
  fin_cases j
  · change dir t 0 = dir s 0 - (B*t-A*s)*d
    rw [dir0, dir0]
    change B = A - (B*t-A*s)*d
    linarith only [hz]
  · change B*t = A*s - (B*t-A*s)*(-1)
    ring

end Billiard

open Billiard

theorem OMA.solution : type_of% @OMA.S_mo_203620.main := by
  obtain ⟨a,ha,hb⟩ := coeffs
  let w : ℕ → ℝ := fun j => mix (slope a (j-1)) (slope a j)
  have hw (j : ℕ) : 0 < w j ∧ w j < 1 := mix_bounds _ _
  let f := graph a w
  have hf : ContDiff ℝ ∞ f := graph_smooth ha hw hb
  have hfro := table_frontier hf.continuous
  refine ⟨Billiard.table f, Billiard.level f, Billiard.hit a w,
    table_open hf.continuous, table_connected hf.continuous, table_nonconvex a w (ha 0).1,
    level_smooth hf, ?_, hfro, ?_, ?_, ?_, hit_summable ha, ?_⟩
  · ext p
    change (f (p 0) < p 1) ↔ f (p 0) - p 1 < 0
    exact sub_neg.symm
  · intro p hp
    have hd := (hf.differentiable (by simp) (p 0)).hasDerivAt
    rw [grad hd]
    intro h
    have h1 : (-1:ℝ) = 0 := congrArg (fun z : Plane => z 1) h
    norm_num at h1
  · intro i
    rw [hfro]
    change f (c i) - f (c i) = 0
    exact sub_self _
  · intro i
    exact ⟨hit_ne a w i, chord_inside (fun j => (ha j).1) hw i⟩
  · intro i
    dsimp only
    have hd := graph_derivative a w i
    have hg : gradient (Billiard.level f) (Billiard.hit a w (i+1)) =
        pt (slope a i + a (i+1) * w (i+1)) (-1) := grad hd
    rw [hg, hit_velocity, hit_velocity]
    have he : slope a (i+1) - slope a i = a (i+1) := by rw [slope_succ]; ring
    simpa [he, w] using reflect (slope a i) (slope a (i+1))
