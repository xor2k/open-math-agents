import OMAStatements.S_mo_120602

open Set
open scoped BigOperators

namespace OMA.S_mo_120602

private theorem strength_nonneg (w : ℝ) : 0 ≤ strength w := by
  unfold strength
  have h : Real.exp 0 ≤ Real.exp |w| := Real.exp_le_exp.mpr (abs_nonneg w)
  rw [Real.exp_zero] at h
  linarith

private def den (a v z : ℝ) : ℝ := 1 + a * (1 - v) * (1 - z)

private theorem den_one {a v z : ℝ} (ha : 0 ≤ a) (hv : v ≤ 1) (hz : z ≤ 1) :
    1 ≤ den a v z :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hv)) (sub_nonneg.mpr hz))

private theorem factor_one {a v z : ℝ} (ha : 0 ≤ a) (hv : v ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (0 : ℝ) 1) : 1 ≤ factor a v z := by
  change 1 ≤ 1 + a * z / den a v z
  exact le_add_of_nonneg_right
    (div_nonneg (mul_nonneg ha hz.1) (by linarith [den_one ha hv.2 hz.2]))

private theorem factor_diff {a v z V Z δ : ℝ} (ha : 0 ≤ a)
    (hv : v ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (hV : V ∈ Icc (0 : ℝ) 1) (hZ : Z ∈ Icc (0 : ℝ) 1)
    (hvV : v ≤ V) (hzZ : z ≤ Z) (hdv : V - v ≤ δ) (hdz : Z - z ≤ δ) :
    0 ≤ factor a V Z - factor a v z ∧
      factor a V Z - factor a v z ≤ (a + 2 * a^2) * δ := by
  let d := den a v z
  let D := den a V Z
  have hd : 1 ≤ d := den_one ha hv.2 hz.2
  have hD : 1 ≤ D := den_one ha hV.2 hZ.2
  have hd' : 0 < d := by linarith
  have hD' : 0 < D := by linarith
  have hdd : 1 ≤ D * d := by
    simpa using mul_le_mul hD hd (by norm_num : (0 : ℝ) ≤ 1) hD'.le
  have he : d - D = a * ((V - v) * (1 - z) + (1 - V) * (Z - z)) := by
    dsimp [d, D, den]
    ring
  have h0 : 0 ≤ d - D := by
    rw [he]
    exact mul_nonneg ha (add_nonneg
      (mul_nonneg (sub_nonneg.mpr hvV) (sub_nonneg.mpr hz.2))
      (mul_nonneg (sub_nonneg.mpr hV.2) (sub_nonneg.mpr hzZ)))
  have h1 : d - D ≤ a * (2 * δ) := by
    rw [he]
    apply mul_le_mul_of_nonneg_left _ ha
    calc
      _ ≤ (V - v) * 1 + 1 * (Z - z) := add_le_add
        (mul_le_mul_of_nonneg_left (by linarith [hz.1]) (sub_nonneg.mpr hvV))
        (mul_le_mul_of_nonneg_right (by linarith [hV.1]) (sub_nonneg.mpr hzZ))
      _ ≤ 2 * δ := by linarith
  have he' : factor a V Z - factor a v z =
      a * (Z - z) / D + (a * z * (d - D)) / (D * d) := by
    change (1 + a * Z / D) - (1 + a * z / d) = _
    field_simp [hD'.ne', hd'.ne']
    ring
  rw [he']
  have hz0 := mul_nonneg ha hz.1
  have hx0 := mul_nonneg ha (sub_nonneg.mpr hzZ)
  constructor
  · exact add_nonneg (div_nonneg hx0 hD'.le)
      (div_nonneg (mul_nonneg hz0 h0) (mul_nonneg hD'.le hd'.le))
  · calc
      _ ≤ a * (Z - z) + a * z * (d - D) :=
        add_le_add (div_le_self hx0 hD) (div_le_self (mul_nonneg hz0 h0) hdd)
      _ ≤ a * δ + a * (a * (2 * δ)) := by
        apply add_le_add (mul_le_mul_of_nonneg_left hdz ha)
        apply mul_le_mul (by simpa using mul_le_mul_of_nonneg_left hz.2 ha) h1 h0 ha
      _ = _ := by ring

private theorem log_diff {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    0 ≤ Real.log y - Real.log x ∧ Real.log y - Real.log x ≤ y - x := by
  have hx' : 0 < x := by linarith
  have hy' := hx'.trans_le hxy
  refine ⟨sub_nonneg.mpr (Real.log_le_log hx' hxy), ?_⟩
  rw [← Real.log_div hy'.ne' hx'.ne']
  calc
    _ ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy' hx')
    _ = (y - x) / x := by rw [sub_div, div_self hx'.ne']
    _ ≤ y - x := div_le_self (sub_nonneg.mpr hxy) hx

private theorem sigmoid_bound {x y : ℝ} (hxy : x ≤ y) :
    Real.sigmoid y - Real.sigmoid x ≤ (y - x) / 4 := by
  have hderiv : ∀ t ∈ Icc x y, HasDerivWithinAt Real.sigmoid
      (Real.sigmoid t * (1 - Real.sigmoid t)) (Icc x y) t :=
    fun t _ => (Real.hasDerivAt_sigmoid t).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico x y, ‖Real.sigmoid t * (1 - Real.sigmoid t)‖ ≤ (1 / 4 : ℝ) := by
    intro t _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sigmoid_nonneg t)
      (sub_nonneg.mpr (Real.sigmoid_le_one t)))]
    nlinarith [sq_nonneg (Real.sigmoid t - 1 / 2)]
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound y ⟨hxy, le_rfl⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.sigmoid_le hxy))] at h
  linarith

private noncomputable def term {n : ℕ} (w : Fin n → Fin n → ℝ) (c : Site n)
    (j : Fin n) (u : State n) : ℝ :=
  factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j))

private theorem coord_box {n : ℕ} {u : State n} (hu : u ∈ box n) (c : Site n) :
    u c ∈ Icc (0 : ℝ) 1 := ⟨hu.1 c, hu.2 c⟩

private theorem term_one {n : ℕ} (w : Fin n → Fin n → ℝ) (c : Site n)
    (j : Fin n) {u : State n} (hu : u ∈ box n) : 1 ≤ term w c j u :=
  factor_one (strength_nonneg _) (coord_box hu _) (coord_box hu _)

private noncomputable def score {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    (c : Site n) (u : State n) : ℝ := bias w θ c + ∑ j, Real.log (term w c j u)

private theorem step_sigmoid {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {u : State n} (hu : u ∈ box n) (c : Site n) :
    step w θ u c = Real.sigmoid (score w θ c u) := by
  have ht (j : Fin n) : 0 < term w c j u := zero_lt_one.trans_le (term_one w c j hu)
  have hp : 0 < ∏ j, term w c j u := Finset.prod_pos fun j _ => ht j
  change (1 + Real.exp (-bias w θ c) / (∏ j, term w c j u))⁻¹ = _
  rw [Real.sigmoid_def, score, ← Real.log_prod (fun j _ => (ht j).ne'),
    neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hp, div_eq_mul_inv]

private theorem score_diff {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {u v : State n} (hu : u ∈ box n) (hv : v ∈ box n) (huv : u ≤ v)
    {δ : ℝ} (hδ : ∀ c, v c - u c ≤ δ) (c : Site n) :
    0 ≤ score w θ c v - score w θ c u ∧
      score w θ c v - score w θ c u ≤ (∑ j, (strength (w c.1 j) +
        2 * strength (w c.1 j)^2)) * δ := by
  have hterm (j : Fin n) :
      0 ≤ Real.log (term w c j v) - Real.log (term w c j u) ∧
      Real.log (term w c j v) - Real.log (term w c j u) ≤
        (strength (w c.1 j) + 2 * strength (w c.1 j)^2) * δ := by
    have h := factor_diff (strength_nonneg (w c.1 j))
      (coord_box hu (c.1, !c.2)) (coord_box hu (neighbor w c j))
      (coord_box hv (c.1, !c.2)) (coord_box hv (neighbor w c j))
      (huv _) (huv _) (hδ _) (hδ _)
    have hl := log_diff (term_one w c j hu) (sub_nonneg.mp h.1)
    exact ⟨hl.1, hl.2.trans h.2⟩
  simp only [score, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact ⟨Finset.sum_nonneg (fun j _ => (hterm j).1), Finset.sum_le_sum (fun j _ => (hterm j).2)⟩

private theorem step_box {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    MapsTo (step w θ) (box n) (box n) := by
  intro u hu
  have hc (c : Site n) := step_sigmoid w θ hu c
  exact ⟨fun c => (hc c).symm ▸ Real.sigmoid_nonneg _, fun c => (hc c).symm ▸ Real.sigmoid_le_one _⟩

private theorem step_mono {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    MonotoneOn (step w θ) (box n) := by
  intro u hu v hv huv c
  have hδ (j : Site n) : v j - u j ≤ 1 := by linarith [(coord_box hu j).1, (coord_box hv j).2]
  rw [step_sigmoid w θ hu, step_sigmoid w θ hv]
  exact Real.sigmoid_le (sub_nonneg.mp (score_diff w θ hu hv huv hδ c).1)

private theorem step_cont {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    ContinuousOn (step w θ) (box n) := by
  apply continuousOn_pi.mpr
  intro c
  have ht (j : Fin n) : ContinuousOn (term w c j) (box n) := by
    unfold term factor
    apply continuousOn_const.add
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro u hu
      exact ne_of_gt (zero_lt_one.trans_le (den_one (strength_nonneg (w c.1 j))
        (coord_box hu (c.1, !c.2)).2 (coord_box hu (neighbor w c j)).2))
  have hs : ContinuousOn (score w θ c) (box n) := by
    apply continuousOn_const.add
    apply continuousOn_finsetSum
    intro j _
    exact (ht j).log (fun u hu => ne_of_gt (zero_lt_one.trans_le (term_one w c j hu)))
  exact (continuous_sigmoid.comp_continuousOn hs).congr (fun u hu => step_sigmoid w θ hu c)

private theorem step_diff {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {u v : State n} (hu : u ∈ box n) (hv : v ∈ box n) (huv : u ≤ v)
    {δ : ℝ} (hδ : ∀ c, v c - u c ≤ δ) (c : Site n) :
    step w θ v c - step w θ u c ≤ rowSlope w c.1 * δ := by
  rw [step_sigmoid w θ hu, step_sigmoid w θ hv]
  obtain ⟨h, h'⟩ := score_diff w θ hu hv huv hδ c
  calc
    _ ≤ (score w θ c v - score w θ c u) / 4 := sigmoid_bound (sub_nonneg.mp h)
    _ ≤ _ := by rw [rowSlope, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h' (by norm_num)

private theorem least_fixed {n : ℕ} (F : State n → State n)
    (hF : MapsTo F (box n) (box n)) (hm : MonotoneOn F (box n)) :
    ∃ p ∈ box n, F p = p ∧ ∀ v ∈ box n, F v = v → p ≤ v := by
  let A := {u | u ∈ box n ∧ F u ≤ u}
  have htop : (1 : State n) ∈ box n := ⟨zero_le_one, le_rfl⟩
  have h1 : (1 : State n) ∈ A := ⟨htop, (hF htop).2⟩
  let B (c : Site n) := (fun u : State n => u c) '' A
  have hb (c : Site n) : BddBelow (B c) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (coord_box hu.1 c).1
  have hb1 (c : Site n) : (1 : ℝ) ∈ B c := ⟨1, h1, rfl⟩
  let p : State n := fun c => sInf (B c)
  have hp : p ∈ box n := by
    refine ⟨fun c => le_csInf ⟨1, hb1 c⟩ ?_, fun c => csInf_le (hb c) (hb1 c)⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (coord_box hu.1 c).1
  have hleast (u : State n) (hu : u ∈ A) : p ≤ u :=
    fun c => csInf_le (hb c) ⟨u, hu, rfl⟩
  have hpre : F p ≤ p := by
    intro c
    apply le_csInf ⟨1, hb1 c⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (hm hp hu.1 (hleast u hu) c).trans (hu.2 c)
  have hfpp : F p ∈ A := ⟨hF hp, hm (hF hp) hp hpre⟩
  exact ⟨p, hp, le_antisymm hpre (hleast _ hfpp), fun v hv hfix => hleast v ⟨hv, hfix.le⟩⟩

private theorem positive_certificate {n : ℕ} (F : State n → State n)
    (hc : ContinuousOn F (box n)) {p : State n} (hp : p ∈ box n) (hfix : F p = p)
    (hleast : ∀ v ∈ box n, F v = v → p ≤ v)
    {ε : ℝ} (hε : 0 < ε) : ∃ κ > 0, certificate F ε κ := by
  let A : Set (State n) := {z ∈ box n | z ≤ F z}
  let B : Set (State n) := ⋃ c : Site n, {z | ε ≤ p c - z c}
  let K := A ∩ B
  let gain (z : State n) := ∑ c, (F z c - z c)
  have hcA : IsClosed A := isClosed_Icc.isClosed_le continuousOn_id hc
  have hcB : IsClosed B := isClosed_iUnion_of_finite fun c =>
    isClosed_le continuous_const (continuous_const.sub (continuous_apply c))
  have hsub : K ⊆ box n := fun _ hz => hz.1.1
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset (hcA.inter hcB) hsub
  have hcg : ContinuousOn gain K := by
    apply ContinuousOn.mono _ hsub
    apply continuousOn_finsetSum
    intro c _
    exact ((continuous_apply c).comp_continuousOn hc).sub (continuous_apply c).continuousOn
  have hpos (z : State n) (hz : z ∈ K) : 0 < gain z := by
    have hnon : ∀ c, 0 ≤ F z c - z c := fun c => sub_nonneg.mpr (hz.1.2 c)
    by_contra! h
    -- A vanishing sum forces each nonnegative summand to vanish (adapted from `OMA.solution` in mo-164034.lean).
    have hzero : (∑ c, (F z c - z c)) = 0 :=
      le_antisymm h (Finset.sum_nonneg fun c _ => hnon c)
    have hfixed : F z = z := by
      funext c
      exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => hnon j)).mp hzero c (Finset.mem_univ c))
    obtain ⟨c, hzbad⟩ := mem_iUnion.mp hz.2
    have hbad : ε ≤ p c - z c := hzbad
    linarith [hleast z hz.1.1 hfixed c]
  by_cases he : K.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hk.exists_isMinOn he hcg
    refine ⟨gain z, hpos z hz, ?_⟩
    intro u hu huF hbad
    obtain ⟨c, hc⟩ := hbad p hp hfix
    exact hmin (show u ∈ K from ⟨⟨hu, huF⟩, mem_iUnion.mpr ⟨c, hc⟩⟩)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro u hu huF hbad
    obtain ⟨c, hc⟩ := hbad p hp hfix
    exact (he ⟨u, ⟨⟨hu, huF⟩, mem_iUnion.mpr ⟨c, hc⟩⟩⟩).elim

private def visit {n : ℕ} (F : State n → State n) (u : State n) (i : Fin n) :
    State n := fun c => if c.1 = i then F u c else u c

private def admissible {n : ℕ} (F : State n → State n) (p u : State n) : Prop :=
  u ∈ box n ∧ u ≤ F u ∧ u ≤ p

private theorem visit_props {n : ℕ} {F : State n → State n}
    (hm : MonotoneOn F (box n)) {p u : State n} (hp : p ∈ box n) (hfix : F p = p)
    (hu : admissible F p u) (i : Fin n) :
    admissible F p (visit F u i) ∧ u ≤ visit F u i := by
  have hle : u ≤ visit F u i := by
    intro c
    by_cases h : c.1 = i
    · simpa [visit, h] using hu.2.1 c
    · simp [visit, h]
  have hFle : F u ≤ p := hfix ▸ hm hu.1 hp hu.2.2
  have hvle : visit F u i ≤ p := by
    intro c
    by_cases h : c.1 = i
    · simpa [visit, h] using hFle c
    · simpa [visit, h] using hu.2.2 c
  have hvbox : visit F u i ∈ box n := ⟨hu.1.1.trans hle, hvle.trans hp.2⟩
  have hvF : visit F u i ≤ F u := by
    intro c
    by_cases h : c.1 = i
    · simp [visit, h]
    · simpa [visit, h] using hu.2.1 c
  exact ⟨⟨hvbox, hvF.trans (hm hu.1 hvbox hle), hvle⟩, hle⟩

private theorem fold_props {n : ℕ} {F : State n → State n}
    (hm : MonotoneOn F (box n)) {p : State n} (hp : p ∈ box n) (hfix : F p = p)
    (xs : List (Fin n)) {u : State n} (hu : admissible F p u) :
    admissible F p (xs.foldl (visit F) u) ∧ u ≤ xs.foldl (visit F) u ∧
      ∀ c : Site n, c.1 ∈ xs → F u c ≤ xs.foldl (visit F) u c := by
  induction xs generalizing u with
  | nil => simp [hu]
  | cons i xs ih =>
    obtain ⟨hv, huv⟩ := visit_props hm hp hfix hu i
    obtain ⟨hw, hvw, hcover⟩ := ih hv
    refine ⟨hw, huv.trans hvw, ?_⟩
    intro c hc
    rw [List.mem_cons] at hc
    rcases hc with he | he
    · simpa [visit, he] using hvw c
    · exact (hm hu.1 hv.1 huv c).trans (hcover c he)

private theorem sweep_props {n : ℕ} {F : State n → State n}
    (hm : MonotoneOn F (box n)) {p u : State n} (hp : p ∈ box n) (hfix : F p = p)
    (hu : admissible F p u) :
    admissible F p (sweep F u) ∧ u ≤ sweep F u ∧ F u ≤ sweep F u := by
  obtain ⟨h1, h2, h3⟩ := fold_props hm hp hfix (List.finRange n) hu
  exact ⟨h1, h2, fun c => h3 c (List.mem_finRange c.1)⟩

end OMA.S_mo_120602

open OMA.S_mo_120602

theorem OMA.solution : type_of% @OMA.S_mo_120602.main := by
  intro n w θ
  let F := step w θ
  change ∃ p ∈ box n, F p = p ∧ (∀ v ∈ box n, F v = v → p ≤ v) ∧ _
  have hm := step_mono w θ
  obtain ⟨p, hp, hfix, hleast⟩ := least_fixed F (step_box w θ) hm
  let u (k : ℕ) : State n := (sweep F)^[k] 0
  have hsucc (k : ℕ) : u (k + 1) = sweep F (u k) := Function.iterate_succ_apply' _ _ _
  have hu (k : ℕ) : admissible F p (u k) := by
    induction k with
    | zero =>
      have h0 : (0 : State n) ∈ box n := ⟨le_rfl, zero_le_one⟩
      exact ⟨h0, (step_box w θ h0).1, hp.1⟩
    | succ k ih =>
      rw [hsucc]
      exact (sweep_props hm hp hfix ih).1
  have hround (k : ℕ) : u k ≤ u (k + 1) ∧ F (u k) ≤ u (k + 1) := by
    rw [hsucc]
    exact (sweep_props hm hp hfix (hu k)).2
  refine ⟨p, hp, hfix, hleast, fun k => (hu k).2.2,
    fun ε hε => positive_certificate F (step_cont w θ) hp hfix hleast hε, ?_, ?_⟩
  · intro ε κ _ _ hcert k hk c
    by_contra! hgap
    have hbudget (l : ℕ) (hbad : ∃ j, ε ≤ p j - u l j) :
        (l : ℝ) * κ ≤ ∑ j, u l j := by
      induction l with
      | zero => simp [u]
      | succ l ih =>
        obtain ⟨j, hj⟩ := hbad
        have hbad' : ∃ j, ε ≤ p j - u l j :=
          ⟨j, hj.trans (sub_le_sub_left ((hround l).1 j) _)⟩
        have hgain := hcert (u l) (hu l).1 (hu l).2.1 (by
          intro v hv hvfix
          obtain ⟨i, hi⟩ := hbad'
          exact ⟨i, hi.trans (sub_le_sub_right (hleast v hv hvfix i) _)⟩)
        have hinc : κ ≤ (∑ j, u (l + 1) j) - ∑ j, u l j := by
          rw [← Finset.sum_sub_distrib]
          exact hgain.trans (Finset.sum_le_sum fun j _ =>
            sub_le_sub_right ((hround l).2 j) _)
        rw [Nat.cast_succ, add_mul, one_mul]
        linarith [ih hbad']
    have hcap : (∑ j, u k j) ≤ 2 * (n : ℝ) := by
      calc
        _ ≤ ∑ _j : Site n, (1 : ℝ) := Finset.sum_le_sum fun j _ => (coord_box (hu k).1 j).2
        _ = _ := by simp [Fintype.card_prod]; ring
    exact (not_le_of_gt hk) ((hbudget k ⟨c, hgap⟩).trans hcap)
  · intro q hq _ hrow k
    have hbound : ∀ c, p c - u k c ≤ q ^ k := by
      induction k with
      | zero =>
        intro c
        simpa [u] using (coord_box hp c).2
      | succ k ih =>
        intro c
        calc
          p c - u (k + 1) c ≤ p c - F (u k) c := sub_le_sub_left ((hround k).2 c) _
          _ = F p c - F (u k) c := by rw [hfix]
          _ ≤ rowSlope w c.1 * q ^ k := step_diff w θ (hu k).1 hp (hu k).2.2 ih c
          _ ≤ q ^ k.succ := by
            rw [pow_succ']
            exact mul_le_mul_of_nonneg_right (hrow c.1) (pow_nonneg hq _)
    exact hbound
