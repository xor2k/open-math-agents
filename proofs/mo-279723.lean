import OMAStatements.S_mo_279723
open scoped ContDiff
open OMA.S_mo_279723 Set

namespace OMA_Helpers

lemma closeLeft {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s < 0, f s = g s) : ∀ s ≤ 0, f s = g s := by
  have e : EqOn f g (Iio 0) := fun _ hs => h _ hs
  simpa only [closure_Iio, EqOn, mem_Iic] using e.closure hf hg

lemma forward (f : V → ℝ) (hf : invariant f) :
    compatible (branches f) ∧ joinSheets (branches f) = f := by
  have hp : ContDiff ℝ ∞ (branches f).1 :=
    hf.1.comp (contDiff_const.prodMk contDiff_id)
  have hn : ContDiff ℝ ∞ (branches f).2 :=
    hf.1.comp (contDiff_const.prodMk contDiff_id.neg)
  constructor
  · refine ⟨hp, hn, closeLeft hp.continuous hn.continuous ?_⟩
    intro s hs
    have e := hf.2.1 (-s) (by linarith) (-1) (-s)
    simpa [branches, div_self (neg_ne_zero.mpr hs.ne), hf.2.2 1 s] using e
  funext x
  obtain ⟨u,v⟩ := x
  simp only [joinSheets, branches]
  split_ifs with h
  · simpa [mul_div_cancel_left₀ _ h.ne'] using (hf.2.1 u h 1 (u*v)).symm
  · refine closeLeft (f := fun t => f (-1, -(t*v))) (g := fun t => f (t,v))
      (hf.1.continuous.comp (by fun_prop)) (hf.1.continuous.comp (by fun_prop)) ?_ u
      (le_of_not_gt h)
    intro t ht
    simpa [mul_div_cancel_left₀ _ ht.ne] using
      (hf.2.1 (-t) (neg_pos.mpr ht) (-1) (-(t*v))).symm

lemma dcompat {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ s ≤ 0, f s = g s) : compatible (deriv f, deriv g) := by
  have e : EqOn f g (Iio 0) := fun _ hs => h _ (le_of_lt hs)
  have a := (contDiff_infty_iff_deriv.mp hf).2
  have b := (contDiff_infty_iff_deriv.mp hg).2
  exact ⟨a,b,closeLeft a.continuous b.continuous (fun _ hs => e.deriv isOpen_Iio hs)⟩

noncomputable def q (x : V) := x.1 * x.2

lemma smoothQ : ContDiff ℝ ∞ q := contDiff_fst.mul contDiff_snd

lemma glueD {p : (ℝ → ℝ) × (ℝ → ℝ)} (h : compatible p) (x : V) :
    HasFDerivAt (joinSheets p)
      (joinSheets (deriv p.1, deriv p.2) x • fderiv ℝ q x) x := by
  have dq := (smoothQ.differentiable (by simp) x).hasFDerivAt
  have a := (h.1.differentiable (by simp) (q x)).hasDerivAt.comp_hasFDerivAt x dq
  have b := (h.2.1.differentiable (by simp) (q x)).hasDerivAt.comp_hasFDerivAt x dq
  rcases lt_trichotomy 0 x.1 with hx|hx|hx
  · rw [show joinSheets (deriv p.1, deriv p.2) x = deriv p.1 (q x) by simp [joinSheets,hx,q]]
    apply a.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    simp [joinSheets, q, show 0 < y.1 from hy]
  · have z : q x ≤ 0 := by simp [q, ← hx]
    have e : joinSheets p x = p.2 (q x) := by simp [joinSheets,q,← hx]
    rw [show joinSheets (deriv p.1, deriv p.2) x = deriv p.2 (q x) by simp [joinSheets,q,← hx]]
    rw [show deriv p.1 (q x) = deriv p.2 (q x) from (dcompat h.1 h.2.1 h.2.2).2.2 _ z] at a
    have l : HasFDerivWithinAt (joinSheets p) (deriv p.2 (q x) • fderiv ℝ q x)
        {y : V | 0 < y.1} x :=
      a.hasFDerivWithinAt.congr (fun y hy => if_pos hy) (e.trans (h.2.2 _ z).symm)
    have r : HasFDerivWithinAt (joinSheets p) (deriv p.2 (q x) • fderiv ℝ q x)
        {y : V | 0 < y.1}ᶜ x :=
      b.hasFDerivWithinAt.congr (fun y hy => if_neg hy) e
    simpa using l.union r
  · rw [show joinSheets (deriv p.1, deriv p.2) x = deriv p.2 (q x) by simp [joinSheets,hx.not_gt,q]]
    apply b.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    simp [joinSheets, q, (show y.1 < 0 from hy).not_gt]

lemma smooth (n : ℕ) {p : (ℝ → ℝ) × (ℝ → ℝ)} (h : compatible p) :
    ContDiff ℝ n (joinSheets p) := by
  have d : ∀ {r}, compatible r → Differentiable ℝ (joinSheets r) :=
    fun hr x => (glueD hr x).differentiableAt
  induction n generalizing p with
  | zero => simpa using (d h).continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨d h, by simp, ?_⟩
    rw [funext fun x => (glueD h x).fderiv]
    exact (ih (dcompat h.1 h.2.1 h.2.2)).smul
      (contDiff_infty.mp (contDiff_infty_iff_fderiv.mp smoothQ).2 n)

lemma vanish {n : ℕ} (g : Fin n → ℝ → ℝ)
    (hg : ∀ i, ContDiff ℝ ∞ (g i) ∧ ∀ t ≤ 0, g i t = 0)
    (a : Fin n → Fin n → ℝ → ℝ) (ha : ∀ i j, Continuous (a i j))
    (he : ∀ i t, deriv (g i) t = ∑ j, a i j t * g j t) :
    ∀ i, g i 1 = 0 := by
  let G := fun t i => g i t
  let D := fun t i => deriv (g i) t
  let A := fun t i j => a i j t
  have hc : Continuous A := continuous_pi fun i => continuous_pi (ha i)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hc.continuousOn
  have cp := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  have bd : ∀ t ∈ Ico (0 : ℝ) 1, ‖D t‖ ≤ (n * C) * ‖G t‖ + 0 := by
    intro t ht
    rw [add_zero]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    dsimp [D]
    rw [he]
    calc
      _ ≤ ∑ j, ‖a i j t * g j t‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, C * ‖G t‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul ((norm_le_pi_norm (A t i) j).trans
          ((norm_le_pi_norm (A t) i).trans (hC t ⟨ht.1,ht.2.le⟩)))
          (norm_le_pi_norm (G t) j) (norm_nonneg _) cp
      _ = _ := by simp [mul_assoc]
  have dz : G 0 = 0 := funext fun i => (hg i).2 0 le_rfl
  have dh : ∀ t, HasDerivAt G (D t) t := fun t => hasDerivAt_pi.mpr fun i =>
    ((hg i).1.differentiable (by simp) t).hasDerivAt
  have hz := norm_le_gronwallBound_of_norm_deriv_right_le
    (show Continuous G from continuous_pi fun i => (hg i).1.continuous).continuousOn
    (fun t _ => (dh t).hasDerivWithinAt) (δ := 0) (by simp [dz]) bd 1 ⟨zero_le_one, le_rfl⟩
  have z : G 1 = 0 := by simpa [gronwallBound_ε0] using hz
  exact fun i => congrFun z i

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_279723.main := by
  refine ⟨forward, ?_, ?_, ?_⟩
  · intro p h
    refine ⟨⟨contDiff_infty.mpr (fun n => smooth n h), ?_, ?_⟩, ?_⟩
    · intro a ha u v
      have e : a * u * (v / a) = u * v := by field_simp
      simp [joinSheets, e, mul_pos_iff_of_pos_left ha]
    · intro u v
      simp only [joinSheets, mul_comm v u]
      split_ifs with hv hu hu
      · rfl
      · exact h.2.2 _ (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hu) hv.le)
      · exact (h.2.2 _ (mul_nonpos_of_nonneg_of_nonpos hu.le (le_of_not_gt hv))).symm
      · rfl
    · ext s <;> simp [branches, joinSheets]
  · intro f hf
    obtain ⟨h,e⟩ := forward f hf
    refine ⟨(branches f).1 + (branches f).2, (branches f).1 * (branches f).2,
      h.1.add h.2.1, h.1.mul h.2.1, ?_⟩
    intro x
    have hx := congrFun e x
    simp only [Pi.add_apply, Pi.mul_apply, ← hx, joinSheets]
    split <;> ring
  · rintro ⟨n,g,hg,gen⟩
    have sys := fun i => gen (deriv (g i)) (contDiff_infty_iff_deriv.mp (hg i).1).2
      (by
        have h := (dcompat (hg i).1 (g := fun _ => 0) contDiff_const (hg i).2).2.2
        simpa using h)
    choose a ha he using sys
    have z := vanish g hg a ha he
    obtain ⟨b,_,hb⟩ := gen expNegInvGlue expNegInvGlue.contDiff
      (fun _ ht => expNegInvGlue.zero_of_nonpos ht)
    exact (expNegInvGlue.pos_of_pos zero_lt_one).ne' (by simpa [z] using hb 1)
