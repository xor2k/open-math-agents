import OMAStatements.S_mo_461106

open Set Metric
open OMA.S_mo_461106

namespace OMA.Polydisc

private theorem polydisc_eq_closedBall (n : ℕ) :
    closedPolydisc n = closedBall (0 : Fin n → ℂ) 1 := by
  ext z
  simp [closedPolydisc, mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)]

private theorem polydisc_compact (n : ℕ) : IsCompact (closedPolydisc n) := by
  rw [polydisc_eq_closedBall]
  exact isCompact_closedBall _ _

private theorem torus_subset (n : ℕ) : torus n ⊆ closedPolydisc n :=
  fun _ hz i => (hz i).le

private theorem torus_closed (n : ℕ) : IsClosed (torus n) := by
  rw [show torus n = ⋂ i : Fin n, {z : Fin n → ℂ | ‖z i‖ = 1} by
    ext z
    simp [torus]]
  exact isClosed_iInter fun i => isClosed_eq (continuous_apply i).norm continuous_const

private noncomputable def peak {n : ℕ} (a : Fin n → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∏ i, (a i + z i)

private theorem peak_mem {n : ℕ} (a : Fin n → ℂ) : peak a ∈ A n := by
  have h : Differentiable ℂ (peak a) := by
    unfold peak
    fun_prop
  exact ⟨h.continuous.continuousOn, h.differentiableOn⟩

private theorem norm_peak_self {n : ℕ} {a : Fin n → ℂ} (ha : a ∈ torus n) :
    ‖peak a a‖ = (∏ _i : Fin n, (2 : ℝ)) := by
  rw [peak, norm_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [← two_mul, norm_mul, ha i]
  norm_num

private theorem norm_add_lt_two {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ ≤ 1)
    (hab : a ≠ b) : ‖a + b‖ < 2 := by
  by_contra! h
  have htriangle := norm_add_le a b
  have hb' : ‖b‖ = 1 := by linarith
  have heq : ‖a + b‖ = ‖a‖ + ‖b‖ := by linarith
  apply hab
  simpa [ha, hb'] using (norm_add_eq_iff_real.mp heq)

private theorem norm_peak_lt {n : ℕ} {a z : Fin n → ℂ} (ha : a ∈ torus n)
    (hz : z ∈ closedPolydisc n) (hne : a ≠ z) : ‖peak a z‖ < ‖peak a a‖ := by
  classical
  rw [norm_peak_self ha, peak, norm_prod]
  by_cases hzero : ∃ i, ‖a i + z i‖ = 0
  · obtain ⟨i, hi⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
    exact Finset.prod_pos (fun _ _ => by norm_num)
  · have hpos (i : Fin n) : 0 < ‖a i + z i‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm (fun hi => hzero ⟨i, hi⟩))
    have hle (i : Fin n) : ‖a i + z i‖ ≤ 2 := by
      calc
        ‖a i + z i‖ ≤ ‖a i‖ + ‖z i‖ := norm_add_le _ _
        _ ≤ 2 := by linarith [ha i, hz i]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ z i := by
      by_contra! h
      exact hne (funext h)
    exact Finset.prod_lt_prod (fun j _ => hpos j) (fun j _ => hle j)
      ⟨i, Finset.mem_univ i, norm_add_lt_two (ha i) (hz i) hi⟩

private theorem mem_of_closed_boundary {n : ℕ} {E : Set (Fin n → ℂ)}
    (hclosed : IsClosed E) (hE : IsBoundary n E) : torus n ⊆ E := by
  intro a ha
  have haD := torus_subset n ha
  have hbound := hE.2 (peak a) (peak_mem a) a haD
  have hpos : 0 < ‖peak a a‖ := by
    rw [norm_peak_self ha]
    exact Finset.prod_pos (fun _ _ => by norm_num)
  have hnonempty : E.Nonempty := by
    by_contra! hemp
    have hle : ‖peak a a‖ ≤ 0 := by
      simpa only [hemp, image_empty, Real.sSup_empty] using hbound
    exact hpos.not_ge hle
  have hcompact := (polydisc_compact n).of_isClosed_subset hclosed hE.1
  obtain ⟨z, hz, hmax⟩ := hcompact.exists_isMaxOn hnonempty
    ((peak_mem a).1.norm.mono hE.1)
  have hle : ‖peak a a‖ ≤ ‖peak a z‖ :=
    hbound.trans (csSup_le (hnonempty.image _) (by
      rintro _ ⟨w, hw, rfl⟩
      exact hmax hw))
  by_contra h
  exact (norm_peak_lt ha (hE.1 hz) (fun heq => h (heq ▸ hz))).not_ge hle

private theorem contract_mem_interior {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z : Fin n → ℂ} (hz : z ∈ closedPolydisc n) :
    r • z ∈ interior (closedPolydisc n) := by
  rw [polydisc_eq_closedBall] at hz ⊢
  apply ball_subset_interior_closedBall
  rw [mem_closedBall, dist_zero_right] at hz
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
  exact (mul_le_of_le_one_right hr0 hz).trans_lt hr1

private theorem update_mem_polydisc {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ closedPolydisc n)
    (k : Fin n) {u : ℂ} (hu : ‖u‖ ≤ 1) : Function.update z k u ∈ closedPolydisc n := by
  intro i
  by_cases hi : i = k
  · subst i
    simpa only [Function.update_self] using hu
  · simpa only [Function.update_of_ne hi] using hz i

-- adapted from `blaschkeCoordinateSlice_boundary_step` in proofs/erdos-1039.lean
private theorem coordinate_boundary_step {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : f ∈ A n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z : Fin n → ℂ} (hz : z ∈ closedPolydisc n) (k : Fin n) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ‖f (r • z)‖ ≤ ‖f (r • Function.update z k u)‖ := by
  let line : ℂ → (Fin n → ℂ) := fun u => r • Function.update z k u
  have hupdate : Differentiable ℂ (fun u : ℂ => Function.update z k u) := by
    apply differentiable_pi.mpr
    intro i
    by_cases hi : i = k
    · subst i
      simp only [Function.update_self]
      fun_prop
    · simp only [Function.update_of_ne hi]
      fun_prop
  have hline : Differentiable ℂ line := hupdate.const_smul r
  have hclosure : closure (ball (0 : ℂ) 1) = closedBall 0 1 :=
    closure_ball _ one_ne_zero
  have hmaps : MapsTo line (closure (ball (0 : ℂ) 1)) (interior (closedPolydisc n)) := by
    rw [hclosure]
    intro u hu
    rw [mem_closedBall, dist_zero_right] at hu
    exact contract_mem_interior hr0 hr1 (update_mem_polydisc hz k hu)
  have hdiff : DiffContOnCl ℂ (f ∘ line) (ball (0 : ℂ) 1) :=
    (hf.2.comp hline.differentiableOn hmaps).diffContOnCl
  obtain ⟨u, hu, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    isBounded_ball ⟨0, mem_ball_self zero_lt_one⟩ hdiff
  rw [frontier_ball _ one_ne_zero, mem_sphere, dist_zero_right] at hu
  have hzk : z k ∈ closure (ball (0 : ℂ) 1) := by
    rw [hclosure, mem_closedBall, dist_zero_right]
    exact hz k
  have hle : ‖f (line (z k))‖ ≤ ‖f (line u)‖ := hmax hzk
  exact ⟨u, hu, by simpa only [line, Function.update_eq_self] using hle⟩

-- adapted from `blaschkeOffDiagProduct_boundary_iteration` in proofs/erdos-1039.lean
private theorem contract_le_on_torus {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : f ∈ A n)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : Fin n → ℂ} (hz : z ∈ closedPolydisc n) :
    ∃ w ∈ torus n, ‖f (r • z)‖ ≤ ‖f (r • w)‖ := by
  have iterate (s : Finset (Fin n)) :
      ∃ w ∈ closedPolydisc n, (∀ i ∈ s, ‖w i‖ = 1) ∧ ‖f (r • z)‖ ≤ ‖f (r • w)‖ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨z, hz, by simp, le_rfl⟩
    | @insert k s hks ih =>
      obtain ⟨w, hw, hws, hzw⟩ := ih
      obtain ⟨u, hu, hstep⟩ := coordinate_boundary_step hf hr0 hr1 hw k
      refine ⟨Function.update w k u, update_mem_polydisc hw k hu.le, ?_, hzw.trans hstep⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simpa only [Function.update_self] using hu
      · have hik : i ≠ k := fun heq => hks (heq ▸ his)
        simpa only [Function.update_of_ne hik] using hws i his
  obtain ⟨w, _, hw, hzw⟩ := iterate Finset.univ
  exact ⟨w, fun i => hw i (Finset.mem_univ i), hzw⟩

private theorem torus_boundary (n : ℕ) : IsBoundary n (torus n) := by
  refine ⟨torus_subset n, ?_⟩
  intro f hf z hz
  have hcompact := polydisc_compact n
  have hbdd := (hcompact.of_isClosed_subset (torus_closed n) (torus_subset n)).bddAbove_image
    (hf.1.norm.mono (torus_subset n))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hf.1.norm) (ε / 2) (by positivity)
  obtain ⟨r, hr, hr1⟩ := exists_between
    (show max 0 (1 - δ) < 1 from max_lt zero_lt_one (by linarith))
  have hr0 : 0 ≤ r := (le_max_left _ _).trans hr.le
  have hrδ : 1 - r < δ := by linarith [(le_max_right 0 (1 - δ)).trans_lt hr]
  have hnear (x : Fin n → ℂ) (hx : x ∈ closedPolydisc n) :
      |‖f x‖ - ‖f (r • x)‖| < ε / 2 := by
    rw [← Real.dist_eq]
    refine hclose x hx _ (interior_subset (contract_mem_interior hr0 hr1 hx)) ?_
    have hxnorm : ‖x‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr hx
    calc
      dist x (r • x) = ‖(1 - r) • x‖ := by rw [dist_eq_norm, sub_smul, one_smul]
      _ = (1 - r) * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr1.le)]
      _ ≤ 1 - r := mul_le_of_le_one_right (sub_nonneg.mpr hr1.le) hxnorm
      _ < δ := hrδ
  obtain ⟨w, hw, hzw⟩ := contract_le_on_torus hf hr0 hr1 hz
  have hwsup := le_csSup hbdd (mem_image_of_mem (fun x => ‖f x‖) hw)
  linarith [(abs_lt.mp (hnear z hz)).2, (abs_lt.mp (hnear w (torus_subset n hw))).1]

end OMA.Polydisc

theorem OMA.solution : type_of% @OMA.S_mo_461106.main := by
  intro n
  apply le_antisymm
  · exact Set.sInter_subset_of_mem ⟨OMA.Polydisc.torus_closed n, OMA.Polydisc.torus_boundary n⟩
  · exact Set.subset_sInter fun _ h => OMA.Polydisc.mem_of_closed_boundary h.1 h.2
