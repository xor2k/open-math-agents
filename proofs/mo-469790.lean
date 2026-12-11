import OMAStatements.S_mo_469790

open Set Filter OMA.S_mo_469790
open scoped ContDiff Topology

namespace OMA.S_mo_469790_sol

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
variable {g : Coefficients n M} {T : ℝ} {u : ℝ → M → ℝ}

private lemma shift_positiveHeat
    (hu : PositiveHeat g 0 T u) {ε : ℝ} (hε : ε ∈ Ioo 0 T) :
    SmoothInitialHeat g (T - ε) (fun s x => u (s + ε) x) := by
  refine ⟨-ε, neg_lt_zero.mpr hε.1, ?_, ?_⟩
  · intro x t ht
    have ht' : t + ε ∈ Ioo 0 T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hpos, hderiv⟩ := hu.1 x (t + ε) ht'
    refine ⟨hpos, ?_⟩
    change deriv (fun s => u (s + ε) x) t = laplace g u x (t + ε)
    exact (deriv_comp_add_const (f := fun s => u s x) (a := ε) (x := t)).trans hderiv
  · intro x
    refine (hu.2 x).comp (f := fun p : ℝ × Coordinates n => (p.1 + ε, p.2)) ?_ ?_
    · exact ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
    · intro p hp
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩

private lemma slice_contDiffOn
    (hu : PositiveHeat g 0 T u) {ε : ℝ} (hε : ε ∈ Ioo 0 T) (x : M) :
    ContDiffOn ℝ ∞ (chartValue (n := n) u x ε) (chartAt (Coordinates n) x).target := by
  refine (hu.2 x).comp (f := fun z : Coordinates n => (ε, z)) ?_ ?_
  · exact (contDiff_const.prodMk contDiff_id).contDiffOn
  · intro z hz
    exact ⟨hε, hz⟩

private lemma tendsto_sub_nhdsGT (t : ℝ) :
    Tendsto (fun ε : ℝ => t - ε) (𝓝[>] 0) (𝓝 t) := by
  have h : Tendsto (fun ε : ℝ => t - ε) (𝓝 0) (𝓝 (t - 0)) :=
    tendsto_const_nhds.sub tendsto_id
  rw [sub_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

private lemma chartValue_shift_sub
    (F : ℝ → M → ℝ) (x : M) (t ε : ℝ) :
    chartValue (n := n) (fun s y => F (s + ε) y) x (t - ε) =
      chartValue (n := n) F x t := by
  ext z
  simp only [chartValue, sub_add_cancel]

private lemma liYau_transfer
    (hu : PositiveHeat g 0 T u)
    (potential : ℝ → ℝ) (α : ℝ) (bound : ℝ → ℝ)
    (hbound : ContinuousOn bound (Ioi 0))
    (h_est : ∀ T' w, SmoothInitialHeat g T' w → ∀ x t, t ∈ Ioo 0 T' →
      liYauQuantity g potential α w x t t ≤ bound t)
    (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    liYauQuantity g potential α u x t t ≤ bound t := by
  have hsub := tendsto_sub_nhdsGT t
  have hL : Tendsto (fun ε : ℝ =>
      (t - ε) * (gradientNormSq g (fun s y => potential (u s y)) x t -
        α * deriv (fun s => potential (u s x)) t))
      (𝓝[>] 0) (𝓝 (liYauQuantity g potential α u x t t)) :=
    hsub.mul tendsto_const_nhds
  have hR : Tendsto (fun ε : ℝ => bound (t - ε)) (𝓝[>] 0) (𝓝 (bound t)) :=
    (hbound.continuousAt (isOpen_Ioi.mem_nhds ht.1)).tendsto.comp hsub
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [Ioo_mem_nhdsGT ht.1] with ε hε
  have hεT : ε ∈ Ioo 0 T := ⟨hε.1, hε.2.trans ht.2⟩
  have hsub_mem : t - ε ∈ Ioo 0 (T - ε) := ⟨by linarith [hε.2], by linarith [ht.2]⟩
  have hle := h_est (T - ε) (fun s y => u (s + ε) y)
    (shift_positiveHeat hu hεT) x (t - ε) hsub_mem
  have hgrad : gradientNormSq g (fun s y => potential (u (s + ε) y)) x (t - ε) =
      gradientNormSq g (fun s y => potential (u s y)) x t := by
    simp only [gradientNormSq, chartValue_shift_sub (fun s y => potential (u s y))]
  have hderiv : deriv (fun s => potential (u (s + ε) x)) (t - ε) =
      deriv (fun s => potential (u s x)) t := by
    simpa only [sub_add_cancel] using
      (deriv_comp_add_const (f := fun s => potential (u s x)) (a := ε) (x := t - ε))
  simpa only [liYauQuantity, hgrad, hderiv] using hle

private lemma hamilton_transfer
    (hu : PositiveHeat g 0 T u)
    (correction : ℝ → ℝ → ℝ)
    (hcorr : ∀ value > 0, ContinuousOn (fun s => correction s value) (Ioi 0))
    (h_est : ∀ T' w, SmoothInitialHeat g T' w → ∀ x t, t ∈ Ioo 0 T' → ∀ v,
      0 ≤ hamiltonQuantity g correction w x t t v)
    (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) (v : Coordinates n) :
    0 ≤ hamiltonQuantity g correction u x t t v := by
  have hpos : 0 < u t x := (hu.1 x t ht).1
  have hsub := tendsto_sub_nhdsGT t
  have hcorr_tend : Tendsto (fun ε : ℝ => correction (t - ε) (u t x))
      (𝓝[>] 0) (𝓝 (correction t (u t x))) :=
    ((hcorr (u t x) hpos).continuousAt (isOpen_Ioi.mem_nhds ht.1)).tendsto.comp hsub
  have hL : Tendsto (fun ε : ℝ =>
      ∑ i, ∑ j, v i * v j *
        (hessian g u x t i j -
          partialIn (chartValue (n := n) u x t) i (center (n := n) x) *
            partialIn (chartValue (n := n) u x t) j (center (n := n) x) / u t x +
          correction (t - ε) (u t x) * g x (center (n := n) x) i j))
      (𝓝[>] 0) (𝓝 (hamiltonQuantity g correction u x t t v)) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact tendsto_const_nhds.mul (tendsto_const_nhds.add (hcorr_tend.mul tendsto_const_nhds))
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hL ?_
  filter_upwards [Ioo_mem_nhdsGT ht.1] with ε hε
  have hεT : ε ∈ Ioo 0 T := ⟨hε.1, hε.2.trans ht.2⟩
  have hsub_mem : t - ε ∈ Ioo 0 (T - ε) := ⟨by linarith [hε.2], by linarith [ht.2]⟩
  have hle := h_est (T - ε) (fun s y => u (s + ε) y)
    (shift_positiveHeat hu hεT) x (t - ε) hsub_mem v
  have hchart : chartValue (n := n) (fun s y => u (s + ε) y) x (t - ε) =
      chartValue (n := n) u x t := chartValue_shift_sub u x t ε
  have hhess : ∀ i j, hessian g (fun s y => u (s + ε) y) x (t - ε) i j =
      hessian g u x t i j := by
    intro i j
    simp only [hessian, hchart]
  simpa only [hamiltonQuantity, hchart, hhess, sub_add_cancel] using hle

end OMA.S_mo_469790_sol

theorem OMA.solution : type_of% @OMA.S_mo_469790.main := by
  intro n M _ _ g T u hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε hε
    exact ⟨OMA.S_mo_469790_sol.shift_positiveHeat hu hε,
      OMA.S_mo_469790_sol.slice_contDiffOn hu hε⟩
  · intro potential α bound hbound h_est x t ht
    exact OMA.S_mo_469790_sol.liYau_transfer hu potential α bound hbound h_est x ht
  · intro correction hcorr h_est x t ht v
    exact OMA.S_mo_469790_sol.hamilton_transfer hu correction hcorr h_est x ht v
  · intro h_est x t ht v
    refine OMA.S_mo_469790_sol.hamilton_transfer hu (fun s value => value / (2 * s))
      (fun value _ => ?_) h_est x ht v
    exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      (fun s hs => mul_ne_zero two_ne_zero (ne_of_gt hs))
