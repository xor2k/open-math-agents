import OMAStatements.S_mo_242825

open Filter Topology
open OMA.S_mo_242825 (V F omega)

namespace OMA242825

private theorem smooth : ContDiff ℝ ⊤ (fun q : ℝ × (ℝ × ℝ) => F q.1 q.2) := by
  unfold F
  fun_prop

private theorem embedding (t : ℝ) : IsEmbedding (F t) := by
  let f : ℝ × ℝ → Set.range (F t) := fun p => ⟨F t p, Set.mem_range_self p⟩
  let g : Set.range (F t) → ℝ × ℝ := fun z => (Real.log z.val.1.1, z.val.1.2)
  have hf : Continuous (F t) := by
    exact (smooth.continuous.comp (continuous_const.prodMk continuous_id))
  have hg : Continuous g := by
    apply continuous_iff_continuousAt.2
    intro z
    have hz : z.val.1.1 ≠ 0 := by
      obtain ⟨p, hp⟩ := z.property
      rw [← hp]
      exact (Real.exp_pos _).ne'
    exact (continuous_subtype_val.fst.fst.continuousAt.log hz).prodMk
      continuous_subtype_val.fst.snd.continuousAt
  have hgf : Function.LeftInverse g f := by
    intro p
    simp [g, f, F, Real.log_exp]
  exact IsEmbedding.subtypeVal.comp (hgf.isEmbedding hg (hf.subtype_mk _))

private theorem positive (t : ℝ) (p : ℝ × ℝ) :
    0 < omega (fderiv ℝ (F t) p (1, 0)) (fderiv ℝ (F t) p (0, 1)) := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have hd := (hx.exp.prodMk hy).prodMk
    ((hx.const_mul t).prodMk (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p))
  unfold F
  rw [hd.fderiv]
  simpa [omega] using Real.exp_pos p.1

private theorem closed_one : IsClosed (Set.range (F 1)) := by
  have hr : Set.range (F 1) = {z : V | z.1.1 = Real.exp z.2.1 ∧ z.2.2 = 0} := by
    ext z
    change (∃ p : ℝ × ℝ, F 1 p = z) ↔ z.1.1 = Real.exp z.2.1 ∧ z.2.2 = 0
    constructor
    · rintro ⟨p, rfl⟩
      simp [F]
    · rcases z with ⟨⟨a, b⟩, ⟨c, d⟩⟩
      change a = Real.exp c ∧ d = 0 → _
      rintro ⟨rfl, rfl⟩
      exact ⟨(c, b), by simp [F]⟩
  rw [hr]
  exact (isClosed_eq continuous_fst.fst (Real.continuous_exp.comp continuous_snd.fst)).inter
    (isClosed_eq continuous_snd.snd continuous_const)

private theorem not_closed_zero : ¬ IsClosed (Set.range (F 0)) := by
  intro hc
  have ht : Tendsto (fun x : ℝ => F 0 (x, 0)) atBot (𝓝 ((0, 0), (0, 0))) := by
    simpa [F] using (Real.tendsto_exp_atBot.prodMk_nhds
      (tendsto_const_nhds (x := (0 : ℝ)))).prodMk_nhds
        (tendsto_const_nhds (x := ((0, 0) : ℝ × ℝ)))
  have hm := hc.mem_of_tendsto ht (Eventually.of_forall fun x => Set.mem_range_self (x, 0))
  obtain ⟨p, hp⟩ := hm
  have hz : Real.exp p.1 = 0 := congrArg (fun z : V => z.1.1) hp
  exact (Real.exp_pos _).ne' hz

end OMA242825

theorem OMA.solution : type_of% @OMA.S_mo_242825.main := by
  refine ⟨OMA242825.smooth, fun t => ⟨OMA242825.embedding t, OMA242825.positive t⟩, ?_⟩
  rintro ⟨h, hh⟩
  exact OMA242825.not_closed_zero (h.isClosed_image.mp (hh.symm ▸ OMA242825.closed_one))
