import OMAStatements.S_mo_374097

open OMA.S_mo_374097
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_374097.main := by
  intro n hn
  have hs (e : Emb n) : ContDiff ℝ ∞ (deriv e.f) :=
    by
      have h : ContDiff ℝ (∞ + 1) e.f := by simpa using e.smooth
      have hd := contDiff_succ_iff_deriv.mp h
      tauto
  let P (e : Emb n) : Metric :=
    { coeff := fun x => inner ℝ (deriv e.f x) (deriv e.f x)
      smooth := ContDiff.inner ℝ (hs e) (hs e)
      pos := fun x => by
        rw [real_inner_self_eq_norm_sq]
        exact sq_pos_of_pos (norm_pos_iff.mpr (e.regular x)) }
  refine ⟨P, ?_, fun e x => rfl⟩
  apply continuous_induced_rng.mpr
  have hj : Continuous (jet : Emb n → C(ℝ, E n) × C(ℝ, E n)) :=
    continuous_induced_dom
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Emb n × ℝ => inner ℝ ((jet p.1).2 p.2) ((jet p.1).2 p.2))
  have hEval : Continuous (fun p : C(ℝ, E n) × ℝ => p.1 p.2) := by
    first
    | exact ContinuousMap.continuous_eval
    | exact continuous_eval
    | exact?
  have he : Continuous (fun p : Emb n × ℝ => (jet p.1).2 p.2) :=
    hEval.comp (((hj.comp continuous_fst).snd).prodMk continuous_snd)
  exact he.inner he
