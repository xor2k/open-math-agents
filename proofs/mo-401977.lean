import OMAStatements.S_mo_401977

open OMA.S_mo_401977
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_401977.main := by
  intro f h hf hh a b U hU hb hba
  let V : Set ℝ := U ∩ ({a} : Set ℝ)ᶜ
  have hV : IsOpen V := hU.inter isClosed_singleton.isOpen_compl
  have hbV : b ∈ V := by
    simp [V, hb, hba]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV b hbV
  let φ : ContDiffBump b :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have hout : ∀ x : ℝ, x ∉ Metric.ball b φ.rOut → φ x = 0 := by
    intro x hx
    by_contra hn
    have hs : x ∈ Function.support (φ : ℝ → ℝ) := hn
    rw [φ.support_eq] at hs
    exact hx hs
  have hsub : Metric.ball b φ.rOut ⊆ V :=
    (Metric.ball_subset_ball (show φ.rOut ≤ r by dsimp [φ]; linarith)).trans hball
  let g : ℝ → ℝ := fun x => f x + φ x * (h x - f x)
  refine ⟨g, hf.add (φ.contDiff.mul (hh.sub hf)), ?_, ?_, ?_⟩
  · have hsmall : Metric.ball b φ.rIn ∈ nhds b := Metric.ball_mem_nhds _ φ.rIn_pos
    filter_upwards [hsmall] with x hx
    have hone : φ x = 1 :=
      φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    simp [g, hone]
  · intro x hx
    have hxout : x ∉ Metric.ball b φ.rOut := fun hxball => hx (hsub hxball).1
    simp [g, hout x hxout]
  · have har : a ∉ Metric.ball b r := by
      intro ha
      have haV : a ∈ V := hball ha
      simpa [V] using haV
    have hadist : r ≤ dist a b := le_of_not_gt (fun hlt => har (Metric.mem_ball.mpr hlt))
    have hac : a ∈ (Metric.closedBall b φ.rOut)ᶜ := by
      intro ha
      have hle : dist a b ≤ r / 2 := Metric.mem_closedBall.mp ha
      linarith
    have han : (Metric.closedBall b φ.rOut)ᶜ ∈ nhds a :=
      Metric.isClosed_closedBall.isOpen_compl.mem_nhds hac
    have heq : g =ᶠ[nhds a] f := by
      filter_upwards [han] with x hx
      have hxout : x ∉ Metric.ball b φ.rOut := fun hxball =>
        hx (Metric.ball_subset_closedBall hxball)
      simp [g, hout x hxout]
    intro n
    exact heq.iteratedDeriv_eq n
