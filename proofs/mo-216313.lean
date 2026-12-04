import OMAStatements.S_mo_216313

open OMA.S_mo_216313
open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_216313.main := by
  classical
  intro Ω E _ μ _ _ _ _ _ u Sol hu hcompact hidentify hunique
  have h : ∀ᵐ w ∂μ, ∃ x, Sol w x ∧ Tendsto (fun n => u n w) atTop (𝓝 x) := by
    filter_upwards [hcompact, hidentify, hunique] with w hc hi huniq
    obtain ⟨r, hr, x, hx⟩ := hc id strictMono_id
    have hs : Sol w x := hi r x hr hx
    refine ⟨x, hs, ?_⟩
    by_contra ht
    rw [Metric.tendsto_atTop] at ht
    push Not at ht
    obtain ⟨ε, hε, hbad⟩ := ht
    let next : ℕ → ℕ := fun N => Classical.choose (hbad N)
    have hnext (N : ℕ) : N ≤ next N ∧ ε ≤ dist (u (next N) w) x :=
      Classical.choose_spec (hbad N)
    let s : ℕ → ℕ := Nat.rec (next 0) (fun _ k => next (k + 1))
    have hsmono : StrictMono s := by
      apply strictMono_nat_of_lt_succ
      intro n
      change s n < next (s n + 1)
      exact (hnext (s n + 1)).1
    have hsbad (n : ℕ) : ε ≤ dist (u (s n) w) x := by
      cases n with
      | zero => exact (hnext 0).2
      | succ n => exact (hnext (s n + 1)).2
    obtain ⟨t, htmono, y, hy⟩ := hc s hsmono
    have hsy : Sol w y := hi (s ∘ t) y (hsmono.comp htmono) hy
    have heq : y = x := huniq y x hsy hs
    rw [heq, Metric.tendsto_atTop] at hy
    obtain ⟨N, hN⟩ := hy ε hε
    exact (not_lt_of_ge (hsbad (t N))) (hN N le_rfl)
  let U : Ω → E := fun w =>
    if hw : ∃ x, Sol w x ∧ Tendsto (fun n => u n w) atTop (𝓝 x)
    then Classical.choose hw else Classical.choice inferInstance
  have hU : ∀ᵐ w ∂μ, Sol w (U w) ∧ Tendsto (fun n => u n w) atTop (𝓝 (U w)) := by
    filter_upwards [h] with w hw
    simpa [U, dif_pos hw] using Classical.choose_spec hw
  refine ⟨U, ?_, hU⟩
  have hlim : ∀ᵐ w ∂μ, Tendsto (fun n => u n w) atTop (𝓝 (U w)) :=
    hU.mono fun _ hw => hw.2
  exact aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hu n).aemeasurable) hlim
