import OMAStatements.S_mo_129288

open Filter
open scoped Topology

private theorem no_parity_limit {a b c : ℝ} (hab : a ≠ b) :
    ¬ Tendsto (fun n : ℕ => if n % 2 = 0 then a else b) atTop (𝓝 c) := by
  intro h
  have he : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have ho : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have ha : Tendsto (fun _ : ℕ => a) atTop (𝓝 c) := by
    simpa [Function.comp_def, Nat.mul_mod_right] using h.comp he
  have hb : Tendsto (fun _ : ℕ => b) atTop (𝓝 c) := by
    simpa [Function.comp_def, Nat.add_mod, Nat.mul_mod_right] using h.comp ho
  exact hab ((tendsto_nhds_unique tendsto_const_nhds ha).trans
    (tendsto_nhds_unique hb tendsto_const_nhds))

theorem OMA.solution : type_of% @OMA.S_mo_129288.main := by
  intro Γ _ ⟨v, hv⟩
  let f : ℕ → ℝ := fun _ => 1
  let g : ℕ → ℝ := fun n => if n % 2 = 0 then 1 else 2
  have hf : ∀ n, 0 < f n := fun _ => zero_lt_one
  have hg : ∀ n, 0 < g n := by
    intro n
    dsimp [g]
    split <;> norm_num
  have hfg (c : ℝ) : ¬ Tendsto (fun n => f n / g n) atTop (𝓝 c) := by
    simpa only [f, g, div_ite, div_one] using
      (no_parity_limit (c := c) (show (1 : ℝ) ≠ 1 / 2 by norm_num))
  have hgf (c : ℝ) : ¬ Tendsto (fun n => g n / f n) atTop (𝓝 c) := by
    simpa only [f, g, div_one] using
      (no_parity_limit (c := c) (show (1 : ℝ) ≠ 2 by norm_num))
  rcases lt_trichotomy (v f) (v g) with hlt | heq | hgt
  · exact hfg 0 ((hv f g hf hg).2.mp hlt)
  · obtain ⟨c, _, hc⟩ := (hv f g hf hg).1.mp heq
    exact hfg c hc
  · exact hgf 0 ((hv g f hg hf).2.mp hgt)
