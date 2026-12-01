import OMAStatements.S_mo_485479

open OMA.S_mo_485479

private lemma rot_reverse {V : Type} (p dp : V → ℝ × ℝ) (v u : V) :
    rot p dp v u = rot p dp u v := by
  simp only [rot, cross, normSq, Prod.fst_sub, Prod.snd_sub]
  congr 1 <;> ring

private lemma normSq_ne_zero {a : ℝ × ℝ} (ha : a ≠ 0) : normSq a ≠ 0 := by
  intro h
  obtain ⟨h₁, h₂⟩ := mul_self_add_mul_self_eq_zero.mp (by simpa [normSq, pow_two] using h)
  exact ha (Prod.ext h₁ h₂)

private noncomputable def parallelCoeff (a b : ℝ × ℝ) : ℝ :=
  (a.1 * b.1 + a.2 * b.2) / normSq a

private lemma decompose (a b : ℝ × ℝ) (ha : a ≠ 0) :
    b = parallelCoeff a b • a + (cross a b / normSq a) • J a := by
  have hn := normSq_ne_zero ha
  apply Prod.ext <;> simp [parallelCoeff, J, smul_eq_mul] <;>
    field_simp [hn] <;> unfold cross normSq <;> ring

private lemma rotation_of_decomposition (a : ℝ × ℝ) (ha : a ≠ 0) (α ω : ℝ) :
    cross a (α • a + ω • J a) / normSq a = ω := by
  rw [div_eq_iff (normSq_ne_zero ha)]
  simp [cross, normSq, J, smul_eq_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_485479.main := by
  intro V _ _ G _ p dp hconn hedge hp
  have edge_ne_zero {v u : V} (hvu : G.Adj v u) : p u - p v ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (hp v u hvu))
  constructor
  · intro h
    obtain ⟨v₀, u₀, h₀⟩ := hedge
    let ω := rot p dp v₀ u₀
    have all_rot (v : V) : ∀ u, G.Adj v u → rot p dp v u = ω := by
      have hv : Relation.ReflTransGen G.Adj v₀ v := by
        rw [← SimpleGraph.reachable_eq_reflTransGen]
        exact hconn v₀ v
      induction hv with
      | refl => exact fun u hu => h v₀ u u₀ hu h₀
      | @tail x y _ hxy ih =>
        intro u hyu
        calc
          rot p dp y u = rot p dp y x := h y u x hyu hxy.symm
          _ = rot p dp x y := rot_reverse p dp y x
          _ = ω := ih y hxy
    refine ⟨ω, fun v u => parallelCoeff (p u - p v) (dp u - dp v), ?_⟩
    intro v u hvu
    rw [← all_rot v u hvu]
    exact decompose _ _ (edge_ne_zero hvu)
  · rintro ⟨ω, α, hα⟩
    have edge_rot (v u : V) (hvu : G.Adj v u) : rot p dp v u = ω := by
      rw [rot, hα v u hvu]
      exact rotation_of_decomposition _ (edge_ne_zero hvu) _ _
    intro v u w hvu hvw
    exact (edge_rot v u hvu).trans (edge_rot v w hvw).symm
