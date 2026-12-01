import OMAStatements.S_mo_45637

open Filter Set
open scoped Topology
open OMA.S_mo_45637

private theorem not_cauchy_of_le_atTop {F : Filter ℝ} (hF : F ≤ atTop) : ¬ Cauchy F := by
  intro h
  obtain ⟨x, hx⟩ := CompleteSpace.complete h
  have hbot : F ≤ (⊥ : Filter ℝ) :=
    (disjoint_nhds_atTop x) hx hF
  exact h.1.ne (le_bot_iff.mp hbot)

/-- Adjoin a single ultrafilter escaping to infinity to the usual Cauchy filters on ℝ. -/
private def realCauchy (u : Ultrafilter ℝ) (hu : (u : Filter ℝ) ≤ atTop) :
    CauchyStructure ℝ where
  IsCauchy F := Cauchy F ∨ F = (u : Filter ℝ)
  proper F h := by
    rcases h with h | rfl
    · exact h.1
    · exact u.neBot
  pure_cauchy x := Or.inl cauchy_pure
  finer F G h hG hGF := by
    rcases h with h | rfl
    · exact Or.inl (h.mono' hG hGF)
    · exact Or.inr (u.unique hGF hG)
  common F G hF hG hFG := by
    rcases hF with hF | rfl <;> rcases hG with hG | rfl
    · obtain ⟨x, hx⟩ := CompleteSpace.complete hF
      obtain ⟨y, hy⟩ := CompleteSpace.complete hG
      have hxy : x = y := eq_of_nhds_neBot (hFG.mono (inf_le_inf hx hy))
      subst y
      exact Or.inl (cauchy_nhds.mono' (hF.1.mono le_sup_left) (sup_le hx hy))
    -- As in opg-a-conjecture-about-direct-product-of-funcoids, an ultrafilter
    -- can have a nontrivial common refinement with a filter only if it refines that filter.
    · exact (not_cauchy_of_le_atTop hu (hF.mono (u.le_of_inf_neBot' hFG))).elim
    · exact (not_cauchy_of_le_atTop hu (hG.mono (u.le_of_inf_neBot hFG))).elim
    · exact Or.inr (sup_idem _)

private theorem realCauchy_induces (u : Ultrafilter ℝ) (hu : (u : Filter ℝ) ≤ atTop) :
    Induces (realCauchy u hu) := by
  intro U
  constructor
  · intro hU x hx F hF
    change Cauchy (F ⊔ pure x) ∨ F ⊔ pure x = (u : Filter ℝ) at hF
    rcases hF with hF | hEq
    · obtain ⟨y, hy⟩ := CompleteSpace.complete hF
      have hxy : x = y := eq_of_nhds_neBot
        (neBot_of_le (le_inf (pure_le_nhds x) (le_sup_right.trans hy)))
      subst y
      exact (le_sup_left.trans hy) (hU.mem_nhds hx)
    · have hp : pure x ≤ (u : Filter ℝ) := hEq ▸ le_sup_right
      exact False.elim (not_cauchy_of_le_atTop (hp.trans hu) cauchy_pure)
  · intro hU
    refine isOpen_iff_mem_nhds.mpr fun x hx => hU x hx (𝓝 x) (Or.inl ?_)
    simpa only [sup_eq_left.mpr (pure_le_nhds x)] using (cauchy_nhds (a := x))

private theorem real_charts (x : ℝ) : ∃ (U : Set ℝ) (V : Set (Fin 1 → ℝ)),
    IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V) := by
  refine ⟨univ, univ, isOpen_univ, mem_univ x, isOpen_univ, ⟨?_⟩⟩
  exact (Homeomorph.Set.univ ℝ).trans
    ((Homeomorph.piUnique (fun _ : Fin 1 => ℝ)).symm.trans
      (Homeomorph.Set.univ (Fin 1 → ℝ)).symm)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_45637.main) := by
  intro h
  let u := Ultrafilter.of (atTop : Filter ℝ)
  have hu : (u : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨n, f, _, hf⟩ := h ℝ 1 (realCauchy u hu) (realCauchy_induces u hu) real_charts
  have hImage : Cauchy (map f (u : Filter ℝ)) := (hf _).mp (Or.inr rfl)
  obtain ⟨y, hy⟩ := CompleteSpace.complete hImage
  let G := comap f (𝓝 y) ⊓ (atTop : Filter ℝ)
  have huG : (u : Filter ℝ) ≤ G := le_inf (map_le_iff_le_comap.mp hy) hu
  have : G.NeBot := neBot_of_le huG
  have hGtop : G ≤ atTop := inf_le_right
  have hGimage : Cauchy (map f G) :=
    cauchy_nhds.mono (map_le_iff_le_comap.mpr inf_le_left)
  have hGu : G = (u : Filter ℝ) :=
    ((hf G).mpr hGimage).resolve_left (not_cauchy_of_le_atTop hGtop)
  -- The countably generated filter G admits a sequence escaping to infinity.
  obtain ⟨a, ha⟩ := G.exists_seq_tendsto
  obtain ⟨φ, hφ, hStrict⟩ := strictMono_subseq_of_tendsto_atTop (ha.mono_right hGtop)
  let b := a ∘ φ
  have hb : Tendsto b atTop G := ha.comp hφ.tendsto_atTop
  have hEven : StrictMono (fun k : ℕ => 2 * k) := by
    intro i j hij
    change 2 * i < 2 * j
    omega
  have hOdd : StrictMono (fun k : ℕ => 2 * k + 1) := by
    intro i j hij
    change 2 * i + 1 < 2 * j + 1
    omega
  have range_mem_u {s : ℕ → ℝ} (hs : Tendsto s atTop G) :
      range s ∈ (u : Filter ℝ) := by
    have heq : map s atTop = (u : Filter ℝ) :=
      u.unique (show map s atTop ≤ (u : Filter ℝ) from hGu ▸ hs)
    rw [← heq]
    exact range_mem_map
  have he := range_mem_u (hb.comp hEven.tendsto_atTop)
  have ho := range_mem_u (hb.comp hOdd.tendsto_atTop)
  obtain ⟨z, ⟨i, hi⟩, ⟨j, hj⟩⟩ := Filter.nonempty_of_mem (inter_mem he ho)
  have hij := hStrict.injective (hi.trans hj.symm)
  change 2 * i = 2 * j + 1 at hij
  omega
