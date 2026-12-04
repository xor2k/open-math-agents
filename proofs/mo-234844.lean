import OMAStatements.S_mo_234844

open OMA.S_mo_234844
open Set MeasureTheory Filter Topology

lemma mo234844_energy_eq {n : ℕ}
    (L : Space n → ℝ → (Space n →L[ℝ] ℝ) → ℝ)
    {D O : Set (Space n)} {u v : Space n → ℝ}
    (hm : MeasurableSet D) (hO : IsOpen O) (hD : D ⊆ O) (he : EqOn u v O) :
    energy L D u = energy L D v := by
  unfold energy
  apply setIntegral_congr_fun hm
  intro x hx
  have h : u =ᶠ[𝓝 x] v := by
    filter_upwards [hO.mem_nhds (hD hx)] with y hy
    exact he hy
  change L x (u x) (fderiv ℝ u x) = L x (v x) (fderiv ℝ v x)
  rw [he (hD hx), h.fderiv_eq]

lemma mo234844_glue {n : ℕ} {U V B : Set (Space n)}
    {u v g : Space n → ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ)
    (hu : ContDiff ℝ 1 u ∧ EqOn u g B) (hv : ContDiff ℝ 1 v ∧ EqOn v g B)
    (he : EqOn v u (U ∩ V)) :
    ∃ w : Space n → ℝ, (ContDiff ℝ 1 w ∧ EqOn w g B) ∧
      EqOn w u U ∧ EqOn w v V := by
  classical
  let w := U.piecewise u v
  have hwu : EqOn w u U := by
    intro x hx
    exact piecewise_eq_of_mem U u v hx
  have hwv : EqOn w v V := by
    intro x hx
    by_cases h : x ∈ U
    · exact (piecewise_eq_of_mem U u v h).trans (he ⟨h, hx⟩).symm
    · exact piecewise_eq_of_notMem U u v h
  refine ⟨w, ⟨?_, ?_⟩, hwu, hwv⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    have hx : x ∈ U ∪ V := by rw [hcover]; exact mem_univ x
    rcases hx with hx | hx
    · have h : w =ᶠ[𝓝 x] u := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact hwu hy
      first | exact hu.1.contDiffAt.congr_of_eventuallyEq h | exact hu.1.contDiffAt.congr_of_eventuallyEq h.symm | exact?
    · have h : w =ᶠ[𝓝 x] v := by
        filter_upwards [hV.mem_nhds hx] with y hy
        exact hwv hy
      first | exact hv.1.contDiffAt.congr_of_eventuallyEq h | exact hv.1.contDiffAt.congr_of_eventuallyEq h.symm | exact?
  · intro x hx
    by_cases h : x ∈ U
    · exact (hwu h).trans (hu.2 hx)
    · exact (piecewise_eq_of_notMem U u v h).trans (hv.2 hx)

theorem OMA.solution : type_of% @OMA.S_mo_234844.main := by
  classical
  intro n L D₁ D₂ U V B g hm₁ hm₂ hd hU hV hcover hD₁ hD₂
  let A := {u : Space n → ℝ | ContDiff ℝ 1 u ∧ EqOn u g B}
  let J₁ := energy L D₁
  let J₂ := energy L D₂
  let J := energy L (D₁ ∪ D₂)
  let S (u : Space n → ℝ) := {v ∈ A | EqOn v u (U ∩ V)}
  let W (u : Space n → ℝ) := sInf (J₂ '' S u)
  let F (u : Space n → ℝ) := J₁ u + W u
  change A.Nonempty → _ → BddBelow (J '' A) →
    (sInf (J '' A) = sInf (F '' A)) ∧
    (∀ u ∈ A, (∀ w ∈ A, J u ≤ J w) → J₂ u = W u)
  intro hA hint hbd
  have hsplit (u) (hu : u ∈ A) : J u = J₁ u + J₂ u := by
    exact setIntegral_union hd hm₂ ((hint u hu).mono_set subset_union_left)
      ((hint u hu).mono_set subset_union_right)
  have hsplice (u) (hu : u ∈ A) (v) (hv : v ∈ S u) :
      ∃ w ∈ A, J w = J₁ u + J₂ v := by
    obtain ⟨w, hw, hwu, hwv⟩ := mo234844_glue hU hV hcover hu hv.1 hv.2
    exact ⟨w, hw, (hsplit w hw).trans (congrArg₂ (· + ·)
      (mo234844_energy_eq L hm₁ hU hD₁ hwu) (mo234844_energy_eq L hm₂ hV hD₂ hwv))⟩
  have hself (u) (hu : u ∈ A) : J₂ u ∈ J₂ '' S u :=
    ⟨u, ⟨hu, fun _ _ => rfl⟩, rfl⟩
  have hne (u) (hu : u ∈ A) : (J₂ '' S u).Nonempty :=
    ⟨_, hself u hu⟩
  let a := sInf (J '' A)
  have hal (u) (hu : u ∈ A) : a ≤ J u := csInf_le hbd ⟨u, hu, rfl⟩
  have hlow (u) (hu : u ∈ A) (y) (hy : y ∈ J₂ '' S u) : a - J₁ u ≤ y := by
    obtain ⟨v, hv, rfl⟩ := hy
    obtain ⟨w, hw, he⟩ := hsplice u hu v hv
    have h := hal w hw
    rw [he] at h
    linarith
  have hWbd (u) (hu : u ∈ A) : BddBelow (J₂ '' S u) :=
    ⟨a - J₁ u, hlow u hu⟩
  have hF (u) (hu : u ∈ A) : a ≤ F u := by
    have h : a - J₁ u ≤ W u := le_csInf (hne u hu) (hlow u hu)
    dsimp [F]
    linarith
  have hFbd : BddBelow (F '' A) := by
    refine ⟨a, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hF u hu
  constructor
  · apply le_antisymm
    · apply le_csInf (hA.image F)
      rintro _ ⟨u, hu, rfl⟩
      exact hF u hu
    · apply le_csInf (hA.image J)
      rintro _ ⟨u, hu, rfl⟩
      have h₁ : sInf (F '' A) ≤ F u := csInf_le hFbd ⟨u, hu, rfl⟩
      have h₂ : W u ≤ J₂ u := csInf_le (hWbd u hu) (hself u hu)
      exact h₁.trans ((add_le_add (le_refl (J₁ u)) h₂).trans_eq (hsplit u hu).symm)
  · intro u hu hmin
    apply le_antisymm
    · apply le_csInf (hne u hu)
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨w, hw, he⟩ := hsplice u hu v hv
      have h := hmin w hw
      rw [hsplit u hu, he] at h
      linarith
    · exact csInf_le (hWbd u hu) (hself u hu)
