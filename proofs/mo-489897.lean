import OMAStatements.S_mo_489897

/-! Over a domain the graphs are saturated by cancellation. Their sum on the second chart has
second coordinates divisible by the coordinate variable, which annihilates the nonzero class of
`(0, 1)` in the quotient. -/

open OMA.S_mo_489897

private theorem graph_saturated {R : Type*} [CommRing R] [IsDomain R] (s : R) :
    Saturated (graph s) := by
  intro c hc v hv
  change c * v.2 = s * (c * v.1) at hv
  change v.2 = s * v.1
  exact mul_left_cancel₀ hc (by rwa [mul_left_comm c s])

private theorem sectionCoeff_ne_zero (i : Fin 3) : sectionCoeff i ≠ 0 := by
  unfold sectionCoeff
  split
  · exact one_ne_zero
  · exact MvPolynomial.X_ne_zero _

private theorem graph_zero_inf {R : Type*} [CommRing R] [IsDomain R] {s : R} (hs : s ≠ 0) :
    graph (0 : R) ⊓ graph s = ⊥ := by
  refine le_antisymm ?_ bot_le
  rintro ⟨x, y⟩ ⟨hzero, hgraph⟩
  change y = 0 * x at hzero
  change y = s * x at hgraph
  have hy : y = 0 := by simpa using hzero
  have hx : x = 0 := (mul_eq_zero.mp (hgraph.symm.trans hy)).resolve_left hs
  exact (Submodule.mem_bot R).mpr (Prod.ext hx hy)

-- The decomposition into graph elements is adapted from `graph_complement` in mo-186301.lean.
private theorem mem_graph_zero_sup {R : Type*} [CommRing R] {s : R} (v : R × R) :
    v ∈ graph (0 : R) ⊔ graph s ↔ s ∣ v.2 := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    change a.2 = 0 * a.1 at ha
    change b.2 = s * b.1 at hb
    have h := congrArg Prod.snd hab
    change a.2 + b.2 = v.2 at h
    exact ⟨b.1, by simpa [ha, hb] using h.symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨(v.1 - y, 0), ?_, (y, s * y), rfl, ?_⟩
    · change (0 : R) = 0 * (v.1 - y)
      simp
    · exact Prod.ext (sub_add_cancel _ _) (by simpa using hy.symm)

theorem OMA.solution : type_of% @OMA.S_mo_489897.main := by
  constructor
  · intro i
    exact ⟨graph_saturated 0, graph_saturated (sectionCoeff i),
      graph_zero_inf (sectionCoeff_ne_zero i)⟩
  · intro hsat
    let s := sectionCoeff (1 : Fin 3)
    let v : Chart 1 × Chart 1 := (0, 1)
    have hscaled : s • v ∈ graph (0 : Chart 1) ⊔ graph s := by
      apply (mem_graph_zero_sup (s • v)).mpr
      change s ∣ s * 1
      exact ⟨1, rfl⟩
    have hmem := hsat s (sectionCoeff_ne_zero 1) v hscaled
    obtain ⟨q, hq⟩ := (mem_graph_zero_sup v).mp hmem
    change 1 = s * q at hq
    have hs : MvPolynomial.constantCoeff s = 0 := by
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      simp [s, sectionCoeff, h01]
    have h := congrArg MvPolynomial.constantCoeff hq
    simp [hs] at h
