import OMAStatements.S_mo_314276

open OMA.S_mo_314276

theorem OMA.solution : type_of% @OMA.S_mo_314276.main := by
  constructor
  · intro h
    let v : V 1 := (1, fun _ => 1)
    let e : V 1 := (1, 0)
    let γ : ℝ → V 1 := fun t => t • v
    let J : ℝ → V 1 := fun _ => e
    have hγ (t : ℝ) : HasDerivAt γ v t := by
      simpa [γ] using (hasDerivAt_id t).smul_const v
    have hJ (t : ℝ) : HasDerivAt J 0 t := hasDerivAt_const t e
    have hγder : deriv γ = fun _ => v := funext fun t => (hγ t).deriv
    have hJder : deriv J = fun _ => 0 := funext fun t => (hJ t).deriv
    have hγacc : ZeroAcceleration γ := by
      rw [ZeroAcceleration, hγder]
      exact ⟨hγ, fun t => hasDerivAt_const t v⟩
    have hJacc : ZeroAcceleration J := by
      rw [ZeroAcceleration, hJder]
      exact ⟨hJ, fun t => hasDerivAt_const t (0 : V 1)⟩
    have hv : v ≠ 0 := by
      intro hz
      have hz' := congrArg Prod.fst hz
      norm_num [v] at hz'
    have hnull (t : ℝ) : deriv γ t ≠ 0 ∧ metric (deriv γ t) (deriv γ t) = 0 := by
      rw [hγder]
      exact ⟨hv, by norm_num [metric, v, Fin.sum_univ_one]⟩
    obtain ⟨P, N, hs, hp, hn⟩ := h 1 (by norm_num) γ J hγacc hnull hJacc
    obtain ⟨a, ha⟩ := hp 0
    rw [hγder] at ha
    have hnormal := hn 0
    rw [hγder] at hnormal
    have hsum := congrArg (fun z : V 1 => metric z v) (hs 0)
    rw [ha] at hsum
    simp [metric, v, J, e, Fin.sum_univ_one] at hnormal hsum
    linarith
  · intro E _ _ _ v A hv
    let S := Submodule.span ℝ ({v} : Set E)
    let q := S.mkQ
    have hq (x y : E) : q x = q y ↔ ∃ a : ℝ, x - y = a • v := by
      change (Submodule.Quotient.mk x : E ⧸ S) = Submodule.Quotient.mk y ↔ _
      rw [Submodule.Quotient.eq]
      change x - y ∈ Submodule.span ℝ ({v} : Set E) ↔ _
      simp only [Submodule.mem_span_singleton, eq_comm]
    let B : ℝ → (E ⧸ S) →ₗ[ℝ] (E ⧸ S) := fun t =>
      S.liftQ (q.comp (A t).toLinearMap) (by
        intro x hx
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
        rw [LinearMap.mem_ker]
        change q (A t x) = 0
        rw [← ha, map_smul, hv t, smul_zero, map_zero])
    have hb (t : ℝ) (x : E) : B t (q x) = q (A t x) := rfl
    refine ⟨hq, B, hb, ?_, ?_⟩
    · intro C hC
      funext t
      apply LinearMap.ext
      intro z
      obtain ⟨x, rfl⟩ := S.mkQ_surjective z
      exact (hC t x).trans (hb t x).symm
    · intro J K hJ hK
      constructor
      · intro t
        rw [(hJ t).deriv]
      · intro t
        rw [(hK t).deriv, map_neg, hb]
