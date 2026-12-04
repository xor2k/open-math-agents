import OMAStatements.S_mo_420394

open OMA.S_mo_420394
open Set
open scoped Pointwise

lemma OMA.separate_origin {n : ℕ} (hn : 0 < n) (S : Set (Fin n → ℝ))
    (hS : Convex ℝ S) (h0 : 0 ∉ S) :
    ∃ a : Fin n → ℝ, a ≠ 0 ∧ ∀ x ∈ S, 0 ≤ dotProduct a x := by
  classical
  by_contra! h
  let E := Fin n → ℝ
  let U (x : E) : Set E := {a | dotProduct a x < 0}
  have hU (x : E) : IsOpen (U x) := by
    change IsOpen {a : E | dotProduct a x < 0}
    apply isOpen_lt _ continuous_const
    unfold dotProduct
    fun_prop
  have hcover : Metric.sphere (0 : E) 1 ⊆ ⋃ x ∈ S, U x := by
    intro a ha
    have ha_ne : a ≠ 0 := by
      rintro rfl
      simp [Metric.mem_sphere] at ha
    obtain ⟨x, hx, hax⟩ := h a ha_ne
    exact mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨hx, hax⟩⟩
  obtain ⟨T, hTS, hTf, hTc⟩ :=
    (isCompact_sphere (0 : E) 1).elim_finite_subcover_image (fun x _ => hU x) hcover
  let normalize (a : E) : E := ‖a‖⁻¹ • a
  have hnorm (a : E) (ha : a ≠ 0) : normalize a ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖‖a‖⁻¹ • a‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  have hT (a : E) (ha : a ≠ 0) : ∃ x ∈ T, normalize a ∈ U x := by
    simpa only [mem_iUnion, exists_prop] using hTc (hnorm a ha)
  let a₀ : E := fun _ => 1
  have ha₀ : a₀ ≠ 0 := by
    intro hz
    exact one_ne_zero (congrFun hz (⟨0, hn⟩ : Fin n))
  obtain ⟨x₀, hx₀, _⟩ := hT a₀ ha₀
  have hK0 : (0 : E) ∉ convexHull ℝ T :=
    fun hz => h0 (convexHull_min hTS hS hz)
  obtain ⟨f, u, hu, hf⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ T)
      (hTf.isCompact_convexHull ℝ).isClosed hK0
  have hfpos (x : E) (hx : x ∈ T) : 0 < f x := by
    exact (by simpa using hu : 0 < u).trans (hf x (subset_convexHull ℝ T hx))
  let a : E := fun i => f (Pi.basisFun ℝ (Fin n) i)
  have heval (x : E) : f x = dotProduct a x := by
    calc
      f x = f (∑ i, (Pi.basisFun ℝ (Fin n)).repr x i • Pi.basisFun ℝ (Fin n) i) :=
        congrArg f ((Pi.basisFun ℝ (Fin n)).sum_repr x).symm
      _ = dotProduct a x := by simp [dotProduct, a, mul_comm]
  have ha : a ≠ 0 := by
    intro hz
    have hz' (i : Fin n) : a i = 0 := congrFun hz i
    have hp := hfpos x₀ hx₀
    rw [heval] at hp
    simp [dotProduct, hz'] at hp
  obtain ⟨x, hx, hneg⟩ := hT a ha
  change dotProduct (‖a‖⁻¹ • a) x < 0 at hneg
  rw [dotProduct_comm, dotProduct_smul, dotProduct_comm x a, smul_eq_mul, ← heval] at hneg
  exact (not_lt_of_ge (mul_nonneg (by positivity) (hfpos x hx).le)) hneg

theorem OMA.solution : type_of% @OMA.S_mo_420394.main := by
  intro n hn C D _ _ hC hD hCD
  have h0 : (0 : Fin n → ℝ) ∉ C - D := by
    intro hz
    obtain ⟨c, hc, d, hd, heq⟩ := Set.mem_sub.mp hz
    exact Set.disjoint_left.mp hCD hc ((sub_eq_zero.mp heq).symm ▸ hd)
  obtain ⟨a, ha, hsep⟩ := OMA.separate_origin hn (C - D) (hC.sub hD) h0
  refine ⟨a, ha, ?_⟩
  intro c hc d hd
  have h := hsep (c - d) (Set.mem_sub.mpr ⟨c, hc, d, hd, rfl⟩)
  rw [dotProduct_sub] at h
  exact sub_nonneg.mp h
