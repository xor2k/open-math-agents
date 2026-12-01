import OMAStatements.S_mo_383076

/-!
An arbitrary vector extends from the identity to an equivariant function supported on the subgroup.
Two representatives of a coset differ by right multiplication by a subgroup element.
The preimage of $[0,2]$ under doubling is $[0,1]$.
-/

open OMA.S_mo_383076 MeasureTheory

private theorem pairing_iff {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (K : Subgroup G) (D : K →* (V ≃ₗ[ℂ] V)) :
    PreservesPairing D ↔
      ∀ (f g : G → V), EquivariantOnRight D f → EquivariantOnRight D g →
        ∀ x (k : K), inner ℂ (f (x * k)) (g (x * k)) = inner ℂ (f x) (g x) := by
  constructor
  · intro h f g hf hg x k
    rw [hf x k, hg x k]
    exact h k⁻¹ (f x) (g x)
  · intro h
    classical
    let f (u : V) (x : G) : V := if hx : x ∈ K then D (⟨x, hx⟩ : K)⁻¹ u else 0
    have hf (u : V) : EquivariantOnRight D (f u) := by
      intro x k
      by_cases hx : x ∈ K
      · have hxk : x * (k : G) ∈ K := K.mul_mem hx k.property
        have hmul : (⟨x * (k : G), hxk⟩ : K) = (⟨x, hx⟩ : K) * k := rfl
        simp only [f, dif_pos hx, dif_pos hxk, hmul, mul_inv_rev, map_mul, LinearEquiv.mul_apply]
      · have hxk : x * (k : G) ∉ K := fun hh => hx ((K.mul_mem_cancel_right k.property).1 hh)
        simp [f, dif_neg hx, dif_neg hxk]
    have hfK (u : V) (k : K) : f u k = D k⁻¹ u := by
      simp [f, k.property]
    intro k u v
    have h' := h (f u) (f v) (hf u) (hf v) 1 k⁻¹
    change inner ℂ (f u (1 * ↑(k⁻¹))) (f v (1 * ↑(k⁻¹))) =
      inner ℂ (f u ↑(1 : K)) (f v ↑(1 : K)) at h'
    simpa only [one_mul, hfK, inv_inv, inv_one, map_one, LinearEquiv.coe_one, id_eq] using h'

private theorem section_pairing {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (K : Subgroup G) [MeasurableSpace (G ⧸ K)]
    (D : K →* (V ≃ₗ[ℂ] V)) (f g : G → V)
    (s t : G ⧸ K → G) (μ : Measure (G ⧸ K))
    (hD : PreservesPairing D) (hf : EquivariantOnRight D f) (hg : EquivariantOnRight D g)
    (hs : ∀ q, (s q : G ⧸ K) = q) (ht : ∀ q, (t q : G ⧸ K) = q) :
    (∫ q, inner ℂ (f (s q)) (g (s q)) ∂μ) =
      (∫ q, inner ℂ (f (t q)) (g (t q)) ∂μ) := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  let k : K := ⟨(s q)⁻¹ * t q, QuotientGroup.eq.mp ((hs q).trans (ht q).symm)⟩
  have hk : s q * (k : G) = t q := by simp [k]
  have h := (pairing_iff K D).mp hD f g hf hg (s q) k
  rw [hk] at h
  exact h.symm

private theorem doubling_not_preserving :
    ¬ MeasurePreserving (fun x : ℝ => x + x) volume volume := by
  intro h
  have hpre : (fun x : ℝ => x + x) ⁻¹' Set.Icc 0 2 = Set.Icc 0 1 := by
    ext x
    change (0 ≤ x + x ∧ x + x ≤ 2) ↔ (0 ≤ x ∧ x ≤ 1)
    constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
  have hvol := h.measure_preimage (s := Set.Icc 0 2) measurableSet_Icc.nullMeasurableSet
  rw [hpre, Real.volume_Icc, Real.volume_Icc] at hvol
  norm_num at hvol

theorem OMA.solution : type_of% @OMA.S_mo_383076.main := by
  refine ⟨?_, ?_, inferInstance, doubling_not_preserving⟩
  · intro G V _ _ _ K D
    exact pairing_iff K D
  · intro G V _ _ _ K _ D f g s t μ
    exact section_pairing K D f g s t μ
