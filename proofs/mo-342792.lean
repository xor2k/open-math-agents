import OMAStatements.S_mo_342792
import Mathlib

lemma orbitPushforward_map {G H : Type*} [Group G] [Group H] (f : G →* H) (K : Subgroup G) :
    OMA.S_mo_342792.IsOrbitPushforward f K (K.map f) := by
  refine ⟨le_rfl, fun Y _ u hu => ?_⟩
  let y₀ : Y := u (QuotientGroup.mk 1)
  have hy₀ : ∀ h ∈ K.map f, h • y₀ = y₀ := by
    rintro h ⟨k, hk, rfl⟩
    have h1 : (k : G) • (QuotientGroup.mk 1 : G ⧸ K) = QuotientGroup.mk 1 := by
      change QuotientGroup.mk (k * 1) = QuotientGroup.mk 1
      rw [mul_one, QuotientGroup.eq]
      simpa using hk
    calc f k • y₀ = f k • u (QuotientGroup.mk 1) := rfl
      _ = u (k • (QuotientGroup.mk 1 : G ⧸ K)) := (hu k (QuotientGroup.mk 1)).symm
      _ = u (QuotientGroup.mk 1) := by rw [h1]
  let v : H ⧸ K.map f → Y := fun x =>
    Quotient.liftOn' x (fun h => h • y₀) (by
      intro a b hab
      have hmem : a⁻¹ * b ∈ K.map f := QuotientGroup.leftRel_apply.mp hab
      calc a • y₀ = a • ((a⁻¹ * b) • y₀) := by rw [hy₀ _ hmem]
        _ = (a * (a⁻¹ * b)) • y₀ := (mul_smul a (a⁻¹ * b) y₀).symm
        _ = b • y₀ := by rw [mul_inv_cancel_left])
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · intro h x
    induction x using QuotientGroup.induction_on with
    | H h' =>
      change (h * h') • y₀ = h • (h' • y₀)
      exact mul_smul h h' y₀
  · intro a
    change f a • y₀ = u (QuotientGroup.mk a)
    calc f a • y₀ = f a • u (QuotientGroup.mk 1) := rfl
      _ = u (a • (QuotientGroup.mk 1 : G ⧸ K)) := (hu a (QuotientGroup.mk 1)).symm
      _ = u (QuotientGroup.mk a) := by
        congr 1
        change QuotientGroup.mk (a * 1) = QuotientGroup.mk a
        rw [mul_one]
  · intro v' ⟨hv'₁, hv'₂⟩
    ext x
    induction x using QuotientGroup.induction_on with
    | H h =>
      have hv'1 : v' (QuotientGroup.mk 1) = y₀ := by
        have := hv'₂ 1
        simpa [map_one] using this
      calc v' (QuotientGroup.mk h) = v' (h • (QuotientGroup.mk 1 : H ⧸ K.map f)) := by
            congr 1
            change QuotientGroup.mk h = QuotientGroup.mk (h * 1)
            rw [mul_one]
        _ = h • v' (QuotientGroup.mk 1) := hv'₁ h (QuotientGroup.mk 1)
        _ = h • y₀ := by rw [hv'1]
        _ = v (QuotientGroup.mk h) := rfl

lemma period_map_circleMap (n k : ℕ) :
    (OMA.S_mo_342792.period n).map (OMA.S_mo_342792.circleMap k) =
      OMA.S_mo_342792.period (k * n) := by
  unfold OMA.S_mo_342792.period OMA.S_mo_342792.circleMap
  rw [MonoidHom.map_zpowers]
  congr 1
  simp [zpowersHom]

theorem OMA.solution : type_of% @OMA.S_mo_342792.main := by
  refine ⟨fun f K => orbitPushforward_map f K, fun n k _ _ => ?_⟩
  rw [← period_map_circleMap n k]
  exact orbitPushforward_map (OMA.S_mo_342792.circleMap k) (OMA.S_mo_342792.period n)
