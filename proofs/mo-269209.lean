import OMAStatements.S_mo_269209

open OMA.S_mo_269209

theorem OMA.solution : type_of% @OMA.S_mo_269209.main := by
  intro H G _ _ _ _ _ _ K ρ
  let q := Quotient.mk (bundleSetoid K ρ)
  have hq : Continuous q := continuous_quotient_mk'
  let restrict : gaugeGroup K ρ → kInvariantMaps K ρ := fun f =>
    ⟨⟨fun h => f.val (q (h, 1)),
      f.val.continuous.comp (hq.comp (continuous_id.prodMk continuous_const))⟩, by
      intro h k
      have e : q (h * (k : H), 1) = rightAct K ρ (q (h, 1)) (ρ k) := by
        change q (h * (k : H), 1) = q (h, 1 * ρ k)
        exact Quotient.sound ⟨k, by simp, by simp⟩
      change f.val (q (h * (k : H), 1)) = (ρ k)⁻¹ * f.val (q (h, 1)) * ρ k
      rw [e]
      exact f.property _ _⟩
  let extend : kInvariantMaps K ρ → gaugeGroup K ρ := fun a => by
    let F : H × G → G := fun x => x.2⁻¹ * a.val x.1 * x.2
    have hc : Continuous F :=
      (continuous_snd.inv.mul (a.val.continuous.comp continuous_fst)).mul continuous_snd
    have he : ∀ x y, (bundleSetoid K ρ).r x y → F x = F y := by
      intro x y h
      obtain ⟨k, h₁, h₂⟩ := h
      have ha : a.val (x.1 * (k : H)⁻¹) = (ρ k⁻¹)⁻¹ * a.val x.1 * ρ k⁻¹ :=
        a.property x.1 k⁻¹
      dsimp [F]
      rw [h₁, h₂, ha]
      simp [mul_assoc]
    refine ⟨⟨Quotient.lift F he, hc.quotient_lift he⟩, ?_⟩
    intro p g
    induction p using Quotient.inductionOn with
    | _ x =>
      change F (x.1, x.2 * g) = g⁻¹ * F x * g
      simp [F, mul_assoc]
  refine ⟨{ toFun := restrict
            invFun := extend
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_ }⟩
  · intro f
    apply Subtype.ext
    apply ContinuousMap.ext
    intro p
    induction p using Quotient.inductionOn with
    | _ x =>
      change x.2⁻¹ * f.val (q (x.1, 1)) * x.2 = f.val (q x)
      have e := f.property (q (x.1, 1)) x.2
      change f.val (q (x.1, 1 * x.2)) = _ at e
      rw [one_mul] at e
      exact e.symm
  · intro a
    apply Subtype.ext
    apply ContinuousMap.ext
    intro h
    change (1 : G)⁻¹ * a.val h * 1 = a.val h
    simp
  · intro f g
    rfl
