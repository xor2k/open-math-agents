import OMAStatements.S_mo_400792

open OMA.S_mo_400792

universe u v

namespace OMA.Mo400792

abbrev RationalUnits : Type u := ULift.{u} (ℚˣ)

def scaleAut (ι : Type u) (q : ℚˣ) : MulAut (Multiplicative (ι → ℚ)) where
  toFun x := Multiplicative.ofAdd (fun i => (q : ℚ) * x.toAdd i)
  invFun x := Multiplicative.ofAdd (fun i => (↑(q⁻¹) : ℚ) * x.toAdd i)
  left_inv x := by
    change (fun i : ι => (↑(q⁻¹) : ℚ) * ((q : ℚ) * x.toAdd i)) = x.toAdd
    funext i
    exact Units.inv_mul_cancel_left q (x.toAdd i)
  right_inv x := by
    change (fun i : ι => (q : ℚ) * ((↑(q⁻¹) : ℚ) * x.toAdd i)) = x.toAdd
    funext i
    exact Units.mul_inv_cancel_left q (x.toAdd i)
  map_mul' x y := by
    change (fun i : ι => (q : ℚ) * (x.toAdd i + y.toAdd i)) =
      (fun i : ι => (q : ℚ) * x.toAdd i + (q : ℚ) * y.toAdd i)
    funext i
    exact mul_add _ _ _

def scaleAction (ι : Type u) : RationalUnits.{u} →* MulAut (Multiplicative (ι → ℚ)) where
  toFun q := scaleAut ι q.down
  map_one' := by
    apply MulEquiv.ext
    intro x
    change (fun i : ι => (1 : ℚ) * x.toAdd i) = x.toAdd
    funext i
    exact one_mul _
  map_mul' p q := by
    apply MulEquiv.ext
    intro x
    change (fun i : ι => ((p.down : ℚ) * (q.down : ℚ)) * x.toAdd i) =
      (fun i : ι => (p.down : ℚ) * ((q.down : ℚ) * x.toAdd i))
    funext i
    exact mul_assoc _ _ _

lemma normalClosure_inr_of_squaring {A : Type u} {G : Type v} [Group A] [Group G]
    {φ : G →* MulAut A} (g : G) (hg : ∀ a : A, φ g a = a * a) :
    Subgroup.normalClosure (Set.range (SemidirectProduct.inr (φ := φ))) = ⊤ := by
  let L : A →* SemidirectProduct A G φ := SemidirectProduct.inl
  let R : G →* SemidirectProduct A G φ := SemidirectProduct.inr
  let H : Subgroup (SemidirectProduct A G φ) := Subgroup.normalClosure (Set.range R)
  have hnormal : H.Normal := by
    change (Subgroup.normalClosure (Set.range R)).Normal
    infer_instance
  have hR (k : G) : R k ∈ H :=
    Subgroup.subset_normalClosure (s := Set.range R) ⟨k, rfl⟩
  have hL (a : A) : L a ∈ H := by
    have hconj : L a * (R g)⁻¹ * (L a)⁻¹ ∈ H :=
      hnormal.conj_mem (R g)⁻¹ (H.inv_mem (hR g)) (L a)
    have hcomm : R g * (L a * (R g)⁻¹ * (L a)⁻¹) ∈ H :=
      H.mul_mem (hR g) hconj
    have hact : L (φ g a) = R g * L a * (R g)⁻¹ := by
      simpa only [map_inv] using (SemidirectProduct.inl_aut (φ := φ) g a)
    have hscaled : L (φ g a) * (L a)⁻¹ ∈ H := by
      rw [hact]
      simpa only [mul_assoc] using hcomm
    simpa only [hg a, map_mul, mul_inv_cancel_right] using hscaled
  change H = ⊤
  apply top_unique
  intro z _
  have hz : L z.left * R z.right = z :=
    SemidirectProduct.inl_left_mul_inr_right z
  simpa only [hz] using H.mul_mem (hL z.left) (hR z.right)

lemma subsingleton_of_normalClosure {G : Type u} {N : Type v}
    [Group G] [Subsingleton G] [Group N] (f : G →* N)
    (hgen : Subgroup.normalClosure (Set.range f) = ⊤) : Subsingleton N := by
  have hbot : Subgroup.normalClosure (Set.range f) = ⊥ := by
    apply (Subgroup.normalClosure_eq_bot_iff (s := Set.range f)).2
    rintro _ ⟨x, rfl⟩
    have hx : x = (1 : G) := Subsingleton.elim _ _
    simp only [Set.mem_singleton_iff, hx, map_one]
  have hone (x : N) : x = 1 := by
    have hx : x ∈ (⊤ : Subgroup N) := Subgroup.mem_top x
    rw [← hgen, hbot] at hx
    exact Subgroup.mem_bot.mp hx
  exact ⟨fun x y => (hone x).trans (hone y).symm⟩

end OMA.Mo400792

theorem OMA.solution : type_of% @OMA.S_mo_400792.main := by
  constructor
  · refine ⟨PUnit, inferInstance, 1, ?_⟩
    intro N instN f _ hgen
    letI : Group N := instN
    exact Cardinal.le_one_iff_subsingleton.mpr
      (OMA.Mo400792.subsingleton_of_normalClosure f hgen)
  · classical
    refine ⟨OMA.Mo400792.RationalUnits, inferInstance, ?_⟩
    intro κ
    let ι := κ.out
    let φ := OMA.Mo400792.scaleAction ι
    refine ⟨SemidirectProduct (Multiplicative (ι → ℚ)) OMA.Mo400792.RationalUnits φ,
      inferInstance, SemidirectProduct.inr (φ := φ), ?_, ?_, ?_⟩
    · exact SemidirectProduct.inr_injective (φ := φ)
    · refine OMA.Mo400792.normalClosure_inr_of_squaring (φ := φ)
        (ULift.up (Units.mk0 (2 : ℚ) (by norm_num))) ?_
      intro a
      change (fun i : ι => (2 : ℚ) * a.toAdd i) =
        (fun i : ι => a.toAdd i + a.toAdd i)
      funext i
      exact two_mul _
    · let j : ι → Multiplicative (ι → ℚ) :=
        fun x => Multiplicative.ofAdd (fun i => if i = x then 1 else 0)
      have hj : Function.Injective j := by
        intro x y he
        by_contra hne
        have h := congrArg (fun a : Multiplicative (ι → ℚ) => a.toAdd x) he
        change (if x = x then (1 : ℚ) else 0) = (if x = y then 1 else 0) at h
        simp [hne] at h
      calc
        κ = Cardinal.mk ι := (Cardinal.mk_out κ).symm
        _ ≤ _ := Cardinal.mk_le_of_injective
          ((SemidirectProduct.inl_injective (φ := φ)).comp hj)
