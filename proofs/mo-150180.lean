import OMAStatements.S_mo_150180

open OMA.S_mo_150180

namespace LatticeProof

variable {N : ℕ}

lemma contains (x : Enhanced N) : x.curve.periods ≤ x.liftedPeriods := by
  intro z hz
  change (QuotientAddGroup.mk z : Point x.curve) ∈ x.level
  rw [(QuotientAddGroup.eq_zero_iff z).2 hz]
  exact x.level.zero_mem

lemma discrete (hN : 0 < N) (x : Enhanced N) : DiscreteTopology x.liftedPeriods := by
  let q := QuotientAddGroup.mk' x.curve.periods
  have hm (z : x.liftedPeriods) : N • (z : ℂ) ∈ x.curve.periods := by
    let y : x.level := ⟨q z, z.property⟩
    have hy : N • y = 0 := by
      have hh : Nat.card x.level • y = 0 := card_nsmul_eq_zero'
      rw [x.order] at hh
      exact hh
    apply (QuotientAddGroup.eq_zero_iff _).1
    change q (N • (z : ℂ)) = 0
    rw [map_nsmul]
    exact congrArg (fun t : x.level => (t : Point x.curve)) hy
  let F : x.liftedPeriods → x.curve.periods := fun z => ⟨N • (z : ℂ), hm z⟩
  have hc : Continuous F := by
    unfold F
    fun_prop
  let := x.curve.discrete
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  have he : F ⁻¹' {0} = ({0} : Set x.liftedPeriods) := by
    ext z
    change F z = 0 ↔ z = 0
    rw [Subtype.ext_iff, Subtype.ext_iff]
    change N • (z : ℂ) = 0 ↔ (z : ℂ) = 0
    simp [nsmul_eq_mul, hN.ne']
  rw [← he]
  exact (isOpen_discrete _).preimage hc

lemma lifted (f : CyclicIsogeny N) (z : ℂ) :
    z ∈ f.enhanced.liftedPeriods ↔ scale f.scalar z ∈ f.target.periods := by
  change (QuotientAddGroup.mk (scale f.scalar z) : Point f.target) = 0 ↔ _
  exact QuotientAddGroup.eq_zero_iff _

lemma construct (hN : 0 < N) (x : Enhanced N) :
    ∃ f : CyclicIsogeny N, f.enhanced = x ∧ f.scalar = 1 ∧
      f.target.periods = x.liftedPeriods := by
  let M : PeriodLattice := ⟨x.liftedPeriods, discrete hN x, by
    apply top_unique
    rw [← x.curve.spans]
    exact Submodule.span_mono (contains x)⟩
  have h : x.curve.periods ≤ M.periods.comap (scale 1) := by
    intro z hz
    change (↑(1 : ℂˣ) : ℂ) * z ∈ x.liftedPeriods
    simpa using contains x hz
  have hk : (pointMap (L := x.curve) (M := M) 1 h).ker = x.level := by
    ext p
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective p
    change (QuotientAddGroup.mk (scale 1 z) : Point M) = 0 ↔ z ∈ x.liftedPeriods
    rw [QuotientAddGroup.eq_zero_iff]
    change (↑(1 : ℂˣ) : ℂ) * z ∈ x.liftedPeriods ↔ _
    simp
  refine ⟨⟨x.curve, M, 1, h, by rw [hk]; exact x.cyclic,
    by rw [hk]; exact x.order⟩, ?_, rfl, rfl⟩
  unfold CyclicIsogeny.enhanced
  dsimp only
  congr 1

lemma compose (a b : ℂˣ) (z : ℂ) :
    scale a (scale b z) = scale (a * b) z := by
  change (a : ℂ) * ((b : ℂ) * z) = ((a : ℂ) * (b : ℂ)) * z
  exact (mul_assoc _ _ _).symm

lemma transport (f g : CyclicIsogeny N) :
    IsogenyIso f g ↔ EnhancedIso f.enhanced g.enhanced := by
  constructor
  · rintro ⟨a, b, ha, hb, he⟩
    refine ⟨a, ha, fun z => ?_⟩
    rw [lifted, lifted, compose, ← he, ← compose]
    exact hb _
  · rintro ⟨a, ha, hl⟩
    let b := g.scalar * a * f.scalar⁻¹
    have he : b * f.scalar = g.scalar * a := by simp [b]
    refine ⟨a, b, ha, ?_, he⟩
    intro w
    have hw : scale f.scalar (scale f.scalar⁻¹ w) = w := by
      rw [compose, mul_inv_cancel]
      change (↑(1 : ℂˣ) : ℂ) * w = w
      simp
    have ht := hl (scale f.scalar⁻¹ w)
    rw [lifted, lifted, compose, ← he, ← compose, hw] at ht
    exact ht

end LatticeProof

open LatticeProof

theorem OMA.solution : type_of% @OMA.S_mo_150180.main := by
  intro N hN
  choose F hF using construct hN
  have eqF (x : Enhanced N) : (F x).enhanced = x := (hF x).1
  let e : Quot (@IsogenyIso N) ≃ Quot (@EnhancedIso N) :=
    { toFun := Quot.lift (fun f => Quot.mk _ f.enhanced) (by
        intro f g h
        exact Quot.sound ((transport f g).mp h))
      invFun := Quot.lift (fun x => Quot.mk _ (F x)) (by
        intro x y h
        apply Quot.sound
        apply (transport _ _).mpr
        rwa [eqF, eqF])
      left_inv := by
        intro q
        induction q using Quot.inductionOn with
        | _ f =>
          change Quot.mk (@IsogenyIso N) (F f.enhanced) = Quot.mk _ f
          apply Quot.sound
          apply (transport _ _).mpr
          rw [eqF]
          have hr : IsogenyIso f f :=
            ⟨1, 1, fun z => by simp [scale], fun z => by simp [scale], by simp⟩
          exact (transport f f).mp hr
      right_inv := by
        intro q
        induction q using Quot.inductionOn with
        | _ x =>
          change Quot.mk (@EnhancedIso N) (F x).enhanced = Quot.mk _ x
          rw [eqF] }
  refine ⟨e, fun _ => rfl, fun x => ⟨F x, ?_, (hF x).2.1, (hF x).2.2, rfl⟩⟩
  exact congrArg Enhanced.curve (eqF x)
