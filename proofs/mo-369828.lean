import OMAStatements.S_mo_369828
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

open OMA.S_mo_369828 Bundle FiberBundle Topology Set
namespace Recognition

lemma retract {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : X → Y) (i : Y → X) (m : ℝ × X → X)
    (hp : Continuous p) (hi : Continuous i) (hm : Continuous m)
    (split : ∀ y, p (i y) = y) (zero : ∀ x, m (0,x) = i (p x))
    (one : ∀ x, m (1,x) = x) :
    Nonempty (ContinuousMap.HomotopyEquiv X Y) ∧ (ConnectedSpace X ↔ ConnectedSpace Y) := by
  constructor
  · exact ⟨{
      toFun := ⟨p,hp⟩
      invFun := ⟨i,hi⟩
      left_inv := ⟨{
        toFun := fun q => m (q.1.val,q.2)
        continuous_toFun := hm.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        map_zero_left := zero
        map_one_left := one }⟩
      right_inv := ⟨{
        toFun := fun q => q.2
        continuous_toFun := continuous_snd
        map_zero_left := fun y => (split y).symm
        map_one_left := fun _ => rfl }⟩ }⟩
  constructor
  · intro h
    exact (show Function.Surjective p from fun y => ⟨i y, split y⟩).connectedSpace hp
  · intro h
    obtain ⟨y⟩ := ‹ConnectedSpace Y›.toNonempty
    have e : connectedComponent (i y) = univ := by
      apply eq_univ_of_forall
      intro x
      have a := (isPreconnected_range hi).subset_connectedComponent (mem_range_self y)
        (mem_range_self (p x))
      rw [connectedComponent_eq a]
      have c : Continuous (fun t : ℝ => m (t,x)) :=
        hm.comp (continuous_id.prodMk continuous_const)
      exact (isPreconnected_range c).subset_connectedComponent ⟨0, zero x⟩ ⟨1, one x⟩
    exact connectedSpace_iff_univ.mpr ⟨⟨i y, mem_univ _⟩, e ▸
      (isPreconnected_connectedComponent (x := i y))⟩

lemma scale (B F : Type) (E : B → Type)
    [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] :
    Continuous (fun q : ℝ × TotalSpace F E =>
      (⟨q.2.proj, q.1 • q.2.snd⟩ : TotalSpace F E)) := by
  rw [continuous_iff_continuousAt]
  intro q
  apply (continuousAt_totalSpace F _).mpr
  obtain ⟨a,b⟩ := (continuousAt_totalSpace F Prod.snd (x₀ := q)).mp continuous_snd.continuousAt
  refine ⟨a, (continuous_fst.continuousAt.smul b).congr ?_⟩
  let e := trivializationAt F E q.2.proj
  filter_upwards [a (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E q.2.proj))]
    with z hz
  have h := (e.linearMapAt ℝ z.2.proj).map_smul z.1 z.2.snd
  simp only [Trivialization.linearMapAt_apply, if_pos (show z.2.proj ∈ e.baseSet from hz)] at h
  exact h.symm

open Real

noncomputable def coord : ℝ × MobiusTotal → ℝ := fun q =>
  Quotient.liftOn q.2 (fun p : ℝ × ℝ => cos ((p.1 - q.1) * π) * p.2) (by
    intro p r ⟨k,h,g⟩
    rw [h,g, show (p.1 + (k : ℝ) - q.1) * π = (p.1 - q.1) * π + k * π by ring,
      cos_add_int_mul_pi]
    have a : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_zpow]; norm_num
    linear_combination -(cos ((p.1 - q.1) * π) * p.2) * a)

lemma vanish (σ : CircleBase → MobiusTotal) (hc : Continuous σ)
    (hs : ∀ b, mobiusProj (σ b) = b) : ∃ b, σ b = mobiusZero b := by
  let f := fun t : ℝ => coord (t, σ (Quotient.mk circleSetoid t))
  have c : Continuous coord := by
    apply (isQuotientMap_quotient_mk' (s := mobiusSetoid)).continuous_lift_prod_right
    change Continuous (fun p : ℝ × ℝ × ℝ => cos ((p.2.1 - p.1) * π) * p.2.2)
    fun_prop
  have cf : Continuous f := c.comp (continuous_id.prodMk (hc.comp continuous_quotient_mk'))
  have neg : f 1 = - f 0 := by
    have e : Quotient.mk circleSetoid 1 = Quotient.mk circleSetoid 0 :=
      Quotient.sound ⟨-1, by norm_num⟩
    dsimp [f]
    rw [e]
    generalize σ _ = x
    induction x using Quotient.inductionOn with
    | _ p =>
      change cos ((p.1 - 1) * π) * p.2 = -(cos ((p.1 - 0) * π) * p.2)
      rw [sub_mul, one_mul, cos_sub_pi, sub_zero, neg_mul]
  obtain ⟨t,_,ht⟩ : (0 : ℝ) ∈ f '' Icc 0 1 := by
    rcases le_total (f 0) 0 with h|h
    · exact intermediate_value_Icc zero_le_one cf.continuousOn ⟨h, by linarith⟩
    · exact intermediate_value_Icc' zero_le_one cf.continuousOn ⟨by linarith,h⟩
  refine ⟨Quotient.mk circleSetoid t, ?_⟩
  have he := hs (Quotient.mk circleSetoid t)
  dsimp [f] at ht
  generalize σ (Quotient.mk circleSetoid t) = x at ht he ⊢
  induction x using Quotient.inductionOn with
  | _ p =>
    obtain ⟨k,hk⟩ := Quotient.exact (show Quotient.mk circleSetoid t =
      Quotient.mk circleSetoid p.1 from he.symm)
    change cos ((p.1 - t) * π) * p.2 = 0 at ht
    rw [hk, add_sub_cancel_left, Real.cos_int_mul_pi] at ht
    have hp := (mul_eq_zero.mp ht).resolve_left (zpow_ne_zero _ (by norm_num))
    symm
    exact Quotient.sound ⟨k,hk, by simpa using hp⟩

end Recognition

open Recognition

theorem OMA.solution : type_of% @OMA.S_mo_369828.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B F E _ _ _ _ _ _ _ _ _
    let m := fun q : ℝ × TotalSpace F E =>
      (⟨q.2.proj, q.1 • q.2.snd⟩ : TotalSpace F E)
    have hi : Continuous (zeroSection F E) := Trivialization.continuous_zeroSection ℝ
    have z : ∀ x, m (0,x) = zeroSection F E x.proj := by
      intro x
      simp [m, zeroSection]
    have o : ∀ x, m (1,x) = x := by intro x; simp [m]
    obtain ⟨he,hc⟩ := retract _ _ m (continuous_proj F E) hi (scale B F E)
      (fun _ => rfl) z o
    refine ⟨hi,he,hc,scale B F E,o,?_,?_⟩
    · intro s t x
      simp [mul_smul]
    · ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨y.proj,(z y).symm⟩
      · rintro ⟨b,rfl⟩
        exact ⟨zeroSection F E b,z _⟩
  · intro B F E _ _ hb _ _ _ _ _ _ _ _ _ h
    obtain ⟨b⟩ := hb
    haveI : CompactSpace (E b) := (totalSpaceMk_isClosedEmbedding F E b).compactSpace
    haveI := (VectorBundle.continuousLinearEquivAt ℝ F E b).toHomeomorph.compactSpace
    haveI := NormedSpace.noncompactSpace ℝ F
    exact noncompact_univ F isCompact_univ
  · intro X _ m hm o mul
    let p := fun x => m (0,x)
    have hp : Continuous p := hm.comp (continuous_const.prodMk continuous_id)
    have idem : ∀ x, p (p x) = p x := by intro x; simp [p,mul]
    refine ⟨hp,idem,?_⟩
    apply retract (rangeFactorization p) Subtype.val m hp.rangeFactorization
      continuous_subtype_val hm _ (fun _ => rfl) o
    rintro ⟨_,x,rfl⟩
    exact Subtype.ext (idem x)
  · have hb := isQuotientMap_quotient_mk' (s := circleSetoid)
    have hx := isQuotientMap_quotient_mk' (s := mobiusSetoid)
    haveI : ConnectedSpace CircleBase := hb.surjective.connectedSpace hb.continuous
    have hp : Continuous mobiusProj :=
      hx.continuous_iff.mpr (hb.continuous.comp continuous_fst)
    have hi : Continuous mobiusZero :=
      hb.continuous_iff.mpr (hx.continuous.comp (continuous_id.prodMk continuous_const))
    have pi : ∀ b, mobiusProj (mobiusZero b) = b := by
      intro b
      induction b using Quotient.inductionOn
      rfl
    have z : ∀ x, mobiusScale (0,x) = mobiusZero (mobiusProj x) := by
      intro x
      induction x using Quotient.inductionOn with
      | _ p =>
        change Quotient.mk mobiusSetoid (p.1, 0 * p.2) = Quotient.mk mobiusSetoid (p.1,0)
        rw [zero_mul]
    refine ⟨inferInstance,hx.surjective.connectedSpace hx.continuous,hp,hi,pi,?_,?_,?_,?_,
      ⟨fun b => (b,1),continuous_id.prodMk continuous_const,fun _ => rfl,fun _ => one_ne_zero⟩,
      vanish⟩
    · apply hx.continuous_lift_prod_right
      exact hx.continuous.comp (continuous_snd.fst.prodMk (continuous_fst.mul continuous_snd.snd))
    · intro x
      induction x using Quotient.inductionOn with
      | _ p =>
        change Quotient.mk mobiusSetoid (p.1, 1 * p.2) = Quotient.mk mobiusSetoid p
        rw [one_mul]
    · intro s t x
      induction x using Quotient.inductionOn with
      | _ p =>
        change Quotient.mk mobiusSetoid (p.1, s * (t * p.2)) =
          Quotient.mk mobiusSetoid (p.1, s * t * p.2)
        rw [mul_assoc]
    · refine ⟨{
        toFun := fun x => mobiusProj x.val
        invFun := fun b => ⟨mobiusZero b, mobiusZero b, (z _).trans (congrArg mobiusZero (pi b))⟩
        left_inv := ?_
        right_inv := pi
        continuous_toFun := hp.comp continuous_subtype_val
        continuous_invFun := hi.subtype_mk _ }⟩
      rintro ⟨_,x,rfl⟩
      apply Subtype.ext
      change mobiusZero (mobiusProj (mobiusScale (0,x))) = mobiusScale (0,x)
      rw [z,pi]
