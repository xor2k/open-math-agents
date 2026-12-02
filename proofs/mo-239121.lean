import OMAStatements.S_mo_239121
import Mathlib

open MeasureTheory Filter Set
open scoped Topology

namespace JacquetCounterexample

/- Two convergent sequences have their finite points paired by switches, while
   their limit points are fixed. Equal mass on each pair makes the opposite
   signs on the two sequences orthogonal to every invariant test function. -/

private abbrev Y := OnePoint ℕ
private abbrev X := Y × Bool

private def switches : Subgroup (X ≃ₜ X) where
  carrier := {e | (∀ x : X, (e x).1 = x.1) ∧
    ∀ b : Bool, e (OnePoint.infty, b) = (OnePoint.infty, b)}
  one_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  mul_mem' := by
    intro a b ha hb
    exact ⟨fun x => (ha.1 (b x)).trans (hb.1 x),
      fun c => by change a (b (OnePoint.infty, c)) = _; rw [hb.2, ha.2]⟩
  inv_mem' := by
    intro a ha
    constructor
    · intro x
      change (a.symm x).1 = x.1
      simpa only [Homeomorph.apply_symm_apply] using (ha.1 (a.symm x)).symm
    · intro b
      change a.symm (OnePoint.infty, b) = (OnePoint.infty, b)
      exact a.symm_apply_eq.mpr (ha.2 b).symm

private abbrev H := ↥switches

local instance : TopologicalSpace H := ⊥
local instance : DiscreteTopology H := ⟨rfl⟩

local instance : MulAction H X where
  smul h x := h.val x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local instance : ContinuousSMul H X :=
  ⟨continuous_prod_of_discrete_left.mpr fun h => h.val.continuous⟩

private noncomputable def flipAt (n : ℕ) (x : X) : X := by
  classical
  exact if x.1 = (n : Y) then (x.1, !x.2) else x

private theorem flipAt_involutive (n : ℕ) : Function.Involutive (flipAt n) := by
  rintro ⟨y, b⟩
  by_cases h : y = (n : Y) <;> simp [flipAt, h]

private theorem flipAt_continuous (n : ℕ) : Continuous (flipAt n) := by
  classical
  have hn : IsClopen ({(n : Y)} : Set Y) := by
    refine ⟨isClosed_singleton, ?_⟩
    simpa only [image_singleton] using
      (OnePoint.isOpenMap_coe ({n} : Set ℕ) (isOpen_discrete _))
  have h : IsClopen {x : X | x.1 = (n : Y)} := hn.preimage continuous_fst
  unfold flipAt
  refine continuous_if (fun x hx => ?_) ?_ continuous_id.continuousOn
  · rw [isClopen_iff_frontier_eq_empty.mp h] at hx
    exact hx.elim
  · have hb : Continuous (fun x : X => !x.2) :=
      (continuous_of_discreteTopology (f := Bool.not)).comp continuous_snd
    exact (continuous_fst.prodMk hb).continuousOn

private noncomputable def flip (n : ℕ) : H := by
  let e : X ≃ₜ X :=
    { toEquiv := (flipAt_involutive n).toPerm (flipAt n)
      continuous_toFun := flipAt_continuous n
      continuous_invFun := flipAt_continuous n }
  refine ⟨e, ?_⟩
  change (∀ x : X, (flipAt n x).1 = x.1) ∧
    ∀ b : Bool, flipAt n (OnePoint.infty, b) = (OnePoint.infty, b)
  exact ⟨fun x => by by_cases hx : x.1 = (n : Y) <;> simp [flipAt, hx],
    fun b => by simp [flipAt, OnePoint.infty_ne_coe]⟩

private theorem flip_false (n : ℕ) :
    flip n • ((n : Y), false) = ((n : Y), true) := by
  change flipAt n ((n : Y), false) = ((n : Y), true)
  simp [flipAt]

private theorem smul_fst (h : H) (x : X) : (h • x).1 = x.1 := h.property.1 x

private theorem sum_on_pair (h : H) (p : X → ℂ) (y : Y) :
    p (h • (y, false)) + p (h • (y, true)) = p (y, false) + p (y, true) := by
  have getPair (b : Bool) : h • (y, b) = (y, (h • (y, b)).2) :=
    Prod.ext (smul_fst h _) rfl
  rcases Bool.eq_false_or_eq_true (h • (y, false)).2 with h₀ | h₀ <;>
    rcases Bool.eq_false_or_eq_true (h • (y, true)).2 with h₁ | h₁
  all_goals
    have he₀ := (getPair false).trans (congrArg (Prod.mk y) h₀)
    have he₁ := (getPair true).trans (congrArg (Prod.mk y) h₁)
    rw [he₀, he₁] <;> first
    | exact add_comm _ _
    | exact (Bool.false_ne_true
        (congrArg Prod.snd (h.val.injective (he₀.trans he₁.symm)))).elim

private theorem invariant_pair (φ : LocallyConstant X ℂ)
    (hφ : ∀ (h : H) (x : X), φ (h • x) = φ x) (y : Y) :
    φ (y, false) = φ (y, true) := by
  have hc (n : ℕ) : φ ((n : Y), false) = φ ((n : Y), true) := by
    simpa only [flip_false] using (hφ (flip n) ((n : Y), false)).symm
  induction y using OnePoint.rec with
  | coe n => exact hc n
  | infty =>
    -- adapted from `iota_dense` in mo-405638.lean
    have ht (b : Bool) : Tendsto (fun n : ℕ => φ ((n : Y), b)) atTop
        (𝓝 (φ (OnePoint.infty, b))) :=
      (OnePoint.continuous_iff_from_nat _).mp
        (φ.continuous.comp (continuous_id.prodMk continuous_const))
    exact tendsto_nhds_unique (ht false) (show Tendsto (fun n : ℕ => φ ((n : Y), false))
      atTop (𝓝 (φ (OnePoint.infty, true))) from (funext hc).symm ▸ ht true)

local instance : MeasurableSpace Y := borel Y
local instance : BorelSpace Y := ⟨rfl⟩
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

private def sectionAt (b : Bool) (y : Y) : X := (y, b)

private theorem continuous_sectionAt (b : Bool) : Continuous (sectionAt b) :=
  continuous_id.prodMk continuous_const

private noncomputable def pairedMeasure (ν : Measure Y) : Measure X :=
  ν.map (sectionAt false) + ν.map (sectionAt true)

local instance (ν : Measure Y) [IsFiniteMeasure ν] : IsFiniteMeasure (pairedMeasure ν) := by
  unfold pairedMeasure
  let := ν.isFiniteMeasure_map (sectionAt false)
  let := ν.isFiniteMeasure_map (sectionAt true)
  infer_instance

private theorem singleton_positive (ν : Measure Y) (hν : ∀ y : Y, ν {y} ≠ 0)
    (x : X) : pairedMeasure ν {x} ≠ 0 := by
  rcases x with ⟨y, b⟩
  have h (c : Bool) :
      (ν.map (sectionAt c)) ({(y, c)} : Set X) = ν {y} := by
    rw [Measure.map_apply (continuous_sectionAt c).measurable (measurableSet_singleton _)]
    congr 1
    ext z
    simp [sectionAt]
  cases b <;> simp [pairedMeasure, Measure.add_apply, h, hν]

private theorem integral_pair (ν : Measure Y) [IsFiniteMeasure ν]
    (p : X → ℂ) (hp : Continuous p) :
    (∫ x, p x ∂pairedMeasure ν) = ∫ y, (p (y, false) + p (y, true)) ∂ν := by
  have h (b : Bool) : Integrable (fun y => p (sectionAt b y)) ν :=
    (hp.comp (continuous_sectionAt b)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hm (b : Bool) : Integrable p (ν.map (sectionAt b)) := by
    let := ν.isFiniteMeasure_map (sectionAt b)
    exact hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [pairedMeasure, integral_add_measure (hm false) (hm true),
    integral_map (continuous_sectionAt false).measurable.aemeasurable hp.aestronglyMeasurable,
    integral_map (continuous_sectionAt true).measurable.aemeasurable hp.aestronglyMeasurable,
    ← integral_add (h false) (h true)]
  rfl

private theorem separates (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : ∀ x : X, μ {x} ≠ 0) (ψ : LocallyConstant X ℂ)
    (hψ : ∀ g : LocallyConstant X ℂ, HasCompactSupport (fun x => g x) →
      (∫ x, g x * ψ x ∂μ) = 0) : ψ = 0 := by
  classical
  ext x
  change ψ x = 0
  let s : Set X := {z | ψ z = ψ x}
  let g := ψ.map (fun z => if z = ψ x then (1 : ℂ) else 0)
  have hs : MeasurableSet s := (ψ.isLocallyConstant.isOpen_fiber (ψ x)).measurableSet
  have hg : (fun z => g z * ψ z) = s.indicator (fun _ => ψ x) := by
    funext z
    change (if ψ z = ψ x then 1 else 0) * ψ z = _
    by_cases hz : ψ z = ψ x <;> simp [s, hz]
  have hn : μ s ≠ 0 := by
    exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hμ x))
      (measure_mono (singleton_subset_iff.mpr (show x ∈ s from rfl))))
  have hi := hψ g (HasCompactSupport.of_compactSpace _)
  rw [hg, integral_indicator_const _ hs] at hi
  exact (smul_eq_zero.mp hi).resolve_left (ENNReal.toReal_ne_zero.mpr ⟨hn, measure_ne_top _ _⟩)

open OMA.S_mo_239121

private theorem span_properties (v : X → ℂ) (hv : v ∈ twistedSpan (1 : H →* ℂˣ)) :
    Continuous v ∧ (∀ y : Y, v (y, false) + v (y, true) = 0) ∧
    v (OnePoint.infty, false) = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨h, g, _, rfl⟩ := hv
    simp only [MonoidHom.one_apply, Units.val_one, one_mul]
    refine ⟨(g.continuous.comp (h⁻¹ : H).val.continuous).sub g.continuous, ?_, ?_⟩
    · intro y
      linear_combination sum_on_pair h⁻¹ (fun x => g x) y
    · have hh : h⁻¹ • ((OnePoint.infty, false) : X) = (OnePoint.infty, false) := by
        change (h⁻¹ : H).val (OnePoint.infty, false) = (OnePoint.infty, false)
        exact (h⁻¹ : H).property.2 false
      rw [hh, sub_self]
  | zero => exact ⟨continuous_const, by simp, rfl⟩
  | add v w _ _ hv hw =>
    refine ⟨hv.1.add hw.1, ?_, ?_⟩
    · intro y
      simp only [Pi.add_apply]
      rw [add_add_add_comm, hv.2.1 y, hw.2.1 y, add_zero]
    · simp [hv.2.2, hw.2.2]
  | smul c v _ hv =>
    refine ⟨hv.1.const_smul c, ?_, ?_⟩
    · intro y
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_add, hv.2.1 y, mul_zero]
    · simp [hv.2.2]

private theorem annihilates_of_pair_sums (ν : Measure Y) [IsFiniteMeasure ν]
    (v : X → ℂ) (hv : Continuous v) (hs : ∀ y : Y, v (y, false) + v (y, true) = 0) :
    annihilates (pairedMeasure ν) (1 : H →* ℂˣ) v := by
  intro φ hφ
  have hφ' : ∀ (h : H) (x : X), φ (h • x) = φ x := by simpa using hφ
  rw [integral_pair ν (fun x => v x * φ x) (hv.mul φ.continuous)]
  have hz (y : Y) : v (y, false) * φ (y, false) + v (y, true) * φ (y, true) = 0 := by
    rw [← invariant_pair φ hφ' y, ← add_mul, hs y, zero_mul]
  simp only [hz, integral_zero]

private def signs : LocallyConstant X ℂ :=
  (⟨Prod.snd, (IsLocallyConstant.iff_continuous _).2 continuous_snd⟩ :
    LocallyConstant X Bool).map fun b => if b then -1 else 1

private theorem signs_pair_sum (y : Y) : signs (y, false) + signs (y, true) = 0 := by
  change (1 : ℂ) + -1 = 0
  exact add_neg_cancel 1

private theorem counterexample : ¬ (type_of% @OMA.S_mo_239121.main) := by
  intro hm
  obtain ⟨ν, hν, hac, _⟩ :=
    exists_isFiniteMeasure_absolutelyContinuous (Measure.count : Measure Y)
  have hpos (y : Y) : ν {y} ≠ 0 := by
    intro hz
    have he := hac hz
    rw [Measure.count_singleton] at he
    exact one_ne_zero he
  have hr := hm X H (pairedMeasure ν) (1 : H →* ℂˣ) continuous_const
    (fun g ψ _ => (g.continuous.mul ψ.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (separates _ (singleton_positive ν hpos))
    (fun v hv => annihilates_of_pair_sums ν v (span_properties v hv).1
      (span_properties v hv).2.1)
    signs (HasCompactSupport.of_compactSpace _)
    (annihilates_of_pair_sums ν signs signs.continuous signs_pair_sum)
  have he : (1 : ℂ) = 0 := (span_properties _ hr).2.2
  exact one_ne_zero he

end JacquetCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239121.main) :=
  JacquetCounterexample.counterexample
