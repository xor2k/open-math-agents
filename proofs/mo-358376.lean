import OMAStatements.S_mo_358376
import Mathlib

open Filter Set Topology

namespace OMA.S_mo_358376

/-- A convergent rational sequence paired with its real limit, with the subspace topology
from the product. -/
private def convergentSequences : AddSubgroup (ℝ × (ℕ → ℚ)) where
  carrier := {x | Tendsto (fun n => (x.2 n : ℝ)) atTop (𝓝 x.1)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change Tendsto (fun n => (x.2 n : ℝ)) atTop (𝓝 x.1) at hx
    change Tendsto (fun n => (y.2 n : ℝ)) atTop (𝓝 y.1) at hy
    change Tendsto (fun n => ((x.2 n + y.2 n : ℚ) : ℝ)) atTop (𝓝 (x.1 + y.1))
    simpa only [Rat.cast_add] using hx.add hy
  neg_mem' {x} hx := by
    change Tendsto (fun n => (x.2 n : ℝ)) atTop (𝓝 x.1) at hx
    change Tendsto (fun n => ((-x.2 n : ℚ) : ℝ)) atTop (𝓝 (-x.1))
    simpa only [Rat.cast_neg] using hx.neg

private abbrev SequenceSpace := Multiplicative ↥convergentSequences

private def coordinates (x : SequenceSpace) : ℝ × (ℕ → ℚ) := x.toAdd.val

private theorem continuous_coordinates : Continuous coordinates :=
  continuous_subtype_val

private def limitHom : SequenceSpace →* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd (coordinates x).1
  map_one' := rfl
  map_mul' _ _ := rfl

private abbrev ZeroLimit := ↥limitHom.ker

private theorem mem_orbit_iff_limit_eq (x y : SequenceSpace) :
    y ∈ MulAction.orbit ZeroLimit x ↔ limitHom y = limitHom x := by
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    change limitHom ((g : SequenceSpace) * x) = limitHom x
    rw [map_mul, show limitHom (g : SequenceSpace) = 1 from g.property, one_mul]
  · intro h
    refine ⟨⟨y * x⁻¹, ?_⟩, ?_⟩
    · change limitHom (y * x⁻¹) = 1
      rw [map_mul, map_inv, h, mul_inv_cancel]
    · change (y * x⁻¹) * x = y
      simp

private theorem continuous_limit : Continuous (fun x : SequenceSpace => (coordinates x).1) :=
  continuous_fst.comp continuous_coordinates

/-- Any finite prefix can be prescribed without changing the limit of a rational sequence. -/
private theorem exists_coordinates_mem_open (V : Set (ℝ × (ℕ → ℚ))) (hV : IsOpen V)
    (r : ℝ) (a : ℕ → ℚ) (ha : (r, a) ∈ V) :
    ∃ x : SequenceSpace, (coordinates x).1 = r ∧ coordinates x ∈ V := by
  obtain ⟨b, _, _, hb⟩ := Real.exists_seq_rat_strictMono_tendsto r
  let splice (N n : ℕ) := if n < N then a n else b n
  have hsplice (N : ℕ) : Tendsto (fun n => (splice N n : ℝ)) atTop (𝓝 r) :=
    hb.congr' <| (eventually_ge_atTop N).mono fun n hn => by
      simp [splice, not_lt.mpr hn]
  have hseq : Tendsto (fun N => splice N) atTop (𝓝 a) := by
    apply tendsto_pi_nhds.mpr
    intro n
    exact tendsto_const_nhds.congr' <| (eventually_gt_atTop n).mono fun N hN => by
      simp [splice, hN]
  have hpair : Tendsto (fun N => (r, splice N)) atTop (𝓝 (r, a)) :=
    tendsto_const_nhds.prodMk_nhds hseq
  obtain ⟨N, hN⟩ := (hpair.eventually (hV.mem_nhds ha)).exists
  exact ⟨Multiplicative.ofAdd ⟨(r, splice N), hsplice N⟩, rfl, hN⟩

private theorem isOpenMap_limit : IsOpenMap (fun x : SequenceSpace => (coordinates x).1) := by
  intro U hU
  obtain ⟨V, hV, rfl⟩ := (isOpen_induced_iff (f := coordinates)).mp hU
  have heq : (fun x : SequenceSpace => (coordinates x).1) '' (coordinates ⁻¹' V) =
      Prod.fst '' V := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨coordinates x, hx, rfl⟩
    · rintro ⟨⟨r, a⟩, ha, rfl⟩
      obtain ⟨x, hx, hxV⟩ := exists_coordinates_mem_open V hV r a ha
      exact ⟨x, hxV, hx⟩
  rw [heq]
  exact isOpenMap_fst V hV

private theorem limit_surjective : Function.Surjective (fun x : SequenceSpace => (coordinates x).1) := by
  intro r
  obtain ⟨b, _, _, hb⟩ := Real.exists_seq_rat_strictMono_tendsto r
  exact ⟨Multiplicative.ofAdd ⟨(r, b), hb⟩, rfl⟩

private theorem path_constant_at_endpoints (lift : C(unitInterval, SequenceSpace)) :
    (coordinates (lift 0)).1 = (coordinates (lift 1)).1 := by
  have hseq : (coordinates (lift 0)).2 = (coordinates (lift 1)).2 := by
    funext n
    let f : unitInterval → ℚ := fun t => (coordinates (lift t)).2 n
    have hf : Continuous f :=
      (continuous_apply n).comp (continuous_snd.comp (continuous_coordinates.comp lift.continuous))
    have hr : IsPreconnected (f '' univ) := isPreconnected_univ.image f hf.continuousOn
    exact hr.subsingleton ⟨0, mem_univ _, rfl⟩ ⟨1, mem_univ _, rfl⟩
  have h0 := (lift 0).toAdd.property
  have h1 := (lift 1).toAdd.property
  change Tendsto (fun n => ((coordinates (lift 0)).2 n : ℝ)) atTop
    (𝓝 (coordinates (lift 0)).1) at h0
  change Tendsto (fun n => ((coordinates (lift 1)).2 n : ℝ)) atTop
    (𝓝 (coordinates (lift 1)).1) at h1
  rw [hseq] at h0
  exact tendsto_nhds_unique h0 h1

end OMA.S_mo_358376

open OMA.S_mo_358376 in
theorem OMA.solution : type_of% @OMA.S_mo_358376.main := by
  classical
  have hmetrizable : TopologicalSpace.MetrizableSpace SequenceSpace :=
    (show IsEmbedding coordinates from IsEmbedding.subtypeVal).metrizableSpace
  refine ⟨ZeroLimit, SequenceSpace, inferInstance, inferInstance, inferInstance,
    inferInstance, hmetrizable, inferInstance, inferInstance, ?_, ?_⟩
  · intro x
    have heq : MulAction.orbit ZeroLimit x =
        (fun y : SequenceSpace => (coordinates y).1) ⁻¹' {(coordinates x).1} := by
      ext y
      exact mem_orbit_iff_limit_eq x y
    rw [heq]
    exact isClosed_singleton.preimage continuous_limit
  · let mk := Quotient.mk (MulAction.orbitRel ZeroLimit SequenceSpace)
    choose rep hrep using limit_surjective
    let cls : ℝ → Quotient (MulAction.orbitRel ZeroLimit SequenceSpace) :=
      fun r => mk (rep r)
    have hcls (x : SequenceSpace) : cls (coordinates x).1 = mk x := by
      apply Quotient.sound
      exact (mem_orbit_iff_limit_eq x (rep (coordinates x).1)).mpr (hrep _)
    have hc : Continuous cls := by
      apply (isOpenMap_limit.isQuotientMap continuous_limit limit_surjective).continuous_iff.mpr
      have heq : cls ∘ (fun x : SequenceSpace => (coordinates x).1) = mk := funext hcls
      rw [heq]
      exact continuous_quotient_mk'
    refine ⟨⟨cls ∘ Subtype.val, hc.comp continuous_subtype_val⟩, ?_⟩
    rintro ⟨lift, hlift⟩
    have hlimit (t : unitInterval) : (coordinates (lift t)).1 = (t : ℝ) := by
      have heq : mk (lift t) = mk (rep (t : ℝ)) := hlift t
      have horbit := Quotient.exact heq
      exact ((mem_orbit_iff_limit_eq (rep (t : ℝ)) (lift t)).mp horbit).trans (hrep _)
    have h := path_constant_at_endpoints lift
    rw [hlimit 0, hlimit 1] at h
    exact zero_ne_one h
