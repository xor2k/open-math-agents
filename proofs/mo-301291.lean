import OMAStatements.S_mo_301291
import Mathlib

namespace P301291

open OMA.S_mo_301291 Filter Topology

noncomputable def inv0 (z : Fin 3 → ℂ) : Fin 3 → ℂ := fun i => if i = 0 then (z 0)⁻¹ else z i

def U0 : Set (Fin 3 → ℂ) := {z | z 0 ≠ 0}

lemma inv0_maps : Set.MapsTo inv0 U0 U0 := by
  intro z hz
  simp only [U0, Set.mem_ofPred_eq, inv0] at hz ⊢
  exact inv_ne_zero hz

lemma inv0_inv : Set.LeftInvOn inv0 inv0 U0 := by
  intro z _
  funext i
  by_cases hi : i = 0
  · subst hi; simp [inv0]
  · simp [inv0, hi]

lemma inv0_smooth (k : ℕ) : ContDiffOn ℂ k inv0 U0 := by
  rw [contDiffOn_pi]
  intro i
  by_cases hi : i = 0
  · simp only [inv0, hi, if_true]
    exact ContDiffOn.inv (contDiff_apply ℂ ℂ (0 : Fin 3)).contDiffOn fun z hz => hz
  · simp only [inv0, hi, if_false]
    exact (contDiff_apply ℂ ℂ i).contDiffOn

lemma diffeo_C : diffeoOn ℂ U0 U0 inv0 :=
  ⟨inv0, inv0_maps, inv0_maps, inv0_inv, inv0_inv, inv0_smooth, inv0_smooth⟩

lemma real_diffeo : ∃ f : (Fin 3 → ℂ) → (Fin (2 * 3) → ℝ), diffeoOn ℝ Set.univ Set.univ f := by
  have h : Module.finrank ℝ (Fin 3 → ℂ) = Module.finrank ℝ (Fin (2 * 3) → ℝ) := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
  let e := (LinearEquiv.ofFinrankEq _ _ h).toContinuousLinearEquiv
  refine ⟨e, e.symm, Set.mapsTo_univ _ _, Set.mapsTo_univ _ _, fun x _ => e.symm_apply_apply x,
    fun y _ => e.apply_symm_apply y, fun k => e.contDiff.contDiffOn,
    fun k => e.symm.contDiff.contDiffOn⟩

lemma dense_U0 : Dense U0 := by
  have : U0 = (Function.eval (0 : Fin 3) : (Fin 3 → ℂ) → ℂ) ⁻¹' ({0}ᶜ : Set ℂ) := rfl
  rw [this]
  exact (dense_compl_singleton (0 : ℂ)).preimage (isOpenMap_eval _)

lemma smooth_alg : Algebra.Smooth ℂ (MvPolynomial (Fin 3) ℂ ⧸ (⊥ : Ideal (MvPolynomial (Fin 3) ℂ))) := by
  have : Algebra.Smooth ℂ (MvPolynomial (Fin 3) ℂ) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.of_equiv (AlgEquiv.quotientBot ℂ _).symm

lemma no_ext (H : (Fin 3 → ℂ) → (Fin 3 → ℂ)) (hH : Continuous H) (he : Set.EqOn H inv0 U0) :
    False := by
  let f : ℂ → ℂ := fun t => H (Pi.single 0 t) 0
  have hs : Continuous (fun t : ℂ => (Pi.single (0 : Fin 3) t : Fin 3 → ℂ)) := by
    refine continuous_pi fun j => ?_
    by_cases hj : j = 0
    · subst hj; simp only [Pi.single_eq_same]; exact continuous_id'
    · simpa [Pi.single_apply, hj] using continuous_const
  have hf : Continuous f := (continuous_apply 0).comp (hH.comp hs)
  have h1 : Tendsto (fun t => ‖f t‖) (𝓝[≠] 0) (𝓝 ‖f 0‖) :=
    ((hf.norm.tendsto 0).mono_left nhdsWithin_le_nhds)
  have h2 : Tendsto (fun t : ℂ => ‖t⁻¹‖) (𝓝[≠] 0) atTop :=
    tendsto_norm_inv_nhdsNE_zero_atTop
  have h3 : (fun t : ℂ => ‖t⁻¹‖) =ᶠ[𝓝[≠] 0] (fun t => ‖f t‖) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hU : Pi.single (0 : Fin 3) t ∈ U0 := by simpa [U0] using ht
    simp only [f, he hU, inv0, Pi.single_eq_same, if_true]
  exact not_tendsto_nhds_of_tendsto_atTop (h2.congr' h3) _ h1


lemma open_U0 : IsOpen U0 :=
  isOpen_ne_fun (f := fun z : Fin 3 → ℂ => z 0) (continuous_apply 0) continuous_const

lemma X_univ : {z : Fin 3 → ℂ | ∀ p ∈ (⊥ : Ideal (MvPolynomial (Fin 3) ℂ)),
    MvPolynomial.eval z p = 0} = Set.univ := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro p hp
  rw [Ideal.mem_bot] at hp
  simp [hp]

end P301291

open P301291 in
theorem OMA.solution : type_of% @OMA.S_mo_301291.main := by
  intro hall
  have hI : (⊥ : Ideal (MvPolynomial (Fin 3) ℂ)).IsPrime := Ideal.isPrime_bot
  have h := hall 3 3 3 ⊥ ⊥ le_rfl hI hI smooth_alg smooth_alg
  dsimp only at h
  rw [X_univ] at h
  have hop : IsOpen ((fun x : (Set.univ : Set (Fin 3 → ℂ)) => x.val) ⁻¹' U0) :=
    open_U0.preimage continuous_subtype_val
  obtain ⟨H, hH, heq⟩ := h real_diffeo real_diffeo U0 U0 inv0 (Set.subset_univ _)
    (Set.subset_univ _) hop hop (by rw [dense_U0.closure_eq]) (by rw [dense_U0.closure_eq])
    diffeo_C
  obtain ⟨_, _, _, _, _, hk, _⟩ := hH
  exact no_ext H (continuousOn_univ.mp (hk 0).continuousOn) heq
