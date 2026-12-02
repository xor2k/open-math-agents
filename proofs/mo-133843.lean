import OMAStatements.S_mo_133843
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Compactness.Lindelof

open Set

universe u

/-- The weak topology on a real Hilbert space is Lindelöf by Riesz representation
and weak-star compactness of the closed dual balls. -/
private theorem weakHilbert_lindelof (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    IsLindelof (univ : Set (WeakSpace ℝ H)) := by
  let B (n : ℕ) : Set (WeakDual ℝ H) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (n : ℝ)
  have hB (n : ℕ) : IsCompact (B n) := WeakDual.isCompact_closedBall 0 n
  have hcover : (⋃ n, B n) = univ := by
    refine eq_univ_of_forall fun f => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ‖WeakDual.toStrongDual f‖
    refine mem_iUnion.mpr ⟨n, ?_⟩
    change WeakDual.toStrongDual f ∈ Metric.closedBall (0 : StrongDual ℝ H) (n : ℝ)
    simpa [Metric.mem_closedBall, dist_zero_right] using hn
  let r : WeakDual ℝ H → WeakSpace ℝ H :=
    fun f => toWeakSpace ℝ H ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual f))
  have hr : Continuous r := by
    apply WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ H).flip
    intro f
    obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective f
    convert WeakDual.eval_continuous v using 1
    ext g
    change inner ℝ v ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual g)) = g v
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, WeakDual.toStrongDual_apply]
  have hrs : Function.Surjective r :=
    (toWeakSpace ℝ H).surjective.comp <|
      (InnerProductSpace.toDual ℝ H).symm.surjective.comp WeakDual.toStrongDual.surjective
  have hL : IsLindelof (univ : Set (WeakDual ℝ H)) := by
    rw [← hcover]
    exact isLindelof_iUnion fun n => (hB n).isLindelof
  simpa only [image_univ, hrs.range_eq] using hL.image hr

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_133843.main) := by
  classical
  intro hmain
  let I := ULift ℝ
  let H := ↥(lp (fun _ : I => ℝ) 2)
  let W := WeakSpace ℝ H
  let P := {x : W // x ≠ 0}
  let e (i : I) : H := lp.single 2 i 1
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℝ (lp.single (E := fun _ : I => ℝ) 2 i 1) (lp.single 2 j 1) = _
    rw [lp.inner_single_left (𝕜 := ℝ)]
    simp [RCLike.inner_apply, lp.single_apply, Pi.single_apply]
  have hInfinite : ¬ FiniteDimensional ℝ H := by
    intro hfinite
    let : Finite I := he.linearIndependent.finite
    exact Set.not_countable_univ (Set.countable_univ (α := I))
  obtain ⟨f⟩ := hmain ℝ H hInfinite
  have hL : IsLindelof (univ : Set P) := by
    simpa only [image_univ, f.surjective.range_eq] using
      (weakHilbert_lindelof H).image f.continuous
  let U (i : I) : Set P := {x | (show H from x.val) i ≠ 0}
  have hU (i : I) : IsOpen (U i) := by
    have hc : Continuous (fun x : W => (show H from x) i) :=
      WeakBilin.eval_continuous (topDualPairing ℝ H).flip
        (lp.evalCLM ℝ (fun _ : I => ℝ) 2 i)
    exact isOpen_ne.preimage (hc.comp continuous_subtype_val)
  have hcover : (univ : Set P) ⊆ ⋃ i, U i := by
    intro x _
    by_contra hx
    apply x.property
    change (show H from x.val) = 0
    apply lp.ext
    funext i
    exact not_ne_iff.mp (fun hi => hx (mem_iUnion.mpr ⟨i, hi⟩))
  obtain ⟨s, hs, hsub⟩ := hL.elim_countable_subcover U hU hcover
  have hall : (univ : Set I) ⊆ s := by
    intro i _
    have hne : (e i : W) ≠ 0 := by
      intro hzero
      have hh := congrArg (fun x : H => x i) (show e i = 0 from hzero)
      simp [e] at hh
    let x : P := ⟨e i, hne⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hsub (mem_univ x))
    obtain ⟨hjs, hxj⟩ := mem_iUnion.mp hj
    change e i j ≠ 0 at hxj
    by_cases hji : j = i
    · simpa only [hji] using hjs
    · exact (hxj (lp.single_apply_ne 2 i 1 hji)).elim
  exact Set.not_countable_univ (hs.mono hall)
