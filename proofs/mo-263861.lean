import OMAStatements.S_mo_263861

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_263861

private theorem continuous_pathLength (k : ℕ) (q : Plane) :
    Continuous (fun z : Plane × (Fin k → Plane) => pathLength k z.1 q z.2) := by
  induction k with
  | zero =>
      exact continuous_fst.dist continuous_const
  | succ k ih =>
      have hfirst : Continuous (fun z : Plane × (Fin (k + 1) → Plane) => z.2 0) :=
        (continuous_apply 0).comp continuous_snd
      have htail : Continuous (fun z : Plane × (Fin (k + 1) → Plane) =>
          fun j : Fin k => z.2 j.succ) :=
        continuous_pi fun j => (continuous_apply j.succ).comp continuous_snd
      change Continuous (fun z : Plane × (Fin (k + 1) → Plane) => dist z.1 (z.2 0) +
        pathLength k (z.2 0) q (fun j => z.2 j.succ))
      exact (continuous_fst.dist hfirst).add (ih.comp (hfirst.prodMk htail))

private theorem hopVolume_succ (k : ℕ) (p q : Plane) (L : ℝ) :
    hopVolume (k + 1) p q L = ∫⁻ x : Plane, hopVolume k x q (L - dist p x) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0
  let s : Set (Plane × (Fin k → Plane)) :=
    {z | pathLength k z.1 q z.2 ≤ L - dist p z.1}
  have hs : MeasurableSet s :=
    (isClosed_le (continuous_pathLength k q)
      (continuous_const.sub (continuous_const.dist continuous_fst))).measurableSet
  have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ _
  have hpre : e ⁻¹' s = {xs | pathLength (k + 1) p q xs ≤ L} := by
    ext xs
    change (pathLength k (xs 0) q (fun j => xs j.succ) ≤ L - dist p (xs 0)) ↔
      (dist p (xs 0) + pathLength k (xs 0) q (fun j => xs j.succ) ≤ L)
    exact le_sub_iff_add_le'
  rw [hopVolume, ← hpre, he.measure_preimage_equiv s, Measure.volume_eq_prod,
    Measure.prod_apply hs]
  rfl

end OMA.S_mo_263861

open OMA.S_mo_263861 in
theorem OMA.solution : type_of% @OMA.S_mo_263861.main := by
  constructor
  · intro p q L
    by_cases h : dist p q ≤ L <;> simp [hopVolume, pathLength, h, volume_pi]
  · exact hopVolume_succ
