import OMAStatements.S_mo_294117

/-!
# Invariant transverse measures vanish on wandering (Denjoy) regions

Source: https://mathoverflow.net/questions/294117
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The question asks whether a singular surface foliation carries an invariant transverse measure
after removing disks such as Denjoy blow-up bigons. Scope formalized here: the measure-theoretic
reason the Denjoy regions must be removed. Through a first return map f of a transversal, an
invariant transverse measure is a finite f-invariant measure mu. main proves: if a measurable set
I is wandering (the preimages of I under the iterates of f are pairwise disjoint), then mu I = 0.
So no invariant transverse measure charges a Denjoy gap, and any such measure lives on the
complement F_0. Existence of the subsurface F_0 and the topology of F - F_0 are not formalized.
-/

open OMA.S_mo_294117
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_294117.main := by
  intro X _ μ _ f hf I hI hdisj
  by_contra hne
  have hmeas : ∀ n : ℕ, MeasurableSet (f^[n] ⁻¹' I) := fun n => (hf.iterate n).measurable hI
  have hU : μ (⋃ n : ℕ, f^[n] ⁻¹' I) = ∑' n : ℕ, μ (f^[n] ⁻¹' I) :=
    measure_iUnion (fun m n hmn => hdisj m n hmn) hmeas
  have hconst : ∀ n : ℕ, μ (f^[n] ⁻¹' I) = μ I := fun n =>
    (hf.iterate n).measure_preimage hI.nullMeasurableSet
  simp_rw [hconst] at hU
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at hU
  exact (measure_ne_top μ _) hU
