import OMAReductions.R_wp_is_every_finitely_presented_periodic_group_finite_R1
import Mathlib

theorem OMA.solution : OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1.H1 := by
  intro h n s hs htor
  rcases n with _ | _ | n
  · exact Finite.of_surjective (PresentedGroup.mk s) (PresentedGroup.mk_surjective s)
  · have hcyclic : IsCyclic (PresentedGroup s) :=
      isCyclic_of_surjective (G' := FreeGroup (Fin 1))
        (PresentedGroup.mk s) (PresentedGroup.mk_surjective s)
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyclic
    simpa only [hg, Subgroup.coe_top, Set.finite_univ_iff] using (htor g).finite_zpowers
  · have hne : s.Nonempty := by
      by_contra hempty
      have he : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
      subst s
      let f : PresentedGroup (∅ : Set (FreeGroup (Fin (n + 2)))) →* Multiplicative ℤ :=
        PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd (1 : ℤ)) (by simp)
      have horder := f.isOfFinOrder (htor (PresentedGroup.of (0 : Fin (n + 2))))
      have hf : f (PresentedGroup.of (0 : Fin (n + 2))) = Multiplicative.ofAdd (1 : ℤ) := by
        simp [f]
      rw [hf] at horder
      exact not_isOfFinOrder_of_isMulTorsionFree (by decide) horder
    have hcoe : (hs.toFinset : Set (FreeGroup (Fin (n + 2)))) = s := hs.coe_toFinset
    rw [← hcoe] at htor ⊢
    exact h (n + 2) hs.toFinset (by omega) (hs.toFinset_nonempty.mpr hne) htor
