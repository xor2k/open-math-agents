import OMAStatements.S_mo_267604
import Mathlib

/-! Both sides are rank-three matroids given by independent sets (at most three elements, no
forbidden triple). A common extension would put the points 6 and 7 in the closures of the lines
01 and 23; two such flats of rank two meet in rank at most one, so 6 and 7 are parallel.  Then the
dependence of 4,5,6 transfers to 4,5,7, contradicting independence of 4,5,7. -/

namespace OMA.P267604
open OMA.S_mo_267604

instance (side : Bool) (I : Finset (Fin 8)) : Decidable (extensionIndep side I) := by
  unfold extensionIndep; infer_instance

set_option synthInstance.maxSize 200 in
set_option synthInstance.maxHeartbeats 200000 in
lemma ax_empty : ∀ side : Bool, extensionIndep side ∅ := by decide +kernel

set_option synthInstance.maxSize 200 in
set_option synthInstance.maxHeartbeats 200000 in
lemma ax_subset : ∀ side : Bool, ∀ I J : Finset (Fin 8), extensionIndep side J → I ⊆ J →
    extensionIndep side I := by decide +kernel

set_option synthInstance.maxSize 400 in
set_option synthInstance.maxHeartbeats 400000 in
lemma ax_aug : ∀ side : Bool, ∀ I J : Finset (Fin 8), extensionIndep side I → extensionIndep side J →
    I.card < J.card → ∃ e ∈ J, e ∉ I ∧ extensionIndep side (insert e I) := by decide +kernel

noncomputable def IM (side : Bool) : IndepMatroid (Fin 8) :=
  IndepMatroid.ofFinset (ground side : Set (Fin 8)) (extensionIndep side) (ax_empty side)
    (fun _ _ hJ hIJ => ax_subset side _ _ hJ hIJ) (fun _ _ hI hJ h => ax_aug side _ _ hI hJ h)
    (fun I hI => by
      intro x hx
      exact hI.1 hx)

noncomputable def mk (side : Bool) : Matroid (Fin 8) := (IM side).matroid

lemma mk_E (side : Bool) : (mk side).E = (ground side : Set (Fin 8)) := rfl

lemma mk_indep (side : Bool) (I : Finset (Fin 8)) :
    (mk side).Indep (I : Set (Fin 8)) ↔ extensionIndep side I := by
  unfold mk
  rw [IndepMatroid.matroid_indep_iff]
  exact IndepMatroid.ofFinset_indep _ _ _ _ _ _


lemma mem_cl {P : Matroid (Fin 8)} {I : Set (Fin 8)} {e : Fin 8} (hI : P.Indep I) (heI : e ∉ I)
    (he : e ∈ P.E) (h : ¬ P.Indep (insert e I)) : e ∈ P.closure I := by
  by_contra hc
  exact h ((hI.notMem_closure_iff_of_notMem heI he).mp hc)

lemma nmem_cl {P : Matroid (Fin 8)} {I : Set (Fin 8)} {e : Fin 8} (hI : P.Indep I) (heI : e ∉ I)
    (he : e ∈ P.E) (h : P.Indep (insert e I)) : e ∉ P.closure I :=
  (hI.notMem_closure_iff_of_notMem heI he).mpr h

lemma no_ext (P : Matroid (Fin 8)) (hL : P.restrict (ground false : Set (Fin 8)) = mk false)
    (hR : P.restrict (ground true : Set (Fin 8)) = mk true) : False := by
  have iL : ∀ I : Finset (Fin 8), extensionIndep false I → P.Indep (I : Set (Fin 8)) := by
    intro I hI
    have h := (mk_indep false I).mpr hI
    rw [← hL, Matroid.restrict_indep_iff] at h
    exact h.1
  have iR : ∀ I : Finset (Fin 8), extensionIndep true I → P.Indep (I : Set (Fin 8)) := by
    intro I hI
    have h := (mk_indep true I).mpr hI
    rw [← hR, Matroid.restrict_indep_iff] at h
    exact h.1
  have nL : ∀ I : Finset (Fin 8), ¬ extensionIndep false I → I ⊆ ground false →
      ¬ P.Indep (I : Set (Fin 8)) := by
    intro I hI hs h
    apply hI
    rw [← mk_indep, ← hL, Matroid.restrict_indep_iff]
    exact ⟨h, by exact_mod_cast hs⟩
  have nR : ∀ I : Finset (Fin 8), ¬ extensionIndep true I → I ⊆ ground true →
      ¬ P.Indep (I : Set (Fin 8)) := by
    intro I hI hs h
    apply hI
    rw [← mk_indep, ← hR, Matroid.restrict_indep_iff]
    exact ⟨h, by exact_mod_cast hs⟩
  have s6 : P.Indep ({6} : Set (Fin 8)) := by simpa using iL {6} (by decide)
  have s7 : P.Indep ({7} : Set (Fin 8)) := by simpa using iR {7} (by decide)
  have s2 : P.Indep ({2} : Set (Fin 8)) := by simpa using iL {2} (by decide)
  have e6 : (6 : Fin 8) ∈ P.E := s6.subset_ground (by simp)
  have e7 : (7 : Fin 8) ∈ P.E := s7.subset_ground (by simp)
  have p01 : P.Indep (insert 0 {1} : Set (Fin 8)) := by simpa using iL {0, 1} (by decide)
  have p23 : P.Indep (insert 3 {2} : Set (Fin 8)) := by
    have := iL {2, 3} (by decide)
    have e : (({2, 3} : Finset (Fin 8)) : Set (Fin 8)) = insert 3 {2} := by
      ext x; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto
    rwa [e] at this
  have p45 : P.Indep (insert 4 {5} : Set (Fin 8)) := by simpa using iL {4, 5} (by decide)
  -- 6 and 7 lie on the lines 01, 23; 6 lies on 45
  have c6a : (6 : Fin 8) ∈ P.closure (insert 0 {1}) := by
    refine mem_cl p01 (by simp) e6 ?_
    have := nL {0, 1, 6} (by decide) (by decide)
    have e : (({0, 1, 6} : Finset (Fin 8)) : Set (Fin 8)) = insert 6 (insert 0 {1}) := by
      ext x; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto
    rwa [e] at this
  have c7a : (7 : Fin 8) ∈ P.closure (insert 0 {1}) := by
    refine mem_cl p01 (by simp) e7 ?_
    have := nR {0, 1, 7} (by decide) (by decide)
    have e : (({0, 1, 7} : Finset (Fin 8)) : Set (Fin 8)) = insert 7 (insert 0 {1}) := by
      ext x; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto
    rwa [e] at this
  have c6b : (6 : Fin 8) ∈ P.closure (insert 3 {2}) := by
    refine mem_cl p23 (by simp) e6 ?_
    have := nL {2, 3, 6} (by decide) (by decide)
    have e : (({2, 3, 6} : Finset (Fin 8)) : Set (Fin 8)) = insert 6 (insert 3 {2}) := by
      ext x; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto
    rwa [e] at this
  have c7b : (7 : Fin 8) ∈ P.closure (insert 3 {2}) := by
    refine mem_cl p23 (by simp) e7 ?_
    have := nR {2, 3, 7} (by decide) (by decide)
    have e : (({2, 3, 7} : Finset (Fin 8)) : Set (Fin 8)) = insert 7 (insert 3 {2}) := by
      ext x; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto
    rwa [e] at this
  have c6c : (6 : Fin 8) ∈ P.closure (insert 4 {5}) := by
    refine mem_cl p45 (by simp) e6 ?_
    have := nL {4, 5, 6} (by decide) (by decide)
    have e : (({4, 5, 6} : Finset (Fin 8)) : Set (Fin 8)) = insert 6 (insert 4 {5}) := by
      ext x; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto
    rwa [e] at this
  -- independence facts
  have n62 : (6 : Fin 8) ∉ P.closure {2} := by
    refine nmem_cl s2 (by simp) e6 ?_
    have := iL {2, 6} (by decide)
    have e : (({2, 6} : Finset (Fin 8)) : Set (Fin 8)) = insert 6 {2} := by
      ext x; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto
    rwa [e] at this
  have n2 : (2 : Fin 8) ∉ P.closure (insert 0 {1}) := by
    refine nmem_cl p01 (by simp) (s2.subset_ground (by simp)) ?_
    have := iL {0, 1, 2} (by decide)
    have e : (({0, 1, 2} : Finset (Fin 8)) : Set (Fin 8)) = insert 2 (insert 0 {1}) := by
      ext x; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto
    rwa [e] at this
  have n7 : (7 : Fin 8) ∉ P.closure (insert 4 {5}) := by
    refine nmem_cl p45 (by simp) e7 ?_
    have := iR {4, 5, 7} (by decide)
    have e : (({4, 5, 7} : Finset (Fin 8)) : Set (Fin 8)) = insert 7 (insert 4 {5}) := by
      ext x; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto
    rwa [e] at this
  -- 7 lies in the closure of 6
  have h76 : (7 : Fin 8) ∈ P.closure {6} := by
    by_contra h7
    -- 3 in cl{2,6}
    have x1 := Matroid.closure_exchange (M := P) (e := 6) (f := 3) (X := {2}) ⟨c6b, n62⟩
    have sub1 : (insert 3 {2} : Set (Fin 8)) ⊆ P.closure (insert 6 {2}) := by
      rw [Set.insert_subset_iff]
      have hsub : (insert 6 {2} : Set (Fin 8)) ⊆ P.E := by
        rw [Set.insert_subset_iff]
        exact ⟨e6, Set.singleton_subset_iff.mpr (s2.subset_ground (by simp))⟩
      exact ⟨x1.1, Set.singleton_subset_iff.mpr ((P.subset_closure _ hsub) (show (2 : Fin 8) ∈ (insert 6 {2} : Set (Fin 8)) by simp))⟩
    have b1 : (7 : Fin 8) ∈ P.closure (insert 6 {2}) :=
      Matroid.closure_subset_closure_of_subset_closure sub1 c7b
    have b1' : (7 : Fin 8) ∈ P.closure (insert 2 {6}) := by rwa [Set.pair_comm] at b1
    have x2 := Matroid.closure_exchange (M := P) (e := 7) (f := 2) (X := {6}) ⟨b1', h7⟩
    have sub2 : (insert 7 {6} : Set (Fin 8)) ⊆ P.closure (insert 0 {1}) := by
      rw [Set.insert_subset_iff]
      exact ⟨c7a, by simpa using c6a⟩
    exact n2 (Matroid.closure_subset_closure_of_subset_closure sub2 x2.1)
  have sub3 : ({6} : Set (Fin 8)) ⊆ P.closure (insert 4 {5}) := by simpa using c6c
  exact n7 (Matroid.closure_subset_closure_of_subset_closure sub3 h76)

end OMA.P267604

theorem OMA.solution : type_of% @OMA.S_mo_267604.main := by
  refine ⟨OMA.P267604.mk false, OMA.P267604.mk true, OMA.P267604.mk_E false,
    OMA.P267604.mk_E true, fun I => OMA.P267604.mk_indep false I,
    fun I => OMA.P267604.mk_indep true I, ?_⟩
  rintro ⟨P, hL, hR⟩
  exact OMA.P267604.no_ext P hL hR
