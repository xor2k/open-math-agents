import OMAStatements.S_mo_19678
import Mathlib

namespace OMA_Helpers

open OMA.S_mo_19678

private def paired : Subring (ℕ × Bool → ℤ) where
  carrier := {f | ∃ N : ℕ, ∀ n ≥ N, f (n, false) = f (n, true)}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  one_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨max M N, fun n hn => ?_⟩
    change f (n, false) + g (n, false) = f (n, true) + g (n, true)
    rw [hM n (le_trans (le_max_left _ _) hn), hN n (le_trans (le_max_right _ _) hn)]
  mul_mem' := by
    rintro f g ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨max M N, fun n hn => ?_⟩
    change f (n, false) * g (n, false) = f (n, true) * g (n, true)
    rw [hM n (le_trans (le_max_left _ _) hn), hN n (le_trans (le_max_right _ _) hn)]
  neg_mem' := by
    rintro f ⟨N, hN⟩
    exact ⟨N, fun n hn => congrArg Neg.neg (hN n hn)⟩

private abbrev R := ↥paired

private def delta (i : ℕ × Bool) : R :=
  ⟨fun j => if j = i then 1 else 0, by
    refine ⟨i.1 + 1, fun n hn => ?_⟩
    have hne (b : Bool) : (n, b) ≠ i := by
      intro h
      have := congrArg Prod.fst h
      omega
    exact (if_neg (hne false)).trans (if_neg (hne true)).symm⟩

private theorem delta_mul (i j : ℕ × Bool) (h : i ≠ j) :
    delta i * delta j = 0 := by
  apply Subtype.ext
  funext k
  change (if k = i then (1 : ℤ) else 0) * (if k = j then 1 else 0) = 0
  by_cases hk : k = i
  · subst k
    simp [h]
  · simp [hk]

private def I : Ideal R := Ideal.span (Set.range delta)

private theorem delta_mem (i : ℕ × Bool) : delta i ∈ I :=
  Ideal.subset_span ⟨i, rfl⟩

private theorem basic_subset (i : ℕ × Bool) :
    (PrimeSpectrum.basicOpen (delta i) : Set (PrimeSpectrum R)) ⊆ U I := by
  intro p hp h
  exact (PrimeSpectrum.mem_basicOpen _ _).mp hp (h (delta_mem i))

private theorem exists_delta {p : PrimeSpectrum R} (hp : p ∈ U I) :
    ∃ i, delta i ∉ p.asIdeal := by
  by_contra! h
  exact hp (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i))

private theorem other_delta_mem {p : PrimeSpectrum R} {i j : ℕ × Bool}
    (hi : delta i ∉ p.asIdeal) (hij : i ≠ j) : delta j ∈ p.asIdeal := by
  have hmul : delta i * delta j ∈ p.asIdeal := by rw [delta_mul i j hij]; exact p.asIdeal.zero_mem
  exact ((p.isPrime.mul_mem_iff_mem_or_mem).mp hmul).resolve_left hi

private noncomputable def sectionValue (p : PrimeSpectrum R) :
    Localization.AtPrime p.asIdeal := by
  classical
  exact if ∃ n : ℕ, delta (n, true) ∉ p.asIdeal then 1 else 0

private theorem section_true {p : PrimeSpectrum R} {n : ℕ}
    (h : delta (n, true) ∉ p.asIdeal) : sectionValue p = 1 := by
  classical
  simp [sectionValue, show ∃ m : ℕ, delta (m, true) ∉ p.asIdeal from ⟨n, h⟩]

private theorem section_false {p : PrimeSpectrum R} {n : ℕ}
    (h : delta (n, false) ∉ p.asIdeal) : sectionValue p = 0 := by
  classical
  have hnone : ¬ ∃ m : ℕ, delta (m, true) ∉ p.asIdeal := by
    rintro ⟨m, hm⟩
    exact hm (other_delta_mem h (by simp))
  simp [sectionValue, hnone]

private theorem section_regular : IsRegularOn (U I) sectionValue := by
  intro p hp
  obtain ⟨⟨n, b⟩, hn⟩ := exists_delta hp
  refine ⟨PrimeSpectrum.basicOpen (delta (n, b)), PrimeSpectrum.isOpen_basicOpen,
    (PrimeSpectrum.mem_basicOpen _ _).mpr hn, basic_subset (n, b), ?_⟩
  cases b
  · refine ⟨0, 1, fun q hq => ⟨q.isPrime.one_notMem, ?_⟩⟩
    simp [section_false ((PrimeSpectrum.mem_basicOpen _ _).mp hq)]
  · refine ⟨1, 1, fun q hq => ⟨q.isPrime.one_notMem, ?_⟩⟩
    simp [section_true ((PrimeSpectrum.mem_basicOpen _ _).mp hq)]

private def coord (i : ℕ × Bool) : R →+* ℤ :=
  (Pi.evalRingHom (fun _ : ℕ × Bool => ℤ) i).comp paired.subtype

private def point (i : ℕ × Bool) : PrimeSpectrum R :=
  ⟨RingHom.ker (coord i), RingHom.ker_isPrime (coord i)⟩

private theorem point_mem {i : ℕ × Bool} {a : R} :
    a ∈ (point i).asIdeal ↔ coord i a = 0 :=
  RingHom.mem_ker

private theorem delta_not_mem_point (i : ℕ × Bool) : delta i ∉ (point i).asIdeal := by
  rw [point_mem]
  change (if i = i then (1 : ℤ) else 0) ≠ 0
  simp

private theorem point_open (i : ℕ × Bool) : point i ∈ U I :=
  basic_subset i ((PrimeSpectrum.mem_basicOpen _ _).mpr (delta_not_mem_point i))

private theorem coord_eq_of_map_eq (i : ℕ × Bool) {a b : R}
    (h : algebraMap R (Localization.AtPrime (point i).asIdeal) a =
      algebraMap R (Localization.AtPrime (point i).asIdeal) b) : coord i a = coord i b := by
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists (point i).asIdeal.primeCompl _).mp h
  have ht0 : coord i (t : R) ≠ 0 :=
    fun hz => (Ideal.mem_primeCompl_iff.mp t.property) (point_mem.mpr hz)
  have he := congrArg (coord i) ht
  simp only [map_mul] at he
  exact mul_left_cancel₀ ht0 he

private theorem counterexample :
    ¬ ∃ a s : R, s ∈ invertibleOn I ∧ ∀ p ∈ U I,
      algebraMap R (Localization.AtPrime p.asIdeal) s * sectionValue p =
        algebraMap R (Localization.AtPrime p.asIdeal) a := by
  rintro ⟨a, s, hs, h⟩
  obtain ⟨n, hn⟩ := a.property
  have hleft := h (point (n, false)) (point_open (n, false))
  rw [section_false (delta_not_mem_point (n, false)), mul_zero, ← map_zero (algebraMap R _)]
    at hleft
  have hright := h (point (n, true)) (point_open (n, true))
  rw [section_true (delta_not_mem_point (n, true)), mul_one] at hright
  have hzero : coord (n, false) a = 0 := by
    simpa using (coord_eq_of_map_eq (n, false) hleft).symm
  have heq : coord (n, false) a = coord (n, true) a := hn n le_rfl
  have hs0 : coord (n, true) s = 0 :=
    (coord_eq_of_map_eq (n, true) hright).trans (heq.symm.trans hzero)
  exact hs (point (n, true)) (point_open (n, true)) (point_mem.mpr hs0)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_19678.main := by
  intro h
  exact OMA_Helpers.counterexample (h _ _ _ OMA_Helpers.section_regular)
