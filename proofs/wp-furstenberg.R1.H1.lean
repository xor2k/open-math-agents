import OMAReductions.R_wp_furstenberg_R1
import Mathlib

open MeasureTheory OMA.S_wp_furstenberg

namespace OMA.FurstenbergAtomic

private def grandOrbit (x : Circle1) : Set Circle1 :=
  {y | ∃ a b c d : ℕ, (2 ^ a * 3 ^ b) • y = (2 ^ c * 3 ^ d) • x}

/-- A nonempty fiber of multiplication is a translate of its kernel. -/
private lemma finite_fiber {n : ℕ} (hn : 0 < n) (y : Circle1) :
    {x : Circle1 | n • x = y}.Finite := by
  by_cases h : ∃ x : Circle1, n • x = y
  · obtain ⟨x, hx⟩ := h
    refine ((AddCircle.finite_torsion (1 : ℝ) hn).image (fun z => z + x)).subset ?_
    intro z hz
    change n • z = y at hz
    refine ⟨z - x, ?_, sub_add_cancel z x⟩
    change n • (z - x) = 0
    rw [nsmul_sub, hz, hx, sub_self]
  · have hempty : {x : Circle1 | n • x = y} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun x hx => h ⟨x, hx⟩
    rw [hempty]
    exact Set.finite_empty

private lemma countable_grandOrbit (x : Circle1) : (grandOrbit x).Countable := by
  have h : grandOrbit x = ⋃ a : ℕ, ⋃ b : ℕ, ⋃ c : ℕ, ⋃ d : ℕ,
      {y : Circle1 | (2 ^ a * 3 ^ b) • y = (2 ^ c * 3 ^ d) • x} := by
    ext y
    simp only [grandOrbit, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [h]
  refine Set.countable_iUnion fun a => Set.countable_iUnion fun b =>
    Set.countable_iUnion fun c => Set.countable_iUnion fun d => ?_
  exact (finite_fiber (by positivity) ((2 ^ c * 3 ^ d) • x)).countable

private lemma preimage_grandOrbit (x : Circle1) (k : ℕ)
    (hk : ∀ a b : ℕ, ∃ c d : ℕ, (2 ^ a * 3 ^ b) * k = 2 ^ c * 3 ^ d) :
    mulBy k ⁻¹' grandOrbit x = grandOrbit x := by
  ext y
  change mulBy k y ∈ grandOrbit x ↔ y ∈ grandOrbit x
  constructor
  · rintro ⟨a, b, c, d, h⟩
    obtain ⟨a', b', hab⟩ := hk a b
    exact ⟨a', b', c, d, by simpa only [mulBy, ← mul_nsmul, Nat.mul_comm k, hab] using h⟩
  · rintro ⟨a, b, c, d, h⟩
    obtain ⟨c', d', hcd⟩ := hk c d
    refine ⟨a, b, c', d', ?_⟩
    simpa only [mulBy, ← mul_nsmul, Nat.mul_comm k, hcd] using congrArg (mulBy k) h

end OMA.FurstenbergAtomic

open OMA.FurstenbergAtomic in
theorem OMA.solution : OMA.R_wp_furstenberg_R1.H1 := by
  unfold OMA.R_wp_furstenberg_R1.H1
  intro hNonatomic μ hProb hTwo hThree hErgodic
  by_cases h : ∀ x : Circle1, μ {x} = 0
  · exact Or.inl (hNonatomic μ hProb hTwo hThree hErgodic h)
  · obtain ⟨x, hx⟩ := not_forall.mp h
    have hCount := countable_grandOrbit x
    have hxOrbit : x ∈ grandOrbit x := ⟨0, 0, 0, 0, rfl⟩
    have hPos : μ (grandOrbit x) ≠ 0 :=
      mt (measure_mono_null (Set.singleton_subset_iff.mpr hxOrbit)) hx
    have hInvTwo : mulBy 2 ⁻¹' grandOrbit x = grandOrbit x :=
      preimage_grandOrbit x 2 fun a b => ⟨a + 1, b, by rw [pow_succ]; ac_rfl⟩
    have hInvThree : mulBy 3 ⁻¹' grandOrbit x = grandOrbit x :=
      preimage_grandOrbit x 3 fun a b => ⟨a, b + 1, by rw [pow_succ]; ac_rfl⟩
    exact Or.inr ⟨grandOrbit x, hCount,
      (hErgodic _ hCount.measurableSet hInvTwo hInvThree).resolve_left hPos⟩
