import OMAReductions.R_Erdos789_erdos_789_variants_sq_isBigO_R2
import Mathlib.Combinatorics.Pigeonhole

/-!
# The dense case of Erdős Problem 789

Credit: @bigdegenenergy.
-/

open scoped Finset

-- After scaling, each bucket has width at most M. If its lower endpoint
-- is at least k*M, the sums for consecutive sizes through k cannot overlap.
private lemma scaled_sum_lt {B T S : Finset ℤ} {k : ℕ} {M L : ℤ}
    (hM : 0 < M) (hL : (k : ℤ) * M ≤ L) (hB : #B ≤ k)
    (hx : ∀ x ∈ B, L ≤ (k : ℤ) * x ∧ (k : ℤ) * x ≤ L + M)
    (hT : T ⊆ B) (hS : S ⊆ B) (hlt : #T < #S) :
    (k : ℤ) * (∑ x ∈ T, x) < (k : ℤ) * (∑ x ∈ S, x) := by
  have hu : (k : ℤ) * (∑ x ∈ T, x) ≤ (#T : ℤ) * (L + M) := by
    rw [Finset.mul_sum]
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_sum (s := T) (fun x hxT => (hx x (hT hxT)).2))
  have hl : (#S : ℤ) * L ≤ (k : ℤ) * (∑ x ∈ S, x) := by
    rw [Finset.mul_sum]
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_sum (s := S) (fun x hxS => (hx x (hS hxS)).1))
  have ht : #T < k := hlt.trans_le ((Finset.card_le_card hS).trans hB)
  have hm : (#T : ℤ) * M < (k : ℤ) * M := by
    exact mul_lt_mul_of_pos_right (by exact_mod_cast ht) hM
  have hL0 : 0 ≤ L := (mul_nonneg (by positivity) hM.le).trans hL
  have hc : (#T : ℤ) + 1 ≤ (#S : ℤ) := by exact_mod_cast hlt
  have hg := mul_le_mul_of_nonneg_right hc hL0
  calc
    _ ≤ (#T : ℤ) * (L + M) := hu
    _ < (#T : ℤ) * L + L := by linarith [mul_le_mul_of_nonneg_right (le_refl (k : ℤ)) hM.le, show (#T : ℤ) * (L + M) = (#T : ℤ) * L + (#T : ℤ) * M by ring]
    _ ≤ (#S : ℤ) * L := by simpa [add_mul] using hg
    _ ≤ _ := hl

theorem OMA.solution : OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R2.H1 := by
  intro A k _ hA hdense
  by_cases hk : k = 0
  · subst k
    refine ⟨∅, Finset.empty_subset _, Nat.zero_le _, ?_⟩
    intro T hT S hS _ _ _
    rw [Finset.subset_empty.mp hT, Finset.subset_empty.mp hS]
  obtain ⟨M, hM, hd⟩ := hdense
  let D := A.filter fun x => M ≤ x ∧ x ≤ 2 * M
  let q (x : ℤ) := ((k : ℤ) * (x - M)) / M
  let I := Finset.Icc (0 : ℤ) (k : ℤ)
  have hq : ∀ x ∈ D, q x ∈ I := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := (Finset.mem_filter.mp hx).2
    let z : ℤ := (k : ℤ) * (x - M)
    have hz₀ : 0 ≤ z := mul_nonneg (by positivity) (sub_nonneg.mpr hx₁)
    have hz₁ : z ≤ (k : ℤ) * M :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    change z / M ∈ Finset.Icc (0 : ℤ) (k : ℤ)
    refine Finset.mem_Icc.mpr ⟨Int.ediv_nonneg hz₀ hM.le, ?_⟩
    by_contra! hh
    have hmul := mul_lt_mul_of_pos_left hh hM
    have hrem := Int.emod_nonneg z (ne_of_gt hM)
    have heq : z % M + M * (z / M) = z := by
      simpa [mul_comm] using Int.emod_add_ediv_mul z M
    linarith [mul_comm (k : ℤ) M]
  have hcard : #I = k + 1 := by simp [I, Int.card_Icc]
  have hcount : #I * k ≤ #D := by
    have hk' : k + 1 ≤ 2 * k := by omega
    change #A ≤ 2 * #D at hd
    calc
      #I * k = (k + 1) * k := by rw [hcard]
      _ ≤ 2 * k * k := Nat.mul_le_mul_right k hk'
      _ ≤ #D := by
        have htwo : 2 * (2 * k * k) ≤ 2 * #D := by
          calc
            _ = 4 * k * k := by ring
            _ ≤ #A := hA
            _ ≤ _ := hd
        omega
  obtain ⟨i, hi, hF⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    hq (Finset.nonempty_iff_ne_empty.mpr (by simp [I])) hcount
  obtain ⟨B, hBF, hB⟩ := Finset.exists_subset_card_eq hF
  refine ⟨B, hBF.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)), hB.ge, ?_⟩
  let L : ℤ := (k : ℤ) * M + M * i
  have hi₀ : 0 ≤ i := (Finset.mem_Icc.mp hi).1
  have hL : (k : ℤ) * M ≤ L := le_add_of_nonneg_right (mul_nonneg hM.le hi₀)
  have hb : ∀ x ∈ B, L ≤ (k : ℤ) * x ∧ (k : ℤ) * x ≤ L + M := by
    intro x hx
    let z : ℤ := (k : ℤ) * (x - M)
    have hz : z / M = i := (Finset.mem_filter.mp (hBF hx)).2
    have heq : z % M + M * (z / M) = z := by
      simpa [mul_comm] using Int.emod_add_ediv_mul z M
    rw [hz] at heq
    have hr₀ := Int.emod_nonneg z (ne_of_gt hM)
    have hr₁ := Int.emod_lt_of_pos z hM
    dsimp [L]
    have hz' : z = (k : ℤ) * x - (k : ℤ) * M := mul_sub _ _ _
    constructor <;> linarith
  intro T hT S hS _ _ heq
  rcases lt_trichotomy #T #S with h | h | h
  · have hsum := scaled_sum_lt hM hL hB.le hb hT hS h
    rw [heq] at hsum
    exact (lt_irrefl _ hsum).elim
  · exact h
  · have hsum := scaled_sum_lt hM hL hB.le hb hS hT h
    rw [heq] at hsum
    exact (lt_irrefl _ hsum).elim
