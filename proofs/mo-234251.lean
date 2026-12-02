import OMAStatements.S_mo_234251
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_234251.main := by
  classical
  intro V
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * V)
  -- Pair each point in the lower half with its translate in the upper half.
  let d : ℝ := 2 * ((n : ℝ) + 1)
  have hd : 0 < d := by dsimp [d]; positivity
  let x (i : Fin n) : ℝ := (i.val : ℝ) / d
  let y (i : Fin n) : ℝ := x i + 1 / 2
  have hx₀ (i : Fin n) : 0 ≤ x i := div_nonneg (Nat.cast_nonneg _) hd.le
  have hx₁ (i : Fin n) : x i < 1 / 2 := by
    have hi : (i.val : ℝ) < (n : ℝ) := by exact_mod_cast i.isLt
    dsimp [x]
    apply (div_lt_iff₀ hd).2
    dsimp [d]
    linarith
  have hy₀ (i : Fin n) : 1 / 2 ≤ y i := by
    dsimp [y]
    linarith [hx₀ i]
  have hy₁ (i : Fin n) : y i < 1 := by
    dsimp [y]
    linarith [hx₁ i]
  have hx_inj : Function.Injective x := by
    intro i j h
    apply Fin.ext
    have h' : (i.val : ℝ) = (j.val : ℝ) := by
      simpa only [x, div_left_inj' hd.ne'] using h
    exact_mod_cast h'
  have hy_inj : Function.Injective y := by
    intro i j h
    apply hx_inj
    exact add_right_cancel h
  let I : Set ℝ := Set.Icc 0 1
  let P (i : Fin n) : Set ℝ := {x i, y i}
  have hP (i : Fin n) : P i ⊆ I := by
    intro z hz
    change z = x i ∨ z ∈ ({y i} : Set ℝ) at hz
    rcases hz with rfl | hz
    · exact ⟨hx₀ i, by linarith [hx₁ i]⟩
    · rw [Set.mem_singleton_iff] at hz
      subst z
      exact ⟨by linarith [hy₀ i], (hy₁ i).le⟩
  have hdisj : Pairwise (fun i j => Disjoint (P i) (P j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    have hi : z = x i ∨ z = y i := by simpa [P] using hzi
    have hj : z = x j ∨ z = y j := by simpa [P] using hzj
    rcases hi with rfl | rfl <;> rcases hj with h | h
    · exact hij (hx_inj h)
    · exact (not_lt_of_ge (hy₀ j)) (h ▸ hx₁ i)
    · exact (not_lt_of_ge (hy₀ i)) (h.symm ▸ hx₁ j)
    · exact hij (hy_inj h)
  let R : Set ℝ := I \ ⋃ i, P i
  have hR : R ⊆ I := fun _ hz => hz.1
  have hRne : R.Nonempty := by
    refine ⟨1, ⟨⟨by norm_num, le_rfl⟩, ?_⟩⟩
    intro hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    have h : (1 : ℝ) = x i ∨ (1 : ℝ) = y i := by simpa [P] using hi
    rcases h with h | h
    · linarith [hx₁ i]
    · linarith [hy₁ i]
  have hRP (i : Fin n) : Disjoint R (P i) :=
    Set.disjoint_left.mpr fun _ hz hi => hz.2 (Set.mem_iUnion.mpr ⟨i, hi⟩)
  let A : Fin (n + 1) → Set ℝ := Fin.cons R P
  refine ⟨n + 1, A, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [A] using hRne
    · simpa [A] using (show (P j).Nonempty from ⟨x j, by simp [P]⟩)
  · intro i j hij
    revert hij
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun h => (h rfl).elim
    · exact fun _ => by simpa [A] using hRP j
    · exact fun _ => by simpa [A] using (hRP i).symm
    · exact fun h => by simpa [A] using hdisj (fun e => h (congrArg Fin.succ e))
  · ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      revert hi
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [A, Fin.cons_zero] using (show z ∈ R → z ∈ I from fun hz => hR hz)
      · simpa only [A, Fin.cons_succ] using (show z ∈ P j → z ∈ I from fun hz => hP j hz)
    · intro hz
      by_cases hp : z ∈ ⋃ i, P i
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
        exact ⟨j.succ, by simpa [A] using hj⟩
      · exact ⟨0, by simpa [A] using (show z ∈ R from ⟨hz, hp⟩)⟩
  · have hb₀ {S : Set ℝ} (hS : S ⊆ I) : BddBelow S := ⟨0, fun _ hz => (hS hz).1⟩
    have hb₁ {S : Set ℝ} (hS : S ⊆ I) : BddAbove S := ⟨1, fun _ hz => (hS hz).2⟩
    have hRosc : 0 ≤ sSup R - sInf R :=
      sub_nonneg.mpr (csInf_le_csSup hRne (hb₀ hR) (hb₁ hR))
    have hPosc (i : Fin n) : 1 / 2 ≤ sSup (P i) - sInf (P i) := by
      have hlo : sInf (P i) ≤ x i := csInf_le (hb₀ (hP i)) (by simp [P])
      have hhi : y i ≤ sSup (P i) := le_csSup (hb₁ (hP i)) (by simp [P])
      dsimp [y] at hhi
      linarith
    have hsum : (n : ℝ) / 2 ≤ ∑ i : Fin n, (sSup (P i) - sInf (P i)) := by
      calc
        (n : ℝ) / 2 = ∑ _i : Fin n, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
        _ ≤ _ := Finset.sum_le_sum fun i _ => hPosc i
    rw [Fin.sum_univ_succ]
    simp only [A, Fin.cons_zero, Fin.cons_succ]
    linarith
