import OMAStatements.S_arxiv_2408_09910

open Set
open OMA.S_arxiv_2408_09910 renaming Circle → RotationCircle

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09910.main := by
  intro a ha e τ hτ
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let α : RotationCircle := a
  have hmul : DenseRange (fun n : ℕ => n • α) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr ha)
  have horbit (r : RotationCircle) : DenseRange (fun n : ℕ => e (r + (n + 1) • α)) := by
    let f := ((Homeomorph.addRight α).trans (Homeomorph.addLeft r)).trans e
    simpa [f, Function.comp_def, add_nsmul] using
      f.surjective.denseRange.comp hmul f.continuous
  let U (n : ℕ) : Set (RotationCircle × RotationCircle) :=
    {p | dist (e (p.1 + (n + 1) • α)) p.2 < τ}
  have hUopen (n : ℕ) : IsOpen (U n) :=
    isOpen_lt ((e.continuous.comp (continuous_fst.add continuous_const)).dist continuous_snd)
      continuous_const
  have hcover : (univ : Set (RotationCircle × RotationCircle)) ⊆ ⋃ n, U n := by
    intro p _
    obtain ⟨n, hn⟩ := (horbit p.1).exists_mem_open Metric.isOpen_ball
      ⟨p.2, Metric.mem_ball_self hτ⟩
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUopen hcover
  let N := t.sup id + 2
  have hwait (r s : RotationCircle) :
      ∃ k : ℕ, 0 < k ∧ k < N ∧ dist (e (r + k • α)) s < τ := by
    have hp := ht (mem_univ (r, s))
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    obtain ⟨hnt, hhit⟩ := mem_iUnion.mp hn
    have hle : n ≤ t.sup id := Finset.le_sup (f := id) hnt
    exact ⟨n + 1, Nat.succ_pos n, by dsimp [N]; omega, hhit⟩
  choose wait hpos hlt hhit using hwait
  refine ⟨N, fun r s => ?_⟩
  let visits : ℕ → ℕ := Nat.rec (wait r s) (fun _ n => n + wait (r + n • α) s)
  have hsucc (j : ℕ) :
      visits (j + 1) = visits j + wait (r + visits j • α) s := rfl
  refine ⟨visits, hpos r s, hlt r s, strictMono_nat_of_lt_succ (fun j => ?_), ?_, ?_⟩
  · rw [hsucc]
    exact Nat.lt_add_of_pos_right (hpos _ s)
  · intro j
    rw [hsucc, Nat.add_sub_cancel_left]
    exact hlt _ s
  · intro j
    cases j with
    | zero => exact hhit r s
    | succ j =>
      rw [hsucc, add_nsmul, ← add_assoc]
      exact hhit _ s
