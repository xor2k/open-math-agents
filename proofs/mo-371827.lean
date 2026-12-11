import OMAStatements.S_mo_371827
import Mathlib.Tactic.Choose
import Mathlib.Data.Rat.Cast.Order

open OMA.S_mo_371827

namespace OMA.Mo371827

universe u v w

private theorem no_failure {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {P : Type v} [Preorder P] [Nonempty P] {A : Set C(X, ℝ)}
    (hnip : NIP A) : ¬ ForcesFailure P A := by
  classical
  rintro ⟨name, r, s, hrs, hshatter⟩
  choose q hq a ha using name.dense
  let p : ℕ → P := Nat.rec (Classical.choice ‹Nonempty P›) (fun n pn => q pn n)
  have hp : Antitone p := antitone_nat_of_succ_le (fun n => hq (p n) n)
  let f : ℕ → A := fun i => a (p i) i
  apply hnip (r : ℝ) (s : ℝ) (Rat.cast_strictMono hrs) f
  intro b
  let S (i : ℕ) : Set X :=
    {x | if b i then (f i : C(X, ℝ)) x ≤ (r : ℝ) else (s : ℝ) ≤ (f i : C(X, ℝ)) x}
  let T (n : ℕ) : Set X := ⋂ i : Fin n, S i
  have hclosed (i : ℕ) : IsClosed (S i) := by
    cases hb : b i
    · simpa [S, hb] using
        (isClosed_le (continuous_const : Continuous (fun _ : X => (s : ℝ)))
          (f i : C(X, ℝ)).continuous)
    · simpa [S, hb] using
        (isClosed_le (f i : C(X, ℝ)).continuous
          (continuous_const : Continuous (fun _ : X => (r : ℝ))))
  have hTclosed (n : ℕ) : IsClosed (T n) := isClosed_iInter (fun i => hclosed i)
  have hTnonempty (n : ℕ) : (T n).Nonempty := by
    have hdecide (i : Fin n) : name.value (p n) i (f i) :=
      name.persistent (hp (Nat.succ_le_of_lt i.isLt)) (ha (p i) i)
    obtain ⟨x, hx⟩ := hshatter (p n) n (fun i => f i) hdecide (fun i => b i)
    exact ⟨x, Set.mem_iInter.mpr hx⟩
  have hTantitone : Antitone T := by
    intro m n hmn x hx
    apply Set.mem_iInter.mpr
    intro i
    exact Set.mem_iInter.mp hx ⟨i, lt_of_lt_of_le i.isLt hmn⟩
  have hinter : (⋂ n, T n).Nonempty := by
    apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    all_goals first | exact hTnonempty | exact hTclosed |
      exact (fun n => hTantitone (Nat.le_succ n)) | exact (hTclosed 0).isCompact
  obtain ⟨x, hx⟩ := hinter
  refine ⟨x, fun i => ?_⟩
  exact Set.mem_iInter.mp (Set.mem_iInter.mp hx (i + 1)) ⟨i, Nat.lt_succ_self i⟩

private theorem collapse (A : Type u) [Nonempty A] :
    ∃ (P : Type (max u w)) (_ : Preorder P), Nonempty P ∧ Collapses P A := by
  classical
  let P := ULift.{w} (ℕ × (ℕ → A))
  let _ : Preorder P :=
    { le q p := p.down.1 ≤ q.down.1 ∧ ∀ i < p.down.1, q.down.2 i = p.down.2 i
      le_refl p := ⟨le_rfl, fun _ _ => rfl⟩
      le_trans _ _ _ hab hbc :=
        ⟨le_trans hbc.1 hab.1, fun i hi =>
          (hab.2 i (lt_of_lt_of_le hi hbc.1)).trans (hbc.2 i hi)⟩ }
  refine ⟨P, inferInstance, ⟨⟨0, fun _ => Classical.choice ‹Nonempty A›⟩⟩, ?_⟩
  let name : SequenceName P A :=
    { value := fun p n a => n < p.down.1 ∧ p.down.2 n = a
      unique := fun ha hb => ha.2.symm.trans hb.2
      persistent := fun h ha => ⟨lt_of_lt_of_le ha.1 h.1, (h.2 _ ha.1).trans ha.2⟩
      dense := fun p n =>
        ⟨⟨max p.down.1 (n + 1), p.down.2⟩, ⟨le_max_left _ _, fun _ _ => rfl⟩,
          p.down.2 n, lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _), rfl⟩ }
  refine ⟨name, fun p a => ?_⟩
  let q : P := ⟨p.down.1 + 1, fun i => if i < p.down.1 then p.down.2 i else a⟩
  refine ⟨q, ⟨Nat.le_succ _, ?_⟩, p.down.1, Nat.lt_succ_self _, ?_⟩
  · intro i hi
    simp [q, hi]
  · simp [q]

end OMA.Mo371827

theorem OMA.solution : type_of% @OMA.S_mo_371827.main := by
  constructor
  · rintro ⟨X, t, c, _, A, _, _, hnip, P, pre, hnonempty, _, hfailure⟩
    let _ := t
    let _ := c
    let _ := pre
    let _ := hnonempty
    exact OMA.Mo371827.no_failure hnip hfailure
  · intro X _ _ _ A _ huncountable hnip
    have _ : Nonempty A := by
      by_contra h
      let _ : IsEmpty A := not_nonempty_iff.mp h
      exact huncountable inferInstance
    obtain ⟨P, pre, hnonempty, hcollapse⟩ := OMA.Mo371827.collapse A
    let _ := pre
    refine ⟨P, pre, hnonempty, hcollapse, fun p => ?_⟩
    let _ : Nonempty (Set.Iic p) := ⟨⟨p, le_rfl⟩⟩
    exact OMA.Mo371827.no_failure hnip
