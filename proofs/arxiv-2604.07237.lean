import OMAStatements.S_arxiv_2604_07237

open OMA.S_arxiv_2604_07237

private lemma dist_le_walk_length_mul {X : Type*} [MetricSpace X] {R : ℝ}
    {U : Set X} {a b : U} (p : (stepGraph R U).Walk a b) :
    dist a.val b.val ≤ (p.length : ℝ) * R := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have hstep : dist a.val b.val ≤ R := hab.2
    calc
      dist a.val c.val ≤ dist a.val b.val + dist b.val c.val := dist_triangle _ _ _
      _ ≤ R + (p.length : ℝ) * R := add_le_add hstep ih
      _ = ((SimpleGraph.Walk.cons hab p).length : ℝ) * R := by
        simp [Nat.cast_add, add_mul, add_comm]

-- adapted from `length_le_two_connected` in proofs/gillibert-geodesic-deletion.R1.H1.lean
private lemma path_support_card {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Path a b) :
    p.val.support.toFinset.card = p.val.length + 1 := by
  rw [List.toFinset_card_of_nodup p.property.support_nodup, SimpleGraph.Walk.length_support]

private lemma dist_le_component_card_mul {X : Type*} [MetricSpace X] {R : ℝ}
    (hR : 0 ≤ R) {U : Set X} (C : (stepGraph R U).ConnectedComponent) {N : ℕ}
    (hN : C.supp.encard ≤ N) {a b : U} (ha : a ∈ C.supp) (hb : b ∈ C.supp) :
    dist a.val b.val ≤ (N : ℝ) * R := by
  classical
  apply (C.reachable_of_mem_supp ha hb).elim_path
  intro p
  have hsubset : (↑p.val.support.toFinset : Set U) ⊆ C.supp := by
    intro c hc
    have hmem : c ∈ p.val.support := by simpa using hc
    have hac : (stepGraph R U).Reachable a c := (p.val.takeUntil c hmem).reachable
    exact (SimpleGraph.ConnectedComponent.sound hac).symm.trans ha
  have hcard := (Set.encard_mono hsubset).trans hN
  rw [Set.encard_coe_eq_coe_finsetCard, path_support_card] at hcard
  have hlen : p.val.length ≤ N := by
    exact Nat.le_of_succ_le (by exact_mod_cast hcard)
  exact (dist_le_walk_length_mul p.val).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hR)

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_07237.main := by
  intro X _ d _ hcomponents r hr
  let R : ℝ := r + 1
  have hrR : r < R := lt_add_of_pos_right r zero_lt_one
  have hR : 0 < R := hr.trans hrR
  obtain ⟨U, N, hcover, hcard⟩ := hcomponents R hR
  let family (i : Fin (d + 1)) : Set (Set X) :=
    Set.range (fun C : (stepGraph R (U i)).ConnectedComponent => Subtype.val '' C.supp)
  refine ⟨family, (N : ℝ) * R, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hcover x
    let a : U i := ⟨x, hi⟩
    let C := (stepGraph R (U i)).connectedComponentMk a
    exact ⟨i, Subtype.val '' C.supp, ⟨C, rfl⟩, ⟨a, rfl, rfl⟩⟩
  · rintro i _ ⟨C, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact dist_le_component_card_mul hR.le C (hcard i C) ha hb
  · rintro i _ _ ⟨C, rfl⟩ ⟨D, rfl⟩ hCD
    refine ⟨R, hrR, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    by_contra! hdist
    have hab : (stepGraph R (U i)).Reachable a b := by
      by_cases heq : a = b
      · subst b
        exact SimpleGraph.Reachable.rfl
      · exact SimpleGraph.Adj.reachable ⟨heq, hdist.le⟩
    have heq : C = D := ha.symm.trans ((SimpleGraph.ConnectedComponent.sound hab).trans hb)
    exact hCD (congrArg (fun C : (stepGraph R (U i)).ConnectedComponent =>
      Subtype.val '' C.supp) heq)
