import OMAStatements.S_mo_404791

open OMA.S_mo_404791

namespace OMA.P_mo_404791

lemma late {S : Set ℕ} (h : S.Finite) : ∃ N, ∀ s ≥ N, s ∉ S := by
  obtain ⟨b, hb⟩ := h.bddAbove
  exact ⟨b + 1, fun s hs hm => by have := hb hm; omega⟩

def fiber (T : Set ℕ) {d : ℕ} (a : ℕ → Fin (d + 1)) (b : Fin (d + 1)) : Set ℕ :=
  {s | s ∈ T ∧ a s = b}

lemma exists_next {d : ℕ} (T : Set ℕ) (a : ℕ → Fin (d + 1)) :
    ∃ b, (T.Infinite → (fiber T a b).Infinite) ∧
      ∀ c, (fiber T a c).Infinite → b ≤ c := by
  classical
  let S : Set (Fin (d + 1)) := {b | (fiber T a b).Infinite}
  by_cases h : S.Nonempty
  · let b := wellFounded_lt.min S h
    exact ⟨b, fun _ => wellFounded_lt.min_mem S h, fun c hc =>
      wellFounded_lt.min_le (s := S) hc⟩
  · have hf : ∀ b, (fiber T a b).Finite := fun b => Set.not_infinite.1 fun hb => h ⟨b, hb⟩
    have ht : T.Finite := (Set.finite_iUnion hf).subset fun s hs =>
      Set.mem_iUnion.2 ⟨a s, hs, rfl⟩
    exact ⟨0, fun ht' => (ht' ht).elim, fun c hc => (hc (hf c)).elim⟩

noncomputable def next {d : ℕ} (T : Set ℕ) (a : ℕ → Fin (d + 1)) : Fin (d + 1) :=
  (exists_next T a).choose

noncomputable def stages {d : ℕ} (δ : ℕ → ℕ → Fin (d + 1)) : ℕ → Set ℕ
  | 0 => Set.univ
  | n + 1 => fiber (stages δ n) (fun s => δ s n) (next (stages δ n) (fun s => δ s n))

lemma true_path (d : ℕ) (δ : ℕ → ℕ → Fin (d + 1)) :
    ∃! f : ℕ → Fin (d + 1), IsTruePath δ f := by
  classical
  let f n := next (stages δ n) (fun s => δ s n)
  have hi (n) : (stages δ n).Infinite := by
    induction n with
    | zero => exact Set.infinite_univ
    | succ n ih => exact (exists_next _ _).choose_spec.1 ih
  have hp (n s) : s ∈ stages δ n ↔ ∀ i < n, δ s i = f i := by
    induction n with
    | zero => simp [stages]
    | succ n ih =>
      change (s ∈ stages δ n ∧ δ s n = f n) ↔ _
      rw [ih]
      exact ⟨fun ⟨h, hn⟩ i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact h i hi
        · exact hn,
        fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩⟩
  have hb (j) : ∃ N, ∀ s ≥ N, (∀ i < j, δ s i = f i) → f j ≤ δ s j := by
    let bad (b : Fin (d + 1)) :=
      if b < f j then fiber (stages δ j) (fun s => δ s j) b else ∅
    have hf (b) : (bad b).Finite := by
      by_cases h : b < f j
      · simp only [bad, if_pos h]
        exact Set.not_infinite.1 fun hi => (not_le_of_gt h) ((exists_next _ _).choose_spec.2 b hi)
      · simp [bad, h]
    obtain ⟨N, hN⟩ := late (Set.finite_iUnion hf)
    refine ⟨N, fun s hs h => le_of_not_gt fun hlt => hN s hs ?_⟩
    exact Set.mem_iUnion.2 ⟨δ s j, by simpa only [bad, if_pos hlt] using
      (show s ∈ fiber (stages δ j) (fun s => δ s j) (δ s j) from ⟨(hp j s).2 h, rfl⟩)⟩
  have ht : IsTruePath δ f := by
    refine ⟨fun n S => ?_, fun n => ?_⟩
    · obtain ⟨s, hs, hlt⟩ := (hi n).exists_gt S
      exact ⟨s, hlt.le, (hp n s).1 hs⟩
    · induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        obtain ⟨N, hN⟩ := ih
        obtain ⟨M, hM⟩ := hb n
        refine ⟨max N M, fun s hs j hj h => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hN s (le_max_left _ _ |>.trans hs) j hj h
        · exact hM s (le_max_right _ _ |>.trans hs) h
  refine ⟨f, ht, fun g hg => funext fun j => ?_⟩
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have compare (u v : ℕ → Fin (d + 1)) (hu : IsTruePath δ u)
        (hv : IsTruePath δ v) (he : ∀ i < j, u i = v i) : u j ≤ v j := by
      obtain ⟨N, hN⟩ := hu.2 (j + 1)
      obtain ⟨s, hs, hs'⟩ := hv.1 (j + 1) N
      rw [← hs' j (by omega)]
      exact hN s hs j (by omega) fun i hi => (hs' i (by omega)).trans (he i hi).symm
    exact le_antisymm (compare g f hg ht ih) (compare f g ht hg fun i hi => (ih i hi).symm)

end OMA.P_mo_404791

open OMA.P_mo_404791

theorem OMA.solution : type_of% @OMA.S_mo_404791.main := by
  classical
  refine ⟨true_path, ?_, ?_⟩
  · intro A acted r hA hf hadd hr
    have quiet (i : ℕ) : ∃ S, ∀ s ≥ S, ∀ e < i, acted s ≠ some e := by
      induction i with
      | zero => exact ⟨0, by simp⟩
      | succ i ih =>
        obtain ⟨S, hS⟩ := ih
        obtain ⟨T, hT⟩ := late (hf i S hS)
        refine ⟨max S T, fun s hs e he => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
        · exact hS s (le_max_left _ _ |>.trans hs) e he
        · exact hT s (le_max_right _ _ |>.trans hs)
    refine ⟨fun e => ?_, fun i => ?_⟩
    · obtain ⟨S, hS⟩ := quiet e
      exact hf e S hS
    · obtain ⟨S, hS⟩ := quiet (i + 1)
      have hq s (hs : S ≤ s) e (he : e ≤ i) := hS s hs e (by omega)
      refine ⟨S, hq, ?_⟩
      have stable (s) (hs : S ≤ s) :
          r i s = r i S ∧ ∀ x < r i S, x ∈ A s ↔ x ∈ A S := by
        induction s, hs using Nat.le_induction with
        | base => exact ⟨rfl, fun _ _ => Iff.rfl⟩
        | succ s hs ih =>
          refine ⟨(hr i s (hq s hs)).trans ih.1, fun x hx => ?_⟩
          rw [← ih.2 x hx]
          refine ⟨fun h => ?_, fun h => hA s h⟩
          by_contra hn
          obtain ⟨e, he, hle⟩ := hadd s x h hn
          have hgt : i < e := lt_of_not_ge fun h => hq s hs e h he
          exact (not_le_of_gt hx) (ih.1 ▸ hle i hgt)
      exact ⟨fun s hs => (stable s hs).1, fun s hs => (stable s hs).2⟩
  · intro W hW
    have pick (e : ℕ) : ∃ x, 2 * e ≤ x ∧
        (Set.Infinite (⋃ s, (W e s : Set ℕ)) → ∃ s, x ∈ W e s) := by
      by_cases h : Set.Infinite (⋃ s, (W e s : Set ℕ))
      · obtain ⟨x, hx, hlt⟩ := h.exists_gt (2 * e)
        exact ⟨x, hlt.le, fun _ => Set.mem_iUnion.1 hx⟩
      · exact ⟨2 * e, le_rfl, fun hi => (h hi).elim⟩
    choose f hf hw using pick
    let A s := (Finset.range s).image f
    have mono : Monotone A := fun s t h => Finset.image_subset_image (Finset.range_mono h)
    have bound (n s) : (A s ∩ Finset.range (2 * n)).card ≤ n := by
      have sub : A s ∩ Finset.range (2 * n) ⊆ A n := by
        intro x hx
        obtain ⟨ha, hn⟩ := Finset.mem_inter.1 hx
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 ha
        have := Finset.mem_range.1 hn
        have := hf e
        exact Finset.mem_image.2 ⟨e, Finset.mem_range.2 (by omega), rfl⟩
      exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq (Finset.card_range n))
    refine ⟨A, fun s => mono (by omega), ?_, bound, ?_⟩
    · intro e he
      obtain ⟨s, hs⟩ := hw e he
      let t := max s (e + 1)
      have hm : Monotone (W e) := monotone_nat_of_le_succ (hW e)
      refine ⟨t, f e, hm (le_max_left _ _) hs, Finset.mem_image.2 ⟨e, ?_, rfl⟩⟩
      exact Finset.mem_range.2 (by dsimp [t]; omega)
    · intro hc
      obtain ⟨B, hB⟩ := late hc
      let n := B + 1
      have sub : Finset.Ico B (2 * n) ⊆ A n ∩ Finset.range (2 * n) := by
        intro x hx
        obtain ⟨hxB, hxn⟩ := Finset.mem_Ico.1 hx
        have hu : x ∈ ⋃ s, (A s : Set ℕ) := by simpa using hB x hxB
        obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hu
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hs
        have := hf e
        exact Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨e, Finset.mem_range.2 (by omega), rfl⟩,
          Finset.mem_range.2 hxn⟩
      have hc' := (Finset.card_le_card sub).trans (bound n n)
      rw [Nat.card_Ico] at hc'
      dsimp [n] at hc'
      omega
