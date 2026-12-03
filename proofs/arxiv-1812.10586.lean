import OMAStatements.S_arxiv_1812_10586

open OMA.S_arxiv_1812_10586

lemma OMA.S_arxiv_1812_10586.dualCutoff_exists {n : ℕ} (P : Fin n → Prop)
    (down : ∀ i j : Fin n, i ≤ j → P j → P i) :
    ∃ r : Fin (n + 1), ∀ i : Fin n, P i ↔ i.val < r.val := by
  classical
  have hn : ∀ i : Fin n, P i → i.val < n := fun i _ => i.isLt
  have hex : ∃ r : ℕ, ∀ i : Fin n, P i → i.val < r := ⟨n, hn⟩
  let r := Nat.find hex
  have hr : r ≤ n := Nat.find_min' hex hn
  refine ⟨⟨r, Nat.lt_succ_of_le hr⟩, ?_⟩
  intro i
  change P i ↔ i.val < r
  constructor
  · exact Nat.find_spec hex i
  · intro hi
    by_contra hne
    have hw : ∀ j : Fin n, P j → j.val < i.val := by
      intro j hj
      by_contra hji
      have hij : i ≤ j := by
        change i.val ≤ j.val
        omega
      exact hne (down i j hij hj)
    have hri : r ≤ i.val := Nat.find_min' hex hw
    exact (Nat.not_le_of_lt hi) hri

lemma OMA.S_arxiv_1812_10586.dualCutoff_le {n : ℕ} {a b : Fin (n + 1)}
    (h : ∀ i : Fin n, i.val < a.val → i.val < b.val) : a ≤ b := by
  change a.val ≤ b.val
  by_contra hab
  have hba : b.val < a.val := by omega
  have ha := a.isLt
  have hbn : b.val < n := by omega
  exact (Nat.lt_irrefl b.val) (h ⟨b.val, hbn⟩ hba)

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_10586.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n f
    have hex (j : Fin (n + 1)) :
        ∃ r : Fin (m + 1), ∀ i : Fin m, (f i).val < j.val ↔ i.val < r.val := by
      apply dualCutoff_exists
      intro i k hik hk
      have hfi : (f i).val ≤ (f k).val := f.monotone hik
      exact lt_of_le_of_lt hfi hk
    choose r hr using hex
    have hmono : Monotone r := by
      intro j k hjk
      apply dualCutoff_le
      intro i hi
      have hjk' : j.val ≤ k.val := hjk
      exact (hr k i).mp (lt_of_lt_of_le ((hr j i).mpr hi) hjk')
    have hzero : r 0 = 0 := by
      apply le_antisymm
      · apply dualCutoff_le
        intro i hi
        have hbad := (hr 0 i).mpr hi
        simp at hbad
      · change (0 : Fin (m + 1)).val ≤ (r 0).val
        simp
    have hlast : r (Fin.last n) = Fin.last m := by
      apply le_antisymm
      · change (r (Fin.last n)).val ≤ m
        exact Nat.le_of_lt_succ (r (Fin.last n)).isLt
      · apply dualCutoff_le
        intro i _
        exact (hr (Fin.last n) i).mp (f i).isLt
    let g : Regular n m := ⟨⟨r, hmono⟩, hzero, hlast⟩
    refine ⟨g, ?_, ?_⟩
    · exact fun i j => hr j i
    · intro g' hg'
      apply Subtype.ext
      apply DFunLike.ext
      intro j
      apply le_antisymm
      · apply dualCutoff_le
        intro i hi
        exact (hr j i).mp ((hg' i j).mpr hi)
      · apply dualCutoff_le
        intro i hi
        exact (hg' i j).mp ((hr j i).mpr hi)
  · intro m n g
    have hex (i : Fin m) :
        ∃ r : Fin ((n + 1) + 1), ∀ j : Fin (n + 1),
          (g.val j).val ≤ i.val ↔ j.val < r.val := by
      apply dualCutoff_exists
      intro j k hjk hk
      have hg : (g.val j).val ≤ (g.val k).val := g.val.monotone hjk
      exact le_trans hg hk
    choose r hr using hex
    have hrpos (i : Fin m) : 0 < (r i).val := by
      have hzero : (g.val 0).val ≤ i.val := by
        rw [g.property.1]
        simp
      simpa only [Fin.val_zero] using (hr i 0).mp hzero
    have hrbound (i : Fin m) : (r i).val ≤ n := by
      apply le_of_not_gt
      intro hlt
      have hi := (hr i (Fin.last n)).mpr hlt
      rw [g.property.2] at hi
      change m ≤ i.val at hi
      exact (Nat.not_le_of_lt i.isLt) hi
    let f : Singular m n :=
      ⟨fun i => ⟨(r i).val - 1, by
        have hp := hrpos i
        have hb := hrbound i
        omega⟩, by
        intro i k hik
        have h : r i ≤ r k := by
          apply dualCutoff_le
          intro j hj
          have hik' : i.val ≤ k.val := hik
          exact (hr k j).mp (le_trans ((hr i j).mpr hj) hik')
        change (r i).val ≤ (r k).val at h
        change (r i).val - 1 ≤ (r k).val - 1
        omega⟩
    have hf : IsDual f g := by
      intro i j
      change (r i).val - 1 < j.val ↔ i.val < (g.val j).val
      have hp := hrpos i
      constructor
      · intro h
        apply lt_of_not_ge
        intro hle
        have hj := (hr i j).mp hle
        omega
      · intro h
        have hj : ¬ j.val < (r i).val := by
          intro hlt
          exact (Nat.not_le_of_lt h) ((hr i j).mpr hlt)
        omega
    refine ⟨f, hf, ?_⟩
    intro f' hf'
    apply DFunLike.ext
    intro i
    apply Fin.ext
    have hrel (j : Fin (n + 1)) : (f' i).val < j.val ↔ (f i).val < j.val :=
      (hf' i j).trans (hf i j).symm
    apply le_antisymm
    · apply le_of_not_gt
      intro hlt
      exact (Nat.lt_irrefl _) ((hrel (Fin.castSucc (f' i))).mpr hlt)
    · apply le_of_not_gt
      intro hlt
      exact (Nat.lt_irrefl _) ((hrel (Fin.castSucc (f i))).mp hlt)
  · intro m i j
    rfl
  · intro m n k f g f' g' h h' i j
    change (f' (f i)).val < j.val ↔ i.val < (g.val (g'.val j)).val
    exact (h' (f i) j).trans (h i (g'.val j))
