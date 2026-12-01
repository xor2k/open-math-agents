import OMAStatements.S_mo_499150

open OMA.S_mo_499150

theorem OMA.solution : type_of% @OMA.S_mo_499150.main := by
  constructor
  · intro P _ _ _ _
    let (m : P → P → P) : Decidable (orderedTable m) := by
      unfold orderedTable
      infer_instance
    let (m : P → P → P) : Decidable (hasIdentity m) := by
      unfold hasIdentity
      infer_instance
    refine ⟨Finset.univ.filter orderedTable,
      Finset.univ.filter (fun m => orderedTable m ∧ hasIdentity m), ?_, ?_⟩
    · intro m
      simp
    · intro m
      simp
  · intro P _ m
    constructor
    · rintro ⟨⟨hAssoc, hInverse, hComm⟩, hOrder⟩
      have hIdemMul (e f : P) (he : m e e = e) (hf : m f f = f) :
          m (m e f) (m e f) = m e f := by
        calc
          m (m e f) (m e f) = m e (m (m f e) f) := by
            rw [hAssoc e f (m e f), ← hAssoc f e f]
          _ = m e (m (m e f) f) := by rw [hComm f e hf he]
          _ = m e (m e f) := by rw [hAssoc e f f, hf]
          _ = m e f := by rw [← hAssoc e e f, he]
      have hIdem : ∀ a, m a a = a := by
        intro a
        obtain ⟨b, hLeft, _⟩ := hInverse a
        let p := m a b
        change m p a = a at hLeft
        have hp : m p p = p := by
          change m p (m a b) = m a b
          rw [← hAssoc p a b, hLeft]
        -- Compare the element with the idempotent that fixes it on the left.
        rcases le_total a p with h | h
        · obtain ⟨e, he, hFactor⟩ := (hOrder a p).mpr h
          simpa only [hFactor] using hIdemMul e p he hp
        · obtain ⟨e, he, hFactor⟩ := (hOrder p a).mpr h
          have hFix : m e a = a := calc
            m e a = m e (m p a) := congrArg (m e) hLeft.symm
            _ = m (m e p) a := (hAssoc e p a).symm
            _ = m p a := by rw [← hFactor, ← hAssoc e e a, he]
            _ = a := hLeft
          have hEq : p = a := hFactor.symm.trans hFix
          simpa only [hEq] using hp
      have hMulOfLe (a b : P) (h : a ≤ b) : m a b = a := by
        obtain ⟨e, _, hFactor⟩ := (hOrder a b).mpr h
        calc
          m a b = m (m e b) b := congrArg (fun x => m x b) hFactor.symm
          _ = m e (m b b) := hAssoc e b b
          _ = a := by rw [hIdem b, hFactor]
      intro a b
      rcases le_total a b with h | h
      · exact (hMulOfLe a b h).trans (min_eq_left h).symm
      · rw [hComm a b (hIdem a) (hIdem b), hMulOfLe b a h, min_eq_right h]
    · intro hMin
      have hm : m = min := by
        funext a b
        exact hMin a b
      subst m
      refine ⟨⟨min_assoc, ?_, ?_⟩, ?_⟩
      · intro a
        exact ⟨a, by simp, by simp⟩
      · intro a b _ _
        exact min_comm a b
      · intro a b
        constructor
        · rintro ⟨e, _, rfl⟩
          exact min_le_right e b
        · intro h
          exact ⟨a, min_self a, min_eq_left h⟩
