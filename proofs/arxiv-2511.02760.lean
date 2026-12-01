import OMAStatements.S_arxiv_2511_02760

open OMA.S_arxiv_2511_02760

variable {V E : Type*}

private theorem within_of_le {n : Option ℕ} {i j : ℕ} (h : i ≤ j)
    (hj : Within n j) : Within n i :=
  fun m hm => h.trans (hj m hm)

private theorem within_some {m i : ℕ} : Within (some m) i ↔ i ≤ m := by
  simp [Within]

private theorem within_suffix {n : Option ℕ} {t : ℕ} (ht : Within n t) (i : ℕ) :
    Within (n.map fun m => m - t) i ↔ Within n (t + i) := by
  cases n with
  | none => simp [Within]
  | some m =>
    have htm := ht m rfl
    simp only [Option.map_some, within_some]
    omega

private theorem path_mem_forward {r s : E → V} {H K : Set V} {n : Option ℕ}
    {v : ℕ → V} {e : ℕ → Option E}
    (hereditary : ∀ a, r a ∈ H → s a ∈ H) (path : PathIn r s K n v e)
    {i j : ℕ} (hij : i ≤ j) (hj : Within n j) (hi : v i ∈ H) : v j ∈ H := by
  revert hj
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => hi
  | succ j _ ih =>
    intro hj
    obtain ⟨a, _, hr, hs⟩ := path.2 j hj
    rw [← hs]
    apply hereditary a
    rw [hr]
    exact ih (within_of_le (Nat.le_succ j) hj)

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_02760.main := by
  classical
  intro V E r s H hereditary saturated
  constructor
  · intro whole
    constructor
    · intro n v e path injective terminal
      have globalTerminal (m : ℕ) (hm : n = some m) (a : E) (hr : r a = v m) :
          s a ∉ (Set.univ : Set V) := by
        have hvm := path.1 m (by rw [hm]; exact within_some.mpr le_rfl)
        exact False.elim (terminal m hm a hr (hereditary a (hr ▸ hvm)))
      obtain ⟨m, w, f, detour, ⟨i, hi, hstart⟩, hend, hnew⟩ :=
        whole n v e ⟨fun _ _ => Set.mem_univ _, path.2⟩ injective globalTerminal
      refine ⟨m, w, f, ⟨?_, detour.2⟩, ⟨i, hi, hstart⟩, hend, hnew⟩
      intro j hj
      apply path_mem_forward hereditary detour (Nat.zero_le j) hj
      rw [hstart]
      exact path.1 i hi
    · intro n v e path injective terminal
      have globalTerminal (m : ℕ) (hm : n = some m) (a : E) (hr : r a = v m) :
          s a ∉ (Set.univ : Set V) := by
        have hvm := path.1 m (by rw [hm]; exact within_some.mpr le_rfl)
        apply False.elim
        apply hvm
        exact saturated (v m) ⟨a, hr⟩ (fun b hb => by simpa using terminal m hm b hb)
      obtain ⟨m, w, f, detour, hstart, ⟨j, hj, hend⟩, hnew⟩ :=
        whole n v e ⟨fun _ _ => Set.mem_univ _, path.2⟩ injective globalTerminal
      refine ⟨m, w, f, ⟨?_, detour.2⟩, hstart, ⟨j, hj, hend⟩, hnew⟩
      intro i hi hwi
      have hwm := path_mem_forward hereditary detour (within_some.mp hi)
        (within_some.mpr le_rfl) hwi
      exact path.1 j hj (hend ▸ hwm)
  · rintro ⟨inside, outside⟩ n v e path injective terminal
    by_cases hEntry : ∃ t, Within n t ∧ v t ∈ H
    · let t := Nat.find hEntry
      have ⟨ht, hvt⟩ : Within n t ∧ v t ∈ H := Nat.find_spec hEntry
      let n' := n.map fun m => m - t
      have shifted (i : ℕ) : Within n' i ↔ Within n (t + i) := within_suffix ht i
      have suffix : PathIn r s H n' (fun i => v (t + i)) (fun i => e (t + i)) := by
        refine ⟨?_, ?_⟩
        · intro i hi
          exact path_mem_forward hereditary path (Nat.le_add_right t i) ((shifted i).mp hi) hvt
        · intro i hi
          exact path.2 (t + i) ((shifted (i + 1)).mp hi)
      have suffixInjective : Set.InjOn (fun i => v (t + i)) {i | Within n' i} := by
        intro i hi j hj hij
        exact Nat.add_left_cancel (injective ((shifted i).mp hi) ((shifted j).mp hj) hij)
      have suffixTerminal (m : ℕ) (hm : n' = some m) (a : E) (hr : r a = v (t + m)) :
          s a ∉ H := by
        have hlength : n = some (t + m) := by
          cases n with
          | none => simp [n'] at hm
          | some length =>
            have hle := ht length rfl
            have hsub : length - t = m := by simpa [n'] using hm
            congr 1
            omega
        exact False.elim (terminal (t + m) hlength a hr (Set.mem_univ _))
      obtain ⟨m, w, f, detour, ⟨i, hi, hstart⟩, ⟨j, hj, hend⟩, k, hk, hnew⟩ :=
        inside n' _ _ suffix suffixInjective suffixTerminal
      refine ⟨m, w, f, ⟨fun _ _ => Set.mem_univ _, detour.2⟩,
        ⟨t + i, (shifted i).mp hi, hstart⟩, ⟨t + j, (shifted j).mp hj, hend⟩, k, hk, ?_⟩
      intro l hl
      by_cases htl : t ≤ l
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htl
        exact hnew d ((shifted (d + 1)).mpr hl)
      · intro heq
        obtain ⟨a, hfa, hra, _⟩ := detour.2 k (within_some.mpr (by omega))
        obtain ⟨b, heb, hrb, _⟩ := path.2 l hl
        have hab : a = b := Option.some.inj (hfa.symm.trans (heq.trans heb))
        have hvl : v l ∈ H := by
          rw [← hrb, ← hab, hra]
          exact detour.1 k (within_some.mpr hk.le)
        exact Nat.find_min hEntry (Nat.lt_of_not_ge htl)
          ⟨within_of_le (Nat.le_succ l) hl, hvl⟩
    · have complementPath : PathIn r s Hᶜ n v e :=
        ⟨fun i hi hvi => hEntry ⟨i, hi, hvi⟩, path.2⟩
      have complementTerminal (m : ℕ) (hm : n = some m) (a : E) (hr : r a = v m) :
          s a ∉ Hᶜ := fun _ => terminal m hm a hr (Set.mem_univ _)
      obtain ⟨m, w, f, detour, hstart, hend, hnew⟩ :=
        outside n v e complementPath injective complementTerminal
      exact ⟨m, w, f, ⟨fun _ _ => Set.mem_univ _, detour.2⟩, hstart, hend, hnew⟩
