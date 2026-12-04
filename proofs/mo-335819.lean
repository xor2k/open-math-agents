import OMAStatements.S_mo_335819
open OMA.S_mo_335819

def moIndex {n : ℕ} : Query n → Fin n
  | .component i => i
  | .entry i _ => i
  | .rowSupport i => i

lemma moTrace {n k : ℕ} (p : Program n k) :
    ∃ t : Finset (Fin n), t.card ≤ k ∧
      ∀ (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ),
        (∀ i ∈ t, u i = 0 ∧ ∀ j, M i j = 0) →
        p.run M u = p.run 0 0 := by
  classical
  induction p with
  | stop v =>
    exact ⟨∅, by simp, fun _ _ _ => rfl⟩
  | @ask k q next ih =>
    obtain ⟨t, hcard, ht⟩ := ih (reply 0 0 q)
    refine ⟨insert (moIndex q) t, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hcard)
    · intro M u h
      have hq := h (moIndex q) (Finset.mem_insert_self _ _)
      have hr : reply M u q = reply 0 0 q := by
        cases q with
        | component i => exact hq.1
        | entry i j => exact hq.2 j
        | rowSupport i =>
          change u i = 0 ∧ (∀ j, M i j = 0) at hq
          simp [reply, hq.2] <;> rfl
      simp only [Program.run, hr]
      exact ht M u (fun i hi => h i (Finset.mem_insert_of_mem hi))

noncomputable def moDiag {n : ℕ} (s : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => if i ∈ s then 1 else 0)

lemma moMul {n : ℕ} (s : Finset (Fin n)) (u : Fin n → ℝ) (i : Fin n) :
    (moDiag s).mulVec u i = if i ∈ s then u i else 0 := by
  by_cases h : i ∈ s <;> simp [moDiag, Matrix.mulVec_diagonal, h]

lemma moEig {n : ℕ} (s : Finset (Fin n)) (u : Fin n → ℝ) :
    u ∈ Module.End.eigenspace (moDiag s).toLin' 1 ↔ ∀ i ∉ s, u i = 0 := by
  rw [Module.End.mem_eigenspace_iff]
  simp only [one_smul, Matrix.toLin'_apply]
  constructor
  · intro h i hi
    have hh := congrFun h i
    rw [moMul, if_neg hi] at hh
    exact hh.symm
  · intro h
    funext i
    rw [moMul]
    split_ifs with hi
    · rfl
    · exact (h i hi).symm

lemma moRank {n : ℕ} (s : Finset (Fin n)) :
    Module.finrank ℝ (Module.End.eigenspace (moDiag s).toLin' 1) = s.card := by
  classical
  let L : Module.End.eigenspace (moDiag s).toLin' 1 →ₗ[ℝ] (↥s → ℝ) :=
    { toFun := fun u i => u.val i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hb : Function.Bijective L := by
    constructor
    · intro u v huv
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ s
      · exact congrFun huv ⟨i, hi⟩
      · exact ((moEig s u.val).mp u.property i hi).trans
          (((moEig s v.val).mp v.property i hi).symm)
    · intro f
      let u : Fin n → ℝ := fun i => if hi : i ∈ s then f ⟨i, hi⟩ else 0
      have hu : u ∈ Module.End.eigenspace (moDiag s).toLin' 1 := by
        apply (moEig s u).mpr
        intro i hi
        simp [u, hi]
      refine ⟨⟨u, hu⟩, ?_⟩
      funext i
      change u i = f i
      simp [u, i.property]
  simpa using (LinearEquiv.ofBijective L hb).finrank_eq

theorem OMA.solution : type_of% @OMA.S_mo_335819.main := by
  classical
  intro n m hm hmn p
  obtain ⟨t, ht, htrace⟩ := moTrace p
  have hc : m ≤ tᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq hc
  obtain ⟨a, ha⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
  let r : ℝ := |p.run 0 0| + 1
  have hr : 0 < r := by dsimp [r]; linarith [abs_nonneg (p.run 0 0)]
  have hlt : p.run 0 0 < r := by dsimp [r]; linarith [le_abs_self (p.run 0 0)]
  let u : Fin n → ℝ := fun i => if i = a then r else 0
  have hu : u a = r := by simp [u]
  have hz : ∀ i ∉ s, u i = 0 := by
    intro i hi
    have hia : i ≠ a := fun e => hi (e ▸ ha)
    simp [u, hia]
  refine ⟨moDiag s, u, ?_, ?_, ?_, ?_, (moRank s).trans hsc, ?_⟩
  · change (moDiag s).transpose = moDiag s
    simp [moDiag]
  · intro i
    have hh : Finset.univ.filter (fun j => moDiag s i j ≠ 0) ⊆ {i} := by
      intro j hj
      have hh := (Finset.mem_filter.mp hj).2
      by_contra hn
      have hij : i ≠ j := by simpa [eq_comm] using hn
      exact hh (Matrix.diagonal_apply_ne _ hij)
    simpa using Finset.card_le_card hh
  · intro h
    have hh := congrFun h a
    change u a = 0 at hh
    rw [hu] at hh
    exact (ne_of_gt hr) hh
  · funext i
    rw [moMul]
    split_ifs with hi
    · rfl
    · exact (hz i hi).symm
  · have he := htrace (moDiag s) u (by
      intro i hi
      have his : i ∉ s := fun h => (Finset.mem_compl.mp (hs h)) hi
      refine ⟨hz i his, fun j => ?_⟩
      by_cases hij : i = j
      · subst j
        simp [moDiag, his]
      · exact Matrix.diagonal_apply_ne _ hij)
    intro hg
    have hh := hg.2 (show u a ∈ Set.range u from ⟨a, rfl⟩)
    rw [hu, he] at hh
    exact (not_le_of_gt hlt) hh
