import OMAStatements.S_mo_270436
import Mathlib

open OMA.S_mo_270436

variable {G : Type} [Group G]

private abbrev Table (w : ℕ → G) (n : ℕ) :=
  {r : Fin n → Fin n → Bool // Good w n r}

private def restrictTable {w : ℕ → G} {m n : ℕ} (h : m ≤ n) (r : Table w n) :
    Table w m :=
  ⟨fun i j => r.val (Fin.castLE h i) (Fin.castLE h j),
    ⟨fun i j => r.property.1 (Fin.castLE h i) (Fin.castLE h j),
      fun i j => r.property.2.1 (Fin.castLE h i) (Fin.castLE h j),
      fun i j k => r.property.2.2.1 (Fin.castLE h i) (Fin.castLE h j) (Fin.castLE h k),
      fun i j k l => r.property.2.2.2 (Fin.castLE h i) (Fin.castLE h j)
        (Fin.castLE h k) (Fin.castLE h l)⟩⟩

private lemma tableOfOrder (w : ℕ → G) (h : LO G) (n : ℕ) : Nonempty (Table w n) := by
  obtain ⟨o, hMul⟩ := h
  let : LinearOrder G := o
  have normalize (a b : G) : a ≤ b ↔ (1 : G) ≤ a⁻¹ * b := by
    constructor
    · intro hab
      simpa using hMul a⁻¹ a b hab
    · intro hab
      simpa using hMul a 1 (a⁻¹ * b) hab
  let r (i j : Fin n) : Bool := decide (w i ≤ w j)
  refine ⟨⟨r, ?_⟩⟩
  unfold Good
  simp only [r, decide_eq_true_eq]
  refine ⟨?_, fun i j => le_total _ _, fun i j k => le_trans, ?_⟩
  · intro i j
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨le_of_eq h, le_of_eq h.symm⟩⟩
  · intro i j k l hdiff
    rw [decide_eq_decide]
    rw [normalize (w i) (w j), normalize (w k) (w l), hdiff]

private lemma orderOfTables {w : ℕ → G} (hw : Function.Surjective w)
    (h : ∀ n, Nonempty (Table w n)) : LO G := by
  classical
  have : ∀ n : ℕ, Nonempty (Table w n) := h
  -- The finite nonempty levels of the tree of tables admit a coherent branch.
  obtain ⟨r, hr⟩ := exists_seq_forall_proj_of_forall_finite
    (α := Table w) restrictTable (by intro i a; rfl) (by intro i j k hij hjk a; rfl)
    (fun _ _ => Set.toFinite _)
  choose p hp using hw
  let comparison (a b : G) : Bool :=
    (r (max (p a) (p b) + 1)).val
      ⟨p a, Nat.lt_succ_of_le (le_max_left _ _)⟩
      ⟨p b, Nat.lt_succ_of_le (le_max_right _ _)⟩
  have agrees {n : ℕ} {a b : G} (ha : p a < n) (hb : p b < n) :
      comparison a b = (r n).val ⟨p a, ha⟩ ⟨p b, hb⟩ := by
    have hbound : max (p a) (p b) + 1 ≤ n := Nat.succ_le_of_lt (Nat.max_lt.2 ⟨ha, hb⟩)
    have heq := congrArg Subtype.val (hr hbound)
    exact (congrFun (congrFun heq ⟨p a, Nat.lt_succ_of_le (le_max_left _ _)⟩)
      ⟨p b, Nat.lt_succ_of_le (le_max_right _ _)⟩).symm
  have eq_iff (a b : G) : (comparison a b = true ∧ comparison b a = true) ↔ a = b := by
    have ha : p a < p a + p b + 1 := by omega
    have hb : p b < p a + p b + 1 := by omega
    rw [agrees ha hb, agrees hb ha]
    simpa only [Fin.val_mk, hp] using (r _).property.1 ⟨p a, ha⟩ ⟨p b, hb⟩
  have total (a b : G) : comparison a b = true ∨ comparison b a = true := by
    have ha : p a < p a + p b + 1 := by omega
    have hb : p b < p a + p b + 1 := by omega
    rw [agrees ha hb, agrees hb ha]
    exact (r _).property.2.1 ⟨p a, ha⟩ ⟨p b, hb⟩
  have transitive (a b c : G) :
      comparison a b = true → comparison b c = true → comparison a c = true := by
    have ha : p a < p a + p b + p c + 1 := by omega
    have hb : p b < p a + p b + p c + 1 := by omega
    have hc : p c < p a + p b + p c + 1 := by omega
    rw [agrees ha hb, agrees hb hc, agrees ha hc]
    exact (r _).property.2.2.1 ⟨p a, ha⟩ ⟨p b, hb⟩ ⟨p c, hc⟩
  refine ⟨{ le := fun a b => comparison a b = true
            le_refl := fun a => ((eq_iff a a).2 rfl).1
            le_antisymm := fun a b hab hba => (eq_iff a b).1 ⟨hab, hba⟩
            le_trans := transitive
            le_total := total
            toDecidableLE := fun _ _ => inferInstance }, ?_⟩
  intro a b c hbc
  change comparison b c = true at hbc
  change comparison (a * b) (a * c) = true
  let n := p b + p c + p (a * b) + p (a * c) + 1
  have hb : p b < n := by dsimp [n]; omega
  have hc : p c < n := by dsimp [n]; omega
  have hab : p (a * b) < n := by dsimp [n]; omega
  have hac : p (a * c) < n := by dsimp [n]; omega
  rw [agrees hb hc] at hbc
  rw [agrees hab hac, (r n).property.2.2.2
    ⟨p (a * b), hab⟩ ⟨p (a * c), hac⟩ ⟨p b, hb⟩ ⟨p c, hc⟩ ?_]
  · exact hbc
  · simp [hp, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_270436.main := by
  intro G _ _ w hw
  have rejected (n : ℕ) : rejects w n = true ↔ ¬ Nonempty (Table w n) := by
    simp only [rejects, decide_eq_true_eq, nonempty_subtype]
  constructor
  · intro hnot
    by_contra h
    apply hnot
    apply orderOfTables hw
    intro n
    by_contra hn
    exact h ⟨n, (rejected n).2 hn⟩
  · rintro ⟨n, hn⟩ h
    exact (rejected n).1 hn (tableOfOrder w h n)
