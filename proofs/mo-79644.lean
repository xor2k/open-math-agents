import OMAStatements.S_mo_79644
import Mathlib

open OMA.S_mo_79644

namespace OMA.S_mo_79644_proof

abbrev X := ℕ → ℕ → Bool

/-- window-n conditions on a boolean relation -/
def C (G : Subgroup (Equiv.Perm ℕ)) (n : ℕ) (f : X) : Prop :=
  (∀ x, x < n → ¬ f x x = true) ∧
  (∀ x y z, x < n → y < n → z < n → f x y = true → f y z = true → f x z = true) ∧
  (∀ x y, x < n → y < n → x ≠ y → f x y = true ∨ f y x = true) ∧
  (∀ g : G, ∀ a b c d, a < n → b < n → c < n → d < n → g.val a = c → g.val b = d →
    (f a b = true ↔ f c d = true))

lemma closed_coord {k : ℕ} (coords : Fin k → ℕ × ℕ) (Q : (Fin k → Bool) → Prop) :
    IsClosed {f : X | Q (fun i => f (coords i).1 (coords i).2)} := by
  have hc : Continuous (fun f : X => fun i : Fin k => f (coords i).1 (coords i).2) :=
    continuous_pi fun i => (continuous_apply _).comp (continuous_apply _)
  exact (isClosed_discrete {h : Fin k → Bool | Q h}).preimage hc

lemma closed_C (G : Subgroup (Equiv.Perm ℕ)) (n : ℕ) : IsClosed {f : X | C G n f} := by
  have h1 : ∀ x : ℕ, IsClosed {f : X | x < n → ¬ f x x = true} := by
    intro x
    by_cases hx : x < n
    · have := closed_coord (k := 1) (fun _ => (x, x)) (fun h => ¬ h 0 = true)
      simpa [hx] using this
    · simp [hx]
  have h2 : ∀ x y z : ℕ, IsClosed {f : X | x < n → y < n → z < n →
      f x y = true → f y z = true → f x z = true} := by
    intro x y z
    by_cases hx : x < n
    · by_cases hy : y < n
      · by_cases hz : z < n
        · have := closed_coord (k := 3) ![(x, y), (y, z), (x, z)]
            (fun h => h 0 = true → h 1 = true → h 2 = true)
          simpa [hx, hy, hz] using this
        · simp [hz]
      · simp [hy]
    · simp [hx]
  have h3 : ∀ x y : ℕ, IsClosed {f : X | x < n → y < n → x ≠ y →
      f x y = true ∨ f y x = true} := by
    intro x y
    by_cases hx : x < n
    · by_cases hy : y < n
      · by_cases hxy : x ≠ y
        · have := closed_coord (k := 2) ![(x, y), (y, x)]
            (fun h => h 0 = true ∨ h 1 = true)
          simpa [hx, hy, hxy] using this
        · simp [hxy]
      · simp [hy]
    · simp [hx]
  have h4 : ∀ (g : G) (a b c d : ℕ), IsClosed {f : X | a < n → b < n → c < n → d < n →
      g.val a = c → g.val b = d → (f a b = true ↔ f c d = true)} := by
    intro g a b c d
    by_cases ha : a < n
    · by_cases hb : b < n
      · by_cases hc : c < n
        · by_cases hd : d < n
          · by_cases e1 : g.val a = c
            · by_cases e2 : g.val b = d
              · have := closed_coord (k := 2) ![(a, b), (c, d)]
                  (fun h => (h 0 = true ↔ h 1 = true))
                simpa [ha, hb, hc, hd, e1, e2] using this
              · simp [e2]
            · simp [e1]
          · simp [hd]
        · simp [hc]
      · simp [hb]
    · simp [ha]
  have e : {f : X | C G n f} =
      (⋂ x, {f : X | x < n → ¬ f x x = true}) ∩
      (⋂ x, ⋂ y, ⋂ z, {f : X | x < n → y < n → z < n →
        f x y = true → f y z = true → f x z = true}) ∩
      (⋂ x, ⋂ y, {f : X | x < n → y < n → x ≠ y → f x y = true ∨ f y x = true}) ∩
      (⋂ g : G, ⋂ a, ⋂ b, ⋂ c, ⋂ d, {f : X | a < n → b < n → c < n → d < n →
        g.val a = c → g.val b = d → (f a b = true ↔ f c d = true)}) := by
    ext f
    simp only [C, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    tauto
  rw [e]
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
  · exact isClosed_iInter h1
  · exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z => h2 x y z
  · exact isClosed_iInter fun x => isClosed_iInter fun y => h3 x y
  · exact isClosed_iInter fun g => isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_iInter fun c => isClosed_iInter fun d => h4 g a b c d

lemma C_anti (G : Subgroup (Equiv.Perm ℕ)) {n m : ℕ} (h : n ≤ m) (f : X) (hf : C G m f) :
    C G n f := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  exact ⟨fun x hx => h1 x (by omega),
    fun x y z hx hy hz => h2 x y z (by omega) (by omega) (by omega),
    fun x y hx hy => h3 x y (by omega) (by omega),
    fun g a b c d ha hb hc hd => h4 g a b c d (by omega) (by omega) (by omega) (by omega)⟩

lemma C_nonempty (G : Subgroup (Equiv.Perm ℕ)) (n : ℕ) (hw : Window G n) :
    ∃ f : X, C G n f := by
  classical
  obtain ⟨r, ⟨hr1, hr2, hr3⟩, hr4⟩ := hw
  let f : X := fun x y => decide (∃ (hx : x < n) (hy : y < n), r ⟨x, hx⟩ ⟨y, hy⟩)
  have hf : ∀ x y (hx : x < n) (hy : y < n), f x y = true ↔ r ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx hy
    simp [f, hx, hy]
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro x hx h
    exact hr1 ⟨x, hx⟩ ((hf x x hx hx).1 h)
  · intro x y z hx hy hz h1 h2
    exact (hf x z hx hz).2 (hr2 ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ((hf x y hx hy).1 h1) ((hf y z hy hz).1 h2))
  · intro x y hx hy hne
    have : (⟨x, hx⟩ : Fin n) ≠ ⟨y, hy⟩ := fun h => hne (by simpa using h)
    rcases hr3 _ _ this with h | h
    · exact Or.inl ((hf x y hx hy).2 h)
    · exact Or.inr ((hf y x hy hx).2 h)
  · intro g a b c d ha hb hc hd e1 e2
    rw [hf a b ha hb, hf c d hc hd]
    exact hr4 g ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ e1 e2

end OMA.S_mo_79644_proof

open OMA.S_mo_79644_proof in
theorem OMA.solution : type_of% @OMA.S_mo_79644.main := by
  classical
  intro G
  constructor
  · rintro ⟨r, ⟨h1, h2, h3⟩, h4⟩ n
    refine ⟨fun a b => r a b, ⟨fun x => h1 x, fun x y z => h2 x y z, fun x y hxy => h3 x y ?_⟩, ?_⟩
    · intro h; exact hxy (Fin.ext h)
    · intro g a b c d e1 e2
      show r a b ↔ r c d
      rw [h4 g a b, e1, e2]
  · intro hw
    let t : ℕ → Set X := fun n => {f | C G n f}
    have hne : ∀ n, (t n).Nonempty := fun n => C_nonempty G n (hw n)
    have hmem := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
      (fun n f hf => C_anti G (Nat.le_succ n) f hf) hne
      (closed_C G 0).isCompact (fun n => closed_C G n)
    obtain ⟨f, hf⟩ := hmem
    have hf' : ∀ n, C G n f := fun n => Set.mem_iInter.1 hf n
    refine ⟨fun x y => f x y = true, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x
      exact (hf' (x + 1)).1 x (by omega)
    · intro x y z h1 h2
      exact (hf' (max x (max y z) + 1)).2.1 x y z (by omega) (by omega) (by omega) h1 h2
    · intro x y hxy
      exact (hf' (max x y + 1)).2.2.1 x y (by omega) (by omega) hxy
    · intro g x y
      have := (hf' (max (max x y) (max (g.val x) (g.val y)) + 1)).2.2.2 g x y (g.val x) (g.val y)
        (by omega) (by omega) (by omega) (by omega) rfl rfl
      exact this
