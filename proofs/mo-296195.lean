import OMAStatements.S_mo_296195

open OMA.S_mo_296195

namespace OMA.S_mo_296195.Proof

private def swapFirst (x : Play) : Play
  | 0 => Equiv.swap 0 1 (x 0)
  | n + 1 => x (n + 1)

private lemma swapFirst_involutive : Function.Involutive swapFirst := by
  intro x
  funext n
  cases n with
  | zero => exact Equiv.swap_apply_self 0 1 (x 0)
  | succ n => rfl

private def swapHistory : List ℕ → List ℕ
  | [] => []
  | m :: h => Equiv.swap 0 1 m :: h

private lemma hist_swapFirst (x : Play) (n : ℕ) :
    hist (swapFirst x) n = swapHistory (hist x n) := by
  cases n with
  | zero => simp [hist, swapHistory]
  | succ n => simp [hist, List.ofFn_succ, swapHistory, swapFirst]

private def swapOdd (s : Quasi true) : Quasi true := by
  refine ⟨swapFirst ⁻¹' s.val, ?_⟩
  obtain ⟨r, hr, hs⟩ := s.property
  refine ⟨fun h => r (swapHistory h), fun h => hr (swapHistory h), ?_⟩
  rw [hs]
  ext x
  change (∀ n, turn n = true → swapFirst x n ∈ r (hist (swapFirst x) n)) ↔
    ∀ n, turn n = true → x n ∈ r (swapHistory (hist x n))
  simp only [hist_swapFirst]
  constructor <;> intro hx n hn <;> cases n with
  | zero => cases hn
  | succ n => exact hx (n + 1) hn

private lemma swapOdd_involutive : Function.Involutive swapOdd := by
  intro s
  apply Subtype.ext
  ext x
  change swapFirst (swapFirst x) ∈ s.val ↔ x ∈ s.val
  rw [swapFirst_involutive x]

private lemma swapOdd_subset_iff (s t : Quasi true) :
    (swapOdd s).val ⊆ (swapOdd t).val ↔ s.val ⊆ t.val := by
  exact swapFirst_involutive.surjective.preimage_subset_preimage_iff

-- Relabel the first move in the odd player's quasistrategy alone.
private def swapWorld (q : World) : World := (q.1, swapOdd q.2)

private lemma swapWorld_involutive : Function.Involutive swapWorld := by
  intro q
  exact Prod.ext rfl (swapOdd_involutive q.2)

private lemma refines_swapWorld_iff (i : Bool) (q r : World) :
    Refines i (swapWorld q) (swapWorld r) ↔ Refines i q r := by
  cases i
  · simp [Refines, swapWorld, swapOdd_involutive.injective.eq_iff]
  · simp [Refines, swapWorld, swapOdd_subset_iff]

private lemma holds_swapWorld (G : Set Play) (a : Formula) (q : World) :
    Holds (fun r => Wins G (swapWorld r)) (fun r => Loses G (swapWorld r)) a q ↔
      Holds (Wins G) (Loses G) a (swapWorld q) := by
  induction a generalizing q with
  | win | lose | bot => rfl
  | imp a b ha hb => simp only [Holds, ha, hb]
  | box i a ha =>
    simp only [Holds, ha]
    rw [swapWorld_involutive.surjective.forall
      (p := fun r => Refines i (swapWorld q) r → Holds (Wins G) (Loses G) a r)]
    simp only [refines_swapWorld_iff]

private def firstZeroRule : Rule
  | [] => {0}
  | _ :: _ => Set.univ

private def firstZero : Quasi false :=
  ⟨Allowed false firstZeroRule, firstZeroRule, by
    intro h
    cases h <;> exact ⟨0, by simp [firstZeroRule]⟩, rfl⟩

private lemma mem_firstZero (x : Play) : x ∈ firstZero.val ↔ x 0 = 0 := by
  change (∀ n, turn n = false → x n ∈ firstZeroRule (hist x n)) ↔ x 0 = 0
  constructor
  · intro hx
    simpa [hist, firstZeroRule] using hx 0 (by decide)
  · intro hx n _
    cases n with
    | zero => simpa [hist, firstZeroRule] using hx
    | succ n => simp [hist, List.ofFn_succ, firstZeroRule]

private def secondMoveRule (f : ℕ → ℕ) : Rule
  | [m] => {f m}
  | _ => Set.univ

private def secondMove (f : ℕ → ℕ) : Quasi true :=
  ⟨Allowed true (secondMoveRule f), secondMoveRule f, by
    intro h
    cases h with
    | nil => exact ⟨0, by simp [secondMoveRule]⟩
    | cons m h =>
      cases h <;> exact ⟨f m, by simp [secondMoveRule]⟩, rfl⟩

private lemma mem_secondMove (f : ℕ → ℕ) (x : Play) :
    x ∈ (secondMove f).val ↔ x 1 = f (x 0) := by
  change (∀ n, turn n = true → x n ∈ secondMoveRule f (hist x n)) ↔ x 1 = f (x 0)
  constructor
  · intro hx
    simpa [hist, List.ofFn_succ, secondMoveRule] using hx 1 (by decide)
  · intro hx n hn
    cases n with
    | zero => cases hn
    | succ n =>
      cases n with
      | zero => simpa [hist, List.ofFn_succ, secondMoveRule] using hx
      | succ n => simp [hist, List.ofFn_succ, secondMoveRule]

private def secondZero : Set Play := {x | x 1 = 0}

private lemma not_gameValuation :
    ¬ GameValuation (fun q => Wins secondZero (swapWorld q))
      (fun q => Loses secondZero (swapWorld q)) := by
  rintro ⟨G, hG⟩
  -- The two responses agree after 0 and disagree after 1.
  let q₀ : World := (firstZero, secondMove fun _ => 0)
  let q₁ : World := (firstZero, secondMove id)
  have heq : Outcomes q₀ = Outcomes q₁ := by
    ext x
    change (x ∈ firstZero.val ∧ x ∈ (secondMove fun _ => 0).val) ↔
      (x ∈ firstZero.val ∧ x ∈ (secondMove id).val)
    simp only [mem_firstZero, mem_secondMove, id_eq]
    constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨h0, by simpa only [h0] using h1⟩
  have hw₀ : Wins secondZero (swapWorld q₀) := by
    rintro x ⟨_, hx⟩
    change swapFirst x ∈ (secondMove fun _ => 0).val at hx
    exact (mem_secondMove _ _).mp hx
  have hn₁ : ¬ Wins secondZero (swapWorld q₁) := by
    intro h
    let x : Play := fun n => if n = 1 then 1 else 0
    have hx : x ∈ Outcomes (swapWorld q₁) := by
      refine ⟨(mem_firstZero x).mpr rfl, ?_⟩
      change swapFirst x ∈ (secondMove id).val
      rw [mem_secondMove]
      change 1 = Equiv.swap 0 1 0
      rw [Equiv.swap_apply_left]
    have h' : x 1 = 0 := h hx
    exact Nat.one_ne_zero h'
  apply hn₁
  apply (hG q₁).1.mpr
  rw [Wins, ← heq]
  exact (hG q₀).1.mp hw₀

end OMA.S_mo_296195.Proof

open OMA.S_mo_296195.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_296195.main := by
  refine ⟨secondZero, fun q => Wins secondZero (swapWorld q),
    fun q => Loses secondZero (swapWorld q), not_gameValuation, ?_⟩
  intro a
  simp only [holds_swapWorld]
  exact (swapWorld_involutive.surjective.forall
    (p := Holds (Wins secondZero) (Loses secondZero) a)).symm
