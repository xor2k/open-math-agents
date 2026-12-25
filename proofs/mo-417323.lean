import OMAStatements.S_mo_417323

/-!
# Mahlo-Ramsey cardinals and the M-rank of Ramsey cardinals

Source: https://mathoverflow.net/questions/417323
Credit: @Kay0k1
-/

namespace Mo417323

open OMA.S_mo_417323 Function Cardinal Set

lemma reflect {κ : Ordinal.{0}} (h0 : 0 < κ) {C : Set Ordinal.{0}} (hC : Club κ C)
    {P U : Set (Set Ordinal.{0})} (h : Witness κ P U) (hCP : C ∈ P) {X : Set Ordinal.{0}}
    (hX : X ∈ U) : ∃ ξ ∈ C, ξ ∈ X := by
  obtain ⟨hC1, hC2, hC3⟩ := hC
  let φ : Fm := .neg (.all 2 (.neg (.and (.mem 2 0) (.and (.lt 0 2) (.lt 2 1)))))
  have hφ : ∀ ξ x : Ordinal.{0}, Sat κ (fun _ => C) φ (update (update (fun _ => 0) 0 ξ) 1 x) ↔
      ∃ γ ∈ C, ξ < γ ∧ γ < x := by
    intro ξ x
    simp only [φ, Sat, update_apply]
    simp only [Nat.reduceEqDiff, OfNat.ofNat_ne_zero, one_ne_zero, zero_ne_one, if_true, if_false]
    push Not
    constructor
    · rintro ⟨γ, -, h1, h2, h3⟩
      exact ⟨γ, h1, h2, h3⟩
    · rintro ⟨γ, h1, h2, h3⟩
      exact ⟨γ, hC1 h1, h1, h2, h3⟩
  have hD := h.normal φ (fun _ => C) (fun _ => 0) 0 1 zero_ne_one (fun _ => hCP) (fun _ => h0) (by
    intro ξ hξ
    obtain ⟨γ, hγ, hξγ⟩ := hC2 ξ hξ
    refine h.up _ (h.tail γ (hC1 hγ)) _
      (h.definable φ (fun _ => C) (update (fun _ => 0) 0 ξ) 1 (fun _ => hCP) fun n => ?_) ?_
    · by_cases hn : n = 0
      · rw [hn, update_self]
        exact hξ
      · rw [update_of_ne hn]
        exact h0
    · rintro x ⟨h1, h2⟩
      exact ⟨h2, (hφ ξ x).2 ⟨γ, hγ, hξγ, h1⟩⟩)
  obtain ⟨x, hx⟩ := h.complete
    (fun n => if n = 0 then X else if n = 1 then {x | 0 < x ∧ x < κ} else
      {x | x < κ ∧ ∀ ξ < x, Sat κ (fun _ => C) φ (update (update (fun _ => 0) 0 ξ) 1 x)}) (by
    intro n
    split_ifs
    exacts [hX, h.tail 0 h0, hD])
  rw [mem_iInter] at hx
  have h1 : x ∈ X := by simpa using hx 0
  have h2 : 0 < x ∧ x < κ := by simpa using hx 1
  have h3 : x < κ ∧ ∀ ξ < x,
      Sat κ (fun _ => C) φ (update (update (fun _ => 0) 0 ξ) 1 x) := hx 2
  exact ⟨x, hC3 x h2.2 h2.1.ne' fun ξ hξ => (hφ ξ x).1 (h3.2 ξ hξ), h1⟩

lemma pos {κ : Ordinal.{0}} (h : Ramsey κ) : 0 < κ := Ordinal.omega0_pos.trans h.1

lemma rank_stat {α β κ : Ordinal.{0}} (h : Rank α κ) (hβ : β < α) : Stationary κ (Rank β) := by
  intro C hC
  rw [Rank] at h
  obtain ⟨P, U, hW, hCP, X, hX, hX'⟩ := h.2 β hβ C hC.1
  obtain ⟨ξ, hξ, hξX⟩ := reflect (pos h.1) hC hW hCP hX
  exact ⟨ξ, hξ, hX' ξ hξX⟩

lemma ramsey {α κ : Ordinal.{0}} (h : Rank α κ) : Ramsey κ := by
  rw [Rank] at h
  exact h.1

lemma rank_mahlo (α : Ordinal.{0}) : ∀ κ, Rank α κ → MahloRamsey α κ := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    intro κ h
    rw [MahloRamsey]
    refine ⟨ramsey h, fun β hβ C hC => ?_⟩
    obtain ⟨ξ, hξ, h'⟩ := rank_stat h hβ C hC
    exact ⟨ξ, hξ, ih β hβ ξ h'⟩

/-- Below a cardinal of rank `α + 1` there is one of rank `α`. -/
lemma exists_below {α κ : Ordinal.{0}} (h : Rank (α + 1) κ) : ∃ ξ < κ, Rank α ξ := by
  have h' := h
  rw [Rank] at h'
  obtain ⟨P, U, hW, -, X, hX, hX'⟩ :=
    h'.2 α (Order.lt_add_one_iff.2 le_rfl) ∅ (empty_subset _)
  obtain ⟨ξ, hξ⟩ := hW.complete (fun _ => X) fun _ => hX
  have hξX : ξ ∈ X := by simpa using hξ
  exact ⟨ξ, hW.sub X (hW.ultra_sub hX) hξX, hX' ξ hξX⟩

end Mo417323

open OMA.S_mo_417323 Mo417323 in
theorem OMA.solution : type_of% @OMA.S_mo_417323.main := by
  have key : ∀ α κ, Rank (α + 1) κ → ∃ ξ < κ, MahloRamsey α ξ := fun α κ h => by
    obtain ⟨ξ, hξ, h'⟩ := exists_below h
    exact ⟨ξ, hξ, rank_mahlo α ξ h'⟩
  refine ⟨rank_mahlo, fun α κ h => ⟨rank_stat h (Order.lt_add_one_iff.2 le_rfl), key α κ h⟩,
    fun α κ _ hmin h => ?_⟩
  obtain ⟨ξ, hξ, h'⟩ := key α κ h
  exact hmin ξ hξ h'
