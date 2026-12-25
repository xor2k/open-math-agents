import OMAStatements.S_mo_336612

open OMA.S_mo_336612

theorem omega_sup (κ : Cardinal.{0}) (hκ : κ.IsRegular) (hω : Cardinal.aleph0 < κ)
    (f : ℕ → Ordinal.{0}) (hf : ∀ n, f n < f (n+1)) (hk : ∀ n, f n < κ.ord) :
    (⨆ n, f n) < κ.ord ∧ Order.IsSuccLimit (⨆ n, f n) ∧ (∀ n, f n < ⨆ n, f n) ∧
      ∀ x < ⨆ n, f n, ∃ n, x < f n := by
  have hbdd : BddAbove (Set.range f) := Ordinal.bddAbove_of_small
  have hlt : ∀ n, f n < ⨆ n, f n := fun n => lt_of_lt_of_le (hf n) (le_ciSup hbdd (n+1))
  have hex : ∀ x < ⨆ n, f n, ∃ n, x < f n := fun x hx => (lt_ciSup_iff hbdd).1 hx
  refine ⟨?_, ?_, hlt, hex⟩
  · exact Cardinal.iSup_lt_ord_of_isRegular hκ (by simpa using hω) hk
  · rw [Ordinal.isSuccLimit_iff]
    refine ⟨?_, ?_⟩
    · exact ne_of_gt (lt_of_le_of_lt (zero_le) (hlt 0))
    · rw [Order.isSuccPrelimit_iff_succ_lt]
      intro x hx
      obtain ⟨n, hn⟩ := hex x hx
      exact lt_of_le_of_lt (Order.succ_le_of_lt hn) (hlt n)

theorem limit_club (κ : Cardinal.{0}) (hκ : κ.IsRegular) (hω : Cardinal.aleph0 < κ)
    (C : Set Ordinal.{0}) (hC : IsClubIn κ.ord C) :
    IsClubIn κ.ord {α | α ∈ C ∧ Order.IsSuccLimit α} := by
  refine ⟨?_, ?_⟩
  · intro β hβ
    have step : ∀ x : {x : Ordinal.{0} // x < κ.ord}, ∃ y : {y : Ordinal.{0} // y < κ.ord}, y.1 ∈ C ∧ x.1 < y.1 := by
      intro x
      obtain ⟨γ, h1, h2, h3⟩ := hC.1 x.1 x.2
      exact ⟨⟨γ, h3⟩, h1, h2⟩
    choose g hg using step
    let s : ℕ → {x : Ordinal.{0} // x < κ.ord} := fun n => Nat.rec (g ⟨β, hβ⟩) (fun _ x => g x) n
    have hs : ∀ n, (s n).1 < (s (n+1)).1 := fun n => (hg (s n)).2
    have hsC : ∀ n, (s n).1 ∈ C := by
      intro n
      cases n with
      | zero => exact (hg _).1
      | succ n => exact (hg _).1
    obtain ⟨hk, hlim, hlt, hex⟩ := omega_sup κ hκ hω (fun n => (s n).1) hs (fun n => (s n).2)
    have hmem : (⨆ n, (s n).1) ∈ C := by
      refine hC.2 _ hk hlim (fun x hx => ?_)
      obtain ⟨n, hn⟩ := hex x hx
      exact ⟨_, hsC n, hn, hlt n⟩
    have h0 : β < (s 0).1 := (hg ⟨β, hβ⟩).2
    exact ⟨_, ⟨hmem, hlim⟩, h0.trans (hlt 0), hk⟩
  · intro α hα hlim h
    refine ⟨hC.2 α hα hlim (fun β hβ => ?_), hlim⟩
    obtain ⟨γ, hγ, h1, h2⟩ := h β hβ
    exact ⟨γ, hγ.1, h1, h2⟩

theorem OMA.solution : type_of% @OMA.S_mo_336612.main := by
  classical
  intro κ hκ hω hD A hA
  obtain ⟨D, hD⟩ := hD
  refine ⟨fun α => if EvEq (A α) α (fun γ => decide (γ ∈ D α)) true then false else true, ?_⟩
  intro d
  have key : IsStationaryIn κ.ord {α | α < κ.ord ∧ Order.IsSuccLimit α ∧
      ¬ EvEq (A α) α d (if EvEq (A α) α (fun γ => decide (γ ∈ D α)) true then false else true)} := by
    intro C hC
    obtain ⟨α, ⟨hακ, hguess⟩, hαC, hlim⟩ := hD {γ | d γ = true} _ (limit_club κ hκ hω C hC)
    refine ⟨α, ⟨hακ, hlim, ?_⟩, hαC⟩
    obtain ⟨hsub, hcof⟩ := hA α hακ hlim
    have hd : ∀ γ ∈ A α, d γ = decide (γ ∈ D α) := by
      intro γ hγ
      have hγα : γ < α := hsub hγ
      have : γ ∈ D α ↔ d γ = true := by
        rw [← hguess]
        exact ⟨fun h => h.1, fun h => ⟨h, hγα⟩⟩
      cases h : d γ <;> simp_all
    by_cases h1 : EvEq (A α) α (fun γ => decide (γ ∈ D α)) true
    · rw [if_pos h1]
      rintro ⟨β, hβ, h0⟩
      obtain ⟨β', hβ', h1⟩ := h1
      obtain ⟨γ, hγ, hle⟩ := hcof (max β β') (max_lt hβ hβ')
      have a := h0 γ hγ (le_trans (le_max_left _ _) hle)
      have b : decide (γ ∈ D α) = true := h1 γ hγ (le_trans (le_max_right _ _) hle)
      rw [hd γ hγ, b] at a
      exact Bool.noConfusion a
    · rw [if_neg h1]
      rintro ⟨β, hβ, h0⟩
      exact h1 ⟨β, hβ, fun γ hγ hle => (hd γ hγ).symm.trans (h0 γ hγ hle)⟩
  refine ⟨key, ?_⟩
  rintro ⟨C, hC, hall⟩
  obtain ⟨α, ⟨hακ, hlim, hbad⟩, hαC⟩ := key C hC
  exact hbad (hall α hαC hακ hlim)
