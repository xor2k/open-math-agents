import OMAStatements.S_mo_405454

open OMA.S_mo_405454
open BoxIntegral

theorem OMA.solution : type_of% @OMA.S_mo_405454.main := by
  intro I u hu hsup hmono
  constructor
  · intro f hf
    let s : ℕ → Line → ℝ := Nat.rec (f 0) (fun n g => g ⊔ f (n + 1))
    have hs : ∀ n, HK I (s n) ∧ s n ≤ u := by
      intro n
      induction n with
      | zero => exact hf 0
      | succ n ih =>
        exact ⟨hsup (s n) (f (n + 1)) ih.1 (hf (n + 1)).1 ih.2
          (hf (n + 1)).2, sup_le ih.2 (hf (n + 1)).2⟩
    have hm : Monotone s := monotone_nat_of_le_succ (fun n => le_sup_left)
    have hfs : ∀ n, f n ≤ s n := by
      intro n
      cases n with
      | zero => exact le_rfl
      | succ n => exact le_sup_right
    have hb (x : Line) : BddAbove (Set.range (fun n => s n x)) := by
      refine ⟨u x, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (hs n).2 x
    refine ⟨fun x => ⨆ n, s n x, hmono s hm hs, ?_, ?_⟩
    · intro x
      exact ciSup_le (fun n => (hs n).2 x)
    · constructor
      · rintro _ ⟨n, rfl⟩ x
        exact ((hfs n) x).trans (le_ciSup (hb x) n)
      · intro v hv x
        apply ciSup_le
        intro n
        have hfv (k : ℕ) : f k ≤ v := hv (Set.mem_range_self k)
        induction n with
        | zero => exact hfv 0 x
        | succ n ih =>
          exact sup_le ih (hfv (n + 1) x)
  · let f : ℕ → Line → ℝ := fun n x => u x - (n : ℝ)
    refine ⟨f, ?_, ?_⟩
    · intro n
      constructor
      · have hc : HK I (fun _ => (n : ℝ)) := by
          unfold HK
          apply BoxIntegral.integrable_const
        exact hu.sub hc
      · intro x
        exact sub_le_self _ (Nat.cast_nonneg n)
    · rintro ⟨v, hv⟩
      let x : Line := fun _ => 0
      obtain ⟨n, hn⟩ := exists_nat_gt (u x - v x)
      have h := (hv (Set.mem_range_self n)) x
      change v x ≤ u x - (n : ℝ) at h
      linarith
